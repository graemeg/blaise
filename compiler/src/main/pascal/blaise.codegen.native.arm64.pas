{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit blaise.codegen.native.arm64;

{ AArch64 (Apple Silicon macOS) native backend — the second Template-Method
  leaf of TNativeBackend.

  Emits AArch64 GNU-syntax assembly text into the inherited FAsm buffer;
  blaise.assembler.arm64 encodes that text into a Mach-O MH_OBJECT.  All
  target-independent walks (the ARC field-kind walk, ClassifyRecordReturn)
  come from the base class; this leaf supplies only registers and mnemonics.

  DELIBERATELY INCREMENTAL: this backend currently lowers a well-defined
  subset (program entry, integer arithmetic/comparisons, integer and string
  locals/globals, WriteLn/Write, if/while).  Every unsupported construct
  raises ENativeCodeGenError with an 'arm64:' prefix naming the node — an
  honest hole, never silent wrong code.  The subset grows commit by commit
  against the Phase 2 checklist.

  Conventions in this leaf (AAPCS64 + Apple):
    x0-x7 / d0-d7   argument + result registers
    x8               sret pointer (indirect record result)
    x9-x15           scratch
    x16/x17          IP0/IP1 (linker veneers) — scratch within one emitted
                     sequence, never live across two: Emit itself uses them
                     for an offset that its instruction cannot encode
    x18              RESERVED by Apple — never touched
    x19-x28          callee-saved (x19 = ARC base anchor, x20/x21 = the
                     ARC walk scratch pair — the %rbx/%r14/%r15 analogues;
                     x24-x28 = the register promotion pool, see
                     blaise.codegen.native.arm64.promo)
    x29/x30          frame pointer / link register — the fp chain is ALWAYS
                     maintained (Darwin unwind requirement)
    sp               16-byte aligned at every call

  Frame model: `stp x29, x30, [sp, #-16]!` + `mov x29, sp` +
  `sub sp, sp, #FrameSize`.  Locals live at NEGATIVE x29 offsets and are
  addressed with ldur/stur (unscaled ±256) or a materialised address for
  larger frames.  Expression evaluation uses full-width stack brackets
  (`str x0, [sp, #-16]!` / `ldr x9, [sp], #16`) so sp stays 16-aligned. }

interface

uses
  SysUtils, Classes, contnrs, Generics.Collections, uAST, uSymbolTable,
  uStrCompat, uRtlNames, blaise.codegen, blaise.codegen.native.backend, strutils,
  blaise.codegen.target, uDebugFacts, uUnwindFacts,
  blaise.codegen.native.arm64.promo, blaise.codegen.arcshapes;

const
  { The largest immediate of add and sub: 12 bits, shifted by 12 }
  MAX_SHIFTED_IMM = 4095 * 4096;

  VIRT_NONE = -1;   { EmitCall: no virtual dispatch — direct bl }
  VIRT_INDIRECT = -2;  { EmitCall: call through the code word of the fat /
                         plain procedural value whose ADDRESS is parked in
                         the FIndirectSlot frame slot }
  { EmitCall: no caller-provided x8 sret buffer for this call. }
  SRET_NO_BUF = -1;
  { Statement-scoped deferred-release frame slots (BUG-048 arm64 half).  A
    retained class field read on an owned transient base defers the base
    release to the end of the enclosing leaf statement instead of
    AddRef-pinning the borrowed field value (which leaked one ref).  This
    many are reserved up front; a statement that defers more gets further
    slots added to the frame on demand (the body is buffered, so the frame
    size and the entry zeroing are emitted after it).  arm64's _main has a
    real frame, so these are ordinary AddLocal slots in every frame. }
  PENDREL_SLOTS = 8;
  { Widest jumbo-set bitmap: a set is capped at 256 members = 32 bytes.  One
    frame slot of this size serves every jumbo-set operator in the frame. }

  { Fixed x29-relative pool for parking owned-string-transient call args across
    a call (see ReservePendRelSlots).  A single call rarely passes more than a
    few owned string transients; overflow is a NotYet, not silent corruption. }
  STRTRANS_SLOTS = 8;
  { FHandlerVars entry that opens a routine's own handlers: a routine
    emitted while another's handler is open (a closure thunk) does not
    inherit that handler }
  HANDLER_ROUTINE_MARK = '<routine>';
  { FHeldKinds: what a body running with a pushed 16-byte slot holds }
  HELD_DROP = 0;   { a copy: dropped }
  HELD_EXC = 1;    { an owned in-flight exception: released }

type
  TArm64Backend = class(TNativeBackend)
  private
    FFrame:       TDictionary<string, Int>;  { local -> POSITIVE byte
                                                   distance below x29 }
    FFrameSize:   Int;
    { Register promotion (docs/arm64-register-promotion-design.adoc): the
      observer of the routine being emitted (nil outside a routine), and the
      BLAISE_PROMO_LOG / _LIMIT / _ONLY controls, as on x86-64. }
    FPromo: TArm64PromoTracker;
    FPromoLog: Boolean;
    FPromoLimit: Int;
    FPromoOnly: string;
    FPromoCount: Int;
    { The names PromoDecide chose for the routine just emitted, in pool
      register order (nil: none, or not decided). }
    FPromoChoice: TStringList;
    { The routine is being emitted again after promotion chose names: no new
      decision is made. }
    FPromoSecondPass: Boolean;
    { The names the next routine emission keeps in pool registers, in pool
      order (nil: none), and whether that emission failed. }
    FPromoRequest: TStringList;
    { The last push of x0: the buffer it went to, and that buffer's length
      before and after it.  A pop that follows it with nothing between
      cancels it (EmitPopTo). }
    { A promoted register the next integer operator may compute into
      (EmitAssignment offers it, EmitExprToX0 takes it at entry), whether in
      its 32-bit form, and whether the operator did. }
    FIntDest: string;
    FIntDestW: Boolean;
    FIntDestUsed: Boolean;
    FPushBuf: TObject;
    FPushStart, FPushEnd: Int;
    FPromoFailure: string;
    { OPDF debug facts (--debug-opdf), the x86-64 backend's counterpart: the
      emitted label per routine (LowPC), an end label after its final ret
      (HighPC), every named frame slot at its signed x29 offset, and a
      .Ldbg_N label before each statement.  nil when debug info is off. }
    [Unretained] FDbgFacts: TDbgFacts;
    { exception unwind facts for this object (nil under --no-unwind-tables) }
    FUnw: TUnwindFacts;
    FUnwDone: Boolean;
    { aggregate types the unwind tables release, each through one hook }
    FUnwAggTypes: TList<TTypeDesc>;
    FUnwAggLbls: TStringList;
    { the open unwind range of each '__strtrans.<n>' park slot (-1: none) }
    FUnwTrans: TList<Int>;
    { the open unwind range of each '_pendrel.<n>' slot (-1: none) }
    FUnwPend: TList<Int>;
    [Unretained] FDbgCur: TDbgFunc;   { facts entry for the routine being emitted }
    FDbgSeq: Int;                 { .Ldbg_N label counter }
    { enclosing routine while its nested routines are emitted, so
      DbgMarkParams can type a nested routine's captured outer variables }
    [Unretained] FDbgOuterDecl: TMethodDecl;
    FDbgSrcFile: string;              { .pas of the unit being emitted; '' = program }
    FGlobalNames: TStringList;                   { program-level int globals }
    { managed static vars of generic instances this object defines (Objects =
      TTypeDesc): released once at exit through the RTL registry, never by
      the per-kind global lists (RegisterGenericStatics) }
    FGenStatic: TStringList;
    FGenStaticEmitted: TStringList;  { release routines already emitted }
    { The constants with data that the routine bodies emitted so far declare
      (NoteBodyConsts), for EmitBodyConstData. }
    FBodyConsts:  TObjectList;
    FStrLits:     TStringList;
    FLabelN:      Int;
    FProgramName: string;
    FIsFunction:  Boolean;       { current routine returns a value }
    FResultFloat: Boolean;       { ...and that value is a Double (d0) }
    FResultSingle: Boolean;      { ...or a Single (returned in s0) }
    FExitLabel:   string;        { current routine's epilogue label }
    FBreakLbls:   TStringList;   { innermost-last loop end labels }
    FContLbls:    TStringList;   { innermost-last loop continue labels }
    FForN:        Int;       { hidden for-loop end-slot counter }
    FFloatLits:   TStringList;   { .rodata double-literal texts }
    FStrLocals:   TStringList;   { string locals of the current routine —
                                   released at the shared exit label }
    { Record-result scratch slots ('__rtmp.nN') of the current routine: the
      ones a statement being emitted holds (FRtmpBusy, with their sizes in
      FRtmpBusySize) and the ones free for the next statement to reuse
      (FRtmpFree / FRtmpFreeSize).  A site takes a free slot of its size or
      a new one; EmitStmt returns what the statement took once it has
      flushed its pending releases, so the frame holds one slot per record
      size and nesting depth, not one per site. }
    FRtmpBusy, FRtmpBusySize: TStringList;
    FRtmpFree, FRtmpFreeSize: TStringList;
    FCurrentUnitName: string;    { '' = program context; else the unit being emitted }
    FModuleVarNames: TStringList; { unit-level var names (both sections) — these
                                    take the owning-unit symbol prefix }
    FOwnModuleVars: TStringList;  { 'Unit|Name' for every module var a unit (or
                                    the program, Unit '') DECLARES: its own
                                    declaration shadows a same-named var of a
                                    unit it uses, so GlobalSym checks it first }
    FUnitInits:   TStringList;   { emitted <unit>_init symbols, called by _main }
    FUnitFinals:  TStringList;   { emitted <unit>.0fini symbols — called at
                                    program exit in REVERSE dependency order }
    FFiniReleased: TStringList;  { global symbols a <unit>.0fini releases —
                                   _main's own exit walk skips them }
    FGlobalInits: TDictionary<string, string>;  { prefixed symbol -> .data
                                    directive for initialised globals }
    FGlobalStrInits: TStringList; { symbols of string-initialised globals }
    FGlobalStrVals:  TStringList; { parallel: the literal values }
    FClassDecls:  TObjectList;   { not owned — program-level class TTypeDecls }
    FRecordDecls: TObjectList;   { not owned — program-level record TTypeDecls
                                   that declare methods.  Records need no
                                   typeinfo or vtable, so unlike FClassDecls
                                   this list exists ONLY to emit method bodies:
                                   a record method is an ordinary function whose
                                   Self is the ADDRESS of the record. }
    FUnitEmittedClasses: TObjectList; { not owned — unit class TTypeDecls whose
                                   method bodies were ALREADY emitted by EmitUnit
                                   (in unit context).  EmitProgram's FClassDecls
                                   walk skips these to avoid a double-emit (a
                                   second copy would run in program context and
                                   mis-resolve impl-section unit globals + hit a
                                   duplicate label). }
    FGenericDecls: TObjectList;  { owned — synthetic TTypeDecl wrappers around
                                   TGenericInstance clones so instances flow
                                   through the ordinary class machinery }
    FDynElemHooks: TObjectList;  { borrowed TTypeDesc per generated dyn-array
                                   element hook (__DynElems_<n>) }
    FDynElemHooksDone: Int;  { how many of them are already emitted }
    FGenericDefUnits: TStringList; { program generic-instance wrappers: Strings
                                   = the template's declaring unit, Objects =
                                   the wrapper TTypeDecl (borrowed) }
    FObjLocals:   TStringList;   { class-typed locals — released at scope exit }
    FWeakLocals:  TStringList;   { [Weak] class/interface locals — the obj slot is
                                   deregistered (_WeakClear) at scope exit }
    FManagedGlobals: TStringList; { managed globals in the order they are
                                   declared, Objects = type — released at
                                   the program exit }
    FWeakGlobals: TStringList;   { the [Weak] ones among them }
    FTlvGlobals:  TStringList;   { threadvar globals — Mach-O TLV descriptors }
    FTlvSize:     TDictionary<string, Int>;  { per-thread storage bytes }
    FGlobalWeak:  TStringList;   { globals bound weak: RTL-unit-owned copies
                                   collapse across per-unit objects (GH #174) }
    FIntfDecls:   TObjectList;   { not owned — program-level interface TTypeDecls }
    FGenericIntfInstances: TObjectList; { not owned — TGenericInterfaceInstance
                                   for each monomorphised interface instance
                                   (IComparer<Integer> etc); their typeinfo is
                                   emitted WEAK so the itab/impllist reference
                                   resolves and cross-unit copies dedup }
    FIntfLocals:  TStringList;   { interface locals (base name) — obj released at exit }
    FExcDepth:    Int;       { active exception frames at emission point }
    FExcSlotN:    Int;       { next _excf_N frame slot ordinal }
    FFinallyBodies: TObjectList; { not owned — TCompoundStmt per frame (nil =
                                   except frame); mirrors the runtime stack }
    FFinallyForBase: TList<Int>; { per FFinallyBodies entry: the hidden
                                   __for_end ordinal its body's for loops
                                   start at, so an inline run on a non-local
                                   exit reuses the finally's own slots }
    FForCountOnly: Boolean;      { RegisterForSlots counts, adds no slots }
    { Bodies running with 16 bytes of state pushed on the machine stack,
      innermost last: a finally body on the exception path (the exception,
      HELD_EXC) or a handler body (a copy of it, HELD_DROP).  FHeldLoops
      holds FBreakLbls.Count when each began; a non-local exit leaving one
      drops what it pushed (EmitNonLocalLeave). }
    FHeldKinds: TList<Int>;
    FHeldLoops: TList<Int>;
    FLoopExcDepth: TStringList;  { FExcDepth at each enclosing loop's entry —
                                   break/continue unwind to it }
    FDynLocals:   TStringList;   { dyn-array locals — released at scope exit }
    FRecLocals:   TStringList;   { record locals; Objects = TRecordTypeDesc }
    { BY-VALUE record parameters of the routine being emitted.  The semantic
      pass marks EVERY record param IsVarParam=True ("records pass by reference
      at the ABI level"), so codegen needs its own record of which of those are
      really by-value in THIS backend's frame.  A >16B (shape 0) param is by
      pointer and gets a '__pptr.' slot; a shape 1/2/HFA param arrives in
      registers and is spilled INLINE with no '__pptr.' — inferring by-value
      from '__pptr.' presence therefore misclassified every small record param
      as var/out and dereferenced its value (macOS arm64 on-device crash,
      2026-07-23).  Membership here is the explicit answer. }
    FByValRecParams: TStringList;
    FRefLocals:   TStringList;   { 'reference to' closure locals — the Env half
                                   (+8) is _ClassRelease'd at scope exit (arkRefEnv) }
    FGlobalSize:  TDictionary<string, Int>;  { bss size per global }
    FFloatNames:  TStringList;   { program-level float globals (parallel
                                   subset of FGlobalNames' world) }
    FNoRecvHold: Boolean;    { a raise operand is being lowered: its
                               deferred releases are never flushed, so no
                               receiver is held there }
    FPendingRelCount: Int;   { live statement-scoped deferred class
                                   releases (BUG-048/BUG-049) — also the next
                                   free _pendrel.N slot index }
    FPendingRelSyms: array of string;
    { non-nil: the slot holds the ADDRESS of an aggregate of this type (a
      static-array result scratch) whose managed content the flush releases }
    FPendingRelTypes: array of TTypeDesc;
    FPendRelSlots: Int;      { _pendrel.N slots this frame has (grows) }
                                 { the RTL release routine for each live
                                   _pendrel.N slot (_ClassRelease or
                                   _DynArrayRelease) }
    FPendRelUsed: Boolean;       { this frame deferred a release: its
                                   _pendrel slots are zeroed at entry }
    FIndirectSlot: string;       { VIRT_INDIRECT: frame slot holding the
                                   address of the procedural value to call }
    { A constructor call whose instance EmitCall allocates once the
      arguments are evaluated (EmitCtorBodyCall sets these, EmitCall takes
      them on entry): FCtorAllocPending; FCtorAllocClass, the class to
      allocate, or nil for a class reference whose typeinfo value sits in
      the receiver's place; FCtorAllocSym, its mangled name; FCtorAllocLine,
      the leak tracker's line; FCtorAllocSlot, the frame slot the unwind
      tables cover while the constructor runs. }
    FCtorAllocPending: Boolean;
    FCtorAllocClass: TRecordTypeDesc;
    FCtorAllocSym: string;
    FCtorAllocLine: Int;
    FCtorAllocSlot: string;
    FSetSlotsUsed: Int;      { the large-set slots in use (NewSetSlot) }
    FJArgN: Int;             { counter for '__jarg.<n>' jumbo-set
                                   argument snapshots }
    { Rec.Arr[I] := V on a dynamic-array field: the statement whose index
      was evaluated and range-checked BEFORE its value, and the slot holding
      that checked index (EmitFieldElemAddrToX0 reloads it) }
    [Unretained] FFieldIdxStmt: TFieldAssignment;
    FFieldIdxSlot: string;
    { the field write whose class receiver expression was evaluated first,
      once (MakeObj().Arr[I] := V), and the slot holding it }
    [Unretained] FFieldRecvStmt: TFieldAssignment;
    FFieldRecvSlot: string;
    { the field write whose receiver EmitFieldRecvFirst has evaluated }
    [Unretained] FPtrReady: TPointerWriteStmt; { the pointer write whose pointer is
                              prepared (EmitElemWriteByAddress) }
    [Unretained] FFieldReadyStmt: TFieldAssignment;
    { what the NEXT dynamic-array index check releases before it raises:
      an owned value parked for a store (A[I] := V where V shrank A).
      FRngFailLoad loads it into FRngFailReg; then FRngFailSym is called on
      it, or the managed fields of FRngFailRec are released at it }
    { a field-array store's owned parked value, armed by
      EmitFieldElemAddrToX0 just before its own index check }
    FFieldArmSet: Boolean;
    FFieldArmRec: Boolean;
    [Unretained] FFieldArmElem: TTypeDesc;
    FRngFailLoad: string;
    FRngFailReg: string;
    FRngFailSym: string;
    [Unretained] FRngFailRec: TRecordTypeDesc;
    { set: the armed value was copied to this frame slot, and every check
      until DisarmRngFailRelease releases it from there (the checks a
      relocated base or receiver emits run at unknown stack depths) }
    FRngFailSlot: string;
    { A[I] := V on a named dynamic array: the write whose element address,
      parked before V is evaluated, EmitElemStoreStacked re-derives after V
      (V may resize or replace the array), and the slot holding its index.
      Or a field write that FieldAddrAfterValue names, whose field address
      is formed again }
    [Unretained] FElemRefresh: TASTStmt;
    FElemRefreshIdx: string;
    { '__opnd.<n>' park slots in use by the string operators being emitted
      (unwind design D4: an operand held across a later call lives at a
      fixed x29 offset the unwind tables can name, not in an sp push) }
    FOpndTop: Int;
    { Parts of a var argument's path evaluated in the argument's turn
      (PreEvalVarParts): the node and the frame slot that holds its value,
      which EmitExprToX0 reads in its place.  Not owned. }
    FPreNodes: TObjectList;
    FPreNodeSlots: TStringList;
    { a call result, which the statement holds to its end: each read adds
      the reference that the code reading a call result releases }
    FPreNodeHand: TList<Boolean>;
    FStrTransTop: Int;       { '__strtrans.<n>' park slots in use by the
                                   calls currently being emitted -- a call
                                   nested in an argument parks ABOVE its
                                   enclosing call's slots }
    FFretN: Int;             { counter for '__fret.<n>' closure-result
                                   scratch slots (one per call site) }
    FCurEnvCaptured: TStringList; { borrowed: the current routine's
                                   EnvCaptured -- names living in a PACKED env
                                   field rather than an 8-byte frame slot }
    FEnvPacked: TStringList;     { owned: EnvCaptured + BlockEnvCaptured -- every
                                   name living in a PACKED env, when a routine
                                   has block envs (FCurEnvCaptured points here) }
    { owned: the current routine's locals something besides their own slot
      can reach (CollectReachableLocals) -- never appended to in place }
    FAppendReach: TStringList;
    FEnvCaps: TStringList;       { owned: CapturedVars + EnvCaptured merged for
                                   a routine with a closure env (FCapturedVars
                                   points here while it is emitted) }
    FHandlerVars: TStringList;   { owned: one entry per open exception
                                   handler, innermost last -- the variable it
                                   binds, '' for none; HANDLER_ROUTINE_MARK
                                   opens each routine's own run }
    FParentPacked: TStringList;  { borrowed: while an enclosing routine's
                                   nested routines are emitted, every name
                                   that lives in a PACKED env of that routine
                                   or one further out }
    FFrameVarParams: TStringList; { the current routine's own var/out params
                                   (their slot holds the caller's address) }
    FCapVarParams: TStringList;  { names, among the current routine's
                                   captures, that are TRUE var/out params of
                                   the routine that owns them: their '_cap.'
                                   slot holds the address of a slot that holds
                                   the CALLER's address (one deref further).
                                   A by-value record param is inline in its
                                   owner's frame, so it is not listed --
                                   IsVarParam on a field access cannot tell
                                   the two apart.  Filled by the frame setup. }
    FCapturedVars: TStringList;  { names captured from an enclosing routine
                                   while emitting a nested routine (leg 17).
                                   Each captured var V has a hidden leading
                                   pointer param spilled to a '_cap.V' frame
                                   slot holding &V; reads/writes/address-of of
                                   V redirect through that slot.  Nil outside a
                                   capturing nested routine.  Mirrors the x86-64
                                   backend's FCapturedVars. }

    function  NewLabel(const APrefix: string): string;
    { True when AName is captured from an enclosing routine in the current
      nested routine (accessed via its hidden '_cap.<Name>' pointer slot). }
    function  IsCaptured(const AName: string): Boolean;
    function  IsCapturedVarParam(const AName: string): Boolean;
    function  UsesCapSlot(const AName: string): Boolean;
    { x-reg := the storage address of a procedural variable named AName: a
      frame/global slot, a var param's pointee, or a capture's target }
    procedure EmitProcVarAddr(const AReg, AName: string);
    { True when RecordName is a BY-VALUE record param (its inline copy lives in
      the ParamName slot, so its address is EmitSlotAddr, NOT EmitLoadSlot).
      The semantic pass flags EVERY record param IsVarParam=True (records pass
      by reference at the ABI level), so codegen keeps its own explicit record
      of which ones are really by-value — FByValRecParams, filled by the frame
      setup.  A >16B (shape 0) param arrives by pointer and the prologue
      memcpies it into the inline slot; a shape 1/2/HFA param is spilled inline
      straight from its argument registers.  Either way the slot ends up
      holding the value, which is what distinguishes it from a true var/out
      param whose slot holds the caller's address. }
    function  IsByValueRecordParam(const AName: string): Boolean;
    { Load into AReg the ADDRESS of a plain (Base=nil) record lvalue named
      AName, given its resolved IsVarParam flag.  A TRUE var/out record param's
      slot holds the caller's address (one deref → EmitLoadSlot); a by-value
      record param and a local/global record hold the value inline (address is
      EmitSlotAddr).  Centralises the '__pptr.' discriminator so every
      field-store/read arm agrees. }
    procedure EmitRecordBaseAddr(const AReg, AName: string; AIsVarParam: Boolean);
    { True when a string ARG expression is a BORROWED aliasable source — a
      param read (const or by-value), a global, an implicit-Self field, or a
      captured local — that must be PINNED (_StringAddRef before / _StringRelease
      after) when handed to a by-value or const string param.  The callee's
      by-value param does entry-retain/exit-release, so if the borrowed source's
      liveness across the call is not guaranteed by a stable owning slot, the
      callee's exit-release can drop it one too many and free it mid-flight.
      Mirrors the x86-64 ConstStrShape / QBE ConstArgMode camPin classification.
      A plain owned local also pins when the callee signature carries a var/out
      string param (the F(L, L) alias hazard), via APinPlain. }
    function  IsPinnedBorrowedStrArg(AArg: TASTExpr; APinPlain: Boolean): Boolean;
    { True for an argument that a call to its right could free while the
      argument waits on the stack: a class, interface or dynamic array it
      does not own, read from anywhere but a local of this routine that
      nothing else reaches }
    function  PinsArg(AArg: TASTExpr): Boolean;
    { A var argument whose address goes through more than a variable, ahead
      of an argument that may call: what its path reads (indexes, call
      results, pointers) is evaluated in its turn into slots, and EmitCall
      forms its address after the last argument, so that it points into
      what the later arguments left (P(DA[I(1)], Grow()) wrote into a
      freed block) }
    procedure PreEvalVarParts(AExpr: TASTExpr; AWrite: Boolean);
    { The checks of the indexes in APlace, whose parts are evaluated, ahead of
      the index AIndex that follows it and may call (ADR-0134: a multi-level
      write checks each level as it is reached). }
    procedure CheckPlaceBefore(APlace, AIndex: TASTExpr);
    procedure CheckPlace(APlace: TASTExpr);
    { ... for a pointer or an object on the way.  With AWrite, the place is one
      an assignment writes: what makes no call is read after the value, and
      only its indexes are evaluated now. }
    procedure PreEvalPathValue(AExpr: TASTExpr; AWrite: Boolean);
    procedure PreEvalNode(AExpr: TASTExpr);
    { Drops the parts evaluated since FPreNodes held AMark entries. }
    procedure DropPreNodes(AMark: Int);
    { Retains the object or dynamic array in x0, which is kept. }
    procedure EmitAddRefKeepX0(AType: TTypeDesc);
    { True when AParams has any var/out string param (the F(const A; var B)
      alias hazard that forces a plain-local source to pin). }
    function  ParamsHaveVarString(AParams: TObjectList): Boolean;
    { A state the front end and the other lowerings rule out -- a compiler
      bug, not a missing feature, so it says so instead of "not yet lowered". }
    procedure InternalError(const AWhat: string; ANode: TASTNode);
    { A float-returning call that reached the INTEGER emitter.  The integer
      emitter carries a float only as raw bits, and only for a form that has
      them (a variable, a field); a call leaves its result in d0 / s0, and a
      consumer that needs a float evaluates it with EmitExprToD0OrConvert.
      The consumer that did not -- an open-array literal's element store --
      is fixed; arriving here means another one. }
    procedure FloatCallInIntegerContext(const AForm: string; ANode: TASTNode);

    { ---- frame + operands ---- }
    procedure AddIntfLocal(const AName: string);
    procedure AddLocal(const AName: string; ASize: Int);
    procedure DbgBeginFunc(const ASymbol: string);
    { name ADecl's enclosing routine on its facts entry (nested routines) }
    procedure DbgSetParent(ADecl: TMethodDecl);
    procedure DbgRecordSlot(const AName: string; AOffset: Int);
    procedure DbgMarkParams(ADecl: TMethodDecl);
    function  DbgOuterVarType(const AName: string): TTypeDesc;
    procedure DbgStmtLabel(AStmt: TASTStmt);
    procedure DbgEndFunc;
    function  IsLocal(const AName: string): Boolean;
    { Deferred class-release (BUG-048): reserve the initial PENDREL_SLOTS
      frame slots, record a base pointer (in x0) for release at statement end
      (growing the pool when it is full), and flush the pending releases back
      down to a saved mark. }
    procedure ReservePendRelSlots;
    function StrTransSlot(AIdx: Int): string;
    function OpndSlot(AIdx: Int): string;
    function UnwStrOpndOpen(AExpr: TASTExpr; const ASlot: string): Int;
    procedure UnwStrOpndClose(var AHandle: Int);
    { Construct an instance and run constructor AMethod on it with AArgs.
      The arguments are evaluated first and the instance allocated only
      then, just before the call, so an argument that raises leaves no
      instance whose constructor never ran for the unwind walk to destroy
      (BUG-20261219-unwind-stale-temp).  AClass <> nil: allocate that class
      (ASym its mangled name); AClass = nil: x0 holds a class reference's
      typeinfo value, built by _ClassCreate.  The new instance, holding the
      call's owned reference, is left in x0. }
    procedure EmitCtorBodyCall(AMethod: TMethodDecl; AArgs: TObjectList;
      AClass: TRecordTypeDesc; const ASym: string; ALine: Int);
    { x0 := a new instance of AClass at refcount 1, vtable installed and
      registered with the leak tracker }
    procedure EmitStaticClassAlloc(AClass: TRecordTypeDesc; const ASym: string;
      ALine: Int);
    { x0 := a new instance built by _ClassCreate from the typeinfo value in
      x0, registered with the leak tracker }
    procedure EmitDynamicClassCreate(ALine: Int);
    { TObject.AfterConstruction on the new instance in x0, left there.
      ADynamic: the runtime class is not known here (a class reference),
      so the call goes through the instance's vtable; otherwise AClass IS
      the runtime class and its override, if any, is called directly. }
    procedure EmitAfterConstruction(AClass: TTypeDesc; ADynamic: Boolean);
    function UnwRecArgOpen(AArg: TASTExpr): Int;
    function UnwClassSlotOpen(const ASlot: string): Int;
    function UnwShadowOpen(AKind: Int): Int;
    { A call has just returned an owned result of AType, and the caller is
      about to release arguments or a receiver, whose destructors may raise:
      the result is the frame's until that is done.  It is in x0, in frame
      slot ADest, or (ADest empty) in the buffer at sp + ASpOff.  Every result
      register is kept.  -1: nothing owned; UnwStrOpndClose ends it, and the
      caller drops the slots taken above FOpndTop. }
    function UnwResultOpen(AType: TTypeDesc; const ADest: string;
      ASpOff: Int): Int;
    { Release the object in ASlot, an owned receiver whose call has returned a
      result of AType: every register the result can occupy is kept. }
    procedure EmitOwnedRecvRelease(const ASlot: string; AType: TTypeDesc;
      const ADest: string; ASpOff: Int);
    function UnwStrKindOf(AExpr: TASTExpr): Int;
    function NextIntArgDest(var ANInt, AStackOff: Int): string;
    function IsOwnedClassOperand(AExpr: TASTExpr): Boolean;
    procedure EmitReleaseParkedClass;
    procedure DeferNativeClassRelease;
    function  DeferAggRelease(AType: TTypeDesc): Boolean;
    procedure DeferNativeRelease(const AReleaseSym: string);
    { The string or object a PChar()/Pointer() cast reinterprets, in x0,
      when a call returned it: released at the statement end, as
      GetS()[I]'s string is, so the pointer is good for the statement
      (BUG-20261222-pointer-cast-transient-leak: it leaked).  x0 is kept. }
    procedure DeferCastOperandRelease(AOperand: TASTExpr);
    procedure FlushNativePendingReleases(AMark: Int);
    { The release code of pending slot AIdx, for a flush or for a way out }
    procedure EmitPendingRelease(AIdx: Int; ALeaving: Boolean);
    { Exit leaves the enclosing statements without reaching their flush: a
      for-in holds the base its collection was read off for the whole loop.
      Releases every slot from AMark up, which stay pending for the code
      after the Exit. }
    procedure EmitLeavePendingReleases(AMark: Int);
    procedure EmitPendRelSlotsZero;
    { Load a captured var's field-access base / method receiver through its
      hidden '_cap.' slot (leg 19).  Returns True when AName was captured. }
    function  EmitCapturedBase(const AReg, AName: string;
      AWantValue, AIsVarParam: Boolean): Boolean;
    { Load/store x-register <-> local slot / global (int-family only). }
    procedure EmitLoadSlot(const AReg, AName: string);
    procedure EmitStoreSlot(const AReg, AName: string);
    { An exception handler's variable into x0, and AReg (not x9) into it:
      through its '_cap.' pointer when a closure captured it }
    procedure EmitLoadHandlerVar(const AName: string);
    procedure EmitStoreHandlerVar(const AReg, AName: string);
    { Store AValReg through the ADDRESS in AAddrReg using the exact width of
      AType — for storage that is only as wide as its declared type (a var/out
      param's target, a field, an array element), where a full 64-bit store
      would clobber the bytes that follow. }
    procedure EmitStoreByWidth(const AValReg, AAddrReg: string;
      AType: TTypeDesc);
    { Re-widen a NARROW variable's slot after a callee wrote only the declared
      width into it through a var/out parameter.  See the call site in EmitCall. }
    procedure EmitNormaliseNarrowSlot(const AName: string; AType: TTypeDesc);
    { re-extend x0, read 64-bit from a slot, from AType's width and sign }
    procedure EmitWidenNarrowX0(AType: TTypeDesc);
    { Address of a variable's storage (record base / slot address). }
    procedure EmitSlotAddr(const AReg, AName: string);
    procedure PromoLoopEnter();
    function PromoMove(const AReg, AName: string; AStore: Boolean): Boolean;
    { An integer operand that loads into any register with no code that can
      run or write: a literal, an integer constant, or a variable living in
      a pool register or a whole (8-byte) frame slot of its own. }
    function IsIntLeaf(AExpr: TASTExpr): Boolean;
    { A leaf that is promoted: no code but this routine's own can write it. }
    function IsPromotedLeaf(AExpr: TASTExpr): Boolean;
    { Loads the leaf AExpr (IsIntLeaf) into AReg, as EmitExprToX0 would
      into x0. }
    procedure EmitIntLeafTo(AExpr: TASTExpr; const AReg: string);
    { The pool register of a promoted leaf (IsPromotedLeaf). }
    function PromotedLeafReg(AExpr: TASTExpr): string;
    { The kinds an operator computing in 32 bits into a promoted target
      leaves exactly as the 64-bit operator and EmitNarrowX0 would. }
    function Narrow32Fusable(AType: TTypeDesc): Boolean;
    procedure EmitPromoSaveRestore(AStore: Boolean);
    procedure PromoScanBody(const ABody: string);
    procedure PromoLoopLeave();
    { Records which names of ADecl (symbol ASym) would be promoted. }
    procedure PromoDecide(ADecl: TMethodDecl; const ASym: string);
    procedure EmitNarrowReadAddr(const AReg, AName: string);
    procedure EmitRecIdentAddr(const AReg: string; AE: TIdentExpr);
    procedure EmitRecFieldAddrToX0(AFA: TFieldAccessExpr);
    { x0 := the address a member const ARRAY access names: the data blob,
      or with a folded subscript (PropIndexExpr) the element's address }
    procedure EmitMemberConstArrayAddrToX0(AFA: TFieldAccessExpr);
    procedure EmitRecAddrToX0(AExpr: TASTExpr);
    { Evaluates ARecv (nil: nothing) for its effects only: the receiver of an
      instance property over a static var.  Clobbers what a call does. }
    procedure EmitDroppedRecv(ARecv: TASTExpr);
    procedure EmitRecCallToRret(AExpr: TASTExpr);
    function EmitRecCallToRretSlot(AExpr: TASTExpr): string;
    { a record-result scratch of ASize bytes for the statement being
      emitted: a free one of that size, else a new frame slot }
    function TakeRecScratch(ASize: Int): string;
    { return the scratches taken since AMark (a FRtmpBusy count) }
    procedure FreeRecScratch(AMark: Int);
    function FloatArgIsFloatClass(ADecl: TMethodDecl; AIdx: Int;
      AArg: TASTExpr): Boolean;
    procedure EmitRecCallFieldReadCleanup(ART: TRecordTypeDesc;
      const ATmp: string; AFieldType: TTypeDesc);
    procedure EmitRecTempFieldReleases(ART: TRecordTypeDesc;
      const ASlot: string; ASpOff: Int);
    procedure EmitPropRecvToX0(AStmt: TFieldAssignment);
    procedure EmitIndexedPropWrite(AProp: TPropertyInfo; const AOwner: string;
      AOwnerDesc: TTypeDesc; AVSlot: Int; AIndex, AValue: TASTExpr;
      AStmt: TASTStmt);
    procedure EmitSubscriptPropRecvToX0(AStmt: TStaticSubscriptAssign);
    { Materialise an anonymous-method literal into its hidden 16-byte value slot
      (Code at +0, Env at +8) and leave the slot ADDRESS in x0 — the fat value
      is used by reference (leg 38).  For a capture-free literal Env is nil. }
    procedure EmitAnonValueToSlot(AME: TAnonMethodExpr);
    procedure EmitAnonValueInto(AME: TAnonMethodExpr; const ASlot: string);
    procedure EmitAnonValueAtX9(AME: TAnonMethodExpr);
    procedure EmitFatPtrAssign(AAsgn: TAssignment);
    function  IsFatLValue(AExpr: TASTExpr): Boolean;
    procedure EmitLValueAddrToX0(AExpr: TASTExpr);
    { x0 := the object a [Weak] slot names (IsWeakSlotRead), read through
      _WeakLoad and held to the end of the statement; nil when the slot is
      empty or its object is being destroyed. }
    procedure EmitWeakLoadToX0(AExpr: TASTExpr);
    function  IsStaticArrayValueCast(AExpr: TASTExpr): Boolean;
    procedure EmitStrByteAddrToX0(AIndex: TASTExpr; AStrSlot: TASTExpr;
      ACharField: TFieldAccessExpr; ABorrowed: Boolean);
    procedure EmitFatPairToX0X1(AExpr: TASTExpr; ATarget: TTypeDesc);
    function  EmitFatSourceAddrToX0(AExpr: TASTExpr; ATarget: TTypeDesc): Boolean;
    procedure EmitForInArrayBase(AStmt: TForInStmt; const ATmp: string);
    procedure EmitForInVarAddr(const AReg: string; AStmt: TForInStmt);
    procedure EmitFatTargetAddr(const AReg: string; AAsgn: TAssignment);
    procedure EmitParenlessCtor(AFA: TFieldAccessExpr);
    { x0 := the class reference a metaclass-dispatched constructor runs on:
      the receiver expression's value, or the named variable's (through a
      var parameter's address, or a captured variable's storage) }
    procedure EmitMetaclassRecvToX0(const AName: string; AObjExpr: TASTExpr;
      AIsVarParam: Boolean);
    procedure EmitSetIncludeExclude(ACall: TProcCall; AInclude: Boolean);
    procedure EmitFatFieldStoreStacked(AFld: TFieldInfo; AValueExpr: TASTExpr);
    function  EmitClosureResultToTemp(AExpr: TASTExpr; out ATmp: string): Boolean;
    function  EmitClosureResultCall(ACallDecl: TMethodDecl; const AName: string;
      AArgs: TObjectList): string;
    procedure EmitEnvPrologue(ADecl: TMethodDecl);
    procedure EmitVarDeclStmt(AStmt: TVarDeclStmt);
    function  IsEnvCaptured(const AName: string): Boolean;
    procedure EmitCapturedLoad(AIdent: TIdentExpr);
    procedure EmitEnvCleanupFn(AEnv: TRecordTypeDesc);
    { Invoke a closure/method-pointer fat value whose ADDRESS is in AAddrReg:
      load Code, pass Env as the hidden first arg (x0), the visible args in
      x1.., blr.  Result in x0/d0 per the callee's return type. }
    { FuncPtrExpr(args): call through the procedure pointer an arbitrary
      expression yields (Fns[I](), GetFn()(X)).  Result in x0 / d0, or for
      an aggregate in ASret / the sp buffer at ASretSpOff, as for EmitCall. }
    procedure EmitIndirectFuncCallExpr(AExpr: TIndirectFuncCallExpr;
      const ASret: string = ''; ASretSpOff: Int = SRET_NO_BUF);
    { ASretDest / ASretSpOff: where a record result goes, as for EmitCall }
    procedure EmitFatPtrCall(const AAddrReg: string; AProcType: TProceduralTypeDesc;
      AArgs: TObjectList; AIsFat: Boolean = True;
      const ASretDest: string = ''; ASretSpOff: Int = SRET_NO_BUF);
    procedure EmitProcFieldAddr(const AObjectName: string; AObjExpr: TASTExpr;
      AIsVarParam, AImplicitSelf: Boolean; AReceiver: TTypeDesc;
      AField: TFieldInfo; ANode: TASTNode);
    { Run a builtin function call whose result nobody consumes, releasing an
      owned managed result. }
    procedure EmitDiscardedBuiltinCall(ACall: TASTExpr);
    procedure EmitDiscardedProcResult(APT: TProceduralTypeDesc);
    procedure EmitProcFieldCall(const AObjectName: string; AObjExpr: TASTExpr;
      AIsVarParam, AImplicitSelf: Boolean; AReceiver: TTypeDesc;
      AField: TFieldInfo; AArgs: TObjectList; ANode: TASTNode;
      const ASretDest: string = ''; ASretSpOff: Int = SRET_NO_BUF);
    procedure EmitProcFieldCallExpr(AExpr: TASTExpr; const ASretDest: string;
      ASretSpOff: Int = SRET_NO_BUF);
    { Release an owned-transient STRING value in x0 by shape, mirroring
      EmitCall's post-call disposal: a concat/rc=0 unowned transient
      (ArcExprIsUnownedStrTransient) needs AddRef+Release (0->1->0 frees once);
      an rc=1 owned transient needs a bare Release.  Used after a property
      setter borrows the value (leg 36); the rc=0 pin half moved BEFORE the
      call (BUG-20260722-arm64-propsetter-pin-after-call). }
    procedure EmitOwnedStrTransientRelease(AValueExpr: TASTExpr);
    procedure EmitOwnedStrTransientPin(AValueExpr: TASTExpr);
    procedure EmitFieldAssign(AStmt: TFieldAssignment);
    { Rec.Field[Index] := value where Field is an array-typed field (leg 12).
      Computes the element address (field data pointer + index*elemsize) and
      stores the value with the ARC discipline of the element type — the same
      element-store logic as EmitStaticElemAssign, sourcing the array from a
      record field slot instead of a plain variable. }
    procedure EmitFieldElemAssign(AStmt: TFieldAssignment);
    { What a field write's receiver expression runs, ahead of the index and the
      value: a class receiver as a whole, held to the end of the statement; of
      a record place its calls, indexes and pointers (PreEvalVarParts). }
    procedure EmitFieldRecvFirst(AStmt: TFieldAssignment);
    procedure EmitFieldElemAssignBody(AStmt: TFieldAssignment);
    { Compute the address of Rec.Field[Index] into x0 — called AFTER the value
      expression is materialised so a value that reallocates the field's
      dyn-array cannot leave a stale data pointer. }
    procedure EmitFieldElemAddrToX0(AStmt: TFieldAssignment; AElem: TTypeDesc;
      AIsDyn: Boolean; ALow: Int);
    { x0 := the address of the field AStmt writes (Rec.Field, Obj.Field,
      A.B.Field, FInner.Field): the receiver per its shape plus the field's
      offset.  An owned receiver's release is deferred to the statement end. }
    procedure EmitFieldAssignSlotAddrToX0(AStmt: TFieldAssignment);

    { ---- expression lowering (result in x0) ---- }
    procedure EmitExprToX0(AExpr: TASTExpr);
    procedure EmitAddSubImm(const AOp, ADst, ASrc: string; AImm: Int);
    { Emits ALine as two or three instructions, and returns True, when it is
      an add, sub, load or store with an offset the instruction has no room
      for. }
    function EmitFarOffset(const ALine: string): Boolean;
    procedure EmitPushX0;
    procedure EmitPopTo(const AReg: string);
    procedure EmitArcSwapAt(const AAddrReg, ARelSym: string;
      AOff: Int = 0);
    procedure EmitArcSwapSlot(const AName, ARelSym: string);
    procedure EmitArcClearAt(const AAddrReg, ARelSym: string);
    procedure EmitArcClearSlot(const AName, ARelSym: string);
    procedure EmitAggCopyReleaseOld(AType: TTypeDesc);
    procedure EmitPairSwapAt(const AAddrReg: string; AOff, ARefOff: Int);
    procedure EmitIntLiteral(const AReg: string; AValue: Int64);
    { Float expression lowering (result in d0). }
    procedure EmitFloatConstToD0(const ALit: string; ASingle: Boolean);
    procedure EmitExprToD0(AExpr: TASTExpr);
    { Float-context operand: floats via EmitExprToD0, integers via
      EmitExprToX0 + scvtf widening. }
    procedure EmitExprToD0OrConvert(AExpr: TASTExpr);
    { AExpr as a genuine Single in s0; its double image in d0 when ASingle }
    procedure EmitExprToS0(AExpr: TASTExpr);
    procedure EmitExprToD0As(AExpr: TASTExpr; ASingle: Boolean);
    procedure EmitClampToInt64(const AReg: string);
    procedure EmitX0ToFloat(AType: TTypeDesc; ASingle: Boolean);
    procedure EmitSingleResultRounding(AExpr: TASTExpr);
    function  IsFloatExpr(AExpr: TASTExpr): Boolean;
    { Ownership of a string value in x0: ArcExprOwnsRef plus concat — this
      backend consumes concat's +1 directly instead of the deferred
      transient-release machinery the mature backends use (a concat result
      here is always consumed exactly once by its statement). }
    procedure EmitStrDisposeX0(AExpr: TASTExpr);
    procedure EmitFloatLitSection;
    procedure EmitStrLitAddr(AValue: string);
    { --debug: register the new instance in x0 with the leak tracker
      (_LeakTrackerRegister(obj, className, unitName, line)), keeping x0.
      ATypeinfoReg names a register holding the class's typeinfo, or is ''
      to address ATypeinfoSym; the class-name pointer sits at typeinfo+16. }
    procedure EmitLeakTrackerRegister(const ATypeinfoReg, ATypeinfoSym: string;
      ALine: Int);
    { Emit the RHS of a BYTE store (strb) into x0 as a raw ordinal.

      Chr(N) must NOT be lowered through the normal _Chr call here: Chr returns
      a heap string POINTER, and a following strb would store the low byte of
      that pointer instead of N — the classic "P[I] := Chr(N)" garbage bug that
      QBE and x86-64 both short-circuit.  The same trap applies to a
      single-character string literal, whose normal lowering yields the
      literal's data ADDRESS.  Both fold to the ordinal directly; anything else
      evaluates normally. }
    procedure EmitStrLen(const AReg: string);
    procedure EmitByteRhsToX0(AValueExpr: TASTExpr);
    { Advance the base pointer in AReg from Self across an implicit-Self
      intermediate field (Self.FIntermediate.Member).  If FIntermediate is an
      embedded RECORD, its bytes live inside the instance, so add its offset.
      If it is a CLASS reference (a pointer), LOAD the pointer at that offset
      and continue from the pointee.  Passing the record's kind unconditionally
      as "add" miscompiled every Self.<classfield>.<member> access — the class
      field was treated as embedded and its offset added instead of derefed
      (macOS arm64, 2026-07-23). }
    procedure EmitImplicitBaseStep(const AReg: string; ABaseInfo: TFieldInfo);
    function  AsmEscape(const AValue: string): string;
    { Box one 'array of const' element as a 16-byte TVarRec (VType byte at +0,
      VValue at +8) at [sp, #AOffset].  AOffset is sp-relative and stable
      across the element evaluation (no net sp change).  Mirrors x86-64
      EmitConstArrayLiteral's per-element boxing. }
    procedure EmitConstArrayElemToVarRec(AElem: TASTExpr; AOffset: Int);
    { Evaluate a condition/selector/operand expression to x0 and flush any
      class-field-on-transient bases it deferred, so the borrowed field value
      is consumed and its transient released within this evaluation — the
      result (in x0) is preserved across the flush.  Used at loop conditions
      (per iteration), if/case/raise operands (BUG-049). }
    procedure EmitCondToX0Flushed(AExpr: TASTExpr);

    { ---- statements ---- }
    procedure EmitStmt(AStmt: TASTStmt);
    procedure EmitStmtBody(AStmt: TASTStmt);
    procedure EmitStmtList(AStmts: TObjectList);
    procedure EmitAssignment(AAsgn: TAssignment);
    procedure EmitProcCallStmt(ACall: TProcCall);
    procedure EmitWrite(ACall: TProcCall; ANewline: Boolean);
    procedure EmitIf(AStmt: TIfStmt);
    procedure EmitWhile(AStmt: TWhileStmt);
    function  NewExcFrameSlot: string;
    procedure EmitExcPrologue(const AFrameSlot, AExcLbl, ATryLbl: string);
    procedure EmitExcUnwindTo(ATargetDepth: Int);
    procedure EmitTryFinally(AStmt: TTryFinallyStmt);
    procedure EmitTryExcept(AStmt: TTryExceptStmt);
    procedure EmitStaticElemAssign(AStmt: TStaticSubscriptAssign);
    { Store AValue into the element whose address is parked on the stack
      top, dropping the park (see the body for the ARC discipline). }
    procedure EmitElemStoreStacked(AElem: TTypeDesc; AValue: TASTExpr;
      ANode: TASTNode);
    { x0 := the data pointer of the named dynamic array AStmt writes (a
      field of Self, a captured, local, var-parameter or global array) }
    procedure EmitDynNamedBaseToX0(AStmt: TStaticSubscriptAssign);
    { arm the next index check to release the owned value of element type
      AElem parked at [sp, #AOff] (its second word at +8) if it raises;
      AOwnedRec: a record value whose +1 fields sit at the parked address }
    procedure ArmRngFailRelease(AElem: TTypeDesc; AOff: Int; AOwnedRec: Boolean);
    procedure DisarmRngFailRelease;
    { as ArmRngFailRelease, then copy the value to a frame slot so every
      check up to the disarm releases it }
    procedure ArmRngFailReleaseSticky(AElem: TTypeDesc; AOff: Int;
      AOwnedRec: Boolean);
    { Re-derive the element address parked at [sp, #AOff] for ARef after
      its value was evaluated (x0/x1 preserved); no-op when ARef is nil }
    procedure EmitRefreshParkedElemAddr(ARef: TASTStmt;
      const AIdx: string; AElemSize, AOff: Int);
    procedure EmitRaise(AStmt: TRaiseStmt);
    procedure EmitRepeat(AStmt: TRepeatStmt);
    procedure EmitCase(AStmt: TCaseStmt);
    procedure EmitExprToX0Aux(AExpr: TASTExpr);
    procedure EmitFor(AStmt: TForStmt);
    procedure EmitForIn(AStmt: TForInStmt);
    procedure EmitForInAssignX0(AStmt: TForInStmt; AOwned: Boolean);
    { assign the record / interface value whose ADDRESS is in x0 to a for-in
      loop variable; AOwned = the value's references transfer (no retain) }
    procedure EmitForInAssignAddr(AStmt: TForInStmt; AOwned: Boolean);
    procedure EmitPointerWrite(AStmt: TPointerWriteStmt);
    { Base[I] := V as a write through the element's address, which is formed
      after V (ElemWriteByAddress) }
    procedure EmitElemWriteByAddress(AStmt: TStaticSubscriptAssign);
    procedure EmitNarrowX0(AType: TTypeDesc);
    { EmitNarrowX0 on the register AReg (x form). }
    procedure EmitNarrowReg(const AReg: string; AType: TTypeDesc);
    { The header of an immortal string literal of ALen bytes. }
    procedure EmitStrLitHeader(ALen: Int64);
    { Evaluate an integer argument the RTL takes as Int64 (a Copy, PosEx,
      Delete or SetLength count, a GetMem size) into x0, extended from its
      own width. }
    procedure EmitInt64ArgToX0(AExpr: TASTExpr);
    { Re-extend x1 from AType's width and signedness (a narrow integer). }
    procedure EmitExtendX1(AType: TTypeDesc);
    procedure EmitExtendParamReg(const ANum: string; AType: TTypeDesc);
    procedure EmitBuiltinStrCall1(AArg: TASTExpr; const ASym: string);
    procedure EmitFormatCall(AArgs: TObjectList);
    procedure EmitRecCallToSlot(AExpr: TASTExpr; const ASlot: string;
      ART: TRecordTypeDesc; ANode: TASTNode);
    procedure EmitRecCallDispatch(AExpr: TASTExpr; const ADest: string;
      ASretSpOff: Int = SRET_NO_BUF);
    { The code of the first character of string AStr in x0, 0 when it is
      empty; a string transient is disposed once the byte is read. }
    procedure EmitFirstCharToX0(AStr: TASTExpr);
    procedure EmitBuiltinStrCall2(AArg0, AArg1: TASTExpr;
      const ASym: string);
    procedure EmitExit(AStmt: TExitStmt);
    function FrameSlotInventory(ADecl: TMethodDecl): TList<TUnwSlot>;
    procedure EmitFrameSlotReleases(ASlots: TList<TUnwSlot>);
    procedure RecordUnwindSlots(ADecl: TMethodDecl; ASlots: TList<TUnwSlot>);
    function UnwAggHookPtr(AType: TTypeDesc): Int;
    procedure UnwParkOpen(AIdx: Int);
    procedure UnwParkClose(AIdx: Int; const AShape: string);
    procedure UnwPendOpen(AIdx: Int);
    procedure UnwPendClose(AIdx: Int);
    procedure EmitUnwindBlock;
    procedure EmitNestedRoutines(ADecl: TMethodDecl; AWeakBind: Boolean);
    procedure EmitFunctionDef(ADecl: TMethodDecl;
      AWeakBind: Boolean = False);
    { One emission of a routine; EmitFunctionDef runs it once, or again
      after rolling back when register promotion chose names. }
    procedure EmitFunctionDefCore(ADecl: TMethodDecl; AWeakBind: Boolean);
    { Each generic function instance's body, reporting its allocations
      under the template's declaring unit. }
    procedure EmitGenericFuncInstances(AInstances: TObjectList);
    function  StackArgSize(AArg: TASTExpr): Int;
    function  StackParamSize(APar: TMethodParam): Int;
    function  AlignTo(AValue, AAlign: Int): Int;
    function  ExtStackAlign(ASize: Int): Int;
    function  ComputeStackArgArea(ADecl: TMethodDecl; AArgs: TObjectList;
      ASelfPushed: Boolean): Int;
    function  ComputeStackArgAreaEx(ADecl: TMethodDecl; AArgs: TObjectList;
      ASelfPushed: Boolean; out ALitBase: Int;
      out ATransBase: Int; out ARecBase: Int): Int;
    function  IsRecordCallArg(AArg: TASTExpr): Boolean;
    function  IsIntfRecordCall(AExpr: TASTExpr): Boolean;
    procedure DecodeMemArg(const AEntry: string; out AOff, ASize: Int);
    procedure EmitCall(ADecl: TMethodDecl; const AName: string;
      AArgs: TObjectList; const ASretDest: string = '';
      ASelfPushed: Boolean = False; AVirtSlot: Int = VIRT_NONE;
      { >=0: the callee's x8 indirect-result buffer lives at sp+this,
        measured at OUR entry (before our own outgoing-area sub sp).  Used
        for a >16B record-returning call whose destination is a caller
        scratch buffer with no slot name, so ASretDest cannot name it. }
      ASretSpOff: Int = SRET_NO_BUF);
    { Pre-pass: register every local/param/hidden slot a routine body needs
      so the frame size is final before the prologue's sub sp. }
    procedure RegisterFrameSlots(ADecl: TMethodDecl; ABody: TBlock);
    procedure RegisterForSlots(AStmt: TASTStmt);
    { the number of hidden for-end slots RegisterForSlots gives AStmt }
    function  CountForSlots(AStmt: TASTStmt): Int;
    { emit frame AFrame's finally body inline, as at its try statement }
    procedure EmitInlineFinally(AFrame: Int);
    { a body that runs with 16 bytes pushed begins / ends (FHeldKinds) }
    procedure PushHeld(AKind: Int);
    procedure PopHeld;
    { leave for a target outside every held body begun with FBreakLbls.Count
      at or above ALoopCount (0: all of them, for Exit): drop what each
      pushed, then unwind the exception frames down to ATargetDepth }
    procedure EmitNonLocalLeave(ALoopCount, ATargetDepth: Int);
    { THE DARWIN UNDERSCORE RULE — the single seam that applies the Mach-O C
      symbol-prefix convention.  On Darwin EVERY name gets exactly one leading
      '_', with no exceptions and no attempt to classify the name first.

      That uniformity is not a simplification we chose; it is what the platform
      and QBE already do, and it is verifiable:

        Pascal Helper          -> _Helper
        Pascal _StringAddRef   -> __StringAddRef
        external 'getpid'      -> _getpid          (libSystem's real symbol)
        external '__cxa_atexit'-> ___cxa_atexit    (libSystem's real symbol)

      QBE, whose Apple target has always done this, emits exactly these names,
      so a QBE-compiled program and a natively-built RTL object agree and link.
      An earlier version of this rule skipped a name that already began with
      '_', which kept the RTL's own _StringAddRef spelled _StringAddRef; that
      disagreed with QBE's __StringAddRef and made the two object worlds
      unlinkable on macOS.  It was also non-injective (a routine 'X' beside a
      routine '_X' collapsed onto one symbol).  Both problems are artefacts of
      the skip, not of the convention.

      Because the rule needs no C-versus-Pascal discrimination, it applies to
      ADecl.ExternalName too, and TMachOLinker.BindNameOf is consequently the
      identity — names reach the linker already correctly spelled.

      Gated on the TARGET OS, not the host: linux-arm64 and freebsd-arm64 are
      real targets whose ELF output must stay byte-identical. }
    function  DarwinSym(const AName: string): string;
    { The '.section' directive for each logical section, spelled for the
      TARGET's container.  ELF names them .rodata/.data/.bss; Mach-O names them
      (segment,section) pairs, and Darwin's assembler REJECTS the ELF spelling
      outright — 'error: unknown directive'.  Our own internal assembler accepts
      either, which is exactly why this stayed hidden: every path that mattered
      went through the internal assembler, so the emitted text was only wrong for
      the EXTERNAL one.  It cost 135 e2e tests, which link native output with cc,
      and it is why fixpoint-native-internal.sh cannot run on macOS.
      Three accessors rather than one string-keyed helper so a call site cannot
      typo a section name into a silent fallthrough. }
    function  SecRodata: string;
    function  SecData: string;
    function  SecBss: string;
    { Binding directives for a DEFINITION, spelled for the target.  A weak
      definition is '.weak' alone on ELF, but Mach-O needs '.globl' AND
      '.weak_definition' for the same symbol — '.weak' is not a directive the
      Darwin assembler knows at all.  Routed through here so no site has to
      remember that, and so the ELF output stays byte-identical. }
    procedure EmitWeakDef(const ASym: string);
    procedure EmitGloblDef(const ASym: string);
    { Emit a call to a fixed, hand-named symbol — an RTL routine (_StringAddRef)
      or a libc function (memcpy).  Routing every such site through here keeps
      the ~240 hard-coded call targets in this unit target-independent: the
      platform prefix is applied once, here, instead of being baked into each
      literal. }
    procedure EmitCallSym(const AName: string);
    { The metadata symbol families.  Each is the SINGLE source of truth for its
      spelling so a definition and every reference cannot drift — the lesson
      TypeinfoSymFor already records, applied to the other three. ABase is a
      ClassSym result (already unit-prefixed and mangled). }
    function  TypeinfoSym(const ABase: string): string;
    function  VtableSym(const ABase: string): string;
    function  ImpllistSym(const ABase: string): string;
    function  FieldCleanupSym(const ABase: string): string;
    function  RoutineSym(ADecl: TMethodDecl; const AName: string): string;
    function  GlobalSym(const AName: string): string;
    function  ItabBaseName(const AName: string): string;
    function  IsSymTableVar(const AName: string): Boolean;
    procedure RegisterGlobalInit(const ASym: string; AVD: TVarDecl);
    { AAPCS64 record-return shape for ARec: 0 = sret via x8, 1 = x0,
      2 = x0:x1 memory image, 3/4 = HFA of N Doubles in d0..d(N-1)
      (encoded as 100+N).  Derived from the shared classifier; the
      register choice is this leaf's per-CPU step. }
    function  TypeinfoSymFor(const ATypeName: string): string;
    procedure EmitArrayConstData(ABlock: TBlock);
    { The data of one array or large set constant, under label ALbl. }
    procedure EmitConstBlob(ACD: TConstDecl; const ALbl: string);
    { The data of the constants in FBodyConsts, which it empties. }
    procedure EmitBodyConstData;
    procedure EmitAttrTables(ACD: TClassTypeDef; const ACSym: string;
      out AAttrsRef, AMethAttrsRef: string);
    { methods.<C>: the PUBLISHED-method table referenced by typeinfo[3] —
      count then (name, code, param-sig-or-0) triples, the layout
      runtime.arc's _MethodAddress walks. }
    procedure EmitMethodsTable(ACD: TClassTypeDef; const ACSym: string;
      out AMethodsRef: string);
    { x0 := a fresh dynamic array holding the literal's elements (+1). }
    procedure EmitDynArrayLiteral(AExpr: TArrayLiteralExpr);
    procedure EmitSmallSetLiteral(AExpr: TArrayLiteralExpr);
    procedure EmitJumboSetOp(ABE: TBinaryExpr);
    procedure EmitJumboSetLiteral(AExpr: TArrayLiteralExpr);
    { The name of a frame slot for the bitmap of a large set, the value of a
      literal or an operator.  Each use in a statement gets its own, since an
      operand must outlive the evaluation of the others; EmitStmt gives the
      slots of a statement back, so the next one uses them again.  A slot is
      never taken by lowering sp: an operator can sit inside a loop, and the
      stack grew with every iteration. }
    function  NewSetSlot: string;
    function  IsJumboSetType(AType: TTypeDesc): Boolean;
    procedure EmitStaticElemAddr(ASub: TStringSubscriptExpr);
    { x0 := address of the inline storage of a STATIC-array-valued
      expression (a variable, a field, an element of an outer array, P^) }
    procedure EmitArrayStorageAddr(AExpr: TASTExpr);
    procedure EmitDynElemAddr(ASub: TStringSubscriptExpr);
    { x0 := address of an ELEMENT of an array-typed FIELD (leg 20):
      @Obj.Arr[I] / @Self.Arr[I] / @Rec.Arr[I].  The field access carries
      IsArrayAccess with the index in PropIndexExpr.  A static-array field is
      inline at base+offset (no deref); dyn/open-array fields deref the data
      pointer first. }
    procedure EmitFieldElemAddr(AFAE: TFieldAccessExpr);
    procedure EmitElemLoad(AElem: TTypeDesc);
    { EmitElemLoad from the address in ABase (x form) rather than x0. }
    procedure EmitElemLoadFrom(const ABase: string; AElem: TTypeDesc);
    function  AggHasManaged(AType: TTypeDesc): Boolean;
    { An aggregate handled as plain inline bytes -- a jumbo set, or a static
      array of unmanaged elements.  Its value evaluates to an ADDRESS; a
      by-value parameter arrives as a pointer and is copied into the callee's
      own slot (prologue pass 2); a result goes through the caller's x8
      buffer, Result living inline in the frame and copied out at exit.  C
      cannot pass or return an array by value, so for static arrays this is
      a Blaise-internal convention. }
    { x0 := Length(AArg) for a dyn-array expression; an owned transient
      (Length(MakeArr())) is released once its length is read -- it leaked
      the whole array on every evaluation }
    procedure EmitDynArrayLengthOf(AArg: TASTExpr);
    function  IsInlineBytesAgg(AType: TTypeDesc): Boolean;
    { A result the callee writes through x8, so a DISCARDED call still needs
      a real buffer: a record, interface or closure (IsAggregateReturn) or a
      static array / jumbo set (IsInlineBytesAgg). }
    function  NeedsResultBuffer(AType: TTypeDesc): Boolean;
    { x0 := the address of an IsInlineBytesAgg value: a static array's
      storage (variable, field, element, call-result buffer), or a jumbo
      set's bitmap (whose value already evaluates to an address). }
    procedure EmitInlineBytesAddr(AExpr: TASTExpr);
    { The element hook of a dynamic array of AElem ('' when the elements are
      unmanaged): a runtime routine for a scalar managed element, else a
      per-type __DynElems_<n> emitted by EmitDynElemHooks. }
    function  DynElemHookSym(AElem: TTypeDesc): string;
    { x0 = array, x1 = new length: x0 := the resized array.  Passes the
      element hook (x3) to _DynArraySetLengthM when the element is managed. }
    procedure EmitDynSetLengthCall(AElem: TTypeDesc);
    { SetLength on the array variable at the address in the first argument
      register: the variable is updated before anything is released. }
    procedure EmitDynSetLengthAtCall(AElem: TTypeDesc);
    { x0.. = the leading arguments: load the element size of AElem into
      ASizeReg and its hook (or nil) into AHookReg, then call ASym -- the
      tail every runtime.str dynamic-array routine takes }
    procedure EmitDynArrayRtlCall(const ASym: string; AElem: TTypeDesc;
      const ASizeReg, AHookReg: string);
    { x0 := the dynamic array AExpr evaluates to; an owned operand (a call
      result, a literal, A + B) is released at the statement end }
    procedure EmitDynArrayOperandToX0(AExpr: TASTExpr);
    { x0 := Copy(A[, Index[, Count]]) / A + B on dynamic arrays: a fresh
      rc=1 array (_DynArrayCopy / _DynArrayConcat) }
    procedure EmitDynArrayCopyCall(ACall: TFuncCallExpr);
    { x0 := a new dynamic array of an array constant's elements (ADR-0151) }
    procedure EmitArrayConstCopy(ACall: TFuncCallExpr);
    procedure EmitDynArrayConcat(ABin: TBinaryExpr);
    { Delete(A, I, N) / Insert(Src, A, I) on a dynamic array: A :=
      _DynArrayDelete / _DynArrayInsert(A, ...), through A's address }
    procedure EmitDynArrayDeleteInsert(ACall: TProcCall);
    { Emit the generated element hooks registered since the last call. }
    procedure EmitDynElemHooks;
    function  RecReturnShape(ARec: TRecordTypeDesc): Int;
    procedure EmitRecRegsStore(AShape, ASize: Int);
    procedure EmitHfaLaneToX0(AShape, AIdx: Int; ASpill: Boolean);

    procedure EmitStrLitSection;
    procedure EmitGlobalsSection;
  protected
    { A construct this backend does not lower yet: a compile-time error
      naming it, never a silent miscompile.  Protected so the honesty
      contract can be tested directly once no such construct is reachable. }
    procedure NotYet(const AWhat: string; ANode: TASTNode);
    procedure EmitProgram(AProg: TProgram); override;
    procedure EmitUnit(AUnit: TUnit); override;
    procedure EmitUnitInit(AUnit: TUnit);
    procedure EmitUnitSection(AUnit: TUnit; AStmts: TObjectList;
      const ASym: string; ARegistry: TStringList; AReleaseUnit: TUnit);
    { Adds the global AName to those the program's end releases, when its type
      holds a reference and it owns one ([Unretained] does not). }
    procedure NoteManagedGlobal(const AName: string; ATy: TTypeDesc;
      AIsWeak, AIsUnretained: Boolean);
    procedure EmitGlobalRelease(const AName: string; ATy: TTypeDesc;
      AIsWeak: Boolean);
    procedure EmitUnitGlobalReleases(ABlock: TBlock);
    { The program's teardown routine (PROG_TEARDOWN_SYM), in REVERSE
      initialisation order: the main thread's threadvars, the program's
      globals, each unit's final last initialised first, then the generic
      static slots.  Called from EmitProgram after main. }
    procedure EmitProgramTeardown;
    function  ClassPrefixOwner(const AOwner: string): string;
    function  PropAccessorSym(const AOwnerType: string; AOwnerDesc: TTypeDesc;
      const AMethod: string): string;
    { typeinfo symbol for a class the semantic pass resolved to ADesc; falls
      back to the name lookup of TypeinfoSymFor when ADesc is nil }
    function  TypeinfoSymForDesc(ADesc: TTypeDesc; const ATypeName: string): string;
    function  ClassSym(ATD: TTypeDecl): string;
    function  ClassDescOf(ATD: TTypeDecl): TRecordTypeDesc;
    function  EmitCleanupEnter: Int;
    procedure EmitCleanupLeave(AHandle: Int);
    procedure EmitClassCleanupFns;
    procedure EmitClassMetaSections;
    procedure EmitTlvAddr(const ASym: string);
    { register a threadvar as a TLV, sized like the plain global of its type }
    procedure RegisterTlvGlobal(const ASym: string; AVD: TVarDecl);
    { ASym, the GlobalSym of AName, is threadvar storage (own or imported) }
    function  IsTlvSlot(const AName, ASym: string): Boolean;
    { x0 := this thread's address of threadvar slot ASym; False if none }
    function  TlvSlotAddrToX0(const AName, ASym: string): Boolean;
    procedure NoteTlvTouch(const AName, ABase: string);
    procedure EmitTlvSections;
    procedure EmitThreadVarFini(const ASym: string; AVD: TVarDecl);
    function  TvArmCallText(const ANode: string): string; override;
    procedure EmitMethodCallCommon(AMethod: TMethodDecl; const AName: string;
      AArgs: TObjectList);
    procedure EmitDiscardedRecMethodCall(AMethod: TMethodDecl;
      const AName: string; AArgs: TObjectList; ART: TTypeDesc;
      ANode: TASTNode);
    procedure EmitDiscardedRecStmtOnExpr(AStmt: TMethodCallStmt);
    procedure EmitDiscardedPlainCall(AMethod: TMethodDecl; const AName: string;
      AArgs: TObjectList);
    function EmitBuiltinReceiverToX0(AExpr: TMethodCallExpr): Boolean;
    procedure EmitReleaseParkedReceiver;
    { A method-call receiver the caller does not own for the length of the
      call is retained before it and released at the statement end. }
    function  RecvNameIsHeld(const AName: string; AIsVarParam: Boolean): Boolean;
    function  RecvExprIsHeld(AExpr: TASTExpr): Boolean;
    function  RecvCallHolds(AMethod: TMethodDecl; ARecvType: TTypeDesc): Boolean;
    procedure EmitHoldRecv;
    procedure EmitHoldNamedRecv(AMethod: TMethodDecl; ARecvType: TTypeDesc;
      const AName: string; AIsVarParam: Boolean);
    procedure EmitMethodCallOnExpr(AMethod: TMethodDecl; const AName: string;
      AArgs: TObjectList; AObjExpr: TASTExpr);
    procedure EmitMethodCallStmt(AStmt: TMethodCallStmt);
    procedure EmitReleaseDiscardedResult(AType: TTypeDesc);
    procedure EmitMethodCallExpr(AExpr: TMethodCallExpr);
    procedure EmitClassCreate(AExpr: TFuncCallExpr);
    { A failed `as`: the RTL's _Raise_InvalidCast, which raises EInvalidCast
      through the hook SysUtils installs, else aborts. }
    procedure EmitRaiseInvalidCast;
    { The dynamic-array index check: ABase holds the data pointer (nil for
      an empty array) and AIdx the unscaled index.  Falls through when
      0 <= index < Length; otherwise calls the RTL's _Raise_RangeError,
      which never returns.  Both registers are preserved; x16 is
      clobbered. }
    procedure EmitDynIndexCheck(const ABase, AIdx: string);
    { The failing branch of a range check: releases a parked owned value
      (FRngFailLoad), then calls _Raise_RangeError, which never returns. }
    procedure EmitRangeFail();
    { x0 := the index of an index check (IsIndexCheck), raising a range
      error when it is outside the array's bounds (ADR-0144).  x16 and x17
      are clobbered. }
    procedure EmitIndexCheck(ACall: TFuncCallExpr);
    procedure EmitNonOwningStoreAt(AFld: TFieldInfo; const ABase: string;
      AOff: Int);
    procedure EmitNonOwningFieldStore(AFld: TFieldInfo; const ABase: string);
    { ABaseInfo describes the CONTAINING field for a nested Self path
      (Self.FIntermediate.SubField) — AFld then describes only SubField, whose
      Offset is relative to the intermediate.  If the intermediate is an
      embedded RECORD its offset is added to the base; if it is a CLASS
      reference the base pointer is LOADED (dereferenced) from that offset.
      Omitting the step stored every sub-field at Self + SubField.Offset
      (record case: SetSource's FToken.* landed on the vtable/FSource); adding
      it unconditionally miscompiled a class intermediate (both 2026-07-23).
      nil = no intermediate (a direct Self.Field). }
    procedure EmitInstanceFieldStore(AFld: TFieldInfo;
      AValueExpr: TASTExpr; const AInstSlot: string; AInstVarParam: Boolean;
      ABaseInfo: TFieldInfo = nil);
    { Load the instance-pointer base for a field store into AReg — captured
      (via '_cap.') or a plain slot ('Self' / a class var).  leg 19. }
    procedure EmitInstBase(const AReg, AInstSlot: string;
      AInstVarParam: Boolean; ABaseInfo: TFieldInfo = nil);
    procedure EmitImplicitSelfStore(AAsgn: TAssignment);
    procedure EmitInterfaceAssign(AAsgn: TAssignment);
    procedure EmitPropReadCall(AFld: TFieldAccessExpr; const ASret: string = '');
    { the record-typed property read inside AExpr (Obj.Prop, Obj.Items[I] or
      the default-property form Obj[I]), or nil }
    function  RecordPropRead(AExpr: TASTExpr): TFieldAccessExpr;
    { x0 := address of a per-site scratch holding a record property's value }
    function EmitRecPropToTemp(AFld: TFieldAccessExpr): string;
    { Load an interface-typed value into x0 (obj) / x1 (itab); True when the
      obj half is an OWNED +1 (a call result), False when it is borrowed. }
    function  EmitIntfPairToX0X1(AExpr: TASTExpr; AIntfType: TTypeDesc): Boolean;
    function  NewFretSlot: string;
    procedure EmitAggCallScalarToX0(AExpr: TASTExpr);
    { Store the (obj, itab) pair on top of the stack (left there) into the
      [Weak] interface slot x0 addresses. }
    procedure EmitWeakPairAssign();
    { Store an interface value into the 16-byte (obj, itab) pair at
      [base + AOff], the base on TOP of the stack (consumed). }
    procedure EmitIntfStoreStacked(AOff: Int; AValueExpr: TASTExpr;
      AIntfType: TTypeDesc; AWeak: Boolean = False;
      AUnretained: Boolean = False);
    { x0/x1 := the (obj, itab) pair of an interface method-call RECEIVER }
    function  EmitIntfRecvPair(const AObjName: string; AObjExpr: TASTExpr;
      AVarParam: Boolean; AImplicitBase: TFieldInfo; ANode: TASTNode;
      AIntf: TTypeDesc): Boolean;
    function  IntfItabSym(AClass: TTypeDesc;
      const AClassName, AIntfName: string): string;
    { as EmitTypeinfoAddr, for a type the semantic pass resolved to ADesc }
    procedure EmitTypeinfoAddrDesc(const AReg: string; ADesc: TTypeDesc;
      const ATypeName: string);
    procedure EmitVarArgAddrToX0(Arg: TASTExpr);
    function  IsIntfArg(ADecl: TMethodDecl; AIndex: Int;
      AArg: TASTExpr): Boolean;
    procedure EmitIntfDispatch(const AVarName: string; AIntf: TInterfaceTypeDesc;
      AIdx: Int; AResType: TTypeDesc;
      AArgs: TObjectList; AObjExpr: TASTExpr = nil; AVarParam: Boolean = False;
      AImplicitBase: TFieldInfo = nil; const ASret: string = '');
    procedure EmitIntfMetaSections;
    function  FindClassMethodImpl(ATD: TTypeDecl;
      const AName: string): TMethodDecl;
    { True if AMethName maps to an ABSTRACT vtable slot on AClassRT (an
      interface method with no implementation) — the itab slot then points at
      _AbstractMethodError.  Mirrors x86-64 IsAbstractClassMethod. }
    function  IsAbstractClassMethod(AClassRT: TRecordTypeDesc;
      const AMethName: string): Boolean;
    { Symbol the itab entry for AMethName on AClassRT/ATD should point at:
      the method's vtable-slot ImplName (correct across units + for inherited /
      generic-instance methods), falling back to the AST class chain for a
      non-virtual interface method.  Mirrors x86-64 ItabMethodRefNative. }
    function  ItabMethodRefArm64(AClassRT: TRecordTypeDesc; ATD: TTypeDecl;
      const AMethName: string): string;
    function  ClassImplementsAny(ATD: TTypeDecl): Boolean;
    procedure EmitInstanceFieldStoreStacked(AFld: TFieldInfo;
      AValueExpr: TASTExpr);
    procedure RegisterUnitVars(ABlock: TBlock);
    procedure RegisterClassVars(ATypeDecls: TObjectList);
    procedure RegisterGenericStaticFields(AFields: TObjectList);
    procedure RegisterGenericStatics(AInstances, ARecInstances: TObjectList);
    procedure EmitGenStaticRegistrations(AInstances, ARecInstances: TObjectList);
    procedure EmitGenStaticReleaseRoutines;
    procedure FinalizeEmit; override;
    { For macOS: a word ahead of each section that may start with a weak
      definition, and TEXT_START.  Apple's ld takes a section of an object whose atoms are not
      split at symbols (blaise.machowriter) for one atom of the name of its
      first symbol, and two of one name for duplicates, weak or not; and what
      refers to the place of a weak definition goes to the copy that ld keeps,
      so the unwind table does not count from the first routine. }
    function OutputText: string; override;

    { ---- ARC walk primitives (TNativeBackend contract) ----
      x21 anchors an array walk (x86 %r15), x20 is the derived-base /
      element scratch (x86 %r14); both callee-saved, saved as a 16-byte
      pair so sp alignment holds across the per-element runtime calls. }
    function  ArcNestedBaseReg: string; override;
    function  UnwAggBaseOpen(AType: TTypeDesc;
                             const ABaseReg: string): Int; override;
    procedure UnwAggBaseClose(AHandle: Int); override;
    procedure ArcPushNestedBase(AOffset: Int;
                                const ABaseReg: string); override;
    procedure Emit(const ALine: string); override;
    procedure ArcPopNestedBase; override;
    procedure EmitWeakReleaseAt(AOffset: Int; const ABaseReg: string;
                                AZero: Boolean); override;
    procedure EmitWeakRetainAt(AOffset: Int;
                               const ABaseReg: string); override;
    procedure EmitReleaseSlotAt(AType: TTypeDesc; AOffset: Int;
                                const ABaseReg: string;
                                AZero: Boolean); override;
    procedure EmitRetainSlotAt(AType: TTypeDesc; AOffset: Int;
                               const ABaseReg: string); override;
    procedure ArcEnterArrayWalk(const ABaseReg: string); override;
    procedure ArcArrayElemAddr(AByteOffset: Int); override;
    function  ArcArrayElemReg: string; override;
    procedure ArcLeaveArrayWalk; override;
    function ImportsSectionDirective: string; override;
    function ImportSymbol(ADecl: TMethodDecl): string; override;
  public
    constructor Create(const ATarget: TTargetDesc); override;
    destructor Destroy; override;
    { Separate compilation: a dependency unit's body — and its <Unit>_init /
      <Unit>.0fini — live in the dep's OWN object, so EmitUnit never runs for
      it here and never fills FUnitInits/FUnitFinals.  These record the names
      anyway so _main still calls them.  Without the overrides arm64 inherited
      TNativeBackend's no-op and an incrementally built program called NO unit
      initialization at all: every initialization-populated global stayed empty
      (e.g. GDrivers, leaving 'no driver registered for backend kind') — the
      macOS arm64 on-device failure of 2026-07-23.  The whole-program path was
      unaffected, which is why --emit-asm looked correct. }
    procedure NoteDepInitUnit(const AUnitName: string;
      AHasInit: Boolean); override;
    procedure NoteDepFiniUnit(const AUnitName: string;
      AHasFini: Boolean); override;
    procedure SetDebugFacts(AFacts: TDbgFacts); override;
  end;

implementation

{ Record return / by-value parameter SHAPES (RecReturnShape):
    0        sret / by reference          1  x0 memory image (<= 8 bytes)
    2        x0:x1 memory image (9..16)   100+N  Double HFA, N lanes in d regs
    200+N    Single HFA, N lanes in s regs
  An AAPCS64 homogeneous float aggregate puts each lane in its own fp
  register; the lane width (and so the memory stride) follows the element
  type.  These helpers keep every consumer agnostic of which HFA it has. }
function HfaCount(AShape: Int): Int;
begin
  Result := AShape mod 100;
end;

function HfaStride(AShape: Int): Int;
begin
  if AShape >= 200 then
    Result := 4
  else
    Result := 8;
end;

function HfaReg(AShape, AIdx: Int): string;
begin
  if AShape >= 200 then
    Result := 's' + IntToStr(AIdx)
  else
    Result := 'd' + IntToStr(AIdx);
end;

{ Integer-family predicate (local twin of the x86-64 unit's free function;
  candidate for a shared home in blaise.codegen once the leaf grows). }
function IsIntFam(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
    (AType.Kind in [tyInteger, tyInt64, tyUInt64, tyUInt32, tyByte,
                    tyInt8, tySmallInt, tyWord, tyBoolean, tyEnum]);
end;

{ True for unsigned integer-family types (local twin of the x86-64 unit's
  IsUnsignedInt).  Byte/Word/UInt32/UInt64 are unsigned; Boolean holds 0 or
  1; a small set is a bitmask.  An enumeration is an Int32: its ordinals may
  be negative.  Used to pick udiv over sdiv — see the boDiv/boMod arm. }
{ True when a shift's result type is 32 bits wide (see the x86-64 unit's
  Is32BitShift). }
function Is32BitShiftA64(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and (AType.Kind in [tyInteger, tyUInt32]);
end;

function IsUnsignedIntA64(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
    (AType.Kind in [tyByte, tyBoolean, tyWord, tyUInt32, tyUInt64, tySet]);
end;

{ True when AType is a 32-bit-or-narrower integer/ordinal (NOT Int64/UInt64,
  pointer, string, class or float).  Such a value occupies only the low 32 bits
  of its 64-bit register, and the upper 32 bits are NON-CANONICAL: an Integer
  LITERAL with bit 31 set is materialised sign-extended, but a value COMPUTED
  via shifts/or (e.g. RdU32's byte assembly) is left zero-extended.  A 64-bit
  compare of two such differently-extended values is wrong (the Mach-O reader's
  MH_MAGIC_64 check rejected a valid object on-device, macOS arm64 2026-07-24).
  Comparing these operands with 32-bit `w` registers ignores the non-canonical
  upper halves, exactly as the x86-64 backend's 32-bit `cmpl` does. }
function IsNarrow32Ord(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
    (AType.Kind in [tyInteger, tyUInt32, tyByte, tyInt8, tySmallInt, tyWord,
                    tyBoolean, tyEnum]);
end;

{ An integer narrower than 64 bits: the operand a 64-bit compare re-extends. }
function IsNarrowCmpIntA64(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
    (AType.Kind in [tyInteger, tyUInt32, tySmallInt, tyWord, tyInt8, tyByte]);
end;

{ A method-pointer ('of object') or closure ('reference to') procedural type —
  a 16-byte FAT value: Code at +0, Data/Env at +8.  Mirrors the x86-64 unit's
  IsMethodPtrType.  A plain proc pointer (neither flag) is a single code
  pointer and is NOT matched here. }
function IsMethodPtrType(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and (AType.Kind = tyProcedural) and
    (TProceduralTypeDesc(AType).IsMethodPtr or
     TProceduralTypeDesc(AType).IsReference);
end;

{ True for a PLAIN procedure pointer: one unmanaged code word, stored, passed
  and returned exactly like a Pointer. }
function IsPlainProcType(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and (AType.Kind = tyProcedural) and
    not IsMethodPtrType(AType);
end;

{ True for a result returned through the caller's x8 buffer (an sret
  aggregate): a record (by RecReturnShape), an interface fat pointer, or a
  closure / method-pointer fat value.  The "not yet lowered" guards on call
  positions that pass no x8 buffer test THIS, so a closure-returning call
  there is rejected instead of letting the callee write through a garbage x8. }
function IsAggregateReturn(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
    ((AType.Kind in [tyRecord, tyInterface]) or IsMethodPtrType(AType));
end;

{ A set held inline as a bitmask (<= 64 members).  A jumbo set is a byte
  bitmap reached by ADDRESS, so it is not a loadable scalar. }
function IsSmallSetType(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and (AType is TSetTypeDesc) and
            not TSetTypeDesc(AType).IsJumbo();
end;

{ A one-word reference value with no ARC: a metaclass, or a PLAIN procedural
  pointer (a single code address).  The 16-byte closure / method-pointer
  kinds are excluded -- an 8-byte load of those would drop the Env half. }
function IsPlainWordRef(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
    ((AType.Kind = tyMetaClass) or
     ((AType.Kind = tyProcedural) and not IsMethodPtrType(AType)));
end;

{ A field type whose VALUE a field-read arm of EmitExprToX0 loads into x0
  (x1): every scalar, managed reference and fat pair.  A record, static
  array or jumbo set is an aggregate: its consumers take its ADDRESS
  (EmitRecAddrToX0, EmitArrayStorageAddr, the jumbo-set paths) and never
  ask for its value here -- the field-read arms reaching one is a backend
  bug, not a missing lowering. }
function IsScalarFieldValue(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
    (IsSmallSetType(AType) or IsMethodPtrType(AType) or
     IsPlainWordRef(AType) or IsIntFam(AType) or AType.IsString() or
     (AType.Kind in [tyDouble, tySingle, tyClass, tyPointer, tyPChar,
                     tyDynArray, tyInterface, tyMetaClass]));
end;

constructor TArm64Backend.Create(const ATarget: TTargetDesc);
begin
  inherited Create(ATarget);
  if not GNoUnwindTables then
    FUnw := TUnwindFacts.Create('L');
  FUnwObserve := FUnw;
  FUnwAggTypes := TList<TTypeDesc>.Create();
  FUnwAggLbls := TStringList.Create();
  FUnwTrans := TList<Int>.Create();
  FUnwPend := TList<Int>.Create();
  FFrame       := TDictionary<string, Int>.Create();
  FPromoLog := GetEnvironmentVariable('BLAISE_PROMO_LOG') <> '';
  FPromoLimit := StrToIntDef(GetEnvironmentVariable('BLAISE_PROMO_LIMIT'), -1);
  FPromoOnly := GetEnvironmentVariable('BLAISE_PROMO_ONLY');
  FGlobalNames := TStringList.Create();
  FGenStatic := TStringList.Create();
  FGenStaticEmitted := TStringList.Create();
  FBodyConsts  := TObjectList.Create(False);
  FStrLits     := TStringList.Create();
  FBreakLbls   := TStringList.Create();
  FContLbls    := TStringList.Create();
  FFloatLits   := TStringList.Create();
  FFloatNames  := TStringList.Create();
  FStrLocals   := TStringList.Create();
  FRtmpBusy := TStringList.Create();
  FRtmpBusySize := TStringList.Create();
  FRtmpFree := TStringList.Create();
  FRtmpFreeSize := TStringList.Create();
  FModuleVarNames := TStringList.Create();
  FOwnModuleVars := TStringList.Create();
  FOwnModuleVars.Sorted := True;
  FOwnModuleVars.Duplicates := dupIgnore;
  FUnitInits   := TStringList.Create();
  FUnitFinals  := TStringList.Create();
  FFiniReleased := TStringList.Create();
  FFiniReleased.Sorted := True;
  FFiniReleased.Duplicates := dupIgnore;
  FGlobalInits := TDictionary<string, string>.Create();
  FGlobalStrInits := TStringList.Create();
  FGlobalStrVals  := TStringList.Create();
  FClassDecls  := TObjectList.Create(False);
  FRecordDecls := TObjectList.Create(False);
  FGenericDecls := TObjectList.Create(True);
  FGenericDefUnits := TStringList.Create();
  FDynElemHooks := TObjectList.Create(False);
  FUnitEmittedClasses := TObjectList.Create(False);
  FObjLocals   := TStringList.Create();
  FWeakLocals  := TStringList.Create();
  FManagedGlobals := TStringList.Create();
  FWeakGlobals := TStringList.Create();
  FTlvGlobals  := TStringList.Create();
  FTlvSize     := TDictionary<string, Int>.Create();
  FGlobalWeak  := TStringList.Create();
  FIntfDecls   := TObjectList.Create(False);
  FGenericIntfInstances := TObjectList.Create(False);
  FIntfLocals  := TStringList.Create();
  FFinallyBodies := TObjectList.Create(False);
  FFinallyForBase := TList<Int>.Create();
  FHeldKinds := TList<Int>.Create();
  FHeldLoops := TList<Int>.Create();
  FLoopExcDepth := TStringList.Create();
  FDynLocals := TStringList.Create();
  FRecLocals   := TStringList.Create();
  FByValRecParams := TStringList.Create();
  FCapVarParams := TStringList.Create();
  FFrameVarParams := TStringList.Create();
  FRefLocals   := TStringList.Create();
  FGlobalSize  := TDictionary<string, Int>.Create();
  FFrameSize   := 0;
  FLabelN      := 0;
  FForN        := 0;
  FCapturedVars := nil;   { borrowed ref to ADecl.CapturedVars; not owned }
  FEnvCaps := TStringList.Create();
  FEnvPacked := TStringList.Create();
  FHandlerVars := TStringList.Create();
  FAppendReach := TStringList.Create();
  FAppendReach.CaseSensitive := False;
  FPreNodes := TObjectList.Create(False);
  FPreNodeSlots := TStringList.Create();
  FPreNodeHand := TList<Boolean>.Create();
end;

destructor TArm64Backend.Destroy;
begin
  FAppendReach.Free();
  FPreNodes.Free();
  FPreNodeSlots.Free();
  FPreNodeHand.Free();
  FUnw.Free();
  FUnwAggTypes.Free();
  FUnwAggLbls.Free();
  FUnwTrans.Free();
  FUnwPend.Free();
  FEnvCaps.Free();
  FEnvPacked.Free();
  FHandlerVars.Free();
  FGlobalSize.Free();
  FRecLocals.Free();
  FByValRecParams.Free();
  FCapVarParams.Free();
  FFrameVarParams.Free();
  FRefLocals.Free();
  FModuleVarNames.Free();
  FOwnModuleVars.Free();
  FUnitInits.Free();
  FUnitFinals.Free();
  FFiniReleased.Free();
  FGlobalInits.Free();
  FGlobalStrInits.Free();
  FGlobalStrVals.Free();
  FRecordDecls.Free();
  FClassDecls.Free();
  FUnitEmittedClasses.Free();
  FGenericDecls.Free();
  FGenericDefUnits.Free();
  FDynElemHooks.Free();
  FObjLocals.Free();
  FWeakLocals.Free();
  FManagedGlobals.Free();
  FWeakGlobals.Free();
  FTlvGlobals.Free();
  FTlvSize.Free();
  FGlobalWeak.Free();
  FIntfDecls.Free();
  FGenericIntfInstances.Free();
  FIntfLocals.Free();
  FFinallyBodies.Free();
  FFinallyForBase.Free();
  FHeldKinds.Free();
  FHeldLoops.Free();
  FLoopExcDepth.Free();
  FDynLocals.Free();
  FStrLocals.Free();
  FRtmpBusy.Free();
  FRtmpBusySize.Free();
  FRtmpFree.Free();
  FRtmpFreeSize.Free();
  FFloatNames.Free();
  FFloatLits.Free();
  FContLbls.Free();
  FBreakLbls.Free();
  FBodyConsts.Free();
  FStrLits.Free();
  FGlobalNames.Free();
  FGenStatic.Free();
  FGenStaticEmitted.Free();
  FFrame.Free();
  inherited Destroy();
end;

function TArm64Backend.NewLabel(const APrefix: string): string;
begin
  Result := 'L' + APrefix + IntToStr(FLabelN);
  FLabelN := FLabelN + 1;
end;

function TArm64Backend.IsCaptured(const AName: string): Boolean;
begin
  Result := (FCapturedVars <> nil) and (FCapturedVars.IndexOf(AName) >= 0);
end;

function TArm64Backend.IsCapturedVarParam(const AName: string): Boolean;
begin
  Result := IsCaptured(AName) and (FCapVarParams.IndexOf(AName) >= 0);
end;

function TArm64Backend.UsesCapSlot(const AName: string): Boolean;
begin
  { a captured name is reached through its '_cap.' slot -- in a nested
    routine AND in the declaring routine, whose own slot of that name is idle
    once the variable is hoisted into the closure env (the env copy is the
    one every closure shares).  The one exception is a record method's Self,
    which the nested prologue materialises into a real slot and which is
    then read as in the owner.  Testing `not IsLocal(Name)` instead sent
    the DECLARING routine to its idle slot: a record captured by a closure
    read zeros and lost every write the closure made. }
  Result := IsCaptured(AName) and
            not (SameText(AName, 'Self') and IsLocal(AName));
end;

{ A handler variable a closure in the handler captured lives in the
  closure environment, not in its frame slot: binding the exception into
  the idle slot left the closure reading an unset environment field
  (BUG-20261223-closure-misses-on-var). }
procedure TArm64Backend.EmitLoadHandlerVar(const AName: string);
begin
  if UsesCapSlot(AName) then
  begin
    EmitLoadSlot('x9', '_cap.' + AName);
    Self.Emit(#9'ldr x0, [x9]');
  end
  else
    EmitLoadSlot('x0', AName);
end;

procedure TArm64Backend.EmitStoreHandlerVar(const AReg, AName: string);
begin
  if UsesCapSlot(AName) then
  begin
    EmitLoadSlot('x9', '_cap.' + AName);
    Self.Emit(Format(#9'str %s, [x9]', [AReg]));
  end
  else
    EmitStoreSlot(AReg, AName);
end;

procedure TArm64Backend.EmitProcVarAddr(const AReg, AName: string);
begin
  { a captured name goes through '_cap.' even when the declaring frame also
    keeps a slot of that name: an env-hoisted local lives in the env, and
    calling through the idle slot read a closure the capture never wrote
    (F := Cap(X) inside a closure, then F() outside it).  The IsLocal
    exception elsewhere is for a record method's materialised Self, which
    is never a procedural variable. }
  if IsCaptured(AName) then
  begin
    EmitLoadSlot(AReg, '_cap.' + AName);
    if IsCapturedVarParam(AName) then
      Self.Emit(Format(#9'ldr %s, [%s]', [AReg, AReg]));
  end
  else if FFrameVarParams.IndexOf(AName) >= 0 then
    EmitLoadSlot(AReg, AName)
  else
    EmitSlotAddr(AReg, AName);
end;

{ True when AName lives in a closure env record: this routine's own env, or
  -- in a nested routine -- an enclosing routine's (EmitFunctionDef adds those
  from FParentPacked).  Unlike a plain nested-routine capture, whose '_cap.'
  points at an 8-byte frame slot, an env field is packed at its declared
  width, so a store into it must be width-exact (an 8-byte store into a
  4-byte Integer field overwrote the next field). }
function TArm64Backend.IsEnvCaptured(const AName: string): Boolean;
begin
  Result := (FCurEnvCaptured <> nil) and
            (FCurEnvCaptured.IndexOf(AName) >= 0);
end;

procedure TArm64Backend.EmitCapturedLoad(AIdent: TIdentExpr);
var
  T: TTypeDesc;
begin
  { '_cap.<Name>' holds &<Name>; a captured var-param's storage holds the
    caller's address, so it takes one more deref to reach the value.  The
    value itself is loaded at its DECLARED width: an env field is packed, so
    a 64-bit load of a 4-byte Integer dragged the neighbouring field into
    the upper half (A + K returned 10*2^32 + 115).  For an 8-byte frame slot
    the width-exact load reads the same canonical low bytes. }
  EmitLoadSlot('x0', '_cap.' + AIdent.Name);
  if AIdent.ParamMode = pmVar then
    Self.Emit(#9'ldr x0, [x0]');
  T := AIdent.ResolvedType;
  if (T <> nil) and (T.RawSize() < 8) and (T.RawSize() <> 3) and
     (IsIntFam(T) or (T.Kind in [tyBoolean, tyEnum, tySingle])) then
    EmitElemLoad(T)
  else
    Self.Emit(#9'ldr x0, [x0]');
end;

procedure TArm64Backend.NotYet(const AWhat: string; ANode: TASTNode);
var
  Pos: string;
begin
  Pos := '';
  if ANode <> nil then
    Pos := Format(' at line %d col %d', [ANode.Line, ANode.Col]);
  raise ENativeCodeGenError.Create(
    'arm64: not yet lowered: ' + AWhat + Pos
    + ' (the AArch64 backend subset grows incrementally — Phase 2)');
end;

procedure TArm64Backend.InternalError(const AWhat: string; ANode: TASTNode);
var
  Pos: string;
begin
  Pos := '';
  if ANode <> nil then
    Pos := Format(' at line %d col %d', [ANode.Line, ANode.Col]);
  raise ENativeCodeGenError.Create('arm64: internal error: ' + AWhat + Pos);
end;

procedure TArm64Backend.FloatCallInIntegerContext(const AForm: string;
  ANode: TASTNode);
begin
  InternalError('float-returning ' + AForm + ' reached the integer emitter ' +
    '(its consumer must evaluate it with EmitExprToD0OrConvert)', ANode);
end;

{ ---- frame + operands --------------------------------------------------- }

procedure TArm64Backend.AddIntfLocal(const AName: string);
begin
  { an interface variable's (obj, itab) halves are ONE 16-byte block, obj at
    the lower address, so the pair has an address of its own: a var/out
    interface parameter receives it, and the callee reads/writes both halves
    at [addr] / [addr + 8].  The '.itab' name aliases the upper eightbyte. }
  AddLocal(AName, 16);
  FFrame.Add(AName + '.itab', FFrameSize - 8);
end;

procedure TArm64Backend.AddLocal(const AName: string; ASize: Int);
var
  Sz: Int;
begin
  Sz := ASize;
  if Sz < 8 then Sz := 8;
  { keep every slot 8-aligned; the frame total is 16-aligned at prologue }
  Sz := (Sz + 7) and (not 7);
  FFrameSize := FFrameSize + Sz;
  FFrame.Add(AName, FFrameSize);   { distance below x29 }
  { the slot's lowest byte -- where its value starts -- is x29 - FFrameSize }
  Self.DbgRecordSlot(AName, -FFrameSize);
end;

{ ---- OPDF debug facts ---------------------------------------------------- }

procedure TArm64Backend.SetDebugFacts(AFacts: TDbgFacts);
begin
  FDbgFacts := AFacts;
end;

procedure TArm64Backend.DbgBeginFunc(const ASymbol: string);
begin
  if FDbgFacts = nil then Exit;
  FDbgCur := FDbgFacts.BeginFunc(ASymbol);
  FDbgCur.SourceFile := FDbgSrcFile;
end;

procedure TArm64Backend.DbgSetParent(ADecl: TMethodDecl);
begin
  if (FDbgCur <> nil) and (ADecl.EnclosingDecl <> nil) then
    FDbgCur.ParentSymbol := RoutineSym(ADecl.EnclosingDecl,
      ADecl.EnclosingDecl.Name);
end;

procedure TArm64Backend.DbgRecordSlot(const AName: string; AOffset: Int);
begin
  if FDbgCur = nil then Exit;
  { Internal bookkeeping slots ('__sret.', '__pptr.X', '__rtmp.N', '_pendrel.N',
    open-array '.high' companions, ...) are not variables.  '_cap.' capture
    pointers are kept: DbgMarkParams presents each AS the outer variable.
    Types are filled in by DbgMarkParams -- AddLocal knows only a size. }
  if AName = '' then Exit;
  if (Pos('.', AName) >= 0) and (Copy(AName, 0, 5) <> '_cap.') then Exit;
  FDbgCur.AddVar(AName, nil, AOffset);
end;

{ Give every recorded slot of ADecl its type and location kind, mirroring
  TX86_64Backend.DbgMarkParams.  On arm64 every parameter -- register- or
  stack-passed -- is copied into its own x29-relative slot in the prologue,
  and a by-value record keeps its inline copy in the parameter's own slot,
  so no '.data' shadow is needed. }
procedure TArm64Backend.DbgMarkParams(ADecl: TMethodDecl);
var
  I, J, Off: Int;
  P: TMethodParam;
  V: TDbgVar;
  VD: TVarDecl;
  Sym: TSymbol;
  MDEncl: TMethodDecl;
begin
  if (FDbgCur = nil) or (ADecl = nil) then Exit;
  V := FDbgCur.FindVar('Self');
  if V <> nil then
  begin
    V.IsParam := ADecl.OwnerTypeName <> '';
    { the slot holds the instance pointer; typing it as the class lets the
      debugger drill its fields.  A nested routine's captured method Self
      takes the enclosing method's class. }
    MDEncl := ADecl;
    while (MDEncl <> nil) and (MDEncl.OwnerTypeName = '') do
      if MDEncl = ADecl then
        MDEncl := FDbgOuterDecl
      else
        MDEncl := TMethodDecl(MDEncl.EnclosingDecl);
    if (MDEncl <> nil) and (FSymTable <> nil) then
    begin
      Sym := FSymTable.Lookup(MDEncl.OwnerTypeName);
      if (Sym <> nil) and (Sym.TypeDesc <> nil) then
        V.TypeDesc := Sym.TypeDesc;
    end;
  end;
  V := FDbgCur.FindVar('Result');
  if (V <> nil) and (ADecl.ResolvedReturnType <> nil) then
    V.TypeDesc := ADecl.ResolvedReturnType;
  if ADecl.Body <> nil then
    for I := 0 to ADecl.Body.Decls.Count - 1 do
    begin
      VD := TVarDecl(ADecl.Body.Decls.Items[I]);
      for J := 0 to VD.Names.Count - 1 do
      begin
        V := FDbgCur.FindVar(VD.Names.Strings[J]);
        if V <> nil then
        begin
          V.TypeDesc := VD.ResolvedType;
          V.IsWeak := VD.IsWeak;
        end;
      end;
    end;
  for I := 0 to ADecl.Params.Count - 1 do
  begin
    P := TMethodParam(ADecl.Params.Items[I]);
    V := FDbgCur.FindVar(P.ParamName);
    if V = nil then Continue;
    V.IsParam := True;
    V.IsVarParam := P.IsVarParam;
    V.IsConstParam := P.IsConstParam;
    V.TypeDesc := P.ResolvedType;
    if P.IsOpenArray then
    begin
      { the slot holds the data pointer; the element count is High+1, with
        High in the '<name>.high' companion slot }
      V.IsOpenArray := True;
      if FFrame.TryGetValue(P.ParamName + '.high', Off) then
        V.HighRbpOffset := -Off
      else
        V.HighRbpOffset := 0;
    end
    else if P.IsVarParam then
      { var/out: the slot holds the ADDRESS of the caller's variable }
      V.Indirect := True;
  end;
  { Captured outer locals: each '_cap.<Name>' slot holds a pointer to the
    outer variable -- present it as the variable via the indirect location.
    A captured method Self has a REAL 'Self' slot (typed above), so its raw
    capture pointer is dropped. }
  if ADecl.CapturedVars <> nil then
    for I := 0 to ADecl.CapturedVars.Count - 1 do
    begin
      V := FDbgCur.FindVar('_cap.' + ADecl.CapturedVars.Strings[I]);
      if V = nil then Continue;
      if (ADecl.CapturedVars.Strings[I] = 'Self') or
         (FDbgCur.FindVar(ADecl.CapturedVars.Strings[I]) <> nil) then
      begin
        { Self, or a captured open array copied into a slot of its own }
        FDbgCur.Vars.Delete(FDbgCur.Vars.IndexOf(V));
        Continue;
      end;
      V.Name := ADecl.CapturedVars.Strings[I];
      V.Indirect := True;
      V.TypeDesc := Self.DbgOuterVarType(ADecl.CapturedVars.Strings[I]);
    end;
  { Env-promoted captures (anonymous methods): the promoted local's ordinary
    slot is DEAD -- every access goes through '_cap.<Name>', which holds the
    heap env field's address.  Show the live env-backed value. }
  if ADecl.EnvCaptured <> nil then
    for I := 0 to ADecl.EnvCaptured.Count - 1 do
    begin
      V := FDbgCur.FindVar('_cap.' + ADecl.EnvCaptured.Strings[I]);
      if V = nil then Continue;
      if FDbgCur.FindVar(ADecl.EnvCaptured.Strings[I]) <> nil then
        FDbgCur.Vars.Delete(
          FDbgCur.Vars.IndexOf(FDbgCur.FindVar(ADecl.EnvCaptured.Strings[I])));
      V.Name := ADecl.EnvCaptured.Strings[I];
      V.Indirect := True;
      if (V.TypeDesc = nil) and (ADecl.EnvType <> nil) and
         (TRecordTypeDesc(ADecl.EnvType).FindField(
            ADecl.EnvCaptured.Strings[I]) <> nil) then
        V.TypeDesc := TRecordTypeDesc(ADecl.EnvType).FindField(
          ADecl.EnvCaptured.Strings[I]).TypeDesc;
    end;
  { a slot still untyped is a capture pointer of a kind not modelled above
    (block-env captures): leave it out rather than show a raw pointer }
  for I := FDbgCur.Vars.Count - 1 downto 0 do
    if (TDbgVar(FDbgCur.Vars.Items[I]).TypeDesc = nil) and
       (Copy(TDbgVar(FDbgCur.Vars.Items[I]).Name, 0, 5) = '_cap.') then
      FDbgCur.Vars.Delete(I);
end;

{ The type of a captured outer variable, from the enclosing routine's local
  var declarations and parameters (nil when unknown). }
function TArm64Backend.DbgOuterVarType(const AName: string): TTypeDesc;
var
  I, J: Int;
  VD: TVarDecl;
  P: TMethodParam;
begin
  Result := nil;
  if FDbgOuterDecl = nil then Exit;
  if FDbgOuterDecl.Body <> nil then
    for I := 0 to FDbgOuterDecl.Body.Decls.Count - 1 do
    begin
      VD := TVarDecl(FDbgOuterDecl.Body.Decls.Items[I]);
      for J := 0 to VD.Names.Count - 1 do
        if SameText(VD.Names.Strings[J], AName) then
          Exit(VD.ResolvedType);
    end;
  for I := 0 to FDbgOuterDecl.Params.Count - 1 do
  begin
    P := TMethodParam(FDbgOuterDecl.Params.Items[I]);
    if SameText(P.ParamName, AName) then
      Exit(P.ResolvedType);
  end;
end;

procedure TArm64Backend.DbgStmtLabel(AStmt: TASTStmt);
var
  L: TDbgLine;
begin
  if (FDbgCur = nil) or (AStmt = nil) then Exit;
  if AStmt.Line <= 0 then Exit;
  { structural containers re-dispatch to their children; labelling them
    would duplicate the first child's line }
  if AStmt is TCompoundStmt then Exit;
  L := TDbgLine.Create();
  L.LabelName := Format('.Ldbg_%d', [FDbgSeq]);
  L.Line := AStmt.Line;
  L.Col := AStmt.Col;
  Inc(FDbgSeq);
  FDbgCur.Lines.Add(L);
  Self.Emit(L.LabelName + ':');
end;

procedure TArm64Backend.DbgEndFunc;
var
  EndLbl: string;
begin
  if FDbgCur = nil then Exit;
  EndLbl := Format('.Ldbg_end_%d', [FDbgSeq]);
  Inc(FDbgSeq);
  Self.Emit(EndLbl + ':');
  FDbgCur.EndLabel := EndLbl;
  FDbgCur := nil;
end;

function TArm64Backend.IsLocal(const AName: string): Boolean;
var
  Off: Int;
begin
  Result := FFrame.TryGetValue(AName, Off);
end;

function TArm64Backend.IsByValueRecordParam(const AName: string): Boolean;
begin
  { A by-value record param's ParamName slot holds the record INLINE, so its
    address is EmitSlotAddr; a true var/out param's slot holds the caller's
    address (EmitLoadSlot).  Every shape ends up inline: a shape-0 param
    arrives by pointer (parked in '__pptr.') and the prologue's pass-2 memcpy
    copies the bytes INTO the ParamName slot, while a shape 1/2/HFA param is
    spilled inline straight from its registers.

    This used to test IsLocal('__pptr.' + AName), but that slot only ever
    exists for shape 0 — so every small (<=16B) record param was misread as a
    true var/out and its VALUE was dereferenced as a pointer (the macOS arm64
    TargetName(const ATarget: TTargetDesc) crash, 2026-07-23).  The frame setup
    now records by-value record params explicitly. }
  Result := FByValRecParams.IndexOf(AName) >= 0;
end;

function TArm64Backend.ParamsHaveVarString(AParams: TObjectList): Boolean;
var
  I: Int;
  P: TMethodParam;
begin
  Result := False;
  if AParams = nil then Exit;
  for I := 0 to AParams.Count - 1 do
  begin
    P := TMethodParam(AParams.Items[I]);
    if P.IsVarParam and (P.ResolvedType <> nil) and
       P.ResolvedType.IsString() then
      Exit(True);
  end;
end;

procedure TArm64Backend.DropPreNodes(AMark: Int);
begin
  while FPreNodes.Count > AMark do
  begin
    FPreNodes.Delete(FPreNodes.Count - 1);
    FPreNodeSlots.Delete(FPreNodeSlots.Count - 1);
    FPreNodeHand.Delete(FPreNodeHand.Count - 1);
  end;
end;

procedure TArm64Backend.EmitAddRefKeepX0(AType: TTypeDesc);
begin
  EmitPushX0();
  if AType.Kind = tyClass then
    EmitCallSym('_ClassAddRef')
  else
    EmitCallSym('_DynArrayAddRef');
  EmitPopTo('x0');
end;

procedure TArm64Backend.PreEvalNode(AExpr: TASTExpr);
var
  Slot: string;
  Held: Boolean;
begin
  if (AExpr is TIntLiteral) or (AExpr is TNilLiteral) or
     ((AExpr is TIdentExpr) and TIdentExpr(AExpr).IsConstant) or
     ((AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsConstant) then
    Exit;
  if (AExpr.ResolvedType <> nil) and (AExpr.ResolvedType.Kind = tyRecord) then
    EmitRecAddrToX0(AExpr)
  else
    Self.EmitExprToX0(AExpr);
  { an object or an array is held to the end of the statement: what comes
    later may drop the last other reference to it.  Each read of a call
    result adds the reference that its reader releases (EmitExprToX0). }
  Held := (AExpr.ResolvedType <> nil) and
    (AExpr.ResolvedType.Kind in [tyClass, tyDynArray]);
  FPreNodeHand.Add(Held and ArcExprOwnsRef(AExpr));
  if Held then
  begin
    if not ArcExprOwnsRef(AExpr) then
      EmitAddRefKeepX0(AExpr.ResolvedType);
    if AExpr.ResolvedType.Kind = tyClass then
      DeferNativeRelease('_ClassRelease')
    else
      DeferNativeRelease('_DynArrayRelease');
  end;
  Slot := '__pvar.n' + IntToStr(FJArgN);
  FJArgN := FJArgN + 1;
  if not FFrame.ContainsKey(Slot) then
    AddLocal(Slot, 8);
  EmitStoreSlot('x0', Slot);
  FPreNodes.Add(AExpr);
  FPreNodeSlots.Add(Slot);
end;

procedure TArm64Backend.CheckPlaceBefore(APlace, AIndex: TASTExpr);
begin
  if (APlace <> nil) and ExprMayCall(AIndex) and ExprMayCall(APlace) then
    Self.CheckPlace(APlace);
end;

procedure TArm64Backend.CheckPlace(APlace: TASTExpr);
var
  Addr: TAddrOfExpr;
begin
  if not PlaceHasDynIndex(APlace) then
    Exit;
  Addr := TAddrOfExpr.Create();
  Addr.Line := APlace.Line;
  Addr.Col := APlace.Col;
  Addr.Expr := APlace;
  Self.EmitExprToX0(Addr);
  Addr.Expr := nil;
  Addr.Free();
end;

procedure TArm64Backend.PreEvalPathValue(AExpr: TASTExpr; AWrite: Boolean);
begin
  if AWrite and PathStepWaits(AExpr) then
    Self.PreEvalVarParts(AExpr, True)
  else
    Self.PreEvalNode(AExpr);
end;

procedure TArm64Backend.PreEvalVarParts(AExpr: TASTExpr; AWrite: Boolean);
var
  FAE: TFieldAccessExpr;
begin
  if AExpr = nil then
    Exit;
  if LoweredPathStep(AExpr) <> nil then
  begin
    Self.PreEvalVarParts(LoweredPathStep(AExpr), AWrite);
    Exit;
  end;
  if AWrite and (PathStepInner(AExpr) <> nil) and PathStepWaits(AExpr) then
  begin
    Self.PreEvalVarParts(PathStepInner(AExpr), True);
    Exit;
  end;
  if PathStepIsValue(AExpr) then
  begin
    Self.PreEvalNode(AExpr);
    Exit;
  end;
  if AExpr is TIdentExpr then
    Exit;
  if AExpr is TStringSubscriptExpr then
  begin
    Self.PreEvalVarParts(TStringSubscriptExpr(AExpr).StrExpr, AWrite);
    Self.CheckPlaceBefore(TStringSubscriptExpr(AExpr).StrExpr,
      TStringSubscriptExpr(AExpr).IndexExpr);
    Self.PreEvalNode(TStringSubscriptExpr(AExpr).IndexExpr);
  end
  else if AExpr is TFieldAccessExpr then
  begin
    FAE := TFieldAccessExpr(AExpr);
    { a record is a place, so is a variable; a call result or a pointer is
      a value, read now }
    if FAE.IsClassVarRead or (FAE.Base = nil) then
    else if ((FAE.Base.ResolvedType <> nil) and
        (FAE.Base.ResolvedType.Kind = tyRecord)) or
       (FAE.Base is TIdentExpr) or (FAE.Base is TStringSubscriptExpr) or
       (FAE.Base is TFieldAccessExpr) then
      Self.PreEvalVarParts(FAE.Base, AWrite)
    else
      Self.PreEvalPathValue(FAE.Base, AWrite);
    { an element of an array field, Hd().Arr[I(1)] }
    if FAE.PropIndexExpr <> nil then
    begin
      Self.CheckPlaceBefore(FAE.Base, FAE.PropIndexExpr);
      Self.PreEvalNode(FAE.PropIndexExpr);
    end;
  end
  else if AExpr is TDerefExpr then
    Self.PreEvalPathValue(TDerefExpr(AExpr).Expr, AWrite)
  else
    Self.PreEvalNode(AExpr);
end;

function TArm64Backend.PinsArg(AArg: TASTExpr): Boolean;
var
  IE: TIdentExpr;
begin
  Result := False;
  if (AArg = nil) or (AArg.ResolvedType = nil) or
     not (AArg.ResolvedType.Kind in [tyClass, tyInterface, tyDynArray]) or
     (AArg is TNilLiteral) or ArcExprOwnsRef(AArg) or IsWeakSlotRead(AArg) then
    Exit;
  if AArg is TIdentExpr then
  begin
    IE := TIdentExpr(AArg);
    if IE.IsConstant or IE.IsImplicitSelfMethod then
      Exit;
    { a local or a by-value parameter: only this frame holds it }
    if (not IE.IsGlobal) and (IE.ParamMode = pmNone) and
       (IE.ImplicitFieldInfo = nil) and not Self.IsCaptured(IE.Name) and
       (FAppendReach.IndexOf(IE.Name) < 0) then
      Exit;
  end;
  Result := True;
end;

function TArm64Backend.IsPinnedBorrowedStrArg(AArg: TASTExpr;
  APinPlain: Boolean): Boolean;
var
  IE: TIdentExpr;
begin
  { Mirrors x86-64 ConstStrShape / QBE ConstArgMode camPin classification.
    A string literal or named string constant is immortal (camBorrowed, no
    pin).  A bare zero-arg implicit-Self method call is an owned +1 return —
    disposed by the owned-transient path (ArcExprOwnsRef), not here. }
  Result := False;
  if AArg = nil then Exit;
  if AArg is TStringLiteral then Exit;
  { a field, an element or anything else read through a path: a later
    argument can reach it (PS(Hd().FS, ClearS()) freed it twice) }
  if not (AArg is TIdentExpr) then
    Exit(not ArcExprOwnsRef(AArg) and not ArcExprIsUnownedStrTransient(AArg));
  IE := TIdentExpr(AArg);
  if IE.IsImplicitSelfMethod then Exit;   { owned return — not a borrow }
  if IE.IsConstant then Exit;             { immortal literal data }
  if (not IE.IsGlobal) and (IE.ParamMode = pmNone) and
     (IE.ImplicitFieldInfo = nil) and not Self.IsCaptured(IE.Name) then
    { Plain non-captured local: the frame's own reference outlives the call,
      UNLESS a var/out string sibling param can free it mid-call (F(L, L)),
      or something besides its slot can reach it: a local whose address
      escapes (@L, or a var/out argument anywhere in the routine) can be
      rewritten before the callee's entry retain, as in F(L, G(L)) with G's
      out param.  x86-64's ConstStrShape pins the same set
      (FConstArgUnsafe). }
    Exit(APinPlain or (FAppendReach.IndexOf(IE.Name) >= 0));
  { global, const/by-value/var param read, implicit-Self field, captured
    local — aliasable; the frame does not guarantee liveness across the call. }
  Result := True;
end;

procedure TArm64Backend.EmitRecordBaseAddr(const AReg, AName: string;
  AIsVarParam: Boolean);
begin
  { a captured record (in a nested routine, or env-hoisted in the declaring
    one): '_cap.' holds the address of its storage, which for a true var/out
    param is the slot holding the caller's address (UsesCapSlot) }
  if UsesCapSlot(AName) then
  begin
    EmitLoadSlot(AReg, '_cap.' + AName);
    if IsCapturedVarParam(AName) then
      Self.Emit(Format(#9'ldr %s, [%s]', [AReg, AReg]));
    Exit;
  end;
  if AIsVarParam and not Self.IsByValueRecordParam(AName) then
    EmitLoadSlot(AReg, AName)          { true var/out: slot holds caller addr }
  else
    EmitSlotAddr(AReg, AName);         { inline value: local/global/by-value }
end;

procedure TArm64Backend.ReservePendRelSlots;
var
  I: Int;
begin
  { one 8-byte frame slot per PENDREL_SLOTS, reserved in every frame.  Called
    from RegisterFrameSlots and the _main/init/final frame setup so the
    deferred-release slots exist wherever a leaf statement might defer. }
  for I := 0 to PENDREL_SLOTS - 1 do
    AddLocal(Format('_pendrel.n%d', [I]), 8);
  FPendRelSlots := PENDREL_SLOTS;
  if Length(FPendingRelSyms) < PENDREL_SLOTS then
  begin
    SetLength(FPendingRelSyms, PENDREL_SLOTS);
    SetLength(FPendingRelTypes, PENDREL_SLOTS);
  end;
  FPendingRelCount := 0;
  FPendRelUsed := False;
  FRtmpBusy.Clear();
  FRtmpBusySize.Clear();
  FRtmpFree.Clear();
  FRtmpFreeSize.Clear();
  { Owned-string-transient CALL-ARG park slots (x29-relative, STABLE across the
    call's own arg pushes/pops and the post-call result spills).  A call parks
    each owned-string-transient arg here pre-call and reloads it post-call for
    its single dispose.  Previously these were kept in sp-relative outgoing-area
    slots, whose offset the arg pushes AND the result/d0 spills perturbed — the
    reload read a NEIGHBOURING (borrowed) string and freed it, poisoning the
    allocator (BUG-20260724-arm64-transient-arg-reload-off / classes-emit UAF).
    A fixed x29-relative pool sidesteps all sp arithmetic.  These are the
    common case; StrTransSlot adds further slots on demand. }
  for I := 0 to STRTRANS_SLOTS - 1 do
    AddLocal(Format('__strtrans.n%d', [I]), 8);
end;

function TArm64Backend.IsOwnedClassOperand(AExpr: TASTExpr): Boolean;
begin
  { an object a call hands back +1 (ArcExprOwnsRef), used only for a test }
  Result := (AExpr.ResolvedType <> nil) and
            (AExpr.ResolvedType.Kind = tyClass) and ArcExprOwnsRef(AExpr);
end;

procedure TArm64Backend.EmitReleaseParkedClass;
begin
  { [obj] is parked on the stack and x0 holds the test's result: release the
    object, keeping the result }
  Self.Emit(#9'ldr x1, [sp]');
  Self.Emit(#9'str x0, [sp]');
  Self.Emit(#9'mov x0, x1');
  EmitCallSym('_ClassRelease');
  EmitPopTo('x0');
end;

function TArm64Backend.NextIntArgDest(var ANInt, AStackOff: Int): string;
begin
  { the destination of the next 8-byte int-class argument value in EmitCall's
    pop walk: register x<ANInt> while one is free, else the next 8-byte slot
    of the outgoing stack area (an 'm<off>_8' entry) }
  if ANInt >= 8 then
  begin
    AStackOff := AlignTo(AStackOff, 8);
    Result := Format('m%d_%d', [AStackOff, 8]);
    AStackOff := AStackOff + 8;
  end
  else
  begin
    Result := 'x' + IntToStr(ANInt);
    Inc(ANInt);
  end;
end;

function TArm64Backend.OpndSlot(AIdx: Int): string;
begin
  Result := '__opnd.n' + IntToStr(AIdx);
  if not FFrame.ContainsKey(Result) then
    AddLocal(Result, 8);
end;

{ A string operand just parked in ASlot that the frame owns -- an rc = 1
  call result or an rc = 0 concat/built-in transient -- while the next
  operand is evaluated (-1: borrowed, nothing to release). }
function TArm64Backend.UnwStrOpndOpen(AExpr: TASTExpr; const ASlot: string): Int;
var
  K, Off: Int;
  Lbl: string;
begin
  Result := -1;
  if (FUnw = nil) or not ArcBuiltinStrArgOwnsRef(AExpr) then Exit;
  if not FFrame.TryGetValue(ASlot, Off) then Exit;
  if ArcExprOwnsRef(AExpr) then K := UNW_STR else K := UNW_STR0;
  Result := FUnw.OpenRange(K, -Off, 0, 0, False, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
end;

procedure TArm64Backend.UnwStrOpndClose(var AHandle: Int);
var
  Lbl: string;
begin
  if (FUnw = nil) or (AHandle < 0) then Exit;
  FUnw.CloseRange(AHandle, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
  AHandle := -1;
end;

{ The constructor body called on the new instance in x0, left in x0.  The
  instance is parked in an x29-relative operand slot, which the unwind
  tables cover as a class across the call: a constructor that raises
  releases its instance, running the destructor on the partly built object
  (D2).  The +1 is the constructor call's own, so nothing else releases it
  on that path. }
procedure TArm64Backend.EmitStaticClassAlloc(AClass: TRecordTypeDesc;
  const ASym: string; ALine: Int);
begin
  { Allocate, install the vtable, and take the constructor call's OWNED
    reference before the body runs (ArcExprOwnsRef reports a constructor
    call as owning, so the consumer takes it over): an instance under
    construction is never at refcount 0, which a retain/release pair in
    the body -- Self captured by a closure, handed to a worker thread --
    would otherwise take back to 0 and free.  x86-64 does the same. }
  EmitIntLiteral('x0', AClass.TotalSize());
  Self.Emit(Format(#9'adrp x1, %s@PAGE', [FieldCleanupSym(ASym)]));
  Self.Emit(Format(#9'add x1, x1, %s@PAGEOFF', [FieldCleanupSym(ASym)]));
  EmitCallSym('_ClassAlloc');
  if AClass.HasVTable() then
  begin
    Self.Emit(Format(#9'adrp x9, %s@PAGE', [VtableSym(ASym)]));
    Self.Emit(Format(#9'add x9, x9, %s@PAGEOFF', [VtableSym(ASym)]));
    Self.Emit(#9'str x9, [x0]');
  end;
  EmitPushX0();
  EmitCallSym('_ClassAddRef');      { the call's owned reference }
  EmitPopTo('x0');
  EmitLeakTrackerRegister('', TypeinfoSym(ASym), ALine);
end;

procedure TArm64Backend.EmitDynamicClassCreate(ALine: Int);
begin
  if FDebugMode then
  begin
    { keep the typeinfo VALUE for the leak tracker's class name }
    EmitPushX0();
    EmitCallSym('_ClassCreate');
    EmitPopTo('x9');
    EmitLeakTrackerRegister('x9', '', ALine);
  end
  else
    EmitCallSym('_ClassCreate');
end;

procedure TArm64Backend.EmitCtorBodyCall(AMethod: TMethodDecl;
  AArgs: TObjectList; AClass: TRecordTypeDesc; const ASym: string;
  ALine: Int);
var
  Slot, Lbl: string;
  Off, H: Int;
begin
  { The receiver's place holds the typeinfo value (a class reference) or
    nothing yet; the covered slot holds nil until EmitCall allocates, so a
    raise among the arguments releases nothing. }
  Slot := OpndSlot(FOpndTop);
  FOpndTop := FOpndTop + 1;
  if AClass = nil then
    EmitPushX0()
  else
  begin
    Self.Emit(#9'mov x0, xzr');
    EmitPushX0();
  end;
  EmitStoreSlot('xzr', Slot);
  H := -1;
  if (FUnw <> nil) and FFrame.TryGetValue(Slot, Off) then
  begin
    H := FUnw.OpenRange(UNW_CLASS, -Off, 0, 0, False, Lbl);
    if Lbl <> '' then Self.Emit(Lbl + ':');
  end;
  FCtorAllocPending := True;
  FCtorAllocClass := AClass;
  FCtorAllocSym := ASym;
  FCtorAllocLine := ALine;
  FCtorAllocSlot := Slot;
  { EmitCall takes the pending allocation on entry and checks it was
    emitted before it returns }
  EmitCall(AMethod, 'Create', AArgs, '', True, AMethod.VTableSlot);
  UnwStrOpndClose(H);
  EmitLoadSlot('x0', Slot);
  FOpndTop := FOpndTop - 1;
end;

{ Called once a construction's outermost constructor has returned, with the
  instance's owned reference in x0.  The instance is parked and covered as
  EmitCtorBodyCall's is, so an AfterConstruction that raises releases it --
  destroying it, as a raising constructor does. }
procedure TArm64Backend.EmitAfterConstruction(AClass: TTypeDesc;
  ADynamic: Boolean);
var
  RT: TRecordTypeDesc;
  VSlot, Off, H: Int;
  Impl, Slot, Lbl: string;
begin
  VSlot := AFTER_CONSTRUCTION_SLOT;
  Impl := '';
  if not ADynamic then
  begin
    if not (AClass is TRecordTypeDesc) then Exit;
    RT := TRecordTypeDesc(AClass);
    VSlot := RT.FindVTableSlot('AfterConstruction');
    if VSlot < 0 then Exit;
    Impl := RT.VTableEntryAt(VSlot).ImplName;
    if (Length(Impl) > 0) and (StrAt(Impl, 0) = Ord('$')) then
      Impl := StrCopyTail(Impl, 1);
    { TObject's is empty: nothing to call }
    if (Impl = '') or SameText(Impl, 'TObject_AfterConstruction') then Exit;
  end;
  Slot := OpndSlot(FOpndTop);
  FOpndTop := FOpndTop + 1;
  EmitStoreSlot('x0', Slot);
  H := -1;
  if (FUnw <> nil) and FFrame.TryGetValue(Slot, Off) then
  begin
    H := FUnw.OpenRange(UNW_CLASS, -Off, 0, 0, False, Lbl);
    if Lbl <> '' then Self.Emit(Lbl + ':');
  end;
  if ADynamic then
  begin
    Self.Emit(#9'ldr x9, [x0]');
    Self.Emit(Format(#9'ldr x9, [x9, #%d]', [(VSlot + 1) * 8]));
    Self.Emit(#9'blr x9');
  end
  else
    EmitCallSym(CodegenMangle(Impl));
  UnwStrOpndClose(H);
  EmitLoadSlot('x0', Slot);
  FOpndTop := FOpndTop - 1;
end;

{ x0 = the address of a record-CALL argument's buffer (sp-relative, in the
  outgoing area's RecBase region) just filled with the producing call's
  references.  The address goes into an x29-relative operand slot, covered
  as an indirect aggregate until the caller's release after the call, so a
  later argument or the callee that raises releases the record's managed
  fields.  Returns the range (-1: an unmanaged record, nothing parked). }
function TArm64Backend.UnwRecArgOpen(AArg: TASTExpr): Int;
var
  Slot, Lbl: string;
  Off: Int;
begin
  Result := -1;
  if RecretManagedClean(TRecordTypeDesc(AArg.ResolvedType)) then Exit;
  Slot := OpndSlot(FOpndTop);
  FOpndTop := FOpndTop + 1;
  EmitStoreSlot('x0', Slot);
  if (FUnw = nil) or not FFrame.TryGetValue(Slot, Off) then Exit;
  Result := FUnw.OpenRange(UNW_AGG, -Off, UNW_F_INDIRECT,
    UnwAggHookPtr(AArg.ResolvedType), False, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
end;

{ An owned object reference just stored in frame slot ASlot, released by
  the caller once a call is done: a CLASS range until then (-1: no tables). }
function TArm64Backend.UnwClassSlotOpen(const ASlot: string): Int;
var
  Off: Int;
  Lbl: string;
begin
  Result := -1;
  if (FUnw = nil) or not FFrame.TryGetValue(ASlot, Off) then Exit;
  Result := FUnw.OpenRange(UNW_CLASS, -Off, 0, 0, False, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
end;

{ x0 = an owned value the code keeps below sp (pushed) until its release:
  a copy goes into an x29-relative operand slot, covered as AKind, so a raise
  before that release releases it.  The caller drops the slot (FOpndTop)
  once the range is closed. }
function TArm64Backend.UnwShadowOpen(AKind: Int): Int;
var
  Slot, Lbl: string;
  Off: Int;
begin
  Result := -1;
  Slot := OpndSlot(FOpndTop);
  FOpndTop := FOpndTop + 1;
  EmitStoreSlot('x0', Slot);
  if (FUnw = nil) or not FFrame.TryGetValue(Slot, Off) then Exit;
  Result := FUnw.OpenRange(AKind, -Off, 0, 0, False, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
end;

function TArm64Backend.UnwResultOpen(AType: TTypeDesc; const ADest: string;
  ASpOff: Int): Int;
var
  K, Off, Hook: Int;
  Slot, Lbl: string;
begin
  Result := -1;
  if AType = nil then Exit;
  if AType.IsString() then
    Exit(UnwShadowOpen(UNW_STR));
  if AType.Kind = tyClass then
    Exit(UnwShadowOpen(UNW_CLASS));
  if AType.Kind = tyDynArray then
    Exit(UnwShadowOpen(UNW_DYN));
  Hook := 0;
  if AType.Kind = tyInterface then
    K := UNW_INTF
  else if ArcTypeIsRefClosure(AType) then
    K := UNW_REFENV
  else if ArcTypeHasManagedContent(AType) then
    K := UNW_AGG
  else
    Exit;
  if ADest <> '' then
  begin
    if (FUnw = nil) or not FFrame.TryGetValue(ADest, Off) then Exit;
    if K = UNW_AGG then
      Hook := UnwAggHookPtr(AType);
    Result := FUnw.OpenRange(K, -Off, 0, Hook, False, Lbl);
  end
  else if (ASpOff >= 0) and (K = UNW_AGG) then
  begin
    Slot := OpndSlot(FOpndTop);
    FOpndTop := FOpndTop + 1;
    EmitAddSubImm('add', 'x9', 'sp', ASpOff);
    EmitStoreSlot('x9', Slot);
    if (FUnw = nil) or not FFrame.TryGetValue(Slot, Off) then Exit;
    Result := FUnw.OpenRange(K, -Off, UNW_F_INDIRECT, UnwAggHookPtr(AType),
      False, Lbl);
  end
  else
    Exit;
  if Lbl <> '' then Self.Emit(Lbl + ':');
end;

procedure TArm64Backend.EmitOwnedRecvRelease(const ASlot: string;
  AType: TTypeDesc; const ADest: string; ASpOff: Int);
var
  Top, H: Int;
begin
  Top := FOpndTop;
  H := UnwResultOpen(AType, ADest, ASpOff);
  Self.Emit(#9'stp x0, x1, [sp, #-16]!');
  Self.Emit(#9'stp d0, d1, [sp, #-16]!');
  Self.Emit(#9'stp d2, d3, [sp, #-16]!');
  EmitLoadSlot('x0', ASlot);
  EmitCallSym('_ClassRelease');
  Self.Emit(#9'ldp d2, d3, [sp], #16');
  Self.Emit(#9'ldp d0, d1, [sp], #16');
  Self.Emit(#9'ldp x0, x1, [sp], #16');
  UnwStrOpndClose(H);
  FOpndTop := Top;
end;

{ The release kind of an owned string transient: an rc = 1 result, or an
  rc = 0 one (concat, built-in) that takes addref + release. }
function TArm64Backend.UnwStrKindOf(AExpr: TASTExpr): Int;
begin
  if ArcExprOwnsRef(AExpr) then Result := UNW_STR else Result := UNW_STR0;
end;

function TArm64Backend.StrTransSlot(AIdx: Int): string;
begin
  { the AIdx'th owned-transient park slot of this frame.  The first
    STRTRANS_SLOTS are reserved up front; a call with more owned transient
    arguments, or calls nested deeper, get theirs added to the frame here. }
  Result := '__strtrans.n' + IntToStr(AIdx);
  if not FFrame.ContainsKey(Result) then
    AddLocal(Result, 8);
end;

procedure TArm64Backend.DeferNativeClassRelease;
begin
  { record the owned-transient base pointer (in x0) into the next free
    _pendrel slot; the caller keeps the borrowed field value }
  DeferNativeRelease('_ClassRelease');
end;

procedure TArm64Backend.DeferNativeRelease(const AReleaseSym: string);
begin
  { as DeferNativeClassRelease, for any owned transient whose release is a
    one-argument RTL call on the value in x0 (an owned dyn array subscripted
    in place: MakeArr()[I], D['k'][I]).  A full pool grows by one slot: a
    statement may defer any number of releases (ten MkObj().R.A[I] terms in
    one sum used to be a NotYet). }
  if FPendingRelCount >= FPendRelSlots then
  begin
    AddLocal(Format('_pendrel.n%d', [FPendRelSlots]), 8);
    FPendRelSlots := FPendRelSlots + 1;
  end;
  if FPendingRelCount >= Length(FPendingRelSyms) then
  begin
    SetLength(FPendingRelSyms, FPendingRelCount + PENDREL_SLOTS);
    SetLength(FPendingRelTypes, FPendingRelCount + PENDREL_SLOTS);
  end;
  EmitStoreSlot('x0', Format('_pendrel.n%d', [FPendingRelCount]));
  UnwPendOpen(FPendingRelCount);
  FPendingRelSyms[FPendingRelCount] := AReleaseSym;
  FPendingRelTypes[FPendingRelCount] := nil;
  FPendingRelCount := FPendingRelCount + 1;
  FPendRelUsed := True;
end;

function TArm64Backend.DeferAggRelease(AType: TTypeDesc): Boolean;
begin
  { x0 = the ADDRESS of an aggregate scratch holding +1 managed content (a
    static-array call result): release it in place at the statement end.
    Returns False when the type has nothing to release. }
  Result := ArcTypeHasManagedContent(AType);
  if Result then
  begin
    DeferNativeRelease('');
    FPendingRelTypes[FPendingRelCount - 1] := AType;
  end;
end;

procedure TArm64Backend.EmitPendRelSlotsZero;
var
  I: Int;
begin
  { A deferred release is armed only when the expression that defers runs,
    but the statement-end flush is unconditional -- `(I > 2) and
    (MakeA().B.V = 7)` skips the call on some iterations.  So every slot
    starts at nil (written right after the frame reserve, in a frame that
    defers at all) and the flush re-nils it, and a skipped evaluation
    releases nil -- a no-op (BUG-20261009-pendrel-stale-slot). }
  if not FPendRelUsed then
    Exit;
  for I := 0 to FPendRelSlots - 1 do
    EmitStoreSlot('xzr', Format('_pendrel.n%d', [I]));
end;

procedure TArm64Backend.EmitPendingRelease(AIdx: Int; ALeaving: Boolean);
var
  SkipLbl, Slot: string;
begin
  Slot := Format('_pendrel.n%d', [AIdx]);
  EmitLoadSlot('x0', Slot);
  { on a way out the slot's unwind range stays open: a raise from the release
    must not find the pointer there }
  if ALeaving then
    EmitStoreSlot('xzr', Slot)
  else
    UnwPendClose(AIdx);
  if FPendingRelTypes[AIdx] <> nil then
  begin
    { an aggregate scratch: release its managed content in place (a nil
      slot -- the deferring operand was skipped -- releases nothing) }
    SkipLbl := NewLabel('pendagg');
    Self.Emit(#9'cbz x0, ' + SkipLbl);
    Self.Emit(#9'str x19, [sp, #-16]!');
    Self.Emit(#9'mov x19, x0');
    Self.EmitManagedReleaseAt(FPendingRelTypes[AIdx], 'x19', True);
    Self.Emit(#9'ldr x19, [sp], #16');
    Self.Emit(SkipLbl + ':');
  end
  else
    EmitCallSym(FPendingRelSyms[AIdx]);
  if not ALeaving then
    EmitStoreSlot('xzr', Slot);
end;

procedure TArm64Backend.EmitLeavePendingReleases(AMark: Int);
var
  I: Int;
begin
  { Exit releases what the enclosing statements hold (a for-in's array, a
    call's result) after EmitNonLocalLeave has run every finally body on
    the way out.  So a destructor that raises during one of these releases
    is caught by the caller's handler, not by a try..except of this routine
    around the loop: the routine's own regions are already left. }
  for I := FPendingRelCount - 1 downto AMark do
    Self.EmitPendingRelease(I, True);
end;

procedure TArm64Backend.FlushNativePendingReleases(AMark: Int);
begin
  { LIFO-release every base deferred since the mark, resetting the count.
    Emitted at the leaf-statement boundary where x0 is free. }
  while FPendingRelCount > AMark do
  begin
    FPendingRelCount := FPendingRelCount - 1;
    Self.EmitPendingRelease(FPendingRelCount, False);
  end;
end;

procedure TArm64Backend.EmitTlvAddr(const ASym: string);
begin
  { The sequence below is Mach-O's TLV descriptor call.  An ELF arm64 target
    (linux-arm64, freebsd-arm64) needs the TLS-descriptor or local-exec
    (tpidr_el0) model instead; emitting the Mach-O shape there was a silent
    miscompile, so refuse it until that model lands. }
  if FTarget.OS <> osMacOS then
    NotYet('threadvar access on an ELF arm64 target (needs the ELF TLS ' +
      'model; the Mach-O TLV sequence is all this backend emits)', nil);
  { Mach-O TLV access: get the descriptor's address, load its thunk (dyld
    resolved it to _tlv_get_addr at bind time) and call it with x0 =
    &descriptor; the thunk returns the per-thread address in x0.  Clobbers
    caller-saved registers, like any call.

    ADDRESS-OF, not load-through-a-slot: adrp + ADD with PLAIN @PAGE/@PAGEOFF.
    The descriptor is always defined in THIS image (we emit every TLV we use), so
    its address can be formed directly and no indirection slot is needed.

    Two earlier rounds each got half of this right, and the pairing is the whole
    point — the ADD and the PLAIN relocation must change together:

      * adrp+ADD with @TLVPPAGEOFF: ld rejects it outright, because
        ARM64_RELOC_TLVP_LOAD_PAGEOFF12 is defined to sit on a LOAD ("relocation
        on non-LDR instruction").  That is BUG-20260726-arm64-tlv-nonldr-reloc.
      * adrp+LDR with @TLVPPAGEOFF (Apple's canonical form): correct ONLY if the
        linker either materialises a __thread_ptrs slot or RELAXES the load into
        an add.  Ours relaxes; Apple's ld did NEITHER for our objects — it
        resolved the TLVP reloc directly, leaving `ldr x0,[x0,#off]` reading the
        descriptor's FIRST WORD instead of its address.  One dereference too
        many, so `blr x9` jumped through the thunk pointer's contents.  Verified
        by disassembling both binaries: the internal link shows
        `add x0, x0, #0x9d8`, the cc link `ldr x0, [x0, #0x278]`.  That is why
        cc-linked binaries — native AND qbe — segfaulted before reaching main.

    Plain @PAGE/@PAGEOFF needs no relaxation and no slot, so BOTH linkers agree.
    Confirmed on hardware: assembling this sequence with clang, linking with cc
    and running it returns cleanly.  See ARM64_TLS_SEGFAULT_FEEDBACK.md for the
    original evidence chain. }
  Self.Emit(Format(#9'adrp x0, _tv.%s@PAGE', [ASym]));
  Self.Emit(Format(#9'add x0, x0, _tv.%s@PAGEOFF', [ASym]));
  Self.Emit(#9'ldr x9, [x0]');
  Self.Emit(#9'blr x9');
end;

function TArm64Backend.EmitCapturedBase(const AReg, AName: string;
  AWantValue, AIsVarParam: Boolean): Boolean;
{ leg 19: when AName is a variable CAPTURED from an enclosing routine and used
  as a field-access base / method-call receiver, load it through its hidden
  '_cap.<Name>' pointer slot instead of the (non-existent) bare frame slot.
  The '_cap.' slot holds &<Name>.
    AWantValue=True  -> AReg receives the VALUE stored in <Name> (one deref) —
                        e.g. a class instance pointer held by a class-typed
                        capture.  A captured var-param needs a further deref
                        (its storage holds the caller's address).
    AWantValue=False -> AReg receives the ADDRESS of <Name>'s storage (the
                        '_cap.' value itself) — e.g. a captured RECORD base;
                        a captured var-param derefs once to the caller's addr.
  Returns True when it handled the load (AName was captured), False otherwise
  so the caller runs its normal bare path.  Mirrors x86-64 EmitVarBaseToReg. }
begin
  Result := False;
  if not IsCaptured(AName) then Exit;
  EmitLoadSlot(AReg, '_cap.' + AName);
  if AWantValue then
  begin
    Self.Emit(Format(#9'ldr %s, [%s]', [AReg, AReg]));
    if AIsVarParam then
      Self.Emit(Format(#9'ldr %s, [%s]', [AReg, AReg]));
  end
  else if AIsVarParam then
    Self.Emit(Format(#9'ldr %s, [%s]', [AReg, AReg]));
  Result := True;
end;

procedure TArm64Backend.EmitLoadSlot(const AReg, AName: string);
var
  Off: Int;
  Sym: string;
begin
  if PromoMove(AReg, AName, False) then
    Exit;
  if FFrame.TryGetValue(AName, Off) then
  begin
    if FPromo <> nil then
      FPromo.NoteSlotUse(AName);
    if Off <= 256 then
      Self.Emit(Format(#9'ldur %s, [x29, #-%d]', [AReg, Off]))
    else
    begin
      EmitAddSubImm('sub', 'x9', 'x29', Off);
      Self.Emit(Format(#9'ldr %s, [x9]', [AReg]));
    end;
    Exit;
  end;
  Sym := GlobalSym(AName);
  if TlvSlotAddrToX0(AName, Sym) then
  begin
    Self.Emit(Format(#9'ldr %s, [x0]', [AReg]));
    Exit;
  end;
  if (FGlobalNames.IndexOf(Sym) >= 0) or
     IsSymTableVar(AName) then
  begin
    { registered here, or a cross-unit variable defined in a dependency's
      object — the assembler emits a reloc for the undefined symbol }
    Self.Emit(Format(#9'adrp x9, _g.%s@PAGE', [Sym]));
    Self.Emit(Format(#9'ldr %s, [x9, _g.%s@PAGEOFF]', [AReg, Sym]));
    Exit;
  end;
  InternalError('load of ''' + AName + ''', which is neither a frame slot ' +
    'nor a global (a captured name is reached through its ''_cap.'' slot)',
    nil);
end;

procedure TArm64Backend.EmitStoreByWidth(const AValReg, AAddrReg: string;
  AType: TTypeDesc);
var
  W: Int;
begin
  { A frame SLOT is always 8 bytes, so a store into one can be full width.
    Storage that is only as wide as its declared type cannot: writing 8 bytes
    into a 4-byte Integer overwrites the 4 bytes after it.  AType = nil means
    the caller could not resolve a width — keep the full-width store rather
    than guess narrow, which would leave the upper bytes stale. }
  if AType = nil then
  begin
    Self.Emit(Format(#9'str %s, [%s]', [AValReg, AAddrReg]));
    Exit;
  end;
  W := AType.RawSize();
  case W of
    1: Self.Emit(Format(#9'strb w%s, [%s]',
         [Copy(AValReg, 1, Length(AValReg) - 1), AAddrReg]));
    2: Self.Emit(Format(#9'strh w%s, [%s]',
         [Copy(AValReg, 1, Length(AValReg) - 1), AAddrReg]));
    4: Self.Emit(Format(#9'str w%s, [%s]',
         [Copy(AValReg, 1, Length(AValReg) - 1), AAddrReg]));
  else
    Self.Emit(Format(#9'str %s, [%s]', [AValReg, AAddrReg]));
  end;
end;

{ True when AExpr is a var/out argument whose storage is a plain 8-byte
  variable SLOT holding a sub-64-bit integer — the only shape that needs
  re-widening after the callee's narrow store.  The three excluded forms are the
  ones EmitRecIdentAddr routes away from EmitSlotAddr: a var-param forward (the
  slot holds the caller's ADDRESS), a captured variable (reached via '_cap.'),
  and an implicit-Self field (no slot exists for it).  The captured case is
  screened in EmitNormaliseNarrowSlot, which can reach IsCaptured. }
function IsRewidenableVarSlot(AExpr: TASTExpr): Boolean;
begin
  Result := False;
  if not (AExpr is TIdentExpr) then Exit;
  if AExpr.ResolvedType = nil then Exit;
  if not IsIntFam(AExpr.ResolvedType) then Exit;
  if AExpr.ResolvedType.RawSize() >= 8 then Exit;
  if TIdentExpr(AExpr).ParamMode = pmVar then Exit;
  if TIdentExpr(AExpr).IsImplicitSelf and
     (TIdentExpr(AExpr).ImplicitFieldInfo <> nil) then Exit;
  Result := True;
end;

procedure TArm64Backend.EmitNormaliseNarrowSlot(const AName: string;
  AType: TTypeDesc);
var
  W: Int;
  Sh: Int;
begin
  { A frame slot (and a scalar global — both are 8 bytes, .balign 8/.zero 8) is
    READ 64-bit wide by EmitLoadSlot, but a callee writing through a var/out
    parameter stores only the declared width, as the ABI requires: the target may
    be a 4-byte record field, and writing 8 bytes there corrupts the next field
    (BUG-20260726-arm64-varparam-store-width).  When the target IS a full slot,
    that leaves the slot's upper bytes stale, so the next 64-bit read of the
    variable yields a value that is right in 32 bits and wrong in 64 —
    comparisons still worked while WriteLn/Format/Int64() printed a zero-extended
    number (BUG-20260726-arm64-varparam-slot-not-rewidened).
    So after such a call the slot is re-widened here, from the width and
    signedness the variable actually has. }
  if AType = nil then Exit;
  W := AType.RawSize();
  if W >= 8 then Exit;
  { a captured variable has no bare frame slot — it is reached through '_cap.',
    and EmitSlotAddr would mistake the name for a global }
  if IsCaptured(AName) then Exit;
  EmitSlotAddr('x9', AName);
  if W = 4 then
  begin
    if IsUnsignedIntA64(AType) then
      Self.Emit(#9'ldr w0, [x9]')      { zero-extends into x0 }
    else
      Self.Emit(#9'ldrsw x0, [x9]');
    Self.Emit(#9'str x0, [x9]');
    Exit;
  end;
  { 1- and 2-byte: only the zero-extending loads exist (there is no ldrsb/ldrsh
    in the internal assembler), so a signed narrow type is sign-extended with the
    shift pair — lsl to put its sign bit at bit 63, asr to smear it back. }
  if W = 2 then
  begin
    Self.Emit(#9'ldrh w0, [x9]');
    Sh := 48;
  end
  else
  begin
    Self.Emit(#9'ldrb w0, [x9]');
    Sh := 56;
  end;
  if not IsUnsignedIntA64(AType) then
  begin
    Self.Emit(Format(#9'lsl x0, x0, #%d', [Sh]));
    Self.Emit(Format(#9'asr x0, x0, #%d', [Sh]));
  end;
  Self.Emit(#9'str x0, [x9]');
end;

procedure TArm64Backend.EmitStoreSlot(const AReg, AName: string);
var
  Off: Int;
  Sym, Scr: string;
begin
  if PromoMove(AReg, AName, True) then
    Exit;
  { the address goes through x9, unless the value is in it }
  Scr := 'x9';
  if AReg = 'x9' then
    Scr := 'x16';
  if FFrame.TryGetValue(AName, Off) then
  begin
    if FPromo <> nil then
      FPromo.NoteSlotUse(AName);
    if Off <= 256 then
      Self.Emit(Format(#9'stur %s, [x29, #-%d]', [AReg, Off]))
    else
    begin
      EmitAddSubImm('sub', Scr, 'x29', Off);
      Self.Emit(Format(#9'str %s, [%s]', [AReg, Scr]));
    end;
    Exit;
  end;
  Sym := GlobalSym(AName);
  if IsTlvSlot(AName, Sym) then
  begin
    { park the value across the thunk call }
    Self.Emit(Format(#9'str %s, [sp, #-16]!', [AReg]));
    TlvSlotAddrToX0(AName, Sym);
    Self.Emit(#9'mov x9, x0');
    Self.Emit(#9'ldr x0, [sp], #16');
    Self.Emit(#9'str x0, [x9]');
    Exit;
  end;
  if (FGlobalNames.IndexOf(Sym) >= 0) or
     IsSymTableVar(AName) then
  begin
    Self.Emit(Format(#9'adrp %s, _g.%s@PAGE', [Scr, Sym]));
    Self.Emit(Format(#9'str %s, [%s, _g.%s@PAGEOFF]', [AReg, Scr, Sym]));
    Exit;
  end;
  InternalError('store to ''' + AName + ''', which is neither a frame slot ' +
    'nor a global (a captured name is reached through its ''_cap.'' slot)',
    nil);
end;

{ True for a type register promotion can hold: an unmanaged integer-family
  scalar (Boolean and enumerations included) or a raw pointer. }
function PromoTypeOk(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
    (IsIntFam(AType) or (AType.Kind in [tyPointer, tyPChar]));
end;

{ When AName is promoted in the routine being emitted: moves it into AReg
  (AStore False) or AReg into it (AStore True) and answers True.  Only a
  64-bit general register (or xzr, stored) can be moved; any other form
  fails the promoted emission. }
function TArm64Backend.PromoMove(const AReg, AName: string;
  AStore: Boolean): Boolean;
var
  R: string;
begin
  Result := False;
  if FPromo = nil then Exit;
  R := FPromo.RegOf(AName);
  if R = '' then Exit;
  Result := True;
  if not (((Length(AReg) >= 2) and (Copy(AReg, 0, 1) = 'x') and
           (StrAt(AReg, 1) >= Ord('0')) and (StrAt(AReg, 1) <= Ord('9'))) or
          (AStore and (AReg = 'xzr'))) then
  begin
    FPromo.Fail(AName + ' moved through ' + AReg);
    Exit;
  end;
  if AStore then
    Self.Emit(Format(#9'mov %s, %s', [R, AReg]))
  else if AReg <> R then
    Self.Emit(Format(#9'mov %s, %s', [AReg, R]));
end;

{ Saves (AStore True) or restores the pool registers the routine uses, in
  the '__promo.save' frame slots. }
procedure TArm64Backend.EmitPromoSaveRestore(AStore: Boolean);
var
  I, Base, Off: Int;
  Op: string;
begin
  if (FPromo = nil) or (FPromo.PromotedNames().Count = 0) then Exit;
  if not FFrame.TryGetValue('__promo.save', Base) then
    InternalError('promoted routine without a __promo_save slot', nil);
  if AStore then Op := 'stur' else Op := 'ldur';
  for I := 0 to FPromo.PromotedNames().Count - 1 do
  begin
    Off := Base - 8 * I;
    if Off <= 256 then
      Self.Emit(Format(#9'%s %s, [x29, #-%d]', [Op, PromoPoolReg(I), Off]))
    else
    begin
      EmitAddSubImm('sub', 'x9', 'x29', Off);
      if AStore then Op := 'str' else Op := 'ldr';
      Self.Emit(Format(#9'%s %s, [x9]', [Op, PromoPoolReg(I)]));
      if AStore then Op := 'stur' else Op := 'ldur';
    end;
  end;
end;

{ A second guard after a promoted body is emitted: no x29 operand may still
  name a promoted variable's slot. }
procedure TArm64Backend.PromoScanBody(const ABody: string);
var
  I, Off: Int;
  Name: string;
begin
  if (FPromo = nil) or (FPromo.PromotedNames().Count = 0) then Exit;
  for I := 0 to FPromo.PromotedNames().Count - 1 do
  begin
    Name := FPromo.PromotedNames().Strings[I];
    if not FFrame.TryGetValue(Name, Off) then Continue;
    if (Pos(Format('[x29, #-%d]', [Off]), ABody) >= 0) or
       (Pos(Format(', x29, #%d', [Off]) + #10, ABody) >= 0) then
      FPromo.Fail('slot of ' + Name + ' in the emitted text');
  end;
end;

function TArm64Backend.IsIntLeaf(AExpr: TASTExpr): Boolean;
var
  Id: TIdentExpr;
begin
  Result := False;
  if AExpr is TIntLiteral then
    Exit(True);
  if not (AExpr is TIdentExpr) or (AExpr.ResolvedType = nil) then
    Exit;
  Id := TIdentExpr(AExpr);
  if Id.IsConstant then
    Exit(IsIntFam(AExpr.ResolvedType) and (Id.ConstArraySymbol = ''));
  if not PromoTypeOk(AExpr.ResolvedType) or Id.IsGlobal or Id.IsThreadVar or
     Id.IsImplicitSelf or Id.IsImplicitSelfMethod or Id.IsMetaclassRef or
     (Id.QualifierUnit <> '') or (Id.LoweredExpr <> nil) or
     (Id.ParamMode = pmVar) or IsCaptured(Id.Name) then
    Exit;
  if IsPromotedLeaf(AExpr) then
    Exit(True);
  { a narrower variable is read at its exact width (see EmitExprToX0) }
  Result := FFrame.ContainsKey(Id.Name) and (AExpr.ResolvedType.RawSize() = 8);
end;

function TArm64Backend.IsPromotedLeaf(AExpr: TASTExpr): Boolean;
begin
  Result := (FPromo <> nil) and (AExpr is TIdentExpr) and
    not TIdentExpr(AExpr).IsConstant and
    (TIdentExpr(AExpr).ParamMode <> pmVar) and
    (FPromo.RegOf(TIdentExpr(AExpr).Name) <> '');
end;

procedure TArm64Backend.EmitIntLeafTo(AExpr: TASTExpr; const AReg: string);
begin
  if AExpr is TIntLiteral then
    EmitIntLiteral(AReg, TIntLiteral(AExpr).Value)
  else if TIdentExpr(AExpr).IsConstant then
    EmitIntLiteral(AReg, TIdentExpr(AExpr).ConstValue)
  else
    EmitLoadSlot(AReg, TIdentExpr(AExpr).Name);   { a promoted one: a mov }
end;

function TArm64Backend.PromotedLeafReg(AExpr: TASTExpr): string;
begin
  Result := FPromo.RegOf(TIdentExpr(AExpr).Name);
end;

function TArm64Backend.Narrow32Fusable(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
    (AType.Kind in [tyInteger, tyEnum, tyUInt32, tyByte, tyWord, tySmallInt,
                    tyInt8]);
end;

procedure TArm64Backend.PromoLoopEnter();
begin
  if FPromo <> nil then
    FPromo.LoopDepth := FPromo.LoopDepth + 1;
end;

procedure TArm64Backend.PromoLoopLeave();
begin
  if FPromo <> nil then
    FPromo.LoopDepth := FPromo.LoopDepth - 1;
end;

procedure TArm64Backend.PromoDecide(ADecl: TMethodDecl; const ASym: string);
var
  Cands, Chosen: TStringList;
  I, J: Int;
  P: TMethodParam;
  VD: TVarDecl;
  Line, Why: string;
begin
  if (FPromo = nil) or FPromo.SecondPass then Exit;
  Why := '';
  if FDbgFacts <> nil then
    Why := 'debug'
  else if FPromo.HasTry then
    Why := 'try'
  else if (FPromoOnly <> '') and (ASym <> FPromoOnly) then
    Why := 'only'
  else if (FPromoLimit >= 0) and (FPromoCount >= FPromoLimit) then
    Why := 'limit';
  if Why <> '' then
    Line := ASym + ': none (' + Why + ')'
  else
  begin
    Cands := TStringList.Create();
    Cands.CaseSensitive := True;
    try
      for I := 0 to ADecl.Params.Count - 1 do
      begin
        P := TMethodParam(ADecl.Params.Items[I]);
        if not P.IsVarParam and not P.IsOpenArray and
           PromoTypeOk(P.ResolvedType) then
          Cands.Add(P.ParamName);
      end;
      if FIsFunction and PromoTypeOk(ADecl.ResolvedReturnType) then
        Cands.Add('Result');
      for I := 0 to ADecl.Body.Decls.Count - 1 do
      begin
        VD := TVarDecl(ADecl.Body.Decls.Items[I]);
        if PromoTypeOk(VD.ResolvedType) then
          for J := 0 to VD.Names.Count - 1 do
            Cands.Add(VD.Names.Strings[J]);
      end;
      { hidden slots (counted loops' bounds), after the declared names }
      for I := 0 to FPromo.Hidden().Count - 1 do
        Cands.Add(FPromo.Hidden().Strings[I]);
      Chosen := ChoosePromotions(FPromo, Cands);
      try
        if Chosen.Count = 0 then
          Line := ASym + ': none (no candidates)'
        else
        begin
          Line := ASym + ':';
          for I := 0 to Chosen.Count - 1 do
            Line := Line + ' ' + Chosen.Strings[I] + '=' + PromoPoolReg(I);
          FPromoCount := FPromoCount + 1;
        end;
        FPromoChoice.Free();
        FPromoChoice := Chosen;
        Chosen := nil;
      finally
        Chosen.Free();
      end;
    finally
      Cands.Free();
    end;
  end;
  if GArm64PromoTrace <> nil then
    GArm64PromoTrace.Add(Line);
  if FPromoLog then
    WriteLn(StdErr, 'promo: ' + Line);
end;

{ The address of AName's slot for an exact-width read of a narrow integer
  variable, used at once by the read (EmitExprToX0Aux): unlike EmitSlotAddr,
  the address goes nowhere else, so it is a use of the name, not a reason to
  keep it in its slot. }
procedure TArm64Backend.EmitNarrowReadAddr(const AReg, AName: string);
var
  Off: Int;
begin
  if FFrame.TryGetValue(AName, Off) then
  begin
    if FPromo <> nil then
    begin
      FPromo.NoteSlotUse(AName);
      if FPromo.RegOf(AName) <> '' then
        FPromo.Fail('narrow read address of ' + AName);
    end;
    EmitAddSubImm('sub', AReg, 'x29', Off);
    Exit;
  end;
  EmitSlotAddr(AReg, AName);
end;

procedure TArm64Backend.EmitSlotAddr(const AReg, AName: string);
var
  Off: Int;
  Sym: string;
begin
  if FFrame.TryGetValue(AName, Off) then
  begin
    { the address may be kept, passed or stored: the name stays in its slot }
    if FPromo <> nil then
    begin
      FPromo.Spoil(AName);
      if FPromo.RegOf(AName) <> '' then
        FPromo.Fail('address of ' + AName);
    end;
    EmitAddSubImm('sub', AReg, 'x29', Off);
    Exit;
  end;
  Sym := GlobalSym(AName);
  if TlvSlotAddrToX0(AName, Sym) then
  begin
    if AReg <> 'x0' then
      Self.Emit(Format(#9'mov %s, x0', [AReg]));
    Exit;
  end;
  if (FGlobalNames.IndexOf(Sym) >= 0) or
     IsSymTableVar(AName) then
  begin
    Self.Emit(Format(#9'adrp %s, _g.%s@PAGE', [AReg, Sym]));
    Self.Emit(Format(#9'add %s, %s, _g.%s@PAGEOFF', [AReg, AReg, Sym]));
    Exit;
  end;
  InternalError('address of ''' + AName + ''', which is neither a frame ' +
    'slot nor a global (a captured name is reached through its ''_cap.'' ' +
    'slot)', nil);
end;

procedure TArm64Backend.EmitRecIdentAddr(const AReg: string; AE: TIdentExpr);
begin
  { address of a record-valued identifier: a captured outer var's '_cap.'
    slot IS its address (leg 17); an implicit-Self FIELD lives at Self +
    field offset (no frame slot exists for it); a var param's slot holds the
    caller's address; everything else is a frame slot }
  if AE.ConstArraySymbol <> '' then
  begin
    { a typed constant (const C: T4 = (...)) has no slot: its storage is
      its data blob, so R.F := C copies out of the blob.  Without this a
      record-field store of C stopped with 'neither a frame slot nor a
      global' (GH #260) }
    Self.Emit(Format(#9'adrp %s, %s@PAGE',
      [AReg, CodegenMangle(AE.ConstArraySymbol)]));
    Self.Emit(Format(#9'add %s, %s, %s@PAGEOFF',
      [AReg, AReg, CodegenMangle(AE.ConstArraySymbol)]));
    Exit;
  end;
  if IsCaptured(AE.Name) then
  begin
    EmitLoadSlot(AReg, '_cap.' + AE.Name);
    if AE.ParamMode = pmVar then
      Self.Emit(Format(#9'ldr %s, [%s]', [AReg, AReg]));
    Exit;
  end;
  if AE.IsImplicitSelf and (AE.ImplicitFieldInfo <> nil) then
  begin
    EmitLoadSlot(AReg, 'Self');
    if TFieldInfo(AE.ImplicitFieldInfo).Offset <> 0 then
      EmitAddSubImm('add', AReg, AReg,
        TFieldInfo(AE.ImplicitFieldInfo).Offset);
    Exit;
  end;
  if AE.ParamMode = pmVar then
  begin
    EmitLoadSlot(AReg, AE.Name);
    Exit;
  end;
  EmitSlotAddr(AReg, AE.Name);
end;

procedure TArm64Backend.EmitMemberConstArrayAddrToX0(AFA: TFieldAccessExpr);
var
  SAT: TStaticArrayTypeDesc;
begin
  if (AFA.PropIndexExpr <> nil) and (AFA.ConstArrayType <> nil) then
  begin
    SAT := TStaticArrayTypeDesc(AFA.ConstArrayType);
    Self.EmitExprToX0(AFA.PropIndexExpr);
    if SAT.LowBound <> 0 then
    begin
      EmitIntLiteral('x9', SAT.LowBound);
      Self.Emit(#9'sub x0, x0, x9');
    end;
    EmitIntLiteral('x9', SAT.ElementType.RawSize());
    Self.Emit(#9'mul x0, x0, x9');
    Self.Emit(Format(#9'adrp x9, %s@PAGE', [CodegenMangle(AFA.ConstArraySymbol)]));
    Self.Emit(Format(#9'add x9, x9, %s@PAGEOFF',
      [CodegenMangle(AFA.ConstArraySymbol)]));
    Self.Emit(#9'add x0, x9, x0');
    Exit;
  end;
  Self.Emit(Format(#9'adrp x0, %s@PAGE', [CodegenMangle(AFA.ConstArraySymbol)]));
  Self.Emit(Format(#9'add x0, x0, %s@PAGEOFF',
    [CodegenMangle(AFA.ConstArraySymbol)]));
end;

procedure TArm64Backend.EmitRecFieldAddrToX0(AFA: TFieldAccessExpr);
begin
  { x0 := ADDRESS of the record VALUE named by a field access — the
    base for a chained read like FTok.Token.TextStart, where Token is a
    record-typed field and the outer access needs its address }
  { a record-typed PROPERTY read (Obj.ListField[I] on a TList<TRec>, which
    the semantic pass resolves to a getter call): its value is the getter's
    result, materialised into a temp -- not the field slot.  Computing the
    slot address ignored both the getter and the index, so H.Toks[0].Line
    read H + 8 + 16 (garbage, then a crash).  EmitRecAddrToX0 already
    routes this shape the same way. }
  if RecordPropRead(AFA) <> nil then
  begin
    { (the temp owns the getter result's managed fields; the address
      consumer copies with a retain, so the temp is released at the
      statement end -- it leaked a string per O.R.A[1]) }
    EmitRecPropToTemp(RecordPropRead(AFA));
    DeferAggRelease(AFA.ResolvedType);
    Exit;
  end;
  if AFA.IsClassVarRead then
  begin
    { TFoo.StaticVar.F: the record is the one shared global }
    EmitDroppedRecv(AFA.Base);
    EmitSlotAddr('x0', AFA.ClassVarEmitName);
    Exit;
  end;
  if AFA.ConstArraySymbol <> '' then
  begin
    { a member const ARRAY, or one row of a multi-dimensional one, as the
      source of an aggregate copy (Rec.R := TK.K1, Obj.R := TK.KG[I]): its
      storage is the data blob -- it has no field }
    EmitMemberConstArrayAddrToX0(AFA);
    Exit;
  end;
  if AFA.FieldInfo = nil then
    InternalError('address of a field access with no field (properties ' +
      'and static reads are handled above; the front end resolves the rest)',
      AFA);
  { record-typed ELEMENT of an array field (Obj.ArrField[I] as an rvalue, e.g.
    Sec.Relocs[J]): the field itself is an array, not the record — its element
    address needs the subscript scaled in AND, for a dynarray field, the data
    pointer DEREFERENCED.  EmitFieldElemAddr does exactly that.  Falling through
    to the plain-field path below yields &field-slot (missing both the deref and
    the index), which reads the dynarray header/neighbouring fields as the
    record — the arm64-only store/read asymmetry behind the Mach-O writer's
    corrupt-reloc crash (macOS arm64, 2026-07-24). }
  if AFA.IsArrayAccess then
  begin
    EmitFieldElemAddr(AFA);
    Exit;
  end;
  if AFA.Base <> nil then
  begin
    if AFA.IsClassAccess then
    begin
      { chained CLASS base: the base expression yields the instance pointer.
        An OWNED transient base (MakeObj().Rec.Sum(), Bump(MakeObj().N))
        must outlive every use of the address, so its release is deferred to
        the statement boundary (P3-7) }
      Self.EmitExprToX0(AFA.Base);
      if ArcExprOwnsRef(AFA.Base) then
        DeferNativeClassRelease();
    end
    else if (AFA.Base.ResolvedType <> nil) and
            (AFA.Base.ResolvedType.Kind = tyRecord) then
      { chained RECORD-field base (leg 24): the base is itself a record-typed
        field/ident/element — recurse to its ADDRESS (no deref), then add this
        field's offset.  Handles Rec.RecField.Field / A.B.C. }
      EmitRecAddrToX0(AFA.Base)
    else
      InternalError('chained field base is neither a class nor a record', AFA);
  end
  else if AFA.IsImplicitSelf then
    EmitLoadSlot('x0', 'Self')
  else if AFA.IsClassAccess then
    { the instance pointer: through a capture, and one deref further for a
      var-param class base (its slot holds the caller's variable address) }
    EmitInstBase('x0', AFA.RecordName, AFA.IsVarParam, nil)
  else
    { TRUE var/out record: slot holds the CALLER's record ADDRESS — deref it
      (leg 27), then add the field offset.  A BY-VALUE record param also has
      IsVarParam=True (records pass by reference in the ABI) but its inline copy
      lives in the ParamName slot — the '__pptr.' discriminator in
      EmitRecordBaseAddr keeps the two apart (was a double-deref). }
    EmitRecordBaseAddr('x0', AFA.RecordName, AFA.IsVarParam);
  { Step across the intermediate field for a nested Self.FIntermediate.SubField
    path — add for an embedded record, deref for a class reference (kept in
    step with the load and store paths via EmitImplicitBaseStep). }
  if AFA.IsImplicitSelf then
    EmitImplicitBaseStep('x0', AFA.ImplicitBaseInfo);
  if AFA.FieldInfo.Offset <> 0 then
    EmitAddSubImm('add', 'x0', 'x0', AFA.FieldInfo.Offset);
end;

procedure TArm64Backend.EmitInstBase(const AReg, AInstSlot: string;
  AInstVarParam: Boolean; ABaseInfo: TFieldInfo);
begin
  { the instance pointer for a field store lives in AInstSlot ('Self' or a
    class var).  When that var is CAPTURED from an enclosing routine (leg 19),
    it has no bare frame slot — go through '_cap.' and deref to the pointer.
    A captured VAR-PARAM class base needs a further deref (its storage holds
    the caller's address), so AInstVarParam is threaded into the capture path.
    A plain var-param class base (procedure P(var T: TThing); T.V := 7) holds
    the caller's ADDRESS in its slot, so it is dereferenced once more to reach
    the instance. }
  if not EmitCapturedBase(AReg, AInstSlot, True, AInstVarParam) then
  begin
    EmitLoadSlot(AReg, AInstSlot);
    if AInstVarParam then
      Self.Emit(Format(#9'ldr %s, [%s]', [AReg, AReg]));
  end;
  { Nested Self.FIntermediate.SubField: fold the intermediate into the base —
    add its offset for an embedded record, deref for a class reference. }
  EmitImplicitBaseStep(AReg, ABaseInfo);
end;

{ Store the value on TOP of the stack (left there) into the non-owning
  class field AFld of the instance at ABase: a plain store for
  [Unretained], _WeakAssign(slot, value) for [Weak].  No refcount moves. }
procedure TArm64Backend.EmitNonOwningFieldStore(AFld: TFieldInfo;
  const ABase: string);
begin
  EmitNonOwningStoreAt(AFld, ABase, AFld.Offset);
end;

procedure TArm64Backend.EmitNonOwningStoreAt(AFld: TFieldInfo;
  const ABase: string; AOff: Int);
begin
  if AFld.IsWeak then
  begin
    if AOff <> 0 then
      EmitAddSubImm('add', 'x0', ABase, AOff)
    else
      Self.Emit(Format(#9'mov x0, %s', [ABase]));
    Self.Emit(#9'ldr x1, [sp]');
    EmitCallSym('_WeakAssign');
  end
  else
  begin
    Self.Emit(#9'ldr x0, [sp]');
    Self.Emit(Format(#9'str x0, [%s, #%d]', [ABase, AOff]));
  end;
end;

procedure TArm64Backend.EmitInstanceFieldStore(AFld: TFieldInfo;
  AValueExpr: TASTExpr; const AInstSlot: string; AInstVarParam: Boolean;
  ABaseInfo: TFieldInfo);
var
  Tmp: string;
  Off: Int;
begin
  { The base register already includes the intermediate (EmitInstBase applied
    EmitImplicitBaseStep), so only the sub-field's own offset remains. }
  Off := AFld.Offset;
  { store AValueExpr into AFld of the instance whose POINTER lives in the
    frame slot AInstSlot ('Self' or a class-typed variable).  Managed
    fields run the retain/release discipline; the instance pointer is
    re-loaded after any release call (it clobbers scratch regs). }
  if (AFld.TypeDesc.Kind = tyClass) and (AFld.IsUnretained or AFld.IsWeak) then
  begin
    { a NON-OWNING field takes no reference and drops none: a plain store
      ([Unretained]) or the weak box ([Weak]).  An owned +1
      value (a call result) has no other owner, so it is released once the
      store is done (x86-64 / QBE parity). }
    Self.EmitExprToX0(AValueExpr);
    EmitPushX0();                       { [value] }
    EmitInstBase('x9', AInstSlot, AInstVarParam, ABaseInfo);
    EmitNonOwningFieldStore(AFld, 'x9');
    EmitPopTo('x0');
    if ArcExprOwnsRef(AValueExpr) then
      EmitCallSym('_ClassRelease');
    Exit;
  end;
  if AFld.TypeDesc.IsString() or (AFld.TypeDesc.Kind = tyClass) then
  begin
    Self.EmitExprToX0(AValueExpr);
    if (AFld.TypeDesc.IsString() and not ArcExprOwnsRef(AValueExpr)) or
       ((AFld.TypeDesc.Kind = tyClass) and
        not ArcExprOwnsRef(AValueExpr)) then
    begin
      EmitPushX0();
      if AFld.TypeDesc.IsString() then
        EmitCallSym('_StringAddRef')
      else
        EmitCallSym('_ClassAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();
    EmitInstBase('x9', AInstSlot, AInstVarParam, ABaseInfo);
    if AFld.TypeDesc.IsString() then
      EmitArcSwapAt('x9', '_StringRelease', Off)
    else
      EmitArcSwapAt('x9', '_ClassRelease', Off);
    Exit;
  end;
  if AFld.TypeDesc.Kind = tyRecord then
  begin
    if IsRecordCallArg(AValueExpr) then
    begin
      { record-returning call into a field: land the fresh value in a
        scratch, release the field's OLD refs, then memcpy in —
        the callee's +1 field refs TRANSFER (no source retain) }
      Tmp := EmitRecCallToRretSlot(AValueExpr);
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      EmitInstBase('x22', AInstSlot, AInstVarParam, ABaseInfo);
      if Off <> 0 then
        EmitAddSubImm('add', 'x22', 'x22', Off);
      if not RecretManagedClean(TRecordTypeDesc(AFld.TypeDesc)) then
      begin
        EmitSlotAddr('x19', Tmp);
        Self.EmitAggCopyReleaseOld(AFld.TypeDesc);
      end
      else
      begin
        Self.Emit(#9'mov x0, x22');
        EmitSlotAddr('x1', Tmp);
        EmitIntLiteral('x2', AFld.TypeDesc.RawSize());
        EmitCallSym('memcpy');
      end;
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Exit;
    end;
    { record-typed field store: memcpy from the source record's address;
      managed fields retain-source then release-dest (record-assign rule) }
    if not RecretManagedClean(TRecordTypeDesc(AFld.TypeDesc)) then
    begin
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      EmitRecAddrToX0(AValueExpr);
      Self.Emit(#9'mov x19, x0');
      EmitInstBase('x22', AInstSlot, AInstVarParam, ABaseInfo);
      if Off <> 0 then
        EmitAddSubImm('add', 'x22', 'x22', Off);
      Self.EmitRecordFieldRetains(TRecordTypeDesc(AFld.TypeDesc), 'x19');
      { copy site: no-zero release keeps a self-copy exact
        (BUG-20260720-managed-record-self-assign) }
      Self.EmitAggCopyReleaseOld(TRecordTypeDesc(AFld.TypeDesc));
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Exit;
    end;
    EmitRecAddrToX0(AValueExpr);
    EmitPushX0();
    EmitInstBase('x0', AInstSlot, AInstVarParam, ABaseInfo);
    if Off <> 0 then
      EmitAddSubImm('add', 'x0', 'x0', Off);
    EmitPopTo('x1');
    EmitIntLiteral('x2', AFld.TypeDesc.RawSize());
    EmitCallSym('memcpy');
    Exit;
  end;
  if AFld.TypeDesc.Kind = tySingle then
  begin
    Self.EmitExprToS0(AValueExpr);
    EmitInstBase('x9', AInstSlot, AInstVarParam, ABaseInfo);
    Self.Emit(Format(#9'str s0, [x9, #%d]', [Off]));
    Exit;
  end;
  if AFld.TypeDesc.Kind = tyDouble then
  begin
    Self.EmitExprToD0OrConvert(AValueExpr);
    Self.Emit(#9'fmov x0, d0');
  end
  else if IsIntFam(AFld.TypeDesc) or
          (AFld.TypeDesc.Kind in [tyPointer, tyPChar]) then
    Self.EmitExprToX0(AValueExpr)
  else
  begin
    { every other field kind (closure / method pointer, plain procedural,
      dyn array, metaclass, small set, non-managed record) is handled by the
      stacked store: put the instance base on the stack and delegate }
    EmitInstBase('x0', AInstSlot, AInstVarParam, ABaseInfo);
    EmitPushX0();
    EmitInstanceFieldStoreStacked(AFld, AValueExpr);
    Exit;
  end;
  EmitPushX0();
  EmitInstBase('x9', AInstSlot, AInstVarParam, ABaseInfo);
  EmitPopTo('x0');
  { width-keyed store: a 4-byte field at a 4-aligned offset would fault
    the scaled 8-byte form, and an 8-byte store would trash the neighbour }
  case AFld.TypeDesc.RawSize() of
    1: Self.Emit(Format(#9'strb w0, [x9, #%d]', [Off]));
    2: Self.Emit(Format(#9'strh w0, [x9, #%d]', [Off]));
    4: Self.Emit(Format(#9'str w0, [x9, #%d]', [Off]));
  else
    Self.Emit(Format(#9'str x0, [x9, #%d]', [Off]));
  end;
end;

procedure TArm64Backend.EmitInstanceFieldStoreStacked(AFld: TFieldInfo;
  AValueExpr: TASTExpr);
var
  Tmp:   string;
  Rec:   TRecordTypeDesc;
begin
  { like EmitInstanceFieldStore, but the instance pointer is on TOP of the
    stack (pushed by the caller); consumed on exit.  Needed for chained
    bases (A.B.C := v), which have no frame slot to re-derive from. }
  if IsMethodPtrType(AFld.TypeDesc) then
  begin
    EmitFatFieldStoreStacked(AFld, AValueExpr);
    Exit;
  end;
  if AFld.TypeDesc.Kind = tyInterface then
  begin
    EmitIntfStoreStacked(AFld.Offset, AValueExpr, AFld.TypeDesc, AFld.IsWeak,
      AFld.IsUnretained);
    Exit;
  end;
  if ((AFld.TypeDesc.Kind = tyRecord) or (AFld.TypeDesc.Kind = tyStaticArray)) and
     not AggHasManaged(AFld.TypeDesc) then
  begin
    { a non-managed aggregate field: copy its bytes from the value's address }
    EmitRecAddrToX0(AValueExpr);
    Self.Emit(#9'mov x1, x0');
    Self.Emit(#9'ldr x0, [sp], #16');   { pop the base }
    if AFld.Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0', AFld.Offset);
    EmitIntLiteral('x2', AFld.TypeDesc.RawSize());
    EmitCallSym('memcpy');
    Exit;
  end;
  if (AFld.TypeDesc.Kind = tyStaticArray) and AggHasManaged(AFld.TypeDesc) then
  begin
    { a managed static-array field: retain the source's elements, release the
      field's old ones (no zeroing, so F := F is exact), then copy.  The two
      addresses live in callee-saved x19 / x22 across the walks. }
    Self.Emit(#9'stp x19, x22, [sp, #-16]!');
    EmitRecAddrToX0(AValueExpr);                    { source address }
    Self.Emit(#9'mov x19, x0');
    Self.Emit(#9'ldr x22, [sp, #16]');              { the parked base }
    if AFld.Offset <> 0 then
      EmitAddSubImm('add', 'x22', 'x22', AFld.Offset);
    Self.EmitManagedAddRefAt(AFld.TypeDesc, 'x19');
    Self.EmitAggCopyReleaseOld(AFld.TypeDesc);
    Self.Emit(#9'ldp x19, x22, [sp], #16');
    Self.Emit(#9'add sp, sp, #16');                 { drop the base }
    Exit;
  end;
  if AFld.TypeDesc.Kind = tyRecord then
  begin
    { a MANAGED record field (the plain kind is the memcpy above), as
      EmitInstanceFieldStore's record arm with the base parked on the stack:
      a record call's fresh value lands in a scratch and its +1 field refs
      transfer; any other value retains its fields first.  Either way the
      field's old refs are released before the copy. }
    Rec := TRecordTypeDesc(AFld.TypeDesc);
    if IsRecordCallArg(AValueExpr) then
    begin
      Tmp := EmitRecCallToRretSlot(AValueExpr);
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      Self.Emit(#9'ldr x22, [sp, #16]');            { the parked base }
      if AFld.Offset <> 0 then
        EmitAddSubImm('add', 'x22', 'x22', AFld.Offset);
      EmitSlotAddr('x19', Tmp);
    end
    else
    begin
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      EmitRecAddrToX0(AValueExpr);                  { source address }
      Self.Emit(#9'mov x19, x0');
      Self.Emit(#9'ldr x22, [sp, #16]');            { the parked base }
      if AFld.Offset <> 0 then
        EmitAddSubImm('add', 'x22', 'x22', AFld.Offset);
      Self.EmitRecordFieldRetains(Rec, 'x19');
    end;
    { the old value is released after the copy; a self-copy stays exact
      (BUG-20260720-managed-record-self-assign) }
    Self.EmitAggCopyReleaseOld(Rec);
    Self.Emit(#9'ldp x19, x22, [sp], #16');
    Self.Emit(#9'add sp, sp, #16');                 { drop the base }
    Exit;
  end;
  if (AFld.TypeDesc.Kind = tyClass) and (AFld.IsUnretained or AFld.IsWeak) then
  begin
    { non-owning field -- see EmitInstanceFieldStore }
    Self.EmitExprToX0(AValueExpr);
    EmitPushX0();                       { [base][value] }
    Self.Emit(#9'ldr x9, [sp, #16]');
    EmitNonOwningFieldStore(AFld, 'x9');
    EmitPopTo('x0');
    if ArcExprOwnsRef(AValueExpr) then
      EmitCallSym('_ClassRelease');
    Self.Emit(#9'add sp, sp, #16');     { drop the base }
    Exit;
  end;
  if AFld.TypeDesc.IsString() or (AFld.TypeDesc.Kind = tyClass) or
     (AFld.TypeDesc.Kind = tyDynArray) then
  begin
    Self.EmitExprToX0(AValueExpr);
    if not ArcExprOwnsRef(AValueExpr) then
    begin
      EmitPushX0();
      if AFld.TypeDesc.IsString() then
        EmitCallSym('_StringAddRef')
      else if AFld.TypeDesc.Kind = tyDynArray then
        EmitCallSym('_DynArrayAddRef')
      else
        EmitCallSym('_ClassAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();                       { [base][value] }
    Self.Emit(#9'ldr x9, [sp, #16]');
    if AFld.TypeDesc.IsString() then
      EmitArcSwapAt('x9', '_StringRelease', AFld.Offset)
    else if AFld.TypeDesc.Kind = tyDynArray then
      EmitArcSwapAt('x9', '_DynArrayRelease', AFld.Offset)
    else
      EmitArcSwapAt('x9', '_ClassRelease', AFld.Offset);
    Self.Emit(#9'add sp, sp, #16');     { drop the base }
    Exit;
  end;
  if AFld.TypeDesc.Kind = tySingle then
  begin
    Self.EmitExprToS0(AValueExpr);
    Self.Emit(#9'ldr x9, [sp], #16');   { pop the base }
    Self.Emit(Format(#9'str s0, [x9, #%d]', [AFld.Offset]));
    Exit;
  end;
  if (AFld.TypeDesc is TSetTypeDesc) and
     TSetTypeDesc(AFld.TypeDesc).IsJumbo() then
  begin
    { a JUMBO set field is an inline bitmap and its value evaluates to an
      ADDRESS: copy the bitmap in. }
    Self.EmitExprToX0(AValueExpr);                 { source bitmap address }
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');                               { the base }
    if AFld.Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0', AFld.Offset);
    EmitIntLiteral('x2', AFld.TypeDesc.RawSize());
    EmitCallSym('memcpy');
    Exit;
  end;
  if AFld.TypeDesc.Kind = tyDouble then
  begin
    Self.EmitExprToD0OrConvert(AValueExpr);
    Self.Emit(#9'fmov x0, d0');
  end
  else if IsIntFam(AFld.TypeDesc) or
          (AFld.TypeDesc.Kind in [tyPointer, tyPChar, tyMetaClass,
                                  tyProcedural]) or
          IsSmallSetType(AFld.TypeDesc) then
    { (a plain procedural field is one code word; the fat closure /
      method-pointer kind was routed above) }
    Self.EmitExprToX0(AValueExpr)
  else
    { every field kind has an arm above }
    InternalError('store to a field of an unhandled type', AValueExpr);
  Self.Emit(#9'ldr x9, [sp], #16');     { pop the base }
  case AFld.TypeDesc.RawSize() of
    1: Self.Emit(Format(#9'strb w0, [x9, #%d]', [AFld.Offset]));
    2: Self.Emit(Format(#9'strh w0, [x9, #%d]', [AFld.Offset]));
    4: Self.Emit(Format(#9'str w0, [x9, #%d]', [AFld.Offset]));
  else
    Self.Emit(Format(#9'str x0, [x9, #%d]', [AFld.Offset]));
  end;
end;

procedure TArm64Backend.EmitImplicitSelfStore(AAsgn: TAssignment);
begin
  EmitInstanceFieldStore(TFieldInfo(AAsgn.ImplicitSelfField), AAsgn.Expr,
    'Self', False);
end;

procedure TArm64Backend.EmitDroppedRecv(ARecv: TASTExpr);
begin
  if ARecv = nil then
    Exit;
  if (ARecv.ResolvedType <> nil) and (ARecv.ResolvedType.Kind = tyRecord) then
    EmitRecAddrToX0(ARecv)
  else
  begin
    Self.EmitExprToX0(ARecv);
    if ArcExprOwnsRef(ARecv) then
      DeferNativeClassRelease();
  end;
end;

procedure TArm64Backend.EmitRecAddrToX0(AExpr: TASTExpr);
begin
  { x0 := address of a record VALUE — every lvalue-ish record shape the
    copy paths accept: plain/var-param/implicit-Self idents, subscripted
    elements, and record-typed field accesses }
  if (FPreNodes.Count > 0) and (FPreNodes.IndexOf(AExpr) >= 0) then
  begin
    { a call's record on the way to a place, evaluated in its turn }
    EmitLoadSlot('x0', FPreNodeSlots.Strings[FPreNodes.IndexOf(AExpr)]);
    Exit;
  end;
  if (AExpr.ResolvedType <> nil) and
     (AExpr.ResolvedType.Kind = tyStaticArray) and IsAggCallValue(AExpr) then
  begin
    { a static-array-returning call (or getter): it evaluates to the address
      of its per-site result buffer }
    Self.EmitExprToX0(AExpr);
    Exit;
  end;
  if RecordPropRead(AExpr) <> nil then
  begin
    { a record-typed property (L[I] on a TList<TRec>): its getter's value,
      released at the statement end -- the address consumer copies out of
      it with a retain (the field-read paths that dismantle the temp
      themselves call EmitRecPropToTemp directly, not through here) }
    EmitRecPropToTemp(RecordPropRead(AExpr));
    DeferAggRelease(AExpr.ResolvedType);
    Exit;
  end;
  if IsRecordCallArg(AExpr) then
  begin
    { a record CALL as an address base -- F(9).A[1], O.Mk(3).In1.A[2],
      @F(9).A[1], ShowOpen(F(2).A): the result has no slot of its own, so it
      is materialised into its per-site scratch and kept alive to the end of
      the statement (its managed fields are released by the _pendrel flush),
      and the scratch's address is the record's address }
    EmitAggCallScalarToX0(AExpr);
    Exit;
  end;
  if AExpr is TIdentExpr then
  begin
    EmitRecIdentAddr('x0', TIdentExpr(AExpr));
    Exit;
  end;
  if (AExpr is TStringSubscriptExpr) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType <> nil) then
  begin
    case TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind of
      tyStaticArray:
        EmitStaticElemAddr(TStringSubscriptExpr(AExpr));
      tyDynArray, tyOpenArray:
        EmitDynElemAddr(TStringSubscriptExpr(AExpr));
    else
      InternalError('record element of a non-array subscript base', AExpr);
    end;
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsClassVarRead then
  begin
    EmitDroppedRecv(TFieldAccessExpr(AExpr).Base);
    EmitSlotAddr('x0', TFieldAccessExpr(AExpr).ClassVarEmitName);
    Exit;
  end;
  if AExpr is TFieldAccessExpr then
  begin
    EmitRecFieldAddrToX0(TFieldAccessExpr(AExpr));
    Exit;
  end;
  { P^ -- the record a pointer designates: its address is the pointer value
    (P^.Rec.Field, the fiber runtime's F^.Ctx.SP) }
  if AExpr is TDerefExpr then
  begin
    Self.EmitExprToX0(TDerefExpr(AExpr).Expr);
    Exit;
  end;
  { TMethod(MP) / TRec(R): a value cast of a same-sized lvalue reinterprets
    its storage, so the record lives at the operand's address (TMethod(S).Code
    reads the Code half of method pointer S) }
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.RawSize() =
        AExpr.ResolvedType.RawSize()) and
     IsMethodPtrType(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType) then
  begin
    { TMethod(M) / TMethod(GetM()) / TMethod(L[0]): a method pointer or
      closure reinterpreted as a record -- its pair's address from the
      shared source lowering (a getter read was taken for a plain field);
      an owned call result's Env is released at the statement end }
    if EmitFatSourceAddrToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
         TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType) then
      DeferAggRelease(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType);
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.RawSize() =
        AExpr.ResolvedType.RawSize()) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind = tyRecord) and
     not IsAggCallValue(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) then
  begin
    { TRec(R), TRec(P^), TRec(L[0]^), TRec(A[1]): a same-sized record
      cast of a record that has storage lives at that record's address,
      whatever its shape (a call operand is below) }
    Self.EmitRecAddrToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     IsAggCallValue(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.RawSize() =
        AExpr.ResolvedType.RawSize()) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind = tyRecord) then
  begin
    { TRec(MkRec()): a value cast of a CALL reinterprets the result's buffer
      -- materialised and kept alive to the statement end like any aggregate
      result in a scalar context (a method pointer operand is above) }
    EmitRecCallToRretSlot(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    DeferAggRelease(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType);
    Exit;
  end;
  InternalError('record address of an expression that is not a ' +
    'variable, element, field, dereference or call', AExpr);
end;

procedure TArm64Backend.EmitRecCallToRret(AExpr: TASTExpr);
begin
  EmitRecCallToRretSlot(AExpr);
end;

procedure TArm64Backend.EmitRecCallFieldReadCleanup(ART: TRecordTypeDesc;
  const ATmp: string; AFieldType: TTypeDesc);
var
  PinSym, RelSym: string;
begin
  { F(5).Value: the field just loaded (x0, x0:x1 or d0) came from the temp a
    record-returning call was materialised into, and that temp owns the
    call's field references -- nothing released them, so every such read
    leaked the record (BUG-20261009-recordcall-field-read-leak).  Dismantle
    the temp now.  A MANAGED field value would die with it, so it is pinned
    first (+1) and its release deferred to the end of the statement, after
    the consumer -- the read stays a borrow, exactly as before. }
  if RecretManagedClean(ART) then
    Exit;
  PinSym := '';
  RelSym := '';
  if AFieldType.IsString() then
  begin
    PinSym := '_StringAddRef';
    RelSym := '_StringRelease';
  end
  else if AFieldType.Kind in [tyClass, tyInterface] then
  begin
    PinSym := '_ClassAddRef';    { an interface pins through its obj half }
    RelSym := '_ClassRelease';
  end
  else if AFieldType.Kind = tyDynArray then
  begin
    PinSym := '_DynArrayAddRef';
    RelSym := '_DynArrayRelease';
  end;
  if PinSym <> '' then
  begin
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');
    EmitCallSym(PinSym);
    Self.Emit(#9'ldp x0, x1, [sp], #16');
  end;
  if PinSym <> '' then
    DeferNativeRelease(RelSym);             { stores x0; x1 untouched }
  { after the pinned value is covered: a destructor may raise in here }
  EmitRecTempFieldReleases(ART, ATmp, 0);   { keeps x0:x1 / d0..d3 }
end;

procedure TArm64Backend.EmitRecTempFieldReleases(ART: TRecordTypeDesc;
  const ASlot: string; ASpOff: Int);
begin
  { Release the managed fields of a record call-result temp once the call that
    used it as a receiver has returned.  The temp holds the producing call's
    references (a function result owns its fields), and the method only
    borrowed them through Self.  The temp is the frame slot ASlot, or -- when
    ASlot is empty -- the stack buffer at sp + ASpOff.  The method's result
    survives in every register it can occupy (x0:x1, d0..d3), as in the
    record-call-argument cleanup in EmitCall. }
  Self.Emit(#9'stp x0, x1, [sp, #-16]!');
  Self.Emit(#9'stp d0, d1, [sp, #-16]!');
  Self.Emit(#9'stp d2, d3, [sp, #-16]!');
  Self.Emit(#9'str x19, [sp, #-16]!');
  if ASlot <> '' then
    EmitSlotAddr('x19', ASlot)
  else
    EmitAddSubImm('add', 'x19', 'sp', 64 + ASpOff);
  Self.EmitRecordFieldReleases(ART, 'x19', True);
  Self.Emit(#9'ldr x19, [sp], #16');
  Self.Emit(#9'ldp d2, d3, [sp], #16');
  Self.Emit(#9'ldp d0, d1, [sp], #16');
  Self.Emit(#9'ldp x0, x1, [sp], #16');
end;

function TArm64Backend.TakeRecScratch(ASize: Int): string;
var
  I: Int;
  Want: string;
begin
  Want := IntToStr(ASize);
  Result := '';
  { a free slot of this routine's frame (the names are unique to the
    compilation, so a slot of another routine is never found here) }
  for I := FRtmpFree.Count - 1 downto 0 do
    if (FRtmpFreeSize.Strings[I] = Want) and
       FFrame.ContainsKey(FRtmpFree.Strings[I]) then
    begin
      Result := FRtmpFree.Strings[I];
      FRtmpFree.Delete(I);
      FRtmpFreeSize.Delete(I);
      Break;
    end;
  if Result = '' then
  begin
    Result := '__rtmp.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    AddLocal(Result, ASize);
  end;
  FRtmpBusy.Add(Result);
  FRtmpBusySize.Add(Want);
end;

procedure TArm64Backend.FreeRecScratch(AMark: Int);
begin
  while FRtmpBusy.Count > AMark do
  begin
    FRtmpFree.Add(FRtmpBusy.Strings[FRtmpBusy.Count - 1]);
    FRtmpFreeSize.Add(FRtmpBusySize.Strings[FRtmpBusy.Count - 1]);
    FRtmpBusy.Delete(FRtmpBusy.Count - 1);
    FRtmpBusySize.Delete(FRtmpBusySize.Count - 1);
  end;
end;

function TArm64Backend.EmitRecCallToRretSlot(AExpr: TASTExpr): string;
var
  Shape: Int;
  Tmp: string;
begin
  { materialise a record-returning call into a scratch and leave the
    scratch's ADDRESS in x0.  Shape 0 (>16B) sret's straight into it; the
    register-returned shapes store x0/x0:x1/d0.. into it.
    The scratch is a PER-SITE frame slot sized to this record (the frame grows
    lazily -- the body is buffered).  It used to be one slot shared by the
    body, sized by a scan of its statements: a call the scan did not know (a
    24-byte record's method receiver, `inherited F(..)`, Exit(F(..))) overran
    it into the neighbouring slot.  Per site also means two such
    calls in one expression keep separate results; a later statement reuses
    the slot (TakeRecScratch). }
  Tmp := TakeRecScratch(AExpr.ResolvedType.RawSize());
  Shape := RecReturnShape(TRecordTypeDesc(AExpr.ResolvedType));
  if Shape = 0 then
    EmitRecCallDispatch(AExpr, Tmp)
  else
  begin
    EmitRecCallDispatch(AExpr, '');
    EmitSlotAddr('x9', Tmp);
    EmitRecRegsStore(Shape, AExpr.ResolvedType.RawSize());
  end;
  EmitSlotAddr('x0', Tmp);
  Result := Tmp;
end;

procedure TArm64Backend.EmitPropRecvToX0(AStmt: TFieldAssignment);
begin
  { property-write receiver: a plain slot, a var param's pointee, or a
    FIELD of Self (FDefines.CaseSensitive := ...).  Step across the
    intermediate the same way every other implicit-Self path does — deref a
    class reference, add an embedded record's offset. }
  if AStmt.IsImplicitSelf and (AStmt.ImplicitBaseInfo <> nil) then
  begin
    EmitLoadSlot('x0', 'Self');
    EmitImplicitBaseStep('x0', AStmt.ImplicitBaseInfo);
    Exit;
  end;
  { a CHAINED receiver -- o.Inner.V := X: the instance is the value of the
    receiver expression (EmitFieldAssign rejects an owned-transient one,
    which would need a post-call release) }
  if AStmt.ObjExpr <> nil then
  begin
    Self.EmitExprToX0(AStmt.ObjExpr);
    Exit;
  end;
  { a captured receiver is reached through its '_cap.' slot }
  if EmitCapturedBase('x0', AStmt.RecordName, True, AStmt.IsVarParam) then
    Exit;
  EmitLoadSlot('x0', AStmt.RecordName);
  if AStmt.IsVarParam then
    Self.Emit(#9'ldr x0, [x0]');
end;

procedure TArm64Backend.EmitAnonValueToSlot(AME: TAnonMethodExpr);
begin
  if AME.ValueSlotName = '' then
    InternalError('anonymous method without a value slot (the semantic pass gives every literal one)', AME);
  EmitAnonValueInto(AME, AME.ValueSlotName);
end;

procedure TArm64Backend.EmitAnonValueInto(AME: TAnonMethodExpr;
  const ASlot: string);
begin
  EmitSlotAddr('x9', ASlot);
  EmitAnonValueAtX9(AME);
end;

procedure TArm64Backend.EmitAnonValueAtX9(AME: TAnonMethodExpr);
var
  MD: TMethodDecl;
  Sym: string;
begin
  MD := TMethodDecl(AME.LiftedDecl);
  if MD = nil then
    InternalError('anonymous method not lifted (the semantic pass lifts every literal)', AME);
  { x9 = the target's address (a slot, a capture, a var param's variable);
    write Code and Env, then release the old Env half (nil-safe), so code
    the release runs finds the new value in the target. }
  Self.Emit(#9'ldr x0, [x9, #8]');            { old Env }
  Self.Emit(#9'stp x0, x9, [sp, #-16]!');     { park it and &slot }
  Sym := RoutineSym(MD, '');
  Self.Emit(Format(#9'adrp x0, %s@PAGE', [Sym]));
  Self.Emit(Format(#9'add x0, x0, %s@PAGEOFF', [Sym]));
  Self.Emit(#9'str x0, [x9]');                { Code at +0 }
  if MD.EnvCaptured <> nil then
  begin
    { capturing closure: Env is the enclosing frame's env pointer (block env if
      the thunk names one), and the slot takes its own strong ref. }
    if MD.EnvSlotName <> '' then
      EmitLoadSlot('x0', MD.EnvSlotName)
    else
      EmitLoadSlot('x0', '__envp.');
    Self.Emit(#9'ldr x9, [sp, #8]');
    Self.Emit(#9'str x0, [x9, #8]');          { Env at +8 }
    EmitCallSym('_ClassAddRef');
  end
  else
    Self.Emit(#9'str xzr, [x9, #8]');         { capture-free: Env = nil }
  Self.Emit(#9'ldr x0, [sp]');
  EmitCallSym('_ClassRelease');               { the old Env }
  Self.Emit(#9'ldp x0, x9, [sp], #16');
  Self.Emit(#9'mov x0, x9');                  { yield the slot ADDRESS }
end;

function TArm64Backend.IsFatLValue(AExpr: TASTExpr): Boolean;
begin
  { a 16-byte method pointer / closure that HAS storage to copy from }
  Result := (AExpr <> nil) and IsMethodPtrType(AExpr.ResolvedType) and
    (((AExpr is TIdentExpr) and not TIdentExpr(AExpr).IsConstant and
      not TIdentExpr(AExpr).IsImplicitSelfMethod) or
     ((AExpr is TFieldAccessExpr) and
      (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
      not TFieldAccessExpr(AExpr).IsMethodCall and
      (TFieldAccessExpr(AExpr).PropRead = nil)) or
     { TFoo.P, a static var: its one shared slot (F := TFoo.P was 'not yet
       lowered'; the read of a plain var already took the TIdentExpr arm) }
     ((AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsClassVarRead) or
     (AExpr is TStringSubscriptExpr) or (AExpr is TDerefExpr));
end;

procedure TArm64Backend.EmitFatTargetAddr(const AReg: string;
  AAsgn: TAssignment);
begin
  { the named target's storage: through '_cap.' when captured (one deref
    further for a captured var param), the caller's address a var param's
    slot holds, else the slot.  Never Self, so a captured name always
    goes through '_cap.' -- see EmitProcVarAddr }
  if IsCaptured(AAsgn.Name) then
  begin
    EmitLoadSlot(AReg, '_cap.' + AAsgn.Name);
    if IsCapturedVarParam(AAsgn.Name) then
      Self.Emit(Format(#9'ldr %s, [%s]', [AReg, AReg]));
  end
  else if AAsgn.IsVarParam and not IsByValueRecordParam(AAsgn.Name) then
    EmitLoadSlot(AReg, AAsgn.Name)
  else
    EmitSlotAddr(AReg, AAsgn.Name);
end;

function TArm64Backend.EmitFatSourceAddrToX0(AExpr: TASTExpr;
  ATarget: TTypeDesc): Boolean;
var
  FAE: TFieldAccessExpr;
  MD: TMethodDecl;
  Tmp: string;
  Inner: TASTExpr;
begin
  { x0 := the ADDRESS of a 16-byte method pointer / closure value (Code at
    +0, Data / Env at +8) for a consumer to copy from -- the one source
    lowering every consumer shares: an assignment, a field, element or P^
    store, an argument.  Returns True when the value is OWNED: its scratch
    holds a +1 on the Env (a 'reference to' call result, or a receiver a
    call returned), which a consumer that keeps the value takes over and
    any other consumer releases at the statement end.  Otherwise it is
    borrowed, and a 'reference to' consumer retains the Env.  ATarget is
    the consumer's type. }
  Result := False;
  if AExpr is TNilLiteral then
  begin
    Tmp := NewFretSlot();
    EmitSlotAddr('x0', Tmp);
    Self.Emit(#9'stp xzr, xzr, [x0]');
    Exit;
  end;
  if AExpr is TAnonMethodExpr then
  begin
    { a literal: materialised into its own value slot, which keeps one Env
      reference (released with the slot) }
    EmitAnonValueToSlot(TAnonMethodExpr(AExpr));
    Exit;
  end;
  if (AExpr is TAddrOfExpr) and
     (TAddrOfExpr(AExpr).Expr is TFieldAccessExpr) and
     (TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).ResolvedMethod is TMethodDecl) then
  begin
    { @Obj.M: (Code, receiver) built in a scratch.  A virtual method's code
      comes from the receiver's own vtable, so @Obj.M captures the dynamic
      override exactly as a direct Obj.M() call would. }
    FAE := TFieldAccessExpr(TAddrOfExpr(AExpr).Expr);
    MD := TMethodDecl(FAE.ResolvedMethod);
    if MD.IsRecordMethod or MD.IsStatic or FAE.IsImplicitSelf then
      InternalError('method pointer to a record, static or implicit-Self method form (the front end rejects or rewrites them)', AExpr);
    if FAE.Base <> nil then
    begin
      Self.EmitExprToX0(FAE.Base);
      if ArcExprOwnsRef(FAE.Base) then
      begin
        { a receiver a call returned: only a 'reference to' consumer can
          own it (the front end rejects the 'of object' form) }
        if not ArcTypeIsRefClosure(ATarget) then
          InternalError('method pointer on an owned transient receiver ' +
            'into an ''of object'' target', AExpr);
        Result := True;
      end;
    end
    else
      { the instance: through a capture, and one load further for a var or
        out parameter, whose slot holds the caller's variable address }
      EmitInstBase('x0', FAE.RecordName, FAE.IsVarParam, nil);
    if MD.VTableSlot >= 0 then
    begin
      Self.Emit(#9'ldr x9, [x0]');
      Self.Emit(Format(#9'ldr x1, [x9, #%d]', [(MD.VTableSlot + 1) * 8]));
    end
    else
    begin
      Self.Emit(Format(#9'adrp x1, %s@PAGE', [RoutineSym(MD, '')]));
      Self.Emit(Format(#9'add x1, x1, %s@PAGEOFF', [RoutineSym(MD, '')]));
    end;
    Tmp := NewFretSlot();
    EmitSlotAddr('x9', Tmp);
    Self.Emit(#9'stp x1, x0, [x9]');
    Self.Emit(#9'mov x0, x9');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     not TFuncCallExpr(AExpr).IsIndirectCall and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) then
  begin
    { TRunMethod(M) / TM(F): a value cast reinterprets the operand's 16 bytes
      -- a TMethod record at its address, or another fat value }
    Inner := TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]);
    if Inner is TNilLiteral then
      Exit(Self.EmitFatSourceAddrToX0(Inner, ATarget));
    if Inner.ResolvedType.Kind = tyRecord then
    begin
      EmitRecAddrToX0(Inner);
      Exit;
    end;
    if IsMethodPtrType(Inner.ResolvedType) then
    begin
      Result := Self.EmitFatSourceAddrToX0(Inner, ATarget);
      Exit;
    end;
  end;
  if EmitClosureResultToTemp(AExpr, Tmp) then
  begin
    { a call result: the callee filled a fresh scratch through x8, and a
      'reference to' result handed over its Env reference with it }
    EmitSlotAddr('x0', Tmp);
    Result := ArcTypeIsRefClosure(AExpr.ResolvedType);
    Exit;
  end;
  if IsFatLValue(AExpr) then
  begin
    { a variable, field, element or P^: its own storage }
    EmitLValueAddrToX0(AExpr);
    Exit;
  end;
  NotYet('closure / method-pointer value from this expression', AExpr);
end;

procedure TArm64Backend.EmitFatPairToX0X1(AExpr: TASTExpr; ATarget: TTypeDesc);
var
  Owned: Boolean;
begin
  { x0:x1 := a method pointer / closure VALUE (Code, Data/Env), for a
    destination that is not a named variable (an element, P^).  A
    'reference to' destination owns its Env: a borrowed source is retained
    here, an owned one hands over its +1. }
  if AExpr is TNilLiteral then
  begin
    Self.Emit(#9'mov x0, xzr');
    Self.Emit(#9'mov x1, xzr');
    Exit;
  end;
  Owned := Self.EmitFatSourceAddrToX0(AExpr, ATarget);
  Self.Emit(#9'ldp x0, x1, [x0]');
  if ArcTypeIsRefClosure(ATarget) and not Owned then
  begin
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');
    Self.Emit(#9'mov x0, x1');
    EmitCallSym('_ClassAddRef');
    Self.Emit(#9'ldp x0, x1, [sp], #16');
  end;
end;

procedure TArm64Backend.EmitLValueAddrToX0(AExpr: TASTExpr);
var
  Wrap: TAddrOfExpr;
begin
  { x0 := the address of any l-value, exactly as @AExpr computes it }
  Wrap := TAddrOfExpr.Create();
  try
    Wrap.Line := AExpr.Line;
    Wrap.Col := AExpr.Col;
    Wrap.Expr := AExpr;
    Self.EmitExprToX0(Wrap);
  finally
    Wrap.Expr := nil;   { owned by the caller's node }
    Wrap.Free();
  end;
end;

procedure TArm64Backend.EmitWeakLoadToX0(AExpr: TASTExpr);
begin
  { A plain load and a retain are two steps: the object's last owner, on
    another thread, can free it in between, and the retain then lands on
    freed memory.  _WeakLoad does both under a lock that the releasing thread
    takes to empty the weak box before it frees the block, and hands over a
    reference the statement end releases
    (BUG-20261219-weak-read-race). }
  EmitLValueAddrToX0(AExpr);
  EmitCallSym('_WeakLoad');
  DeferNativeClassRelease();
end;

function TArm64Backend.IsStaticArrayValueCast(AExpr: TASTExpr): Boolean;
begin
  { TArr(X) -- a type cast (no routine behind the call) to a static array
    type, of a static array of the same size }
  Result := (AExpr is TFuncCallExpr) and
            (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
            not TFuncCallExpr(AExpr).IsIndirectCall and
            (TFuncCallExpr(AExpr).Args.Count = 1) and
            (AExpr.ResolvedType <> nil) and
            (AExpr.ResolvedType.Kind = tyStaticArray) and
            (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
            (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind =
               tyStaticArray) and
            (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.RawSize() =
               AExpr.ResolvedType.RawSize());
end;

procedure TArm64Backend.EmitStrByteAddrToX0(AIndex: TASTExpr;
  AStrSlot: TASTExpr; ACharField: TFieldAccessExpr; ABorrowed: Boolean);
begin
  { x0 := @S[I] -- the address of one byte of a string variable / field.  A
    pointer handed out may be written through, so the string is made unique
    in its own slot first (copy-on-write, as S[I] := B does): a literal-backed
    or shared string would otherwise be modified for every holder, or hit
    read-only memory.  The slot is the string variable (AStrSlot) or, for the
    folded Rec.S[I] form, the field itself (ACharField).
    A BORROWED slot (ABorrowed: a const parameter's, or a field of a const
    record parameter) owns no reference: making it unique would release
    the caller's reference and leave the copy to leak, so the address is
    taken in the string as it is (BUG-20261217-const-string-byte-addr). }
  Self.EmitExprToX0(AIndex);
  EmitPushX0();                                  { [sp] = index }
  if ACharField <> nil then
    EmitRecFieldAddrToX0(ACharField)             { the field's slot }
  else
    EmitLValueAddrToX0(AStrSlot);                { the variable's slot }
  if ABorrowed then
  begin
    Self.Emit(#9'ldr x0, [x0]');                 { the string, not copied }
    EmitPopTo('x1');
    EmitDynIndexCheck('x0', 'x1');               { ADR-0145 }
    Self.Emit(#9'add x0, x0, x1');
    Exit;
  end;
  Self.Emit(#9'str x19, [sp, #-16]!');
  Self.Emit(#9'mov x19, x0');
  Self.Emit(#9'ldr x0, [x19]');
  EmitCallSym('_StringUnique');
  Self.Emit(#9'str x0, [x19]');
  Self.Emit(#9'ldr x19, [sp], #16');
  EmitPopTo('x1');
  EmitDynIndexCheck('x0', 'x1');                 { ADR-0145 }
  Self.Emit(#9'add x0, x0, x1');
end;

procedure TArm64Backend.EmitFatPtrAssign(AAsgn: TAssignment);
var
  IsRef, Owned: Boolean;
begin
  { Closure ('reference to') / method-pointer ('of object') target: a 16-byte
    fat value, Code at +0 and Env/Data at +8.  The generic scalar path stored
    only an 8-byte word -- for a closure literal, the ADDRESS of its temp --
    so the call through the variable branched into data.  Mirrors the x86-64
    reference-to assignment arms.  A 'reference to' value co-owns its Env, so
    the old Env is released and a copied one retained; an 'of object' value
    holds its receiver unretained, as on x86-64. }
  if AAsgn.ImplicitSelfField <> nil then
  begin
    { FHandler := value inside a method: a 16-byte FIELD of Self -- the
      field-store machinery (EmitFatFieldStoreStacked) runs the same Env
      retain/release discipline against the instance }
    EmitImplicitSelfStore(AAsgn);
    Exit;
  end;
  IsRef := (AAsgn.ResolvedLhsType.Kind = tyProcedural) and
           TProceduralTypeDesc(AAsgn.ResolvedLhsType).IsReference;
  { the arms below address the target through EmitFatTargetAddr, which
    reaches a capture and a var param's variable as well as a slot (both
    were refused) }
  if AAsgn.Expr is TAnonMethodExpr then
  begin
    { materialise the literal straight into the target (old Env released,
      captured Env retained -- EmitAnonValueInto) }
    EmitFatTargetAddr('x9', AAsgn);
    EmitAnonValueAtX9(TAnonMethodExpr(AAsgn.Expr));
    Exit;
  end;
  if AAsgn.Expr is TNilLiteral then
  begin
    EmitFatTargetAddr('x9', AAsgn);
    if IsRef then
    begin
      { cleared before the old Env is released, so code the release runs
        finds the target nil }
      Self.Emit(#9'ldr x0, [x9, #8]');
      Self.Emit(#9'stp xzr, xzr, [x9]');
      EmitCallSym('_ClassRelease');
      Exit;
    end;
    Self.Emit(#9'stp xzr, xzr, [x9]');
    Exit;
  end;
  { every other source -- another variable, field, element or P^, @Obj.M,
    a call result, a TMethod cast -- through the shared source lowering:
    a borrowed Env is retained before the old one is released (so F := F
    is safe), an owned one moves in }
  Owned := EmitFatSourceAddrToX0(AAsgn.Expr, AAsgn.ResolvedLhsType);
  EmitPushX0();                                { [&src] }
  if IsRef then
  begin
    if not Owned then
    begin
      Self.Emit(#9'ldr x0, [x0, #8]');
      EmitCallSym('_ClassAddRef');
    end;
  end;
  { the target's address first: a threadvar's is a call into the TLS
    accessor, which clobbers the scratch registers }
  EmitFatTargetAddr('x1', AAsgn);
  EmitPopTo('x9');
  Self.Emit(#9'ldp x10, x11, [x9]');
  if IsRef then
  begin
    { the new pair is stored before the old Env is released, so code the
      release runs finds the new value in the target }
    Self.Emit(#9'ldr x0, [x1, #8]');
    Self.Emit(#9'stp x10, x11, [x1]');
    EmitCallSym('_ClassRelease');
    Exit;
  end;
  Self.Emit(#9'stp x10, x11, [x1]');
end;

function TArm64Backend.EmitClosureResultToTemp(AExpr: TASTExpr;
  out ATmp: string): Boolean;
var
  MC: TMethodCallExpr;
  MD: TMethodDecl;
  OwnSlot: string;
  OwnH: Int;
  EmptyArgs: TObjectList;
begin
  { A call that RETURNS a closure / method pointer, lowered into a fresh
    16-byte frame scratch (named in ATmp) that holds the callee's +1 on the
    Env.  The caller moves the pair into its destination without a retain.
    False when AExpr is not one of the call forms handled here. }
  Result := False;
  ATmp := '';
  if IsProcFieldCallExpr(AExpr) and IsMethodPtrType(AExpr.ResolvedType) then
  begin
    { Obj.FGet() / FGet(): a closure returned through a procedural-typed
      FIELD, written through x8 like any other closure result }
    ATmp := NewFretSlot();
    EmitProcFieldCallExpr(AExpr, ATmp);
    Result := True;
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl is TMethodDecl) and
     not TFuncCallExpr(AExpr).IsIndirectCall and
     not TFuncCallExpr(AExpr).IsImplicitSelfMethod and
     (TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl).OwnerTypeName = '') and
     IsMethodPtrType(TMethodDecl(
       TFuncCallExpr(AExpr).ResolvedDecl).ResolvedReturnType) then
  begin
    ATmp := EmitClosureResultCall(TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl),
      TFuncCallExpr(AExpr).Name, TFuncCallExpr(AExpr).Args);
    Result := True;
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsImplicitSelfMethod and
     (TFuncCallExpr(AExpr).ResolvedDecl is TMethodDecl) and
     IsMethodPtrType(TMethodDecl(
       TFuncCallExpr(AExpr).ResolvedDecl).ResolvedReturnType) then
  begin
    { MkFn(X)() inside a method: Self is the receiver, dispatched through its
      vtable like any implicit-Self call }
    MD := TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl);
    EmitLoadSlot('x0', 'Self');
    EmitPushX0();
    ATmp := '__fret.n' + IntToStr(FFretN);
    FFretN := FFretN + 1;
    if not FFrame.ContainsKey(ATmp) then
      AddLocal(ATmp, 16);
    EmitCall(MD, TFuncCallExpr(AExpr).Name, TFuncCallExpr(AExpr).Args, ATmp,
      True, MD.VTableSlot);
    Result := True;
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsIndirectCall and
     (TFuncCallExpr(AExpr).ResolvedProcType <> nil) and
     IsMethodPtrType(TProceduralTypeDesc(
       TFuncCallExpr(AExpr).ResolvedProcType).ReturnType) then
  begin
    { P(X)() with P a procedural variable whose result is a closure }
    ATmp := '__fret.n' + IntToStr(FFretN);
    FFretN := FFretN + 1;
    if not FFrame.ContainsKey(ATmp) then
      AddLocal(ATmp, 16);
    EmitProcVarAddr('x9', TFuncCallExpr(AExpr).Name);
    EmitFatPtrCall('x9',
      TProceduralTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType),
      TFuncCallExpr(AExpr).Args,
      IsMethodPtrType(TTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType)), ATmp);
    Result := True;
    Exit;
  end;
  if (AExpr is TInheritedCallExpr) and IsMethodPtrType(AExpr.ResolvedType) then
  begin
    { inherited F(..) returning a closure: the parent's body, current Self }
    ATmp := NewFretSlot();
    EmitRecCallDispatch(AExpr, ATmp);
    Result := True;
    Exit;
  end;
  if (AExpr is TIndirectFuncCallExpr) and
     IsMethodPtrType(AExpr.ResolvedType) then
  begin
    { GetMaker()(X)() -- a closure returned through the procedural value an
      expression yields }
    ATmp := NewFretSlot();
    EmitIndirectFuncCallExpr(TIndirectFuncCallExpr(AExpr), ATmp);
    Result := True;
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and IsMethodPtrType(AExpr.ResolvedType) and
     (TFieldAccessExpr(AExpr).IsStaticPropGet or
      ((TFieldAccessExpr(AExpr).PropRead <> nil) and
       (TFieldAccessExpr(AExpr).PropRead.ReadMethod <> ''))) then
  begin
    { Obj.Prop / TFoo.StaticProp of closure type, read through its getter }
    ATmp := NewFretSlot();
    if TFieldAccessExpr(AExpr).IsStaticPropGet then
    begin
      MD := TMethodDecl(TFieldAccessExpr(AExpr).ResolvedMethod);
      EmptyArgs := TObjectList.Create(False);
      try
        EmitCall(MD, MD.Name, EmptyArgs, ATmp);
      finally
        EmptyArgs.Free();
      end;
    end
    else
      EmitPropReadCall(TFieldAccessExpr(AExpr), ATmp);
    Result := True;
    Exit;
  end;
  if IsIntfRecordCall(AExpr) and IsMethodPtrType(AExpr.ResolvedType) then
  begin
    { I.GetFn() -- itab dispatch, the closure written through x8 }
    MC := TMethodCallExpr(AExpr);
    ATmp := NewFretSlot();
    EmitIntfDispatch(MC.ObjectName, TInterfaceTypeDesc(MC.ResolvedClassType),
      TInterfaceTypeDesc(MC.ResolvedClassType).MethodIndex(MC.Name),
      AExpr.ResolvedType, MC.Args,
      MC.ObjExpr, MC.IsVarParam, nil, ATmp);
    Result := True;
    Exit;
  end;
  if not (AExpr is TMethodCallExpr) then
    Exit;
  MC := TMethodCallExpr(AExpr);
  if (MC.ResolvedMethod is TMethodDecl) and
     (MC.IsStaticCall or TMethodDecl(MC.ResolvedMethod).IsStatic) and
     not MC.IsConstructorCall and
     IsMethodPtrType(TMethodDecl(MC.ResolvedMethod).ResolvedReturnType) then
  begin
    { TFoo.MakeFn(X) -- a static method: no receiver }
    ATmp := EmitClosureResultCall(TMethodDecl(MC.ResolvedMethod), MC.Name,
      MC.Args);
    Result := True;
    Exit;
  end;
  if (MC.ResolvedMethod is TMethodDecl) and
     TMethodDecl(MC.ResolvedMethod).IsRecordMethod and
     IsMethodPtrType(TMethodDecl(MC.ResolvedMethod).ResolvedReturnType) then
  begin
    { R.MkFn(X) -- a RECORD method: Self is the record's address, which the
      record-call dispatcher supplies (a call-result receiver included) }
    ATmp := NewFretSlot();
    EmitRecCallDispatch(AExpr, ATmp);
    Result := True;
    Exit;
  end;
  if not (MC.ResolvedMethod is TMethodDecl) or MC.IsConstructorCall or
     MC.IsStaticCall or MC.IsProcFieldCall or MC.IsMetaclassDispatch or
     TMethodDecl(MC.ResolvedMethod).IsRecordMethod or
     not IsMethodPtrType(TMethodDecl(MC.ResolvedMethod).ResolvedReturnType) then
    Exit;
  { the receiver is pushed for EmitCall to pop into x0 (virtual dispatch
    keys on the method's VTableSlot) }
  MD := TMethodDecl(MC.ResolvedMethod);
  OwnSlot := '';
  OwnH := -1;
  if MC.ObjExpr <> nil then
  begin
    Self.EmitExprToX0(MC.ObjExpr);
    if ArcExprOwnsRef(MC.ObjExpr) then
    begin
      { MkOb().Mk(): the receiver is a +1 transient -- parked in a frame
        slot across the call and released after it (a closure that keeps
        Self holds its own reference through the env) }
      OwnSlot := '__ownrecv.n' + IntToStr(FFretN);
      if not FFrame.ContainsKey(OwnSlot) then
        AddLocal(OwnSlot, 8);
      EmitStoreSlot('x0', OwnSlot);
      OwnH := UnwClassSlotOpen(OwnSlot);
    end
    else if RecvCallHolds(MD, MC.ObjExpr.ResolvedType) and
            not RecvExprIsHeld(MC.ObjExpr) then
      EmitHoldRecv();
  end
  else
  begin
    if not EmitCapturedBase('x0', MC.ObjectName, True, MC.IsVarParam) then
    begin
      EmitLoadSlot('x0', MC.ObjectName);
      if MC.IsVarParam then
        Self.Emit(#9'ldr x0, [x0]');
    end;
    EmitHoldNamedRecv(MD, MC.ResolvedClassType, MC.ObjectName, MC.IsVarParam);
  end;
  EmitPushX0();
  ATmp := '__fret.n' + IntToStr(FFretN);
  FFretN := FFretN + 1;
  if not FFrame.ContainsKey(ATmp) then
    AddLocal(ATmp, 16);
  EmitCall(MD, MC.Name, MC.Args, ATmp, True, MD.VTableSlot);
  if OwnSlot <> '' then
  begin
    UnwStrOpndClose(OwnH);
    EmitOwnedRecvRelease(OwnSlot, MD.ResolvedReturnType, ATmp, -1);
  end;
  Result := True;
end;

procedure TArm64Backend.EmitAggCallScalarToX0(AExpr: TASTExpr);
var
  Tmp: string;
begin
  { An aggregate-returning call in a SCALAR context -- Assigned(GetFn()),
    TMethod(GetM()).Code, a record call's address.  The result needs a
    buffer of its own (the callee writes through x8) and what it owns lives
    until the statement ends, then is released by the _pendrel flush, so a
    consumer that reads through the value still finds it alive.  x0 is the
    value as every other expression of the kind yields it: a record's
    ADDRESS, a closure's code word, an interface's obj half. }
  if AExpr.ResolvedType.Kind = tyRecord then
  begin
    EmitRecCallToRretSlot(AExpr);
    DeferAggRelease(AExpr.ResolvedType);
    Exit;
  end;
  if AExpr.ResolvedType.Kind = tyInterface then
  begin
    if EmitIntfPairToX0X1(AExpr, AExpr.ResolvedType) then
      DeferNativeClassRelease();
    Exit;
  end;
  if not EmitClosureResultToTemp(AExpr, Tmp) then
    InternalError('closure-returning call of this form in a scalar context',
      AExpr);
  EmitSlotAddr('x0', Tmp);
  DeferAggRelease(AExpr.ResolvedType);
  EmitSlotAddr('x9', Tmp);
  Self.Emit(#9'ldr x0, [x9]');
end;

function TArm64Backend.NewFretSlot: string;
begin
  { a fresh 16-byte frame scratch for a closure / method-pointer call
    result (the frame grows lazily -- the body is buffered) }
  Result := '__fret.n' + IntToStr(FFretN);
  FFretN := FFretN + 1;
  if not FFrame.ContainsKey(Result) then
    AddLocal(Result, 16);
end;

function TArm64Backend.EmitClosureResultCall(ACallDecl: TMethodDecl;
  const AName: string; AArgs: TObjectList): string;
begin
  { Call a closure-returning plain routine with x8 pointing at a fresh
    16-byte frame scratch (the frame grows lazily -- the body is buffered,
    as for NewExcFrameSlot) and return the scratch's slot name.  The scratch
    then holds the callee's +1 on the Env. }
  Result := '__fret.n' + IntToStr(FFretN);
  FFretN := FFretN + 1;
  if not FFrame.ContainsKey(Result) then
    AddLocal(Result, 16);
  EmitCall(ACallDecl, AName, AArgs, Result);
end;

{ Block-scoped `var` statement (Phase 4), mirroring x86-64: (1) at the
  env-allocation site the previous execution's block env is released and a
  fresh one allocated, refilling the group's '_cap.' pointer slots -- so a
  closure made in one iteration keeps that iteration's variables; (2) a
  non-captured name re-zeroes its frame slot, releasing a managed old value;
  (3) the optional initialiser runs as an ordinary (redirect-aware)
  assignment. }
procedure TArm64Backend.EmitVarDeclStmt(AStmt: TVarDeclStmt);
var
  Env: TRecordTypeDesc;
  F: TFieldInfo;
  Name: string;
  T: TTypeDesc;
  I: Int;
begin
  if AStmt.IsEnvAllocSite then
  begin
    Env := TRecordTypeDesc(AStmt.EnvType);
    if Env = nil then
      InternalError('block env without an env record (set at every env allocation site)', AStmt);
    EmitArcClearSlot(AStmt.EnvSlotName, '_ClassRelease');
    EmitIntLiteral('x0', Env.TotalSize());
    Self.Emit(Format(#9'adrp x1, %s@PAGE',
      [FieldCleanupSym(CodegenMangle(Env.Name))]));
    Self.Emit(Format(#9'add x1, x1, %s@PAGEOFF',
      [FieldCleanupSym(CodegenMangle(Env.Name))]));
    EmitCallSym('_ClassAlloc');
    EmitStoreSlot('x0', AStmt.EnvSlotName);
    EmitCallSym('_ClassAddRef');
    for I := 0 to Env.Fields.Count - 1 do
    begin
      F := TFieldInfo(Env.Fields.Items[I]);
      EmitLoadSlot('x0', AStmt.EnvSlotName);
      if F.Offset <> 0 then
        EmitAddSubImm('add', 'x0', 'x0', F.Offset);
      EmitStoreSlot('x0', '_cap.' + F.Name);
    end;
  end;
  Name := AStmt.Decl.Names.Strings[0];
  T := AStmt.Decl.ResolvedType;
  if not IsCaptured(Name) and (T <> nil) then
  begin
    if T.IsString() or (T.Kind in [tyClass, tyDynArray]) then
    begin
      if T.IsString() then
        EmitArcClearSlot(Name, '_StringRelease')
      else if T.Kind = tyClass then
        EmitArcClearSlot(Name, '_ClassRelease')
      else
        EmitArcClearSlot(Name, '_DynArrayRelease');
    end
    else if (T.Kind in [tyRecord, tyStaticArray]) or
            IsMethodPtrType(T) or (T.Kind = tyInterface) or
            IsJumboSetType(T) then
    begin
      { release the previous execution's managed content (an interface's
        obj, a closure's Env, a record's or array's fields), then zero
        every byte }
      if ArcTypeHasManagedContent(T) then
      begin
        Self.Emit(#9'str x19, [sp, #-16]!');
        EmitSlotAddr('x19', Name);
        Self.EmitManagedReleaseAt(T, 'x19', True);
        Self.Emit(#9'ldr x19, [sp], #16');
      end;
      EmitSlotAddr('x0', Name);
      Self.Emit(#9'mov x1, #0');
      EmitIntLiteral('x2', T.RawSize());
      EmitCallSym('memset');
    end
    else
      EmitStoreSlot('xzr', Name);
  end;
  if AStmt.InitAssign <> nil then
    EmitStmt(AStmt.InitAssign);
end;

procedure TArm64Backend.EmitEnvPrologue(ADecl: TMethodDecl);
var
  Env: TRecordTypeDesc;
  I: Int;
  F: TFieldInfo;
  Name: string;
  P: TMethodParam;
begin
  { Anonymous-method capture: the enclosing frame heap-allocates the env
    (_ClassAlloc zeroes it, so promoted locals start zero-initialised) and
    takes its own strong reference; a thunk receives the env through its
    hidden '__env.' first parameter and BORROWS it.  Either way each
    '_cap.<Name>' slot gets the address of its env field, so every
    IsCaptured access path redirects unchanged.  Mirrors x86-64
    EmitEnvPrologue. }
  Env := TRecordTypeDesc(ADecl.EnvType);
  if Env = nil then
    InternalError('closure env without an env record (set with EnvCaptured)', ADecl);
  if ADecl.IsAnonThunk then
    EmitLoadSlot('x0', '__env.')
  else
  begin
    EmitIntLiteral('x0', Env.TotalSize());
    Self.Emit(Format(#9'adrp x1, %s@PAGE',
      [FieldCleanupSym(CodegenMangle(Env.Name))]));
    Self.Emit(Format(#9'add x1, x1, %s@PAGEOFF',
      [FieldCleanupSym(CodegenMangle(Env.Name))]));
    EmitCallSym('_ClassAlloc');
    EmitStoreSlot('x0', '__envp.');
    EmitCallSym('_ClassAddRef');
    EmitLoadSlot('x0', '__envp.');
  end;
  for I := 0 to ADecl.EnvCaptured.Count - 1 do
  begin
    Name := ADecl.EnvCaptured.Strings[I];
    F := Env.FindField(Name);
    if F = nil then
      InternalError('captured name without an env field (every EnvCaptured name has one)', ADecl);
    EmitAddSubImm('add', 'x1', 'x0', F.Offset);
    EmitStoreSlot('x1', '_cap.' + Name);
  end;
  if ADecl.IsAnonThunk then
  begin
    { thunk from a method body: materialise the real Self slot from the env
      field (Self is never reassigned -- snapshot = by-ref) }
    if ThunkHoldsWeakSelf(ADecl) then
    begin
      { [Weak Self]: the receiver, or nil once it is gone, held for the
        call -- the epilogue releases it (FrameSlotInventory) }
      EmitLoadSlot('x0', '_cap.Self');
      EmitCallSym('_WeakLoad');
      EmitStoreSlot('x0', 'Self');
    end
    else if ADecl.EnvCaptured.IndexOf('Self') >= 0 then
    begin
      EmitLoadSlot('x9', '_cap.Self');
      Self.Emit(#9'ldr x0, [x9]');
      EmitStoreSlot('x0', 'Self');
    end;
    Exit;
  end;
  { enclosing METHOD frame: snapshot Self into its env field, with the env's
    own retain (the env cleanup releases it) }
  if ADecl.EnvCaptured.IndexOf('Self') >= 0 then
  begin
    if Env.FindField('Self').IsWeak then
    begin
      { [Weak Self]: the env field is a weak reference: the receiver is not
        held, and reads nil once it dies (the env cleanup drops it);
        x86-64 parity }
      EmitLoadSlot('x0', '_cap.Self');
      EmitLoadSlot('x1', 'Self');
      EmitCallSym('_WeakAssign');
    end
    else
    begin
      EmitLoadSlot('x0', 'Self');
      EmitLoadSlot('x9', '_cap.Self');
      Self.Emit(#9'str x0, [x9]');
      { an unretained Self (no literal in the frame uses it --
        ReleaseUnusedSelfCaptures) takes no reference: the env cleanup
        skips it too }
      if not Env.FindField('Self').IsUnretained then
        EmitCallSym('_ClassAddRef');
    end;
  end;
  { captured VALUE parameters: copy the spilled param into its env field;
    a managed value takes the env's own reference }
  for I := 0 to ADecl.Params.Count - 1 do
  begin
    P := TMethodParam(ADecl.Params.Items[I]);
    if ADecl.EnvCaptured.IndexOf(P.ParamName) < 0 then Continue;
    F := Env.FindField(P.ParamName);
    if P.IsVarParam or P.IsOpenArray then
      InternalError('closure capture of a var or open-array parameter (the front end rejects both)', ADecl);
    if (F.TypeDesc.Kind in [tyRecord, tyStaticArray, tyInterface]) or
       IsMethodPtrType(F.TypeDesc) or IsJumboSetType(F.TypeDesc) then
    begin
      { a value wider than a word, held inline in its param slot: copy all
        of it, then the env's own references (an interface's obj, a
        closure's Env, a record's or array's managed content) -- the env
        owns its copy independently of the param, which the exit pass
        releases }
      EmitLoadSlot('x0', '_cap.' + P.ParamName);
      EmitSlotAddr('x1', P.ParamName);
      EmitIntLiteral('x2', F.TypeDesc.RawSize());
      EmitCallSym('memcpy');
      Self.Emit(#9'str x19, [sp, #-16]!');
      EmitLoadSlot('x19', '_cap.' + P.ParamName);
      Self.EmitManagedAddRefAt(F.TypeDesc, 'x19');
      Self.Emit(#9'ldr x19, [sp], #16');
      Continue;
    end;
    EmitLoadSlot('x0', P.ParamName);
    EmitLoadSlot('x9', '_cap.' + P.ParamName);
    EmitStoreByWidth('x0', 'x9', F.TypeDesc);
    case F.TypeDesc.Kind of
      tyString:   EmitCallSym('_StringAddRef');
      tyClass:    if not F.IsWeak then EmitCallSym('_ClassAddRef');
      tyDynArray: EmitCallSym('_DynArrayAddRef');
    else
      { every other kind is unmanaged, or held inline and retained by the copy above }
    end;
  end;
end;

function TArm64Backend.DynElemHookSym(AElem: TTypeDesc): string;
var
  I: Int;
begin
  Result := '';
  case ArcScopeExitReleaseKind(AElem) of
    arkString:   Result := DarwinSym('_DynElemsString');
    arkClass:    Result := DarwinSym('_DynElemsClass');
    arkIntf:     Result := DarwinSym('_DynElemsIntf');
    arkDynArray: Result := DarwinSym('_DynElemsDynArray');
    arkRefEnv:   Result := DarwinSym('_DynElemsRefEnv');
    arkAggregate:
    begin
      I := FDynElemHooks.IndexOf(AElem);
      if I < 0 then
        I := FDynElemHooks.Add(AElem);
      Result := DarwinSym('__DynElems.n' + IntToStr(I));
    end;
  else
    { arkNone: an unmanaged element needs no hook }
  end;
end;

procedure TArm64Backend.EmitDynSetLengthCall(AElem: TTypeDesc);
var
  Hook: string;
begin
  EmitIntLiteral('x2', AElem.RawSize());
  Hook := DynElemHookSym(AElem);
  if Hook = '' then
  begin
    EmitCallSym('_DynArraySetLength');
    Exit;
  end;
  Self.Emit(Format(#9'adrp x3, %s@PAGE', [Hook]));
  Self.Emit(Format(#9'add x3, x3, %s@PAGEOFF', [Hook]));
  EmitCallSym('_DynArraySetLengthM');
end;

procedure TArm64Backend.EmitDynSetLengthAtCall(AElem: TTypeDesc);
begin
  EmitDynArrayRtlCall('_DynArraySetLengthAt', AElem, 'x2', 'x3');
end;

procedure TArm64Backend.EmitDynArrayRtlCall(const ASym: string;
  AElem: TTypeDesc; const ASizeReg, AHookReg: string);
var
  Hook: string;
begin
  EmitIntLiteral(ASizeReg, AElem.RawSize());
  Hook := DynElemHookSym(AElem);
  if Hook = '' then
    EmitIntLiteral(AHookReg, 0)
  else
  begin
    Self.Emit(Format(#9'adrp %s, %s@PAGE', [AHookReg, Hook]));
    Self.Emit(Format(#9'add %s, %s, %s@PAGEOFF', [AHookReg, AHookReg, Hook]));
  end;
  EmitCallSym(ASym);
end;

procedure TArm64Backend.EmitDynArrayOperandToX0(AExpr: TASTExpr);
begin
  Self.EmitExprToX0(AExpr);
  if ArcExprOwnsRef(AExpr) then
    DeferNativeRelease('_DynArrayRelease');
end;

procedure TArm64Backend.EmitDynArrayCopyCall(ACall: TFuncCallExpr);
begin
  EmitDynArrayOperandToX0(TASTExpr(ACall.Args.Items[0]));
  EmitPushX0();                                       { [A] }
  if ACall.Args.Count > 1 then
    EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[1]))
  else
    EmitIntLiteral('x0', 0);
  EmitPushX0();                                       { [A][I] }
  if ACall.Args.Count > 2 then
    EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[2]))
  else
    EmitIntLiteral('x0', High(Int64));                { the rest of A }
  Self.Emit(#9'mov x2, x0');
  Self.Emit(#9'ldr x1, [sp]');
  Self.Emit(#9'ldr x0, [sp, #16]');
  Self.Emit(#9'add sp, sp, #32');
  EmitDynArrayRtlCall('_DynArrayCopy',
    TDynArrayTypeDesc(ACall.ResolvedType).ElementType, 'x3', 'x4');
end;

procedure TArm64Backend.EmitArrayConstCopy(ACall: TFuncCallExpr);
var
  Src: TASTExpr;
begin
  Src := TASTExpr(ACall.Args.Items[0]);
  { an array of records is a read-only variable, and may be captured }
  if (Src is TIdentExpr) and (TIdentExpr(Src).ConstArraySymbol = '') then
    EmitVarArgAddrToX0(Src)
  else
    Self.EmitExprToX0(Src);                           { the data's address }
  EmitIntLiteral('x1', TStaticArrayTypeDesc(Src.ResolvedType).HighBound + 1);
  EmitDynArrayRtlCall('_DynArrayFromElems',
    TDynArrayTypeDesc(ACall.ResolvedType).ElementType, 'x2', 'x3');
end;

procedure TArm64Backend.EmitDynArrayConcat(ABin: TBinaryExpr);
begin
  EmitDynArrayOperandToX0(ABin.Left);
  EmitPushX0();                                       { [L] }
  EmitDynArrayOperandToX0(ABin.Right);
  Self.Emit(#9'mov x1, x0');
  EmitPopTo('x0');
  EmitDynArrayRtlCall('_DynArrayConcat',
    TDynArrayTypeDesc(ABin.ResolvedType).ElementType, 'x2', 'x3');
end;

procedure TArm64Backend.EmitDynArrayDeleteInsert(ACall: TProcCall);
var
  IsInsert: Boolean;
  Target: TASTExpr;
begin
  IsInsert := IsBuiltinCall(ACall, 'Insert');
  if IsInsert then
    Target := TASTExpr(ACall.Args.Items[1])
  else
    Target := TASTExpr(ACall.Args.Items[0]);
  { the array is reached through its ADDRESS (the var-argument walk), so a
    var param, a capture, a Self field, a record field and an element are
    all updated where they live; the routine consumes the old reference and
    returns the new one, which is stored back with no further ARC (Delete
    stores it itself, before it releases the old array) }
  EmitVarArgAddrToX0(Target);
  EmitPushX0();                                       { [&A] }
  if IsInsert then
  begin
    EmitDynArrayOperandToX0(TASTExpr(ACall.Args.Items[0]));
    EmitPushX0();                                     { [&A][Src] }
    EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[2]));
    Self.Emit(#9'mov x2, x0');                        { Index }
    Self.Emit(#9'ldr x1, [sp]');                      { Src }
  end
  else
  begin
    EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[1]));
    EmitPushX0();                                     { [&A][I] }
    EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[2]));
    Self.Emit(#9'mov x2, x0');                        { Count }
    Self.Emit(#9'ldr x1, [sp]');                      { Index }
  end;
  Self.Emit(#9'ldr x0, [sp, #16]');                   { &A }
  if IsInsert then
  begin
    Self.Emit(#9'ldr x0, [x0]');                      { the old array }
    EmitDynArrayRtlCall('_DynArrayInsert',
      TDynArrayTypeDesc(Target.ResolvedType).ElementType, 'x3', 'x4');
    Self.Emit(#9'ldr x9, [sp, #16]');
    Self.Emit(#9'str x0, [x9]');
  end
  else
    EmitDynArrayRtlCall('_DynArrayDeleteAt',
      TDynArrayTypeDesc(Target.ResolvedType).ElementType, 'x3', 'x4');
  Self.Emit(#9'add sp, sp, #32');
end;

procedure TArm64Backend.EmitDynElemHooks;
var
  T: TTypeDesc;
  Sym, LLoop, LRel, LNext, LDone: string;
begin
  { __DynElems_<n>(Data, Count, ARetain): retain (ARetain <> 0) or release
    the managed content of Count consecutive elements of one aggregate
    type.  x19 walks the elements (the ARC walks need a callee-saved base),
    x22 counts down, x23 holds the mode. }
  while FDynElemHooksDone < FDynElemHooks.Count do
  begin
    T := TTypeDesc(FDynElemHooks.Items[FDynElemHooksDone]);
    Sym := DarwinSym('__DynElems.n' + IntToStr(FDynElemHooksDone));
    FDynElemHooksDone := FDynElemHooksDone + 1;
    LLoop := NewLabel('dhl');
    LRel := NewLabel('dhr');
    LNext := NewLabel('dhn');
    LDone := NewLabel('dhd');
    Self.Emit('');
    Self.Emit('.text');
    Self.Emit('.balign 4');
    Self.Emit(Sym + ':');
    Self.Emit(#9'stp x29, x30, [sp, #-48]!');
    Self.Emit(#9'mov x29, sp');
    Self.Emit(#9'stp x19, x22, [sp, #16]');
    Self.Emit(#9'str x23, [sp, #32]');
    Self.Emit(#9'mov x19, x0');
    Self.Emit(#9'mov x22, x1');
    Self.Emit(#9'mov w23, w2');
    Self.Emit(LLoop + ':');
    Self.Emit(#9'cmp x22, #0');
    Self.Emit(#9'b.le ' + LDone);
    Self.Emit(#9'cbz w23, ' + LRel);
    Self.EmitManagedAddRefAt(T, 'x19');
    Self.Emit(#9'b ' + LNext);
    Self.Emit(LRel + ':');
    { nil each slot before its release: when a destructor raises,
      AbandonElements runs the hook again for the rest }
    Self.EmitManagedReleaseAt(T, 'x19', True);
    Self.Emit(LNext + ':');
    EmitAddSubImm('add', 'x19', 'x19', T.RawSize());
    Self.Emit(#9'sub x22, x22, #1');
    Self.Emit(#9'b ' + LLoop);
    Self.Emit(LDone + ':');
    Self.Emit(#9'ldp x19, x22, [sp, #16]');
    Self.Emit(#9'ldr x23, [sp, #32]');
    Self.Emit(#9'ldp x29, x30, [sp], #48');
    Self.Emit(#9'ret');
  end;
end;

procedure TArm64Backend.EmitEnvCleanupFn(AEnv: TRecordTypeDesc);
var
  Sym: string;
  H: Int;
begin
  { The env record's field-cleanup routine, handed to _ClassAlloc: releases
    the managed captured values when the last closure (or the frame) drops
    the env.  Same shape as a class's _FieldCleanup.  Weak, because the
    record name is only unit-unique. }
  Sym := FieldCleanupSym(CodegenMangle(AEnv.Name));
  Self.Emit('');
  Self.Emit('.text');
  Self.Emit('.balign 4');
  EmitWeakDef(Sym);
  Self.Emit(Sym + ':');
  H := EmitCleanupEnter();
  Self.EmitRecordFieldReleases(AEnv, 'x19');
  EmitCleanupLeave(H);
end;

procedure TArm64Backend.EmitParenlessCtor(AFA: TFieldAccessExpr);
var
  MC: TMethodCallExpr;
begin
  if AFA.Base <> nil then
    InternalError('parameterless constructor on a receiver expression (the ' +
      'front end requires parentheses there)', AFA);
  MC := TMethodCallExpr.Create();
  try
    MC.Line := AFA.Line;
    MC.Col := AFA.Col;
    MC.ObjectName := AFA.RecordName;
    MC.Name := AFA.FieldName;
    MC.ResolvedType := AFA.ResolvedType;
    MC.ResolvedClassType := AFA.ResolvedType;
    MC.ResolvedMethod := AFA.ResolvedMethod;
    MC.IsConstructorCall := True;
    EmitMethodCallExpr(MC);
  finally
    MC.Free();
  end;
end;

procedure TArm64Backend.EmitMetaclassRecvToX0(const AName: string;
  AObjExpr: TASTExpr; AIsVarParam: Boolean);
begin
  if AObjExpr <> nil then
  begin
    Self.EmitExprToX0(AObjExpr);
    Exit;
  end;
  if EmitCapturedBase('x0', AName, True, AIsVarParam) then
    Exit;
  EmitLoadSlot('x0', AName);
  if AIsVarParam then
    Self.Emit(#9'ldr x0, [x0]');
end;

procedure TArm64Backend.EmitSetIncludeExclude(ACall: TProcCall;
  AInclude: Boolean);
var
  SetT: TSetTypeDesc;
  LVal: TAddrOfExpr;
  W: Int;
begin
  { Include(S, E) / Exclude(S, E), mirroring x86-64: the set lvalue is
    addressed through a transient @-wrapper, so a plain variable, a field and
    an element all work.  A jumbo set (> 64 members) goes to _SetInclude /
    _SetExclude with its address and the ordinal; a small set ORs in (or
    BICs out) 1 shl ord(E) at the set's own storage width. }
  SetT := TSetTypeDesc(TASTExpr(ACall.Args.Items[0]).ResolvedType);
  Self.EmitExprToX0(TASTExpr(ACall.Args.Items[1]));       { ordinal }
  if not SetT.IsJumbo() then
  begin
    Self.Emit(#9'mov x1, x0');
    Self.Emit(#9'movz x0, #1');
    Self.Emit(#9'lsl x0, x0, x1');                         { mask }
  end;
  EmitPushX0();
  LVal := TAddrOfExpr.Create();
  try
    LVal.Line := ACall.Line;
    LVal.Col := ACall.Col;
    LVal.Expr := TASTExpr(ACall.Args.Items[0]);
    Self.EmitExprToX0(LVal);                                { &S }
  finally
    LVal.Expr := nil;   { Args[0] is owned by the call node }
    LVal.Free();
  end;
  EmitPopTo('x1');
  if SetT.IsJumbo() then
  begin
    if AInclude then
      EmitCallSym('_SetInclude')
    else
      EmitCallSym('_SetExclude');
    Exit;
  end;
  W := SetT.RawSize();
  case W of
    1: Self.Emit(#9'ldrb w2, [x0]');
    2: Self.Emit(#9'ldrh w2, [x0]');
    4: Self.Emit(#9'ldr w2, [x0]');
  else
    Self.Emit(#9'ldr x2, [x0]');
  end;
  if AInclude then
    Self.Emit(#9'orr x2, x2, x1')
  else
  begin
    Self.Emit(#9'mvn x1, x1');                             { no bic encoding }
    Self.Emit(#9'and x2, x2, x1');
  end;
  case W of
    1: Self.Emit(#9'strb w2, [x0]');
    2: Self.Emit(#9'strh w2, [x0]');
    4: Self.Emit(#9'str w2, [x0]');
  else
    Self.Emit(#9'str x2, [x0]');
  end;
end;

procedure TArm64Backend.EmitFatFieldStoreStacked(AFld: TFieldInfo;
  AValueExpr: TASTExpr);
var
  IsRef, Owned: Boolean;
begin
  { A closure / method-pointer FIELD (16 bytes: Code, Env) at AFld.Offset of
    the instance whose address is on TOP of the stack (consumed).  The value
    is materialised at an address first -- a literal into its hidden slot,
    a variable at its own slot -- then both words are copied.  For
    'reference to' the incoming Env is retained before the old one is
    released (so F := F is safe); 'of object' receivers stay unretained. }
  IsRef := (AFld.TypeDesc.Kind = tyProcedural) and
           TProceduralTypeDesc(AFld.TypeDesc).IsReference;
  if AValueExpr is TNilLiteral then
  begin
    Self.Emit(#9'ldr x9, [sp], #16');
    EmitAddSubImm('add', 'x9', 'x9', AFld.Offset);
    if IsRef then
      Self.Emit(#9'ldr x0, [x9, #8]');          { the old Env }
    Self.Emit(#9'stp xzr, xzr, [x9]');
    if IsRef then
      EmitCallSym('_ClassRelease');             { once the field is clear }
    Exit;
  end;
  Owned := EmitFatSourceAddrToX0(AValueExpr, AFld.TypeDesc);
  EmitPushX0();                                  { [base][&value] }
  if IsRef then
  begin
    if not Owned then
    begin
      Self.Emit(#9'ldr x0, [sp]');
      Self.Emit(#9'ldr x0, [x0, #8]');
      EmitCallSym('_ClassAddRef');               { the field's own Env ref }
    end;
  end;
  Self.Emit(#9'ldr x1, [sp]');
  Self.Emit(#9'ldp x10, x11, [x1]');
  Self.Emit(#9'ldr x9, [sp, #16]');
  EmitAddSubImm('add', 'x9', 'x9', AFld.Offset);
  if IsRef then
    Self.Emit(#9'ldr x0, [x9, #8]');             { the old Env }
  Self.Emit(#9'stp x10, x11, [x9]');
  if IsRef then
    EmitCallSym('_ClassRelease');                { once the new pair is in }
  Self.Emit(#9'add sp, sp, #32');                { drop &value and base }
end;

procedure TArm64Backend.EmitProcFieldAddr(const AObjectName: string;
  AObjExpr: TASTExpr; AIsVarParam, AImplicitSelf: Boolean;
  AReceiver: TTypeDesc; AField: TFieldInfo; ANode: TASTNode);
var
  IsRec: Boolean;
begin
  { x0 := the address of a procedural-typed FIELD.  The receiver base follows
    the class-vs-record rule (BUG-20260722-closure-record-field-direct-call):
    a class reference's VALUE is the instance, a record's ADDRESS is its
    storage.  Every arm here is call-free except the chained-expression one,
    which runs before any argument is evaluated; a receiver it returns is
    released at the statement end. }
  if AField = nil then
    InternalError('procedural-field call without field info (set with IsProcFieldCall)', ANode);
  IsRec := (AReceiver <> nil) and (AReceiver.Kind = tyRecord);
  if AImplicitSelf then
    EmitLoadSlot('x0', 'Self')        { a record method's Self is an address too }
  else if AObjExpr <> nil then
  begin
    if (AObjExpr.ResolvedType <> nil) and (AObjExpr.ResolvedType.Kind = tyRecord) then
      EmitRecAddrToX0(AObjExpr)
    else
    begin
      Self.EmitExprToX0(AObjExpr);
      { MkHold().FP(5): a receiver a call returned stays alive through the
        call, released at the statement end }
      if ArcExprOwnsRef(AObjExpr) then
        DeferNativeClassRelease();
    end;
  end
  else if IsRec then
  begin
    if IsCaptured(AObjectName) then
    begin
      EmitLoadSlot('x0', '_cap.' + AObjectName);
      if AIsVarParam then
        Self.Emit(#9'ldr x0, [x0]');
    end
    else
      { a var/out record's slot holds the caller's record address; a BY-VALUE
        record param (IsVarParam too, records pass by reference) has its
        copy inline -- EmitRecordBaseAddr tells the two apart }
      EmitRecordBaseAddr('x0', AObjectName, AIsVarParam);
  end
  else if not EmitCapturedBase('x0', AObjectName, True, AIsVarParam) then
  begin
    EmitLoadSlot('x0', AObjectName);
    if AIsVarParam then
      Self.Emit(#9'ldr x0, [x0]');
  end;
  if AField.Offset <> 0 then
    EmitAddSubImm('add', 'x0', 'x0', AField.Offset);
end;

procedure TArm64Backend.EmitProcFieldCall(const AObjectName: string;
  AObjExpr: TASTExpr; AIsVarParam, AImplicitSelf: Boolean;
  AReceiver: TTypeDesc; AField: TFieldInfo; AArgs: TObjectList;
  ANode: TASTNode; const ASretDest: string; ASretSpOff: Int);
var
  PT: TProceduralTypeDesc;
begin
  { Obj.Handler(args) / Handler(args) where Handler is a procedural-typed
    FIELD: address the field, then dispatch through it -- a closure / method
    pointer as a fat value (Env or Self in x0), a plain procedure pointer as
    one code word.  A result that comes back through x8 (an interface, a
    record too big for registers) lands in ASretDest. }
  if (AField = nil) or not (AField.TypeDesc is TProceduralTypeDesc) then
    InternalError('procedural-field call on a field that is not procedural (the front end resolves only those)', ANode);
  PT := TProceduralTypeDesc(AField.TypeDesc);
  EmitProcFieldAddr(AObjectName, AObjExpr, AIsVarParam, AImplicitSelf,
    AReceiver, AField, ANode);
  EmitFatPtrCall('x0', PT, AArgs, IsMethodPtrType(PT), ASretDest, ASretSpOff);
end;

procedure TArm64Backend.EmitProcFieldCallExpr(AExpr: TASTExpr;
  const ASretDest: string; ASretSpOff: Int);
var
  ME: TMethodCallExpr;
begin
  { a procedural-field call (IsProcFieldCallExpr) with its result buffer }
  if AExpr is TFuncCallExpr then
  begin
    EmitProcFieldCall('', nil, False, True, nil,
      TFuncCallExpr(AExpr).ProcFieldInfo, TFuncCallExpr(AExpr).Args, AExpr,
      ASretDest, ASretSpOff);
    Exit;
  end;
  ME := TMethodCallExpr(AExpr);
  EmitProcFieldCall(ME.ObjectName, ME.ObjExpr, ME.IsVarParam, False,
    ME.ResolvedClassType, ME.ProcFieldInfo, ME.Args, AExpr, ASretDest,
    ASretSpOff);
end;

procedure TArm64Backend.EmitDiscardedBuiltinCall(ACall: TASTExpr);
var
  RT: TTypeDesc;
begin
  RT := ACall.ResolvedType;
  if (RT <> nil) and RT.IsFloat() then
  begin
    EmitExprToD0(ACall);
    Exit;
  end;
  EmitExprToX0(ACall);
  { builtin results come back owned (rc=1), as from a direct call }
  if RT = nil then Exit;
  if RT.IsString() then
    EmitCallSym('_StringRelease')
  else if RT.Kind = tyClass then
    EmitCallSym('_ClassRelease')
  else if RT.Kind = tyDynArray then
    EmitCallSym('_DynArrayRelease');
end;

procedure TArm64Backend.EmitDiscardedProcResult(APT: TProceduralTypeDesc);
begin
  { a DISCARDED owned result of a call through a procedural value is released,
    as for a direct call (results come back rc=1) }
  if (APT = nil) or (APT.ReturnType = nil) then Exit;
  if APT.ReturnType.IsString() then
    EmitCallSym('_StringRelease')
  else if APT.ReturnType.Kind = tyClass then
    EmitCallSym('_ClassRelease')
  else if APT.ReturnType.Kind = tyDynArray then
    EmitCallSym('_DynArrayRelease');
end;

procedure TArm64Backend.EmitIndirectFuncCallExpr(AExpr: TIndirectFuncCallExpr;
  const ASret: string; ASretSpOff: Int);
var
  PT: TProceduralTypeDesc;
  Slot: string;
  Owned: Boolean;
  EnvH, Off: Int;
  Lbl: string;
begin
  { The callee value is parked in a per-site frame slot -- the arguments may
    themselves call -- and the call goes through EmitFatPtrCall's plain-pointer
    form, so every argument class (var, float, open array) is lowered exactly
    as for a direct call.  A closure / method-pointer callee is a 16-byte
    pair, copied with its own Env reference (below). }
  PT := TProceduralTypeDesc(AExpr.ResolvedProcType);
  if PT = nil then
    InternalError('indirect call without a resolved procedural type (set by the semantic pass)', AExpr);
  if IsMethodPtrType(PT) then
  begin
    { MakeClosure()(args), Obj.GetFn()(args), L[0](), P^(), TM(M)(args):
      the callee pair, from the shared source lowering, is copied into a
      per-site scratch that holds its OWN Env reference for the call -- a
      body that overwrites the source cannot free the Env it runs in -- and
      a 'reference to' Env is dropped after the call }
    Slot := NewFretSlot();
    Owned := EmitFatSourceAddrToX0(AExpr.CalleeExpr, PT);
    EmitSlotAddr('x1', Slot);
    Self.Emit(#9'ldp x9, x10, [x0]');
    Self.Emit(#9'stp x9, x10, [x1]');
    if PT.IsReference and not Owned then
    begin
      Self.Emit(#9'mov x0, x10');
      EmitCallSym('_ClassAddRef');
    end;
    { the copy's Env reference is the frame's while the arguments are
      evaluated and the call runs }
    EnvH := -1;
    if PT.IsReference and (FUnw <> nil) and FFrame.TryGetValue(Slot, Off) then
    begin
      EnvH := FUnw.OpenRange(UNW_REFENV, -Off, 0, 0, False, Lbl);
      if Lbl <> '' then Self.Emit(Lbl + ':');
    end;
    EmitSlotAddr('x9', Slot);
    EmitFatPtrCall('x9', PT, AExpr.Args, True, ASret, ASretSpOff);
    UnwStrOpndClose(EnvH);
    if PT.IsReference then
    begin
      { every result register survives the release: x0:x1 (a 16-byte
        record) and d0..d3 (a floating-point HFA) }
      Self.Emit(#9'sub sp, sp, #48');
      Self.Emit(#9'stp x0, x1, [sp]');
      Self.Emit(#9'stp d0, d1, [sp, #16]');
      Self.Emit(#9'stp d2, d3, [sp, #32]');
      EmitSlotAddr('x9', Slot);
      Self.Emit(#9'ldr x0, [x9, #8]');
      EmitCallSym('_ClassRelease');
      Self.Emit(#9'ldp d2, d3, [sp, #32]');
      Self.Emit(#9'ldp d0, d1, [sp, #16]');
      Self.Emit(#9'ldp x0, x1, [sp]');
      Self.Emit(#9'add sp, sp, #48');
    end;
    Exit;
  end;
  Slot := '__icv.n' + IntToStr(FJArgN);
  FJArgN := FJArgN + 1;
  if not FFrame.ContainsKey(Slot) then
    AddLocal(Slot, 8);
  Self.EmitExprToX0(AExpr.CalleeExpr);
  EmitStoreSlot('x0', Slot);
  EmitSlotAddr('x9', Slot);
  EmitFatPtrCall('x9', PT, AExpr.Args, False, ASret, ASretSpOff);
end;

procedure TArm64Backend.EmitFatPtrCall(const AAddrReg: string;
  AProcType: TProceduralTypeDesc; AArgs: TObjectList; AIsFat: Boolean;
  const ASretDest: string; ASretSpOff: Int);
var
  I: Int;
  Decl: TMethodDecl;
  Par: TMethodParam;
  Info: TProcParamInfo;
  Slot, Scratch, SretDest: string;
  RT: TTypeDesc;
begin
  { AAddrReg holds the address of a procedural value: a 16-byte fat value
    (Code at +0, Env/Self at +8) when AIsFat, else one plain code word.

    The call itself is an ordinary EmitCall against a TMethodDecl synthesised
    from the procedural type's signature, so every argument class EmitCall
    lowers -- doubles, records by shape, interfaces, closures, jumbo sets,
    var/out, owned transients released after the call -- works through a
    closure exactly as through a direct call, and the two cannot drift.  The
    Env rides as the hidden first argument the way a method's Self does
    (pushed, ASelfPushed), and VIRT_INDIRECT makes EmitCall branch through the
    code word instead of a symbol.  The value's address is parked in a
    per-site frame slot, because the arguments may themselves call. }
  Slot := '__icall.n' + IntToStr(FJArgN);
  FJArgN := FJArgN + 1;
  if not FFrame.ContainsKey(Slot) then
    AddLocal(Slot, 8);
  Self.Emit(Format(#9'mov x10, %s', [AAddrReg]));
  EmitStoreSlot('x10', Slot);
  Decl := TMethodDecl.Create();
  try
    for I := 0 to AProcType.Params.Count - 1 do
    begin
      Info := TProcParamInfo(AProcType.Params.Items[I]);
      Par := TMethodParam.Create();
      Par.ParamName := Info.Name;
      Par.ResolvedType := Info.TypeDesc;
      Par.IsVarParam := Info.IsVarParam;
      Par.IsConstParam := Info.IsConstParam;
      { an open array travels as its (data, high) pair, as in a direct call }
      Par.IsOpenArray := (Info.TypeDesc <> nil) and
        (Info.TypeDesc.Kind = tyOpenArray);
      Decl.Params.Add(Par);
    end;
    Decl.ResolvedReturnType := AProcType.ReturnType;
    if AIsFat then
    begin
      EmitLoadSlot('x10', Slot);
      Self.Emit(#9'ldr x0, [x10, #8]');       { Env / Self -> hidden first arg }
      { the closure's Env, or the method pointer's receiver, is held for the
        call: the callee may clear the variable the value was read from (a
        handler that disconnects itself), which would free the Env it is
        running in }
      if not FNoRecvHold then
        EmitHoldRecv();
      EmitPushX0();
    end;
    FIndirectSlot := Slot;
    { A result that comes back through x8 (a record over 16 bytes or with a
      managed field, an interface, a jumbo set) needs a buffer for the callee
      to write.  A caller that wants the value passes one; a call with none is
      DISCARDED (G(); as a statement), and x8 would hold whatever was left in
      it -- the callee then wrote through it.  Give it a scratch of its own and
      drop what the callee handed over, as a discarded direct call does. }
    SretDest := ASretDest;
    Scratch := '';
    RT := AProcType.ReturnType;
    if (SretDest = '') and (ASretSpOff = SRET_NO_BUF) and (RT <> nil) and
       ((RT.Kind = tyInterface) or IsInlineBytesAgg(RT) or
        IsMethodPtrType(RT) or
        ((RT.Kind = tyRecord) and
         (RecReturnShape(TRecordTypeDesc(RT)) = 0))) then
    begin
      Scratch := '__dret.n' + IntToStr(FJArgN);
      FJArgN := FJArgN + 1;
      if not FFrame.ContainsKey(Scratch) then
        AddLocal(Scratch, RT.RawSize());
      SretDest := Scratch;
    end;
    EmitCall(Decl, '', AArgs, SretDest, AIsFat, VIRT_INDIRECT, ASretSpOff);
    { a cdecl routine is foreign code: AAPCS64 leaves the bits of x0 above a
      narrow result undefined, so normalise it to its declared width as
      EmitCall does after a direct external call -- an Int32 -1 read back
      as 4294967295 (BUG-20261128-arm64-indirect-int32-result-not-extended) }
    if (not AIsFat) and (AProcType.CallingConv = 'cdecl') and (RT <> nil) and
       (RT.RawSize() < 8) then
      EmitNarrowX0(RT);
    if Scratch <> '' then
    begin
      if RT.Kind = tyInterface then
      begin
        EmitLoadSlot('x0', Scratch);
        EmitCallSym('_ClassRelease');
      end
      else if IsMethodPtrType(RT) then
      begin
        { a discarded closure: its Env reference is the callee's +1 }
        if TProceduralTypeDesc(RT).IsReference then
        begin
          EmitSlotAddr('x9', Scratch);
          Self.Emit(#9'ldr x0, [x9, #8]');
          EmitCallSym('_ClassRelease');
        end;
      end
      else if ArcTypeHasManagedContent(RT) then
      begin
        { a record's fields, or a static array's elements }
        Self.Emit(#9'str x19, [sp, #-16]!');
        EmitSlotAddr('x19', Scratch);
        Self.EmitManagedReleaseAt(RT, 'x19', True);
        Self.Emit(#9'ldr x19, [sp], #16');
      end;
    end;
  finally
    Decl.Free();
  end;
end;

procedure TArm64Backend.EmitOwnedStrTransientRelease(AValueExpr: TASTExpr);
begin
  { The transient pointer is in x0.  An rc=0 unowned transient must have
    been PINNED (_StringAddRef) BEFORE the consuming call: a by-value
    callee param's own entry-retain/exit-release cycle frees an unpinned
    rc=0 transient during the call, so pinning here (after the call) was a
    double-free with a non-storing callee
    (BUG-20260722-arm64-propsetter-pin-after-call).  This helper now emits
    only the release half; call sites emit the pre-call pin. }
  EmitCallSym('_StringRelease');
end;

{ Pin an rc=0 unowned string transient (value in x0) BEFORE the call that
  consumes it: 0 -> 1, so the callee's borrow cycle cannot free it and the
  post-call release balances (1 -> 0 frees, or higher when the callee
  stored it).  x0 is preserved.  rc=1 owned transients need no pin. }
procedure TArm64Backend.EmitOwnedStrTransientPin(AValueExpr: TASTExpr);
begin
  if ArcExprIsUnownedStrTransient(AValueExpr) then
  begin
    EmitPushX0();
    EmitCallSym('_StringAddRef');
    EmitPopTo('x0');
  end;
end;

procedure TArm64Backend.EmitIndexedPropWrite(AProp: TPropertyInfo;
  const AOwner: string; AOwnerDesc: TTypeDesc; AVSlot: Int;
  AIndex, AValue: TASTExpr; AStmt: TASTStmt);
var
  RelStr: Boolean;
  Shape: Int;
begin
  { setter(self, index, value) for an indexed property write, shared by the
    field form (Obj.Items[I] := V) and the DEFAULT-property form
    (Obj[I] := V, a TStaticSubscriptAssign carrying PropWriteInfo) }
  if AProp.IsStatic then
    InternalError('static indexed property write was not lowered to its ' +
      'static setter call', AStmt);
  { a float value needs a d register: every route here with one -- class and
    interface receivers -- is lowered to the setter call by the semantic
    pass (BuildSetterCall / BuildIntfSetterCall) }
  if AProp.TypeDesc.IsFloat() then
    InternalError('float indexed property write was not lowered to its ' +
      'setter call', AStmt);
  { The index rides in one integer register — an int OR a string (a
    pointer) fits identically (leg 18).  A string KEY is passed BORROWED:
    the by-value setter param retains its own copy only if it stores the
    key, so the caller adds no ref — matching the x86-64 (:15211) and QBE
    (:7310) reference backends, which have no index-type guard and no key
    AddRef.  Other non-integer index kinds (float/record/managed-non-string)
    stay an honest hole. }
  if not (IsIntFam(AIndex.ResolvedType) or
          (AIndex is TIntLiteral) or
          ((AIndex.ResolvedType <> nil) and
           (AIndex.ResolvedType.Kind = tyString))) then
    InternalError('indexed property write with a non-integer index was not ' +
      'lowered to its setter call', AStmt);
  if AProp.TypeDesc.Kind = tyRecord then
  begin
    { a record VALUE travels by its AAPCS64 shape: a large one by address,
      a one- or two-eightbyte one in integer registers (the setter's prologue
      copies it in by the same rule).  The value is read from the source's
      own storage, so it must be addressable; an HFA rides in float
      registers and stays an honest hole. }
    Shape := RecReturnShape(TRecordTypeDesc(AProp.TypeDesc));
    if (Shape < 0) or (Shape > 2) then
      InternalError('record-valued indexed property write was not lowered ' +
        'to its setter call', AStmt);
    Self.EmitExprToX0(AIndex);
    EmitPushX0();                          { index arg }
    EmitRecAddrToX0(AValue);
    EmitPushX0();                          { value address }
    if AStmt is TFieldAssignment then
      EmitPropRecvToX0(TFieldAssignment(AStmt))
    else
      EmitSubscriptPropRecvToX0(TStaticSubscriptAssign(AStmt));
    EmitPopTo('x9');                       { value address }
    EmitPopTo('x1');                       { index }
    case Shape of
      0: Self.Emit(#9'mov x2, x9');
      1: Self.Emit(#9'ldr x2, [x9]');
    else
      Self.Emit(#9'ldp x2, x3, [x9]');
    end;
    if AVSlot >= 0 then
    begin
      Self.Emit(#9'ldr x9, [x0]');
      Self.Emit(Format(#9'ldr x9, [x9, #%d]', [(AVSlot + 1) * 8]));
      Self.Emit(#9'blr x9');
    end
    else
      Self.Emit(Format(#9'bl %s', [PropAccessorSym(AOwner, AOwnerDesc,
        AProp.WriteMethod)]));
    Exit;
  end;
  { An OWNED managed STRING value (a concat / call-result transient) is
    passed BORROWED to the setter (which retains its own copy), so the
    caller must dispose the transient AFTER the call — the same +1 handover
    EmitCall applies to an owned-transient string argument.  A class-typed
    owned transient here is still an honest hole (untested; no self-host
    need).  RelStr flags the string-transient case; the parked value in a
    dedicated top-of-stack slot survives the setter bl/blr (only x0-x18 are
    clobbered) and is released by shape below. }
  RelStr := AProp.TypeDesc.IsString() and
            ArcBuiltinStrArgOwnsRef(AValue);
  if (AProp.TypeDesc.Kind = tyClass) and
     ArcExprOwnsRef(AValue) then
    InternalError('owned value into an indexed property was not lowered to ' +
      'its setter call', AStmt);
  { The borrowed case emits byte-identical code to before (index pushed,
    then value; pop x2=value, x1=index).  For an owned string transient the
    value pointer is captured in x19 (callee-saved, survives the setter
    bl/blr) so the SAME buffer that was passed can be released afterwards —
    the setter borrows the value, so the caller disposes the transient. }
  if RelStr then
    Self.Emit(#9'str x19, [sp, #-16]!');  { preserve x19 }
  Self.EmitExprToX0(AIndex);
  EmitPushX0();                          { index arg }
  Self.EmitExprToX0(AValue);
  if RelStr then
  begin
    Self.Emit(#9'mov x19, x0');          { capture the value transient }
    { rc=0 transients pin BEFORE the call — the setter's by-value param
      cycle would free an unpinned one mid-call
      (BUG-20260722-arm64-propsetter-pin-after-call). }
    Self.EmitOwnedStrTransientPin(AValue);
  end;
  EmitPushX0();                          { value arg }
  if AStmt is TFieldAssignment then
    EmitPropRecvToX0(TFieldAssignment(AStmt))
  else
    EmitSubscriptPropRecvToX0(TStaticSubscriptAssign(AStmt));
  EmitPopTo('x2');                       { value }
  EmitPopTo('x1');                       { index }
  if AVSlot >= 0 then
  begin
    Self.Emit(#9'ldr x9, [x0]');
    Self.Emit(Format(#9'ldr x9, [x9, #%d]',
      [(AVSlot + 1) * 8]));
    Self.Emit(#9'blr x9');
  end
  else
    Self.Emit(Format(#9'bl %s',
      [PropAccessorSym(AOwner, AOwnerDesc,
        AProp.WriteMethod)]));
  if RelStr then
  begin
    Self.Emit(#9'mov x0, x19');          { the value transient }
    EmitOwnedStrTransientRelease(AValue);
    Self.Emit(#9'ldr x19, [sp], #16');   { restore x19 }
  end;
end;

procedure TArm64Backend.EmitSubscriptPropRecvToX0(AStmt: TStaticSubscriptAssign);
begin
  { default-property receiver Obj[I] := V: a class variable holds the
    instance; a record variable's ADDRESS is its Self.  A Self field or a var
    parameter adds the usual indirection. }
  if AStmt.IsImplicitSelf then
  begin
    if AStmt.ImplicitFieldInfo = nil then
      InternalError('default-property write on this receiver was not ' +
        'lowered to its setter call', AStmt);
    EmitLoadSlot('x0', 'Self');
    if AStmt.ImplicitFieldInfo.TypeDesc.Kind = tyRecord then
    begin
      if AStmt.ImplicitFieldInfo.Offset <> 0 then
        EmitAddSubImm('add', 'x0', 'x0', AStmt.ImplicitFieldInfo.Offset);
    end
    else
      Self.Emit(Format(#9'ldr x0, [x0, #%d]',
        [AStmt.ImplicitFieldInfo.Offset]));
    Exit;
  end;
  if IsCaptured(AStmt.ArrayName) then
    InternalError('default-property write on a captured receiver was not ' +
      'lowered to its setter call', AStmt);
  if (AStmt.ResolvedArrayType <> nil) and
     (AStmt.ResolvedArrayType.Kind = tyRecord) then
  begin
    if AStmt.IsVarParam then
      EmitLoadSlot('x0', AStmt.ArrayName)
    else
      EmitRecordBaseAddr('x0', AStmt.ArrayName, False);
    Exit;
  end;
  EmitLoadSlot('x0', AStmt.ArrayName);
  if AStmt.IsVarParam then
    Self.Emit(#9'ldr x0, [x0]');
end;

procedure TArm64Backend.EmitFieldAssign(AStmt: TFieldAssignment);
var
  RelStr: Boolean;
  CVStore: TAssignment;
  CVElem: TStaticSubscriptAssign;
  SavedReady, SavedRecvStmt: TFieldAssignment;
  SavedRecvSlot, SavedRefIdx: string;
  SavedRef: TASTStmt;
  PreMark: Int;
begin
  RelStr := False;
  if AStmt.IsClassVarWrite then
    EmitDroppedRecv(AStmt.ObjExpr);
  if AStmt.IsClassVarWrite and AStmt.IsElemWrite then
  begin
    { TFoo.StaticVar[I] := V: an element write into the shared global array,
      through a borrowed subscript-write node }
    CVElem := TStaticSubscriptAssign.Create();
    try
      CVElem.Line := AStmt.Line;
      CVElem.Col := AStmt.Col;
      CVElem.ArrayName := AStmt.ClassVarEmitName;
      CVElem.IsGlobal := True;
      CVElem.ResolvedArrayType := AStmt.ClassVarLhsType;
      CVElem.IndexExpr := AStmt.PropIndexExpr;
      CVElem.ValueExpr := AStmt.Expr;
      EmitStaticElemAssign(CVElem);
    finally
      CVElem.IndexExpr := nil;      { owned by AStmt }
      CVElem.ValueExpr := nil;
      CVElem.Free();
    end;
    Exit;
  end;
  if AStmt.IsClassVarWrite then
  begin
    { TFoo.StaticVar := V: a store to the one shared global (ClassVarEmitName)
      -- delegated to the global assignment path through a borrowed node, so
      every type's ARC discipline applies (x86-64 parity) }
    CVStore := TAssignment.Create();
    try
      CVStore.Line := AStmt.Line;
      CVStore.Col := AStmt.Col;
      CVStore.Name := AStmt.ClassVarEmitName;
      CVStore.IsGlobal := True;
      CVStore.ResolvedLhsType := AStmt.ClassVarLhsType;
      CVStore.IsWeakLhs := AStmt.ClassVarIsWeak;
      CVStore.IsUnretainedLhs := AStmt.ClassVarIsUnretained;
      CVStore.Expr := AStmt.Expr;
      EmitAssignment(CVStore);
    finally
      CVStore.Expr := nil;          { owned by AStmt }
      CVStore.Free();
    end;
    Exit;
  end;
  if AStmt.PropWriteInfo <> nil then
  begin
    { method-backed property write: setter(self, value) — or
      setter(self, index, value) for the indexed form }
    if ((AStmt.ObjExpr <> nil) and ArcExprOwnsRef(AStmt.ObjExpr)) or
       (AStmt.IsImplicitSelf and (AStmt.ImplicitBaseInfo = nil)) then
      InternalError('property write on this receiver was not lowered to its ' +
        'setter call', AStmt);
    if AStmt.PropIndexExpr <> nil then
    begin
      if AStmt.IsElemWrite then
        InternalError('element write through a method-backed property (the ' +
          'front end routes it to the read field)', AStmt);
      EmitIndexedPropWrite(TPropertyInfo(AStmt.PropWriteInfo),
        AStmt.PropOwnerType, AStmt.PropOwnerDesc, AStmt.PropAccessorVSlot,
        AStmt.PropIndexExpr,
        AStmt.Expr, AStmt);
      Exit;
    end;
    if TPropertyInfo(AStmt.PropWriteInfo).IsStatic then
    begin
      { static setter: the value is the FIRST argument (no Self) }
      if TPropertyInfo(AStmt.PropWriteInfo).TypeDesc.IsFloat() then
        Self.EmitExprToD0As(AStmt.Expr,
          TPropertyInfo(AStmt.PropWriteInfo).TypeDesc.Kind = tySingle)
      else
        Self.EmitExprToX0(AStmt.Expr);
      Self.Emit(Format(#9'bl %s',
        [PropAccessorSym(AStmt.PropOwnerType, AStmt.PropOwnerDesc,
          TPropertyInfo(AStmt.PropWriteInfo).WriteMethod)]));
      Exit;
    end;
    if TPropertyInfo(AStmt.PropWriteInfo).TypeDesc.IsFloat() then
    begin
      Self.EmitExprToD0As(AStmt.Expr,
        TPropertyInfo(AStmt.PropWriteInfo).TypeDesc.Kind = tySingle);
      { a chained receiver is a full expression evaluation (it may call a
        getter), which can clobber d0 -- park the value across it }
      if AStmt.ObjExpr <> nil then
        Self.Emit(#9'str d0, [sp, #-16]!');
      EmitPropRecvToX0(AStmt);
      if AStmt.ObjExpr <> nil then
        Self.Emit(#9'ldr d0, [sp], #16');
    end
    else
    begin
      { An owned-transient STRING value is disposed after the setter borrows it
        (leg 36); a class-typed owned transient stays an honest hole. }
      RelStr := TPropertyInfo(AStmt.PropWriteInfo).TypeDesc.IsString() and
                ArcBuiltinStrArgOwnsRef(AStmt.Expr);
      if (TPropertyInfo(AStmt.PropWriteInfo).TypeDesc.Kind = tyClass) and
         ArcExprOwnsRef(AStmt.Expr) then
        InternalError('owned value into a property was not lowered to its ' +
          'setter call', AStmt);
      Self.EmitExprToX0(AStmt.Expr);
      if RelStr then
      begin
        Self.Emit(#9'str x0, [sp, #-16]!');  { park the transient — released after call }
        { rc=0 transients pin BEFORE the call
          (BUG-20260722-arm64-propsetter-pin-after-call). }
        Self.EmitOwnedStrTransientPin(AStmt.Expr);
      end;
      EmitPushX0();
      EmitPropRecvToX0(AStmt);
      EmitPopTo('x1');
    end;
    if AStmt.PropAccessorVSlot >= 0 then
    begin
      Self.Emit(#9'ldr x9, [x0]');
      Self.Emit(Format(#9'ldr x9, [x9, #%d]',
        [(AStmt.PropAccessorVSlot + 1) * 8]));
      Self.Emit(#9'blr x9');
    end
    else
      Self.Emit(Format(#9'bl %s',
        [PropAccessorSym(AStmt.PropOwnerType, AStmt.PropOwnerDesc,
          TPropertyInfo(AStmt.PropWriteInfo).WriteMethod)]));
    if RelStr then
    begin
      Self.Emit(#9'ldr x0, [sp], #16');      { the parked transient }
      EmitOwnedStrTransientRelease(AStmt.Expr);
    end;
    Exit;
  end;
  if (AStmt <> FFieldReadyStmt) and FieldRecvFirst(AStmt) then
  begin
    { left to right: the receiver, then the write with it at hand.  Saved and
      restored: the value may hold a field write of its own. }
    SavedReady := FFieldReadyStmt;
    SavedRecvStmt := FFieldRecvStmt;
    SavedRecvSlot := FFieldRecvSlot;
    PreMark := FPreNodes.Count;
    FFieldReadyStmt := AStmt;
    FFieldRecvStmt := nil;
    FFieldRecvSlot := '';
    EmitFieldRecvFirst(AStmt);
    EmitFieldAssign(AStmt);
    DropPreNodes(PreMark);
    FFieldReadyStmt := SavedReady;
    FFieldRecvStmt := SavedRecvStmt;
    FFieldRecvSlot := SavedRecvSlot;
    Exit;
  end;
  { the object in a variable: the store below evaluates the value first, but
    for the kinds it hands to the stacked store }
  if FieldAddrAfterValue(AStmt) or
     (FieldRecvMayMove(AStmt) and
      not (IsIntFam(AStmt.FieldInfo.TypeDesc) or
           AStmt.FieldInfo.TypeDesc.IsString() or
           (AStmt.FieldInfo.TypeDesc.Kind in [tyClass, tyRecord, tySingle,
              tyDouble, tyPointer, tyPChar]))) then
  begin
    { stored like an array element, at the field's own address, which is
      formed (and its indexes checked) before the value and again after }
    { (only where there is an index to check: without one the address waits
      for the value, which may make the object it leads through) }
    if PlaceHasIndex(AStmt.ObjExpr) then
      EmitFieldAssignSlotAddrToX0(AStmt);
    EmitPushX0();
    SavedRef := FElemRefresh;
    SavedRefIdx := FElemRefreshIdx;
    FElemRefresh := AStmt;
    FElemRefreshIdx := '';
    if (AStmt.FieldInfo.TypeDesc.Kind = tyInterface) and
       (AStmt.FieldInfo.IsWeak or AStmt.FieldInfo.IsUnretained) then
      EmitIntfStoreStacked(0, AStmt.Expr, AStmt.FieldInfo.TypeDesc,
        AStmt.FieldInfo.IsWeak, AStmt.FieldInfo.IsUnretained)
    else if AStmt.FieldInfo.IsWeak or AStmt.FieldInfo.IsUnretained then
    begin
      FElemRefresh := nil;
      Self.EmitExprToX0(AStmt.Expr);
      EmitPushX0();                   { [addr][value] }
      if ArcExprOwnsRef(AStmt.Expr) then
        ArmRngFailRelease(AStmt.FieldInfo.TypeDesc, 0, False);
      EmitRefreshParkedElemAddr(AStmt, '', 0, 16);
      Self.Emit(#9'ldr x9, [sp, #16]');
      EmitNonOwningStoreAt(AStmt.FieldInfo, 'x9', 0);
      EmitPopTo('x0');
      if ArcExprOwnsRef(AStmt.Expr) then
        EmitCallSym('_ClassRelease');
      Self.Emit(#9'add sp, sp, #16'); { drop the address }
    end
    else
      EmitElemStoreStacked(AStmt.FieldInfo.TypeDesc, AStmt.Expr, AStmt);
    FElemRefresh := SavedRef;
    FElemRefreshIdx := SavedRefIdx;
    Exit;
  end;
  if (AStmt.ObjExpr <> nil) and not AStmt.IsElemWrite then
  begin
    { chained base: A.B.C := v — the base expression yields the instance.
      An OWNED transient base (a call result, +1) is released at the end of
      the statement.  An element write (A.B.Arr[i] := v)
      is routed to EmitFieldElemAssign instead — the field-store machinery
      here would drop the index and write the value over the array slot. }
    if AStmt.FieldInfo = nil then
      InternalError('chained field assignment with no field (a property ' +
        'write is routed above)', AStmt);
    if (AStmt.ObjExpr.ResolvedType <> nil) and
       (AStmt.ObjExpr.ResolvedType.Kind = tyRecord) then
    begin
      { a RECORD base -- P^.Rec.Field := v, A.Rec.Field := v: the store goes
        through the record's ADDRESS (EmitRecAddrToX0), not its value; a
        record cannot be loaded into one register at all }
      EmitRecAddrToX0(AStmt.ObjExpr);
      EmitPushX0();
      EmitInstanceFieldStoreStacked(AStmt.FieldInfo, AStmt.Expr);
      Exit;
    end;
    if AStmt = FFieldRecvStmt then
      EmitLoadSlot('x0', FFieldRecvSlot)
    else
    begin
      Self.EmitExprToX0(AStmt.ObjExpr);
      if ArcExprOwnsRef(AStmt.ObjExpr) then
        DeferNativeClassRelease();
    end;
    EmitPushX0();
    EmitInstanceFieldStoreStacked(AStmt.FieldInfo, AStmt.Expr);
    Exit;
  end;
  if AStmt.IsElemWrite then
  begin
    EmitFieldElemAssign(AStmt);
    Exit;
  end;
  if AStmt.PropIndexExpr <> nil then
    { a subscripted field write is an element write (IsElemWrite) or a
      property write (PropWriteInfo), both routed above; the front end
      rejects any other }
    InternalError('subscripted field write that is neither an element nor '
      + 'a property write', AStmt);
  if AStmt.FieldInfo = nil then
    InternalError('field assignment with no field (a property write is ' +
      'routed above; the front end resolves the rest)', AStmt);
  if AStmt.IsImplicitSelf then
  begin
    { A nested path (Self.FIntermediate.SubField := V) resolves FieldInfo to
      SubField, whose Offset is relative to the intermediate — pass
      ImplicitBaseInfo so EmitInstBase folds it into the base (add for an
      embedded record, deref for a class reference). }
    EmitInstanceFieldStore(AStmt.FieldInfo, AStmt.Expr, 'Self', False,
      AStmt.ImplicitBaseInfo);
    Exit;
  end;
  if AStmt.IsClassAccess then
  begin
    { Obj.Field := value — the instance pointer lives in Obj's slot (a captured
      var-param class base needs the extra deref, threaded via IsVarParam) }
    EmitInstanceFieldStore(AStmt.FieldInfo, AStmt.Expr, AStmt.RecordName,
      AStmt.IsVarParam);
    Exit;
  end;
  if AStmt.FieldInfo.TypeDesc.Kind = tyRecord then
  begin
    { Rec.Field := <record> — memcpy from the source's address (a record
      lvalue) or from a scratch (a record-returning call). }
    if (not IsRecordCallArg(AStmt.Expr)) and
       (not RecretManagedClean(TRecordTypeDesc(AStmt.FieldInfo.TypeDesc))) then
    begin
      { managed record LVALUE source (leg 25): retain the source's managed
        fields, release the dest FIELD's old ones, then memcpy — the same
        discipline as EmitInstanceFieldStore's managed tyRecord arm, but the
        dest is a record-field address (RecordName slot + field offset).
        Source and dest live in callee-saved x19/x22 across the ARC walks and
        the memcpy.  Retain-before-release keeps a self-assign exact. }
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      EmitRecAddrToX0(AStmt.Expr);
      Self.Emit(#9'mov x19, x0');                   { x19 = source addr }
      EmitRecordBaseAddr('x22', AStmt.RecordName, AStmt.IsVarParam);
      if AStmt.FieldInfo.Offset <> 0 then
        EmitAddSubImm('add', 'x22', 'x22', AStmt.FieldInfo.Offset);  { dest field }
      Self.EmitRecordFieldRetains(
        TRecordTypeDesc(AStmt.FieldInfo.TypeDesc), 'x19');
      { copy site: no-zero release (BUG-20260720-managed-record-self-assign) }
      Self.EmitAggCopyReleaseOld(TRecordTypeDesc(AStmt.FieldInfo.TypeDesc));
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Exit;
    end;
    if IsRecordCallArg(AStmt.Expr) then
      EmitRecCallToRret(AStmt.Expr)   { x0 = the scratch; +1 refs transfer }
    else
      EmitRecAddrToX0(AStmt.Expr);    { x0 = source record address (clean) }
    EmitPushX0();                     { [srcaddr] }
    { the destination field's OLD managed refs are released once a
      call-source has transferred its +1 refs in; the addresses live in
      callee-saved x19 / x22 across the walk }
    if IsRecordCallArg(AStmt.Expr) and
       not RecretManagedClean(TRecordTypeDesc(AStmt.FieldInfo.TypeDesc)) then
    begin
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      EmitRecordBaseAddr('x22', AStmt.RecordName, AStmt.IsVarParam);
      if AStmt.FieldInfo.Offset <> 0 then
        EmitAddSubImm('add', 'x22', 'x22', AStmt.FieldInfo.Offset);
      Self.Emit(#9'ldr x19, [sp, #16]');            { x19 = source }
      Self.EmitAggCopyReleaseOld(AStmt.FieldInfo.TypeDesc);
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Self.Emit(#9'add sp, sp, #16');               { drop [srcaddr] }
      Exit;
    end;
    EmitRecordBaseAddr('x0', AStmt.RecordName, AStmt.IsVarParam);
    if AStmt.FieldInfo.Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0', AStmt.FieldInfo.Offset);
    EmitPopTo('x1');                  { source address }
    EmitIntLiteral('x2', AStmt.FieldInfo.TypeDesc.RawSize());
    EmitCallSym('memcpy');
    Exit;
  end;
  { tyPointer/tyPChar are unmanaged 8-byte words, so the plain store path
    below handles them exactly like an Int64 (RawSize picks `str x0`).
    tyProcedural is deliberately NOT here: a method-pointer/closure is a
    16-byte fat value and would need a two-word store. }
  if not (IsIntFam(AStmt.FieldInfo.TypeDesc) or
          (AStmt.FieldInfo.TypeDesc.Kind in [tyDouble, tySingle,
                                             tyClass, tyPointer,
                                             tyPChar]) or
          AStmt.FieldInfo.TypeDesc.IsString()) then
  begin
    { the remaining kinds -- a closure / method pointer (a two-word store),
      a plain procedural pointer, a dyn array, a metaclass, a small set -- go
      through the stacked instance-field store with the record's ADDRESS as
      the base, which applies each kind's width and ARC discipline }
    EmitRecordBaseAddr('x0', AStmt.RecordName, AStmt.IsVarParam);
    EmitPushX0();
    EmitInstanceFieldStoreStacked(AStmt.FieldInfo, AStmt.Expr);
    Exit;
  end;
  if AStmt.FieldInfo.TypeDesc.Kind = tySingle then
  begin
    Self.EmitExprToS0(AStmt.Expr);
    EmitRecordBaseAddr('x9', AStmt.RecordName, AStmt.IsVarParam);
    Self.Emit(Format(#9'str s0, [x9, #%d]', [AStmt.FieldInfo.Offset]));
    Exit;
  end;
  if (AStmt.FieldInfo.TypeDesc.Kind = tyClass) and
     (AStmt.FieldInfo.IsWeak or AStmt.FieldInfo.IsUnretained) then
  begin
    { a NON-OWNING record field takes no reference and drops none, as a
      non-owning instance field does (EmitInstanceFieldStore); an owned +1
      value has no other owner and is released once stored.  The strong
      store below used to run here, so a [Weak] field kept its target
      alive. }
    Self.EmitExprToX0(AStmt.Expr);
    EmitPushX0();
    EmitRecordBaseAddr('x9', AStmt.RecordName, AStmt.IsVarParam);
    EmitNonOwningFieldStore(AStmt.FieldInfo, 'x9');
    EmitPopTo('x0');
    if ArcExprOwnsRef(AStmt.Expr) then
      EmitCallSym('_ClassRelease');
    Exit;
  end;
  if AStmt.FieldInfo.TypeDesc.IsString() or
     (AStmt.FieldInfo.TypeDesc.Kind = tyClass) then
  begin
    { managed field store: retain the value unless the expression owns a
      +1 already, release the field's old value, then store.  The slot
      address is re-derived after the release call (it clobbers x9). }
    Self.EmitExprToX0(AStmt.Expr);
    if (AStmt.FieldInfo.TypeDesc.IsString() and
        not ArcExprOwnsRef(AStmt.Expr)) or
       ((AStmt.FieldInfo.TypeDesc.Kind = tyClass) and
        not ArcExprOwnsRef(AStmt.Expr)) then
    begin
      EmitPushX0();
      if AStmt.FieldInfo.TypeDesc.IsString() then
        EmitCallSym('_StringAddRef')
      else
        EmitCallSym('_ClassAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();
    EmitRecordBaseAddr('x9', AStmt.RecordName, AStmt.IsVarParam);
    if AStmt.FieldInfo.TypeDesc.IsString() then
      EmitArcSwapAt('x9', '_StringRelease', AStmt.FieldInfo.Offset)
    else
      EmitArcSwapAt('x9', '_ClassRelease', AStmt.FieldInfo.Offset);
    Exit;
  end;
  if AStmt.FieldInfo.TypeDesc.Kind = tyDouble then
  begin
    Self.EmitExprToD0OrConvert(AStmt.Expr);
    Self.Emit(#9'fmov x0, d0');
  end
  else
    Self.EmitExprToX0(AStmt.Expr);
  EmitPushX0();
  EmitRecordBaseAddr('x9', AStmt.RecordName, AStmt.IsVarParam);
  EmitPopTo('x0');
  case AStmt.FieldInfo.TypeDesc.RawSize() of
    1: Self.Emit(Format(#9'strb w0, [x9, #%d]', [AStmt.FieldInfo.Offset]));
    2: Self.Emit(Format(#9'strh w0, [x9, #%d]', [AStmt.FieldInfo.Offset]));
    4: Self.Emit(Format(#9'str w0, [x9, #%d]', [AStmt.FieldInfo.Offset]));
  else
    Self.Emit(Format(#9'str x0, [x9, #%d]', [AStmt.FieldInfo.Offset]));
  end;
end;

procedure TArm64Backend.EmitFieldRecvFirst(AStmt: TFieldAssignment);
begin
  if (AStmt.ObjExpr.ResolvedType = nil) or
     (AStmt.ObjExpr.ResolvedType.Kind <> tyClass) or
     not ExprMayCall(AStmt.ObjExpr) then
  begin
    Self.PreEvalVarParts(AStmt.ObjExpr, True);
    { an element of an array field: the receiver is checked ahead of the
      element's index and the value }
    if AStmt.PropIndexExpr <> nil then
      Self.CheckPlace(AStmt.ObjExpr);
    Exit;
  end;
  Self.EmitExprToX0(AStmt.ObjExpr);
  { an owned receiver's release is deferred; the value or the index could
    drop the last other reference to a borrowed one }
  if ArcExprOwnsRef(AStmt.ObjExpr) then
    DeferNativeClassRelease()
  else if ExprMayCall(AStmt.Expr) or ExprMayCall(AStmt.PropIndexExpr) then
    EmitHoldRecv();
  FFieldRecvSlot := '__frecv.n' + IntToStr(FJArgN);
  FJArgN := FJArgN + 1;
  if not FFrame.ContainsKey(FFieldRecvSlot) then
    AddLocal(FFieldRecvSlot, 8);
  EmitStoreSlot('x0', FFieldRecvSlot);
  FFieldRecvStmt := AStmt;
end;

procedure TArm64Backend.EmitFieldElemAssign(AStmt: TFieldAssignment);
var
  SavedStmt: TFieldAssignment;
  SavedSlot: string;
begin
  { A dynamic-array field's index is evaluated once and checked BEFORE the
    value, so Rec.Arr[I] := F() with I out of range raises without calling
    F, as every other element write does.  The body still computes the
    element address after the value (which may resize the array) and
    checks again there; it reloads the parked index instead of evaluating
    it a second time.  Saved and restored: a value expression may emit a
    field write of its own. }
  SavedStmt := FFieldIdxStmt;
  SavedSlot := FFieldIdxSlot;
  FFieldIdxStmt := nil;
  FFieldIdxSlot := '';
  if (AStmt.FieldInfo <> nil) and (AStmt.FieldInfo.TypeDesc <> nil) and
     (AStmt.FieldInfo.TypeDesc.Kind = tyDynArray) and
     (AStmt.PropIndexExpr <> nil) then
  begin
    FFieldIdxSlot := '__fidx.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    if not FFrame.ContainsKey(FFieldIdxSlot) then
      AddLocal(FFieldIdxSlot, 8);
    Self.EmitExprToX0(AStmt.PropIndexExpr);
    EmitPushX0();                                { [index] }
    EmitFieldAssignSlotAddrToX0(AStmt);
    Self.Emit(#9'ldr x0, [x0]');                 { the data pointer }
    EmitPopTo('x1');
    EmitDynIndexCheck('x0', 'x1');
    EmitStoreSlot('x1', FFieldIdxSlot);
    FFieldIdxStmt := AStmt;
  end
  else if (AStmt.FieldInfo <> nil) and (AStmt.FieldInfo.TypeDesc <> nil) and
     (AStmt.FieldInfo.TypeDesc.Kind = tyStaticArray) and
     (AStmt.PropIndexExpr <> nil) then
  begin
    { a static-array field: its index is evaluated before the value too
      (left to right), and parked for EmitFieldElemAddrToX0 }
    FFieldIdxSlot := '__fidx.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    if not FFrame.ContainsKey(FFieldIdxSlot) then
      AddLocal(FFieldIdxSlot, 8);
    Self.EmitExprToX0(AStmt.PropIndexExpr);
    EmitStoreSlot('x0', FFieldIdxSlot);
    FFieldIdxStmt := AStmt;
  end;
  EmitFieldElemAssignBody(AStmt);
  FFieldIdxStmt := SavedStmt;
  FFieldIdxSlot := SavedSlot;
end;

procedure TArm64Backend.EmitFieldElemAssignBody(AStmt: TFieldAssignment);
var
  Elem: TTypeDesc;
  IsDyn: Boolean;
  Low: Int;
begin
  { Rec.Field[Index] := value.  Handled leaf base shapes: a plain
    local/global record, a by-value record param, and (leg 28) a TRUE var/out
    record param — EmitFieldElemAddrToX0 computes the base address through
    EmitRecordBaseAddr, so the var/out slot is derefed to the caller's record
    while a by-value/local/global slot is addressed inline.  Element container:
    dyn-array (field slot holds the data pointer — deref) or static array (the
    field storage IS the array).
    A chained object base (A.B.Arr[i]), an implicit-Self field and a
    var-param class receiver are all handled below (probed on both ISAs,
    2026-10-22). }
  if AStmt.IsImplicitSelf and (AStmt.ObjExpr <> nil) then
    InternalError('array-field element write with both implicit Self and ' +
      'an object base', AStmt);
  if AStmt.FieldInfo = nil then
    InternalError('array-field element write with no field (the front end ' +
      'resolves the field)', AStmt);
  if AStmt.FieldInfo.TypeDesc.IsString() then
  begin
    { R.S[I] := B on a string field: copy-on-write in the field's own slot,
      as EmitStaticElemAssign does for a string variable -- x19 holds the
      slot's address across _StringUnique, which may replace the string }
    { left to right: the receiver (parked above when it may run code),
      the index, the byte; the field slot is located last }
    Self.EmitExprToX0(AStmt.PropIndexExpr);
    EmitPushX0();                                  { [index] }
    EmitByteRhsToX0(AStmt.Expr);
    EmitPushX0();                                  { [index][byte] }
    Self.Emit(#9'str x19, [sp, #-16]!');
    EmitFieldAssignSlotAddrToX0(AStmt);
    Self.Emit(#9'mov x19, x0');                    { x19 = &field slot }
    Self.Emit(#9'ldr x0, [x19]');
    EmitCallSym('_StringUnique');
    Self.Emit(#9'str x0, [x19]');
    Self.Emit(#9'mov x9, x0');
    Self.Emit(#9'ldr x19, [sp], #16');
    EmitPopTo('x0');                               { byte }
    EmitPopTo('x1');                               { index }
    EmitDynIndexCheck('x9', 'x1');                 { ADR-0145 }
    Self.Emit(#9'add x9, x9, x1');
    Self.Emit(#9'strb w0, [x9]');
    Exit;
  end;
  if AStmt.FieldInfo.TypeDesc.Kind = tyDynArray then
    Elem := TDynArrayTypeDesc(AStmt.FieldInfo.TypeDesc).ElementType
  else if AStmt.FieldInfo.TypeDesc.Kind = tyStaticArray then
    Elem := TStaticArrayTypeDesc(AStmt.FieldInfo.TypeDesc).ElementType
  else
    { the front end rejects a subscript write on a non-array field }
    InternalError('field element write on a non-array field', AStmt);
  IsDyn := AStmt.FieldInfo.TypeDesc.Kind = tyDynArray;
  Low := 0;
  if not IsDyn then
    Low := TStaticArrayTypeDesc(AStmt.FieldInfo.TypeDesc).LowBound;

  { Evaluate the VALUE FIRST (and complete its AddRef), THEN compute the
    element address — a value expression that reassigns/grows the SAME
    dyn-array field (R.Arr[i] := F() where F does SetLength(R.Arr,...)) would
    otherwise leave a stale/freed data pointer.  Matches the x86-64 order. }
  if IsMethodPtrType(Elem) then
  begin
    { a method pointer / closure element of an array field: the 16-byte
      pair first (value-first rule), then the fresh element address }
    EmitFatPairToX0X1(AStmt.Expr, Elem);
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');      { [pair] }
    FFieldArmSet := True; FFieldArmElem := Elem; FFieldArmRec := False;
    EmitFieldElemAddrToX0(AStmt, Elem, IsDyn, Low);
    EmitPushX0();                                 { [pair][elemaddr] }
    EmitPopTo('x9');
    if ArcTypeIsRefClosure(Elem) then
    begin
      { the old Env is released once the new pair is in
        (BUG-20261217-arc-store-releases-before-store) }
      EmitPairSwapAt('x9', 0, 8);
      Exit;
    end;
    Self.Emit(#9'ldp x0, x1, [sp], #16');
    Self.Emit(#9'stp x0, x1, [x9]');
    Exit;
  end;
  if Elem.IsString() or (Elem.Kind in [tyClass, tyDynArray]) then
  begin
    { a dyn-array element (a ragged array field) is a ref-counted pointer
      too: the same retain-new / release-old store }
    Self.EmitExprToX0(AStmt.Expr);
    if not ArcExprOwnsRef(AStmt.Expr) then
    begin
      EmitPushX0();
      if Elem.IsString() then
        EmitCallSym('_StringAddRef')
      else if Elem.Kind = tyDynArray then
        EmitCallSym('_DynArrayAddRef')
      else
        EmitCallSym('_ClassAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();                              { [val] }
    FFieldArmSet := True; FFieldArmElem := Elem; FFieldArmRec := False;
    EmitFieldElemAddrToX0(AStmt, Elem, IsDyn, Low);  { x0 = &element (fresh) }
    Self.Emit(#9'mov x9, x0');
    if Elem.IsString() then
      EmitArcSwapAt('x9', '_StringRelease')
    else if Elem.Kind = tyDynArray then
      EmitArcSwapAt('x9', '_DynArrayRelease')
    else
      EmitArcSwapAt('x9', '_ClassRelease');
    Exit;
  end;
  if Elem.Kind in [tyDouble, tySingle] then
  begin
    Self.EmitExprToD0As(AStmt.Expr, Elem.Kind = tySingle);
    Self.Emit(#9'str d0, [sp, #-16]!');        { park the value }
    EmitFieldElemAddrToX0(AStmt, Elem, IsDyn, Low);
    Self.Emit(#9'ldr d0, [sp], #16');          { restore value }
    if Elem.Kind = tySingle then
    begin
      Self.Emit(#9'fcvt s0, d0');
      Self.Emit(#9'str s0, [x0]');
    end
    else
      Self.Emit(#9'str d0, [x0]');
    Exit;
  end;
  if Elem.Kind = tyRecord then
  begin
    { record element store: memcpy from the source record's address, with the
      retain-source-then-release-dest discipline for MANAGED records (a plain
      memcpy for clean ones).  Mirrors the local-array record-element store
      (EmitStaticElemAssign) and the field-store leg.  A record-returning CALL
      source has no lvalue — materialise it into a scratch (its +1 field refs
      transfer, so release the dest's old refs, no source retain).  Element
      address is computed AFTER the source per the value-first rule above. }
    if IsRecordCallArg(AStmt.Expr) then
    begin
      { Materialise the CALL into its scratch FIRST (a stable frame slot), THEN
        compute the element address fresh — a call that reallocates the SAME
        dyn-array field (Box.Recs[i] := F() where F does SetLength(Box.Recs,…))
        must not leave a stale element pointer into the freed old block.
        Mirrors the x86-64 field path's value-first ordering. }
      EmitRecCallToRret(AStmt.Expr);   { x0 = the result's scratch; +1 transfers }
      EmitPushX0();                                    { [result] }
      FFieldArmSet := True; FFieldArmElem := Elem; FFieldArmRec := True;
      EmitFieldElemAddrToX0(AStmt, Elem, IsDyn, Low);  { x0 = &element (fresh) }
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      Self.Emit(#9'mov x22, x0');                      { x22 = element addr }
      Self.Emit(#9'ldr x19, [sp, #16]');               { x19 = the result }
      if not RecretManagedClean(TRecordTypeDesc(Elem)) then
        Self.EmitAggCopyReleaseOld(Elem)
      else
      begin
        Self.Emit(#9'mov x0, x22');
        Self.Emit(#9'mov x1, x19');
        EmitIntLiteral('x2', Elem.RawSize());
        EmitCallSym('memcpy');
      end;
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Self.Emit(#9'add sp, sp, #16');                  { drop [result] }
      Exit;
    end;
    EmitRecAddrToX0(AStmt.Expr);       { x0 = source record address }
    EmitPushX0();                                      { park [srcaddr] }
    EmitFieldElemAddrToX0(AStmt, Elem, IsDyn, Low);    { x0 = &element (fresh) }
    Self.Emit(#9'stp x19, x22, [sp, #-16]!');
    Self.Emit(#9'mov x22, x0');                        { x22 = dest element }
    Self.Emit(#9'ldr x19, [sp, #16]');                 { x19 = source addr }
    if not RecretManagedClean(TRecordTypeDesc(Elem)) then
    begin
      Self.EmitRecordFieldRetains(TRecordTypeDesc(Elem), 'x19');
      { copy site: the source is retained first, so a self-copy stays exact
        (BUG-20260720-managed-record-self-assign) }
      Self.EmitAggCopyReleaseOld(Elem);
    end
    else
    begin
      Self.Emit(#9'mov x0, x22');
      Self.Emit(#9'mov x1, x19');
      EmitIntLiteral('x2', Elem.RawSize());
      EmitCallSym('memcpy');
    end;
    Self.Emit(#9'ldp x19, x22, [sp], #16');
    Self.Emit(#9'add sp, sp, #16');                    { drop srcaddr }
    Exit;
  end;
  if Elem.Kind = tyInterface then
  begin
    { an interface element: value first (retained unless owned), then the
      fresh element address, then release the old obj and store both halves }
    if not EmitIntfPairToX0X1(AStmt.Expr, Elem) then
    begin
      Self.Emit(#9'stp x0, x1, [sp, #-16]!');
      EmitCallSym('_ClassAddRef');
      Self.Emit(#9'ldp x0, x1, [sp], #16');
    end;
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');          { [pair] }
    FFieldArmSet := True; FFieldArmElem := Elem; FFieldArmRec := False;
    EmitFieldElemAddrToX0(AStmt, Elem, IsDyn, Low);
    Self.Emit(#9'mov x9, x0');
    EmitPairSwapAt('x9', 0, 0);
    Exit;
  end;
  if IsJumboSetType(Elem) then
  begin
    { a jumbo-set element: the value is a bitmap ADDRESS; copy it into the
      fresh element }
    Self.EmitExprToX0(AStmt.Expr);
    EmitPushX0();                                     { [src] }
    EmitFieldElemAddrToX0(AStmt, Elem, IsDyn, Low);
    EmitPopTo('x1');
    EmitIntLiteral('x2', Elem.RawSize());
    EmitCallSym('memcpy');
    Exit;
  end;
  if Elem.Kind = tyStaticArray then
  begin
    { an element that is itself a static array (Box.Rows[I] := Row): copy its
      bytes from the source's address, value first as above.  A managed
      element retains the source and releases the old one, with no zeroing
      so a self-assign is exact -- as EmitElemStoreStacked does for a plain
      array; a call result's scratch keeps its own +1, dropped at the
      statement end. }
    EmitRecAddrToX0(AStmt.Expr);                       { x0 = source address }
    EmitPushX0();                                      { park [srcaddr] }
    EmitFieldElemAddrToX0(AStmt, Elem, IsDyn, Low);    { x0 = &element (fresh) }
    Self.Emit(#9'stp x19, x22, [sp, #-16]!');
    Self.Emit(#9'mov x22, x0');                        { x22 = dest element }
    Self.Emit(#9'ldr x19, [sp, #16]');                 { x19 = source addr }
    if AggHasManaged(Elem) then
    begin
      Self.EmitManagedAddRefAt(Elem, 'x19');
      Self.EmitAggCopyReleaseOld(Elem);
    end
    else
    begin
      Self.Emit(#9'mov x0, x22');
      Self.Emit(#9'mov x1, x19');
      EmitIntLiteral('x2', Elem.RawSize());
      EmitCallSym('memcpy');
    end;
    Self.Emit(#9'ldp x19, x22, [sp], #16');
    Self.Emit(#9'add sp, sp, #16');                    { drop srcaddr }
    Exit;
  end;
  if not IsIntFam(Elem) and (Elem.Kind <> tyPointer) and
     (Elem.Kind <> tyPChar) and not IsSmallSetType(Elem) and
     not IsPlainWordRef(Elem) then
    InternalError('field array element of an unhandled type', AStmt);
  { integer-family element (or a one-word metaclass / plain procedural
    reference): value first, then address, then store by width }
  Self.EmitExprToX0(AStmt.Expr);
  EmitPushX0();                                { [val] }
  EmitFieldElemAddrToX0(AStmt, Elem, IsDyn, Low);
  Self.Emit(#9'mov x9, x0');                   { x9 = elem address }
  EmitPopTo('x0');                             { value }
  case Elem.RawSize() of
    1: Self.Emit(#9'strb w0, [x9]');
    2: Self.Emit(#9'strh w0, [x9]');
    4: Self.Emit(#9'str w0, [x9]');
  else
    Self.Emit(#9'str x0, [x9]');
  end;
end;

procedure TArm64Backend.EmitFieldElemAddrToX0(AStmt: TFieldAssignment;
  AElem: TTypeDesc; AIsDyn: Boolean; ALow: Int);
var
  ArmSet, ArmRec: Boolean;
  ArmElem: TTypeDesc;
begin
  { the caller's release arming, taken and cleared before anything below
    can emit a check of its own }
  ArmSet := FFieldArmSet;
  ArmRec := FFieldArmRec;
  ArmElem := FFieldArmElem;
  FFieldArmSet := False;
  { the caller's owned value, parked at [sp], is released by any check
    from here to the store: the receiver's (located after the value) and
    this element's own (the value may have shrunk the array) }
  if ArmSet then
    ArmRngFailReleaseSticky(ArmElem, 0, ArmRec);
  { x0 := address of Rec.Field[Index].  Evaluated AFTER the value expression
    (its caller parks the value), so a value that reallocates the dyn-array
    field cannot leave a stale data pointer.  Index → scaled offset, parked;
    field data pointer (deref for dyn-array) + scaled index.  A dynamic-array
    field's index was evaluated and checked before the value
    (EmitFieldElemAssign): reload it rather than evaluate it twice. }
  if (FFieldIdxStmt = AStmt) and (FFieldIdxSlot <> '') then
    EmitLoadSlot('x0', FFieldIdxSlot)
  else
    Self.EmitExprToX0(AStmt.PropIndexExpr);
  if ALow > 0 then
    EmitAddSubImm('sub', 'x0', 'x0', ALow)
  else if ALow < 0 then
    EmitAddSubImm('add', 'x0', 'x0', -ALow);   { subtracting a negative low }
  EmitPushX0();                                { [index] }
  EmitFieldAssignSlotAddrToX0(AStmt);
  if AIsDyn then
    Self.Emit(#9'ldr x0, [x0]');               { dyn-array: slot holds data ptr }
  EmitPopTo('x1');                             { index }
  if AIsDyn then
  begin
    { the caller's owned value, parked at [sp], is released if this check
      raises (the value may have shrunk the array) }
    EmitDynIndexCheck('x0', 'x1');
  end;
  DisarmRngFailRelease();
  EmitIntLiteral('x2', AElem.RawSize());
  Self.Emit(#9'mul x1, x1, x2');
  Self.Emit(#9'add x0, x0, x1');               { x0 = element address }
end;

procedure TArm64Backend.EmitFieldAssignSlotAddrToX0(AStmt: TFieldAssignment);
begin
  if (AStmt.ObjExpr <> nil) and (AStmt = FFieldRecvStmt) and
     (FFieldRecvSlot <> '') then
    { the receiver evaluated up front (left to right) }
    EmitLoadSlot('x0', FFieldRecvSlot)
  else if AStmt.ObjExpr <> nil then
  begin
    { a chained base (A.B.Arr[I], P^.Arr[I], R.Items[J].Arr[I]): a class-typed
      base yields the instance pointer, a record-typed one its address }
    if (AStmt.ObjExpr.ResolvedType <> nil) and
       (AStmt.ObjExpr.ResolvedType.Kind = tyClass) then
    begin
      Self.EmitExprToX0(AStmt.ObjExpr);
      { an owned receiver (MakeObj().Arr[I] := V) outlives the store: its
        release is deferred to the statement end }
      if ArcExprOwnsRef(AStmt.ObjExpr) then
        DeferNativeClassRelease();
    end
    else
      EmitRecAddrToX0(AStmt.ObjExpr);
  end
  else if AStmt.IsImplicitSelf then
  begin
    { a field of Self's intermediate (FInner.Arr[I] inside a method): step
      from Self across it -- deref a class field, advance past a record }
    EmitLoadSlot('x0', 'Self');
    EmitImplicitBaseStep('x0', AStmt.ImplicitBaseInfo);
  end
  else if AStmt.IsClassAccess then
  begin
    { class inst: slot holds pointer (captured -> through '_cap.') }
    if not EmitCapturedBase('x0', AStmt.RecordName, True,
      AStmt.IsVarParam) then
    begin
      EmitLoadSlot('x0', AStmt.RecordName);
      if AStmt.IsVarParam then
        Self.Emit(#9'ldr x0, [x0]');           { var param: slot holds &inst }
    end;
  end
  else
    { record base: a TRUE var/out param derefs the slot to the caller's record;
      a by-value/local/global record addresses the slot inline (leg 28). }
    EmitRecordBaseAddr('x0', AStmt.RecordName, AStmt.IsVarParam);
  if AStmt.FieldInfo.Offset <> 0 then
    EmitAddSubImm('add', 'x0', 'x0', AStmt.FieldInfo.Offset);
end;

{ ---- expressions --------------------------------------------------------- }

procedure TArm64Backend.EmitAddSubImm(const AOp, ADst, ASrc: string;
  AImm: Int);
begin
  { add/sub immediates encode 12 bits; larger deltas (big frames — a
    4 KiB local buffer) materialise through x16 (IP0, the linker
    scratch — never live across our sequences) }
  if AImm <= 4095 then
    Self.Emit(Format(#9'%s %s, %s, #%d', [AOp, ADst, ASrc, AImm]))
  else
  begin
    EmitIntLiteral('x16', AImm);
    Self.Emit(Format(#9'%s %s, %s, x16', [AOp, ADst, ASrc]));
  end;
end;

{ Every instruction passes through here, so this is where an offset that does
  not fit is split: a field may be at any offset of a large class or record,
  and no emitter has to know the limits of the instruction it picks. }
procedure TArm64Backend.Emit(const ALine: string);
begin
  if not Self.EmitFarOffset(ALine) then
    inherited Emit(ALine);
end;

function TArm64Backend.EmitFarOffset(const ALine: string): Boolean;
var
  I, First, Digits, Value, Scale, Upper, Lower: Int;
  Memory: Boolean;
  Op, Reg, Base: string;
begin
  Result := False;
  { '<tab>op reg, [base, #n]' or '<tab>op reg, base, #n' with n of three
    digits or more: nearly every line fails here }
  I := Length(ALine) - 1;
  if (I < 10) or (ALine[0] <> 9) then
    Exit;
  Memory := ALine[I] = Ord(']');
  if Memory then
    Dec(I);
  Digits := 0;
  while (I > 0) and (ALine[I] >= Ord('0')) and (ALine[I] <= Ord('9')) do
  begin
    Inc(Digits);
    Dec(I);
  end;
  if (Digits < 3) or (I < 8) or (ALine[I] <> Ord('#')) or
    (ALine[I - 1] <> Ord(' ')) or (ALine[I - 2] <> Ord(',')) then
    Exit;
  Value := StrToInt(Copy(ALine, I + 1, Digits));
  First := Pos(' ', ALine);
  Op := Copy(ALine, 1, First - 1);
  Reg := Copy(ALine, First + 1, Pos(',', ALine) - First - 1);
  Base := Copy(ALine, First + Length(Reg) + 3,
    I - 2 - (First + Length(Reg) + 3));
  Upper := Value and (not 4095);
  Lower := Value and 4095;

  if not Memory then
  begin
    if ((Op <> 'add') and (Op <> 'sub')) or (Value <= 4095) or
      ((Lower = 0) and (Value <= MAX_SHIFTED_IMM)) then
      Exit;
    if Upper <= MAX_SHIFTED_IMM then
    begin
      Self.Emit(Format(#9'%s %s, %s, #%d', [Op, Reg, Base, Upper]));
      Self.Emit(Format(#9'%s %s, %s, #%d', [Op, Reg, Reg, Lower]));
    end
    else
    begin
      EmitIntLiteral('x16', Value);
      Self.Emit(Format(#9'%s %s, %s, x16', [Op, Reg, Base]));
    end;
    Exit(True);
  end;

  { What the instruction multiplies its 12-bit offset by }
  if (Op = 'ldrb') or (Op = 'strb') then
    Scale := 1
  else if (Op = 'ldrh') or (Op = 'strh') then
    Scale := 2
  else if Op = 'ldrsw' then
    Scale := 4
  else if (Op = 'ldr') or (Op = 'str') then
  begin
    case Reg[0] of
      Ord('q'): Scale := 16;
      Ord('x'), Ord('d'): Scale := 8;
    else
      Scale := 4;
    end;
  end
  else
    Exit;
  { An offset that is no multiple has the unscaled form, up to 255 }
  if (Value <= 255) or
    ((Value mod Scale = 0) and (Value div Scale <= 4095)) then
    Exit;
  if Lower mod Scale <> 0 then
  begin
    { a field of a packed record }
    Self.Emit(Format(#9'add x16, %s, #%d', [Copy(Base, 1, Length(Base) - 1),
      Value]));
    Lower := 0;
  end
  else
    Self.Emit(Format(#9'add x16, %s, #%d', [Copy(Base, 1, Length(Base) - 1),
      Upper]));
  if Lower = 0 then
    Self.Emit(Format(#9'%s %s, [x16]', [Op, Reg]))
  else
    Self.Emit(Format(#9'%s %s, [x16, #%d]', [Op, Reg, Lower]));
  Result := True;
end;

procedure TArm64Backend.EmitPushX0;
begin
  FPushBuf := FAsm;
  FPushStart := Self.AsmMark();
  { full 16-byte slot so sp stays aligned for any call inside the bracket }
  Self.Emit(#9'str x0, [sp, #-16]!');
  FPushEnd := Self.AsmMark();
end;

procedure TArm64Backend.EmitPopTo(const AReg: string);
begin
  { a pop straight after its push (nothing emitted between them, not even
    a label) leaves x0 where it was: the pair is a move, or nothing.  Not
    when the threadvar splice point was marked just after the push: the
    rollback would move the text out from under it. }
  if (FPushBuf = FAsm) and (FPushEnd = Self.AsmMark()) and
     (FTvArmPos <> FPushEnd) then
  begin
    Self.AsmRollback(FPushStart);
    FPushBuf := nil;
    if AReg <> 'x0' then
      Self.Emit(Format(#9'mov %s, x0', [AReg]));
    Exit;
  end;
  Self.Emit(Format(#9'ldr %s, [sp], #16', [AReg]));
end;

{ The managed store: the new value (already retained) is pushed, and the
  target is at [AAddrReg + AOff].  The old value is loaded, the new one
  stored, and only then is the old one released, so code the release runs
  (a destructor) already finds the new value in the target: one that
  clears or reads the variable being assigned sees the new value, not the
  instance it is destroying (BUG-20261217-arc-store-releases-before-store).
  AAddrReg must not be x0 or x1.  Leaves the new value in x0, popped. }
procedure TArm64Backend.EmitArcSwapAt(const AAddrReg, ARelSym: string;
  AOff: Int);
begin
  if AOff = 0 then
  begin
    Self.Emit(Format(#9'ldr x1, [%s]', [AAddrReg]));
    Self.Emit(#9'ldr x0, [sp]');
    Self.Emit(Format(#9'str x0, [%s]', [AAddrReg]));
  end
  else
  begin
    Self.Emit(Format(#9'ldr x1, [%s, #%d]', [AAddrReg, AOff]));
    Self.Emit(#9'ldr x0, [sp]');
    Self.Emit(Format(#9'str x0, [%s, #%d]', [AAddrReg, AOff]));
  end;
  Self.Emit(#9'mov x0, x1');
  EmitCallSym(ARelSym);
  EmitPopTo('x0');
end;

{ As EmitArcSwapAt, for the variable slot AName (a frame slot or a global,
  a threadvar included). }
procedure TArm64Backend.EmitArcSwapSlot(const AName, ARelSym: string);
begin
  EmitLoadSlot('x0', AName);            { old }
  EmitPushX0();                         { [old] [new] }
  Self.Emit(#9'ldr x0, [sp, #16]');
  EmitStoreSlot('x0', AName);           { new }
  EmitPopTo('x0');                      { old }
  EmitCallSym(ARelSym);
  EmitPopTo('x0');                      { new }
end;

{ Release the managed value at [AAddrReg] and nil it (Obj.Free()): the
  target is cleared before the release, so code the release runs finds it
  nil (BUG-20261217-arc-store-releases-before-store).  AAddrReg must not
  be x0. }
procedure TArm64Backend.EmitArcClearAt(const AAddrReg, ARelSym: string);
begin
  Self.Emit(Format(#9'ldr x0, [%s]', [AAddrReg]));
  Self.Emit(Format(#9'str xzr, [%s]', [AAddrReg]));
  EmitCallSym(ARelSym);
end;

{ As EmitArcClearAt, for the variable slot AName. }
procedure TArm64Backend.EmitArcClearSlot(const AName, ARelSym: string);
begin
  EmitLoadSlot('x0', AName);
  EmitPushX0();
  EmitStoreSlot('xzr', AName);
  EmitPopTo('x0');
  EmitCallSym(ARelSym);
end;

{ As EmitArcSwapAt, for a 16-byte pair stored at [AAddrReg + AOff] whose
  reference half, at ARefOff within the pair, is released with
  _ClassRelease: an interface (object at +0, itable at +8) or a
  'reference to' closure (code at +0, environment at +8).  The pair, its
  reference already retained, is pushed with stp.  The old reference is
  loaded, the pair stored, and only then the old reference released.
  AAddrReg must not be x0, x1 or x2.  Leaves the pair in x0 and x1,
  popped. }
procedure TArm64Backend.EmitPairSwapAt(const AAddrReg: string;
  AOff, ARefOff: Int);
begin
  Self.Emit(Format(#9'ldr x2, [%s, #%d]', [AAddrReg, AOff + ARefOff]));
  Self.Emit(#9'ldp x0, x1, [sp]');
  Self.Emit(Format(#9'str x0, [%s, #%d]', [AAddrReg, AOff]));
  Self.Emit(Format(#9'str x1, [%s, #%d]', [AAddrReg, AOff + 8]));
  Self.Emit(#9'mov x0, x2');
  EmitCallSym('_ClassRelease');
  Self.Emit(#9'ldp x0, x1, [sp], #16');
end;

{ The managed aggregate copy (a record or static array with managed
  content): x19 holds the source address and x22 the target's, both
  callee-saved and saved by the caller, and the source's managed content
  is already retained.  The target's old bytes are parked in a stack
  buffer, the source copied in, and only then are the parked values
  released, so a destructor that release runs finds the new value in the
  target (BUG-20261217-arc-store-releases-before-store).  A self-copy
  stays exact: the source was retained first.  Clobbers x22. }
procedure TArm64Backend.EmitAggCopyReleaseOld(AType: TTypeDesc);
var
  Size, NBytes: Int;
begin
  Size := AType.RawSize();
  NBytes := (Size + 15) and (not 15);
  if NBytes <= 4095 then
    Self.Emit(Format(#9'sub sp, sp, #%d', [NBytes]))
  else
  begin
    Self.Emit(#9'mov x17, sp');
    EmitAddSubImm('sub', 'x17', 'x17', NBytes);
    Self.Emit(#9'mov sp, x17');
  end;
  Self.Emit(#9'mov x0, sp');
  Self.Emit(#9'mov x1, x22');
  EmitIntLiteral('x2', Size);
  EmitCallSym('memcpy');                { park the old value }
  Self.Emit(#9'mov x0, x22');
  Self.Emit(#9'mov x1, x19');
  EmitIntLiteral('x2', Size);
  EmitCallSym('memcpy');                { store the new one }
  Self.Emit(#9'mov x22, sp');
  Self.EmitManagedReleaseAt(AType, 'x22', True);
  if NBytes <= 4095 then
    Self.Emit(Format(#9'add sp, sp, #%d', [NBytes]))
  else
  begin
    Self.Emit(#9'mov x17, sp');
    EmitAddSubImm('add', 'x17', 'x17', NBytes);
    Self.Emit(#9'mov sp, x17');
  end;
end;

procedure TArm64Backend.EmitIntLiteral(const AReg: string; AValue: Int64);
var
  U: Int64;
  Shift: Int;
  Chunk: Int;
  First: Boolean;
begin
  if (AValue >= 0) and (AValue <= $FFFF) then
  begin
    Self.Emit(Format(#9'movz %s, #%d', [AReg, AValue]));
    Exit;
  end;
  if (AValue < 0) and (AValue >= -65536) then
  begin
    Self.Emit(Format(#9'movn %s, #%d', [AReg, (not AValue) and $FFFF]));
    Exit;
  end;
  { general 64-bit: movz + movk chain over the non-zero 16-bit chunks }
  U := AValue;
  First := True;
  for Shift := 0 to 3 do
  begin
    Chunk := Int((U shr (Shift * 16)) and $FFFF);
    if (Chunk = 0) and (not First or (Shift < 3)) and not (First and (Shift = 3)) then
      Continue;
    if First then
    begin
      Self.Emit(Format(#9'movz %s, #%d, lsl #%d', [AReg, Chunk, Shift * 16]));
      First := False;
    end
    else
      Self.Emit(Format(#9'movk %s, #%d, lsl #%d', [AReg, Chunk, Shift * 16]));
  end;
  if First then
    Self.Emit(Format(#9'movz %s, #0', [AReg]));
end;

{ Escape a string for a .ascii directive.  Mirrors the x86-64 backend's
  AsmEscapeString: every non-printable byte becomes a THREE-DIGIT OCTAL
  escape.

  A bare '\0' is not usable -- it is ambiguous with the digits that may
  follow ('\0' then "0b" is not the same as '\000' then "b"), and a raw
  high byte passed through unescaped is not portable in a quoted .ascii
  operand.  Zero-padded octal is self-terminating at three digits, so each
  byte round-trips regardless of what follows it. }
function TArm64Backend.AsmEscape(const AValue: string): string;
var
  I, C: Int;
begin
  Result := '';
  for I := 0 to Length(AValue) - 1 do
  begin
    C := StrAt(AValue, I);
    if C = Ord('\') then Result := Result + '\\'
    else if C = Ord('"') then Result := Result + '\"'
    else if (C < 32) or (C > 126) then
      Result := Result + '\'
                + Chr(48 + ((C shr 6) and 7))
                + Chr(48 + ((C shr 3) and 7))
                + Chr(48 + (C and 7))
    else Result := Result + Chr(C);
  end;
end;

procedure TArm64Backend.EmitImplicitBaseStep(const AReg: string;
  ABaseInfo: TFieldInfo);
begin
  if ABaseInfo = nil then Exit;
  if (ABaseInfo.TypeDesc <> nil) and (ABaseInfo.TypeDesc.Kind = tyClass) then
    { class reference: the field holds a POINTER — load it and continue from
      the pointee (ldr even at offset 0, so the base becomes the instance). }
    Self.Emit(Format(#9'ldr %s, [%s, #%d]', [AReg, AReg, ABaseInfo.Offset]))
  else if ABaseInfo.Offset <> 0 then
    { embedded record: its bytes are inline, so just advance the base. }
    EmitAddSubImm('add', AReg, AReg, ABaseInfo.Offset);
end;

procedure TArm64Backend.EmitStrLen(const AReg: string);
var
  NilL: string;
begin
  { AReg holds a string DATA pointer; replace it with the string's length.
    In Blaise a nil pointer IS the empty string, so the header read at
    [ptr-8] must be nil-guarded (a bare read of [nil-8] faults) — mirrors
    _StringLength / StrLen, which return 0 for nil. }
  NilL := NewLabel('slen0');
  Self.Emit(Format(#9'cbz %s, %s', [AReg, NilL]));
  Self.Emit(Format(#9'ldur x0, [%s, #%d]', [AReg, STR_LEN_OFS]));
  if AReg <> 'x0' then
    Self.Emit(Format(#9'mov %s, x0', [AReg]));
  Self.Emit(Format(#9'b %s_done', [NilL]));
  Self.Emit(NilL + ':');
  Self.Emit(Format(#9'movz %s, #0', [AReg]));
  Self.Emit(NilL + '_done:');
end;

procedure TArm64Backend.EmitByteRhsToX0(AValueExpr: TASTExpr);
var
  FC: TFuncCallExpr;
begin
  { single-char literal -> its ordinal (not the literal's data address) }
  if AValueExpr is TStringLiteral then
  begin
    if Length(TStringLiteral(AValueExpr).Value) = 0 then
      Self.Emit(#9'movz x0, #0')
    else
      EmitIntLiteral('x0', OrdAt(TStringLiteral(AValueExpr).Value, 0));
    Exit;
  end;
  { a named one-character string constant -> its ordinal, as for the
    literal it names (the front end admits only length 1) }
  if (AValueExpr is TIdentExpr) and TIdentExpr(AValueExpr).IsConstant and
     (AValueExpr.ResolvedType <> nil) and
     (AValueExpr.ResolvedType.Kind = tyString) then
  begin
    EmitIntLiteral('x0', OrdAt(TIdentExpr(AValueExpr).ConstString, 0));
    Exit;
  end;
  { Chr(N) -> N directly, WITHOUT the _Chr allocation: a strb of a _Chr result
    would store the low byte of the returned heap pointer. }
  if (AValueExpr is TFuncCallExpr) then
  begin
    FC := TFuncCallExpr(AValueExpr);
    if (FC.ResolvedDecl = nil) and (FC.Args.Count = 1) and
       IsBuiltinCall(FC, 'Chr') then
    begin
      Self.EmitExprToX0(TASTExpr(FC.Args.Items[0]));
      Exit;
    end;
  end;
  Self.EmitExprToX0(AValueExpr);
end;

procedure TArm64Backend.EmitStrLitAddr(AValue: string);
var
  Idx: Int;
begin
  Idx := FStrLits.IndexOf(AValue);
  if Idx < 0 then
    Idx := FStrLits.Add(AValue);
  { pointer = blob + STR_LIT_HDR (past the header — the same immutable
    string layout the x86-64 backend emits) }
  Self.Emit(Format(#9'adrp x0, __s.n%d@PAGE', [Idx]));
  Self.Emit(Format(#9'add x0, x0, __s.n%d@PAGEOFF', [Idx]));
  Self.Emit(Format(#9'add x0, x0, #%d', [STR_LIT_HDR]));
end;

procedure TArm64Backend.EmitLeakTrackerRegister(const ATypeinfoReg,
  ATypeinfoSym: string; ALine: Int);
var
  UnitName: string;
begin
  if not FDebugMode then Exit;
  { mirrors x86-64: the report names the program (or unit) and line of the
    allocation }
  UnitName := FLeakSiteUnit;
  if UnitName = '' then
    UnitName := FCurrentUnitName;
  if UnitName = '' then
    UnitName := FProgramName;
  if ATypeinfoReg <> '' then
    Self.Emit(Format(#9'ldr x1, [%s, #16]', [ATypeinfoReg]))
  else
  begin
    Self.Emit(Format(#9'adrp x9, %s@PAGE', [ATypeinfoSym]));
    Self.Emit(Format(#9'add x9, x9, %s@PAGEOFF', [ATypeinfoSym]));
    Self.Emit(#9'ldr x1, [x9, #16]');
  end;
  { the instance and its class name share one 16-byte slot while the unit
    name is materialised (EmitStrLitAddr writes x0) }
  Self.Emit(#9'stp x0, x1, [sp, #-16]!');
  EmitStrLitAddr(UnitName);
  Self.Emit(#9'mov x2, x0');
  Self.Emit(#9'ldp x0, x1, [sp]');
  EmitIntLiteral('x3', ALine);
  EmitCallSym('_LeakTrackerRegister');
  EmitPopTo('x0');
end;

procedure TArm64Backend.EmitConstArrayElemToVarRec(AElem: TASTExpr;
  AOffset: Int);
var
  EK: TTypeKind;
  Tag: Int;
begin
  EK := AElem.ResolvedType.Kind;
  if EK in [tyDouble, tySingle] then
  begin
    { vtExtended(3): heap-box the double.  The block address is sp-relative,
      so build the box FIRST (which parks d0 across the _BlaiseGetMem call and
      restores sp) and only then compute [sp,#AOffset]. }
    Self.EmitExprToD0OrConvert(AElem);      { widens tySingle -> double in d0 }
    Self.Emit(#9'str d0, [sp, #-16]!');     { park the double across the call }
    EmitIntLiteral('x0', 8);
    EmitCallSym('_BlaiseGetMem');        { x0 = box ptr }
    Self.Emit(#9'ldr d0, [sp], #16');       { restore double (sp back to base) }
    Self.Emit(#9'str d0, [x0]');            { *box = double }
    { x0 = box ptr; store as VValue, tag 3 as VType }
    EmitAddSubImm('add', 'x9', 'sp', AOffset);
    Self.Emit(#9'str x0, [x9, #8]');
    Self.Emit(#9'mov w0, #3');
    Self.Emit(#9'strb w0, [x9]');
    Exit;
  end;
  { integer/string/object families: evaluate to x0, then box. }
  case EK of
    tyBoolean:
      begin Tag := 1; Self.EmitExprToX0(AElem);
        Self.Emit(#9'and x0, x0, #0xff'); end;   { zero-extend the byte }
    tyUInt32:
      begin Tag := 0; Self.EmitExprToX0(AElem);
        Self.Emit(#9'mov w0, w0'); end;           { zero-extend to 64 bits }
    tyInteger, tyByte, tySmallInt, tyInt8, tyWord:
      begin Tag := 0; Self.EmitExprToX0(AElem);
        Self.Emit(#9'sxtw x0, w0'); end;          { sign-extend to 64 bits }
    tyEnum:
      begin Tag := 24; Self.EmitExprToX0(AElem);
        Self.Emit(#9'sxtw x0, w0'); end;
    tyInt64, tyUInt64:
      begin Tag := 16; Self.EmitExprToX0(AElem); end;
    tyString:
      begin Tag := 20; Self.EmitExprToX0(AElem); end;  { borrow the data ptr }
    tyClass, tyMetaClass:
      begin Tag := 7; Self.EmitExprToX0(AElem); end;    { borrow the obj ptr }
  else
    Tag := 5; Self.EmitExprToX0(AElem);                 { vtPointer }
  end;
  EmitAddSubImm('add', 'x9', 'sp', AOffset);
  Self.Emit(#9'str x0, [x9, #8]');                 { VValue at +8 }
  Self.Emit(Format(#9'mov w0, #%d', [Tag]));
  Self.Emit(#9'strb w0, [x9]');                    { VType byte at +0 }
end;

procedure TArm64Backend.EmitCondToX0Flushed(AExpr: TASTExpr);
var
  Mark: Int;
begin
  Mark := FPendingRelCount;
  Self.EmitExprToX0(AExpr);
  if FPendingRelCount > Mark then
  begin
    { the condition deferred a transient base — preserve the boolean result
      across the flush (FlushNativePendingReleases clobbers x0) }
    EmitPushX0();
    FlushNativePendingReleases(Mark);
    EmitPopTo('x0');
  end;
end;

procedure TArm64Backend.EmitExprToX0(AExpr: TASTExpr);
var
  LSlot, RSlot: string;
  UnwH: Int;
  BE: TBinaryExpr;
  FA: TFieldAccessExpr;
  JTmp, RecTmp: string;
  DivGuardOk: string;
  DivUnsigned: Boolean;
  CmpUnsigned: Boolean;
  CondName: string;
  Lit: string;
  NotMemL, DoneL: string;
  Idx: Int;
  EmptyArgs: TObjectList;
  Owned: Boolean;
  ShadowTop, ShadowH, ShadowH2: Int;
  Dest, LReg, RReg, Dst: string;
  DestW, Wide: Boolean;
  PreIdx, PreMark: Int;

  { the operands in x0 and x1, for an operator that works on them in place }
  procedure OperandsToX0X1;
  begin
    if RReg <> 'x1' then
    begin
      Self.Emit(Format(#9'mov x1, %s', [RReg]));
      RReg := 'x1';
    end;
    if LReg <> 'x0' then
    begin
      Self.Emit(Format(#9'mov x0, %s', [LReg]));
      LReg := 'x0';
    end;
  end;

  { AReg in the width the operator computes in }
  function OpReg(const AReg: string): string;
  begin
    if Wide then
      Result := AReg
    else
      Result := 'w' + Copy(AReg, 1, Length(AReg) - 1);
  end;

begin
  { a promoted target an assignment offered is this expression's alone: an
    operand evaluated inside it must not compute into it }
  Dest := FIntDest;
  DestW := FIntDestW;
  FIntDest := '';
  { part of a var argument's path, evaluated in its turn (PreEvalVarParts) }
  if FPreNodes.Count > 0 then
  begin
    PreIdx := FPreNodes.IndexOf(AExpr);
    if PreIdx >= 0 then
    begin
      EmitLoadSlot('x0', FPreNodeSlots.Strings[PreIdx]);
      if FPreNodeHand.Get(PreIdx) then
        EmitAddRefKeepX0(AExpr.ResolvedType);
      Exit;
    end;
  end;
  if IsIndexCheck(AExpr) then
  begin
    EmitIndexCheck(TFuncCallExpr(AExpr));
    Exit;
  end;
  if IsWeakSlotRead(AExpr) then
  begin
    { a [Weak] variable or field: its object, or nil (the obj half of a weak
      interface) }
    EmitWeakLoadToX0(AExpr);
    Exit;
  end;
  if WeakNilTestOperand(AExpr) <> nil then
  begin
    { W <> nil, Assigned(W): plain loads of the slot and its box (see
      WeakNilTestOperand) }
    EmitLValueAddrToX0(WeakNilTestOperand(AExpr));
    Self.Emit(#9'ldr x0, [x0]');            { the weak box }
    DoneL := NewLabel('weaknil');
    Self.Emit(Format(#9'cbz x0, %s', [DoneL]));
    Self.Emit(#9'ldr x0, [x0]');            { its target }
    Self.Emit(DoneL + ':');
    Self.Emit(#9'cmp x0, #0');
    if (AExpr is TBinaryExpr) and (TBinaryExpr(AExpr).Op = boEQ) then
      Self.Emit(#9'cset x0, eq')
    else
      Self.Emit(#9'cset x0, ne');
    Exit;
  end;
  { ClassCreate carries the resolved CONSTRUCTOR in ResolvedDecl, so it must
    be claimed before any arm that lowers a resolved call as a plain call }
  if (AExpr is TFuncCallExpr) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'ClassCreate') and
     (TFuncCallExpr(AExpr).Args.Count >= 1) then
  begin
    EmitClassCreate(TFuncCallExpr(AExpr));
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsClassVarRead then
  begin
    { TFoo.StaticVar: the shared global's value -- or, for an inline
      aggregate (record, static array, jumbo set), its address }
    EmitDroppedRecv(TFieldAccessExpr(AExpr).Base);
    if (AExpr.ResolvedType <> nil) and
       ((AExpr.ResolvedType.Kind in [tyRecord, tyStaticArray]) or
        IsJumboSetType(AExpr.ResolvedType)) then
      EmitSlotAddr('x0', TFieldAccessExpr(AExpr).ClassVarEmitName)
    else
      EmitLoadSlot('x0', TFieldAccessExpr(AExpr).ClassVarEmitName);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsInterfaceCall and
     (TFieldAccessExpr(AExpr).ResolvedClassType is TInterfaceTypeDesc) and
     not IsAggregateReturn(AExpr.ResolvedType) then
  begin
    { I.Prop on an interface (or a parameterless I.M without parens): the
      getter dispatched through the itab.  An indexed read is lowered to the
      getter call by the semantic pass (BuildIndexedGetterCall); here it
      would drop the index. }
    if TFieldAccessExpr(AExpr).PropIndexExpr <> nil then
      InternalError('indexed interface property read was not lowered to ' +
        'its getter call', AExpr);
    EmptyArgs := TObjectList.Create(False);
    try
      EmitIntfDispatch(TFieldAccessExpr(AExpr).RecordName,
        TInterfaceTypeDesc(TFieldAccessExpr(AExpr).ResolvedClassType),
        TInterfaceTypeDesc(TFieldAccessExpr(AExpr).ResolvedClassType)
          .MethodIndex(TFieldAccessExpr(AExpr).FieldName),
          AExpr.ResolvedType,
        EmptyArgs, TFieldAccessExpr(AExpr).Base,
        TFieldAccessExpr(AExpr).IsVarParam, nil);
    finally
      EmptyArgs.Free();
    end;
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsStaticPropGet and
     not IsAggregateReturn(AExpr.ResolvedType) then
  begin
    { TFoo.StaticProp: a plain call of the static getter -- no Self (an
      interface result needs the sret scratch: the pair arm below) }
    EmptyArgs := TObjectList.Create(False);
    try
      EmitCall(TMethodDecl(TFieldAccessExpr(AExpr).ResolvedMethod),
        TMethodDecl(TFieldAccessExpr(AExpr).ResolvedMethod).Name, EmptyArgs);
    finally
      EmptyArgs.Free();
    end;
    Exit;
  end;
  if IsInlineBytesAgg(AExpr.ResolvedType) and (AExpr is TMethodCallExpr) and
     (TMethodCallExpr(AExpr).ResolvedClassType <> nil) and
     (TMethodCallExpr(AExpr).ResolvedClassType.Kind = tyInterface) then
  begin
    { the same for an INTERFACE method returning a jumbo set / static array:
      itab dispatch with the per-site buffer behind x8.  Interface calls
      have no ResolvedMethod, so the arm below skipped them and the callee
      wrote its result through whatever x8 held (S.Pair(1, 2) crashed). }
    JTmp := '__jret.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    if not FFrame.ContainsKey(JTmp) then
      AddLocal(JTmp, AExpr.ResolvedType.RawSize());
    EmitIntfDispatch(TMethodCallExpr(AExpr).ObjectName,
      TInterfaceTypeDesc(TMethodCallExpr(AExpr).ResolvedClassType),
      TInterfaceTypeDesc(TMethodCallExpr(AExpr).ResolvedClassType).MethodIndex(
        TMethodCallExpr(AExpr).Name),
        AExpr.ResolvedType,
      TMethodCallExpr(AExpr).Args, TMethodCallExpr(AExpr).ObjExpr,
      TMethodCallExpr(AExpr).IsVarParam, nil, JTmp);
    EmitSlotAddr('x0', JTmp);
    DeferAggRelease(AExpr.ResolvedType);
    Exit;
  end;
  if IsInlineBytesAgg(AExpr.ResolvedType) and
     (((AExpr is TFuncCallExpr) and
       (TFuncCallExpr(AExpr).ResolvedDecl <> nil)) or
      { through a procedural variable, field or expression: as a scalar call
        it left x8 to the callee as it was, which wrote through it }
      ((AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsIndirectCall and
       (TFuncCallExpr(AExpr).ResolvedProcType <> nil)) or
      (AExpr is TIndirectFuncCallExpr) or IsProcFieldCallExpr(AExpr) or
      ((AExpr is TMethodCallExpr) and
       (TMethodCallExpr(AExpr).ResolvedMethod <> nil) and
       not TMethodCallExpr(AExpr).IsConstructorCall and
       not TMethodCallExpr(AExpr).IsProcFieldCall) or
      { inherited Pair(4, 5): EmitRecCallDispatch dispatches it statically;
        without this arm it was a plain call with no x8 buffer }
      ((AExpr is TInheritedCallExpr) and
       (TInheritedCallExpr(AExpr).ResolvedMethod <> nil))) then
  begin
    { a jumbo-set-returning call: the callee fills a per-site frame scratch
      through x8, and -- like every jumbo set value -- the call evaluates to
      that bitmap's ADDRESS.  Per site, so two such calls in one expression
      (F(A) + F(B)) cannot overwrite each other's result. }
    { An EXTERNAL one takes the same path: the bitmap is a byte array of
      more than 8 bytes, which a C routine returns through x8 too (AAPCS64,
      composites over 16 bytes) -- x86-64 parity, where it is the %rdi
      buffer. }
    JTmp := '__jret.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    if not FFrame.ContainsKey(JTmp) then
      AddLocal(JTmp, AExpr.ResolvedType.RawSize());
    EmitRecCallDispatch(AExpr, JTmp);
    EmitSlotAddr('x0', JTmp);
    { a managed static-array result: its +1 elements are released at the
      statement end (every consumer copies with a retain) }
    DeferAggRelease(AExpr.ResolvedType);
    Exit;
  end;
  if IsInlineBytesAgg(AExpr.ResolvedType) and
     (((AExpr is TFieldAccessExpr) and
       (TFieldAccessExpr(AExpr).PropRead <> nil) and
       (TFieldAccessExpr(AExpr).PropRead.ReadMethod <> '')) or
      IsFoldedPropSubscript(AExpr)) then
  begin
    { the same for a static-array / jumbo-set GETTER (Obj.Prop, Obj[I]): it
      returns through x8 too.  Called bare, x8 pointed anywhere and the
      getter's result copy wrote through it. }
    if IsFoldedPropSubscript(AExpr) then
      AExpr := TStringSubscriptExpr(AExpr).StrExpr;
    JTmp := '__jret.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    if not FFrame.ContainsKey(JTmp) then
      AddLocal(JTmp, AExpr.ResolvedType.RawSize());
    EmitPropReadCall(TFieldAccessExpr(AExpr), JTmp);
    EmitSlotAddr('x0', JTmp);
    DeferAggRelease(AExpr.ResolvedType);
    Exit;
  end;
  if (AExpr.ResolvedType <> nil) and
     (AExpr.ResolvedType.Kind = tyInterface) and
     (((AExpr is TFuncCallExpr) and
       ((TFuncCallExpr(AExpr).ResolvedDecl <> nil) or
        (TFuncCallExpr(AExpr).IsIndirectCall and
         (TFuncCallExpr(AExpr).ResolvedProcType <> nil)))) or
      (AExpr is TIndirectFuncCallExpr) or
      ((AExpr is TFieldAccessExpr) and
       (TFieldAccessExpr(AExpr).IsStaticPropGet or
        ((TFieldAccessExpr(AExpr).PropRead <> nil) and
         (TFieldAccessExpr(AExpr).PropRead.ReadMethod <> '')))) or
      ((AExpr is TMethodCallExpr) and
       (((TMethodCallExpr(AExpr).ResolvedMethod <> nil) and
         not TMethodCallExpr(AExpr).IsConstructorCall and
         not TMethodCallExpr(AExpr).IsProcFieldCall) or
        { an itab receiver (I.Me() <> nil) has no ResolvedMethod }
        ((TMethodCallExpr(AExpr).ResolvedClassType <> nil) and
         (TMethodCallExpr(AExpr).ResolvedClassType.Kind = tyInterface)))) or
      IsProcFieldCallExpr(AExpr)) then
  begin
    { an interface-returning call in a SCALAR context (TFoo(MakeI()).F,
      Assigned(GetI())): the callee writes the (obj, itab) pair through x8,
      so the call must supply the sret scratch exactly as the pair consumers
      do.  Called bare it left x8 pointing anywhere and the callee's result
      store faulted.  x0 = the obj half; the call's +1 is released at the
      statement boundary, so the value stays alive for the consuming
      expression (no consumer released it: GetI() <> nil leaked). }
    if EmitIntfPairToX0X1(AExpr, AExpr.ResolvedType) then
      DeferNativeClassRelease();
    Exit;
  end;
  if AExpr is TIntLiteral then
  begin
    EmitIntLiteral('x0', TIntLiteral(AExpr).Value);
    Exit;
  end;
  if AExpr is TAnonMethodExpr then
  begin
    { closure literal: materialise the fat value into its hidden slot; x0 holds
      the slot ADDRESS (the value is used by reference — leg 38). }
    EmitAnonValueToSlot(TAnonMethodExpr(AExpr));
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsProcFieldCall then
  begin
    { Handler(args) as an expression inside a method, Handler a procedural-
      typed field of Self (BUG-20260922) }
    EmitProcFieldCall('', nil, False, True, nil,
      TFuncCallExpr(AExpr).ProcFieldInfo, TFuncCallExpr(AExpr).Args, AExpr);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsConstructorCall then
  begin
    { `TFoo.Create` WITHOUT parentheses: the parser yields a field access
      flagged IsConstructorCall rather than a method call.  It means exactly
      TFoo.Create(), so lower it through the same constructor path
      (allocate at rc 0, install the vtable, run a declared Create body). }
    EmitParenlessCtor(TFieldAccessExpr(AExpr));
    Exit;
  end;
  if AExpr is TStringLiteral then
  begin
    if TStringLiteral(AExpr).IsCharCoerce then
      { char/ordinal context (e.g. BufP[I] = '/'): the semantic pass marked
        this single-char literal for ordinal coercion.  Emitting the data
        pointer here would compare a byte against the string's ADDRESS — always
        false — which broke the RTL's ForceDirectories slash-scan on arm64
        (macOS arm64, 2026-07-24).  Mirror the x86-64 backend's fold. }
      EmitIntLiteral('x0', TStringLiteral(AExpr).CharOrdValue)
    else
      EmitStrLitAddr(TStringLiteral(AExpr).Value);
    Exit;
  end;
  if (AExpr is TIdentExpr) and TIdentExpr(AExpr).IsMetaclassRef then
  begin
    { bare class name as a value: the typeinfo address IS the metaclass }
    EmitTypeinfoAddrDesc('x0', AExpr.ResolvedType, TIdentExpr(AExpr).Name);
    Exit;
  end;
  if (AExpr is TIdentExpr) and TIdentExpr(AExpr).IsImplicitSelf and
     (TIdentExpr(AExpr).ImplicitFieldInfo <> nil) then
  begin
    { bare field name inside a method: compute the field ADDRESS (Self + offset)
      then load width-keyed via EmitElemLoad.  A raw `ldr x0, [x0, #Offset]`
      (8-byte scaled) was both a WIDTH bug (it read 8 bytes of a 1/2/4-byte
      field) and an ENCODING bug (a field at a large or non-8-aligned byte
      offset — e.g. a Boolean/Integer at offset 309 in a class with packed small
      fields — is not a valid scaled immediate).  EmitAddSubImm materialises any
      offset (>4095 via x16); EmitElemLoad loads the correct width. }
    EmitLoadSlot('x0', 'Self');
    if TFieldInfo(TIdentExpr(AExpr).ImplicitFieldInfo).Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0',
        TFieldInfo(TIdentExpr(AExpr).ImplicitFieldInfo).Offset);
    EmitElemLoad(TFieldInfo(TIdentExpr(AExpr).ImplicitFieldInfo).TypeDesc);
    Exit;
  end;
  if (AExpr is TIdentExpr) and TIdentExpr(AExpr).IsConstant then
  begin
    { named constant / enum member — folded by the semantic pass }
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tyString) then
    begin
      Idx := FStrLits.IndexOf(TIdentExpr(AExpr).ConstString);
      if Idx < 0 then
        Idx := FStrLits.Add(TIdentExpr(AExpr).ConstString);
      Self.Emit(Format(#9'adrp x0, __s.n%d@PAGE', [Idx]));
      Self.Emit(Format(#9'add x0, x0, __s.n%d@PAGEOFF', [Idx]));
      Self.Emit(Format(#9'add x0, x0, #%d', [STR_LIT_HDR]));
      Exit;
    end;
    if (TIdentExpr(AExpr).ConstArraySymbol <> '') and
       IsInlineBytesAgg(AExpr.ResolvedType) then
    begin
      { a typed constant with a data blob -- `const C: set of Byte = [1..3]`:
        like every jumbo-set value it evaluates to its bitmap's ADDRESS.
        Folding it to ConstValue (0) made `X in C` test an empty set. }
      Self.Emit(Format(#9'adrp x0, %s@PAGE',
        [CodegenMangle(TIdentExpr(AExpr).ConstArraySymbol)]));
      Self.Emit(Format(#9'add x0, x0, %s@PAGEOFF',
        [CodegenMangle(TIdentExpr(AExpr).ConstArraySymbol)]));
      Exit;
    end;
    EmitIntLiteral('x0', TIdentExpr(AExpr).ConstValue);
    Exit;
  end;
  if (AExpr is TIdentExpr) and TIdentExpr(AExpr).IsImplicitSelfMethod and
     (TIdentExpr(AExpr).ImplicitMethodDecl <> nil) then
  begin
    { bare zero-arg method call on Self written without parens }
    if (AExpr.ResolvedType <> nil) and
       IsAggregateReturn(AExpr.ResolvedType) then
      InternalError('bare implicit-Self getter with an aggregate result was ' +
        'not lowered to its call', AExpr);
    EmitLoadSlot('x0', 'Self');
    EmptyArgs := TObjectList.Create(False);
    try
      EmitMethodCallCommon(
        TMethodDecl(TIdentExpr(AExpr).ImplicitMethodDecl),
        TIdentExpr(AExpr).Name, EmptyArgs);
    finally
      EmptyArgs.Free();
    end;
    Exit;
  end;
  if AExpr is TIdentExpr then
  begin
    if (AExpr.ResolvedType is TSetTypeDesc) and
       TSetTypeDesc(AExpr.ResolvedType).IsJumbo() then
    begin
      { A JUMBO set is an inline byte bitmap: as an operand it evaluates to
        its ADDRESS (what _SetIn / _SetInclude / the jumbo operators take).
        Loading the slot handed the bitmap's first 8 bytes over as if they
        were a pointer, so `E in J` on a jumbo VARIABLE read garbage. }
      if IsCaptured(TIdentExpr(AExpr).Name) then
      begin
        EmitLoadSlot('x0', '_cap.' + TIdentExpr(AExpr).Name);
        if TIdentExpr(AExpr).ParamMode = pmVar then
          Self.Emit(#9'ldr x0, [x0]');
      end
      else if TIdentExpr(AExpr).ParamMode = pmVar then
        EmitLoadSlot('x0', TIdentExpr(AExpr).Name)   { slot holds &set }
      else
        EmitSlotAddr('x0', TIdentExpr(AExpr).Name);
      Exit;
    end;
    if IsCaptured(TIdentExpr(AExpr).Name) then
    begin
      { captured outer var (leg 17): '_cap.<Name>' holds &<Name>, so deref
        once for the value.  A captured var-param's outer storage itself
        holds the caller's address, so a var-param capture needs a second
        deref — matching the direct-var path below. }
      EmitCapturedLoad(TIdentExpr(AExpr));
      Exit;
    end;
    { An integer narrower than 8 bytes is loaded at its declared width and
      sign, as a captured one is (EmitCapturedLoad).  Its variable has an
      8-byte slot, but a store through a pointer (P := @V; P^ := -6), or a
      Move into it, writes only the declared width, so a whole-slot read kept
      the stale upper bytes: Int8 -6 read back as 250, and Int32 -7 as
      4294967289.  The write cannot be re-widened where it happens (the
      pointer may alias anything), so the read is made exact instead.  A var
      param's target may be only that wide (a record field), so a whole-word
      read of it also took the bytes after it. }
    if (AExpr.ResolvedType <> nil) and IsIntFam(AExpr.ResolvedType) and
       (AExpr.ResolvedType.RawSize() <= 4) then
    begin
      { a promoted variable's register already holds it at its width and
        sign: every store into it was normalised, and nothing writes it
        through an address }
      if (TIdentExpr(AExpr).ParamMode <> pmVar) and
         PromoMove('x0', TIdentExpr(AExpr).Name, False) then
        Exit;
      if TIdentExpr(AExpr).ParamMode = pmVar then
        EmitLoadSlot('x0', TIdentExpr(AExpr).Name)   { slot holds the address }
      else
        EmitNarrowReadAddr('x0', TIdentExpr(AExpr).Name);
      EmitElemLoad(AExpr.ResolvedType);
      Exit;
    end;
    EmitLoadSlot('x0', TIdentExpr(AExpr).Name);
    if TIdentExpr(AExpr).ParamMode = pmVar then
      Self.Emit(#9'ldr x0, [x0]');   { var param: slot holds the address }
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]) is TIdentExpr) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind =
       tyOpenArray) and
     (IsBuiltinCall(TFuncCallExpr(AExpr), 'High') or
      IsBuiltinCall(TFuncCallExpr(AExpr), 'Low') or
      IsBuiltinCall(TFuncCallExpr(AExpr), 'Length')) then
  begin
    { open-array bounds live in the (ptr, high) slot pair: High reads
      the companion slot, Length is High + 1, Low is always 0 }
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Low') then
      Self.Emit(#9'movz x0, #0')
    else
    begin
      EmitLoadSlot('x0',
        TIdentExpr(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])).Name
        + '.high');
      if IsBuiltinCall(TFuncCallExpr(AExpr), 'Length') then
        Self.Emit(#9'add x0, x0, #1');
    end;
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind =
       tyStaticArray) and
     (IsBuiltinCall(TFuncCallExpr(AExpr), 'High') or
      IsBuiltinCall(TFuncCallExpr(AExpr), 'Low')) then
  begin
    { static-array bounds are compile-time constants }
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'High') then
      EmitIntLiteral('x0', TStaticArrayTypeDesc(
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType).HighBound)
    else
      EmitIntLiteral('x0', TStaticArrayTypeDesc(
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType).LowBound);
    Exit;
  end;
  { Length(static array) = HighBound - LowBound + 1 (compile-time). }
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind =
       tyStaticArray) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'Length') then
  begin
    EmitIntLiteral('x0',
      TStaticArrayTypeDesc(
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType).HighBound -
      TStaticArrayTypeDesc(
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType).LowBound + 1);
    Exit;
  end;
  { Type-level High/Low of an ENUM or scalar-integer argument — a compile-time
    constant.  High(enum) is the MAX stored ordinal and Low(enum) the MIN (which
    may be negative) — NOT member-count-1 / 0, since an explicit-ordinal enum
    (TE=(A=5,B=10)) is not contiguous 0-based
    (BUG-20260720-enum-explicit-ordinal-highlow).  Mirrors x86-64.
    EmitIntLiteral materialises every immediate via movz/movk (no sign-extension
    trap), so the large scalar bounds are exact. }
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind in
       [tyEnum, tyByte, tyBoolean, tyInt8, tySmallInt, tyWord, tyInteger,
        tyUInt32, tyInt64, tyUInt64]) and
     (IsBuiltinCall(TFuncCallExpr(AExpr), 'High') or
      IsBuiltinCall(TFuncCallExpr(AExpr), 'Low')) then
  begin
    { High/Low(subrange) is the subrange's own bound (Low may be negative), not
      the base type's — the descriptor's Kind is the narrowest fitting int but
      SubrangeLow/High carry the real bounds (GH #160). }
    if TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.IsSubrange then
    begin
      if IsBuiltinCall(TFuncCallExpr(AExpr), 'High') then
        EmitIntLiteral('x0',
          TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.SubrangeHigh)
      else
        EmitIntLiteral('x0',
          TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.SubrangeLow);
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'High') then
      case TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind of
        tyEnum:     EmitIntLiteral('x0', TEnumTypeDesc(
          TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType)
            .MaxOrdinal());
        tyByte:     EmitIntLiteral('x0', 255);
        tyBoolean:  EmitIntLiteral('x0', 1);
        tyInt8:     EmitIntLiteral('x0', 127);
        tySmallInt: EmitIntLiteral('x0', 32767);
        tyWord:     EmitIntLiteral('x0', 65535);
        tyInteger:  EmitIntLiteral('x0', 2147483647);
        tyUInt32:   EmitIntLiteral('x0', 4294967295);
        tyInt64:    EmitIntLiteral('x0', 9223372036854775807);
        tyUInt64:   EmitIntLiteral('x0', -1);   { all-ones bit pattern }
      else
        { unreachable: the guard above admits only these kinds }
      end
    else
      { Low: enum = MIN stored ordinal (may be negative); byte/bool/word/unsigned
        = 0; signed ints reach their min }
      case TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind of
        tyEnum:     EmitIntLiteral('x0', TEnumTypeDesc(
          TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType)
            .MinOrdinal());
        tyInt8:     EmitIntLiteral('x0', -128);
        tySmallInt: EmitIntLiteral('x0', -32768);
        tyInteger:  EmitIntLiteral('x0', -2147483648);
        tyInt64:    EmitIntLiteral('x0', Int64($8000000000000000));
      else
        EmitIntLiteral('x0', 0);
      end;
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     ((TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind =
        tyDynArray) or
      TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.IsString()) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'Low') then
  begin
    { Low of a dynamic array or a string is always 0 (Blaise is 0-based) }
    Self.Emit(#9'movz x0, #0');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind =
       tyDynArray) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'High') then
  begin
    { High(D) = Length(D) - 1 }
    EmitDynArrayLengthOf(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    Self.Emit(#9'sub x0, x0, #1');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'Length') and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind =
       tyDynArray) then
  begin
    EmitDynArrayLengthOf(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.IsString()
     and (IsBuiltinCall(TFuncCallExpr(AExpr), 'Length') or
          IsBuiltinCall(TFuncCallExpr(AExpr), 'High')) then
  begin
    { Length(S), and High(S) = Length(S) - 1 (-1 for the empty string; Blaise
      strings are 0-based).
      Length(S): 4-byte length 8 bytes below the data pointer.  In Blaise a
      nil pointer IS the empty string, so the read must be nil-guarded — a bare
      `ldur w0,[x0,#-8]` on a nil string reads [nil-8] and faults (this crashed
      the .bif writer's EncodeLpstr on an empty routine field, macOS arm64,
      2026-07-24).  _StringLength / StrLen already returns 0 for nil; EmitStrLen
      mirrors that with an inline cbz guard.  A transient argument is disposed
      by shape with the length parked. }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    if ArcBuiltinStrArgOwnsRef(
         TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) then
    begin
      EmitPushX0();
      EmitStrLen('x0');
      EmitPushX0();
      Self.Emit(#9'ldr x0, [sp, #16]');
      EmitStrDisposeX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitPopTo('x0');
      Self.Emit(#9'add sp, sp, #16');
      if IsBuiltinCall(TFuncCallExpr(AExpr), 'High') then
        Self.Emit(#9'sub x0, x0, #1');
      Exit;
    end;
    EmitStrLen('x0');
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'High') then
      Self.Emit(#9'sub x0, x0, #1');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 1) then
  begin
    { one-string-arg RTL builtins (the sysutils file/string surface) —
      each disposes a transient argument by shape (handover doc rule) }
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'FileExists') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_FileExists');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'DirectoryExists') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_DirectoryExists');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ReadFile') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_ReadFile');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'FileAge') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_FileAge');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ForceDirectories') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_ForceDirectories');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Trim') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_StringTrim');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'LowerCase') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_StringLowerCase');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'UpperCase') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_StringUpperCase');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ExtractFilePath') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_ExtractFilePath');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ExtractFileName') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_ExtractFileName');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ExtractFileDir') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_ExtractFileDir');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ExtractFileExt') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_ExtractFileExt');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ListDir') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_ListDir');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'GetEnvVar') or
       IsBuiltinCall(TFuncCallExpr(AExpr), 'GetEnvironmentVariable') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_GetEnvVar');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'SetCurrentDir') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_SetCurrentDir');
      Exit;
    end;
    { StrToInt validates the WHOLE string: '42abc' raises EConvertError
      through the hook SysUtils installs, and without it gives the lenient
      42.  The RTL decides, so the object does not depend on what is in
      scope (BUG-20261113-unit-object-depends-on-program). }
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'StrToInt') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_StrToIntChecked');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'StrToInt64') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_StrToInt64Checked');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Exec') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_Exec');
      Exit;
    end;
    if SameText(TFuncCallExpr(AExpr).Name,
         'IncludeTrailingPathDelimiter') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_IncludeTrailingPathDelimiter');
      Exit;
    end;
    if SameText(TFuncCallExpr(AExpr).Name,
         'ExcludeTrailingPathDelimiter') then
    begin
      EmitBuiltinStrCall1(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        '_ExcludeTrailingPathDelimiter');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ParamStr') then
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_ParamStr');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'UpCase') then
    begin
      { _UpCase takes an INTEGER char code.  A STRING argument (UpCase(Chr(C)),
        UpCase(S[i]), etc.) must first be reduced to its first char's code via
        _OrdAt(S, 0) — passing the string POINTER straight through makes _UpCase
        run _Chr on the pointer, yielding a char whose code is the pointer's low
        byte (garbage).  This broke DirectiveName/DirectiveArg (UpCase(Chr(C))),
        which silently disabled ALL $IFDEF/$ELSE conditional compilation on the
        arm64 build (macOS arm64, 2026-07-24).  Mirror the x86-64 backend. }
      if (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
         TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.IsString()
      then
        Self.EmitFirstCharToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]))
      else
        Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_UpCase');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Assigned') then
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      if Self.IsOwnedClassOperand(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) then
      begin
        { Assigned(MakeObj()): the owned (+1) object is released once the
          test is made -- it leaked }
        EmitPushX0();
        Self.Emit(#9'cmp x0, #0');
        Self.Emit(#9'cset x0, ne');
        Self.EmitReleaseParkedClass();
        Exit;
      end;
      Self.Emit(#9'cmp x0, #0');
      Self.Emit(#9'cset x0, ne');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Pred') then
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      Self.Emit(#9'sub x0, x0, #1');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Succ') then
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      Self.Emit(#9'add x0, x0, #1');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'GetMem') then
    begin
      EmitInt64ArgToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_BlaiseGetMem');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'DoubleToStr') and
       (TFuncCallExpr(AExpr).Args.Count = 1) then
    begin
      { float -> shortest round-trip decimal string.  EmitExprToD0OrConvert
        leaves any numeric argument (Single, Double or integer) as a Double
        in d0, which is _DoubleToStr's ABI.  Mirrors x86-64. }
      Self.EmitExprToD0OrConvert(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_DoubleToStr');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'SingleToStr') and
       (TFuncCallExpr(AExpr).Args.Count = 1) then
    begin
      { _SingleToStr takes a genuine 32-bit Single in s0: narrow the Double
        the argument evaluates to (cf. GH #200 -- reading the wrong width
        printed garbage digits) }
      Self.EmitExprToS0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_SingleToStr');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Abs') and
       (TFuncCallExpr(AExpr).Args.Count = 1) and
       not IsFloatExpr(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) then
    begin
      { integer Abs: negate when negative.  An Integer is held sign-extended
        in x0, so the 64-bit test and negate are exact for every width.  An
        unsigned value is its own Abs. }
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      if IsUnsignedIntA64(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType) then
        Exit;
      Lit := NewLabel('absok');
      Self.Emit(#9'cmp x0, #0');
      Self.Emit(Format(#9'b.ge %s', [Lit]));
      Self.Emit(#9'mvn x0, x0');
      Self.Emit(#9'add x0, x0, #1');
      Self.Emit(Lit + ':');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'IntToStr') then
    begin
      { integer argument — no transient to dispose.  A UInt64 needs the
        unsigned formatter: _Int64ToStr would print a value with the high
        bit set as negative.  Every narrower type arrives in x0 already
        sign- or zero-extended to its 64-bit value. }
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      if (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
         (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind = tyUInt64) then
        EmitCallSym('_UInt64ToStr')
      else
        EmitCallSym('_Int64ToStr');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Int64ToStr') then
    begin
      { Int64 -> decimal string; same lowering as IntToStr, which already
        routes through _Int64ToStr.  Integer argument, no transient to
        dispose.  Mirrors x86-64's Int64ToStr case. }
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_Int64ToStr');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'UInt64ToStr') then
    begin
      { unsigned 64-bit -> decimal string.  Mirrors x86-64's UInt64ToStr case. }
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_UInt64ToStr');
      Exit;
    end;
    { float -> integer.  Trunc is fcvtzs; Round is fcvtns, round to nearest
      with ties to EVEN (banker's rounding, as in Delphi and FPC -- see
      language-rationale.adoc); floor / ceil go through the pure-Pascal
      runtime.math helpers and the integral result is then truncated.
      EmitExprToD0OrConvert promotes a Single operand to double exactly, so
      one double conversion serves both widths. }
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Trunc') then
    begin
      Self.EmitExprToD0OrConvert(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      Self.Emit(#9'fcvtzs x0, d0');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Round') then
    begin
      Self.EmitExprToD0OrConvert(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      Self.Emit(#9'fcvtns x0, d0');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Floor') then
    begin
      Self.EmitExprToD0OrConvert(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_BlaiseFloorD');
      Self.Emit(#9'fcvtzs x0, d0');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Ceil') then
    begin
      Self.EmitExprToD0OrConvert(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_BlaiseCeilD');
      Self.Emit(#9'fcvtzs x0, d0');
      Exit;
    end;
    { process-control family (expression context): each takes the process
      handle (a pointer) and returns an int/pointer — pointer arg, no
      transient to dispose }
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ProcessRunning') then
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_ProcessRunning');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ProcessReadOutput') then
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_ProcessReadOutput');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ProcessExitCode') then
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym('_ProcessExitCode');
      Exit;
    end;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 2) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'MethodAddress') then
  begin
    { MethodAddress(Instance, 'Name') — published-method lookup through
      typeinfo[3] (see EmitMethodsTable).  x0 = instance, x1 = the name's
      string DATA pointer: a literal is addressed straight at its blob, any
      other expression already evaluates to a data pointer.  Mirrors
      x86-64's MethodAddress case.  Two args, so this sits OUTSIDE the
      one-arg builtin block above. }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    EmitPushX0();
    if TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]) is TStringLiteral then
      EmitStrLitAddr(
        TStringLiteral(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1])).Value)
    else
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]));
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
    EmitCallSym('_MethodAddress');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 0) then
  begin
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ParamCount') then
    begin
      EmitCallSym('_ParamCount');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'GetCurrentDir') then
    begin
      EmitCallSym('_GetCurrentDir');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'GetTempDir') then
    begin
      EmitCallSym('_GetTempDir');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'CurrentExceptionMessage') then
    begin
      EmitCallSym('_CurrentExceptionMessage');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'GetProcessID') then
    begin
      EmitCallSym('_GetProcessID');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ProcessCreate') then
    begin
      { allocate a process handle — returns a pointer in x0 }
      EmitCallSym('_ProcessCreate');
      Exit;
    end;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count > 2) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'Format') then
  begin
    { Format(F, A, B, ...) -- the bare variadic form with several values }
    Self.EmitFormatCall(TFuncCallExpr(AExpr).Args);
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 2) then
  begin
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Format') then
    begin
      Self.EmitFormatCall(TFuncCallExpr(AExpr).Args);
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Pos') then
    begin
      EmitBuiltinStrCall2(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]), '_StringPos');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'SameText') then
    begin
      EmitBuiltinStrCall2(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]), '_StringSameText');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'CompareStr') then
    begin
      EmitBuiltinStrCall2(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]), '_StringCompare');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'CompareText') then
    begin
      EmitBuiltinStrCall2(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]), '_StringCompareText');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'OrdAt') then
    begin
      { OrdAt(S, I): byte value at 0-based index — (str, int) args }
      { a string transient (OrdAt(MakeStr(), I), OrdAt(A + B, I)) is parked,
        pinned when rc=0, and disposed once the byte is read (P3-2) }
      Owned := ArcBuiltinStrArgOwnsRef(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      ShadowH := -1;
      ShadowTop := FOpndTop;
      if Owned then
      begin
        Self.EmitOwnedStrTransientPin(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
        EmitPushX0();                   { parked for the release }
        { pinned: a plain release balances it }
        ShadowH := UnwShadowOpen(UNW_STR);
      end;
      EmitPushX0();
      EmitInt64ArgToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]));
      Self.Emit(#9'mov x1, x0');
      EmitPopTo('x0');
      EmitCallSym('_OrdAt');
      UnwStrOpndClose(ShadowH);
      FOpndTop := ShadowTop;
      if Owned then
      begin
        Self.Emit(#9'ldr x1, [sp]');
        Self.Emit(#9'str x0, [sp]');    { the byte }
        Self.Emit(#9'mov x0, x1');
        EmitOwnedStrTransientRelease(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
        EmitPopTo('x0');
      end;
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ChangeFileExt') then
    begin
      EmitBuiltinStrCall2(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]), '_ChangeFileExt');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'RenameFile') then
    begin
      EmitBuiltinStrCall2(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]), '_RenameFile');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'GetTempFileName') then
    begin
      EmitBuiltinStrCall2(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
        TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]), '_GetTempFileName');
      Exit;
    end;
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'ReallocMem') then
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitPushX0();
      EmitInt64ArgToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]));
      Self.Emit(#9'mov x1, x0');
      EmitPopTo('x0');
      EmitCallSym('_BlaiseReallocMem');
      Exit;
    end;
  end;
  if IsDynArrayCopyCall(AExpr) then
  begin
    EmitDynArrayCopyCall(TFuncCallExpr(AExpr));
    Exit;
  end;
  if IsArrayConstCopy(AExpr) then
  begin
    EmitArrayConstCopy(TFuncCallExpr(AExpr));
    Exit;
  end;
  if IsDynArrayConcatExpr(AExpr) then
  begin
    EmitDynArrayConcat(TBinaryExpr(AExpr));
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 3) and
     (IsBuiltinCall(TFuncCallExpr(AExpr), 'Copy') or
      IsBuiltinCall(TFuncCallExpr(AExpr), 'PosEx')) then
  begin
    { Copy(S, I, N) / PosEx(Sub, S, From): three args, first two may be
      string transients — full parking bracket like the 2-arg helper }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    EmitPushX0();
    { owned string operands are shadowed while the rest is evaluated }
    ShadowTop := FOpndTop;
    ShadowH := -1;
    ShadowH2 := -1;
    if ArcBuiltinStrArgOwnsRef(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) then
      ShadowH := UnwShadowOpen(
        UnwStrKindOf(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])));
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Copy') then
      EmitInt64ArgToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]))
    else
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]));
      if ArcBuiltinStrArgOwnsRef(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1])) then
        ShadowH2 := UnwShadowOpen(
          UnwStrKindOf(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1])));
    end;
    EmitPushX0();
    EmitInt64ArgToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[2]));
    Self.Emit(#9'mov x2, x0');
    Self.Emit(#9'ldr x1, [sp]');
    Self.Emit(#9'ldr x0, [sp, #16]');
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Copy') then
      EmitCallSym('_StringCopy')
    else
    begin
      EmitCallSym('_StringPosEx');
    end;
    UnwStrOpndClose(ShadowH2);
    UnwStrOpndClose(ShadowH);
    FOpndTop := ShadowTop;
    EmitPushX0();
    if ArcBuiltinStrArgOwnsRef(
         TASTExpr(TFuncCallExpr(AExpr).Args.Items[1])) then
    begin
      Self.Emit(#9'ldr x0, [sp, #16]');
      EmitStrDisposeX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]));
    end;
    if ArcBuiltinStrArgOwnsRef(
         TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) then
    begin
      Self.Emit(#9'ldr x0, [sp, #32]');
      EmitStrDisposeX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    end;
    EmitPopTo('x0');
    Self.Emit(#9'add sp, sp, #32');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'string') and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind = tyPChar) then
  begin
    { string(pchar): copy the NUL-terminated bytes into a new string (an
      rc = 0 buffer, like the other RTL string helpers; ArcExprOwnsRef
      treats the cast as borrowed, so a store retains it).  Treating it as
      a reinterpret handed the RTL a raw PChar with no string header. }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    EmitCallSym('_StringFromPChar');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (IsBuiltinCall(TFuncCallExpr(AExpr), 'PChar') or
      IsBuiltinCall(TFuncCallExpr(AExpr), 'Pointer')) then
  begin
    { PChar(x)/Pointer(x): bit-level reinterpret — a Blaise string data
      pointer is already NUL-terminated, so it IS the PChar value }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    Self.DeferCastOperandRelease(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'SizeOf') and
     (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) then
  begin
    { SizeOf(x): compile-time constant — the resolved type's byte size }
    EmitIntLiteral('x0',
      TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.ByteSize());
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'Ord') then
  begin
    { Ord(x): a string gives its first character, a literal folds to it; any
      other ordinal is its own value }
    if TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]) is TStringLiteral then
    begin
      if Length(TStringLiteral(
           TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])).Value) = 0 then
        Self.Emit(#9'movz x0, #0')
      else
        EmitIntLiteral('x0', OrdAt(TStringLiteral(
          TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])).Value, 0));
      Exit;
    end;
    if (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
       TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.IsString() then
    begin
      Self.EmitFirstCharToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      Exit;
    end;
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    { Ord is Int (D5): extend the ordinal from the argument's width }
    if TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil then
      EmitNarrowX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType);
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'Chr') then
  begin
    { Chr(N) is the INVERSE of Ord: the semantic pass types it tyString, so it
      must return a freshly-allocated one-character heap string — lower it to
      the _Chr RTL helper, matching x86-64 and QBE.  It was previously folded
      into the Ord identity case above, which returned the raw ordinal: a
      `S := S + Chr(C)` then handed StringConcat a small integer as its string
      operand and faulted dereferencing it (macOS arm64, 2026-07-23; x86-64
      carried the identical bug once and its fix comment records the same
      symptom).  Byte-store contexts (S[I] := Chr(N)) must NOT allocate — they
      go through EmitByteRhsToX0 below, which keeps the raw-ordinal form. }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    EmitCallSym('_Chr');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     TFuncCallExpr(AExpr).IsBuiltinHasClassAttr and
     (TFuncCallExpr(AExpr).Args.Count = 2) then
  begin
    { HasClassAttribute(AClass, AAttrClass): both args lower to typeinfo
      pointers; the walk lives in the RTL helper }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    EmitPushX0();
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]));
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
    EmitCallSym('_HasClassAttribute');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).AttrRTTIBuiltin <> '') and
     (TFuncCallExpr(AExpr).Args.Count >= 2) then
  begin
    { GetClassAttribute / HasMethodAttribute / GetMethodAttribute /
      MethodAttributeCount / GetMethodAttributeAt — args in x0..x2, the
      same-named RTL helper does the table walk.  The helpers are Blaise
      functions, so results come back as clean 64-bit values. }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    EmitPushX0();
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[1]));
    EmitPushX0();
    if TFuncCallExpr(AExpr).Args.Count = 3 then
    begin
      Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[2]));
      Self.Emit(#9'mov x2, x0');
    end;
    EmitPopTo('x1');
    EmitPopTo('x0');
    EmitCallSym('_' + TFuncCallExpr(AExpr).AttrRTTIBuiltin);
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (AExpr.ResolvedType <> nil) and
     { the name denotes a TYPE, as the semantic pass recorded: re-resolving
       it here missed a type local to a unit (an implementation-section
       alias), and an unlowered builtin still reaches the honest NotYet }
     TFuncCallExpr(AExpr).IsTypeCast and
     (IsIntFam(AExpr.ResolvedType) or
      (AExpr.ResolvedType.Kind in [tyPointer, tyPChar, tyClass,
                                   tyString, tyProcedural])) then
  begin
    { TypeName(x): a value cast, NOT a builtin — the name resolves to a
      TYPE.  Evaluate the operand and normalise to the target width
      (pointer-like, class and string targets pass through — string(pchar)
      is pointer-preserving, treated as borrowed like the other backends). }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    { PFoo(F()) / UInt(MakeObj()): a cast to an unmanaged pointer or an
      integer drops the operand's reference, as the PChar and Pointer
      builtins do; a class or string cast hands it on }
    if IsIntFam(AExpr.ResolvedType) or
       (AExpr.ResolvedType.Kind in [tyPointer, tyPChar]) then
      Self.DeferCastOperandRelease(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    EmitNarrowX0(AExpr.ResolvedType);
    Exit;
  end;
  if AExpr is TIndirectFuncCallExpr then
  begin
    if IsFloatExpr(AExpr) then
      FloatCallInIntegerContext('indirect call', AExpr);
    if IsAggregateReturn(AExpr.ResolvedType) then
      InternalError('aggregate-returning indirect call reached the integer ' +
        'emitter (its consumer must supply the result buffer)', AExpr);
    EmitIndirectFuncCallExpr(TIndirectFuncCallExpr(AExpr));
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsIndirectCall and
     IsMethodPtrType(TTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType)) then
  begin
    { call through a closure / method-pointer variable (a 16-byte fat value):
      route to EmitFatPtrCall with the ADDRESS of the fat value.  Non-float,
      non-aggregate return only in this slice. }
    if IsFloatExpr(AExpr) then
      FloatCallInIntegerContext('closure call', AExpr);
    if (AExpr.ResolvedType <> nil) and
       IsAggregateReturn(AExpr.ResolvedType) then
    begin
      EmitAggCallScalarToX0(AExpr);
      Exit;
    end;
    EmitProcVarAddr('x9', TFuncCallExpr(AExpr).Name);
    EmitFatPtrCall('x9',
      TProceduralTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType),
      TFuncCallExpr(AExpr).Args);
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsIndirectCall then
  begin
    { call through a plain procedure pointer: EmitFatPtrCall's plain form
      lowers the arguments exactly as a direct call does (var, float, record,
      open array, owned transients) -- the narrow int-register loop this
      replaced rejected anything else }
    EmitProcVarAddr('x9', TFuncCallExpr(AExpr).Name);
    EmitFatPtrCall('x9',
      TProceduralTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType),
      TFuncCallExpr(AExpr).Args, False);
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     TFuncCallExpr(AExpr).IsImplicitSelfMethod and
     (TFuncCallExpr(AExpr).ResolvedDecl <> nil) then
  begin
    { bare method call on Self in expression position }
    if IsFloatExpr(AExpr) then
      FloatCallInIntegerContext('implicit-Self call', AExpr);
    if (AExpr.ResolvedType <> nil) and
       IsAggregateReturn(AExpr.ResolvedType) then
    begin
      EmitAggCallScalarToX0(AExpr);
      Exit;
    end;
    EmitLoadSlot('x0', 'Self');
    EmitMethodCallCommon(
      TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl),
      TFuncCallExpr(AExpr).Name, TFuncCallExpr(AExpr).Args);
    Exit;
  end;
  if IsStaticArrayValueCast(AExpr) then
  begin
    { a static array's value is its address (B := TArr(X), ShowOpen(TArr(X))) }
    EmitArrayStorageAddr(AExpr);
    Exit;
  end;
  if AExpr is TFuncCallExpr then
  begin
    if TFuncCallExpr(AExpr).IsIndirectCall or
       TFuncCallExpr(AExpr).IsImplicitSelfMethod or
       (TFuncCallExpr(AExpr).ResolvedDecl = nil) then
      InternalError('call ''' + TFuncCallExpr(AExpr).Name + ''' with no ' +
        'lowering (indirect, implicit-Self and built-in calls are handled ' +
        'above)', AExpr);
    if IsFloatExpr(AExpr) then
      FloatCallInIntegerContext('call', AExpr);
    if (AExpr.ResolvedType <> nil) and
       ((AExpr.ResolvedType.Kind = tyRecord) or
        IsMethodPtrType(AExpr.ResolvedType)) then
    begin
      EmitAggCallScalarToX0(AExpr);
      Exit;
    end;
    EmitCall(TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl),
      TFuncCallExpr(AExpr).Name, TFuncCallExpr(AExpr).Args);
    Exit;
  end;
  { Operator overloading: uSemantic normally REBINDS the owning slot to the
    synthesised call (AnalyseExprSlot), so a lowered operator reaches codegen
    as a plain TMethodCallExpr and every record/sret/ARC node-class test
    matches.  This guard is the belt-and-braces path for any slot not yet
    converted to the slot form — delegate to the general emitter rather than
    re-implementing the call here. }
  if (AExpr is TBinaryExpr) and (TBinaryExpr(AExpr).LoweredCall <> nil) then
  begin
    Self.EmitExprToX0(TBinaryExpr(AExpr).LoweredCall);
    Exit;
  end;
  if AExpr is TBinaryExpr then
  begin
    BE := TBinaryExpr(AExpr);
    if ArcIsOwnedClassCompare(BE) then
    begin
      { MakeObj() <> nil: both operands parked, compared, and the 0/1 result
        kept across the release of the owned (+1) operand(s) -- comparing in
        place leaked the object.  Stack: [L][R][result]. }
      Self.EmitExprToX0(BE.Left);
      EmitPushX0();
      Self.EmitExprToX0(BE.Right);
      EmitPushX0();
      Self.Emit(#9'ldr x1, [sp]');
      Self.Emit(#9'ldr x0, [sp, #16]');
      Self.Emit(#9'cmp x0, x1');
      if BE.Op = boEQ then
        Self.Emit(#9'cset x0, eq')
      else
        Self.Emit(#9'cset x0, ne');
      EmitPushX0();
      if (BE.Left.ResolvedType <> nil) and
         (BE.Left.ResolvedType.Kind = tyClass) and ArcExprOwnsRef(BE.Left) then
      begin
        Self.Emit(#9'ldr x0, [sp, #32]');
        EmitCallSym('_ClassRelease');
      end;
      if (BE.Right.ResolvedType <> nil) and
         (BE.Right.ResolvedType.Kind = tyClass) and ArcExprOwnsRef(BE.Right) then
      begin
        Self.Emit(#9'ldr x0, [sp, #16]');
        EmitCallSym('_ClassRelease');
      end;
      EmitPopTo('x0');
      Self.Emit(#9'add sp, sp, #32');
      Exit;
    end;
    { X in SmallSet: ((set shr ord) and 1) and (ord < BitCount) — the
      range guard forces 0 for ordinals past the set width (a shift past
      the register width is undefined) }
    if (BE.Op = boIn) and (BE.Right.ResolvedType <> nil) and
       (BE.Right.ResolvedType.Kind = tySet) and
       TSetTypeDesc(BE.Right.ResolvedType).IsJumbo() then
    begin
      { jumbo membership: _SetIn(bitmap, ord) → 0/1.  The RHS evaluates
        to its bitmap's address.  The ordinal is parked across the RHS eval. }
      { An ordinal outside the bitmap is not a member, and must not reach
        _SetIn, which indexes the bitmap with it (an Int64 5000000000 or a
        negative value read far outside it).  One unsigned compare rejects both
        ends; the RHS is still evaluated, for its side effects. }
      NotMemL := NewLabel('jsetout');
      DoneL := NewLabel('jsetdone');
      Self.EmitExprToX0(BE.Left);         { ordinal }
      EmitPushX0();                       { [ord] — survives the RHS eval }
      Self.EmitExprToX0(BE.Right);      { bitmap address }
      EmitPopTo('x1');                  { the parked ord }
      EmitIntLiteral('x2', TSetTypeDesc(BE.Right.ResolvedType).BitCount);
      if BE.Left.ResolvedType.RawSize() > 4 then
        Self.Emit(#9'cmp x1, x2')
      else
        Self.Emit(#9'cmp w1, w2');
      Self.Emit(Format(#9'b.hs %s', [NotMemL]));
      EmitCallSym('_SetIn');
      Self.Emit(Format(#9'b %s', [DoneL]));
      Self.Emit(NotMemL + ':');
      Self.Emit(#9'movz x0, #0');
      Self.Emit(DoneL + ':');
      Exit;
    end;
    if (BE.Op = boIn) and (BE.Right.ResolvedType <> nil) and
       (BE.Right.ResolvedType.Kind = tySet) then
    begin
      Self.EmitExprToX0(BE.Left);
      EmitPushX0();
      Self.EmitExprToX0(BE.Right);
      EmitPopTo('x1');
      Self.Emit(#9'lsr x0, x0, x1');
      Self.Emit(#9'movz x2, #1');
      Self.Emit(#9'and x0, x0, x2');
      EmitIntLiteral('x2',
        TSetTypeDesc(BE.Right.ResolvedType).BitCount);
      { unsigned, at the operand's width: a negative ordinal is not a member
        either, and an Int64 ordinal is judged whole }
      if BE.Left.ResolvedType.RawSize() > 4 then
        Self.Emit(#9'cmp x1, x2')
      else
        Self.Emit(#9'cmp w1, w2');
      Self.Emit(#9'cset x2, lo');
      Self.Emit(#9'and x0, x0, x2');
      Exit;
    end;
    { small-set arithmetic: union/intersection/difference are plain bit
      ops on the mask; equality compares the masks }
    if (BE.Left.ResolvedType <> nil) and
       (BE.Left.ResolvedType.Kind = tySet) then
    begin
      if TSetTypeDesc(BE.Left.ResolvedType).IsJumbo() then
      begin
        EmitJumboSetOp(BE);
        Exit;
      end;
      Self.EmitExprToX0(BE.Left);
      EmitPushX0();
      Self.EmitExprToX0(BE.Right);
      Self.Emit(#9'mov x1, x0');
      EmitPopTo('x0');
      case BE.Op of
        boAdd: Self.Emit(#9'orr x0, x0, x1');
        boMul: Self.Emit(#9'and x0, x0, x1');
        boSub:
        begin
          { A - B = A and (not B): complement via eor with all-ones }
          Self.Emit(#9'movn x2, #0');
          Self.Emit(#9'eor x1, x1, x2');
          Self.Emit(#9'and x0, x0, x1');
        end;
        boEQ:
        begin
          Self.Emit(#9'cmp x0, x1');
          Self.Emit(#9'cset x0, eq');
        end;
        boNE:
        begin
          Self.Emit(#9'cmp x0, x1');
          Self.Emit(#9'cset x0, ne');
        end;
        boLE:
        begin
          { A <= B (subset): no member of A outside B -- A and not B = 0
            (the complement as for boSub; the internal assembler has no bic) }
          Self.Emit(#9'movn x2, #0');
          Self.Emit(#9'eor x1, x1, x2');
          Self.Emit(#9'and x0, x0, x1');
          Self.Emit(#9'cmp x0, #0');
          Self.Emit(#9'cset x0, eq');
        end;
        boGE:
        begin
          { A >= B (superset): B and not A = 0 }
          Self.Emit(#9'movn x2, #0');
          Self.Emit(#9'eor x0, x0, x2');
          Self.Emit(#9'and x0, x0, x1');
          Self.Emit(#9'cmp x0, #0');
          Self.Emit(#9'cset x0, eq');
        end;
      else
        InternalError('set operator the front end does not allow', AExpr);
      end;
      Exit;
    end;
    { string concatenation: _StringConcat returns an owned +1 string }
    if (BE.Op = boAdd) and (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tyString) then
    begin
      { the operands live in x29-relative park slots, so an owned left one
        is the frame's -- in the unwind tables -- while the right one is
        evaluated }
      LSlot := OpndSlot(FOpndTop);
      RSlot := OpndSlot(FOpndTop + 1);
      FOpndTop := FOpndTop + 2;
      Self.EmitExprToX0(BE.Left);
      EmitStoreSlot('x0', LSlot);
      UnwH := UnwStrOpndOpen(BE.Left, LSlot);
      Self.EmitExprToX0(BE.Right);
      EmitStoreSlot('x0', RSlot);
      Self.Emit(#9'mov x1, x0');           { right }
      EmitLoadSlot('x0', LSlot);           { left  }
      EmitCallSym('_StringConcat');
      UnwStrOpndClose(UnwH);
      { dispose operand transients by shape — nested concats produce rc=0
        intermediates that would otherwise leak permanently }
      if ArcBuiltinStrArgOwnsRef(BE.Left) or
         ArcBuiltinStrArgOwnsRef(BE.Right) then
      begin
        EmitPushX0();                      { park the result }
        if ArcBuiltinStrArgOwnsRef(BE.Right) then
        begin
          EmitLoadSlot('x0', RSlot);
          EmitStrDisposeX0(BE.Right);
        end;
        if ArcBuiltinStrArgOwnsRef(BE.Left) then
        begin
          EmitLoadSlot('x0', LSlot);
          EmitStrDisposeX0(BE.Left);
        end;
        EmitPopTo('x0');
      end;
      FOpndTop := FOpndTop - 2;
      Exit;
    end;
    { string comparisons: content comparison via the RTL helpers — an int
      cmp on the pointers would be silently wrong.  Owned operands (concat/
      call transients) are released after the compare (this backend has no
      deferred transient-release list). }
    if (BE.Op in [boEQ, boNE, boLT, boGT, boLE, boGE]) and
       (BE.Left.ResolvedType <> nil) and
       BE.Left.ResolvedType.IsString() then
    begin
      { operands in park slots, as for concatenation }
      LSlot := OpndSlot(FOpndTop);
      RSlot := OpndSlot(FOpndTop + 1);
      FOpndTop := FOpndTop + 2;
      Self.EmitExprToX0(BE.Left);
      EmitStoreSlot('x0', LSlot);
      UnwH := UnwStrOpndOpen(BE.Left, LSlot);
      Self.EmitExprToX0(BE.Right);
      EmitStoreSlot('x0', RSlot);
      Self.Emit(#9'mov x1, x0');           { right }
      EmitLoadSlot('x0', LSlot);           { left  }
      if BE.Op in [boEQ, boNE] then
        EmitCallSym('_StringEquals')
      else
        EmitCallSym('_StringCompare');
      UnwStrOpndClose(UnwH);
      EmitPushX0();                        { result bracket }
      if ArcBuiltinStrArgOwnsRef(BE.Right) then
      begin
        EmitLoadSlot('x0', RSlot);
        EmitStrDisposeX0(BE.Right);
      end;
      if ArcBuiltinStrArgOwnsRef(BE.Left) then
      begin
        EmitLoadSlot('x0', LSlot);
        EmitStrDisposeX0(BE.Left);
      end;
      EmitPopTo('x0');
      FOpndTop := FOpndTop - 2;
      case BE.Op of
        boEQ: ;                            { 0/1 already }
        boNE:
        begin
          Self.Emit(#9'cmp x0, #0');
          Self.Emit(#9'cset x0, eq');
        end;
      else
        begin
          { _StringCompare is strcmp-like: signed compare against 0 }
          Self.Emit(#9'sxtw x0, w0');
          Self.Emit(#9'cmp x0, #0');
          case BE.Op of
            boLT: Self.Emit(#9'cset x0, lt');
            boGT: Self.Emit(#9'cset x0, gt');
            boLE: Self.Emit(#9'cset x0, le');
          else
            Self.Emit(#9'cset x0, ge');
          end;
        end;
      end;
      Exit;
    end;
    { any other operator on strings stays a named hole }
    if ((BE.Left.ResolvedType <> nil) and BE.Left.ResolvedType.IsString())
       or ((BE.Right.ResolvedType <> nil) and
           BE.Right.ResolvedType.IsString()) then
      InternalError('string operator the front end does not allow', AExpr);
    { float COMPARISON in integer/boolean context: fcmp + cset }
    if (BE.Op in [boEQ, boNE, boLT, boGT, boLE, boGE]) and
       (IsFloatExpr(BE.Left) or IsFloatExpr(BE.Right)) then
    begin
      Self.EmitExprToD0OrConvert(BE.Left);
      Self.Emit(#9'str d0, [sp, #-16]!');
      Self.EmitExprToD0OrConvert(BE.Right);
      Self.Emit(#9'fmov d1, d0');
      Self.Emit(#9'ldr d0, [sp], #16');
      Self.Emit(#9'fcmp d0, d1');
      case BE.Op of
        boEQ: CondName := 'eq';
        boNE: CondName := 'ne';
        boLT: CondName := 'mi';   { ordered less: N set }
        boGT: CondName := 'gt';
        boLE: CondName := 'ls';   { ordered less-or-equal }
      else
        CondName := 'ge';
      end;
      Self.Emit(Format(#9'cset x0, %s', [CondName]));
      Exit;
    end;
    { short-circuit boolean and/or: evaluate the LHS; skip the RHS when
      the result is already decided (and: LHS=0 -> 0; or: LHS<>0 -> 1).
      Eager evaluation here is SILENT WRONG CODE, not a missed
      optimisation — the RTL's nil-guard idiom
      (P <> nil) and (P^.Field ...) dereferenced nil on the M1
      (ARM64_TLS_SEGFAULT_FEEDBACK.md part 2).  Numeric operands keep
      the bitwise arm below, mirroring the x86-64 backend. }
    if ((BE.Op = boAnd) or (BE.Op = boOr)) and
       ((BE.ResolvedType = nil) or not BE.ResolvedType.IsNumeric()) then
    begin
      Lit := NewLabel('scend');
      Self.EmitExprToX0(BE.Left);
      if BE.Op = boAnd then
        Self.Emit(Format(#9'cbz x0, %s', [Lit]))
      else
        Self.Emit(Format(#9'cbnz x0, %s', [Lit]));
      Self.EmitExprToX0(BE.Right);
      Self.Emit(Lit + ':');
      Exit;
    end;
    { The result goes to x0, or into the promoted target an assignment
      offered when the operator is one whose low 32 bits do not depend on
      the operands' upper ones: computed there in 32 bits for a target of 4
      bytes or fewer, which the assignment then narrows in place. }
    Dst := 'x0';
    Wide := True;
    if (Dest <> '') and (BE.Op in [boAdd, boSub, boMul, boAnd, boOr, boXor]) then
    begin
      Dst := Dest;
      Wide := not DestW;
    end;
    { The operands: a promoted variable is used where it lives, x0 and x1
      hold the others. }
    LReg := 'x0';
    RReg := 'x1';
    { a literal 0..4095 is add/sub's immediate operand }
    if (BE.Op in [boAdd, boSub]) and (BE.Right is TIntLiteral) and
       (TIntLiteral(BE.Right).Value >= 0) and
       (TIntLiteral(BE.Right).Value <= 4095) then
    begin
      if IsPromotedLeaf(BE.Left) then
        LReg := PromotedLeafReg(BE.Left)
      else
        Self.EmitExprToX0(BE.Left);
      if BE.Op = boAdd then
        Self.Emit(Format(#9'add %s, %s, #%d',
          [OpReg(Dst), OpReg(LReg), TIntLiteral(BE.Right).Value]))
      else
        Self.Emit(Format(#9'sub %s, %s, #%d',
          [OpReg(Dst), OpReg(LReg), TIntLiteral(BE.Right).Value]));
      { told only once the result is there: an operand's own emission may
        have run an assignment }
      if Dst <> 'x0' then
        FIntDestUsed := True;
      Exit;
    end;
    { The left operand is evaluated first and parked while the right one
      runs, unless one of them is a leaf: a right leaf is loaded after the
      left; a left leaf after the right, when the right cannot write it (a
      promoted variable, which only this routine's code reaches, or a right
      operand with no call). }
    if IsIntLeaf(BE.Right) then
    begin
      if IsPromotedLeaf(BE.Left) then
        LReg := PromotedLeafReg(BE.Left)
      else
        Self.EmitExprToX0(BE.Left);
      if IsPromotedLeaf(BE.Right) then
        RReg := PromotedLeafReg(BE.Right)
      else
        EmitIntLeafTo(BE.Right, 'x1');
    end
    else if IsIntLeaf(BE.Left) and
            (IsPromotedLeaf(BE.Left) or not (BE.Left is TIdentExpr) or
             TIdentExpr(BE.Left).IsConstant or not ExprMayCall(BE.Right)) then
    begin
      Self.EmitExprToX0(BE.Right);
      if IsPromotedLeaf(BE.Left) then
      begin
        LReg := PromotedLeafReg(BE.Left);
        RReg := 'x0';
      end
      else
      begin
        Self.Emit(#9'mov x1, x0');
        EmitIntLeafTo(BE.Left, 'x0');
      end;
    end
    else
    begin
      Self.EmitExprToX0(BE.Left);
      EmitPushX0();
      Self.EmitExprToX0(BE.Right);
      Self.Emit(#9'mov x1, x0');
      EmitPopTo('x0');
    end;
    { division, shifts and the sign fix-ups of a comparison work on x0 and
      x1 in place: a promoted operand is copied there first }
    if not (BE.Op in [boAdd, boSub, boMul, boAnd, boOr, boXor,
                      boEQ, boNE, boLT, boGT, boLE, boGE]) then
      OperandsToX0X1();
    case BE.Op of
      boAdd: Self.Emit(Format(#9'add %s, %s, %s', [OpReg(Dst), OpReg(LReg), OpReg(RReg)]));
      boSub: Self.Emit(Format(#9'sub %s, %s, %s', [OpReg(Dst), OpReg(LReg), OpReg(RReg)]));
      boMul: Self.Emit(Format(#9'mul %s, %s, %s', [OpReg(Dst), OpReg(LReg), OpReg(RReg)]));
      boDiv, boMod:
      begin
        { The divisor-zero guard.  The RTL's _DivByZero raises EDivByZero
          through the hook SysUtils installs, whatever is in scope, so the
          object does not depend on its program
          (BUG-20261113-unit-object-depends-on-program).  Without the hook it
          ends the program with runtime error 200 and never returns; the brk
          after the call is unreachable, kept so a zero divisor can never
          reach the sdiv, which yields 0 instead of trapping. }
        DivGuardOk := NewLabel('divok');
        Self.Emit(Format(#9'cbnz x1, %s', [DivGuardOk]));
        EmitCallSym('_DivByZero');
        Self.Emit(#9'brk #1');
        Self.Emit(DivGuardOk + ':');
        { Signed vs unsigned follows the EXPRESSION's result type, matching
          the QBE backend (which keys udiv/urem off BinExpr.ResolvedType).
          This leaf previously always emitted sdiv, so any UInt64 division
          with bit 63 set read its operand as negative (GH #196).  Fall back
          to the operand types only when the result type is unavailable. }
        if BE.ResolvedType <> nil then
          DivUnsigned := IsUnsignedIntA64(BE.ResolvedType)
        else
          DivUnsigned := IsUnsignedIntA64(BE.Left.ResolvedType) and
                         IsUnsignedIntA64(BE.Right.ResolvedType);
        if BE.Op = boDiv then
        begin
          if DivUnsigned then
            Self.Emit(#9'udiv x0, x0, x1')
          else
            Self.Emit(#9'sdiv x0, x0, x1');
        end
        else
        begin
          if DivUnsigned then
            Self.Emit(#9'udiv x9, x0, x1')
          else
            Self.Emit(#9'sdiv x9, x0, x1');
          Self.Emit(#9'msub x0, x9, x1, x0'); { x0 - (x0 div x1)*x1 }
        end;
      end;
      boAnd: Self.Emit(Format(#9'and %s, %s, %s', [OpReg(Dst), OpReg(LReg), OpReg(RReg)]));
      boOr:  Self.Emit(Format(#9'orr %s, %s, %s', [OpReg(Dst), OpReg(LReg), OpReg(RReg)]));
      boXor: Self.Emit(Format(#9'eor %s, %s, %s', [OpReg(Dst), OpReg(LReg), OpReg(RReg)]));
      { A 32-bit shift wraps at 32 bits (8- and 16-bit operands are promoted
        to 32 by the semantic pass): shr drops the operand's sign extension
        first, so it is logical at bit 31, and every result is re-extended
        from its type.  See "Integer expression width" in
        docs/language-rationale.adoc. }
      boShl:
      begin
        Self.Emit(#9'lsl x0, x0, x1');
        if Is32BitShiftA64(BE.ResolvedType) then
          Self.EmitNarrowX0(BE.ResolvedType);
      end;
      boShr:
      begin
        if Is32BitShiftA64(BE.ResolvedType) then
          Self.Emit(#9'mov w0, w0');
        Self.Emit(#9'lsr x0, x0, x1');
        if Is32BitShiftA64(BE.ResolvedType) then
          Self.EmitNarrowX0(BE.ResolvedType);
      end;
      boSar:
      begin
        if Is32BitShiftA64(BE.ResolvedType) then
          Self.EmitNarrowX0(BE.ResolvedType);
        Self.Emit(#9'asr x0, x0, x1');
        if Is32BitShiftA64(BE.ResolvedType) then
          Self.EmitNarrowX0(BE.ResolvedType);
      end;
      boEQ, boNE, boLT, boGT, boLE, boGE:
      begin
        CmpUnsigned := CompareIsUnsigned(BE.Left, BE.Right);
        case BE.Op of
          boEQ: CondName := 'eq';
          boNE: CondName := 'ne';
          boLT: if CmpUnsigned then CondName := 'lo' else CondName := 'lt';
          boGT: if CmpUnsigned then CondName := 'hi' else CondName := 'gt';
          boLE: if CmpUnsigned then CondName := 'ls' else CondName := 'le';
        else
          if CmpUnsigned then CondName := 'hs' else CondName := 'ge';
        end;
        { Compare 32-bit-ordinal operands as `w` — their upper 32 bits are
          non-canonical (a bit-31-set literal is sign-extended, a computed value
          zero-extended), so a 64-bit cmp of two such values can be wrong.
          Int64/UInt64/pointer operands stay 64-bit (`x`). }
        if IsNarrow32Ord(BE.Left.ResolvedType) and
           IsNarrow32Ord(BE.Right.ResolvedType) and
           not CompareNeeds64Bits(BE.Left.ResolvedType,
             BE.Right.ResolvedType) then
          Self.Emit(Format(#9'cmp w%s, w%s',
            [Copy(LReg, 1, Length(LReg) - 1), Copy(RReg, 1, Length(RReg) - 1)]))
        else
        begin
          { a narrow integer beside a 64-bit operand is re-extended from its
            own type first: its upper half is non-canonical }
          if IsNarrowCmpIntA64(BE.Left.ResolvedType) or
             IsNarrowCmpIntA64(BE.Right.ResolvedType) then
            OperandsToX0X1();
          if IsNarrowCmpIntA64(BE.Left.ResolvedType) then
            Self.EmitNarrowX0(BE.Left.ResolvedType);
          if IsNarrowCmpIntA64(BE.Right.ResolvedType) then
            Self.EmitExtendX1(BE.Right.ResolvedType);
          if ClampsForCompare(BE.Left, BE.Right) then
          begin
            OperandsToX0X1();
            Self.EmitClampToInt64('x0');
          end;
          if ClampsForCompare(BE.Right, BE.Left) then
          begin
            OperandsToX0X1();
            Self.EmitClampToInt64('x1');
          end;
          Self.Emit(Format(#9'cmp %s, %s', [LReg, RReg]));
        end;
        Self.Emit(Format(#9'cset x0, %s', [CondName]));
      end;
    else
      InternalError('binary operator ' + IntToStr(Ord(BE.Op)) + ' in an ' +
        'integer context (the front end rejects a float there; set ' +
        'membership is lowered above)', AExpr);
    end;
    if Dst <> 'x0' then
      FIntDestUsed := True;
    Exit;
  end;
  if AExpr is TInheritedCallExpr then
  begin
    if TInheritedCallExpr(AExpr).ResolvedMethod = nil then
      InternalError('inherited call with no resolved method (the front ' +
        'end rejects a missing one)', AExpr);
    if IsFloatExpr(AExpr) then
      FloatCallInIntegerContext('inherited call', AExpr);
    EmitLoadSlot('x0', 'Self');
    EmitPushX0();
    EmitCall(TMethodDecl(TInheritedCallExpr(AExpr).ResolvedMethod),
      TInheritedCallExpr(AExpr).Name, TInheritedCallExpr(AExpr).Args,
      '', True, VIRT_NONE);
    Exit;
  end;
  { Default/indexed property read Obj[I] (e.g. L[0] on a TStringList): the
    semantic pass folds the index into StrExpr — a TFieldAccessExpr with PropRead
    and PropIndexExpr set — and leaves the SUBSCRIPT'S own IndexExpr nil.  This
    must be caught BEFORE the string-subscript case below, which would take the
    nil IndexExpr as a byte index and EmitExprToX0(nil) → compiler segfault
    (macOS arm64, 2026-07-24).  Delegate to the StrExpr, mirroring x86-64. }
  if IsFoldedPropSubscript(AExpr) then
  begin
    Self.EmitExprToX0(TStringSubscriptExpr(AExpr).StrExpr);
    Exit;
  end;
  { Subscript of a STRING-typed FIELD — Rec.Field[N] / Obj.Field[N] /
    Self.FField[N].  The semantic pass does NOT build a TStringSubscriptExpr for
    this: it folds the index into the field access itself (IsCharAccess with the
    index in PropIndexExpr, uSemantic ~14106).  arm64 had NO arm for that flag
    anywhere — `grep IsCharAccess` found nothing in this unit — so every such
    read fell through to a plain whole-field read and silently produced the
    field's DATA POINTER instead of the byte, dropping the subscript entirely
    (BUG-20260726-arm64-field-characcess-dropped).  That is why
    Ord(M.Data[0]) returned 4332157884: a heap address, not 'A'.
    QBE has handled it since BUG-20260723 (qbe.pas ~15043).

    Blaise strings are 0-based and the value IS the data pointer, so this is the
    same byte load the plain S[I] arm below does — only the base is reached
    through the field. }
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (TFieldAccessExpr(AExpr).FieldInfo.TypeDesc is TSetTypeDesc) and
     TSetTypeDesc(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc).IsJumbo() and
     (TFieldAccessExpr(AExpr).PropRead = nil) and
     (TFieldAccessExpr(AExpr).PropIndexExpr = nil) and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { a JUMBO set field evaluates to its bitmap ADDRESS -- the value shape a
      jumbo set variable has, so membership, copies and the _Set* helpers
      need no special case.  EmitRecFieldAddrToX0 resolves every base form
      (record, class, Self, chained). }
    EmitRecFieldAddrToX0(TFieldAccessExpr(AExpr));
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsCharAccess then
  begin
    if TFieldAccessExpr(AExpr).PropIndexExpr = nil then
      InternalError('string-field char access without an index', AExpr);
    PreMark := FPreNodes.Count;
    if ExprMayCall(TFieldAccessExpr(AExpr).PropIndexExpr) and
       ExprMayCall(TFieldAccessExpr(AExpr).Base) then
    begin
      { left to right }
      Self.PreEvalVarParts(TFieldAccessExpr(AExpr).Base, False);
      Self.CheckPlaceBefore(TFieldAccessExpr(AExpr).Base,
        TFieldAccessExpr(AExpr).PropIndexExpr);
    end;
    Self.EmitExprToX0(TFieldAccessExpr(AExpr).PropIndexExpr);
    EmitPushX0();
    EmitRecFieldAddrToX0(TFieldAccessExpr(AExpr));
    DropPreNodes(PreMark);
    Self.Emit(#9'ldr x0, [x0]');
    EmitPopTo('x1');
    EmitDynIndexCheck('x0', 'x1');               { ADR-0145 }
    Self.Emit(#9'add x0, x0, x1');
    Self.Emit(#9'ldrb w0, [x0]');
    Exit;
  end;
  { Reading an ELEMENT of an array-typed FIELD as a scalar — Obj.Arr[I] /
    Rec.Arr[I] / Self.Arr[I].  Like IsCharAccess above, the semantic pass folds
    the subscript into the field access (IsArrayAccess + PropIndexExpr) and the
    read path had no arm for it, so it produced the ARRAY'S DATA POINTER and
    dropped the index: S.BB[1] returned 4336386304 instead of 11, for every
    element width (BUG-20260726-arm64-field-arrayaccess-read-dropped).  The
    implicit-Self form already worked through another route, which is why the
    compiler's own `Bytes[I]` uses went unnoticed while the Mach-O writer's
    Sec.Bytes[...] fold read garbage.

    Both halves already existed and were only reachable from the ADDRESS path:
    EmitFieldElemAddr scales the subscript (and derefs a dyn-array's data
    pointer), EmitElemLoad narrows the load to the element width.  RECORD and
    static-array elements are excluded — those evaluate to their ADDRESS by
    design (leg 32) and keep their existing paths. }
  if (AExpr is TFieldAccessExpr) and
     TFieldAccessExpr(AExpr).IsArrayAccess and
     (TFieldAccessExpr(AExpr).ResolvedType <> nil) then
  begin
    EmitFieldElemAddr(TFieldAccessExpr(AExpr));
    { a record, static-array or jumbo-set element evaluates to its ADDRESS
      (leg 32; a jumbo set's value IS its bitmap address) }
    if not ((TFieldAccessExpr(AExpr).ResolvedType.Kind in
               [tyRecord, tyStaticArray]) or
            IsJumboSetType(TFieldAccessExpr(AExpr).ResolvedType)) then
      EmitElemLoad(TFieldAccessExpr(AExpr).ResolvedType);
    Exit;
  end;
  if (AExpr is TStringSubscriptExpr) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType <> nil) and
     ((TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind = tyPChar) or
      TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.IsString()) then
  begin
    { S[I] / P[I]: byte at data-pointer+index (Blaise strings are
      0-based and the value IS the data pointer) }
    { left to right: the string, then the index.  An index that may run
      code could reassign the string: a named string is then loaded after
      it (loading a variable has no side effect), a borrowed string from
      an expression is pinned while it runs }
    if ExprMayCall(TStringSubscriptExpr(AExpr).IndexExpr) and
       not ExprMayCall(TStringSubscriptExpr(AExpr).StrExpr) then
    begin
      Self.EmitExprToX0(TStringSubscriptExpr(AExpr).IndexExpr);
      EmitPushX0();
      Self.EmitExprToX0(TStringSubscriptExpr(AExpr).StrExpr);
      EmitPopTo('x1');
    end
    else
    begin
      Self.EmitExprToX0(TStringSubscriptExpr(AExpr).StrExpr);
      { a string returned by a call (GetS()[I]) is released at the statement
        end, after the byte is read (it leaked) }
      if (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind = tyString) and
         ArcExprOwnsRef(TStringSubscriptExpr(AExpr).StrExpr) then
        DeferNativeRelease('_StringRelease')
      else if (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind = tyString) and
         ExprMayCall(TStringSubscriptExpr(AExpr).IndexExpr) then
      begin
        EmitPushX0();
        EmitCallSym('_StringAddRef');
        EmitPopTo('x0');
        DeferNativeRelease('_StringRelease');
      end;
      EmitPushX0();
      Self.EmitExprToX0(TStringSubscriptExpr(AExpr).IndexExpr);
      Self.Emit(#9'mov x1, x0');
      EmitPopTo('x0');
    end;
    { a string's index is checked against its length (ADR-0145); a PChar
      is a pointer, unchecked }
    if TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.IsString() then
      EmitDynIndexCheck('x0', 'x1');
    Self.Emit(#9'add x0, x0, x1');
    Self.Emit(#9'ldrb w0, [x0]');
    Exit;
  end;
  if (AExpr is TStringSubscriptExpr) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType <> nil) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind =
       tyStaticArray) then
  begin
    EmitStaticElemAddr(TStringSubscriptExpr(AExpr));
    { A record / nested static-array element evaluates to its ADDRESS (already
      in x0) — it is used by reference downstream (whole-record copy, field
      read/write, by-hidden-pointer arg).  Value-loading it would read the first
      field/element instead (BUG: leg 32; mirrors x86-64 :9167). }
    if not (TStaticArrayTypeDesc(
              TStringSubscriptExpr(AExpr).StrExpr.ResolvedType).ElementType.Kind
              in [tyRecord, tyStaticArray]) then
      EmitElemLoad(TStaticArrayTypeDesc(
        TStringSubscriptExpr(AExpr).StrExpr.ResolvedType).ElementType);
    Exit;
  end;
  if (AExpr is TStringSubscriptExpr) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType <> nil) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind =
       tyDynArray) then
  begin
    EmitDynElemAddr(TStringSubscriptExpr(AExpr));
    { Record element: leave the element address in x0 (used by reference). }
    if TDynArrayTypeDesc(
         TStringSubscriptExpr(AExpr).StrExpr.ResolvedType).ElementType.Kind
         <> tyRecord then
      EmitElemLoad(TDynArrayTypeDesc(
        TStringSubscriptExpr(AExpr).StrExpr.ResolvedType).ElementType);
    Exit;
  end;
  if (AExpr is TStringSubscriptExpr) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType <> nil) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind =
       tyOpenArray) then
  begin
    { A[I] on an open-array param: element read through the borrowed
      data pointer — a string/class element stays a BORROW (no ARC) }
    EmitDynElemAddr(TStringSubscriptExpr(AExpr));
    { Record element: leave the element address in x0 (used by reference). }
    if TOpenArrayTypeDesc(
         TStringSubscriptExpr(AExpr).StrExpr.ResolvedType).ElementType.Kind
         <> tyRecord then
      EmitElemLoad(TOpenArrayTypeDesc(
        TStringSubscriptExpr(AExpr).StrExpr.ResolvedType).ElementType);
    Exit;
  end;
  if AExpr is TMethodCallExpr then
  begin
    if IsFloatExpr(AExpr) then
      FloatCallInIntegerContext('method call', AExpr);
    if (AExpr.ResolvedType <> nil) and
       ((AExpr.ResolvedType.Kind = tyRecord) or
        IsMethodPtrType(AExpr.ResolvedType)) and
       not TMethodCallExpr(AExpr).IsConstructorCall and
       not TMethodCallExpr(AExpr).IsProcFieldCall then
    begin
      EmitAggCallScalarToX0(AExpr);
      Exit;
    end;
    EmitMethodCallExpr(TMethodCallExpr(AExpr));
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).IsClassNameAccess or
      TFieldAccessExpr(AExpr).IsClassTypeAccess) then
  begin
    { Obj.ClassName / Obj.ClassType — instance[0] = vtable, vtable[0] =
      typeinfo; ClassName reads the name string ptr at typeinfo+16,
      ClassType returns the typeinfo pointer itself.  An owned transient
      base is released after the read. }
    if TFieldAccessExpr(AExpr).Base <> nil then
    begin
      Self.EmitExprToX0(TFieldAccessExpr(AExpr).Base);
      { MakeObj().ClassName: the owned object is parked and released after
        the read -- the name and the typeinfo are static rodata, not owned
        by the instance }
      if ArcExprOwnsRef(TFieldAccessExpr(AExpr).Base) then
        EmitPushX0();
    end
    else if TFieldAccessExpr(AExpr).IsImplicitSelf then
      EmitLoadSlot('x0', 'Self')
    else
      EmitInstBase('x0', TFieldAccessExpr(AExpr).RecordName,
        TFieldAccessExpr(AExpr).IsVarParam, nil);
    { a class reference (TFoo.ClassName, C.ClassName) already IS the
      typeinfo pointer; an instance reaches it through its vtable }
    if not IsClassRefIntrinsicBase(TFieldAccessExpr(AExpr)) then
    begin
      Self.Emit(#9'ldr x0, [x0]');    { vtable }
      Self.Emit(#9'ldr x0, [x0]');    { typeinfo }
    end;
    if TFieldAccessExpr(AExpr).IsClassNameAccess then
      Self.Emit(#9'ldr x0, [x0, #16]');   { name string ptr }
    if (TFieldAccessExpr(AExpr).Base <> nil) and
       ArcExprOwnsRef(TFieldAccessExpr(AExpr).Base) then
      EmitReleaseParkedClass();
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).PropRead <> nil) then
  begin
    EmitPropReadCall(TFieldAccessExpr(AExpr));
    Exit;
  end;
  if AExpr is TNilLiteral then
  begin
    Self.Emit(#9'movz x0, #0');
    Exit;
  end;
  if AExpr is TIsExpr then
  begin
    { X is TFoo: _IsInstance(obj, typeinfo) walks the parent chain;
      interface targets query the impllist via _ImplementsInterface }
    Self.EmitExprToX0(TIsExpr(AExpr).Obj);
    { MakeObj() is TFoo: the owned (+1) object is parked and released once
      the test is made -- it leaked }
    if Self.IsOwnedClassOperand(TIsExpr(AExpr).Obj) then
      EmitPushX0();
    EmitTypeinfoAddrDesc('x1', TIsExpr(AExpr).ResolvedTargetType,
      TIsExpr(AExpr).TypeName);
    if (TIsExpr(AExpr).ResolvedTargetType <> nil) and
       (TIsExpr(AExpr).ResolvedTargetType.Kind = tyInterface) then
      EmitCallSym('_ImplementsInterface')
    else
      EmitCallSym('_IsInstance');
    if Self.IsOwnedClassOperand(TIsExpr(AExpr).Obj) then
      Self.EmitReleaseParkedClass();
    Exit;
  end;
  if (AExpr is TAsExpr) and (AExpr.ResolvedType <> nil) and
     (AExpr.ResolvedType.Kind = tyClass) then
  begin
    { X as TFoo (class-to-class): checked downcast — raise on mismatch,
      result is the original pointer }
    CondName := NewLabel('asok');
    Self.EmitExprToX0(TAsExpr(AExpr).Obj);
    EmitPushX0();
    EmitTypeinfoAddrDesc('x1', AExpr.ResolvedType, TAsExpr(AExpr).TypeName);
    EmitCallSym('_IsInstance');
    Self.Emit(Format(#9'cbnz x0, %s', [CondName]));
    EmitRaiseInvalidCast();
    Self.Emit(CondName + ':');
    EmitPopTo('x0');
    Exit;
  end;
  if (AExpr is TNegExpr) and (TNegExpr(AExpr).LoweredCall <> nil) then
  begin
    Self.EmitExprToX0(TNegExpr(AExpr).LoweredCall);
    Exit;
  end;
  if AExpr is TNegExpr then
  begin
    { -Expr: a 64-bit neg, bit-identical to the 0 - Expr subtraction it
      replaced.  A float-typed negation reaching here is materialised as
      its bit pattern. }
    if IsFloatExpr(AExpr) then
    begin
      Self.EmitExprToD0(AExpr);
      Self.Emit(#9'fmov x0, d0');
      Exit;
    end;
    Self.EmitExprToX0(TNegExpr(AExpr).Expr);
    Self.Emit(#9'neg x0, x0');
    Exit;
  end;
  if AExpr is TNotExpr then
  begin
    Self.EmitExprToX0(TNotExpr(AExpr).Expr);
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tyBoolean) then
    begin
      Self.Emit(#9'cmp x0, #0');
      Self.Emit(#9'cset x0, eq');
    end
    else
    begin
      { bitwise NOT: eor with all-ones (no mvn/orn in the assembler) }
      Self.Emit(#9'movn x1, #0');
      Self.Emit(#9'eor x0, x0, x1');
      { not keeps its operand's type: re-extend from that width }
      if (AExpr.ResolvedType <> nil) and
         not (AExpr.ResolvedType.Kind in [tyInt64, tyUInt64]) then
        Self.EmitNarrowX0(AExpr.ResolvedType);
    end;
    Exit;
  end;
  if AExpr is TDerefExpr then
  begin
    { P^: the pointer value is the address; aggregates stay as addresses
      (field access / assignment work with record addresses), scalars
      load through with the pointee's width }
    if not ((AExpr.ResolvedType <> nil) and
            (AExpr.ResolvedType.Kind in [tyRecord, tyStaticArray])) and
       IsPromotedLeaf(TDerefExpr(AExpr).Expr) then
    begin
      { through a promoted pointer: its register is the base }
      EmitElemLoadFrom(PromotedLeafReg(TDerefExpr(AExpr).Expr),
        AExpr.ResolvedType);
      Exit;
    end;
    Self.EmitExprToX0(TDerefExpr(AExpr).Expr);
    if not ((AExpr.ResolvedType <> nil) and
            (AExpr.ResolvedType.Kind in [tyRecord, tyStaticArray])) then
      EmitElemLoad(AExpr.ResolvedType);
    Exit;
  end;
  if (AExpr is TAddrOfExpr) and
     (TAddrOfExpr(AExpr).Expr is TFieldAccessExpr) and
     TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).IsClassVarRead then
  begin
    { @TFoo.StaticVar: its storage IS the shared global slot }
    EmitDroppedRecv(TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).Base);
    EmitSlotAddr('x0', TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).ClassVarEmitName);
    Exit;
  end;
  if AExpr is TAddrOfExpr then
  begin
    if TAddrOfExpr(AExpr).ResolvedFreeRoutine <> nil then
    begin
      { @Routine: the code address of a standalone routine.  An external
        one may live in a dylib, whose address only dyld knows: it is read
        from a GOT slot (the linker relaxes the load to an add when the
        image defines the symbol after all). }
      if TMethodDecl(TAddrOfExpr(AExpr).ResolvedFreeRoutine).IsExternal then
      begin
        Self.Emit(Format(#9'adrp x0, %s@GOTPAGE',
          [RoutineSym(TMethodDecl(TAddrOfExpr(AExpr).ResolvedFreeRoutine),
            '')]));
        Self.Emit(Format(#9'ldr x0, [x0, %s@GOTPAGEOFF]',
          [RoutineSym(TMethodDecl(TAddrOfExpr(AExpr).ResolvedFreeRoutine),
            '')]));
        Exit;
      end;
      Self.Emit(Format(#9'adrp x0, %s@PAGE',
        [RoutineSym(TMethodDecl(TAddrOfExpr(AExpr).ResolvedFreeRoutine),
          '')]));
      Self.Emit(Format(#9'add x0, x0, %s@PAGEOFF',
        [RoutineSym(TMethodDecl(TAddrOfExpr(AExpr).ResolvedFreeRoutine),
          '')]));
      Exit;
    end;
    { @Const, @Const[I] of an array constant, one of a class included: the
      address of its data blob }
    if (TAddrOfExpr(AExpr).Expr is TIdentExpr) and
       (TIdentExpr(TAddrOfExpr(AExpr).Expr).ConstArraySymbol <> '') then
    begin
      EmitRecIdentAddr('x0', TIdentExpr(TAddrOfExpr(AExpr).Expr));
      Exit;
    end;
    if (TAddrOfExpr(AExpr).Expr is TFieldAccessExpr) and
       (TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).ConstArraySymbol <> '') then
    begin
      EmitMemberConstArrayAddrToX0(TFieldAccessExpr(TAddrOfExpr(AExpr).Expr));
      Exit;
    end;
    if (TAddrOfExpr(AExpr).Expr is TIdentExpr) and
       (TIdentExpr(TAddrOfExpr(AExpr).Expr).ParamMode <> pmVar) then
    begin
      { @IntfVar: an interface variable is a 16-byte (obj, itab) pair.  A
        frame local / parameter is ONE contiguous block (AddIntfLocal) and a
        Self field sits inline, so the pair's address is the obj slot's
        address (EmitRecIdentAddr: slot, Self field or capture).  A GLOBAL's
        two halves are emitted as one contiguous 16-byte block too (the
        _itab label sits inside it), so &G is the fat value's address. }
      if (TAddrOfExpr(AExpr).Expr.ResolvedType <> nil) and
         (TAddrOfExpr(AExpr).Expr.ResolvedType.Kind = tyInterface) then
      begin
        EmitRecIdentAddr('x0', TIdentExpr(TAddrOfExpr(AExpr).Expr));
        Exit;
      end;
      { a bare FIELD of Self inside a method: Self + the field's offset (there
        is no slot of that name) }
      if TIdentExpr(TAddrOfExpr(AExpr).Expr).IsImplicitSelf and
         (TIdentExpr(TAddrOfExpr(AExpr).Expr).ImplicitFieldInfo <> nil) then
      begin
        EmitLoadSlot('x0', 'Self');
        EmitAddSubImm('add', 'x0', 'x0',
          TFieldInfo(TIdentExpr(TAddrOfExpr(AExpr).Expr).ImplicitFieldInfo).Offset);
        Exit;
      end;
      { a captured variable: '_cap.<Name>' already holds its address }
      if IsCaptured(TIdentExpr(TAddrOfExpr(AExpr).Expr).Name) then
      begin
        EmitLoadSlot('x0', '_cap.' + TIdentExpr(TAddrOfExpr(AExpr).Expr).Name);
        Exit;
      end;
      EmitSlotAddr('x0', TIdentExpr(TAddrOfExpr(AExpr).Expr).Name);
      Exit;
    end;
    if (TAddrOfExpr(AExpr).Expr is TFieldAccessExpr) and
       TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).IsCharAccess and
       (TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).PropIndexExpr <> nil) then
    begin
      { @Rec.S[I] / @Obj.S[I] -- a byte of a string FIELD (the index is
        folded into the field access) }
      EmitStrByteAddrToX0(TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).PropIndexExpr,
        nil, TFieldAccessExpr(TAddrOfExpr(AExpr).Expr),
        TAddrOfExpr(AExpr).BorrowedStr);
      Exit;
    end;
    if (TAddrOfExpr(AExpr).Expr is TFieldAccessExpr) and
       (TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).FieldInfo <> nil) and
       TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).IsArrayAccess then
    begin
      { @Obj.Arr[I] / @Self.Arr[I] / @Rec.Arr[I] — address of an array-field
        ELEMENT (the field access carries IsArrayAccess + PropIndexExpr) }
      EmitFieldElemAddr(TFieldAccessExpr(TAddrOfExpr(AExpr).Expr));
      Exit;
    end;
    if (TAddrOfExpr(AExpr).Expr is TFieldAccessExpr) and
       (TFieldAccessExpr(TAddrOfExpr(AExpr).Expr).FieldInfo <> nil) then
    begin
      { @Rec.Field / @P^.Field / @Obj.Field / @A.B.Field / @FRec.Field: the
        field's address, composed exactly as every record-address consumer
        composes it (var-param class bases dereferenced, an owned transient
        class base deferred to the statement end) }
      EmitRecFieldAddrToX0(TFieldAccessExpr(TAddrOfExpr(AExpr).Expr));
      Exit;
    end;
    if (TAddrOfExpr(AExpr).Expr is TStringSubscriptExpr) and
       (TStringSubscriptExpr(TAddrOfExpr(AExpr).Expr).StrExpr.ResolvedType
          <> nil) then
    begin
      { @Arr[I] — the element address the subscript emitters compute }
      case TStringSubscriptExpr(TAddrOfExpr(AExpr).Expr).StrExpr
             .ResolvedType.Kind of
        tyStaticArray:
        begin
          EmitStaticElemAddr(
            TStringSubscriptExpr(TAddrOfExpr(AExpr).Expr));
          Exit;
        end;
        tyDynArray, tyOpenArray:
        begin
          EmitDynElemAddr(TStringSubscriptExpr(TAddrOfExpr(AExpr).Expr));
          Exit;
        end;
        tyString:
        begin
          { @S[I] -- a byte of a string variable or field }
          EmitStrByteAddrToX0(
            TStringSubscriptExpr(TAddrOfExpr(AExpr).Expr).IndexExpr,
            TStringSubscriptExpr(TAddrOfExpr(AExpr).Expr).StrExpr, nil,
            TAddrOfExpr(AExpr).BorrowedStr);
          Exit;
        end;
        tyPChar:
        begin
          Self.EmitExprToX0(
            TStringSubscriptExpr(TAddrOfExpr(AExpr).Expr).IndexExpr);
          EmitPushX0();
          Self.EmitExprToX0(
            TStringSubscriptExpr(TAddrOfExpr(AExpr).Expr).StrExpr);
          EmitPopTo('x1');
          Self.Emit(#9'add x0, x0, x1');
          Exit;
        end;
      else
        { any other base takes the general address path below }
      end;
    end;
    { @V where V is a var / out parameter: its slot already holds the
      caller's variable address (net.sockets FillSockAddr(var AAddr) passes
      @AAddr on); a captured var parameter's storage holds that address }
    if (TAddrOfExpr(AExpr).Expr is TIdentExpr) and
       (TIdentExpr(TAddrOfExpr(AExpr).Expr).ParamMode = pmVar) then
    begin
      if IsCaptured(TIdentExpr(TAddrOfExpr(AExpr).Expr).Name) then
      begin
        EmitLoadSlot('x0', '_cap.' + TIdentExpr(TAddrOfExpr(AExpr).Expr).Name);
        Self.Emit(#9'ldr x0, [x0]');
      end
      else
        EmitLoadSlot('x0', TIdentExpr(TAddrOfExpr(AExpr).Expr).Name);
      Exit;
    end;
    { @P^ is just the pointer value P }
    if TAddrOfExpr(AExpr).Expr is TDerefExpr then
    begin
      Self.EmitExprToX0(TDerefExpr(TAddrOfExpr(AExpr).Expr).Expr);
      Exit;
    end;
    InternalError('address-of an operand the front end does not admit', AExpr);
  end;
  if AExpr is TSupportsExpr then
  begin
    { Supports(Obj, IFoo): non-nil itab in the impllist chain.  The
      3-arg form populates the out-var's fat pointer on success and
      leaves it UNTOUCHED on failure (QBE parity). }
    { An OWNED object (Supports(MakeObj(), IFoo)) is released after the test;
      with an out-var, a hit hands the +1 to the out-var instead. }
    Owned := ArcExprOwnsRef(TSupportsExpr(AExpr).Obj);
    if TSupportsExpr(AExpr).OutVarName = '' then
    begin
      Self.EmitExprToX0(TSupportsExpr(AExpr).Obj);
      if Owned then
        EmitPushX0();
      EmitTypeinfoAddrDesc('x1', TSupportsExpr(AExpr).ResolvedIntfType,
      IntfRefName(TSupportsExpr(AExpr).ResolvedIntfType, TSupportsExpr(AExpr).IntfTypeName));
      EmitCallSym('_GetItab');
      Self.Emit(#9'cmp x0, #0');
      Self.Emit(#9'cset x0, ne');
      if Owned then
        EmitReleaseParkedClass();
      Exit;
    end;
    Self.EmitExprToX0(TSupportsExpr(AExpr).Obj);
    EmitPushX0();                                    { [obj] }
    EmitTypeinfoAddrDesc('x1', TSupportsExpr(AExpr).ResolvedIntfType,
      IntfRefName(TSupportsExpr(AExpr).ResolvedIntfType, TSupportsExpr(AExpr).IntfTypeName));
    EmitCallSym('_GetItab');
    EmitPushX0();                                    { [obj][itab] }
    CondName := NewLabel('supno');
    Lit := NewLabel('supend');
    Self.Emit(Format(#9'cbz x0, %s', [CondName]));
    EmitPopTo('x0');
    EmitStoreSlot('x0', TSupportsExpr(AExpr).OutVarName + '.itab');
    if not Owned then
    begin
      Self.Emit(#9'ldr x0, [sp]');
      EmitCallSym('_ClassAddRef');
    end;
    EmitArcSwapSlot(TSupportsExpr(AExpr).OutVarName, '_ClassRelease');
    Self.Emit(#9'movz x0, #1');
    Self.Emit(Format(#9'b %s', [Lit]));
    Self.Emit(CondName + ':');
    if Owned then
    begin
      Self.Emit(#9'ldr x0, [sp, #16]');            { the owned obj }
      EmitCallSym('_ClassRelease');
    end;
    Self.Emit(#9'add sp, sp, #32');
    Self.Emit(#9'movz x0, #0');
    Self.Emit(Lit + ':');
    Exit;
  end;
  if (AExpr is TArrayLiteralExpr) and (AExpr.ResolvedType <> nil) and
     (AExpr.ResolvedType.Kind = tyDynArray) then
  begin
    EmitDynArrayLiteral(TArrayLiteralExpr(AExpr));
    Exit;
  end;
  if (AExpr is TArrayLiteralExpr) and (AExpr.ResolvedType <> nil) and
     (AExpr.ResolvedType.Kind = tySet) then
  begin
    if TSetTypeDesc(AExpr.ResolvedType).IsJumbo() then
    begin
      { A jumbo literal builds its bitmap in a slot and yields its ADDRESS in
        x0 — the same value shape a jumbo set variable evaluates to, so the
        consumer needs no special case. }
      EmitJumboSetLiteral(TArrayLiteralExpr(AExpr));
      Exit;
    end;
    EmitSmallSetLiteral(TArrayLiteralExpr(AExpr));
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsConstant and
     (TFieldAccessExpr(AExpr).ConstArraySymbol <> '') then
  begin
    { TypeName.ConstArray[I] / bare TypeName.ConstArray: the semantic pass
      folds the subscript into the node (PropIndexExpr) and names the data
      blob (ConstArraySymbol) -- element load, or the blob's address }
    FA := TFieldAccessExpr(AExpr);
    EmitMemberConstArrayAddrToX0(FA);
    { a float element loads as its bit pattern, the integer-context
      contract for floats (EmitExprToD0's field arm moves it to d0).  A row
      of a multi-dimensional const (TK.KG[I, J]: the outer subscript is
      folded here) is an aggregate, so its value is its address }
    if (FA.PropIndexExpr <> nil) and (FA.ConstArrayType <> nil) and
       not (TStaticArrayTypeDesc(FA.ConstArrayType).ElementType.Kind in
         [tyStaticArray, tyRecord]) then
      EmitElemLoad(TStaticArrayTypeDesc(FA.ConstArrayType).ElementType);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsConstant then
  begin
    { TypeName.ConstName — folded by the semantic pass }
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tyString) then
    begin
      Idx := FStrLits.IndexOf(TFieldAccessExpr(AExpr).ConstString);
      if Idx < 0 then
        Idx := FStrLits.Add(TFieldAccessExpr(AExpr).ConstString);
      Self.Emit(Format(#9'adrp x0, __s.n%d@PAGE', [Idx]));
      Self.Emit(Format(#9'add x0, x0, __s.n%d@PAGEOFF', [Idx]));
      Self.Emit(Format(#9'add x0, x0, #%d', [STR_LIT_HDR]));
      Exit;
    end;
    EmitIntLiteral('x0', TFieldAccessExpr(AExpr).ConstValue);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (TFieldAccessExpr(AExpr).FieldInfo.TypeDesc <> nil) and
     (TFieldAccessExpr(AExpr).FieldInfo.TypeDesc.Kind = tyRecord) and
     (TFieldAccessExpr(AExpr).PropRead = nil) and
     (not TFieldAccessExpr(AExpr).IsMethodCall) and
     (not TFieldAccessExpr(AExpr).IsConstant) and
     ((TFieldAccessExpr(AExpr).Base = nil) or
      TFieldAccessExpr(AExpr).IsClassAccess) then
  begin
    { a RECORD-typed field of a class instance, of Self, or of a named record
      (Obj.Rec, Self.Rec, bare Rec inside a method, R.Rec) yields the
      sub-record's ADDRESS -- the value of a record IS its address, as for the
      record-field arm further down.  The receiver of Self.Date.ToString()
      inside a record method, and of Box.R.Sum() on a class, both arrive here;
      the scalar-only arms below would otherwise reject the record type. }
    EmitRecFieldAddrToX0(TFieldAccessExpr(AExpr));
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).Base <> nil) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     TFieldAccessExpr(AExpr).IsClassAccess and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { chained field read A.B.C: the base expression yields the instance
      pointer.  An OWNED transient base (a call result, +1) is kept across
      the field load and released after — the loaded scalar field value
      survives the release; an interface field's itab half (x1) is parked
      with it. }
    if not IsScalarFieldValue(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc) then
      InternalError('read of an aggregate field as a scalar value', AExpr);
    if ArcExprOwnsRef(TFieldAccessExpr(AExpr).Base) then
    begin
      { The base is an owned +1 transient; releasing it runs its
        _FieldCleanup, which releases the base's own fields -- so a managed
        field value read out of it (a class reference, a string, a dyn
        array) is BORROWED from an object about to die.  The base release
        is therefore DEFERRED to the end of the enclosing leaf statement
        (BUG-048): the value stays live until the statement's store / use
        has run, and the deferred release then balances the transient's +1
        with no leak (the read result is borrowed -- ArcExprOwnsRef is False
        for a plain field read -- so pinning it would leak).
        Every field kind takes this path.  Strings and dyn arrays used to be
        released inline on the theory that "string fields are typically
        immortal literals": S := MkObj().S and D := MkObj().D read freed
        storage (garbage, then a crash) whenever the value was computed. }
      Self.EmitExprToX0(TFieldAccessExpr(AExpr).Base);
      EmitPushX0();                    { [base] }
      if TFieldAccessExpr(AExpr).FieldInfo.Offset <> 0 then
        Self.Emit(Format(#9'add x0, x0, #%d',
          [TFieldAccessExpr(AExpr).FieldInfo.Offset]));
      EmitElemLoad(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
      { [base][fieldval] -- both parked on the stack across the defer so no
        volatile register has to survive the slot spill (clobbers x9); an
        interface value is the x0/x1 pair }
      if TFieldAccessExpr(AExpr).FieldInfo.TypeDesc.Kind = tyInterface then
        Self.Emit(#9'stp x0, x1, [sp, #-16]!')
      else
        EmitPushX0();
      Self.Emit(#9'ldr x0, [sp, #16]'); { x0 = owned transient base }
      { EVERY statement is flush-bracketed (BUG-049), so a deferred base is
        always released -- no context leaks }
      DeferNativeClassRelease();        { spill base -> _pendrel slot }
      if TFieldAccessExpr(AExpr).FieldInfo.TypeDesc.Kind = tyInterface then
        Self.Emit(#9'ldp x0, x1, [sp], #16')
      else
        EmitPopTo('x0');                { fieldval }
      Self.Emit(#9'add sp, sp, #16');   { drop base }
      Exit;
    end;
    Self.EmitExprToX0(TFieldAccessExpr(AExpr).Base);
    if TFieldAccessExpr(AExpr).FieldInfo.Offset <> 0 then
      Self.Emit(Format(#9'add x0, x0, #%d',
        [TFieldAccessExpr(AExpr).FieldInfo.Offset]));
    EmitElemLoad(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).Base = nil) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (TFieldAccessExpr(AExpr).IsClassAccess or
      TFieldAccessExpr(AExpr).IsImplicitSelf) and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { instance field read: the base is a POINTER — Obj's slot value, or
      Self for a bare field name inside a method }
    if not IsScalarFieldValue(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc) then
      InternalError('read of an aggregate field as a scalar value', AExpr);
    if TFieldAccessExpr(AExpr).IsImplicitSelf then
      EmitLoadSlot('x0', 'Self')
    else
      { through a capture; a var-param class base derefs once more }
      EmitInstBase('x0', TFieldAccessExpr(AExpr).RecordName,
        TFieldAccessExpr(AExpr).IsVarParam, nil);
    { Step across the intermediate field (Self.FIntermediate.Member): add its
      offset for an embedded record, or deref it for a class reference.  A
      record intermediate was the tokeniser's FToken.SubField (2026-07-23);
      a class intermediate is Self.FScopeStack.Count and needs the load. }
    EmitImplicitBaseStep('x0', TFieldAccessExpr(AExpr).ImplicitBaseInfo);
    if TFieldAccessExpr(AExpr).FieldInfo.Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0',
        TFieldAccessExpr(AExpr).FieldInfo.Offset);
    EmitElemLoad(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).Base is TDerefExpr) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (not TFieldAccessExpr(AExpr).IsClassAccess) and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { P^.Field: the deref of a record pointer IS the record address —
      load the field at its offset, width by field kind }
    Self.EmitExprToX0(TFieldAccessExpr(AExpr).Base);
    if TFieldAccessExpr(AExpr).FieldInfo.Offset <> 0 then
      Self.Emit(Format(#9'add x0, x0, #%d',
        [TFieldAccessExpr(AExpr).FieldInfo.Offset]));
    EmitElemLoad(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).Base = nil) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (not TFieldAccessExpr(AExpr).IsImplicitSelf) and
     (not TFieldAccessExpr(AExpr).IsClassAccess) and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { plain Rec.Field read of a local/global/var-param record }
    if not IsScalarFieldValue(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc) then
      InternalError('read of an aggregate field as a scalar value', AExpr);
    { TRUE var/out record → one deref; by-value record param / local / global
      → EmitSlotAddr; a captured record through its '_cap.' slot.  A by-value
      record param is IsVarParam=True too (records pass by reference), so
      EmitRecordBaseAddr keeps them apart -- IsVarParam alone dereferenced a
      captured by-value record's first word as its address (a segfault). }
    EmitRecordBaseAddr('x9', TFieldAccessExpr(AExpr).RecordName,
      TFieldAccessExpr(AExpr).IsVarParam);
    if TFieldAccessExpr(AExpr).FieldInfo.Offset <> 0 then
      Self.Emit(Format(#9'add x9, x9, #%d',
        [TFieldAccessExpr(AExpr).FieldInfo.Offset]));
    Self.Emit(#9'mov x0, x9');
    EmitElemLoad(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).Base is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).Base.ResolvedType <> nil) and
     (TFieldAccessExpr(AExpr).Base.ResolvedType.Kind = tyRecord) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { field of a RECORD-VALUED field access (FTok.Token.TextStart):
      compute the inner record's address, then load at the outer offset }
    if not IsScalarFieldValue(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc) then
      InternalError('read of an aggregate field as a scalar value', AExpr);
    RecTmp := '';
    if RecordPropRead(TFieldAccessExpr(AExpr).Base) <> nil then
      { O.T.V: the getter's value, materialised into a temp that owns its
        fields -- dismantled after the load, like a record call's }
      RecTmp := EmitRecPropToTemp(
        RecordPropRead(TFieldAccessExpr(AExpr).Base))
    else if IsRecordCallArg(TFieldAccessExpr(AExpr).Base) then
      { TFoo.StaticProp.V: a static getter's value, the same way }
      RecTmp := EmitRecCallToRretSlot(TFieldAccessExpr(AExpr).Base)
    else
      EmitRecFieldAddrToX0(TFieldAccessExpr(TFieldAccessExpr(AExpr).Base));
    if TFieldAccessExpr(AExpr).FieldInfo.Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0',
        TFieldAccessExpr(AExpr).FieldInfo.Offset);
    EmitElemLoad(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    if RecTmp <> '' then
      EmitRecCallFieldReadCleanup(
        TRecordTypeDesc(TFieldAccessExpr(AExpr).Base.ResolvedType), RecTmp,
        TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).Base <> nil) and
     IsRecordCallArg(TFieldAccessExpr(AExpr).Base) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { field of a record-RETURNING CALL (HostTarget().OS): materialise the
      record into a scratch, then load the field at its offset }
    if not IsScalarFieldValue(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc) then
      InternalError('read of an aggregate field as a scalar value', AExpr);
    RecTmp := EmitRecCallToRretSlot(TFieldAccessExpr(AExpr).Base);
    if TFieldAccessExpr(AExpr).FieldInfo.Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0',
        TFieldAccessExpr(AExpr).FieldInfo.Offset);
    EmitElemLoad(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    EmitRecCallFieldReadCleanup(
      TRecordTypeDesc(TFieldAccessExpr(AExpr).Base.ResolvedType), RecTmp,
      TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).Base is TStringSubscriptExpr) and
     (TFieldAccessExpr(AExpr).Base.ResolvedType <> nil) and
     (TFieldAccessExpr(AExpr).Base.ResolvedType.Kind = tyRecord) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { field of a subscripted RECORD element: A[I].Kind — the subscript
      emitters yield the element address, the field loads at its offset }
    if not IsScalarFieldValue(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc) then
      InternalError('read of an aggregate field as a scalar value', AExpr);
    RecTmp := '';
    if RecordPropRead(TFieldAccessExpr(AExpr).Base) <> nil then
      { L[I].Field on a default record property: the getter's value }
      RecTmp := EmitRecPropToTemp(
        RecordPropRead(TFieldAccessExpr(AExpr).Base))
    else
    case TStringSubscriptExpr(TFieldAccessExpr(AExpr).Base)
           .StrExpr.ResolvedType.Kind of
      tyStaticArray:
        EmitStaticElemAddr(
          TStringSubscriptExpr(TFieldAccessExpr(AExpr).Base));
      tyDynArray, tyOpenArray:
        EmitDynElemAddr(
          TStringSubscriptExpr(TFieldAccessExpr(AExpr).Base));
    else
      InternalError('field read on a non-array subscript base', AExpr);
    end;
    if TFieldAccessExpr(AExpr).FieldInfo.Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0',
        TFieldAccessExpr(AExpr).FieldInfo.Offset);
    EmitElemLoad(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    if RecTmp <> '' then
      EmitRecCallFieldReadCleanup(
        TRecordTypeDesc(TFieldAccessExpr(AExpr).Base.ResolvedType), RecTmp,
        TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (TFieldAccessExpr(AExpr).FieldInfo.TypeDesc <> nil) and
     (TFieldAccessExpr(AExpr).FieldInfo.TypeDesc.Kind = tyRecord) and
     (not TFieldAccessExpr(AExpr).IsClassAccess) and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { a RECORD-typed field access yields the ADDRESS of the sub-record (leg 24)
      — Rec.RecField / A.B where B is a record field.  This is what a further
      access (A.B.C) or a whole-record copy needs; the value of a record IS its
      address.  EmitRecFieldAddrToX0 recurses through a record intermediate
      base and adds the field offset. }
    EmitRecFieldAddrToX0(TFieldAccessExpr(AExpr));
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).Base <> nil) and
     (TFieldAccessExpr(AExpr).Base.ResolvedType <> nil) and
     (TFieldAccessExpr(AExpr).Base.ResolvedType.Kind = tyRecord) and
     (TFieldAccessExpr(AExpr).FieldInfo <> nil) and
     (TFieldAccessExpr(AExpr).PropRead = nil) and
     (not TFieldAccessExpr(AExpr).IsMethodCall) and
     (not TFieldAccessExpr(AExpr).IsClassAccess) and
     (not TFieldAccessExpr(AExpr).IsConstant) then
  begin
    { a field of any other record-valued base expression -- a record
      identifier carried as a Base node (the receiver of GS.Box.Bump(),
      GS a record global), P^, a var param: EmitRecAddrToX0 yields the
      record's address, the field loads at its offset }
    if not IsScalarFieldValue(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc) then
      InternalError('read of an aggregate field as a scalar value', AExpr);
    EmitRecAddrToX0(TFieldAccessExpr(AExpr).Base);
    if TFieldAccessExpr(AExpr).FieldInfo.Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0',
        TFieldAccessExpr(AExpr).FieldInfo.Offset);
    EmitElemLoad(TFieldAccessExpr(AExpr).FieldInfo.TypeDesc);
    Exit;
  end;
  InternalError('expression ' + AExpr.ClassName + ' in an integer context ' +
    '(every integer-valued form is lowered above)', AExpr);
end;

procedure TArm64Backend.DeferCastOperandRelease(AOperand: TASTExpr);
var
  T: TTypeDesc;
begin
  T := AOperand.ResolvedType;
  if T = nil then
    Exit;
  if T.Kind = tyString then
  begin
    { by refcount shape, as EmitStrDisposeX0: a +1 is released, an rc = 0
      transient retained first }
    if ArcExprOwnsRef(AOperand) then
      DeferNativeRelease('_StringRelease')
    else if ArcExprIsUnownedStrTransient(AOperand) then
    begin
      EmitPushX0();
      EmitCallSym('_StringAddRef');
      EmitPopTo('x0');
      DeferNativeRelease('_StringRelease');
    end;
  end
  else if (T.Kind = tyClass) and ArcExprOwnsRef(AOperand) then
    DeferNativeClassRelease();
end;

procedure TArm64Backend.EmitStrDisposeX0(AExpr: TASTExpr);
begin
  { dispose the string transient whose value is in x0, by refcount shape
    (docs/arc-string-transient-handover.adoc):
      rc = 1 (ArcExprOwnsRef, user routine results)  -> one Release
      rc = 0 (concat/built-in results)               -> AddRef THEN Release
    A bare release on an rc = 0 buffer drives it to -1 = IMMORTAL — a
    permanent leak the --debug tracker cannot see. }
  if ArcExprOwnsRef(AExpr) then
    EmitCallSym('_StringRelease')
  else if ArcExprIsUnownedStrTransient(AExpr) then
  begin
    EmitPushX0();
    EmitCallSym('_StringAddRef');
    EmitPopTo('x0');
    EmitCallSym('_StringRelease');
  end;
end;

function TArm64Backend.IsFloatExpr(AExpr: TASTExpr): Boolean;
begin
  Result := ((AExpr.ResolvedType <> nil) and AExpr.ResolvedType.IsFloat())
    or (AExpr is TFloatLiteral);
end;

procedure TArm64Backend.EmitFloatConstToD0(const ALit: string;
  ASingle: Boolean);
var
  Idx: Int;
begin
  { a folded float constant's source text, as a .rodata double addressed
    via an adrp/PAGEOFF pair -- the same pool as a TFloatLiteral }
  Idx := FFloatLits.IndexOf(ALit);
  if Idx < 0 then
    Idx := FFloatLits.Add(ALit);
  Self.Emit(Format(#9'adrp x9, __d.n%d@PAGE', [Idx]));
  Self.Emit(Format(#9'ldr d0, [x9, __d.n%d@PAGEOFF]', [Idx]));
  if ASingle then
  begin
    { the pool slot holds a double image of the literal; round to the
      declared Single precision so the value matches a Single load }
    Self.Emit(#9'fcvt s0, d0');
    Self.Emit(#9'fcvt d0, s0');
  end;
end;

procedure TArm64Backend.EmitExprToD0(AExpr: TASTExpr);
var
  BE: TBinaryExpr;
  IsS: Boolean;
  Idx: Int;
  Lit: string;
  RtlMathSym: string;
begin
  if AExpr is TFloatLiteral then
  begin
    { .rodata double constant addressed via an adrp/PAGEOFF pair — the
      AArch64 analogue of the x86-64 .LF label + movsd(%rip) }
    Lit := TFloatLiteral(AExpr).Value;
    Idx := FFloatLits.IndexOf(Lit);
    if Idx < 0 then
      Idx := FFloatLits.Add(Lit);
    Self.Emit(Format(#9'adrp x9, __d.n%d@PAGE', [Idx]));
    Self.Emit(Format(#9'ldr d0, [x9, __d.n%d@PAGEOFF]', [Idx]));
    Exit;
  end;
  if (AExpr is TIdentExpr) and TIdentExpr(AExpr).IsConstant and
     (AExpr.ResolvedType <> nil) and AExpr.ResolvedType.IsFloat() then
  begin
    { Float-typed named constant (const X = 6.28; ...): inline its literal
      value.  The const has no storage — ConstString holds the source
      text — so loading from a symbol named after it would reference an
      undefined label.  Same .rodata pool as a TFloatLiteral (mirrors the
      x86-64 arm of this rule). }
    EmitFloatConstToD0(TIdentExpr(AExpr).ConstString,
      AExpr.ResolvedType.Kind = tySingle);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsConstant and
     (TFieldAccessExpr(AExpr).ConstArraySymbol = '') and
     (AExpr.ResolvedType <> nil) and AExpr.ResolvedType.IsFloat() then
  begin
    { a float member const (TFoo.Ratio, Obj.Ratio): no storage either --
      inline its folded text like the named-constant arm above }
    EmitFloatConstToD0(TFieldAccessExpr(AExpr).ConstString,
      AExpr.ResolvedType.Kind = tySingle);
    Exit;
  end;
  if (AExpr is TIdentExpr) and TIdentExpr(AExpr).IsImplicitSelf and
     (TIdentExpr(AExpr).ImplicitFieldInfo <> nil) and IsFloatExpr(AExpr) then
  begin
    { bare float field inside a method — the X0 path loads the bit
      pattern through Self (symmetry rule: every TIdentExpr branch needs
      its implicit-Self twin).  A Single's pattern is 32 bits: moving it
      as a double read 1.5 as 0.0 }
    Self.EmitExprToX0(AExpr);
    if AExpr.ResolvedType.Kind = tySingle then
    begin
      Self.Emit(#9'fmov s0, w0');
      Self.Emit(#9'fcvt d0, s0');
    end
    else
      Self.Emit(#9'fmov d0, x0');
    Exit;
  end;
  if (AExpr is TIdentExpr) and IsFloatExpr(AExpr) and
     IsCaptured(TIdentExpr(AExpr).Name) then
  begin
    { a float captured from an enclosing routine: the bit pattern through
      its _cap. pointer (one deref further for a captured var param),
      loaded at the declared width }
    EmitCapturedLoad(TIdentExpr(AExpr));
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
    begin
      Self.Emit(#9'fmov s0, w0');
      Self.Emit(#9'fcvt d0, s0');
    end
    else
      Self.Emit(#9'fmov d0, x0');
    Exit;
  end;
  if (AExpr is TIdentExpr) and IsFloatExpr(AExpr) then
  begin
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
    begin
      { Single lives as a 4-byte value: load through s0 and widen (a var
        param's slot holds the caller's address) }
      if TIdentExpr(AExpr).ParamMode = pmVar then
        EmitLoadSlot('x9', TIdentExpr(AExpr).Name)
      else
        EmitSlotAddr('x9', TIdentExpr(AExpr).Name);
      Self.Emit(#9'ldr s0, [x9]');
      Self.Emit(#9'fcvt d0, s0');
      Exit;
    end;
    { reuse the slot machinery: load the 8-byte pattern into x0, move to d0 }
    EmitLoadSlot('x0', TIdentExpr(AExpr).Name);
    if TIdentExpr(AExpr).ParamMode = pmVar then
      Self.Emit(#9'ldr x0, [x0]');   { var param: slot holds the address }
    Self.Emit(#9'fmov d0, x0');
    Exit;
  end;
  if (AExpr is TStringSubscriptExpr) and IsFloatExpr(AExpr) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType <> nil) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind in
       [tyStaticArray, tyDynArray, tyOpenArray]) then
  begin
    { float array element (static, dynamic or open array): the integer path
      loads the bit pattern at the element's width }
    Self.EmitExprToX0(AExpr);
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
    begin
      Self.Emit(#9'str w0, [sp, #-16]!');
      Self.Emit(#9'ldr s0, [sp]');
      Self.Emit(#9'add sp, sp, #16');
      Self.Emit(#9'fcvt d0, s0');
    end
    else
      Self.Emit(#9'fmov d0, x0');
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).PropRead <> nil) and IsFloatExpr(AExpr) then
  begin
    { float property read: the getter leaves the value in d0 (or s0 for
      Single — widen) }
    EmitPropReadCall(TFieldAccessExpr(AExpr));
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
      Self.Emit(#9'fcvt d0, s0');
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and IsFloatExpr(AExpr) then
  begin
    { float field: load the bit pattern via the integer path.  A Single
      field arrives as 4 bytes in w0 — bounce it through the stack into
      s0 and widen (no fmov s,w encoding in the assembler yet). }
    Self.EmitExprToX0(AExpr);
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
    begin
      Self.Emit(#9'str w0, [sp, #-16]!');
      Self.Emit(#9'ldr s0, [sp]');
      Self.Emit(#9'add sp, sp, #16');
      Self.Emit(#9'fcvt d0, s0');
    end
    else
      Self.Emit(#9'fmov d0, x0');
    Exit;
  end;
  if AExpr is TMethodCallExpr then
  begin
    { float-returning method call: the integer emitter's method paths end
      at the call, with a Double already in d0 -- a Single comes back in s0
      and must be widened to honour the D0 contract (B.S(2) read the stale
      d0 instead: 0.0) }
    if TMethodCallExpr(AExpr).IsConstructorCall then
      InternalError('constructor call in a float context (a constructor ' +
        'yields a class)', AExpr);
    EmitMethodCallExpr(TMethodCallExpr(AExpr));
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
      Self.Emit(#9'fcvt d0, s0');
    Exit;
  end;
  if (AExpr is TInheritedCallExpr) and
     (TInheritedCallExpr(AExpr).ResolvedMethod <> nil) then
  begin
    { inherited F(..) returning a float: the static parent call with the
      current Self; a Single comes back in s0 }
    EmitLoadSlot('x0', 'Self');
    EmitPushX0();
    EmitCall(TMethodDecl(TInheritedCallExpr(AExpr).ResolvedMethod),
      TInheritedCallExpr(AExpr).Name, TInheritedCallExpr(AExpr).Args,
      '', True, VIRT_NONE);
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
      Self.Emit(#9'fcvt d0, s0');
    Exit;
  end;
  { Numeric type-cast Double(X) / Single(X) in a float context (leg 30): the
    name resolves to a TYPE, so the node is a TFuncCallExpr with ResolvedDecl
    = nil and one argument — it is a real conversion, NEVER a call/bit copy.
    Mirrors x86-64 (:6912) and QBE (:12964).  The D0 contract is "d0 holds a
    double", so when the cast TARGET is Single the value is rounded to single
    precision and widened again (EmitExprToD0As): the 32-bit rounding must
    actually happen — Double(Single(x)) must lose precision. }
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     (AExpr.ResolvedType <> nil) and
     { the name denotes a TYPE, as the semantic pass recorded: re-resolving
       it here missed a type local to a unit (an implementation-section
       alias), and an unlowered builtin still reaches the honest NotYet }
     TFuncCallExpr(AExpr).IsTypeCast and AExpr.ResolvedType.IsFloat() then
  begin
    Self.EmitExprToD0As(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]),
      AExpr.ResolvedType.Kind = tySingle);
    Exit;
  end;
  { Sqrt and a float Abs lower to the pure-Pascal runtime.math RTL, the
    same functions the x86-64 backend calls -- no libm/libSystem math
    anywhere.  (Sin, Ln, Exp, Power and the other transcendental functions
    are ordinary Math-unit routines bound to runtime.math by external
    name, so they reach codegen as calls.)  Both are double-only; the D0 contract is "d0 holds a
    double", so no Single narrowing happens here (the caller narrows when
    the expression type is Single).  EmitExprToD0OrConvert widens any
    Single/integer argument, and AAPCS64 passes/returns doubles in d0. }
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (TFuncCallExpr(AExpr).Args.Count = 1) then
  begin
    RtlMathSym := '';
    if IsBuiltinCall(TFuncCallExpr(AExpr), 'Sqrt') then
      RtlMathSym := '_BlaiseSqrtD'
    else if IsBuiltinCall(TFuncCallExpr(AExpr), 'Abs') and
            (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
            TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.IsFloat() then
      RtlMathSym := '_BlaiseFabs';
    if RtlMathSym <> '' then
    begin
      Self.EmitExprToD0OrConvert(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
      EmitCallSym(RtlMathSym);
      EmitSingleResultRounding(AExpr);
      Exit;
    end;
  end;
  if (AExpr is TFuncCallExpr) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'StrToDouble') and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) then
  begin
    { _StrToDouble(S): Double in d0.  An OWNED string argument (a concat or
      call result) is released after the call, with the result parked. }
    Self.EmitExprToX0(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    if ArcExprOwnsRef(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) then
    begin
      EmitPushX0();                           { [str] }
      EmitCallSym('_StrToDouble');
      Self.Emit(#9'str d0, [sp, #-16]!');     { [str][d0] }
      Self.Emit(#9'ldr x0, [sp, #16]');
      EmitCallSym('_StringRelease');
      Self.Emit(#9'ldr d0, [sp], #16');
      Self.Emit(#9'add sp, sp, #16');
    end
    else
      EmitCallSym('_StrToDouble');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsIndirectCall then
  begin
    { a call through a procedural / method-pointer / closure variable
      returning a float: the callee leaves its Double (or Single) result in
      d0 / s0.  A method pointer or closure is a fat value called through
      EmitFatPtrCall (which places float arguments in d registers); a plain
      procedural variable goes through the integer path's call. }
    if IsMethodPtrType(TTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType)) then
    begin
      { EmitProcVarAddr reaches a captured closure variable through its
        _cap. slot (a nested routine's or an anonymous method's) }
      EmitProcVarAddr('x9', TFuncCallExpr(AExpr).Name);
      EmitFatPtrCall('x9',
        TProceduralTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType),
        TFuncCallExpr(AExpr).Args);
    end
    else
      Self.EmitExprToX0(AExpr);
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
      Self.Emit(#9'fcvt d0, s0');
    Exit;
  end;
  if AExpr is TIndirectFuncCallExpr then
  begin
    { a float result comes back in d0 / s0 }
    EmitIndirectFuncCallExpr(TIndirectFuncCallExpr(AExpr));
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
      Self.Emit(#9'fcvt d0, s0');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsProcFieldCall then
  begin
    { Handler(X) inside a method, Handler a float-returning procedural
      FIELD of Self: the integer twin (EmitProcFieldCall) ends at the call,
      the result in d0 / s0 }
    Self.EmitExprToX0(AExpr);
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
      Self.Emit(#9'fcvt d0, s0');
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     TFuncCallExpr(AExpr).IsImplicitSelfMethod and
     (TFuncCallExpr(AExpr).ResolvedDecl <> nil) then
  begin
    { a float method called on Self without a receiver (Half(X) inside a
      method): the integer-context twin loads Self and dispatches through
      EmitMethodCallCommon, which picks the virtual slot; the Double / Single
      result is already in d0 / s0 }
    EmitLoadSlot('x0', 'Self');
    EmitMethodCallCommon(
      TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl),
      TFuncCallExpr(AExpr).Name, TFuncCallExpr(AExpr).Args);
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
      Self.Emit(#9'fcvt d0, s0');   { Single returns in s0 — widen }
    Exit;
  end;
  if AExpr is TFuncCallExpr then
  begin
    { every float builtin, type cast, indirect, procedural-field and
      implicit-Self call has its own arm above }
    if TFuncCallExpr(AExpr).IsImplicitSelfMethod or
       (TFuncCallExpr(AExpr).ResolvedDecl = nil) then
      InternalError('float call ' + TFuncCallExpr(AExpr).Name +
        ' has no float lowering', AExpr);
    EmitCall(TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl),
      TFuncCallExpr(AExpr).Name, TFuncCallExpr(AExpr).Args);
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
      Self.Emit(#9'fcvt d0, s0');   { Single returns in s0 — widen }
    { a Double-returning call leaves its result in d0 already }
    Exit;
  end;
  { Operator overloading: uSemantic normally REBINDS the owning slot to the
    synthesised call (AnalyseExprSlot), so a lowered operator reaches codegen
    as a plain TMethodCallExpr and every record/sret/ARC node-class test
    matches.  This guard is the belt-and-braces path for any slot not yet
    converted to the slot form — delegate to the general emitter rather than
    re-implementing the call here. }
  if (AExpr is TBinaryExpr) and (TBinaryExpr(AExpr).LoweredCall <> nil) then
  begin
    Self.EmitExprToD0(TBinaryExpr(AExpr).LoweredCall);
    Exit;
  end;
  if AExpr is TBinaryExpr then
  begin
    BE := TBinaryExpr(AExpr);
    { A Single operation is evaluated in single precision, as x86-64 does
      (addss/mulss) and as C does: every operand is a Single value, and the
      result is rounded to Single.  d0 keeps its double contract -- the
      operation itself runs in double, which for + - * / of two Single
      values rounded once to Single is bit-identical to the single-precision
      instruction (double carries more than 2 * 24 + 2 bits).  Rounding only
      when the value was finally stored let a Float32 expression differ
      between the ISAs in its last bit. }
    IsS := (BE.ResolvedType <> nil) and (BE.ResolvedType.Kind = tySingle);
    { int operands convert on the way in (scvtf) — mixed int/float exprs }
    Self.EmitExprToD0As(BE.Left, IsS);
    Self.Emit(#9'str d0, [sp, #-16]!');
    Self.EmitExprToD0As(BE.Right, IsS);
    Self.Emit(#9'fmov d1, d0');
    Self.Emit(#9'ldr d0, [sp], #16');
    case BE.Op of
      boAdd:   Self.Emit(#9'fadd d0, d0, d1');
      boSub:   Self.Emit(#9'fsub d0, d0, d1');
      boMul:   Self.Emit(#9'fmul d0, d0, d1');
      boSlash: Self.Emit(#9'fdiv d0, d0, d1');
      { float mod is C fmod, in the RTL: left in d0, right in d1, both
        Double; a Single result is exact and is rounded below (GH #266) }
      boMod:   EmitCallSym('_BlaiseFMod');
    else
      { the semantic pass types only + - * / and mod as a float }
      InternalError('float-typed binary operator ' + IntToStr(Ord(BE.Op)),
        AExpr);
    end;
    if IsS then
    begin
      Self.Emit(#9'fcvt s0, d0');
      Self.Emit(#9'fcvt d0, s0');
    end;
    Exit;
  end;
  if (AExpr is TNegExpr) and (TNegExpr(AExpr).LoweredCall <> nil) then
  begin
    Self.EmitExprToD0(TNegExpr(AExpr).LoweredCall);
    Exit;
  end;
  if AExpr is TNegExpr then
  begin
    { IEEE negation flips the sign bit: -(+0.0) is -0.0 and a NaN's sign
      flips too, where 0.0 - x gave +0.0.  d0 holds a Single as its exact
      double image, so one fneg serves both widths. }
    Self.EmitExprToD0OrConvert(TNegExpr(AExpr).Expr);
    Self.Emit(#9'fneg d0, d0');
    Exit;
  end;
  if AExpr is TDerefExpr then
  begin
    { P^ where the pointee is Double/Single: load through the pointer }
    Self.EmitExprToX0(TDerefExpr(AExpr).Expr);
    if (AExpr.ResolvedType <> nil) and
       (AExpr.ResolvedType.Kind = tySingle) then
    begin
      Self.Emit(#9'ldr s0, [x0]');
      Self.Emit(#9'fcvt d0, s0');
    end
    else
      Self.Emit(#9'ldr d0, [x0]');
    Exit;
  end;
  { an integer-typed operand reached the float emitter directly: convert
    it, as the x86-64 twin does (its consumer normally converts first) }
  if not IsFloatExpr(AExpr) then
  begin
    Self.EmitExprToD0OrConvert(AExpr);
    Exit;
  end;
  InternalError('float expression ' + AExpr.ClassName +
    ' has no float lowering', AExpr);
end;

procedure TArm64Backend.EmitSingleResultRounding(AExpr: TASTExpr);
begin
  { a Single-typed math builtin (Sqrt, Sin, ArcTan2 ...) runs in double; its
    result is a Single value, rounded as x86-64's cvtsd2ss / sqrtss leave it.
    Left unrounded in d0, a Single operation using it (Sqrt(D) * A) skipped
    the operand rounding -- a Single value is exact -- and differed from
    x86-64 in the last bit. }
  if (AExpr.ResolvedType <> nil) and (AExpr.ResolvedType.Kind = tySingle) then
  begin
    Self.Emit(#9'fcvt s0, d0');
    Self.Emit(#9'fcvt d0, s0');
  end;
end;

{ The smaller of the UInt64 in AReg (not x9) and High(Int64). }
procedure TArm64Backend.EmitClampToInt64(const AReg: string);
begin
  { set every bit when the top one is, then clear the top one }
  Self.Emit(Format(#9'asr x9, %s, #63', [AReg]));
  Self.Emit(Format(#9'orr %s, %s, x9', [AReg, AReg]));
  Self.Emit(Format(#9'lsl %s, %s, #1', [AReg, AReg]));
  Self.Emit(Format(#9'lsr %s, %s, #1', [AReg, AReg]));
end;

{ Convert the integer in x0, of type AType, to a float in s0 or d0. }
procedure TArm64Backend.EmitX0ToFloat(AType: TTypeDesc; ASingle: Boolean);
var
  Mnem: string;
begin
  { a UInt64 has its own conversion: scvtf reads one from 2^63 up as
    negative.  The narrower unsigned types are positive in x0. }
  if (AType <> nil) and (AType.Kind = tyUInt64) then
    Mnem := #9'ucvtf '
  else
    Mnem := #9'scvtf ';
  if ASingle then
    Self.Emit(Mnem + 's0, x0')
  else
    Self.Emit(Mnem + 'd0, x0');
end;

procedure TArm64Backend.EmitExprToS0(AExpr: TASTExpr);
begin
  { an integer is rounded to Single once: through Double, a wide one would
    be rounded twice }
  if IsFloatExpr(AExpr) then
  begin
    Self.EmitExprToD0(AExpr);
    Self.Emit(#9'fcvt s0, d0');
    Exit;
  end;
  Self.EmitExprToX0(AExpr);
  Self.EmitX0ToFloat(AExpr.ResolvedType, True);
end;

procedure TArm64Backend.EmitExprToD0As(AExpr: TASTExpr; ASingle: Boolean);
begin
  { an operand of a Single operation that is not itself a Single (an
    integer, a Double-typed literal or constant) takes Single precision
    first, as x86-64's cvtsi2ss / cvtsd2ss do; a Single value is exact }
  if not ASingle or
     ((AExpr.ResolvedType <> nil) and (AExpr.ResolvedType.Kind = tySingle)) then
  begin
    Self.EmitExprToD0OrConvert(AExpr);
    Exit;
  end;
  Self.EmitExprToS0(AExpr);
  Self.Emit(#9'fcvt d0, s0');
end;

procedure TArm64Backend.EmitExprToD0OrConvert(AExpr: TASTExpr);
begin
  if IsFloatExpr(AExpr) then
    EmitExprToD0(AExpr)
  else
  begin
    Self.EmitExprToX0(AExpr);
    Self.EmitX0ToFloat(AExpr.ResolvedType, False);
  end;
end;

{ ---- statements ---------------------------------------------------------- }

procedure TArm64Backend.EmitStmtList(AStmts: TObjectList);
var
  I: Int;
begin
  for I := 0 to AStmts.Count - 1 do
    Self.EmitStmt(TASTStmt(AStmts.Items[I]));
end;

procedure TArm64Backend.EmitStmt(AStmt: TASTStmt);
var
  Mark, SetMark, RMark: Int;
begin
  { Statement-scoped deferred-release boundary (BUG-048/BUG-049).  A class
    field read on an owned transient base spills that base to a _pendrel slot
    (see the field-read emitter) instead of releasing it inline (UAF) or
    pinning it (leak).  Bracketing EVERY statement flushes those deferred
    bases at the statement boundary, AFTER the borrowed field value has been
    consumed — so the leak is closed in every statement context (assignment,
    call argument, if-body, …), not just the four leaf-assignment kinds.
    Control-flow / compound statements recurse into EmitStmtBody -> EmitStmt
    for their own child leaves, each of which flushes its own; a LOOP
    condition additionally flushes per iteration inside its emitter (the
    single post-body flush here would only release the last iteration's
    deferred base). }
  Mark := FPendingRelCount;
  RMark := FRtmpBusy.Count;
  Self.DbgStmtLabel(AStmt);
  SetMark := FSetSlotsUsed;
  Self.EmitStmtBody(AStmt);
  FSetSlotsUsed := SetMark;
  Self.FlushNativePendingReleases(Mark);
  { the statement's record scratches are dead once its pending releases
    (which may name them) are flushed: a later statement reuses them }
  FreeRecScratch(RMark);
end;

procedure TArm64Backend.EmitStmtBody(AStmt: TASTStmt);
var
  MD: TMethodDecl;
  InhShim: TInheritedCallExpr;
  InhAsgn: TAssignment;
  Tmp: string;
begin
  { empty statement (bare ';' bodies — `while X do ;`, `if C then ;`):
    nothing to emit.  Without this guard the fallthrough NotYet derefs
    nil for the class name and the COMPILER segfaults. }
  if AStmt = nil then Exit;
  if AStmt is TCompoundStmt then
  begin
    EmitStmtList(TCompoundStmt(AStmt).Stmts);
    Exit;
  end;
  if AStmt is TAsmStmt then
  begin
    { verbatim inline-asm block — the text is already arm64 (asm routines
      in the RTL are guarded by the target OS define) }
    inherited Emit(TAsmStmt(AStmt).Code);
    Exit;
  end;
  if LoweredSetterCall(AStmt) <> nil then
  begin
    { a property write the semantic pass lowered to its setter call }
    EmitMethodCallStmt(LoweredSetterCall(AStmt));
    Exit;
  end;
  if LoweredCallStmt(AStmt) <> nil then
  begin
    { a call through a getter-backed procedural property, lowered to the
      call of the value the getter returns }
    Self.EmitStmt(LoweredCallStmt(AStmt));
    Exit;
  end;
  if AStmt is TAssignment then
  begin
    EmitAssignment(TAssignment(AStmt));
    Exit;
  end;
  if AStmt is TFieldAssignment then
  begin
    EmitFieldAssign(TFieldAssignment(AStmt));
    Exit;
  end;
  if AStmt is TProcCall then
  begin
    EmitProcCallStmt(TProcCall(AStmt));
    Exit;
  end;
  if AStmt is TMethodCallStmt then
  begin
    EmitMethodCallStmt(TMethodCallStmt(AStmt));
    Exit;
  end;
  if (AStmt is TExprCallStmt) and
     not (TExprCallStmt(AStmt).Call is TIndirectFuncCallExpr) then
  begin
    { Exec(Cmd); -- a builtin function as a statement (lowered by the
      semantic pass): evaluate it, then drop an owned managed result. }
    EmitDiscardedBuiltinCall(TExprCallStmt(AStmt).Call);
    Exit;
  end;
  if AStmt is TExprCallStmt then
  begin
    { L[I](args); / P^(args); / GetFn()(args);  An owned managed result
      nobody consumes is released -- an aggregate one by EmitFatPtrCall,
      which gives the discarded result a scratch of its own }
    EmitIndirectFuncCallExpr(TIndirectFuncCallExpr(TExprCallStmt(AStmt).Call));
    EmitDiscardedProcResult(TProceduralTypeDesc(
      TIndirectFuncCallExpr(TExprCallStmt(AStmt).Call).ResolvedProcType));
    Exit;
  end;
  if AStmt is TVarDeclStmt then
  begin
    EmitVarDeclStmt(TVarDeclStmt(AStmt));
    Exit;
  end;
  if AStmt is TInheritedCallStmt then
  begin
    { static dispatch to the parent implementation with the current Self.
      `inherited` resolving to NO parent body (TObject's default) is a
      no-op, matching the x86-64 backend. }
    if TInheritedCallStmt(AStmt).ResolvedMethod = nil then
      Exit;
    MD := TMethodDecl(TInheritedCallStmt(AStmt).ResolvedMethod);
    if (MD.ResolvedReturnType <> nil) and
       (MD.ResolvedReturnType.Kind = tyRecord) then
    begin
      { `inherited Make(N);` sets the override's Result -- exactly
        `Result := inherited Make(N)` (an sret function's Result is a local
        buffer copied out through x8 at exit).  Outside a function the
        result is discarded and its managed fields released. }
      InhShim := TInheritedCallExpr.Create();
      try
        InhShim.Name := TInheritedCallStmt(AStmt).Name;
        InhShim.Args := TInheritedCallStmt(AStmt).Args;
        InhShim.ResolvedMethod := MD;
        InhShim.ResolvedType := MD.ResolvedReturnType;
        InhShim.Line := AStmt.Line;
        InhShim.Col := AStmt.Col;
        if FFrame.ContainsKey('Result') then
          EmitRecCallToSlot(InhShim, 'Result',
            TRecordTypeDesc(MD.ResolvedReturnType), AStmt)
        else
        begin
          Tmp := EmitRecCallToRretSlot(InhShim);
          if not RecretManagedClean(TRecordTypeDesc(MD.ResolvedReturnType)) then
            EmitRecTempFieldReleases(TRecordTypeDesc(MD.ResolvedReturnType),
              Tmp, 0);
        end;
      finally
        InhShim.Args := nil;   { borrowed -- do not free }
        InhShim.Free();
      end;
      Exit;
    end;
    if (MD.ResolvedReturnType <> nil) and
       NeedsResultBuffer(MD.ResolvedReturnType) and
       (MD.ResolvedReturnType.Kind <> tyRecord) then
    begin
      { an interface, closure, static-array or jumbo-set result: inside the
        override it is
        `Result := inherited F(..)`, through the ordinary assignment and its
        ARC discipline; outside a function it is discarded and what the
        result owns (the obj half, the Env) is dropped }
      InhShim := TInheritedCallExpr.Create();
      InhAsgn := nil;
      try
        InhShim.Name := TInheritedCallStmt(AStmt).Name;
        InhShim.Args := TInheritedCallStmt(AStmt).Args;
        InhShim.ResolvedMethod := MD;
        InhShim.ResolvedType := MD.ResolvedReturnType;
        InhShim.Line := AStmt.Line;
        InhShim.Col := AStmt.Col;
        if FFrame.ContainsKey('Result') then
        begin
          InhAsgn := TAssignment.Create();
          InhAsgn.Line := AStmt.Line;
          InhAsgn.Col := AStmt.Col;
          InhAsgn.Name := 'Result';
          InhAsgn.ResolvedLhsType := MD.ResolvedReturnType;
          InhAsgn.Expr := InhShim;
          EmitAssignment(InhAsgn);
        end
        else if MD.ResolvedReturnType.Kind = tyInterface then
        begin
          if EmitIntfPairToX0X1(InhShim, MD.ResolvedReturnType) then
            EmitCallSym('_ClassRelease');
        end
        else if IsInlineBytesAgg(MD.ResolvedReturnType) then
          { the expression arm gives it a per-site x8 buffer and releases a
            managed array's elements at the statement end }
          Self.EmitExprToX0(InhShim)
        else
        begin
          if not EmitClosureResultToTemp(InhShim, Tmp) then
            InternalError('inherited closure-returning call', AStmt);
          if TProceduralTypeDesc(MD.ResolvedReturnType).IsReference then
          begin
            EmitSlotAddr('x9', Tmp);
            Self.Emit(#9'ldr x0, [x9, #8]');
            EmitCallSym('_ClassRelease');
          end;
        end;
      finally
        if InhAsgn <> nil then
        begin
          InhAsgn.Expr := nil;   { the shim is freed below }
          InhAsgn.Free();
        end;
        InhShim.Args := nil;   { borrowed -- do not free }
        InhShim.Free();
      end;
      Exit;
    end;
    EmitLoadSlot('x0', 'Self');
    EmitPushX0();
    EmitCall(MD, TInheritedCallStmt(AStmt).Name,
      TInheritedCallStmt(AStmt).Args, '', True, VIRT_NONE);
    { the statement form of `inherited F` sets Result: the parent's return
      value lands in the current Result slot (x86-64 / QBE parity) }
    if (MD.ResolvedReturnType <> nil) and
       (MD.ResolvedReturnType.Kind <> tyVoid) and
       not FFrame.ContainsKey('Result') then
    begin
      { outside a function the result is discarded -- there is no Result
        slot (the store fell back to a global symbol) -- and an owned one is
        released }
      if MD.ResolvedReturnType.IsString() then
        EmitCallSym('_StringRelease')
      else if MD.ResolvedReturnType.Kind = tyClass then
        EmitCallSym('_ClassRelease')
      else if MD.ResolvedReturnType.Kind = tyDynArray then
        EmitCallSym('_DynArrayRelease');
    end
    else if (MD.ResolvedReturnType <> nil) and
       (MD.ResolvedReturnType.Kind <> tyVoid) then
    begin
      if MD.ResolvedReturnType.Kind = tyDouble then
        EmitStoreSlot('d0', 'Result')
      else if MD.ResolvedReturnType.Kind = tySingle then
        EmitStoreSlot('s0', 'Result')
      else
        EmitStoreSlot('x0', 'Result');
    end;
    Exit;
  end;
  if AStmt is TIfStmt then
  begin
    EmitIf(TIfStmt(AStmt));
    Exit;
  end;
  if AStmt is TWhileStmt then
  begin
    PromoLoopEnter();
    try
      EmitWhile(TWhileStmt(AStmt));
    finally
      PromoLoopLeave();
    end;
    Exit;
  end;
  if AStmt is TRepeatStmt then
  begin
    PromoLoopEnter();
    try
      EmitRepeat(TRepeatStmt(AStmt));
    finally
      PromoLoopLeave();
    end;
    Exit;
  end;
  if AStmt is TCaseStmt then
  begin
    EmitCase(TCaseStmt(AStmt));
    Exit;
  end;
  if AStmt is TTryFinallyStmt then
  begin
    EmitTryFinally(TTryFinallyStmt(AStmt));
    Exit;
  end;
  if AStmt is TTryExceptStmt then
  begin
    EmitTryExcept(TTryExceptStmt(AStmt));
    Exit;
  end;
  if AStmt is TRaiseStmt then
  begin
    EmitRaise(TRaiseStmt(AStmt));
    Exit;
  end;
  if AStmt is TStaticSubscriptAssign then
  begin
    EmitStaticElemAssign(TStaticSubscriptAssign(AStmt));
    Exit;
  end;
  if AStmt is TForStmt then
  begin
    PromoLoopEnter();
    try
      EmitFor(TForStmt(AStmt));
    finally
      PromoLoopLeave();
    end;
    Exit;
  end;
  if AStmt is TForInStmt then
  begin
    { a record / interface enumerator loop was lowered to a while loop }
    if TForInStmt(AStmt).Lowered <> nil then
      Self.EmitStmt(TForInStmt(AStmt).Lowered)
    else
    begin
      PromoLoopEnter();
      try
        EmitForIn(TForInStmt(AStmt));
      finally
        PromoLoopLeave();
      end;
    end;
    Exit;
  end;
  if AStmt is TPointerWriteStmt then
  begin
    EmitPointerWrite(TPointerWriteStmt(AStmt));
    Exit;
  end;
  if AStmt is TExitStmt then
  begin
    EmitExit(TExitStmt(AStmt));
    Exit;
  end;
  if AStmt is TBreakStmt then
  begin
    if FBreakLbls.Count = 0 then
      InternalError('break outside a loop (the front end rejects it)',
        AStmt);
    EmitNonLocalLeave(FBreakLbls.Count,
      StrToInt(FLoopExcDepth.Strings[FLoopExcDepth.Count - 1]));
    Self.Emit(Format(#9'b %s', [FBreakLbls.Strings[FBreakLbls.Count - 1]]));
    Exit;
  end;
  if AStmt is TContinueStmt then
  begin
    if FContLbls.Count = 0 then
      InternalError('continue outside a loop (the front end rejects it)',
        AStmt);
    EmitNonLocalLeave(FContLbls.Count,
      StrToInt(FLoopExcDepth.Strings[FLoopExcDepth.Count - 1]));
    Self.Emit(Format(#9'b %s', [FContLbls.Strings[FContLbls.Count - 1]]));
    Exit;
  end;
  InternalError('statement ' + AStmt.ClassName + ' (every statement class ' +
    'is lowered above)', AStmt);
end;

procedure TArm64Backend.EmitPropReadCall(AFld: TFieldAccessExpr;
  const ASret: string);
var
  Held: Boolean;
  RecvFirst: Boolean;
begin
  { method-backed property read: a getter call on the receiver.  The value
    lands wherever the getter's return convention puts it (x0 for scalars,
    d0 for floats) — callers pick the register that matches the context.
    An indexed read calls getter(self, index). }
  if (AFld.PropRead.IndexParamName <> '') and (AFld.PropIndexExpr = nil) then
    InternalError('indexed property read without an index (the front end ' +
      'requires one)', AFld);
  if AFld.PropRead.IsStatic then
  begin
    { static property: the getter is a class-level routine — no receiver }
    if ASret <> '' then
      EmitSlotAddr('x8', ASret);
    Self.Emit(Format(#9'bl %s',
      [PropAccessorSym(AFld.PropOwnerType, AFld.PropOwnerDesc,
        AFld.PropRead.ReadMethod)]));
    Exit;
  end;
  if AFld.PropIndexExpr <> nil then
  begin
    { a string index is a single pointer-sized register value, passed borrowed
      like any string arg (leg 18) — same relaxation as the write path, mirrors
      x86-64 (:9256) / QBE which have no index-type guard. }
    if not (IsIntFam(AFld.PropIndexExpr.ResolvedType) or
            (AFld.PropIndexExpr is TIntLiteral) or
            ((AFld.PropIndexExpr.ResolvedType <> nil) and
             (AFld.PropIndexExpr.ResolvedType.Kind = tyString))) then
      InternalError('indexed property read with a non-integer index was not ' +
        'lowered to its getter call', AFld);
  end;
  { a receiver that runs code comes before the index, as in a method call; one
    that is only read is loaded after it }
  RecvFirst := (AFld.PropIndexExpr <> nil) and (AFld.Base <> nil) and
    ExprMayCall(AFld.Base);
  if (AFld.PropIndexExpr <> nil) and not RecvFirst then
  begin
    Self.EmitExprToX0(AFld.PropIndexExpr);
    { a key the caller owns (D[K()], a call's +1) is released at the
      statement end, as any borrowed argument (it leaked) }
    DeferCastOperandRelease(AFld.PropIndexExpr);
    EmitPushX0();
  end;
  { ---- receiver, in two stages ------------------------------------------
    STAGE 1 loads the object that HOLDS the receiver into x0; the three
    receiver forms differ only in how that object is reached.
    STAGE 2 steps from that object to the receiver itself, ONCE, for every
    form.

    Keeping stage 2 out of the branches is deliberate.  Each branch used to
    carry its own copy of the step, and each independently forgot it:
      2026-07-23  implicit Self  FUsedUnits.Strings[I] ran TStringList.Get on
                                the TParser
      2026-07-24  RecordName     Days via CD.ArrayElements[J]
      2026-07-25  chained base   Prog.Block.Decls[0] ran TObjectList.Get on the
                                TBlock — 46 crashing suites
                                (BUG-20260725-arm64-chained-indexed-prop-base)
    QBE has had none of the three because it applies the step once for all
    receiver forms (blaise.codegen.qbe.pas ~7075).  With the step hoisted here, a
    receiver form added later inherits it instead of becoming the fourth. }
  if AFld.Base <> nil then
  begin
    { chained receiver (A.B.Prop): the base expression yields the
      instance pointer }
    Self.EmitExprToX0(AFld.Base);
    { An OWNED transient base (Factory().Prop) carries a +1 nobody else will
      drop.  Hand that reference to a _pendrel slot: the release then happens
      at the enclosing statement's flush (every statement is flush-bracketed,
      BUG-049), which keeps the instance — and therefore any value the getter
      borrows from it — alive for the rest of the statement.  x0 is untouched
      by the frame store, so it stays the receiver.  This mirrors x86-64,
      which spills such a base to a _pendrel slot for field reads. }
    if ArcExprOwnsRef(AFld.Base) then
      DeferNativeClassRelease();
  end
  else if AFld.IsImplicitSelf then
    EmitLoadSlot('x0', 'Self')
  else if not EmitCapturedBase('x0', AFld.RecordName, True,
    AFld.IsVarParam) then
  begin
    { (a CAPTURED receiver lives in the closure env and is reached through
      its '_cap.' slot -- EmitCapturedBase above, in the declaring routine
      and in the closure alike: BUG-20261106-captured-property-getter) }
    EmitLoadSlot('x0', AFld.RecordName);
    { a TRUE var/out record slot holds the caller's ADDRESS — deref to the
      record before stepping into its field. }
    if AFld.IsVarParam then
      Self.Emit(#9'ldr x0, [x0]');
  end;
  { STAGE 2 — the getter's receiver is the intermediate FIELD that holds it
    (the list in R.Field[I] / A.B.Field[I] / Self.FField[I]), not the object
    stage 1 produced.  EmitImplicitBaseStep is the one correct step: it
    dereferences a class-typed field and merely advances past an EMBEDDED
    record one, where the open-coded `add offset` + unconditional `ldr` the
    other two branches used would have wrongly dereferenced record bytes.
    A bare default-property read on the object itself (L[I]) carries no field
    info and needs no step. }
  if AFld.IsImplicitSelf and (AFld.Base = nil) then
    EmitImplicitBaseStep('x0', AFld.ImplicitBaseInfo)
  else
    EmitImplicitBaseStep('x0', AFld.FieldInfo);
  { the getter runs on the receiver like any method: hold one the caller
    does not own (see RecvNameIsHeld) }
  if not FNoRecvHold and (AFld.PropOwnerDesc <> nil) and
     (AFld.PropOwnerDesc.Kind = tyClass) then
  begin
    if AFld.IsImplicitSelf and (AFld.Base = nil) then
      Held := AFld.ImplicitBaseInfo = nil
    else if AFld.FieldInfo <> nil then
      Held := False
    else if AFld.Base <> nil then
      Held := ArcExprOwnsRef(AFld.Base) or RecvExprIsHeld(AFld.Base)
    else
      Held := RecvNameIsHeld(AFld.RecordName, AFld.IsVarParam);
    if not Held then
      EmitHoldRecv();
  end;
  if RecvFirst then
  begin
    EmitPushX0();
    Self.EmitExprToX0(AFld.PropIndexExpr);
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
  end
  else if AFld.PropIndexExpr <> nil then
    EmitPopTo('x1');
  { a large record getter writes its Result through x8 }
  if ASret <> '' then
    EmitSlotAddr('x8', ASret);
  if AFld.PropAccessorVSlot >= 0 then
  begin
    Self.Emit(#9'ldr x9, [x0]');
    Self.Emit(Format(#9'ldr x9, [x9, #%d]',
      [(AFld.PropAccessorVSlot + 1) * 8]));
    Self.Emit(#9'blr x9');
  end
  else
    Self.Emit(Format(#9'bl %s',
      [PropAccessorSym(AFld.PropOwnerType, AFld.PropOwnerDesc,
        AFld.PropRead.ReadMethod)]));
end;

function TArm64Backend.RecordPropRead(AExpr: TASTExpr): TFieldAccessExpr;
var
  E: TASTExpr;
begin
  Result := nil;
  E := AExpr;
  if (E is TStringSubscriptExpr) and
     (TStringSubscriptExpr(E).IndexExpr = nil) then
    { the default-property form Obj[I]: a subscript wrapping the property
      read, whose PropIndexExpr carries the index }
    E := TStringSubscriptExpr(E).StrExpr;
  if (E is TFieldAccessExpr) and
     (TFieldAccessExpr(E).PropRead <> nil) and
     (E.ResolvedType <> nil) and
     (E.ResolvedType.Kind = tyRecord) then
    Result := TFieldAccessExpr(E);
end;

function TArm64Backend.EmitRecPropToTemp(AFld: TFieldAccessExpr): string;
var
  Shape: Int;
  Tmp: string;
begin
  { a record-typed property getter's value, materialised like a record
    call (EmitRecCallToRret): a per-site scratch, filled through x8 for the
    large shape or from x0/x1/d0.. for the register shapes }
  Tmp := TakeRecScratch(AFld.ResolvedType.RawSize());
  Shape := RecReturnShape(TRecordTypeDesc(AFld.ResolvedType));
  if Shape = 0 then
    EmitPropReadCall(AFld, Tmp)
  else
  begin
    EmitPropReadCall(AFld);
    EmitSlotAddr('x9', Tmp);
    EmitRecRegsStore(Shape, AFld.ResolvedType.RawSize());
  end;
  EmitSlotAddr('x0', Tmp);
  Result := Tmp;
end;

procedure TArm64Backend.EmitInterfaceAssign(AAsgn: TAssignment);
var
  Owned: Boolean;
begin
  { fat-pointer stores: the obj half co-owns the backing instance (retain
    on store unless the source owns a +1, release the old); the itab half
    is static rodata — never refcounted. }
  if AAsgn.IsWeakLhs then
  begin
    { weak interface: both halves go through _WeakAssignIntf, so that a
      load on another thread sees a pair that belongs together }
    if AAsgn.IsVarParam or (AAsgn.ImplicitSelfField <> nil) then
      InternalError('[Weak] interface assignment to a var parameter or ' +
        'field: [Weak] marks only variables here (a field is a field store)',
        AAsgn);
    { any interface source (a class value narrowed, an interface variable,
      field or call result) through the shared pair lowering.  The obj half
      is stored as a weak box; an OWNED obj (WI := MakeI()) is then
      released -- nothing else holds it, so it dies and the slot is nilled,
      as for a [Weak] class variable (P3-6) }
    Owned := EmitIntfPairToX0X1(AAsgn.Expr, AAsgn.ResolvedLhsType);
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');      { [obj, itab] }
    EmitSlotAddr('x0', AAsgn.Name);
    EmitWeakPairAssign();
    Self.Emit(#9'ldp x0, x1, [sp], #16');
    if Owned and not (AAsgn.Expr is TNilLiteral) then
      EmitCallSym('_ClassRelease');
    Exit;
  end;
  if AAsgn.IsUnretainedLhs then
  begin
    { [Unretained]: a plain store of both halves -- no retain of the new
      obj, no release of the old; an owned source has no other owner and is
      released once stored.  (A captured target took the address path in
      EmitAssignment.) }
    Owned := EmitIntfPairToX0X1(AAsgn.Expr, AAsgn.ResolvedLhsType);
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');      { [obj, itab] }
    EmitStoreSlot('x1', AAsgn.Name + '.itab');
    Self.Emit(#9'ldr x0, [sp]');
    EmitStoreSlot('x0', AAsgn.Name);
    Self.Emit(#9'ldp x0, x1, [sp], #16');
    if Owned and not (AAsgn.Expr is TNilLiteral) then
      EmitCallSym('_ClassRelease');
    Exit;
  end;
  if AAsgn.ImplicitSelfField <> nil then
  begin
    { FIntf := value inside a method: the pair is a field of Self }
    EmitInstBase('x0', 'Self', False);
    EmitPushX0();
    EmitIntfStoreStacked(TFieldInfo(AAsgn.ImplicitSelfField).Offset,
      AAsgn.Expr, AAsgn.ResolvedLhsType,
      TFieldInfo(AAsgn.ImplicitSelfField).IsWeak,
      TFieldInfo(AAsgn.ImplicitSelfField).IsUnretained);
    Exit;
  end;
  if AAsgn.IsVarParam then
  begin
    { var/out interface parameter: the slot holds the address of the
      caller's (obj, itab) pair }
    EmitLoadSlot('x0', AAsgn.Name);
    EmitPushX0();
    EmitIntfStoreStacked(0, AAsgn.Expr, AAsgn.ResolvedLhsType);
    Exit;
  end;
  { a named variable: its two halves are separate slots (frame or global) }
  if not EmitIntfPairToX0X1(AAsgn.Expr, AAsgn.ResolvedLhsType) then
  begin
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');
    EmitCallSym('_ClassAddRef');
    Self.Emit(#9'ldp x0, x1, [sp], #16');
  end;
  Self.Emit(#9'stp x0, x1, [sp, #-16]!');      { [obj, itab] }
  EmitLoadSlot('x0', AAsgn.Name);
  EmitPushX0();                                 { [old][obj, itab] }
  { the new pair is stored before the old obj is released, so code the
    release runs finds the new value in the variable.  Obj first: a
    threadvar store parks only its own value register and returns through
    x0 }
  Self.Emit(#9'ldr x0, [sp, #16]');
  EmitStoreSlot('x0', AAsgn.Name);
  Self.Emit(#9'ldr x1, [sp, #24]');
  EmitStoreSlot('x1', AAsgn.Name + '.itab');
  EmitPopTo('x0');
  EmitCallSym('_ClassRelease');
  Self.Emit(#9'ldp x0, x1, [sp], #16');
end;

function TArm64Backend.EmitIntfPairToX0X1(AExpr: TASTExpr;
  AIntfType: TTypeDesc): Boolean;
var
  FA: TFieldAccessExpr;
  IE: TIdentExpr;
  ME: TMethodCallExpr;
  ItabSym: string;
  EmptyArgs: TObjectList;
begin
  { One source lowering for every interface consumer (assignment, field
    store, argument, receiver): x0 = obj, x1 = itab.  Result tells the
    caller whether the obj half is already an owned +1 (call results) or a
    borrow it must retain before storing. }
  Result := False;
  if AExpr is TNilLiteral then
  begin
    Self.Emit(#9'mov x0, xzr');
    Self.Emit(#9'mov x1, xzr');
    Result := True;                   { nothing to retain }
    Exit;
  end;
  if IsWeakSlotRead(AExpr) then
  begin
    { a [Weak] interface: the pair through _WeakLoadIntf (the obj held to
      the end of the statement, so a borrow to the consumer) -- or a nil
      pair once the object is gone }
    EmitLValueAddrToX0(AExpr);
    Self.Emit(#9'sub sp, sp, #16');
    Self.Emit(#9'mov x1, sp');            { the itab's place }
    EmitCallSym('_WeakLoadIntf');
    DeferNativeClassRelease();
    EmitPopTo('x1');
    Exit;
  end;
  if (AExpr.ResolvedType <> nil) and (AExpr.ResolvedType.Kind = tyClass) then
  begin
    { narrowing a class value: the itab is known statically }
    ItabSym := IntfItabSym(AExpr.ResolvedType,
      TRecordTypeDesc(AExpr.ResolvedType).Name,
      AIntfType.Name);
    Self.EmitExprToX0(AExpr);
    Result := ArcExprOwnsRef(AExpr);
    Self.Emit(Format(#9'adrp x1, %s@PAGE', [ItabSym]));
    Self.Emit(Format(#9'add x1, x1, %s@PAGEOFF', [ItabSym]));
    Exit;
  end;
  if (AExpr.ResolvedType = nil) or (AExpr.ResolvedType.Kind <> tyInterface) then
    InternalError('interface value from a source that is neither nil, a ' +
      'class nor an interface (the front end admits no other: an untyped ' +
      'Pointer is rejected)', AExpr);
  if AExpr is TAsExpr then
  begin
    { Obj as IFoo as a value (an argument, a field store): the itab comes
      from _GetItab, a failed cast raises EInvalidCast, and the obj half is
      a borrow of the source, or owned when the source is (MakeObj() as
      IFoo).  Every target -- a variable, a field of Self, a var / out
      parameter -- takes it through this one lowering. }
    Result := ArcExprOwnsRef(TAsExpr(AExpr).Obj);
    Self.EmitExprToX0(TAsExpr(AExpr).Obj);
    EmitPushX0();                     { the obj value }
    EmitTypeinfoAddrDesc('x1', AExpr.ResolvedType, TAsExpr(AExpr).TypeName);
    EmitCallSym('_GetItab');          { x0 = itab or nil }
    ItabSym := NewLabel('asok');
    Self.Emit(Format(#9'cbnz x0, %s', [ItabSym]));
    EmitRaiseInvalidCast();
    Self.Emit(ItabSym + ':');
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
    Exit;
  end;
  if AExpr is TIdentExpr then
  begin
    IE := TIdentExpr(AExpr);
    if UsesCapSlot(IE.Name) then
    begin
      { an interface of the enclosing routine: its pair through '_cap.' (one
        deref further for a captured var parameter) }
      EmitLoadSlot('x9', '_cap.' + IE.Name);
      if IE.ParamMode = pmVar then
        Self.Emit(#9'ldr x9, [x9]');
      Self.Emit(#9'ldp x0, x1, [x9]');
      Exit;
    end;
    if (IE.IsImplicitSelf and (IE.ImplicitFieldInfo <> nil)) or
       (IE.ParamMode = pmVar) then
    begin
      { the pair lives in memory: a field of Self, or the caller's pair
        behind a var parameter }
      EmitRecIdentAddr('x9', IE);
      Self.Emit(#9'ldp x0, x1, [x9]');
      Exit;
    end;
    { itab first: a threadvar's TLV thunk returns through x0 }
    EmitLoadSlot('x1', IE.Name + '.itab');
    EmitLoadSlot('x0', IE.Name);
    Exit;
  end;
  if AExpr is TFieldAccessExpr then
  begin
    FA := TFieldAccessExpr(AExpr);
    if FA.IsArrayAccess and (FA.FieldInfo <> nil) then
    begin
      { an interface ELEMENT of an array field (Obj.Items[I], A.B.Arr[I]) }
      EmitFieldElemAddr(FA);
      Self.Emit(#9'ldp x0, x1, [x0]');
      Exit;
    end;
    if FA.IsClassVarRead then
    begin
      { TFoo.StaticVar: a shared global, its two halves in separate slots
        like any interface global -- a borrow }
      EmitDroppedRecv(FA.Base);
      EmitLoadSlot('x1', FA.ClassVarEmitName + '.itab');
      EmitLoadSlot('x0', FA.ClassVarEmitName);
      Exit;
    end;
    if FA.IsStaticPropGet then
    begin
      { TFoo.StaticProp: the static getter fills the __iret. scratch through
        x8 and hands over an OWNED obj half }
      EmptyArgs := TObjectList.Create(False);
      try
        EmitCall(TMethodDecl(FA.ResolvedMethod),
          TMethodDecl(FA.ResolvedMethod).Name, EmptyArgs, '__iret.');
      finally
        EmptyArgs.Free();
      end;
      EmitSlotAddr('x9', '__iret.');
      Self.Emit(#9'ldp x0, x1, [x9]');
      Result := True;
      Exit;
    end;
    if (FA.PropRead <> nil) and (FA.PropRead.ReadMethod <> '') then
    begin
      { Obj.Prop / Prop inside a method, read through its getter: the same
        x8 scratch and OWNED obj half as any interface-returning call }
      EmitPropReadCall(FA, '__iret.');
      EmitSlotAddr('x9', '__iret.');
      Self.Emit(#9'ldp x0, x1, [x9]');
      Result := True;
      Exit;
    end;
    if (FA.FieldInfo = nil) or (FA.PropRead <> nil) or FA.IsMethodCall or
       FA.IsInterfaceCall or (FA.PropIndexExpr <> nil) then
      InternalError('interface value from a field access with no field ' +
        '(a getter, an itab accessor and an indexed property are lowered ' +
        'to calls by the front end)', AExpr);
    { an interface FIELD: both halves sit side by side in the instance }
    EmitRecFieldAddrToX0(FA);
    Self.Emit(#9'ldp x0, x1, [x0]');
    Exit;
  end;
  if AExpr is TDerefExpr then
  begin
    { P^ with P: ^IFoo (TListEnumerator<T>.GetCurrent's Result := Ptr^): the
      pointer designates an (obj, itab) pair -- a borrow }
    Self.EmitExprToX0(TDerefExpr(AExpr).Expr);
    Self.Emit(#9'ldp x0, x1, [x0]');
    Exit;
  end;
  if (AExpr is TStringSubscriptExpr) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType <> nil) then
  begin
    { an interface ELEMENT: both halves sit side by side in the array }
    case TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind of
      tyStaticArray: EmitStaticElemAddr(TStringSubscriptExpr(AExpr));
      tyDynArray, tyOpenArray: EmitDynElemAddr(TStringSubscriptExpr(AExpr));
    else
      InternalError('interface element of a non-array subscript base ' +
        '(a default property is unwrapped to its getter)', AExpr);
    end;
    Self.Emit(#9'ldp x0, x1, [x0]');
    Exit;
  end;
  if AExpr is TInheritedCallExpr then
  begin
    { inherited F(..): a static call to the parent's body with the current
      Self, through the same x8 scratch -- an OWNED obj half }
    EmitRecCallDispatch(AExpr, '__iret.');
    EmitSlotAddr('x9', '__iret.');
    Self.Emit(#9'ldp x0, x1, [x9]');
    Result := True;
    Exit;
  end;
  if AExpr is TIndirectFuncCallExpr then
  begin
    { GetFn()(): an interface returned through the procedural value an
      expression yields -- the same x8 scratch, an OWNED obj half }
    EmitIndirectFuncCallExpr(TIndirectFuncCallExpr(AExpr), '__iret.');
    EmitSlotAddr('x9', '__iret.');
    Self.Emit(#9'ldp x0, x1, [x9]');
    Result := True;
    Exit;
  end;
  if IsProcFieldCallExpr(AExpr) then
  begin
    { Obj.Handler() / Handler(): an interface returned through a procedural
      field -- the same x8 scratch, an OWNED obj half }
    EmitProcFieldCallExpr(AExpr, '__iret.');
    EmitSlotAddr('x9', '__iret.');
    Self.Emit(#9'ldp x0, x1, [x9]');
    Result := True;
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsIndirectCall and
     (TFuncCallExpr(AExpr).ResolvedProcType <> nil) then
  begin
    { an interface returned through a procedural variable or closure: the
      same x8 scratch, the callee's code reached through the value's address }
    EmitProcVarAddr('x9', TFuncCallExpr(AExpr).Name);
    EmitFatPtrCall('x9',
      TProceduralTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType),
      TFuncCallExpr(AExpr).Args,
      IsMethodPtrType(TTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType)),
      '__iret.');
    EmitSlotAddr('x9', '__iret.');
    Self.Emit(#9'ldp x0, x1, [x9]');
    Result := True;
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl <> nil) then
  begin
    { interface-returning call: the callee fills the 16-byte __iret
      scratch through x8; the returned obj is OWNED (+1).  An external one
      (a Blaise-built shared library: no C function returns an interface)
      follows the same Blaise convention, as on x86-64. }
    if TFuncCallExpr(AExpr).IsImplicitSelfMethod then
      { a bare method name inside a method (f := MakeFoo()): Self is the
        receiver and a virtual method dispatches through ITS vtable --
        EmitRecCallDispatch does both, as for a record return }
      EmitRecCallDispatch(AExpr, '__iret.')
    else
      EmitCall(TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl),
        TFuncCallExpr(AExpr).Name, TFuncCallExpr(AExpr).Args, '__iret.');
    EmitSlotAddr('x9', '__iret.');
    Self.Emit(#9'ldp x0, x1, [x9]');
    Result := True;
    Exit;
  end;
  if AExpr is TMethodCallExpr then
  begin
    ME := TMethodCallExpr(AExpr);
    if (ME.ResolvedClassType <> nil) and
       (ME.ResolvedClassType.Kind = tyInterface) then
      { itab dispatch returning an interface: the same x8 sret contract }
      EmitIntfDispatch(ME.ObjectName,
        TInterfaceTypeDesc(ME.ResolvedClassType),
        TInterfaceTypeDesc(ME.ResolvedClassType).MethodIndex(ME.Name),
        AExpr.ResolvedType,
        ME.Args, ME.ObjExpr, ME.IsVarParam, nil, '__iret.')
    else if (ME.ResolvedMethod <> nil) and not ME.IsConstructorCall and
            not ME.IsProcFieldCall then
      { class-receiver method returning an interface: EmitRecCallDispatch
        handles the receiver forms and virtual dispatch }
      EmitRecCallDispatch(AExpr, '__iret.')
    else
      InternalError('interface value from a method call with no method ' +
        '(a constructor yields a class value; a procedural field is ' +
        'lowered above)', AExpr);
    EmitSlotAddr('x9', '__iret.');
    Self.Emit(#9'ldp x0, x1, [x9]');
    Result := True;
    Exit;
  end;
  InternalError('interface value from an expression form the front end ' +
    'does not produce', AExpr);
end;

procedure TArm64Backend.EmitWeakPairAssign();
begin
  Self.Emit(#9'ldr x1, [sp]');
  Self.Emit(#9'ldr x2, [sp, #8]');
  EmitCallSym('_WeakAssignIntf');
end;

procedure TArm64Backend.EmitIntfStoreStacked(AOff: Int;
  AValueExpr: TASTExpr; AIntfType: TTypeDesc; AWeak, AUnretained: Boolean);
var
  Owned: Boolean;
  Ref: TASTStmt;
begin
  { a write whose parked address is formed again after the value }
  Ref := FElemRefresh;
  FElemRefresh := nil;
  if AWeak or AUnretained then
  begin
    { a NON-OWNING interface slot (a field, or a [Weak] variable behind an
      address) takes no reference and drops none: the pair goes through
      _WeakAssignIntf ([Weak]) or is stored plainly ([Unretained]).  An
      owned source has no other owner, so it is released once stored -- as
      for a non-owning class field (EmitInstanceFieldStore) }
    Owned := EmitIntfPairToX0X1(AValueExpr, AIntfType);
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');      { [base][obj,itab] }
    if Ref <> nil then
    begin
      if Owned then
        ArmRngFailRelease(AIntfType, 0, False);
      EmitRefreshParkedElemAddr(Ref, '', 0, 16);
    end;
    Self.Emit(#9'ldr x9, [sp, #16]');
    if AWeak then
    begin
      EmitAddSubImm('add', 'x0', 'x9', AOff);
      EmitWeakPairAssign();
    end
    else
    begin
      Self.Emit(Format(#9'str x1, [x9, #%d]', [AOff + 8]));
      Self.Emit(Format(#9'str x0, [x9, #%d]', [AOff]));
    end;
    Self.Emit(#9'ldp x0, x1, [sp], #16');
    if Owned and not (AValueExpr is TNilLiteral) then
      EmitCallSym('_ClassRelease');
    Self.Emit(#9'add sp, sp, #16');             { drop the base }
    Exit;
  end;
  { [base] is on top of the stack.  Retain the new obj unless the source
    already owns it, store both halves, then release the old obj. }
  if not EmitIntfPairToX0X1(AValueExpr, AIntfType) then
  begin
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');
    EmitCallSym('_ClassAddRef');
    Self.Emit(#9'ldp x0, x1, [sp], #16');
  end;
  Self.Emit(#9'stp x0, x1, [sp, #-16]!');      { [base][obj,itab] }
  Self.Emit(#9'ldr x9, [sp, #16]');
  EmitPairSwapAt('x9', AOff, 0);
  Self.Emit(#9'add sp, sp, #16');               { drop the base }
end;

function TArm64Backend.EmitIntfRecvPair(const AObjName: string;
  AObjExpr: TASTExpr; AVarParam: Boolean; AImplicitBase: TFieldInfo;
  ANode: TASTNode; AIntf: TTypeDesc): Boolean;
begin
  { x0/x1 := the receiver pair.  Result = the obj half is an OWNED +1 (a
    call result: MakeIntf().M()), which the caller releases after the call;
    every other receiver is a borrow for the call's duration. }
  Result := False;
  if AObjExpr <> nil then
  begin
    { converted to the DISPATCHED interface: a class value (the operand of
      IFoo(Obj).M(), which the front end unwraps to Obj) takes that
      interface's static itab }
    Result := EmitIntfPairToX0X1(AObjExpr, AIntf);
    Exit;
  end;
  if AImplicitBase <> nil then
  begin
    { FIntf.Method() inside a method: the pair is a field of Self }
    EmitInstBase('x9', 'Self', False);
    if AImplicitBase.Offset <> 0 then
      EmitAddSubImm('add', 'x9', 'x9', AImplicitBase.Offset);
    Self.Emit(#9'ldp x0, x1, [x9]');
    Exit;
  end;
  if UsesCapSlot(AObjName) then
  begin
    { a captured interface receiver: the pair through '_cap.' (it read the
      nested frame's nonexistent '<Name>.itab' slot) }
    EmitLoadSlot('x9', '_cap.' + AObjName);
    if AVarParam or IsCapturedVarParam(AObjName) then
      Self.Emit(#9'ldr x9, [x9]');
    Self.Emit(#9'ldp x0, x1, [x9]');
    Exit;
  end;
  if AVarParam then
  begin
    EmitLoadSlot('x9', AObjName);
    Self.Emit(#9'ldp x0, x1, [x9]');
    Exit;
  end;
  EmitLoadSlot('x1', AObjName + '.itab');   { itab first: see above }
  EmitLoadSlot('x0', AObjName);
end;

procedure TArm64Backend.EmitAssignment(AAsgn: TAssignment);
var
  ManagedAgg: Boolean;
  DestReg: string;
  Tail: TASTExpr;
begin
  { a method pointer / closure target -- a 16-byte (Code, Data / Env)
    value, every source form included (a TRunMethod(M) record cast too:
    blaise.testing's RunTest dispatches every published test that way) }
  if (AAsgn.ResolvedLhsType <> nil) and
     IsMethodPtrType(AAsgn.ResolvedLhsType) then
  begin
    EmitFatPtrAssign(AAsgn);
    Exit;
  end;
  if IsInlineBytesAgg(AAsgn.ResolvedLhsType) then
  begin
    { A := <static array> takes the same copy as a
      jumbo set: the value is the ADDRESS of its bytes (a variable's storage,
      or a call's per-site result buffer).
      S := <jumbo set>: a jumbo set is an inline byte bitmap and its value
      evaluates to an ADDRESS, so the assignment COPIES the bitmap into the
      target.  The generic scalar path stored that address into the target's
      first 8 bytes instead -- a pointer to the RHS's temporary bitmap, which
      dangled once its frame or loop iteration moved on. }
    EmitInlineBytesAddr(AAsgn.Expr);                { source bytes address }
    ManagedAgg := AggHasManaged(AAsgn.ResolvedLhsType);
    if ManagedAgg then
    begin
      { managed elements: the callee-saved x19 / x22 hold the source and
        target addresses across the retain / release walks }
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      Self.Emit(#9'mov x19, x0');
    end
    else
      Self.Emit(#9'mov x1, x0');
    if AAsgn.ImplicitSelfField <> nil then
    begin
      EmitLoadSlot('x0', 'Self');
      EmitAddSubImm('add', 'x0', 'x0', TFieldInfo(AAsgn.ImplicitSelfField).Offset);
    end
    else if IsCaptured(AAsgn.Name) then
    begin
      EmitLoadSlot('x0', '_cap.' + AAsgn.Name);
      if AAsgn.IsVarParam then
        Self.Emit(#9'ldr x0, [x0]');
    end
    else if AAsgn.IsVarParam then
      EmitLoadSlot('x0', AAsgn.Name)                { slot holds &set }
    else
      EmitSlotAddr('x0', AAsgn.Name);
    if ManagedAgg then
    begin
      Self.Emit(#9'mov x22, x0');
      { retain the source's elements first and release the target's old ones
        once the copy is in, so A := A is exact; a call result's scratch
        keeps its own +1, dropped at the statement end }
      Self.EmitManagedAddRefAt(AAsgn.ResolvedLhsType, 'x19');
      Self.EmitAggCopyReleaseOld(AAsgn.ResolvedLhsType);
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Exit;
    end;
    EmitIntLiteral('x2', AAsgn.ResolvedLhsType.RawSize());
    { an operator result lands in its own frame slot, so source and target
      never partially overlap (S := S is an exact self-copy) }
    EmitCallSym('memcpy');
    Exit;
  end;
  { Captured managed writes (leg 17).  '_cap.<Name>' holds &<Name>, so the ARC
    store runs retain-new / release-old THROUGH that address — the same
    discipline as a var-param managed target, but the address is the capture
    pointer (one indirection to the outer storage).  String and class are
    wired here; interface/dyn-array/record captured writes stay an honest hole
    (their ARC-through-indirection arms are not yet split out). }
  if IsCaptured(AAsgn.Name) and (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyString) then
  begin
    Self.EmitExprToX0(AAsgn.Expr);
    if not ArcExprOwnsRef(AAsgn.Expr) then
    begin
      EmitPushX0();
      EmitCallSym('_StringAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();                       { [newval] }
    EmitLoadSlot('x9', '_cap.' + AAsgn.Name);
    if AAsgn.IsVarParam then
      Self.Emit(#9'ldr x9, [x9]');      { captured var-param: extra deref }
    Self.Emit(#9'ldr x0, [x9]');        { old string }
    EmitCallSym('_StringRelease');
    EmitLoadSlot('x9', '_cap.' + AAsgn.Name);
    if AAsgn.IsVarParam then
      Self.Emit(#9'ldr x9, [x9]');
    EmitPopTo('x0');                    { newval }
    Self.Emit(#9'str x0, [x9]');
    Exit;
  end;
  if IsCaptured(AAsgn.Name) and (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyClass) and not AAsgn.IsWeakLhs and
     not AAsgn.IsUnretainedLhs then
  begin
    Self.EmitExprToX0(AAsgn.Expr);
    if not ArcExprOwnsRef(AAsgn.Expr) then
    begin
      EmitPushX0();
      EmitCallSym('_ClassAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();
    EmitLoadSlot('x9', '_cap.' + AAsgn.Name);
    if AAsgn.IsVarParam then
      Self.Emit(#9'ldr x9, [x9]');
    EmitArcSwapAt('x9', '_ClassRelease');
    Exit;
  end;
  if UsesCapSlot(AAsgn.Name) and
     (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyInterface) then
  begin
    { a captured interface: the shared pair store through its address (a
      [Weak] one takes its weak box rather than retaining) }
    EmitFatTargetAddr('x0', AAsgn);
    EmitPushX0();
    EmitIntfStoreStacked(0, AAsgn.Expr, AAsgn.ResolvedLhsType,
      AAsgn.IsWeakLhs, AAsgn.IsUnretainedLhs);
    Exit;
  end;
  if UsesCapSlot(AAsgn.Name) and
     (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyDynArray) then
  begin
    { a captured dyn array: retain-new / release-old through its address }
    Self.EmitExprToX0(AAsgn.Expr);
    if not ArcExprOwnsRef(AAsgn.Expr) then
    begin
      EmitPushX0();
      EmitCallSym('_DynArrayAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();
    EmitFatTargetAddr('x9', AAsgn);
    EmitArcSwapAt('x9', '_DynArrayRelease');
    Exit;
  end;
  if UsesCapSlot(AAsgn.Name) and
     (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyRecord) then
  begin
    { a captured record: the record copy discipline through its address
      (retain the source's managed fields, release the target's, copy) }
    Self.Emit(#9'stp x19, x22, [sp, #-16]!');
    EmitRecAddrToX0(AAsgn.Expr);
    Self.Emit(#9'mov x19, x0');
    EmitFatTargetAddr('x22', AAsgn);
    if not RecretManagedClean(TRecordTypeDesc(AAsgn.ResolvedLhsType)) then
    begin
      Self.EmitRecordFieldRetains(TRecordTypeDesc(AAsgn.ResolvedLhsType), 'x19');
      Self.EmitAggCopyReleaseOld(TRecordTypeDesc(AAsgn.ResolvedLhsType));
    end
    else
    begin
      Self.Emit(#9'mov x0, x22');
      Self.Emit(#9'mov x1, x19');
      EmitIntLiteral('x2', AAsgn.ResolvedLhsType.RawSize());
      EmitCallSym('memcpy');
    end;
    Self.Emit(#9'ldp x19, x22, [sp], #16');
    Exit;
  end;
  if (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind in [tyString, tyClass]) and
     (AAsgn.ImplicitSelfField <> nil) and not AAsgn.IsWeakLhs then
  begin
    { bare managed field := value inside a method — the instance-field
      store machinery runs the retain/release discipline against the
      field slot, not a frame slot }
    EmitImplicitSelfStore(AAsgn);
    Exit;
  end;
  Tail := InPlaceAppendTail(AAsgn, FAppendReach);
  if (Tail <> nil) and not IsCaptured(AAsgn.Name) and
     not UsesCapSlot(AAsgn.Name) then
  begin
    { S := S + X on a local only its slot reaches: X first, then
      _StringAppend(@S, X) grows S in place when it is the only reference.
      X's transient is disposed as a concatenation operand's would be. }
    Self.EmitExprToX0(Tail);
    EmitPushX0();                       { [X] }
    Self.Emit(#9'mov x1, x0');
    EmitSlotAddr('x0', AAsgn.Name);
    EmitCallSym('_StringAppend');
    EmitPopTo('x0');
    if ArcBuiltinStrArgOwnsRef(Tail) then
      EmitStrDisposeX0(Tail);
    Exit;
  end;
  if (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyString) then
  begin
    { ARC discipline (mirrors x86-64): retain the incoming value unless the
      expression already OWNS a +1 reference (concat/call results), release
      the slot's previous string, then store.  A var-param target holds the
      caller's ADDRESS — the old-value load and the store deref it (the
      address is re-loaded after the release call clobbers x9). }
    Self.EmitExprToX0(AAsgn.Expr);
    if not ArcExprOwnsRef(AAsgn.Expr) then
    begin
      EmitPushX0();
      EmitCallSym('_StringAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();
    if AAsgn.IsVarParam then
    begin
      EmitLoadSlot('x9', AAsgn.Name);
      Self.Emit(#9'ldr x0, [x9]');
      EmitCallSym('_StringRelease');
      EmitLoadSlot('x9', AAsgn.Name);
      EmitPopTo('x0');
      Self.Emit(#9'str x0, [x9]');
      Exit;
    end;
    EmitLoadSlot('x0', AAsgn.Name);
    EmitCallSym('_StringRelease');
    EmitPopTo('x0');
    EmitStoreSlot('x0', AAsgn.Name);
    Exit;
  end;
  if (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyInterface) then
  begin
    EmitInterfaceAssign(AAsgn);
    Exit;
  end;
  if (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyDynArray) then
  begin
    { data-pointer ARC, mirroring the string discipline }
    if AAsgn.IsWeakLhs then
      InternalError('[Weak] dynamic-array target (the front end allows ' +
        '[Weak] only on class and interface types)', AAsgn);
    if AAsgn.ImplicitSelfField <> nil then
    begin
      { bare dyn-array field := value inside a method: the instance-field
        store retains/releases against the field slot (x86-64 parity) }
      EmitImplicitSelfStore(AAsgn);
      Exit;
    end;
    Self.EmitExprToX0(AAsgn.Expr);
    if not ArcExprOwnsRef(AAsgn.Expr) then
    begin
      EmitPushX0();
      EmitCallSym('_DynArrayAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();
    if AAsgn.IsVarParam then
    begin
      { var/out param: the slot holds the caller's ADDRESS; the new array
        is stored through it before the old one is released }
      EmitLoadSlot('x9', AAsgn.Name);
      EmitArcSwapAt('x9', '_DynArrayRelease');
      Exit;
    end;
    EmitArcSwapSlot(AAsgn.Name, '_DynArrayRelease');
    Exit;
  end;
  if (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyClass) then
  begin
    if AAsgn.ImplicitSelfField <> nil then
      InternalError('implicit-Self class field reached the variable arm (a ' +
        'strong field took EmitImplicitSelfStore; a [Weak] one is not ' +
        'flagged IsWeakLhs)', AAsgn);
    if AAsgn.IsWeakLhs then
    begin
      { weak slot: holds the object's weak box, not a reference to it.  An
        owned +1 RHS (W := MakeObj()) is registered, then its +1 dropped:
        nothing else holds the object, so it dies and the runtime empties
        the slot -- the x86-64 behaviour (P3-6) }
      Self.EmitExprToX0(AAsgn.Expr);
      if ArcExprOwnsRef(AAsgn.Expr) then
        EmitPushX0();
      Self.Emit(#9'mov x1, x0');
      if IsCaptured(AAsgn.Name) then
      begin
        { a captured weak variable (a nested routine's or a closure's): the
          slot is behind the '_cap.' address }
        EmitLoadSlot('x0', '_cap.' + AAsgn.Name);
        if AAsgn.IsVarParam then
          Self.Emit(#9'ldr x0, [x0]');
      end
      else
        EmitSlotAddr('x0', AAsgn.Name);
      EmitCallSym('_WeakAssign');
      if ArcExprOwnsRef(AAsgn.Expr) then
      begin
        EmitPopTo('x0');
        EmitCallSym('_ClassRelease');
      end;
      Exit;
    end;
    if AAsgn.IsUnretainedLhs then
    begin
      { an [Unretained] variable holds no reference: a plain store, through
        the capture when captured; an owned +1 value has no other owner and
        is released once stored }
      Self.EmitExprToX0(AAsgn.Expr);
      EmitPushX0();
      if IsCaptured(AAsgn.Name) then
      begin
        EmitLoadSlot('x9', '_cap.' + AAsgn.Name);
        if AAsgn.IsVarParam then
          Self.Emit(#9'ldr x9, [x9]');
        Self.Emit(#9'ldr x0, [sp]');
        Self.Emit(#9'str x0, [x9]');
      end
      else
      begin
        Self.Emit(#9'ldr x0, [sp]');
        EmitStoreSlot('x0', AAsgn.Name);
      end;
      EmitPopTo('x0');
      if ArcExprOwnsRef(AAsgn.Expr) then
        EmitCallSym('_ClassRelease');
      Exit;
    end;
    { same ARC discipline as strings, through _Class* }
    Self.EmitExprToX0(AAsgn.Expr);
    if not ArcExprOwnsRef(AAsgn.Expr) then
    begin
      EmitPushX0();
      EmitCallSym('_ClassAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();                       { [newval] }
    if AAsgn.IsVarParam then
    begin
      { var-param class: the slot holds the caller's ADDRESS; the new value
        is stored through it before the old one is released }
      EmitLoadSlot('x9', AAsgn.Name);   { caller var address }
      EmitArcSwapAt('x9', '_ClassRelease');
      Exit;
    end;
    EmitArcSwapSlot(AAsgn.Name, '_ClassRelease');
    Exit;
  end;
  if (AAsgn.ResolvedLhsType <> nil) and (AAsgn.ImplicitSelfField <> nil) then
  begin
    { bare field := value inside a method — route through the field-store
      machinery with Self as the instance }
    EmitImplicitSelfStore(AAsgn);
    Exit;
  end;
  if (AAsgn.ResolvedLhsType <> nil) and
     (AAsgn.ResolvedLhsType.Kind = tyRecord) then
  begin
    { A var-param record LHS: the slot holds the caller's ADDRESS, so the
      whole-record COPY path below dereferences the slot (EmitLoadSlot) for the
      dest instead of taking the slot's own address (leg 23).  The
      record-returning-CALL-into-var-param sub-case (which writes through an
      sret/x8 destination) is not yet wired for the deref'd dest — keep it an
      honest hole (self-host only needs the copy form, R := Arr[i]). }
    if AAsgn.IsVarParam and IsRecordCallArg(AAsgn.Expr) then
    begin
      { V := F() with V a var/out record (TList<T>.TryGet's AValue :=
        Get(I)): the call lands in its own scratch first -- the destination
        may alias an argument -- then the destination's old managed fields are
        released and the bytes move in, the call's +1 field refs transferring
        (no retain).  Callee-saved x19/x22 hold the two addresses across the
        release walk. }
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      EmitRecCallToRret(AAsgn.Expr);
      Self.Emit(#9'mov x19, x0');
      EmitLoadSlot('x22', AAsgn.Name);              { the caller's record }
      if not RecretManagedClean(TRecordTypeDesc(AAsgn.ResolvedLhsType)) then
        Self.EmitAggCopyReleaseOld(TRecordTypeDesc(AAsgn.ResolvedLhsType))
      else
      begin
        Self.Emit(#9'mov x0, x22');
        Self.Emit(#9'mov x1, x19');
        EmitIntLiteral('x2', AAsgn.ResolvedLhsType.RawSize());
        EmitCallSym('memcpy');
      end;
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Exit;
    end;
    { record-returning call: classify the callee's return shape }
    if IsRecordCallArg(AAsgn.Expr) then
    begin
      EmitRecCallToSlot(AAsgn.Expr, AAsgn.Name,
        TRecordTypeDesc(AAsgn.ResolvedLhsType), AAsgn);
      Exit;
    end;
    { whole-record copy.  With managed fields the ARC discipline mirrors
      x86-64's record-var assignment: retain the SOURCE's managed fields
      first, release the destination's old ones, then memcpy the raw
      bytes — retain-before-release keeps self-assignment (R := R) exact.
      The walk calls clobber the scratch regs, so the two base addresses
      live in callee-saved x19/x22 for the duration. }
    if not RecretManagedClean(TRecordTypeDesc(AAsgn.ResolvedLhsType)) then
    begin
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      EmitRecAddrToX0(AAsgn.Expr);
      Self.Emit(#9'mov x19, x0');
      { dest = the record's address: a TRUE var-param slot holds the caller's
        ADDRESS (deref it); a local/global/by-value-param slot IS the record
        (its address). }
      EmitRecordBaseAddr('x22', AAsgn.Name, AAsgn.IsVarParam);
      Self.EmitRecordFieldRetains(
        TRecordTypeDesc(AAsgn.ResolvedLhsType), 'x19');
      { copy site: no-zero release keeps R := R exact
        (BUG-20260720-managed-record-self-assign) }
      Self.EmitAggCopyReleaseOld(TRecordTypeDesc(AAsgn.ResolvedLhsType));
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Exit;
    end;
    EmitRecordBaseAddr('x0', AAsgn.Name, AAsgn.IsVarParam);
    EmitPushX0();
    EmitRecAddrToX0(AAsgn.Expr);
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
    EmitIntLiteral('x2', AAsgn.ResolvedLhsType.RawSize());
    EmitCallSym('memcpy');
    Exit;
  end;
  if (AAsgn.ResolvedLhsType <> nil) and AAsgn.ResolvedLhsType.IsFloat() then
  begin
    if AAsgn.ResolvedLhsType.Kind = tySingle then
    begin
      { the target's address: through '_cap.' when captured, the caller's
        address a var param's slot holds, else the slot itself -- the
        same three cases as the Double store below }
      Self.EmitExprToS0(AAsgn.Expr);
      if IsCaptured(AAsgn.Name) then
      begin
        EmitLoadSlot('x9', '_cap.' + AAsgn.Name);
        if AAsgn.IsVarParam then
          Self.Emit(#9'ldr x9, [x9]');
      end
      else if AAsgn.IsVarParam then
        EmitLoadSlot('x9', AAsgn.Name)
      else
        EmitSlotAddr('x9', AAsgn.Name);
      Self.Emit(#9'str s0, [x9]');
      Exit;
    end;
    Self.EmitExprToD0OrConvert(AAsgn.Expr);
    Self.Emit(#9'fmov x0, d0');
    if IsCaptured(AAsgn.Name) then
    begin
      EmitLoadSlot('x9', '_cap.' + AAsgn.Name);
      if AAsgn.IsVarParam then
        Self.Emit(#9'ldr x9, [x9]');
      Self.Emit(#9'str x0, [x9]');
    end
    else if AAsgn.IsVarParam then
    begin
      EmitLoadSlot('x9', AAsgn.Name);
      Self.Emit(#9'str x0, [x9]');
    end
    else
      EmitStoreSlot('x0', AAsgn.Name);
    Exit;
  end;
  if (AAsgn.ResolvedLhsType <> nil) and
     not IsIntFam(AAsgn.ResolvedLhsType) and
     not (AAsgn.ResolvedLhsType.Kind in [tyBoolean, tyMetaClass,
                                         tyPointer, tyPChar, tySet,
                                         tyProcedural]) then
    InternalError('assignment to a variable of an unhandled type', AAsgn);
  { a promoted target is offered to an integer operator, which computes into
    its register; it is then only narrowed there (a 32-bit result needs
    nothing more for UInt32) }
  DestReg := '';
  if (FPromo <> nil) and not IsCaptured(AAsgn.Name) and
     not AAsgn.IsVarParam and (AAsgn.Expr is TBinaryExpr) and
     (AAsgn.ResolvedLhsType <> nil) and
     (Narrow32Fusable(AAsgn.ResolvedLhsType) or
      ((AAsgn.ResolvedLhsType.RawSize() = 8) and
       (IsIntFam(AAsgn.ResolvedLhsType) or
        (AAsgn.ResolvedLhsType.Kind in [tyPointer, tyPChar])))) then
    DestReg := FPromo.RegOf(AAsgn.Name);
  if DestReg <> '' then
  begin
    FIntDest := DestReg;
    FIntDestW := Narrow32Fusable(AAsgn.ResolvedLhsType);
    FIntDestUsed := False;
  end;
  Self.EmitExprToX0(AAsgn.Expr);
  FIntDest := '';
  if FIntDestUsed then
  begin
    FIntDestUsed := False;
    if AAsgn.ResolvedLhsType.Kind <> tyUInt32 then
      EmitNarrowReg(DestReg, AAsgn.ResolvedLhsType);
    Exit;
  end;
  { Wrap the value to the target's own width and signedness before it lands.
    A frame slot / scalar global is 8 bytes and read back 64-bit wide, so an
    unnarrowed `B := B + 200` (B: Byte = 100) stored 300 and every later
    read saw 300, not 44 -- silently.  A width-exact store (var param, env
    field) truncates in memory anyway; narrowing first is harmless there. }
  EmitNarrowX0(AAsgn.ResolvedLhsType);
  if IsCaptured(AAsgn.Name) then
  begin
    { captured scalar (leg 17): '_cap.' holds &<Name> — store through it.
      A captured var-param needs a further deref to the caller's storage. }
    EmitPushX0();
    EmitLoadSlot('x9', '_cap.' + AAsgn.Name);
    if AAsgn.IsVarParam then
      Self.Emit(#9'ldr x9, [x9]');
    EmitPopTo('x0');
    if AAsgn.IsVarParam or IsEnvCaptured(AAsgn.Name) then
      { through to the CALLER's storage, or into a packed env field —
        store its exact width }
      EmitStoreByWidth('x0', 'x9', AAsgn.ResolvedLhsType)
    else
      { '_cap.' points at our own 8-byte frame slot, which is read back
        64-bit wide, so the full-width store is the correct one here. }
      Self.Emit(#9'str x0, [x9]');
  end
  else if AAsgn.IsVarParam then
  begin
    EmitLoadSlot('x9', AAsgn.Name);
    { A var/out param's slot holds the CALLER's ADDRESS, and the caller's
      storage is exactly as wide as the declared type — NOT the 8-byte frame
      slot a local gets.  The unconditional `str x0` here wrote 8 bytes for a
      4-byte Integer and silently clobbered the next 4 bytes of whatever the
      caller had bound: for `LookupReg(RegName, Result.Base, ...)` in the x86
      assembler that zeroed the ADJACENT Result.Index field, turning its -1
      ("no index register") sentinel into 0 (= rax).  Every bare memory operand
      then assembled as a SIB form indexed by rax — `movq %rcx, (%rax)` came out
      48 89 0C 00 = [rax+rax] instead of 48 89 08
      (BUG-20260726-arm64-varparam-store-width). }
    EmitStoreByWidth('x0', 'x9', AAsgn.ResolvedLhsType);
  end
  else
    EmitStoreSlot('x0', AAsgn.Name);
end;

procedure TArm64Backend.EmitProcCallStmt(ACall: TProcCall);
var
  Tmp: string;
  IncLVal: TAddrOfExpr;
begin
  if ACall.IsProcFieldCall then
  begin
    { Handler(args); inside a method, Handler a procedural-typed field of
      Self (BUG-20260922) }
    EmitProcFieldCall('', nil, False, True, nil, ACall.ProcFieldInfo,
      ACall.Args, ACall);
    if ACall.ProcFieldInfo.TypeDesc is TProceduralTypeDesc then
      EmitDiscardedProcResult(TProceduralTypeDesc(ACall.ProcFieldInfo.TypeDesc));
    Exit;
  end;
  { Write/WriteLn the built-ins -- not a method of that name called on the
    implicit Self, nor a routine of the program's own: those were taken for
    the built-in and failed with "Write/WriteLn argument of a type with no
    text form" }
  if IsBuiltinWrite(ACall) and IsBuiltinCall(ACall, 'WriteLn') then
  begin
    EmitWrite(ACall, True);
    Exit;
  end;
  if IsBuiltinWrite(ACall) and IsBuiltinCall(ACall, 'Write') then
  begin
    EmitWrite(ACall, False);
    Exit;
  end;
  if IsBuiltinCall(ACall, 'SetLength') and (ACall.Args.Count = 2) and
     (TASTExpr(ACall.Args.Items[0]).ResolvedType <> nil) and
     TASTExpr(ACall.Args.Items[0]).ResolvedType.IsString() and
     (((TASTExpr(ACall.Args.Items[0]) is TIdentExpr) and
       not TIdentExpr(TASTExpr(ACall.Args.Items[0])).IsConstant) or
      (TASTExpr(ACall.Args.Items[0]) is TDerefExpr) or
      ((TASTExpr(ACall.Args.Items[0]) is TFieldAccessExpr) and
       (TFieldAccessExpr(TASTExpr(ACall.Args.Items[0])).FieldInfo <> nil)) or
      ((TASTExpr(ACall.Args.Items[0]) is TStringSubscriptExpr) and
       (TStringSubscriptExpr(ACall.Args.Items[0]).StrExpr.ResolvedType <> nil) and
       (TStringSubscriptExpr(ACall.Args.Items[0]).StrExpr.ResolvedType.Kind in
         [tyDynArray, tyOpenArray, tyStaticArray]))) then
  begin
    { SetLength(S, N): S := _StringSetLength(S, N).  The result comes back
      rc=0 (StrAlloc allocates a fresh unowned buffer), so it must be AddRef'd
      before it lands in the slot — otherwise the local's scope-exit release
      drives 0 -> -1 = immortal/leak.  The old value is released.  Mirrors
      x86-64 (:14907) and QBE (:11368); works through the slot ADDRESS so a
      var/out param (slot = caller var-address, one extra deref) is handled by
      the same path (leg 34). }
    { Save x19 BEFORE pushing N.  It used to be saved after, so the save sat
      on top of N and `EmitPopTo('x1')` below popped the SAVED X19 as the
      length — a pointer-sized garbage length.  _StringSetLength then asked
      StrAlloc for an absurd size, the allocator's mmap failed, and SetLength
      returned nil: the macOS arm64 crash writing byte 0 of a nil buffer in
      TStringBuilder.ToString (2026-07-23).  It looked like an allocator fault
      but the allocator was simply handed a preposterous request. }
    Self.Emit(#9'str x19, [sp, #-16]!');
    EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[1]));
    EmitPushX0();                                { [N] }
    { x19 (callee-saved) = the address that holds the string pointer — survives
      the three RTL calls below. }
    { a local, global, var param, capture, Self field, record/class FIELD
      or ELEMENT: the address of the string slot, as @ computes it }
    EmitLValueAddrToX0(TASTExpr(ACall.Args.Items[0]));
    Self.Emit(#9'mov x19, x0');
    Self.Emit(#9'ldr x0, [x19]');                { old string pointer }
    EmitPopTo('x1');                             { N }
    EmitCallSym('_StringSetLength');          { x0 = new (rc=0) }
    EmitPushX0();                                { [new] }
    EmitCallSym('_StringAddRef');             { new +1 (x0 already = new) }
    Self.Emit(#9'ldr x0, [x19]');                { old string pointer }
    EmitCallSym('_StringRelease');            { old -1 }
    EmitPopTo('x0');                             { new }
    Self.Emit(#9'str x0, [x19]');                { store new through the address }
    Self.Emit(#9'ldr x19, [sp], #16');           { restore x19 }
    Exit;
  end;
  if IsBuiltinCall(ACall, 'SetLength') and (ACall.Args.Count = 2) and
     (TASTExpr(ACall.Args.Items[0]).ResolvedType <> nil) and
     (TASTExpr(ACall.Args.Items[0]).ResolvedType.Kind = tyDynArray) then
  begin
    { arr := _DynArraySetLength(arr, n, elemsize).  A plain frame or global
      variable is reloaded and stored by name below; every other l-value --
      a var param, a capture, a Self field, a record/class field, an element
      (SetLength(M[I], N) for ragged arrays), P^ -- is resized through the
      slot's address, as @ computes it.  _DynArraySetLength frees the old
      block and returns a fresh rc=1 one, so the new pointer is just stored
      back (no ARC). }
    if (TASTExpr(ACall.Args.Items[0]) is TFieldAccessExpr) and
       (TFieldAccessExpr(TASTExpr(ACall.Args.Items[0])).PropIndexExpr <> nil)
       and not TFieldAccessExpr(TASTExpr(ACall.Args.Items[0])).IsArrayAccess then
      { an indexed property read is a value: IsVarArgLValue rejects it }
      InternalError('SetLength on an indexed property', ACall);
    if not (TASTExpr(ACall.Args.Items[0]) is TIdentExpr) or
       (TIdentExpr(TASTExpr(ACall.Args.Items[0])).ParamMode = pmVar) or
       IsCaptured(TIdentExpr(TASTExpr(ACall.Args.Items[0])).Name) or
       (TIdentExpr(TASTExpr(ACall.Args.Items[0])).IsImplicitSelf and
        (TIdentExpr(TASTExpr(ACall.Args.Items[0])).ImplicitFieldInfo <> nil)) then
    begin
      EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[1]));
      EmitPushX0();                                       { [N] }
      EmitLValueAddrToX0(TASTExpr(ACall.Args.Items[0]));
      EmitPushX0();                                       { [N][addr] }
      Self.Emit(#9'ldr x1, [sp, #16]');                   { N }
      EmitDynSetLengthAtCall(TDynArrayTypeDesc(
        TASTExpr(ACall.Args.Items[0]).ResolvedType).ElementType);
      Self.Emit(#9'add sp, sp, #32');
      Exit;
    end;
    EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[1]));
    EmitPushX0();
    EmitSlotAddr('x0', TIdentExpr(TASTExpr(ACall.Args.Items[0])).Name);
    EmitPopTo('x1');
    EmitDynSetLengthAtCall(TDynArrayTypeDesc(
      TASTExpr(ACall.Args.Items[0]).ResolvedType).ElementType);
    Exit;
  end;
  if IsBuiltinCall(ACall, 'FreeMem') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 1) then
  begin
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]));
    EmitCallSym('_BlaiseFreeMem');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'Halt') and (ACall.ResolvedDecl = nil) then
  begin
    if ACall.Args.Count = 1 then
      Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]))
    else
      Self.Emit(#9'movz x0, #0');
    { the program's teardown first, then exit (runtime.exc _HaltProgram;
      BUG-20261214-halt-skips-finalization) }
    EmitCallSym('_HaltProgram');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'Sleep') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 1) then
  begin
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]));
    EmitCallSym('_Sleep');
    Exit;
  end;
  { Move(Source, Dest, Count) -> _BlaiseMove(@Source, @Dest, Count): the
    semantic pass rewrote both operands to address-of nodes.  The count is
    widened to 64 bits by its own signedness. }
  if IsBuiltinCall(ACall, 'Move') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 3) then
  begin
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]));
    EmitPushX0();
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[1]));
    EmitPushX0();
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[2]));
    case TASTExpr(ACall.Args.Items[2]).ResolvedType.Kind of
      tyInteger, tySmallInt, tyInt8: Self.Emit(#9'sxtw x2, w0');
      tyUInt32, tyWord, tyByte: Self.Emit(#9'mov w2, w0');
    else
      Self.Emit(#9'mov x2, x0');
    end;
    EmitPopTo('x1');
    EmitPopTo('x0');
    EmitCallSym('_BlaiseMove');
    Exit;
  end;
  { FillByte(Dest, Count, Value) -> _BlaiseFillByte(@Dest, Count, Value),
    Dest already rewritten to an address-of node by the semantic pass. }
  if IsBuiltinCall(ACall, 'FillByte') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 3) then
  begin
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]));
    EmitPushX0();
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[1]));
    case TASTExpr(ACall.Args.Items[1]).ResolvedType.Kind of
      tyInteger, tySmallInt, tyInt8: Self.Emit(#9'sxtw x0, w0');
      tyUInt32, tyWord, tyByte: Self.Emit(#9'mov w0, w0');
    else
      { 64-bit counts are already full width }
    end;
    EmitPushX0();
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[2]));
    Self.Emit(#9'mov w2, w0');
    EmitPopTo('x1');
    EmitPopTo('x0');
    EmitCallSym('_BlaiseFillByte');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'ZeroMem') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 2) then
  begin
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]));
    EmitPushX0();
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[1]));
    Self.Emit(#9'mov x2, x0');
    Self.Emit(#9'movz x1, #0');
    EmitPopTo('x0');
    EmitCallSym('memset');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'RemoveDir') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 1) then
  begin
    EmitBuiltinStrCall1(TASTExpr(ACall.Args.Items[0]), '_RemoveDir');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'ForceDirectories') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 1) then
  begin
    { statement-context ForceDirectories (return value discarded) — the
      expression path is already handled in EmitExprToX0.  Mirrors x86-64. }
    EmitBuiltinStrCall1(TASTExpr(ACall.Args.Items[0]), '_ForceDirectories');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'AppendFile') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 2) then
  begin
    EmitBuiltinStrCall2(TASTExpr(ACall.Args.Items[0]),
      TASTExpr(ACall.Args.Items[1]), '_AppendFile');
    Exit;
  end;
  if (ACall.ResolvedDecl = nil) and (ACall.Args.Count = 3) and
     ((IsBuiltinCall(ACall, 'Delete') and
       (TASTExpr(ACall.Args.Items[0]).ResolvedType <> nil) and
       (TASTExpr(ACall.Args.Items[0]).ResolvedType.Kind = tyDynArray)) or
      IsBuiltinCall(ACall, 'Insert')) then
  begin
    EmitDynArrayDeleteInsert(ACall);
    Exit;
  end;
  if IsBuiltinCall(ACall, 'Delete') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 3) then
  begin
    { Delete(S, I, N): _StringDelete returns the new string — retain it,
      release the old value, store back (x86 parity).  S is reached through
      its ADDRESS (the var-argument walk), so an implicit-Self field, a var
      param and a capture are written where they live -- the slot-name form
      refused FS inside a method }
    EmitVarArgAddrToX0(TASTExpr(ACall.Args.Items[0]));
    EmitPushX0();                                  { [&S] }
    EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[1]));
    EmitPushX0();                                  { [&S][I] }
    EmitInt64ArgToX0(TASTExpr(ACall.Args.Items[2]));
    Self.Emit(#9'mov x2, x0');
    EmitPopTo('x1');
    Self.Emit(#9'ldr x9, [sp]');
    Self.Emit(#9'ldr x0, [x9]');
    EmitCallSym('_StringDelete');
    EmitPushX0();                                  { [&S][new] }
    EmitCallSym('_StringAddRef');
    Self.Emit(#9'ldr x9, [sp, #16]');
    Self.Emit(#9'ldr x0, [x9]');
    EmitCallSym('_StringRelease');
    EmitPopTo('x0');
    EmitPopTo('x9');
    Self.Emit(#9'str x0, [x9]');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'DeleteFile') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 1) then
  begin
    EmitBuiltinStrCall1(TASTExpr(ACall.Args.Items[0]), '_DeleteFile');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'WriteFile') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 2) then
  begin
    EmitBuiltinStrCall2(TASTExpr(ACall.Args.Items[0]),
      TASTExpr(ACall.Args.Items[1]), '_WriteFile');
    Exit;
  end;
  { process-control family (statement context): SetExe/AddArg take (handle,
    string) — the string arg may be an owned transient, so route both slots
    through EmitBuiltinStrCall2; Execute/WaitOnExit/Free take the handle
    pointer only }
  if IsBuiltinCall(ACall, 'ProcessSetExe') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 2) then
  begin
    EmitBuiltinStrCall2(TASTExpr(ACall.Args.Items[0]),
      TASTExpr(ACall.Args.Items[1]), '_ProcessSetExe');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'ProcessAddArg') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 2) then
  begin
    EmitBuiltinStrCall2(TASTExpr(ACall.Args.Items[0]),
      TASTExpr(ACall.Args.Items[1]), '_ProcessAddArg');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'ProcessExecute') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 1) then
  begin
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]));
    EmitCallSym('_ProcessExecute');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'ProcessWaitOnExit') and
     (ACall.ResolvedDecl = nil) and (ACall.Args.Count = 1) then
  begin
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]));
    EmitCallSym('_ProcessWaitOnExit');
    Exit;
  end;
  if IsBuiltinCall(ACall, 'ProcessFree') and (ACall.ResolvedDecl = nil) and
     (ACall.Args.Count = 1) then
  begin
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]));
    EmitCallSym('_ProcessFree');
    Exit;
  end;
  if (IsBuiltinCall(ACall, 'Include') or IsBuiltinCall(ACall, 'Exclude')) and
     (ACall.ResolvedDecl = nil) and (ACall.Args.Count = 2) and
     (TASTExpr(ACall.Args.Items[0]).ResolvedType is TSetTypeDesc) then
  begin
    EmitSetIncludeExclude(ACall, IsBuiltinCall(ACall, 'Include'));
    Exit;
  end;
  if (IsBuiltinCall(ACall, 'Inc') or IsBuiltinCall(ACall, 'Dec')) and
     (ACall.ResolvedDecl = nil) and
     ((ACall.Args.Count = 1) or (ACall.Args.Count = 2)) and
     (TASTExpr(ACall.Args.Items[0]) is TIdentExpr) and
     TIdentExpr(TASTExpr(ACall.Args.Items[0])).IsImplicitSelf and
     (TIdentExpr(TASTExpr(ACall.Args.Items[0])).ImplicitFieldInfo <> nil) then
  begin
    { Inc/Dec(FField[, N]) on an implicit-Self field: field address is
      Self + offset; width-keyed load-adjust-store there }
    if ACall.Args.Count = 2 then
    begin
      Self.EmitExprToX0(TASTExpr(ACall.Args.Items[1]));
      EmitPushX0();
    end;
    EmitLoadSlot('x0', 'Self');
    if TFieldInfo(TIdentExpr(TASTExpr(ACall.Args.Items[0]))
         .ImplicitFieldInfo).Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0',
        TFieldInfo(TIdentExpr(TASTExpr(ACall.Args.Items[0]))
          .ImplicitFieldInfo).Offset);
    Self.Emit(#9'mov x9, x0');
    if ACall.Args.Count = 2 then
      EmitPopTo('x2')
    else
      Self.Emit(#9'movz x2, #1');
    EmitElemLoad(TFieldInfo(TIdentExpr(TASTExpr(ACall.Args.Items[0]))
      .ImplicitFieldInfo).TypeDesc);
    if IsBuiltinCall(ACall, 'Inc') then
      Self.Emit(#9'add x0, x0, x2')
    else
      Self.Emit(#9'sub x0, x0, x2');
    case TFieldInfo(TIdentExpr(TASTExpr(ACall.Args.Items[0]))
           .ImplicitFieldInfo).TypeDesc.RawSize() of
      1: Self.Emit(#9'strb w0, [x9]');
      2: Self.Emit(#9'strh w0, [x9]');
      4: Self.Emit(#9'str w0, [x9]');
    else
      Self.Emit(#9'str x0, [x9]');
    end;
    Exit;
  end;
  if (IsBuiltinCall(ACall, 'Inc') or IsBuiltinCall(ACall, 'Dec')) and
     (ACall.ResolvedDecl = nil) and
     ((ACall.Args.Count = 1) or (ACall.Args.Count = 2)) and
     (TASTExpr(ACall.Args.Items[0]) is TIdentExpr) then
  begin
    { Inc/Dec(X[, N]) on a plain ident lvalue: load, adjust, store.
      A var-param slot holds the caller's ADDRESS — deref both ways. }
    if ACall.Args.Count = 2 then
    begin
      Self.EmitExprToX0(TASTExpr(ACall.Args.Items[1]));
      Self.Emit(#9'mov x2, x0');
    end
    else
      Self.Emit(#9'movz x2, #1');
    if IsCaptured(TIdentExpr(TASTExpr(ACall.Args.Items[0])).Name) then
    begin
      { captured variable: the promoted local's own slot is dead -- adjust
        the storage '_cap.' points at (env field or outer frame slot) }
      Self.Emit(#9'str x2, [sp, #-16]!');
      EmitCapturedLoad(TIdentExpr(TASTExpr(ACall.Args.Items[0])));
      Self.Emit(#9'ldr x2, [sp], #16');
      if IsBuiltinCall(ACall, 'Inc') then
        Self.Emit(#9'add x0, x0, x2')
      else
        Self.Emit(#9'sub x0, x0, x2');
      EmitLoadSlot('x9', '_cap.' + TIdentExpr(TASTExpr(ACall.Args.Items[0])).Name);
      if TIdentExpr(TASTExpr(ACall.Args.Items[0])).ParamMode = pmVar then
        Self.Emit(#9'ldr x9, [x9]');
      if IsEnvCaptured(TIdentExpr(TASTExpr(ACall.Args.Items[0])).Name) or
         (TIdentExpr(TASTExpr(ACall.Args.Items[0])).ParamMode = pmVar) then
        EmitStoreByWidth('x0', 'x9', TASTExpr(ACall.Args.Items[0]).ResolvedType)
      else
      begin
        { an outer 8-byte frame slot is read 64-bit wide: wrap, store full }
        EmitNarrowX0(TASTExpr(ACall.Args.Items[0]).ResolvedType);
        Self.Emit(#9'str x0, [x9]');
      end;
      Exit;
    end;
    if TIdentExpr(TASTExpr(ACall.Args.Items[0])).ParamMode = pmVar then
    begin
      { The var target may be a 1/2/4-byte field or slot: load and store at
        the DECLARED width (an 8-byte str clobbered the bytes after a Byte or
        Integer target), exactly as the field arms above do. }
      EmitLoadSlot('x9', TIdentExpr(TASTExpr(ACall.Args.Items[0])).Name);
      Self.Emit(#9'mov x0, x9');
      EmitElemLoad(TASTExpr(ACall.Args.Items[0]).ResolvedType);
      if IsBuiltinCall(ACall, 'Inc') then
        Self.Emit(#9'add x0, x0, x2')
      else
        Self.Emit(#9'sub x0, x0, x2');
      case TASTExpr(ACall.Args.Items[0]).ResolvedType.RawSize() of
        1: Self.Emit(#9'strb w0, [x9]');
        2: Self.Emit(#9'strh w0, [x9]');
        4: Self.Emit(#9'str w0, [x9]');
      else
        Self.Emit(#9'str x0, [x9]');
      end;
      Exit;
    end;
    EmitLoadSlot('x0', TIdentExpr(TASTExpr(ACall.Args.Items[0])).Name);
    if IsBuiltinCall(ACall, 'Inc') then
      Self.Emit(#9'add x0, x0, x2')
    else
      Self.Emit(#9'sub x0, x0, x2');
    { The slot is 8 bytes and read 64-bit wide, so the result must be wrapped
      to the variable's own width and signedness: Dec on a Byte holding 0
      left -1 in the slot instead of 255. }
    EmitNarrowX0(TASTExpr(ACall.Args.Items[0]).ResolvedType);
    EmitStoreSlot('x0', TIdentExpr(TASTExpr(ACall.Args.Items[0])).Name);
    Exit;
  end;
  { The semantic pass's IsImplicitSelfMethod is authoritative: an empty
    OwnerTypeName must never route an implicit-Self call to the plain-routine
    arm, which passes no Self. }
  if (ACall.ResolvedDecl <> nil) and (ACall.ResolvedDecl is TMethodDecl) and
     (TMethodDecl(ACall.ResolvedDecl).OwnerTypeName = '') and
     not ACall.IsImplicitSelfMethod then
  begin
    if IsMethodPtrType(TMethodDecl(ACall.ResolvedDecl).ResolvedReturnType) then
    begin
      { a DISCARDED closure result still needs its x8 buffer, and the Env
        reference the callee handed over must be dropped }
      Tmp := EmitClosureResultCall(TMethodDecl(ACall.ResolvedDecl),
        ACall.Name, ACall.Args);
      if TProceduralTypeDesc(
           TMethodDecl(ACall.ResolvedDecl).ResolvedReturnType).IsReference then
      begin
        EmitSlotAddr('x9', Tmp);
        Self.Emit(#9'ldr x0, [x9, #8]');
        EmitCallSym('_ClassRelease');
      end;
      Exit;
    end;
    EmitDiscardedPlainCall(TMethodDecl(ACall.ResolvedDecl), ACall.Name,
      ACall.Args);
    Exit;
  end;
  if ACall.IsImplicitSelfMethod and (ACall.ResolvedDecl <> nil) then
  begin
    { bare method call on Self as a statement: Advance(); }
    if (TMethodDecl(ACall.ResolvedDecl).ResolvedReturnType <> nil) and
       NeedsResultBuffer(TMethodDecl(ACall.ResolvedDecl).ResolvedReturnType) then
    begin
      EmitLoadSlot('x0', 'Self');
      EmitDiscardedRecMethodCall(TMethodDecl(ACall.ResolvedDecl), ACall.Name,
        ACall.Args, TMethodDecl(ACall.ResolvedDecl).ResolvedReturnType, ACall);
      Exit;
    end;
    EmitLoadSlot('x0', 'Self');
    EmitMethodCallCommon(TMethodDecl(ACall.ResolvedDecl), ACall.Name,
      ACall.Args);
    { a discarded owned return must still be released }
    if TMethodDecl(ACall.ResolvedDecl).ResolvedReturnType <> nil then
    begin
      if TMethodDecl(ACall.ResolvedDecl).ResolvedReturnType.Kind =
           tyString then
        EmitCallSym('_StringRelease')
      else if TMethodDecl(ACall.ResolvedDecl).ResolvedReturnType.Kind =
              tyClass then
        EmitCallSym('_ClassRelease')
      else if TMethodDecl(ACall.ResolvedDecl).ResolvedReturnType.Kind =
              tyDynArray then
        EmitCallSym('_DynArrayRelease');
    end;
    Exit;
  end;
  if ACall.IsIndirectCall and
     IsMethodPtrType(TTypeDesc(ACall.ResolvedProcType)) then
  begin
    { statement-position call through a closure / method-pointer variable (a
      16-byte fat value): route to EmitFatPtrCall with the fat value's ADDRESS.
      The result (if any) is discarded — EmitFatPtrCall leaves it in x0/d0
      harmlessly, and an owned one is released.  Mirrors the
      expression-position fat-callee arm. }
    EmitProcVarAddr('x9', ACall.Name);
    EmitFatPtrCall('x9',
      TProceduralTypeDesc(ACall.ResolvedProcType), ACall.Args);
    EmitDiscardedProcResult(TProceduralTypeDesc(ACall.ResolvedProcType));
    Exit;
  end;
  if ACall.IsIndirectCall then
  begin
    { statement-position call through a plain procedure pointer: the general
      path, as in expression position; a discarded owned result is released }
    EmitProcVarAddr('x9', ACall.Name);
    EmitFatPtrCall('x9', TProceduralTypeDesc(ACall.ResolvedProcType),
      ACall.Args, False);
    EmitDiscardedProcResult(TProceduralTypeDesc(ACall.ResolvedProcType));
    Exit;
  end;
  if (IsBuiltinCall(ACall, 'Inc') or IsBuiltinCall(ACall, 'Dec')) and
     (ACall.ResolvedDecl = nil) and
     ((ACall.Args.Count = 1) or (ACall.Args.Count = 2)) and
     (TASTExpr(ACall.Args.Items[0]).ResolvedType <> nil) and
     (IsIntFam(TASTExpr(ACall.Args.Items[0]).ResolvedType) or
      (TASTExpr(ACall.Args.Items[0]).ResolvedType.Kind
        in [tyPChar, tyPointer])) then
  begin
    { Inc/Dec on any other lvalue -- a record field, an array element, a
      pointer dereference: address it through a transient @-wrapper (as
      Include does) and load / adjust / store at the target's DECLARED
      width, so it wraps like the type and leaves its neighbours alone.  The
      semantic pass has multiplied a typed pointer's step already. }
    if ACall.Args.Count = 2 then
      Self.EmitExprToX0(TASTExpr(ACall.Args.Items[1]))
    else
      Self.Emit(#9'movz x0, #1');
    EmitPushX0();                                      { [step] }
    IncLVal := TAddrOfExpr.Create();
    try
      IncLVal.Line := ACall.Line;
      IncLVal.Col := ACall.Col;
      IncLVal.Expr := TASTExpr(ACall.Args.Items[0]);
      Self.EmitExprToX0(IncLVal);                      { &target }
    finally
      IncLVal.Expr := nil;   { Args[0] is owned by the call node }
      IncLVal.Free();
    end;
    EmitPopTo('x2');                                   { step }
    Self.Emit(#9'mov x9, x0');
    EmitElemLoad(TASTExpr(ACall.Args.Items[0]).ResolvedType);
    if IsBuiltinCall(ACall, 'Inc') then
      Self.Emit(#9'add x0, x0, x2')
    else
      Self.Emit(#9'sub x0, x0, x2');
    EmitStoreByWidth('x0', 'x9', TASTExpr(ACall.Args.Items[0]).ResolvedType);
    Exit;
  end;
  InternalError('procedure call ''' + ACall.Name + ''' with no lowering ' +
    '(every built-in and resolved routine is handled above)', ACall);
end;

procedure TArm64Backend.EmitWrite(ACall: TProcCall; ANewline: Boolean);
var
  I: Int;
  Arg: TASTExpr;
  K: TTypeKind;
  StartIdx: Int;
  FdMov: string;
begin
  { WriteLn(StdErr, ...): the leading StdErr selects fd 2 and is not itself
    printed (x86-64 EmitWrite parity).  It used to be written as the integer
    2, to stdout, followed by the rest of the line. }
  StartIdx := 0;
  FdMov := #9'movz w0, #1';
  if (ACall.Args.Count > 0) and (ACall.Args.Items[0] is TIdentExpr) and
     SameText(TIdentExpr(ACall.Args.Items[0]).Name, 'StdErr') then
  begin
    StartIdx := 1;
    FdMov := #9'movz w0, #2';
  end;
  for I := StartIdx to ACall.Args.Count - 1 do
  begin
    Arg := TASTExpr(ACall.Args.Items[I]);
    if Arg.ResolvedType <> nil then
      K := Arg.ResolvedType.Kind
    else
      K := tyInteger;
    if (K in [tyString, tyPChar]) or (Arg is TStringLiteral) then
    begin
      Self.EmitExprToX0(Arg);
      if (K = tyString) and ArcBuiltinStrArgOwnsRef(Arg) then
      begin
        { a transient is borrowed by _SysWriteStr — dispose it by shape
          after the write (rc=1 releases; rc=0 AddRef-then-Release) }
        EmitPushX0();
        Self.Emit(#9'mov x1, x0');
        Self.Emit(FdMov);
        EmitCallSym('_SysWriteStr');
        EmitPopTo('x0');
        EmitStrDisposeX0(Arg);
      end
      else
      begin
        Self.Emit(#9'mov x1, x0');
        Self.Emit(FdMov);
        { a PChar has no length header unless it is a literal: write up to
          its NUL }
        if (K = tyPChar) and not (Arg is TStringLiteral) then
          EmitCallSym('_SysWritePChar')
        else
          EmitCallSym('_SysWriteStr');
      end;
    end
    else if K = tyDouble then
    begin
      Self.EmitExprToD0OrConvert(Arg);
      Self.Emit(FdMov);
      EmitCallSym('_SysWriteDouble');
    end
    else if K = tySingle then
    begin
      { a Single is written with 7 significant digits, as on x86-64 and by
        SingleToStr: narrow the (exact) widened value back to s0 }
      Self.EmitExprToS0(Arg);
      Self.Emit(FdMov);
      EmitCallSym('_SysWriteSingle');
    end
    else if K = tyBoolean then
    begin
      Self.EmitExprToX0(Arg);
      Self.Emit(#9'mov w1, w0');
      Self.Emit(FdMov);
      EmitCallSym('_SysWriteBool');
    end
    else if K = tyInt64 then
    begin
      Self.EmitExprToX0(Arg);
      Self.Emit(#9'mov x1, x0');
      Self.Emit(FdMov);
      EmitCallSym('_SysWriteInt64');
    end
    else if K = tyUInt64 then
    begin
      { unsigned writer: the Integer path would print a value with the high
        bit set as a negative number }
      Self.EmitExprToX0(Arg);
      Self.Emit(#9'mov x1, x0');
      Self.Emit(FdMov);
      EmitCallSym('_SysWriteUInt64');
    end
    else if K = tyUInt32 then
    begin
      { the unsigned writer on the low 32 bits, zero-extended: a value above
        High(Int32) printed negative through _SysWriteInt.  Mirrors x86-64. }
      Self.EmitExprToX0(Arg);
      Self.Emit(#9'mov w1, w0');
      Self.Emit(FdMov);
      EmitCallSym('_SysWriteUInt64');
    end
    else if IsIntFam(Arg.ResolvedType) or (Arg is TIntLiteral) then
    begin
      Self.EmitExprToX0(Arg);
      { Pass the full 64-bit value: EmitExprToX0 leaves a 32-bit Integer
        SIGN-extended in x0, so a negative reads correctly as N.  `mov w1, w0`
        would zero-extend the low 32 bits into x1, printing -1 as its unsigned
        value 4294967295 (macOS arm64, 2026-07-24).  Mirrors the tyInt64 arm and
        the IntToStr path, both of which pass x0 whole. }
      Self.Emit(#9'mov x1, x0');
      Self.Emit(FdMov);
      EmitCallSym('_SysWriteInt');
    end
    else
      InternalError('Write/WriteLn argument of a type with no text form ' +
        '(the front end rejects it)', Arg);
  end;
  if ANewline then
  begin
    Self.Emit(FdMov);
    EmitCallSym('_SysWriteNewline');
  end;
end;

procedure TArm64Backend.EmitIf(AStmt: TIfStmt);
var
  ElseL, EndL: string;
begin
  ElseL := NewLabel('else');
  EndL  := NewLabel('endif');
  Self.EmitCondToX0Flushed(AStmt.Condition);
  Self.Emit(Format(#9'cbz x0, %s', [ElseL]));
  Self.EmitStmt(AStmt.ThenStmt);
  Self.Emit(Format(#9'b %s', [EndL]));
  Self.Emit(ElseL + ':');
  if AStmt.ElseStmt <> nil then
    Self.EmitStmt(AStmt.ElseStmt);
  Self.Emit(EndL + ':');
end;

procedure TArm64Backend.EmitWhile(AStmt: TWhileStmt);
var
  TopL, EndL: string;
begin
  TopL := NewLabel('while');
  EndL := NewLabel('wend');
  Self.Emit(TopL + ':');
  Self.EmitCondToX0Flushed(AStmt.Condition);   { flush per iteration (BUG-049) }
  Self.Emit(Format(#9'cbz x0, %s', [EndL]));
  { break/continue target this loop — without the push a break inside a
    while NESTED in a for would silently bind to the outer loop }
  FBreakLbls.Add(EndL);
  FLoopExcDepth.Add(IntToStr(FExcDepth));
  FContLbls.Add(TopL);
  Self.EmitStmt(AStmt.Body);
  FContLbls.Delete(FContLbls.Count - 1);
  FBreakLbls.Delete(FBreakLbls.Count - 1);
  FLoopExcDepth.Delete(FLoopExcDepth.Count - 1);
  Self.Emit(Format(#9'b %s', [TopL]));
  Self.Emit(EndL + ':');
end;

function TArm64Backend.NewExcFrameSlot: string;
begin
  { one static 512-byte, 16-aligned frame slot per emitted try — the body
    is buffered, so lazily growing the frame here is exact (BUG-045). }
  if (FFrameSize and 15) <> 0 then
    AddLocal('__excpad.n' + IntToStr(FExcSlotN), 8);
  Result := '__excf.n' + IntToStr(FExcSlotN);
  FExcSlotN := FExcSlotN + 1;
  if not FFrame.ContainsKey(Result) then
    AddLocal(Result, 512);
end;

procedure TArm64Backend.EmitExcPrologue(const AFrameSlot, AExcLbl,
  ATryLbl: string);
begin
  EmitSlotAddr('x0', AFrameSlot);
  EmitCallSym('_PushExcFrame');
  EmitSlotAddr('x0', AFrameSlot);
  if FPromo <> nil then
    FPromo.NoteTry();
  EmitCallSym('_blaise_setjmp');
  Self.Emit(Format(#9'cbnz w0, %s', [AExcLbl]));
  Self.Emit(ATryLbl + ':');
end;

procedure TArm64Backend.EmitInlineFinally(AFrame: Int);
var
  I, SavedDepth, SavedForN: Int;
  FinBody: TCompoundStmt;
  Bodies: TObjectList;
  ForBase: TList<Int>;
  Brk, Cont, LoopDepth: TStringList;
begin
  { emit frame AFrame's finally body as at its own try statement: at that
    exception depth, with only the frames and loops around the try.  Left
    at the exit point's depth, an Exit in the body unwound this frame
    again and inlined the same body without end, and a Break or Continue
    bound to a loop inside the try body, the one being left
    (BUG-20261203-exit-in-inlined-finally-recursion).  The loops around
    the try were entered at an exception depth no deeper than AFrame; a
    loop inside the try body was entered deeper.  A for loop in the body
    takes the hidden end slot registered for it, the one its normal-path
    emission uses (not yet live: the finally has not run)
    (BUG-20261128-arm64-for-in-finally-exit) }
  FinBody := TCompoundStmt(FFinallyBodies.Items[AFrame]);
  SavedDepth := FExcDepth;
  SavedForN := FForN;
  FForN := FFinallyForBase[AFrame];
  Bodies := TObjectList.Create(False);
  ForBase := TList<Int>.Create();
  Brk := TStringList.Create();
  Cont := TStringList.Create();
  LoopDepth := TStringList.Create();
  try
    for I := AFrame to FFinallyBodies.Count - 1 do
    begin
      Bodies.Add(FFinallyBodies.Items[I]);
      ForBase.Add(FFinallyForBase[I]);
    end;
    while FFinallyBodies.Count > AFrame do
    begin
      FFinallyBodies.Delete(FFinallyBodies.Count - 1);
      FFinallyForBase.Delete(FFinallyForBase.Count - 1);
    end;
    while (FLoopExcDepth.Count > 0) and
          (StrToInt(FLoopExcDepth.Strings[FLoopExcDepth.Count - 1]) > AFrame) do
    begin
      Brk.Insert(0, FBreakLbls.Strings[FBreakLbls.Count - 1]);
      Cont.Insert(0, FContLbls.Strings[FContLbls.Count - 1]);
      LoopDepth.Insert(0, FLoopExcDepth.Strings[FLoopExcDepth.Count - 1]);
      FBreakLbls.Delete(FBreakLbls.Count - 1);
      FContLbls.Delete(FContLbls.Count - 1);
      FLoopExcDepth.Delete(FLoopExcDepth.Count - 1);
    end;
    FExcDepth := AFrame;
    for I := 0 to FinBody.Stmts.Count - 1 do
      EmitStmt(TASTStmt(FinBody.Stmts.Items[I]));
    FExcDepth := SavedDepth;
    for I := 0 to Bodies.Count - 1 do
    begin
      FFinallyBodies.Add(Bodies.Items[I]);
      FFinallyForBase.Add(ForBase[I]);
    end;
    for I := 0 to Brk.Count - 1 do
    begin
      FBreakLbls.Add(Brk.Strings[I]);
      FContLbls.Add(Cont.Strings[I]);
      FLoopExcDepth.Add(LoopDepth.Strings[I]);
    end;
    FForN := SavedForN;
  finally
    Bodies.Free();
    ForBase.Free();
    Brk.Free();
    Cont.Free();
    LoopDepth.Free();
  end;
end;

procedure TArm64Backend.PushHeld(AKind: Int);
begin
  FHeldKinds.Add(AKind);
  FHeldLoops.Add(FBreakLbls.Count);
end;

procedure TArm64Backend.PopHeld;
begin
  FHeldKinds.Delete(FHeldKinds.Count - 1);
  FHeldLoops.Delete(FHeldLoops.Count - 1);
end;

procedure TArm64Backend.EmitNonLocalLeave(ALoopCount, ATargetDepth: Int);
var
  I: Int;
  Kinds, Loops: TList<Int>;
begin
  { A held body the jump leaves began after the target loop was entered
    (or, for Exit, is any held body).  Its pushed slot is the top of the
    machine stack, innermost first: a discarded exception is released (an
    Exit, Break or Continue out of a finally on the exception path drops
    the exception), a handler's copy is dropped.  Left behind, the slot
    leaked the exception and grew the stack on every loop iteration
    (BUG-20261203-nonlocal-exit-leaves-saved-exception).  The entries are
    taken off while the frames unwind, so a finally body run inline there
    does not drop them again. }
  Kinds := TList<Int>.Create();
  Loops := TList<Int>.Create();
  try
    while (FHeldLoops.Count > 0) and
          (FHeldLoops[FHeldLoops.Count - 1] >= ALoopCount) do
    begin
      if FHeldKinds[FHeldKinds.Count - 1] = HELD_EXC then
      begin
        Self.Emit(#9'ldr x0, [sp], #16');
        EmitCallSym('_ClassRelease');
      end
      else
        Self.Emit(#9'add sp, sp, #16');
      Kinds.Add(FHeldKinds[FHeldKinds.Count - 1]);
      Loops.Add(FHeldLoops[FHeldLoops.Count - 1]);
      PopHeld();
    end;
    if ATargetDepth < FExcDepth then
      EmitExcUnwindTo(ATargetDepth);
    for I := Kinds.Count - 1 downto 0 do
    begin
      FHeldKinds.Add(Kinds[I]);
      FHeldLoops.Add(Loops[I]);
    end;
  finally
    Kinds.Free();
    Loops.Free();
  end;
end;

procedure TArm64Backend.EmitExcUnwindTo(ATargetDepth: Int);
var
  I: Int;
begin
  { non-local exit (Exit/Break/Continue) crossing try regions: pop each
    frame and run try/finally bodies inline on the way out
    (EmitInlineFinally) }
  for I := FExcDepth downto ATargetDepth + 1 do
  begin
    EmitCallSym('_PopExcFrame');
    if I - 1 < FFinallyBodies.Count then
    begin
      if FFinallyBodies.Items[I - 1] <> nil then
        EmitInlineFinally(I - 1);
    end;
  end;
end;

procedure TArm64Backend.EmitTryFinally(AStmt: TTryFinallyStmt);
var
  I, FinForN, ShadowTop, ShadowH: Int;
  FrameSlot, ExcL, TryL, EndL: string;
begin
  { the finally body's for loops follow the try body's in registration
    order: known now, for a non-local exit that runs it inline first }
  FinForN := FForN + CountForSlots(AStmt.TryBody);
  { a temporary open across this try belongs to the statement around it,
    which a handler here lets carry on }
  if FUnw <> nil then FUnw.NoteTry();
  FrameSlot := NewExcFrameSlot();
  ExcL := NewLabel('finexc');
  TryL := NewLabel('trybody');
  EndL := NewLabel('finend');
  EmitExcPrologue(FrameSlot, ExcL, TryL);
  FExcDepth := FExcDepth + 1;
  FFinallyBodies.Add(AStmt.FinallyBody);
  FFinallyForBase.Add(FinForN);
  for I := 0 to AStmt.TryBody.Stmts.Count - 1 do
    EmitStmt(TASTStmt(AStmt.TryBody.Stmts.Items[I]));
  EmitCallSym('_PopExcFrame');
  FExcDepth := FExcDepth - 1;
  FFinallyBodies.Delete(FFinallyBodies.Count - 1);
  FFinallyForBase.Delete(FFinallyForBase.Count - 1);
  { the finally body is emitted TWICE — normal path here, exception path
    below.  Both emissions of a for-loop inside the finally must consume
    the SAME hidden __for_end slot (registration allocated only one per
    for statement).  Save the for-slot counter before the normal-path
    finally and rewind to it before the exception-path finally, so the two
    emissions reuse the same slots (they are mutually exclusive at run
    time).  Without this the second emission runs off the end of the
    registered slots — an unregistered-slot store (BUG). }
  FForN := FinForN;
  for I := 0 to AStmt.FinallyBody.Stmts.Count - 1 do
    EmitStmt(TASTStmt(AStmt.FinallyBody.Stmts.Items[I]));
  Self.Emit(Format(#9'b %s', [EndL]));
  { exception path: capture, pop, run the finally, re-raise.  Codegen-time
    depth bookkeeping balances independently per path. }
  FExcDepth := FExcDepth + 1;
  FFinallyBodies.Add(AStmt.FinallyBody);
  FFinallyForBase.Add(FinForN);
  Self.Emit(ExcL + ':');
  EmitCallSym('_CurrentException');
  Self.Emit(#9'str x0, [sp, #-16]!');
  { the finally body may raise a new exception, which replaces this one
    (design D1): a CLASS range over a copy releases it then (it leaked) }
  ShadowTop := FOpndTop;
  ShadowH := UnwShadowOpen(UNW_CLASS);
  EmitCallSym('_PopExcFrame');
  FExcDepth := FExcDepth - 1;
  FFinallyBodies.Delete(FFinallyBodies.Count - 1);
  FFinallyForBase.Delete(FFinallyForBase.Count - 1);
  FForN := FinForN;   { reuse the normal-path finally's for-slot numbers }
  PushHeld(HELD_EXC);
  for I := 0 to AStmt.FinallyBody.Stmts.Count - 1 do
    EmitStmt(TASTStmt(AStmt.FinallyBody.Stmts.Items[I]));
  PopHeld();
  UnwStrOpndClose(ShadowH);
  FOpndTop := ShadowTop;
  Self.Emit(#9'ldr x0, [sp], #16');
  EmitCallSym('_Reraise');
  Self.Emit(EndL + ':');
end;

procedure TArm64Backend.EmitTryExcept(AStmt: TTryExceptStmt);
var
  I, J: Int;
  H: TExceptHandlerClause;
  FrameSlot, ExcL, TryL, EndL, BodyL, NextL: string;
begin
  if FUnw <> nil then FUnw.NoteTry();
  FrameSlot := NewExcFrameSlot();
  ExcL := NewLabel('exch');
  TryL := NewLabel('trybody');
  EndL := NewLabel('excend');
  EmitExcPrologue(FrameSlot, ExcL, TryL);
  FExcDepth := FExcDepth + 1;
  FFinallyBodies.Add(nil);
  FFinallyForBase.Add(0);
  for I := 0 to AStmt.TryBody.Stmts.Count - 1 do
    EmitStmt(TASTStmt(AStmt.TryBody.Stmts.Items[I]));
  EmitCallSym('_PopExcFrame');
  FExcDepth := FExcDepth - 1;
  FFinallyBodies.Delete(FFinallyBodies.Count - 1);
  FFinallyForBase.Delete(FFinallyForBase.Count - 1);
  Self.Emit(Format(#9'b %s', [EndL]));
  Self.Emit(ExcL + ':');
  if AStmt.Handlers.Count > 0 then
  begin
    { capture while our frame is still the top, then pop }
    EmitCallSym('_CurrentException');
    Self.Emit(#9'str x0, [sp, #-16]!');
    EmitCallSym('_PopExcFrame');
    for I := 0 to AStmt.Handlers.Count - 1 do
    begin
      H := TExceptHandlerClause(AStmt.Handlers.Items[I]);
      BodyL := NewLabel('hbody');
      NextL := NewLabel('hnext');
      Self.Emit(#9'ldr x0, [sp]');
      EmitTypeinfoAddrDesc('x1', H.ResolvedType, H.TypeName);
      EmitCallSym('_IsInstance');
      Self.Emit(Format(#9'cbz w0, %s', [NextL]));
      Self.Emit(BodyL + ':');
      if H.VarName <> '' then
      begin
        { bind: the in-flight reference MOVES into the handler var (whose
          scope-exit release disposes of the exception); release any prior
          binding, store }
        EmitLoadHandlerVar(H.VarName);
        EmitCallSym('_ClassRelease');
        Self.Emit(#9'ldr x0, [sp]');
        EmitStoreHandlerVar('x0', H.VarName);
      end;
      FHandlerVars.Add(H.VarName);
      PushHeld(HELD_DROP);
      for J := 0 to H.Body.Stmts.Count - 1 do
        EmitStmt(TASTStmt(H.Body.Stmts.Items[J]));
      PopHeld();
      FHandlerVars.Delete(FHandlerVars.Count - 1);
      { A handler with NO variable disposes of the exception: it drops the
        in-flight reference (BUG-20260720-exception-object-leak; the pointer
        is still at [sp]) }
      if H.VarName = '' then
      begin
        Self.Emit(#9'ldr x0, [sp]');
        EmitCallSym('_ClassRelease');
      end;
      Self.Emit(#9'add sp, sp, #16');
      Self.Emit(Format(#9'b %s', [EndL]));
      Self.Emit(NextL + ':');
    end;
    if AStmt.ElseBody <> nil then
    begin
      FHandlerVars.Add('');
      PushHeld(HELD_DROP);
      for J := 0 to AStmt.ElseBody.Stmts.Count - 1 do
        EmitStmt(TASTStmt(AStmt.ElseBody.Stmts.Items[J]));
      PopHeld();
      FHandlerVars.Delete(FHandlerVars.Count - 1);
      { else HANDLES without a variable — drop the in-flight reference (the
        re-raise path below forwards it and must NOT). }
      Self.Emit(#9'ldr x0, [sp]');
      EmitCallSym('_ClassRelease');
      Self.Emit(#9'add sp, sp, #16');
      Self.Emit(Format(#9'b %s', [EndL]));
    end
    else
    begin
      Self.Emit(#9'ldr x0, [sp], #16');
      EmitCallSym('_Reraise');
    end;
  end
  else
  begin
    { bare except: catch-all body.  Capture the exception BEFORE the frame
      pop, drop the in-flight reference after the body
      (BUG-20260720-exception-object-leak). }
    EmitCallSym('_CurrentException');
    Self.Emit(#9'str x0, [sp, #-16]!');
    EmitCallSym('_PopExcFrame');
    FHandlerVars.Add('');
    PushHeld(HELD_DROP);
    for I := 0 to AStmt.ExceptBody.Stmts.Count - 1 do
      EmitStmt(TASTStmt(AStmt.ExceptBody.Stmts.Items[I]));
    PopHeld();
    FHandlerVars.Delete(FHandlerVars.Count - 1);
    Self.Emit(#9'ldr x0, [sp]');
    EmitCallSym('_ClassRelease');
    Self.Emit(#9'add sp, sp, #16');
  end;
  Self.Emit(EndL + ':');
end;

{ Store AValue into the element whose address is parked on the stack top,
  and drop the park: retain a borrowed managed value (an owned one moves
  in), release the element's previous value, copy an aggregate.  Shared by
  the subscript write and the dynamic-array literal, whose fresh zeroed
  elements make the release a no-op. }
procedure TArm64Backend.EmitElemStoreStacked(AElem: TTypeDesc; AValue: TASTExpr;
  ANode: TASTNode);
var
  Elem: TTypeDesc;
  Ref: TASTStmt;
  RefIdx: string;
  ESz: Int;
begin
  Elem := AElem;
  ESz := Elem.RawSize();
  { the write whose parked address is re-derived after the value: taken
    here and cleared, so a store emitted while the value is evaluated does
    not see it }
  Ref := FElemRefresh;
  RefIdx := FElemRefreshIdx;
  FElemRefresh := nil;
  FElemRefreshIdx := '';
  if Elem.Kind = tyInterface then
  begin
    if Ref = nil then
    begin
      { the element IS an (obj, itab) pair: the shared pair store retains
        the new obj, releases the old one and writes both halves }
      EmitIntfStoreStacked(0, AValue, Elem);
      Exit;
    end;
    { the same pair store, with the element address re-derived once the
      value has been evaluated }
    if not EmitIntfPairToX0X1(AValue, Elem) then
    begin
      Self.Emit(#9'stp x0, x1, [sp, #-16]!');
      EmitCallSym('_ClassAddRef');
      Self.Emit(#9'ldp x0, x1, [sp], #16');
    end;
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');      { [addr][obj,itab] }
    ArmRngFailRelease(Elem, 0, False);
    EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 16);
    Self.Emit(#9'ldr x9, [sp, #16]');
    EmitPairSwapAt('x9', 0, 0);
    Self.Emit(#9'add sp, sp, #16');               { drop the address }
    Exit;
  end;
  if Elem.IsString() or (Elem.Kind in [tyClass, tyDynArray]) then
  begin
    { a dyn-array element (M[I] := D, a ragged array) co-owns its block like
      a string or a class element }
    Self.EmitExprToX0(AValue);
    if not ArcExprOwnsRef(AValue) then
    begin
      EmitPushX0();
      if Elem.IsString() then
        EmitCallSym('_StringAddRef')
      else if Elem.Kind = tyDynArray then
        EmitCallSym('_DynArrayAddRef')
      else
        EmitCallSym('_ClassAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();                              { [addr][val] }
    ArmRngFailRelease(Elem, 0, False);
    EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 16);
    Self.Emit(#9'ldr x9, [sp, #16]');
    if Elem.IsString() then
      EmitArcSwapAt('x9', '_StringRelease')
    else if Elem.Kind = tyDynArray then
      EmitArcSwapAt('x9', '_DynArrayRelease')
    else
      EmitArcSwapAt('x9', '_ClassRelease');
    Self.Emit(#9'add sp, sp, #16');
    Exit;
  end;
  if IsJumboSetType(Elem) then
  begin
    { a jumbo-set element: copy the source bitmap (its value is its address)
      into the element }
    Self.EmitExprToX0(AValue);         { source bitmap address }
    EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 0);
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
    EmitIntLiteral('x2', Elem.RawSize());
    EmitCallSym('memcpy');
    Exit;
  end;
  if IsMethodPtrType(Elem) then
  begin
    { a method pointer / closure element: 16 bytes, Code at +0 and Data /
      Env at +8.  A 'reference to' element co-owns its Env (the new one is
      retained by EmitFatPairToX0X1, the old one released here). }
    EmitFatPairToX0X1(AValue, Elem);
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');      { [elemaddr][pair] }
    ArmRngFailRelease(Elem, 0, False);
    EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 16);
    if ArcTypeIsRefClosure(Elem) then
    begin
      Self.Emit(#9'ldr x9, [sp, #16]');
      EmitPairSwapAt('x9', 0, 8);
      Self.Emit(#9'add sp, sp, #16');            { drop the address }
      Exit;
    end;
    Self.Emit(#9'ldp x0, x1, [sp], #16');
    Self.Emit(#9'ldr x9, [sp], #16');
    Self.Emit(#9'stp x0, x1, [x9]');
    Exit;
  end;
  if Elem.Kind = tyDouble then
  begin
    Self.EmitExprToD0OrConvert(AValue);
    Self.Emit(#9'fmov x0, d0');
  end
  else if Elem.Kind = tySingle then
  begin
    Self.EmitExprToS0(AValue);
    EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 0);
    Self.Emit(#9'ldr x9, [sp], #16');
    Self.Emit(#9'str s0, [x9]');
    Exit;
  end
  else if Elem.Kind = tyRecord then
  begin
    { record element: memcpy from the source record's address — managed
      fields follow the retain-source-then-release-dest discipline.
      A record-returning CALL source has no lvalue: materialise it into the
      scratch first (its +1 field refs transfer), release the dest
      element's old managed refs, then memcpy it -> element (no source
      retain — the transfer is exact).  Mirrors the field-store leg. }
    if IsRecordCallArg(AValue) then
    begin
      EmitRecCallToRret(AValue);   { x0 = result addr; +1 transfers }
      ArmRngFailRelease(Elem, 0, True);
      EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 0);
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      Self.Emit(#9'mov x19, x0');           { the result, across the walk }
      Self.Emit(#9'ldr x22, [sp, #16]');    { the parked element address }
      if not RecretManagedClean(TRecordTypeDesc(Elem)) then
        Self.EmitAggCopyReleaseOld(Elem)
      else
      begin
        Self.Emit(#9'mov x0, x22');
        Self.Emit(#9'mov x1, x19');
        EmitIntLiteral('x2', Elem.RawSize());
        EmitCallSym('memcpy');
      end;
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Self.Emit(#9'add sp, sp, #16');        { drop the element address }
      Exit;
    end;
    if not RecretManagedClean(TRecordTypeDesc(Elem)) then
    begin
      Self.Emit(#9'stp x19, x22, [sp, #-16]!');
      EmitRecAddrToX0(AValue);
      Self.Emit(#9'mov x19, x0');
      EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 16);
      Self.Emit(#9'ldr x22, [sp, #16]');   { the parked element address }
      Self.EmitRecordFieldRetains(TRecordTypeDesc(Elem), 'x19');
      { copy site: no-zero release (BUG-20260720-managed-record-self-assign) }
      Self.EmitAggCopyReleaseOld(TRecordTypeDesc(Elem));
      Self.Emit(#9'ldp x19, x22, [sp], #16');
      Self.Emit(#9'add sp, sp, #16');      { drop the element address }
      Exit;
    end;
    EmitRecAddrToX0(AValue);
    EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 0);
    Self.Emit(#9'mov x1, x0');
    Self.Emit(#9'ldr x0, [sp], #16');      { the parked element address }
    EmitIntLiteral('x2', Elem.RawSize());
    EmitCallSym('memcpy');
    Exit;
  end
  else if IsIntFam(Elem) or
          (Elem.Kind in [tyBoolean, tyPointer, tyPChar]) or
          IsPlainWordRef(Elem) or
          ((Elem.Kind = tySet) and not IsJumboSetType(Elem)) then
  begin
    { a 1-byte element is a byte store: Chr(N) must stay a raw ordinal.  A
      small set is its bitmask in one register (a narrower source set is
      zero-extended by its load), stored at the element's width.  A
      metaclass or plain procedure is one code / typeinfo word. }
    if Elem.RawSize() = 1 then
      EmitByteRhsToX0(AValue)
    else
      Self.EmitExprToX0(AValue);
  end
  else if Elem.Kind = tyStaticArray then
  begin
    { an element that is itself a static array (AA[I] := L, DA[I] := L): copy
      its bytes from the source's address.  Managed elements follow the
      retain-source-then-release-dest discipline (no zeroing, so a
      self-assign is exact); the call result's scratch keeps its own +1,
      dropped at the statement end. }
    Self.Emit(#9'stp x19, x22, [sp, #-16]!');
    EmitRecAddrToX0(AValue);
    Self.Emit(#9'mov x19, x0');
    EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 16);
    Self.Emit(#9'ldr x22, [sp, #16]');   { the parked element address }
    if AggHasManaged(Elem) then
    begin
      Self.EmitManagedAddRefAt(Elem, 'x19');
      Self.EmitAggCopyReleaseOld(Elem);
    end
    else
    begin
      Self.Emit(#9'mov x0, x22');
      Self.Emit(#9'mov x1, x19');
      EmitIntLiteral('x2', Elem.RawSize());
      EmitCallSym('memcpy');
    end;
    Self.Emit(#9'ldp x19, x22, [sp], #16');
    Self.Emit(#9'add sp, sp, #16');      { drop the element address }
    Exit;
  end
  else
    { every element kind the front end admits has an arm above }
    InternalError('array element of an unhandled type', ANode);
  EmitRefreshParkedElemAddr(Ref, RefIdx, ESz, 0);
  Self.Emit(#9'ldr x9, [sp], #16');
  case Elem.RawSize() of
    1: Self.Emit(#9'strb w0, [x9]');
    2: Self.Emit(#9'strh w0, [x9]');   { Word / SmallInt elements }
    4: Self.Emit(#9'str w0, [x9]');
    8: Self.Emit(#9'str x0, [x9]');
  else
    InternalError('array element of an unhandled width', ANode);
  end;
end;

procedure TArm64Backend.EmitStaticElemAssign(AStmt: TStaticSubscriptAssign);
var
  Elem: TTypeDesc;
  RefSlot, SavedRefIdx: string;
  SavedRef: TASTStmt;
begin
  if AStmt.PropWriteInfo <> nil then
  begin
    { Obj[I] := V through a `default` indexed property: a setter call }
    if TPropertyInfo(AStmt.PropWriteInfo).WriteMethod = '' then
      InternalError('default-property write without a setter (the front end ' +
        'rejects a read-only property)', AStmt);
    EmitIndexedPropWrite(TPropertyInfo(AStmt.PropWriteInfo),
      AStmt.PropOwnerType, AStmt.PropOwnerDesc, AStmt.PropAccessorVSlot,
      AStmt.IndexExpr,
      AStmt.ValueExpr, AStmt);
    Exit;
  end;
  { Arr[I] := V for a plain local/global static array.  The element
    ADDRESS is computed first and parked on the stack so the value
    expression (and any ARC release call) cannot invalidate it.
    A var-param STRING / PChar subscript write is handled by the tyString /
    tyPChar branches below (they load the slot and deref once more for a var
    param), so IsVarParam is only a blocker for the aggregate-array forms. }
  if ((AStmt.BaseExpr <> nil) and
      ((AStmt.ResolvedArrayType = nil) or
       not (AStmt.ResolvedArrayType.Kind in [tyStaticArray, tyDynArray,
                                             tyString, tyPChar]))) or
     (AStmt.IsVarParam and
      ((AStmt.ResolvedArrayType = nil) or
       not (AStmt.ResolvedArrayType.Kind in [tyString, tyPChar, tyDynArray,
                                             tyOpenArray, tyStaticArray]))) or
     (AStmt.IsImplicitSelf and ((AStmt.ImplicitFieldInfo = nil) or
       (AStmt.ResolvedArrayType = nil) or
       not (AStmt.ResolvedArrayType.Kind in [tyDynArray, tyStaticArray]))) then
    { the front end rejects these: a multi-dimensional base that is not an
      array, a subscripted var param of a non-array type, an implicit-Self
      subscript of a field that is not an array }
    InternalError('subscript write on an unsupported array form', AStmt);
  if (AStmt.ResolvedArrayType <> nil) and
     (AStmt.ResolvedArrayType.Kind = tyString) then
  begin
    { S[I] := ch with copy-on-write.  x19 holds the ADDRESS of the slot that
      stores the string's data pointer — a local/global slot directly, or the
      caller's variable address for a var/out param.  _StringUnique returns a
      uniquely-owned writable pointer (releasing the old one when it copies);
      store it back so the slot keeps exactly one owned reference, then storeb
      into it.  Without the COW, writing a literal-backed string would hit
      read-only memory.  Mirrors x86-64 (:16340) and QBE (:17676). }
    if (AStmt.BaseExpr <> nil) and ExprMayCall(AStmt.BaseExpr) and
       (AStmt.BaseExpr is TStringSubscriptExpr) and
          (TStringSubscriptExpr(AStmt.BaseExpr).StrExpr.ResolvedType <> nil) and
          ((TStringSubscriptExpr(AStmt.BaseExpr).StrExpr.ResolvedType.Kind = tyDynArray) or
           { a named static array (a global or local, not a var parameter or
             a field): storage nothing in the statement can free }
           ((TStringSubscriptExpr(AStmt.BaseExpr).StrExpr.ResolvedType.Kind = tyStaticArray) and
            (TStringSubscriptExpr(AStmt.BaseExpr).StrExpr is TIdentExpr) and
            not TIdentExpr(TStringSubscriptExpr(AStmt.BaseExpr).StrExpr).IsImplicitSelf and
            (TIdentExpr(TStringSubscriptExpr(AStmt.BaseExpr).StrExpr).ParamMode <> pmVar))) then
    begin
      { a string held in an element whose access runs code
        (Strs[K()][J()] := B): left to right, its slot first -- the array
        holding it pinned to the statement end, so the index and the byte
        cannot free the slot -- then the index, the byte, the store }
      { (any other base is located last, below: its container cannot be
        pinned, and the index or the byte could free it) }
      if TStringSubscriptExpr(AStmt.BaseExpr).StrExpr.ResolvedType.Kind =
         tyStaticArray then
        EmitLValueAddrToX0(AStmt.BaseExpr)
      else
      begin
        Self.EmitExprToX0(TStringSubscriptExpr(AStmt.BaseExpr).StrExpr);
        if not ArcExprOwnsRef(TStringSubscriptExpr(AStmt.BaseExpr).StrExpr) then
        begin
          EmitPushX0();
          EmitCallSym('_DynArrayAddRef');
          EmitPopTo('x0');
        end;
        DeferNativeRelease('_DynArrayRelease');
        EmitPushX0();
        Self.EmitExprToX0(TStringSubscriptExpr(AStmt.BaseExpr).IndexExpr);
        Self.Emit(#9'mov x1, x0');
        EmitPopTo('x0');
        EmitDynIndexCheck('x0', 'x1');
        EmitIntLiteral('x2', 8);
        Self.Emit(#9'mul x1, x1, x2');
        Self.Emit(#9'add x0, x0, x1');
      end;
      EmitPushX0();                                { [slot] }
      Self.EmitExprToX0(AStmt.IndexExpr);
      EmitPushX0();                                { [slot][index] }
      EmitByteRhsToX0(AStmt.ValueExpr);
      EmitPushX0();                                { [slot][index][byte] }
      Self.Emit(#9'str x19, [sp, #-16]!');
      Self.Emit(#9'ldr x19, [sp, #48]');           { the slot }
      Self.Emit(#9'ldr x0, [x19]');
      EmitCallSym('_StringUnique');
      Self.Emit(#9'str x0, [x19]');
      Self.Emit(#9'mov x9, x0');
      Self.Emit(#9'ldr x19, [sp], #16');
      EmitPopTo('x0');                             { byte value }
      EmitPopTo('x1');                             { index }
      Self.Emit(#9'add sp, sp, #16');              { drop the slot }
      EmitDynIndexCheck('x9', 'x1');               { ADR-0145 }
      Self.Emit(#9'add x9, x9, x1');
      Self.Emit(#9'strb w0, [x9]');
      Exit;
    end;
    { left to right: the index, then the byte (the string's slot, located
      last, has no side effect) }
    Self.EmitExprToX0(AStmt.IndexExpr);
    EmitPushX0();                                  { [sp] = index }
    EmitByteRhsToX0(AStmt.ValueExpr);
    EmitPushX0();                                  { [sp] = byte value }
    { preserve x19 (callee-saved) across the _StringUnique call }
    Self.Emit(#9'str x19, [sp, #-16]!');
    if AStmt.BaseExpr <> nil then
    begin
      { a string held in an element or a field (SA[I][J] := B, FS[J] := B):
        the address of its slot, as @ computes it }
      EmitLValueAddrToX0(AStmt.BaseExpr);
      Self.Emit(#9'mov x19, x0');
    end
    else if EmitCapturedBase('x19', AStmt.ArrayName, False,
              AStmt.IsVarParam) then
    begin
      { a captured string: '_cap.' holds the variable's address (a captured
        var param's storage holds the caller's) -- x19 = &slot }
    end
    else
    begin
      EmitSlotAddr('x19', AStmt.ArrayName);        { x19 = &slot }
      if AStmt.IsVarParam then
        { var/out param: the slot holds the caller variable's ADDRESS; the
          string pointer lives one deref further. }
        Self.Emit(#9'ldr x19, [x19]');
    end;
    Self.Emit(#9'ldr x0, [x19]');                  { old data pointer }
    EmitCallSym('_StringUnique');               { x0 = unique writable ptr }
    Self.Emit(#9'str x0, [x19]');                  { write back to slot }
    Self.Emit(#9'mov x9, x0');                     { x9 = unique base }
    Self.Emit(#9'ldr x19, [sp], #16');             { restore x19 }
    EmitPopTo('x0');                               { byte value }
    EmitPopTo('x1');                               { index }
    EmitDynIndexCheck('x9', 'x1');                 { ADR-0145 }
    Self.Emit(#9'add x9, x9, x1');
    Self.Emit(#9'strb w0, [x9]');
    Exit;
  end;
  if (AStmt.ResolvedArrayType <> nil) and
     (AStmt.ResolvedArrayType.Kind = tyPChar) then
  begin
    { P[I] := ch on a PChar: one byte at value+index.  A #0/char literal
      value is a length-1 string literal in the AST — store its byte. }
    if AStmt.BaseExpr <> nil then
    begin
      { PChar(P)[I] := V: the base is a pointer VALUE -- left to right, the
        base, then the index }
      Self.EmitExprToX0(AStmt.BaseExpr);
      EmitPushX0();
      Self.EmitExprToX0(AStmt.IndexExpr);
      Self.Emit(#9'mov x1, x0');
      EmitPopTo('x0');
    end
    else
    begin
      { a named PChar: the index, then the byte, then the pointer (loading
        a variable has no side effect; the value may reassign it), as on
        x86-64 }
      Self.EmitExprToX0(AStmt.IndexExpr);
      EmitPushX0();                                { [index] }
      if (AStmt.ValueExpr is TStringLiteral) then
      begin
        if Length(TStringLiteral(AStmt.ValueExpr).Value) = 0 then
          Self.Emit(#9'movz x0, #0')
        else
          EmitIntLiteral('x0',
            OrdAt(TStringLiteral(AStmt.ValueExpr).Value, 0));
      end
      else
        EmitByteRhsToX0(AStmt.ValueExpr);
      EmitPushX0();                                { [index][byte] }
      EmitLoadSlot('x0', AStmt.ArrayName);
      if AStmt.IsVarParam then
        { var PChar parameter: the slot holds the caller variable's address }
        Self.Emit(#9'ldr x0, [x0]');
      EmitPopTo('x2');                             { byte }
      EmitPopTo('x1');                             { index }
      Self.Emit(#9'add x9, x0, x1');
      Self.Emit(#9'strb w2, [x9]');
      Exit;
    end;
    Self.Emit(#9'add x9, x0, x1');
    if (AStmt.ValueExpr is TStringLiteral) then
    begin
      if Length(TStringLiteral(AStmt.ValueExpr).Value) = 0 then
        Self.Emit(#9'movz x0, #0')
      else
        EmitIntLiteral('x0',
          OrdAt(TStringLiteral(AStmt.ValueExpr).Value, 0));
    end
    else
    begin
      { park the address — the value eval clobbers x9.  EmitByteRhsToX0 keeps
        Chr(N) as the raw ordinal; a _Chr allocation here would strb the low
        byte of the returned pointer. }
      Self.Emit(#9'str x9, [sp, #-16]!');
      EmitByteRhsToX0(AStmt.ValueExpr);
      Self.Emit(#9'ldr x9, [sp], #16');
    end;
    Self.Emit(#9'strb w0, [x9]');
    Exit;
  end;
  if (AStmt.ResolvedArrayType = nil) or
     not (AStmt.ResolvedArrayType.Kind in [tyStaticArray, tyDynArray,
                                           tyOpenArray]) then
    InternalError('subscript write on a non-array base', AStmt);
  if ElemWriteByAddress(AStmt) then
  begin
    EmitElemWriteByAddress(AStmt);
    Exit;
  end;
  if AStmt.ResolvedArrayType.Kind = tyDynArray then
    Elem := TDynArrayTypeDesc(AStmt.ResolvedArrayType).ElementType
  else if AStmt.ResolvedArrayType.Kind = tyOpenArray then
    Elem := TOpenArrayTypeDesc(AStmt.ResolvedArrayType).ElementType
  else
    Elem := TStaticArrayTypeDesc(AStmt.ResolvedArrayType).ElementType;
  if AStmt.BaseExpr = nil then
  begin
    Self.EmitExprToX0(AStmt.IndexExpr);
    { static array with a non-zero LowBound: rebase the index to 0 before
      scaling (BUG-050) — a[5] of array[5..9] is element 0.  Dyn arrays are
      always 0-based.  A negative low bound rebases via `add` (subtracting a
      negative) to avoid an invalid `sub #-N` immediate. }
    if (AStmt.ResolvedArrayType.Kind = tyStaticArray) and
       (TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound <> 0) then
    begin
      if TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound > 0 then
        EmitAddSubImm('sub', 'x0', 'x0',
          TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound)
      else
        EmitAddSubImm('add', 'x0', 'x0',
          -TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound);
    end;
    EmitPushX0();
  end;
  if AStmt.BaseExpr <> nil then
  begin
    { left to right: the inner array, then the index (then the value) }
    { -- except that an inner array free of calls is located after an index
      that may run code, which could resize or move it }
    if ExprMayCall(AStmt.IndexExpr) and not ExprMayCall(AStmt.BaseExpr) then
    begin
      Self.EmitExprToX0(AStmt.IndexExpr);
      { static array with a non-zero LowBound: rebase the index to 0 before
        scaling (BUG-050) — a[5] of array[5..9] is element 0.  Dyn arrays are
        always 0-based.  A negative low bound rebases via `add` (subtracting a
        negative) to avoid an invalid `sub #-N` immediate. }
      if (AStmt.ResolvedArrayType.Kind = tyStaticArray) and
         (TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound <> 0) then
      begin
        if TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound > 0 then
          EmitAddSubImm('sub', 'x0', 'x0',
            TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound)
        else
          EmitAddSubImm('add', 'x0', 'x0',
            -TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound);
      end;
      EmitPushX0();                            { [index] }

      { a chained / multi-dimensional write G[I][J] := V (and the desugared
        G[I, J]): BaseExpr yields the inner array -- its storage address for a
        static array, its data pointer (the value) for a dyn array }
      if AStmt.ResolvedArrayType.Kind = tyStaticArray then
        EmitArrayStorageAddr(AStmt.BaseExpr)
      else
      begin
        Self.EmitExprToX0(AStmt.BaseExpr);
        { F()[I] := V: the call's owned reference is released at the
          statement boundary, after the store (BUG-20261017).  A borrowed
          inner array (M[I][J] := V) is pinned the same way when V may run
          code: V could resize M[I] and free the block the store targets }
        if ArcExprOwnsRef(AStmt.BaseExpr) then
          DeferNativeRelease('_DynArrayRelease')
        else if ExprMayCall(AStmt.ValueExpr) or ExprMayCall(AStmt.IndexExpr) then
        begin
          EmitPushX0();
          EmitCallSym('_DynArrayAddRef');
          EmitPopTo('x0');
          DeferNativeRelease('_DynArrayRelease');
        end;
      end;
      EmitPopTo('x1');                         { index }
    end
    else
    begin

      { a chained / multi-dimensional write G[I][J] := V (and the desugared
        G[I, J]): BaseExpr yields the inner array -- its storage address for a
        static array, its data pointer (the value) for a dyn array }
      if AStmt.ResolvedArrayType.Kind = tyStaticArray then
        EmitArrayStorageAddr(AStmt.BaseExpr)
      else
      begin
        Self.EmitExprToX0(AStmt.BaseExpr);
        { F()[I] := V: the call's owned reference is released at the
          statement boundary, after the store (BUG-20261017).  A borrowed
          inner array (M[I][J] := V) is pinned the same way when V may run
          code: V could resize M[I] and free the block the store targets }
        if ArcExprOwnsRef(AStmt.BaseExpr) then
          DeferNativeRelease('_DynArrayRelease')
        else if ExprMayCall(AStmt.ValueExpr) or ExprMayCall(AStmt.IndexExpr) then
        begin
          EmitPushX0();
          EmitCallSym('_DynArrayAddRef');
          EmitPopTo('x0');
          DeferNativeRelease('_DynArrayRelease');
        end;
      end;
      EmitPushX0();                            { [base] }
      Self.EmitExprToX0(AStmt.IndexExpr);
      { static array with a non-zero LowBound: rebase the index to 0 before
        scaling (BUG-050) — a[5] of array[5..9] is element 0.  Dyn arrays are
        always 0-based.  A negative low bound rebases via `add` (subtracting a
        negative) to avoid an invalid `sub #-N` immediate. }
      if (AStmt.ResolvedArrayType.Kind = tyStaticArray) and
         (TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound <> 0) then
      begin
        if TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound > 0 then
          EmitAddSubImm('sub', 'x0', 'x0',
            TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound)
        else
          EmitAddSubImm('add', 'x0', 'x0',
            -TStaticArrayTypeDesc(AStmt.ResolvedArrayType).LowBound);
      end;
      Self.Emit(#9'mov x1, x0');               { index }
      EmitPopTo('x0');                         { base }
    end;
  end
  else if AStmt.IsImplicitSelf then
  begin
    EmitLoadSlot('x0', 'Self');
    if AStmt.ResolvedArrayType.Kind = tyDynArray then
      { dyn-array FIELD of Self: the field slot holds a data POINTER — deref it }
      Self.Emit(Format(#9'ldr x0, [x0, #%d]',
        [TFieldInfo(AStmt.ImplicitFieldInfo).Offset]))
    else if TFieldInfo(AStmt.ImplicitFieldInfo).Offset <> 0 then
      { static-array FIELD of Self: the inline array storage IS at Self+offset
        — the base is that ADDRESS, no deref (leg 16) }
      EmitAddSubImm('add', 'x0', 'x0',
        TFieldInfo(AStmt.ImplicitFieldInfo).Offset);
  end
  else if AStmt.ResolvedArrayType.Kind = tyOpenArray then
  begin
    { an open-array parameter -- var, const or value alike -- arrives as the
      caller's element-0 pointer (the (data, high) pair ABI, never an extra
      level of indirection), so the slot value IS the base }
    if IsCaptured(AStmt.ArrayName) then
    begin
      EmitLoadSlot('x0', '_cap.' + AStmt.ArrayName);
      Self.Emit(#9'ldr x0, [x0]');
    end
    else
      EmitLoadSlot('x0', AStmt.ArrayName);
  end
  else if IsCaptured(AStmt.ArrayName) then
  begin
    { captured: '_cap.' holds the storage address (a var param's storage
      holds the caller's address, one more deref).  A dyn array's data
      pointer is the value stored there; a static array IS that storage. }
    EmitLoadSlot('x0', '_cap.' + AStmt.ArrayName);
    if AStmt.IsVarParam then
      Self.Emit(#9'ldr x0, [x0]');
    if AStmt.ResolvedArrayType.Kind = tyDynArray then
      Self.Emit(#9'ldr x0, [x0]');
  end
  else if AStmt.ResolvedArrayType.Kind = tyDynArray then
  begin
    EmitLoadSlot('x0', AStmt.ArrayName);  { data pointer value }
    { a var dyn-array parameter's slot holds the caller variable's address }
    if AStmt.IsVarParam then
      Self.Emit(#9'ldr x0, [x0]');
  end
  else if AStmt.IsVarParam then
    { a var static-array parameter: the slot holds the caller's array
      address, which IS the element-0 base }
    EmitLoadSlot('x0', AStmt.ArrayName)
  else
    EmitSlotAddr('x0', AStmt.ArrayName);
  if AStmt.BaseExpr = nil then
    EmitPopTo('x1');
  if AStmt.ResolvedArrayType.Kind = tyDynArray then
    EmitDynIndexCheck('x0', 'x1');
  { a named dynamic array: the address parked below is re-derived after the
    value, which may resize or replace the array (the store landed in the
    block it freed); the checked index is kept for that }
  RefSlot := '';
  if ((AStmt.ResolvedArrayType.Kind = tyDynArray) and (AStmt.BaseExpr = nil)) or
     { a static array reached through a chain free of calls (DA[I][J] := V):
       V could resize DA and move it, so it is located again after V }
     ((AStmt.ResolvedArrayType.Kind = tyStaticArray) and
      (AStmt.BaseExpr <> nil) and not ExprMayCall(AStmt.BaseExpr) and
      ExprMayCall(AStmt.ValueExpr)) then
  begin
    RefSlot := '__eidx.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    if not FFrame.ContainsKey(RefSlot) then
      AddLocal(RefSlot, 8);
    EmitStoreSlot('x1', RefSlot);
  end;
  EmitIntLiteral('x2', Elem.RawSize());
  Self.Emit(#9'mul x1, x1, x2');
  Self.Emit(#9'add x0, x0, x1');
  EmitPushX0();                                { [elemaddr] }
  SavedRef := FElemRefresh;
  SavedRefIdx := FElemRefreshIdx;
  if RefSlot <> '' then
  begin
    FElemRefresh := AStmt;
    FElemRefreshIdx := RefSlot;
  end
  else
  begin
    FElemRefresh := nil;
    FElemRefreshIdx := '';
  end;
  EmitElemStoreStacked(Elem, AStmt.ValueExpr, AStmt);
  FElemRefresh := SavedRef;
  FElemRefreshIdx := SavedRefIdx;
end;

procedure TArm64Backend.EmitDynNamedBaseToX0(AStmt: TStaticSubscriptAssign);
begin
  if AStmt.BaseExpr <> nil then
    { a static array reached through a chain free of calls: its storage }
    EmitArrayStorageAddr(AStmt.BaseExpr)
  else if AStmt.IsImplicitSelf then
  begin
    EmitLoadSlot('x0', 'Self');
    Self.Emit(Format(#9'ldr x0, [x0, #%d]',
      [TFieldInfo(AStmt.ImplicitFieldInfo).Offset]));
  end
  else if IsCaptured(AStmt.ArrayName) then
  begin
    EmitLoadSlot('x0', '_cap.' + AStmt.ArrayName);
    if AStmt.IsVarParam then
      Self.Emit(#9'ldr x0, [x0]');
    Self.Emit(#9'ldr x0, [x0]');
  end
  else
  begin
    EmitLoadSlot('x0', AStmt.ArrayName);
    if AStmt.IsVarParam then
      Self.Emit(#9'ldr x0, [x0]');
  end;
end;

procedure TArm64Backend.EmitRefreshParkedElemAddr(ARef: TASTStmt;
  const AIdx: string; AElemSize, AOff: Int);
var
  Sub: TStaticSubscriptAssign;
  Hold: Int;
  SLoad, SReg, SSym: string;
  SRec: TRecordTypeDesc;
begin
  { the array as it is now: base, the checked index, a second check (the
    value may have shrunk it), the element address over the parked one }
  if ARef = nil then
  begin
    DisarmRngFailRelease();
    Exit;
  end;
  { the release arming belongs to this routine's own check: set aside while
    the base is located (locating DA[I] emits a check of its own) }
  SLoad := FRngFailLoad;
  SReg := FRngFailReg;
  SSym := FRngFailSym;
  SRec := FRngFailRec;
  DisarmRngFailRelease();
  Sub := nil;
  if ARef is TStaticSubscriptAssign then
    Sub := TStaticSubscriptAssign(ARef);
  Hold := 16;
  if Sub = nil then
  begin
    { a Single value waits in s0, and reading a held receiver calls }
    Self.Emit(#9'str d0, [sp, #-16]!');
    Hold := 32;
  end;
  Self.Emit(#9'stp x0, x1, [sp, #-16]!');
  if ((Sub = nil) or (Sub.BaseExpr <> nil)) and (SLoad <> '') then
  begin
    { locating a static array inside a dynamic one emits that array's
      own checks (DA[I]): the parked value is released by any of them }
    FRngFailLoad := SLoad;
    FRngFailReg := SReg;
    FRngFailSym := SSym;
    FRngFailRec := SRec;
    FRngFailSlot := '__rngv.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    if not FFrame.ContainsKey(FRngFailSlot) then
      AddLocal(FRngFailSlot, 8);
    if (SRec = nil) and (Pos('#8]', SLoad) >= 0) then
      Self.Emit(#9'ldr x0, [sp, #8]')            { a closure's Env half }
    else
      Self.Emit(#9'ldr x0, [sp]');
    EmitStoreSlot('x0', FRngFailSlot);
    Self.Emit(#9'ldr x0, [sp]');                 { restore the value }
  end;
  if Sub = nil then
  begin
    EmitFieldAssignSlotAddrToX0(TFieldAssignment(ARef));
    DisarmRngFailRelease();
    EmitAddSubImm('add', 'x9', 'sp', AOff + Hold);
    Self.Emit(#9'str x0, [x9]');
    Self.Emit(#9'ldp x0, x1, [sp], #16');
    Self.Emit(#9'ldr d0, [sp], #16');
    Exit;
  end;
  EmitDynNamedBaseToX0(Sub);
  EmitLoadSlot('x1', AIdx);
  if Sub.ResolvedArrayType.Kind = tyDynArray then
  begin
    FRngFailLoad := SLoad;
    FRngFailReg := SReg;
    FRngFailSym := SSym;
    FRngFailRec := SRec;
    EmitDynIndexCheck('x0', 'x1');
  end;
  DisarmRngFailRelease();
  EmitIntLiteral('x2', AElemSize);
  Self.Emit(#9'mul x1, x1, x2');
  Self.Emit(#9'add x0, x0, x1');
  EmitAddSubImm('add', 'x9', 'sp', AOff + 16);
  Self.Emit(#9'str x0, [x9]');
  Self.Emit(#9'ldp x0, x1, [sp], #16');
end;

procedure TArm64Backend.EmitRaise(AStmt: TRaiseStmt);
var
  SkipL: string;
  Mark: Int;
begin
  if AStmt.Expr = nil then
  begin
    { bare re-raise: the in-flight exception.  Inside a handler that binds
      a variable, the variable OWNS the exception (the binding moved the
      in-flight reference into it), so the reference moves back out: the
      variable is cleared, unreleased, before the re-raise.  Left in place,
      an outer handler of this routine rebinding a same-named variable
      released the object (a use-after-free), and a differently named one
      shared the reference (released twice at scope exit).  A re-raise that
      leaves the routine never runs its scope-exit release, so an added
      reference would leak there instead.

      The exception re-raised is the one the VARIABLE holds, not the RTL's
      current exception: that is the LAST one raised, so after a nested
      try/except in the handler body had handled its own exception, a bare
      `raise;` re-raised the inner one -- already released -- and the
      program aborted.  Every handler has a variable (the semantic pass
      gives a variable-less one a hidden __excv.<n>).  One the body set to
      nil falls back to the current exception. }
    if (FHandlerVars.Count > 0) and
       (FHandlerVars[FHandlerVars.Count - 1] <> '') and
       (FHandlerVars[FHandlerVars.Count - 1] <> HANDLER_ROUTINE_MARK) then
    begin
      SkipL := NewLabel('rrvar');
      EmitLoadHandlerVar(FHandlerVars[FHandlerVars.Count - 1]);
      Self.Emit(Format(#9'cbnz x0, %s', [SkipL]));
      EmitCallSym('_CurrentException');
      Self.Emit(SkipL + ':');
      EmitPushX0();
      EmitStoreHandlerVar('xzr', FHandlerVars[FHandlerVars.Count - 1]);
      EmitPopTo('x0');
    end
    else
      EmitCallSym('_CurrentException');
    EmitCallSym('_Reraise');
    Exit;
  end;
  { No receiver is held while the operand is lowered (raise
    Factory.MakeError()): the hold's release would never run. }
  Mark := FPendingRelCount;
  FNoRecvHold := True;
  Self.EmitExprToX0(AStmt.Expr);
  FNoRecvHold := False;
  { the in-flight exception owns one reference: an owned operand (a
    constructor or a call) hands its +1 over, a borrowed one (a variable,
    a field) is retained for it }
  if not ArcExprOwnsRef(AStmt.Expr) then
  begin
    EmitPushX0();
    EmitCallSym('_ClassAddRef');
    EmitPopTo('x0');
  end;
  { The operand's deferred releases -- a base it read a field off, a weak
    read parked by _WeakLoad -- are released now, as at the end of any
    statement: _Raise never returns to the statement's end.  The exception
    holds its own reference by now, so releasing a base whose graph also
    holds it cannot free it (BUG-049).  Mirrors the x86-64 backend.
    What the enclosing statements hold -- a for-in's collection -- stays
    pending: its unwind range is still open, so the unwinder releases it. }
  if FPendingRelCount > Mark then
  begin
    EmitPushX0();
    FlushNativePendingReleases(Mark);
    EmitPopTo('x0');
  end;
  EmitCallSym('_Raise');
end;

procedure TArm64Backend.EmitRepeat(AStmt: TRepeatStmt);
var
  TopL, CondL, EndL: string;
begin
  { repeat..until: body always runs once; break/continue target the
    loop's exit / condition re-test }
  TopL := NewLabel('rep');
  CondL := NewLabel('rcond');
  EndL := NewLabel('rend');
  FBreakLbls.Add(EndL);
  FLoopExcDepth.Add(IntToStr(FExcDepth));
  FContLbls.Add(CondL);
  Self.Emit(TopL + ':');
  EmitStmtList(AStmt.Body.Stmts);
  Self.Emit(CondL + ':');
  Self.EmitCondToX0Flushed(AStmt.Condition);   { flush per iteration (BUG-049) }
  Self.Emit(Format(#9'cbz x0, %s', [TopL]));
  Self.Emit(EndL + ':');
  FBreakLbls.Delete(FBreakLbls.Count - 1);
  FLoopExcDepth.Delete(FLoopExcDepth.Count - 1);
  FContLbls.Delete(FContLbls.Count - 1);
end;

procedure TArm64Backend.EmitCase(AStmt: TCaseStmt);
var
  I, J: Int;
  Br: TCaseBranch;
  EndL, NextL, BodyL, SkipL: string;
  CaseMark: Int;

  { Every path out of the dispatch takes the selector off the stack and
    disposes an owned string selector BEFORE a branch body runs: a body can
    leave by Exit, Break, Continue or a raise, and one that did so from
    inside the selector's bracket left 16 bytes of stack behind -- a loop of
    Continues ran the stack out -- and leaked the string. }
  procedure DropSelector;
  begin
    if AStmt.IsStringCase and ArcBuiltinStrArgOwnsRef(AStmt.Selector) then
    begin
      EmitPopTo('x0');
      EmitStrDisposeX0(AStmt.Selector);
    end
    else
      Self.Emit(#9'add sp, sp, #16');
  end;

  { compare the selector, in x0, with a label by value }
  procedure CompareLabel(ALabel: TASTExpr);
  begin
    Self.EmitExprToX0Aux(ALabel);
    if ClampsForCompare(AStmt.Selector, ALabel) then
      Self.EmitClampToInt64('x0');
    if ClampsForCompare(ALabel, AStmt.Selector) then
      Self.EmitClampToInt64('x1');
    Self.Emit(#9'cmp x0, x1');
  end;

begin
  { chained compares — selector evaluated ONCE and kept on the stack
    across the branch tests (a value expression can be a call).  Ordinal
    labels compare registers; string labels compare content via
    _StringEquals (a pointer cmp would be silently wrong). }
  EndL := NewLabel('cend');
  CaseMark := FPendingRelCount;
  Self.EmitExprToX0(AStmt.Selector);
  EmitPushX0();
  { the selector may read a field off a transient; it is now safely on the
    stack, so flush its deferred base (x0 is free).  Evaluated once (BUG-049). }
  FlushNativePendingReleases(CaseMark);
  for I := 0 to AStmt.Branches.Count - 1 do
  begin
    Br := TCaseBranch(AStmt.Branches.Items[I]);
    NextL := NewLabel('cnxt');
    BodyL := NewLabel('cbody');
    for J := 0 to Br.Values.Count - 1 do
    begin
      if AStmt.IsStringCase then
      begin
        { label values are string constants by grammar — immortal, so
          the value needs no disposal }
        Self.EmitExprToX0(TASTExpr(Br.Values.Items[J]));
        Self.Emit(#9'mov x1, x0');
        Self.Emit(#9'ldr x0, [sp]');
        EmitCallSym('_StringEquals');
        Self.Emit(Format(#9'cbnz x0, %s', [BodyL]));
      end
      else if TASTExpr(Br.Values.Items[J]) is TSetRangeExpr then
      begin
        { `lo..hi:` -- an inclusive range test, each bound compared by
          value as in any comparison }
        SkipL := NewLabel('crng');
        Self.Emit(#9'ldr x0, [sp]');
        CompareLabel(TSetRangeExpr(Br.Values.Items[J]).LowExpr);
        if CompareIsUnsigned(AStmt.Selector,
             TSetRangeExpr(Br.Values.Items[J]).LowExpr) then
          Self.Emit(Format(#9'b.lo %s', [SkipL]))
        else
          Self.Emit(Format(#9'b.lt %s', [SkipL]));
        Self.Emit(#9'ldr x0, [sp]');
        CompareLabel(TSetRangeExpr(Br.Values.Items[J]).HighExpr);
        if CompareIsUnsigned(AStmt.Selector,
             TSetRangeExpr(Br.Values.Items[J]).HighExpr) then
          Self.Emit(Format(#9'b.ls %s', [BodyL]))
        else
          Self.Emit(Format(#9'b.le %s', [BodyL]));
        Self.Emit(SkipL + ':');
      end
      else
      begin
        Self.Emit(#9'ldr x0, [sp]');
        CompareLabel(TASTExpr(Br.Values.Items[J]));
        Self.Emit(Format(#9'b.eq %s', [BodyL]));
      end;
    end;
    Self.Emit(Format(#9'b %s', [NextL]));
    Self.Emit(BodyL + ':');
    DropSelector();
    EmitStmt(Br.Stmt);
    Self.Emit(Format(#9'b %s', [EndL]));
    Self.Emit(NextL + ':');
  end;
  DropSelector();
  if AStmt.ElseStmt <> nil then
    EmitStmt(AStmt.ElseStmt);
  Self.Emit(EndL + ':');
end;

procedure TArm64Backend.EmitExprToX0Aux(AExpr: TASTExpr);
begin
  { evaluate AExpr into x1 while [sp] holds a live value: literal/const
    values only (case branch values are literals by grammar) }
  if AExpr is TIntLiteral then
  begin
    EmitIntLiteral('x1', TIntLiteral(AExpr).Value);
    Exit;
  end;
  if (AExpr is TIdentExpr) and TIdentExpr(AExpr).IsConstant then
  begin
    EmitIntLiteral('x1', TIdentExpr(AExpr).ConstValue);
    Exit;
  end;
  if (AExpr is TFuncCallExpr) and
     IsBuiltinCall(TFuncCallExpr(AExpr), 'Ord') and
     (TFuncCallExpr(AExpr).Args.Count = 1) then
  begin
    { Ord(x) as a case value is compile-time foldable: a one-char
      literal folds to its byte, a constant ident to its value }
    if (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]) is TStringLiteral)
       and (Length(TStringLiteral(
         TFuncCallExpr(AExpr).Args.Items[0]).Value) = 1) then
    begin
      EmitIntLiteral('x1', StrAt(TStringLiteral(
        TFuncCallExpr(AExpr).Args.Items[0]).Value, 0));
      Exit;
    end;
    if (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]) is TIdentExpr) and
       TIdentExpr(TFuncCallExpr(AExpr).Args.Items[0]).IsConstant and
       not TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.IsString() then
    begin
      EmitIntLiteral('x1', TIdentExpr(
        TFuncCallExpr(AExpr).Args.Items[0]).ConstValue);
      Exit;
    end;
    if TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]) is TIntLiteral then
    begin
      EmitIntLiteral('x1', TIntLiteral(
        TFuncCallExpr(AExpr).Args.Items[0]).Value);
      Exit;
    end;
  end;
  { any other constant label (e.g. a negative literal, -5, which parses as a
    unary minus): evaluate it normally into x1, then restore the selector,
    which the contract above keeps live at [sp] }
  Self.EmitExprToX0(AExpr);
  Self.Emit(#9'mov x1, x0');
  Self.Emit(#9'ldr x0, [sp]');
end;

procedure TArm64Backend.EmitFor(AStmt: TForStmt);
var
  TopL, EndL, ContL, LastL: string;
  EndSlot: string;
  ForMark: Int;
  Tested: TASTExpr;

  { x0 holds the bound whose sign is tested before the loop }
  procedure KeepTested;
  begin
    EmitNarrowX0(Tested.ResolvedType);
    EmitPushX0();
  end;

  { the counter is a plain slot, unless a closure or nested routine captured
    it: then it lives behind its '_cap.' pointer (in a packed env, at its
    declared width) and the loop must read and write THAT storage so the
    loop and the closures agree on one variable }
  procedure LoadCounter;
  begin
    if IsCaptured(AStmt.VarName) and (AStmt.VarType <> nil) then
    begin
      EmitLoadSlot('x0', '_cap.' + AStmt.VarName);
      EmitElemLoad(AStmt.VarType);
    end
    else
      EmitLoadSlot('x0', AStmt.VarName);
  end;

  procedure StoreCounter;
  begin
    if IsCaptured(AStmt.VarName) and (AStmt.VarType <> nil) then
    begin
      EmitLoadSlot('x9', '_cap.' + AStmt.VarName);
      case AStmt.VarType.RawSize() of
        1: Self.Emit(#9'strb w0, [x9]');
        2: Self.Emit(#9'strh w0, [x9]');
        4: Self.Emit(#9'str w0, [x9]');
      else
        Self.Emit(#9'str x0, [x9]');
      end;
    end
    else
    begin
      { the 8-byte slot is read back 64-bit wide, so the final step past a
        narrow counter's limit is wrapped to its type first (a Byte counter
        ending at 255 was left holding 256) }
      if IsIntFam(AStmt.VarType) then
        EmitNarrowX0(AStmt.VarType);
      EmitStoreSlot('x0', AStmt.VarName);
    end;
  end;

  procedure StepCounter;
  begin
    if CounterReg() <> '' then
    begin
      { a promoted counter steps in its register, wrapped as StoreCounter
        wraps it }
      if AStmt.IsDownTo then
        Self.Emit(Format(#9'sub %s, %s, #1', [CounterReg(), CounterReg()]))
      else
        Self.Emit(Format(#9'add %s, %s, #1', [CounterReg(), CounterReg()]));
      if IsIntFam(AStmt.VarType) then
        EmitNarrowReg(CounterReg(), AStmt.VarType);
      Exit;
    end;
    { the counter is in x0: CompareCounter loaded it }
    if AStmt.IsDownTo then
      Self.Emit(#9'sub x0, x0, #1')
    else
      Self.Emit(#9'add x0, x0, #1');
    StoreCounter();
  end;

  procedure EmitCounterCmp;
  begin
    if IsNarrow32Ord(AStmt.VarType) then
      Self.Emit(#9'cmp w0, w1')
    else
      Self.Emit(#9'cmp x0, x1');
  end;

  { the counter's and the bound's pool registers, or '' }
  function CounterReg: string;
  begin
    Result := '';
    if (FPromo <> nil) and not IsCaptured(AStmt.VarName) then
      Result := FPromo.RegOf(AStmt.VarName);
  end;

  function BoundReg: string;
  begin
    Result := '';
    if FPromo <> nil then
      Result := FPromo.RegOf(EndSlot);
  end;

  { compare the counter with the bound: in their registers when both are
    promoted, else through x0 and x1 }
  procedure CompareCounter;
  begin
    if (CounterReg() <> '') and (BoundReg() <> '') then
    begin
      if IsNarrow32Ord(AStmt.VarType) then
        Self.Emit(Format(#9'cmp w%s, w%s',
          [Copy(CounterReg(), 1, Length(CounterReg()) - 1),
           Copy(BoundReg(), 1, Length(BoundReg()) - 1)]))
      else
        Self.Emit(Format(#9'cmp %s, %s', [CounterReg(), BoundReg()]));
      Exit;
    end;
    EmitLoadSlot('x1', EndSlot);
    LoadCounter();
    EmitCounterCmp();
  end;

begin
  { the pre-pass registered one hidden end slot per for statement, consumed
    here in the same walk order }
  EndSlot := '__for_end.n' + IntToStr(FForN);
  FForN := FForN + 1;
  TopL  := NewLabel('for');
  EndL  := NewLabel('fend');
  ContL := NewLabel('fcont');
  LastL := NewLabel('flast');
  ForMark := FPendingRelCount;
  Tested := ForBoundToTest(AStmt, AStmt.VarType);
  Self.EmitExprToX0(AStmt.StartExpr);
  if Tested = AStmt.StartExpr then
    KeepTested();
  StoreCounter();
  Self.EmitExprToX0(AStmt.EndExpr);      { bound evaluated ONCE }
  if Tested = AStmt.EndExpr then
    KeepTested();
  { the bound has the counter's type, as the start has: a Byte counter never
    equals 300 }
  if IsIntFam(AStmt.VarType) then
    EmitNarrowX0(AStmt.VarType);
  { the bound is a promotion candidate after the declared names }
  if FPromo <> nil then
    FPromo.NoteHidden(EndSlot);
  EmitStoreSlot('x0', EndSlot);
  { start/end bounds may read a field off a transient; both are now stored to
    slots (x0 free), so flush their deferred bases once — the per-iteration
    test only RELOADS the slots, so a single flush suffices (BUG-049). }
  FlushNativePendingReleases(ForMark);
  if Tested <> nil then
  begin
    { a negative bound of an unsigned counter: the range is empty }
    EmitPopTo('x0');
    Self.Emit(#9'cmp x0, #0');
    Self.Emit(Format(#9'b.lt %s', [EndL]));
  end;
  { The loop leaves when the counter EQUALS the end, tested BEFORE the
    step: stepping first and then comparing overflowed a counter whose end
    is its type's limit -- High(Int64) + 1, or a captured counter stored
    back at its declared width -- and the loop never ended (GH #237).  So:
    one entry guard (an empty range runs zero times), then body, equality
    exit, step.  An unsigned counter's guard compares unsigned (a UInt64
    bound above High(Int64) ran zero times); equality needs no signedness.
    A 32-bit-or-narrower counter compares in w registers: its upper half is
    non-canonical (see IsNarrow32Ord), which an equality test must ignore.
    Leaving through the equality test still steps the counter once, so after
    a completed loop it holds End + 1 as before -- what closures sharing the
    counter observe (the documented 3,3,3 trap); the exit is already decided,
    so a wrap there is harmless.  Break and an empty range leave it
    unstepped. }
  CompareCounter();
  if AStmt.IsDownTo then
  begin
    if IsUnsignedIntA64(AStmt.VarType) then
      Self.Emit(Format(#9'b.lo %s', [EndL]))
    else
      Self.Emit(Format(#9'b.lt %s', [EndL]));
  end
  else
  begin
    if IsUnsignedIntA64(AStmt.VarType) then
      Self.Emit(Format(#9'b.hi %s', [EndL]))
    else
      Self.Emit(Format(#9'b.gt %s', [EndL]));
  end;
  Self.Emit(TopL + ':');
  FBreakLbls.Add(EndL);
  FLoopExcDepth.Add(IntToStr(FExcDepth));
  FContLbls.Add(ContL);
  Self.EmitStmt(AStmt.Body);
  FContLbls.Delete(FContLbls.Count - 1);
  FBreakLbls.Delete(FBreakLbls.Count - 1);
  FLoopExcDepth.Delete(FLoopExcDepth.Count - 1);
  Self.Emit(ContL + ':');
  CompareCounter();
  Self.Emit(Format(#9'b.eq %s', [LastL]));
  StepCounter();
  Self.Emit(Format(#9'b %s', [TopL]));
  Self.Emit(LastL + ':');
  StepCounter();
  Self.Emit(EndL + ':');
end;

procedure TArm64Backend.EmitForInAssignX0(AStmt: TForInStmt; AOwned: Boolean);
begin
  { assign the value in x0 to the loop variable.  Managed loop vars run
    the retain/release discipline: a BORROWED element value (array/string/
    set paths) is retained before it replaces the old binding; an OWNED
    value (enumerator Current getter result, +1) transfers straight in —
    an extra AddRef there would leak one ref per iteration. }
  if UsesCapSlot(AStmt.VarName) then
  begin
    { a loop variable of the ENCLOSING routine (for X in D inside a closure):
      its storage is in the env, at its declared width -- not a frame slot of
      this routine (it was a NotYet "store to variable 'X'") }
    EmitPushX0();
    if (AStmt.ResolvedVarType <> nil) and
       (AStmt.ResolvedVarType.IsString() or
        (AStmt.ResolvedVarType.Kind in [tyClass, tyDynArray])) then
    begin
      if not AOwned then
      begin
        if AStmt.ResolvedVarType.IsString() then
          EmitCallSym('_StringAddRef')
        else if AStmt.ResolvedVarType.Kind = tyDynArray then
          EmitCallSym('_DynArrayAddRef')
        else
          EmitCallSym('_ClassAddRef');
      end;
      { the new value is stored before the old one is released }
      EmitForInVarAddr('x9', AStmt);
      if AStmt.ResolvedVarType.IsString() then
        EmitArcSwapAt('x9', '_StringRelease', 0)
      else if AStmt.ResolvedVarType.Kind = tyDynArray then
        EmitArcSwapAt('x9', '_DynArrayRelease', 0)
      else
        EmitArcSwapAt('x9', '_ClassRelease', 0);
      Exit;
    end;
    EmitForInVarAddr('x9', AStmt);
    EmitPopTo('x0');
    EmitStoreByWidth('x0', 'x9', AStmt.ResolvedVarType);
    Exit;
  end;
  if (AStmt.ResolvedVarType <> nil) and
     (AStmt.ResolvedVarType.IsString() or
      (AStmt.ResolvedVarType.Kind in [tyClass, tyDynArray])) then
  begin
    { a dyn-array loop variable co-owns its block like a string }
    EmitPushX0();
    if not AOwned then
    begin
      if AStmt.ResolvedVarType.IsString() then
        EmitCallSym('_StringAddRef')
      else if AStmt.ResolvedVarType.Kind = tyDynArray then
        EmitCallSym('_DynArrayAddRef')
      else
        EmitCallSym('_ClassAddRef');
    end;
    if AStmt.ResolvedVarType.IsString() then
      EmitArcSwapSlot(AStmt.VarName, '_StringRelease')
    else if AStmt.ResolvedVarType.Kind = tyDynArray then
      EmitArcSwapSlot(AStmt.VarName, '_DynArrayRelease')
    else
      EmitArcSwapSlot(AStmt.VarName, '_ClassRelease');
    Exit;
  end;
  EmitStoreSlot('x0', AStmt.VarName);
end;

procedure TArm64Backend.EmitForInVarAddr(const AReg: string;
  AStmt: TForInStmt);
begin
  { the loop variable's storage: its slot, or through '_cap.' when it is a
    variable of the enclosing routine }
  if UsesCapSlot(AStmt.VarName) then
  begin
    EmitLoadSlot(AReg, '_cap.' + AStmt.VarName);
    if IsCapturedVarParam(AStmt.VarName) then
      Self.Emit(Format(#9'ldr %s, [%s]', [AReg, AReg]));
  end
  else
    EmitSlotAddr(AReg, AStmt.VarName);
end;

procedure TArm64Backend.EmitForInAssignAddr(AStmt: TForInStmt;
  AOwned: Boolean);
begin
  { x0 = the ADDRESS of the incoming record / interface value }
  if AStmt.ResolvedVarType.Kind = tyInterface then
  begin
    { the (obj, itab) pair: retain a borrowed obj, release the old binding,
      store both halves (through the variable's address: it may be a
      capture of the enclosing routine) }
    Self.Emit(#9'ldp x0, x1, [x0]');
    if not AOwned then
    begin
      Self.Emit(#9'stp x0, x1, [sp, #-16]!');
      EmitCallSym('_ClassAddRef');
      Self.Emit(#9'ldp x0, x1, [sp], #16');
    end;
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');
    EmitForInVarAddr('x9', AStmt);
    EmitPairSwapAt('x9', 0, 0);
    Exit;
  end;
  if IsMethodPtrType(AStmt.ResolvedVarType) then
  begin
    { a method pointer / closure: both halves; a 'reference to' loop
      variable co-owns its Env (retain the borrowed new one, drop the old) }
    Self.Emit(#9'ldp x0, x1, [x0]');
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');
    if ArcTypeIsRefClosure(AStmt.ResolvedVarType) then
    begin
      if not AOwned then
      begin
        Self.Emit(#9'mov x0, x1');
        EmitCallSym('_ClassAddRef');
      end;
      EmitForInVarAddr('x9', AStmt);
      EmitPairSwapAt('x9', 0, 8);
      Exit;
    end;
    Self.Emit(#9'ldp x0, x1, [sp], #16');
    EmitForInVarAddr('x9', AStmt);
    Self.Emit(#9'stp x0, x1, [x9]');
    Exit;
  end;
  { a record, a static array (BUG-023) or a jumbo set's bitmap: the
    record-assignment discipline -- retain a borrowed source's managed
    values, release the loop variable's old ones, copy.  Callee-saved
    x19/x22 hold the two addresses across the walk calls. }
  Self.Emit(#9'stp x19, x22, [sp, #-16]!');
  Self.Emit(#9'mov x19, x0');
  EmitForInVarAddr('x22', AStmt);
  if (AStmt.ResolvedVarType.Kind in [tyRecord, tyStaticArray]) and
     AggHasManaged(AStmt.ResolvedVarType) then
  begin
    if not AOwned then
      Self.EmitManagedAddRefAt(AStmt.ResolvedVarType, 'x19');
    Self.EmitAggCopyReleaseOld(AStmt.ResolvedVarType);
  end
  else
  begin
    Self.Emit(#9'mov x0, x22');
    Self.Emit(#9'mov x1, x19');
    EmitIntLiteral('x2', AStmt.ResolvedVarType.RawSize());
    EmitCallSym('memcpy');
  end;
  Self.Emit(#9'ldp x19, x22, [sp], #16');
end;

procedure TArm64Backend.EmitForInArrayBase(AStmt: TForInStmt;
  const ATmp: string);
begin
  { x0 := the collection's element-0 address: from the once-evaluated slot,
    a static array's storage, an open array's data slot, or a dyn array's
    data pointer (its value) }
  if ATmp <> '' then
    EmitLoadSlot('x0', ATmp)
  else if AStmt.IsArrayIter then
    EmitArrayStorageAddr(AStmt.CollExpr)
  else if AStmt.IsOpenArrayIter then
    EmitLoadSlot('x0', TIdentExpr(AStmt.CollExpr).Name)
  else
    Self.EmitExprToX0(AStmt.CollExpr);
end;

procedure TArm64Backend.EmitForIn(AStmt: TForInStmt);
var
  IsAgg: Boolean;
  Tmp: string;
  Shape: Int;
  CondL, NextL, EndL, NilLenL: string;
  Elem: TTypeDesc;
  ESz: Int;
  GetE, MN, Cur: TMethodDecl;
  EmptyArgs: TObjectList;
  CollOwned: Boolean;
  CollTmp: string;
begin
  IsAgg := (AStmt.ResolvedVarType <> nil) and
           (AStmt.ResolvedVarType.Kind in [tyRecord, tyInterface]);
  CondL := NewLabel('ficond');
  NextL := NewLabel('finext');
  EndL := NewLabel('fiend');

  if AStmt.IsArrayIter or AStmt.IsDynArrayIter or AStmt.IsOpenArrayIter then
  begin
    { array iteration: idx runs low..high (static) / 0..len-1 (dynamic) /
      0..A_high (open array); element address = base + (idx - low) *
      elemsize.  The base -- the element-0 address -- is re-derived every
      pass from any l-value collection (a local, a var param, a capture, a
      field, an element, P^), as a subscript would; the body may resize a
      dyn array.  A CALL collection (MakeArr(), Obj.Items()) is evaluated
      once into a slot: an owned dyn array is released after the loop. }
    if AStmt.IsOpenArrayIter and
       not ((AStmt.CollExpr is TIdentExpr) and
            IsLocal(TIdentExpr(AStmt.CollExpr).Name + '.high')) then
      InternalError('for-in over an open array without a local high slot ' +
        '(a captured one is copied into the nested frame)', AStmt);
    if AStmt.IsArrayIter then
      Elem := TStaticArrayTypeDesc(AStmt.CollExpr.ResolvedType).ElementType
    else if AStmt.IsOpenArrayIter then
      Elem := TOpenArrayTypeDesc(AStmt.CollExpr.ResolvedType).ElementType
    else
      Elem := TDynArrayTypeDesc(AStmt.CollExpr.ResolvedType).ElementType;
    if Elem = nil then
      InternalError('for-in over an array with no element type', AStmt);
    ESz := Elem.RawSize();
    { a call collection: once, into a slot }
    Tmp := '';
    if not AStmt.IsOpenArrayIter and
       not ((AStmt.CollExpr is TIdentExpr) or
            (AStmt.CollExpr is TFieldAccessExpr) or
            (AStmt.CollExpr is TStringSubscriptExpr) or
            (AStmt.CollExpr is TDerefExpr)) or
       (AStmt.IsDynArrayIter and ArcExprOwnsRef(AStmt.CollExpr)) or
       (AStmt.IsArrayIter and IsAggCallValue(AStmt.CollExpr)) or
       (not AStmt.IsOpenArrayIter and AccessPathHasCall(AStmt.CollExpr)) then
    begin
      { (a field or element reached THROUGH a call -- F(3).A, O.R.D with a
        getter, Arr[G()] -- is evaluated once too: re-deriving it every pass
        ran the call once per element) }
      Tmp := '__fiarr.n' + IntToStr(FJArgN);
      FJArgN := FJArgN + 1;
      if not FFrame.ContainsKey(Tmp) then
        AddLocal(Tmp, 8);
      if AStmt.IsArrayIter then
        EmitArrayStorageAddr(AStmt.CollExpr)
      else
      begin
        Self.EmitExprToX0(AStmt.CollExpr);
        if not ArcExprOwnsRef(AStmt.CollExpr) then
        begin
          { a BORROWED dyn array held across the loop: take a reference,
            so the body resizing or dropping the original cannot free the
            elements still being walked (Delphi holds the array the same
            way) }
          EmitPushX0();
          EmitCallSym('_DynArrayAddRef');
          EmitPopTo('x0');
        end;
        { released behind the statement, or by an Exit or a raise on the
          way out of the loop }
        DeferNativeRelease('_DynArrayRelease');
      end;
      EmitStoreSlot('x0', Tmp);
    end;
    if AStmt.IsArrayIter then
      EmitIntLiteral('x0', AStmt.ArrayLow)
    else
      Self.Emit(#9'movz x0, #0');
    EmitStoreSlot('x0', AStmt.IdxVarName);
    Self.Emit(CondL + ':');
    if AStmt.IsArrayIter then
    begin
      EmitLoadSlot('x0', AStmt.IdxVarName);
      EmitIntLiteral('x1', AStmt.ArrayHigh);
      Self.Emit(#9'cmp x0, x1');
      Self.Emit(Format(#9'b.gt %s', [EndL]));
    end
    else if AStmt.IsOpenArrayIter then
    begin
      { inclusive bound from the companion slot; an empty open array
        carries High = -1, so the first test already exits }
      EmitLoadSlot('x1', TIdentExpr(AStmt.CollExpr).Name + '.high');
      EmitLoadSlot('x0', AStmt.IdxVarName);
      Self.Emit(#9'cmp x0, x1');
      Self.Emit(Format(#9'b.gt %s', [EndL]));
    end
    else
    begin
      { length re-read every pass — the body may SetLength }
      EmitForInArrayBase(AStmt, Tmp);
      EmitCallSym('_DynArrayLength');
      Self.Emit(#9'mov x1, x0');
      EmitLoadSlot('x0', AStmt.IdxVarName);
      Self.Emit(#9'cmp x0, x1');
      Self.Emit(Format(#9'b.ge %s', [EndL]));
    end;
    EmitForInArrayBase(AStmt, Tmp);
    EmitLoadSlot('x1', AStmt.IdxVarName);
    if AStmt.IsArrayIter and (AStmt.ArrayLow <> 0) then
    begin
      EmitIntLiteral('x2', AStmt.ArrayLow);
      Self.Emit(#9'sub x1, x1, x2');
    end;
    EmitIntLiteral('x2', ESz);
    Self.Emit(#9'mul x1, x1, x2');
    Self.Emit(#9'add x0, x0, x1');
    if IsAgg or IsMethodPtrType(Elem) or IsJumboSetType(Elem) or
       (Elem.Kind = tyStaticArray) then
      { an aggregate element -- a static-array element too, whatever its
        width (BUG-023) -- is copied from its address; the element stays
        the array's, so the copy retains }
      EmitForInAssignAddr(AStmt, False)
    else
    begin
      EmitElemLoad(Elem);
      if Elem.Kind in [tyDouble, tySingle] then
        { a float element's bits went through x0 at the element's width;
          a Single loop variable is its own 4-byte slot }
        ;
      EmitForInAssignX0(AStmt, False);
    end;
    FBreakLbls.Add(EndL);
    FLoopExcDepth.Add(IntToStr(FExcDepth));
    FContLbls.Add(NextL);
    Self.EmitStmt(AStmt.Body);
    FContLbls.Delete(FContLbls.Count - 1);
    FBreakLbls.Delete(FBreakLbls.Count - 1);
    FLoopExcDepth.Delete(FLoopExcDepth.Count - 1);
    Self.Emit(NextL + ':');
    EmitLoadSlot('x0', AStmt.IdxVarName);
    Self.Emit(#9'add x0, x0, #1');
    EmitStoreSlot('x0', AStmt.IdxVarName);
    Self.Emit(Format(#9'b %s', [CondL]));
    Self.Emit(EndL + ':');
    Exit;
  end;

  if AStmt.IsStringIter or AStmt.IsCodePointIter then
  begin
    { string iteration: length lives 8 bytes below the data pointer.
      Byte mode loads one byte per pass; codepoint mode calls
      _Utf8DecodeAt (packed result: low 32 = codepoint, high 32 = byte
      advance) and steps by the advance. }
    { the string the loop iterates is evaluated ONCE and held until the
      loop ends: the front end's managed local (CollVarName), which Exit
      and a raise release with the routine's other locals, or a slot of
      this backend's where no local block was open.  A variable was read
      afresh every pass -- a body appending to it never ended, and one
      replacing it freed the bytes being iterated -- and a transient was
      re-evaluated every pass.  A borrowed or rc=0 value is retained; the
      managed local may still hold an earlier pass's string that an
      exception left, released first. }
    CollOwned := True;
    if AStmt.CollVarName <> '' then
      Tmp := AStmt.CollVarName
    else
    begin
      Tmp := '__fistr.n' + IntToStr(FJArgN);
      FJArgN := FJArgN + 1;
      if not FFrame.ContainsKey(Tmp) then
        AddLocal(Tmp, 8);
    end;
    Self.EmitExprToX0(AStmt.CollExpr);
    if not ArcBuiltinStrArgOwnsRef(AStmt.CollExpr) or
       ArcExprIsUnownedStrTransient(AStmt.CollExpr) then
    begin
      EmitPushX0();
      EmitCallSym('_StringAddRef');
      EmitPopTo('x0');
    end;
    if AStmt.CollVarName <> '' then
    begin
      EmitPushX0();
      EmitLoadSlot('x0', Tmp);
      EmitCallSym('_StringRelease');
      EmitPopTo('x0');
    end;
    EmitStoreSlot('x0', Tmp);
    Self.Emit(#9'movz x0, #0');
    EmitStoreSlot('x0', AStmt.IdxVarName);
    Self.Emit(CondL + ':');
    if CollOwned then
      EmitLoadSlot('x0', Tmp)
    else
      Self.EmitExprToX0(AStmt.CollExpr);
    { length lives at [ptr-8]; a nil (empty) string must read as length 0,
      not fault on [nil-8] — see EmitStrLen. }
    NilLenL := NewLabel('flen0');
    Self.Emit(Format(#9'cbz x0, %s', [NilLenL]));
    Self.Emit(Format(#9'ldur x1, [x0, #%d]', [STR_LEN_OFS]));
    Self.Emit(Format(#9'b %s_done', [NilLenL]));
    Self.Emit(NilLenL + ':');
    Self.Emit(#9'movz x1, #0');
    Self.Emit(NilLenL + '_done:');
    EmitLoadSlot('x0', AStmt.IdxVarName);
    Self.Emit(#9'cmp x0, x1');
    Self.Emit(Format(#9'b.ge %s', [EndL]));
    if CollOwned then
      EmitLoadSlot('x0', Tmp)
    else
      Self.EmitExprToX0(AStmt.CollExpr);
    if AStmt.IsCodePointIter then
    begin
      EmitLoadSlot('x1', AStmt.IdxVarName);
      EmitCallSym('_Utf8DecodeAt');
      EmitPushX0();
      Self.Emit(#9'lsr x0, x0, #32');
      EmitStoreSlot('x0', AStmt.AdvVarName);
      EmitPopTo('x0');
      Self.Emit(#9'sxtw x0, w0');
    end
    else
    begin
      EmitLoadSlot('x1', AStmt.IdxVarName);
      Self.Emit(#9'add x0, x0, x1');
      Self.Emit(#9'ldrb w0, [x0]');
    end;
    EmitForInAssignX0(AStmt, False);
    FBreakLbls.Add(EndL);
    FLoopExcDepth.Add(IntToStr(FExcDepth));
    FContLbls.Add(NextL);
    Self.EmitStmt(AStmt.Body);
    FContLbls.Delete(FContLbls.Count - 1);
    FBreakLbls.Delete(FBreakLbls.Count - 1);
    FLoopExcDepth.Delete(FLoopExcDepth.Count - 1);
    Self.Emit(NextL + ':');
    EmitLoadSlot('x0', AStmt.IdxVarName);
    if AStmt.IsCodePointIter then
    begin
      EmitLoadSlot('x1', AStmt.AdvVarName);
      Self.Emit(#9'add x0, x0, x1');
    end
    else
      Self.Emit(#9'add x0, x0, #1');
    EmitStoreSlot('x0', AStmt.IdxVarName);
    Self.Emit(Format(#9'b %s', [CondL]));
    Self.Emit(EndL + ':');
    if CollOwned then
    begin
      EmitLoadSlot('x0', Tmp);
      EmitCallSym('_StringRelease');
      Self.Emit(#9'movz x0, #0');
      EmitStoreSlot('x0', Tmp);
    end;
    Exit;
  end;

  if AStmt.IsSetIter then
  begin
    { set iteration: evaluate the mask ONCE into its synthetic slot, then
      walk bit positions 0..BitCount-1 and run the body for each set bit }
    if AStmt.SetIsJumbo then
    begin
      { a jumbo set: copy its bitmap ONCE into a frame slot, then test
        each member with _SetIn }
      Tmp := '__fijs.n' + IntToStr(FJArgN);
      FJArgN := FJArgN + 1;
      if not FFrame.ContainsKey(Tmp) then
        AddLocal(Tmp, AStmt.CollExpr.ResolvedType.RawSize());
      Self.EmitExprToX0(AStmt.CollExpr);
      Self.Emit(#9'mov x1, x0');
      EmitSlotAddr('x0', Tmp);
      EmitIntLiteral('x2', AStmt.CollExpr.ResolvedType.RawSize());
      EmitCallSym('memcpy');
      Self.Emit(#9'movz x0, #0');
      EmitStoreSlot('x0', AStmt.IdxVarName);
      Self.Emit(CondL + ':');
      EmitLoadSlot('x0', AStmt.IdxVarName);
      EmitIntLiteral('x1', AStmt.SetBitCount);
      Self.Emit(#9'cmp x0, x1');
      Self.Emit(Format(#9'b.ge %s', [EndL]));
      EmitSlotAddr('x0', Tmp);
      EmitLoadSlot('x1', AStmt.IdxVarName);
      EmitCallSym('_SetIn');
      Self.Emit(Format(#9'cbz x0, %s', [NextL]));
      EmitLoadSlot('x0', AStmt.IdxVarName);
      EmitForInAssignX0(AStmt, False);
      FBreakLbls.Add(EndL);
      FLoopExcDepth.Add(IntToStr(FExcDepth));
      FContLbls.Add(NextL);
      Self.EmitStmt(AStmt.Body);
      FContLbls.Delete(FContLbls.Count - 1);
      FBreakLbls.Delete(FBreakLbls.Count - 1);
      FLoopExcDepth.Delete(FLoopExcDepth.Count - 1);
      Self.Emit(NextL + ':');
      EmitLoadSlot('x0', AStmt.IdxVarName);
      Self.Emit(#9'add x0, x0, #1');
      EmitStoreSlot('x0', AStmt.IdxVarName);
      Self.Emit(Format(#9'b %s', [CondL]));
      Self.Emit(EndL + ':');
      Exit;
    end;
    Self.EmitExprToX0(AStmt.CollExpr);
    EmitStoreSlot('x0', AStmt.SetMaskVarName);
    Self.Emit(#9'movz x0, #0');
    EmitStoreSlot('x0', AStmt.IdxVarName);
    Self.Emit(CondL + ':');
    EmitLoadSlot('x0', AStmt.IdxVarName);
    EmitIntLiteral('x1', AStmt.SetBitCount);
    Self.Emit(#9'cmp x0, x1');
    Self.Emit(Format(#9'b.ge %s', [EndL]));
    EmitLoadSlot('x0', AStmt.SetMaskVarName);
    EmitLoadSlot('x1', AStmt.IdxVarName);
    Self.Emit(#9'lsr x0, x0, x1');
    Self.Emit(#9'movz x2, #1');
    Self.Emit(#9'and x0, x0, x2');
    Self.Emit(Format(#9'cbz x0, %s', [NextL]));
    EmitLoadSlot('x0', AStmt.IdxVarName);
    EmitForInAssignX0(AStmt, False);
    FBreakLbls.Add(EndL);
    FLoopExcDepth.Add(IntToStr(FExcDepth));
    FContLbls.Add(NextL);
    Self.EmitStmt(AStmt.Body);
    FContLbls.Delete(FContLbls.Count - 1);
    FBreakLbls.Delete(FBreakLbls.Count - 1);
    FLoopExcDepth.Delete(FLoopExcDepth.Count - 1);
    Self.Emit(NextL + ':');
    EmitLoadSlot('x0', AStmt.IdxVarName);
    Self.Emit(#9'add x0, x0, #1');
    EmitStoreSlot('x0', AStmt.IdxVarName);
    Self.Emit(Format(#9'b %s', [CondL]));
    Self.Emit(EndL + ':');
    Exit;
  end;

  { class enumerator protocol: GetEnumerator -> owned enumerator object;
    while MoveNext do LoopVar := Current.  The enumerator TRANSFERS into
    its synthetic slot (the getter result is +1; the slot's scope-exit
    release balances it — an AddRef here would leak one enumerator per
    loop). }
  GetE := TMethodDecl(AStmt.GetEnumDecl);
  MN := TMethodDecl(AStmt.MoveNextDecl);
  Cur := TMethodDecl(AStmt.CurrentDecl);
  if (GetE = nil) or (MN = nil) or (Cur = nil) then
    InternalError('for-in over a class with no resolved enumerator ' +
      '(the front end resolves GetEnumerator/MoveNext/Current)', AStmt);
  CollOwned := ArcExprOwnsRef(AStmt.CollExpr);
  EmptyArgs := TObjectList.Create(False);
  try
    Self.EmitExprToX0(AStmt.CollExpr);
    CollTmp := '';
    if CollOwned then
    begin
      { an owned collection (for X in MakeList() do) lives in a slot until
        the loop ends: an enumerator need not hold a reference of its own
        (TList's does not), so releasing it earlier freed the list under
        the loop.  The slot is the front end's managed local (CollVarName),
        so Exit and Exit(X) from inside the loop release it with the
        routine's other locals; it may still hold the collection of an
        earlier pass that an exception left (a loop inside try..except
        inside another loop), so that one is released first. }
      if AStmt.CollVarName <> '' then
      begin
        CollTmp := AStmt.CollVarName;
        EmitPushX0();
        EmitLoadSlot('x0', CollTmp);
        EmitCallSym('_ClassRelease');
        EmitPopTo('x0');
      end
      else
      begin
        CollTmp := '__ficolltmp.n' + IntToStr(FJArgN);
        FJArgN := FJArgN + 1;
        if not FFrame.ContainsKey(CollTmp) then
          AddLocal(CollTmp, 8);
      end;
      EmitStoreSlot('x0', CollTmp);
    end;
    EmitMethodCallCommon(GetE, 'GetEnumerator', EmptyArgs);
    EmitPushX0();
    EmitArcSwapSlot(AStmt.EnumVarName, '_ClassRelease');
    Self.Emit(CondL + ':');
    EmitLoadSlot('x0', AStmt.EnumVarName);
    EmitMethodCallCommon(MN, 'MoveNext', EmptyArgs);
    Self.Emit(Format(#9'cbz x0, %s', [EndL]));
    if IsAgg or IsMethodPtrType(AStmt.ResolvedVarType) or
       ((AStmt.ResolvedVarType <> nil) and
        (AStmt.ResolvedVarType.Kind = tyStaticArray)) then
    begin
      { a record / interface / closure / static-array (BUG-023) Current
        comes back through x8 (or
        x0:x1 for a small record) into a per-site scratch, OWNED, and moves
        into the loop variable without a retain.  A closure is returned
        through x8 like a function result of its type: the scalar call
        below passed no buffer, and the getter wrote through a stale x8
        (for P in TList<TProc> crashed). }
      Tmp := '__ficur.n' + IntToStr(FJArgN);
      FJArgN := FJArgN + 1;
      if not FFrame.ContainsKey(Tmp) then
        AddLocal(Tmp, AStmt.ResolvedVarType.RawSize());
      Shape := 0;
      if AStmt.ResolvedVarType.Kind = tyRecord then
        Shape := RecReturnShape(TRecordTypeDesc(AStmt.ResolvedVarType));
      EmitLoadSlot('x0', AStmt.EnumVarName);
      EmitPushX0();
      if Shape = 0 then
        EmitCall(Cur, Cur.Name, EmptyArgs, Tmp, True, Cur.VTableSlot)
      else
      begin
        { a register-returned record -- x0[:x1], or an HFA in d0..d3 / s0..s3
          (TPt = record X, Y: Double) -- into the scratch }
        EmitCall(Cur, Cur.Name, EmptyArgs, '', True, Cur.VTableSlot);
        EmitSlotAddr('x9', Tmp);
        EmitRecRegsStore(Shape, AStmt.ResolvedVarType.RawSize());
      end;
      EmitSlotAddr('x0', Tmp);
      EmitForInAssignAddr(AStmt, True);
    end
    else
    begin
      EmitLoadSlot('x0', AStmt.EnumVarName);
      EmitMethodCallCommon(Cur, Cur.Name, EmptyArgs);
      if (AStmt.ResolvedVarType <> nil) and
         (AStmt.ResolvedVarType.Kind in [tyDouble, tySingle]) then
      begin
        { a float Current comes back in d0 (s0 for a Single) }
        EmitForInVarAddr('x9', AStmt);
        if AStmt.ResolvedVarType.Kind = tySingle then
          Self.Emit(#9'str s0, [x9]')
        else
          Self.Emit(#9'str d0, [x9]');
      end
      else
        EmitForInAssignX0(AStmt, True);
    end;
    FBreakLbls.Add(EndL);
    FLoopExcDepth.Add(IntToStr(FExcDepth));
    FContLbls.Add(CondL);
    Self.EmitStmt(AStmt.Body);
    FContLbls.Delete(FContLbls.Count - 1);
    FBreakLbls.Delete(FBreakLbls.Count - 1);
    FLoopExcDepth.Delete(FLoopExcDepth.Count - 1);
    Self.Emit(Format(#9'b %s', [CondL]));
    Self.Emit(EndL + ':');
    if CollOwned then
    begin
      EmitArcClearSlot(CollTmp, '_ClassRelease');
    end;
  finally
    EmptyArgs.Free();
  end;
end;

procedure TArm64Backend.EmitBuiltinStrCall1(AArg: TASTExpr;
  const ASym: string);
begin
  { one-string-arg RTL builtin: evaluate, call, and dispose a transient
    argument BY SHAPE after the call (the result register is parked
    across the release) — the day-one rule from
    docs/arc-string-transient-handover.adoc }
  Self.EmitExprToX0(AArg);
  if ArcBuiltinStrArgOwnsRef(AArg) then
  begin
    { An rc=0 UNOWNED transient must be PINNED before the call
      (BUG-20260725-arm64-const-str-param-alias): a builtin that stores its
      const parameter into a local runs a legitimate retain-then-exit-release
      cycle on it, and at rc=0 that cycle reaches zero and frees OUR buffer
      mid-call — the post-call dispose then hit a reused block.  With the pin
      the callee's cycle is 1->2->1 and the single bare Release below disposes
      it exactly once.  Same rule as the closure-call and property-setter
      paths. }
    EmitOwnedStrTransientPin(AArg);
    EmitPushX0();                         { [arg] }
    EmitCallSym(ASym);
    EmitPushX0();                         { [arg][result] }
    Self.Emit(#9'ldr x0, [sp, #16]');
    if ArcExprIsUnownedStrTransient(AArg) then
      { pinned above: one bare release takes it 1 -> 0 }
      EmitCallSym('_StringRelease')
    else
      EmitStrDisposeX0(AArg);
    EmitPopTo('x0');
    Self.Emit(#9'add sp, sp, #16');
    Exit;
  end;
  EmitCallSym(ASym);
end;

procedure TArm64Backend.EmitRecCallToSlot(AExpr: TASTExpr;
  const ASlot: string; ART: TRecordTypeDesc; ANode: TASTNode);
var
  Shape: Int;
  Tmp: string;
begin
  { Slot := <record-returning call>, the slot a plain (non-var-param) local or
    global.  Shared by the assignment and by the statement form of
    `inherited F(..)`, which sets Result. }
  Shape := RecReturnShape(ART);
  if not RecretManagedClean(ART) then
  begin
    { managed LHS: the callee's fresh value lands in a scratch of
      its own first — the LHS may alias an argument, so its old field
      refs are released only AFTER the call — then moves in with the
      +1 field refs transferring (no retain). }
    Tmp := EmitRecCallToRretSlot(AExpr);
    Self.Emit(#9'stp x19, x22, [sp, #-16]!');
    EmitSlotAddr('x22', ASlot);
    EmitSlotAddr('x19', Tmp);
    Self.EmitAggCopyReleaseOld(ART);
    Self.Emit(#9'ldp x19, x22, [sp], #16');
    Exit;
  end;
  if Shape = 0 then
  begin
    EmitRecCallDispatch(AExpr, ASlot);
    Exit;
  end;
  EmitRecCallDispatch(AExpr, '');
  EmitSlotAddr('x9', ASlot);
  EmitRecRegsStore(Shape, ART.RawSize());
end;

procedure TArm64Backend.EmitRecCallDispatch(AExpr: TASTExpr;
  const ADest: string; ASretSpOff: Int);
var
  ME: TMethodCallExpr;
  MD: TMethodDecl;
  RecvRT: TRecordTypeDesc;
  RecvTmp, OwnedRecv: string;
  EmptyArgs: TObjectList;
  RecvH, ResH, SaveTop, Off: Int;
  Lbl: string;
begin
  RecvH := -1;
  RecvRT := nil;
  RecvTmp := '';
  OwnedRecv := '';
  { record-returning call in an assignment: one dispatcher for free
    functions AND method receivers, so every return shape shares the
    same caller-side store logic }
  if AExpr is TIndirectFuncCallExpr then
  begin
    { GetFn()(X): the callee value an expression yields, called with the
      result buffer as its sret destination }
    EmitIndirectFuncCallExpr(TIndirectFuncCallExpr(AExpr), ADest, ASretSpOff);
    Exit;
  end;
  if IsProcFieldCallExpr(AExpr) then
  begin
    { Obj.Handler(X) / Handler(X): the same, through a procedural field }
    EmitProcFieldCallExpr(AExpr, ADest, ASretSpOff);
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and TFieldAccessExpr(AExpr).IsStaticPropGet then
  begin
    { TFoo.StaticProp: the static getter, no receiver }
    MD := TMethodDecl(TFieldAccessExpr(AExpr).ResolvedMethod);
    EmptyArgs := TObjectList.Create(False);
    try
      EmitCall(MD, MD.Name, EmptyArgs, ADest, False, VIRT_NONE, ASretSpOff);
    finally
      EmptyArgs.Free();
    end;
    Exit;
  end;
  if IsIntfRecordCall(AExpr) then
  begin
    { itab dispatch: ADest is the frame scratch the callee fills through x8
      (sret); a register-returned shape comes back in x0:x1 / d0.. }
    ME := TMethodCallExpr(AExpr);
    if ASretSpOff <> SRET_NO_BUF then
    begin
      { the destination is an sp-relative argument buffer (Show(M.Make(7))),
        which the itab dispatch cannot address: fill a frame temp, then move
        the bytes -- and with them the +1 field references, which the
        argument cleanup releases after the outer call.  The dispatch leaves
        sp balanced, so sp + ASretSpOff is still the buffer. }
      RecvTmp := '__iarg.n' + IntToStr(FJArgN);
      FJArgN := FJArgN + 1;
      if not FFrame.ContainsKey(RecvTmp) then
        AddLocal(RecvTmp, AExpr.ResolvedType.RawSize());
      EmitIntfDispatch(ME.ObjectName, TInterfaceTypeDesc(ME.ResolvedClassType),
        TInterfaceTypeDesc(ME.ResolvedClassType).MethodIndex(ME.Name),
        AExpr.ResolvedType, ME.Args,
        ME.ObjExpr, ME.IsVarParam, nil, RecvTmp);
      EmitAddSubImm('add', 'x0', 'sp', ASretSpOff);
      EmitSlotAddr('x1', RecvTmp);
      EmitIntLiteral('x2', AExpr.ResolvedType.RawSize());
      EmitCallSym('memcpy');
      Exit;
    end;
    EmitIntfDispatch(ME.ObjectName, TInterfaceTypeDesc(ME.ResolvedClassType),
      TInterfaceTypeDesc(ME.ResolvedClassType).MethodIndex(ME.Name),
      AExpr.ResolvedType, ME.Args,
      ME.ObjExpr, ME.IsVarParam, nil, ADest);
    Exit;
  end;
  if AExpr is TInheritedCallExpr then
  begin
    { inherited F(..): a static call to the parent's body with the current
      Self (the scalar twin is in EmitExprToX0) }
    MD := TMethodDecl(TInheritedCallExpr(AExpr).ResolvedMethod);
    EmitLoadSlot('x0', 'Self');
    EmitPushX0();
    EmitCall(MD, TInheritedCallExpr(AExpr).Name, TInheritedCallExpr(AExpr).Args,
      ADest, True, VIRT_NONE, ASretSpOff);
    Exit;
  end;
  if AExpr is TMethodCallExpr then
  begin
    ME := TMethodCallExpr(AExpr);
    MD := TMethodDecl(ME.ResolvedMethod);
    if ME.IsStaticCall or MD.IsStatic then
    begin
      EmitCall(MD, ME.Name, ME.Args, ADest, False, VIRT_NONE, ASretSpOff);
      Exit;
    end;
    if MD.IsRecordMethod then
    begin
      { a RECORD method's Self is the record's ADDRESS, never its contents
        (the EmitMethodCallExpr rule).  Loading the slot passed the record's
        first 8 bytes as Self -- Self.Group(I).Value inside a record method
        (text.regex's TMatch) handed Group the FGroups data pointer. }
      if ME.ObjExpr = nil then
        EmitRecordBaseAddr('x0', ME.ObjectName, ME.IsVarParam)
      else if IsRecordCallArg(ME.ObjExpr) then
      begin
        { a record call result as the receiver (MoneyFromStr(..).Negate()):
          materialised into its per-site temp; a managed temp's fields are
          released after the call, below }
        RecvTmp := EmitRecCallToRretSlot(ME.ObjExpr);
        if not RecretManagedClean(TRecordTypeDesc(ME.ObjExpr.ResolvedType)) then
        begin
          RecvRT := TRecordTypeDesc(ME.ObjExpr.ResolvedType);
          { the frame's until the release below: the arguments or the call
            may raise }
          if (FUnw <> nil) and FFrame.TryGetValue(RecvTmp, Off) then
          begin
            RecvH := FUnw.OpenRange(UNW_AGG, -Off, 0, UnwAggHookPtr(RecvRT),
              False, Lbl);
            if Lbl <> '' then Self.Emit(Lbl + ':');
          end;
        end;
      end
      else
        EmitRecAddrToX0(ME.ObjExpr);
    end
    else if ME.ObjExpr <> nil then
    begin
      Self.EmitExprToX0(ME.ObjExpr);
      if ArcExprOwnsRef(ME.ObjExpr) then
      begin
        { MakeL().Next(): the receiver is an owned +1 transient.  Park it in
          a frame slot for the call and release it afterwards. }
        OwnedRecv := '__rrecv.n' + IntToStr(FJArgN);
        FJArgN := FJArgN + 1;
        if not FFrame.ContainsKey(OwnedRecv) then
          AddLocal(OwnedRecv, 8);
        EmitStoreSlot('x0', OwnedRecv);
        RecvH := UnwClassSlotOpen(OwnedRecv);
      end
      else if RecvCallHolds(MD, ME.ObjExpr.ResolvedType) and
              not RecvExprIsHeld(ME.ObjExpr) then
        EmitHoldRecv();
    end
    else
    begin
      if not EmitCapturedBase('x0', ME.ObjectName, True, ME.IsVarParam) then
      begin
        { (a captured receiver is reached through its '_cap.' slot: loading
          the name inside a closure failed, "neither a frame slot nor a
          global", as AOnDone(True, D.Colour()) did) }
        EmitLoadSlot('x0', ME.ObjectName);
        if ME.IsVarParam then
          Self.Emit(#9'ldr x0, [x0]');
      end;
      EmitHoldNamedRecv(MD, ME.ResolvedClassType, ME.ObjectName,
        ME.IsVarParam);
    end;
    EmitPushX0();
    { No adjustment for the receiver push: EmitCall's pop walk consumes it
      (ASelfPushed), so by the time x8 is set sp is back to this level. }
    EmitCall(MD, ME.Name, ME.Args, ADest, True, MD.VTableSlot, ASretSpOff);
    UnwStrOpndClose(RecvH);
    if RecvRT <> nil then
    begin
      SaveTop := FOpndTop;
      ResH := UnwResultOpen(MD.ResolvedReturnType, ADest, ASretSpOff);
      EmitRecTempFieldReleases(RecvRT, RecvTmp, 0);
      UnwStrOpndClose(ResH);
      FOpndTop := SaveTop;
    end;
    if OwnedRecv <> '' then
      EmitOwnedRecvRelease(OwnedRecv, MD.ResolvedReturnType, ADest,
        ASretSpOff);
    Exit;
  end;
  { A record returned through a procedural variable or closure (R := G(X)):
    the callee value's address, then the same indirect call every other
    closure call uses, with the result buffer riding as the sret destination. }
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsIndirectCall and
     (TFuncCallExpr(AExpr).ResolvedProcType <> nil) then
  begin
    EmitProcVarAddr('x9', TFuncCallExpr(AExpr).Name);
    EmitFatPtrCall('x9',
      TProceduralTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType),
      TFuncCallExpr(AExpr).Args,
      IsMethodPtrType(TTypeDesc(TFuncCallExpr(AExpr).ResolvedProcType)),
      ADest, ASretSpOff);
    Exit;
  end;
  { A bare method call on implicit Self that returns a record (P := Make;) is a
    TFuncCallExpr with IsImplicitSelfMethod — it needs the SAME receiver setup a
    method call does (x0 := Self, pushed for EmitCall's method convention).  The
    scalar implicit-Self path (EmitExprToX0) rejects aggregate returns and sends
    them here, so without this the record-return free-function fallthrough below
    called the method with NO Self — ComputeLayout()/Make() ran with Self=nil and
    faulted on the first field read (macOS arm64, 2026-07-24, Mach-O exe layout). }
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsImplicitSelfMethod and
     (TFuncCallExpr(AExpr).ResolvedDecl <> nil) then
  begin
    MD := TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl);
    EmitLoadSlot('x0', 'Self');
    EmitPushX0();
    EmitCall(MD, TFuncCallExpr(AExpr).Name, TFuncCallExpr(AExpr).Args,
      ADest, True, MD.VTableSlot, ASretSpOff);
    Exit;
  end;
  EmitCall(TMethodDecl(TFuncCallExpr(AExpr).ResolvedDecl),
    TFuncCallExpr(AExpr).Name, TFuncCallExpr(AExpr).Args, ADest,
    False, VIRT_NONE, ASretSpOff);
end;

procedure TArm64Backend.EmitFormatCall(AArgs: TObjectList);
var
  I, FmtCount, TotalSize: Int;
  Arg: TASTExpr;
  Elems: TObjectList;
  IsIntArg: Boolean;
  ShadowTop: Int;
  ShadowHs: array of Int;
begin
  { Format(Fmt, [a, b, ...]) → _StringFormatN(fmt, block, count).
    Block layout mirrors x86-64: 16-byte entries, tag at +0 (0 = int,
    1 = string/pointer, 2 = raw binary64 float bits), value at +8.
    Elements are BORROWED — same convention as the x86 lowering. }
  { Forwarded 'array of const' param (BUG-047): Format(fmt, ArgsParam) where
    ArgsParam is a plain open-array-of-TVarRec reference, not a bracket
    literal.  The runtime holds real 16-byte TVarRecs; _StringFormatVarRecs
    translates them to the 3-tag block.  Count = high + 1 from the companion
    _high slot. }
  if (AArgs.Count = 2) and (TASTExpr(AArgs.Items[1]) is TIdentExpr) and
     (TASTExpr(AArgs.Items[1]).ResolvedType <> nil) and
     (TASTExpr(AArgs.Items[1]).ResolvedType is TOpenArrayTypeDesc) and
     (TOpenArrayTypeDesc(
        TASTExpr(AArgs.Items[1]).ResolvedType).ElementType <> nil) and
     SameText(TOpenArrayTypeDesc(
        TASTExpr(AArgs.Items[1]).ResolvedType).ElementType.Name, 'TVarRec') then
  begin
    { the _high companion must be a slot of the CURRENT frame; a captured
      array-of-const param does not forward it (parity with x86-64) }
    if not IsLocal(TIdentExpr(AArgs.Items[1]).Name + '.high') then
      InternalError('Format over an array-of-const parameter without its _high slot (a nested routine materialises it; a closure cannot capture an open array)',
        TASTExpr(AArgs.Items[1]));
    Self.EmitExprToX0(TASTExpr(AArgs.Items[0]));   { fmt }
    EmitPushX0();                                   { [fmt] }
    Self.EmitExprToX0(TASTExpr(AArgs.Items[1]));   { data ptr }
    Self.Emit(#9'mov x1, x0');
    EmitLoadSlot('x2', TIdentExpr(AArgs.Items[1]).Name + '.high');
    Self.Emit(#9'add x2, x2, #1');                  { count = high + 1 }
    EmitPopTo('x0');                                { fmt }
    EmitCallSym('_StringFormatVarRecs');
    Exit;
  end;
  { the elements: a bracket literal's (Format(F, [A, B])), or the bare
    variadic arguments themselves (Format(F, A, B)) -- the same block either
    way.  Elems is a non-owning view. }
  Elems := TObjectList.Create(False);
  try
  if (AArgs.Count = 2) and (TASTExpr(AArgs.Items[1]) is TArrayLiteralExpr) then
  begin
    for I := 0 to TArrayLiteralExpr(AArgs.Items[1]).Elements.Count - 1 do
      Elems.Add(TArrayLiteralExpr(AArgs.Items[1]).Elements.Items[I]);
  end
  else
    for I := 1 to AArgs.Count - 1 do
      Elems.Add(AArgs.Items[I]);
  FmtCount := Elems.Count;
  Self.EmitExprToX0(TASTExpr(AArgs.Items[0]));
  EmitPushX0();                              { [fmt] — parked to the end }
  { the owned transients below sp are shadowed in operand slots, the
    frame's until their disposal (an argument may raise) }
  ShadowTop := FOpndTop;
  SetLength(ShadowHs, FmtCount + 1);
  for I := 0 to FmtCount do
    ShadowHs[I] := -1;
  if ArcBuiltinStrArgOwnsRef(TASTExpr(AArgs.Items[0])) then
    ShadowHs[FmtCount] := UnwShadowOpen(UnwStrKindOf(TASTExpr(AArgs.Items[0])));
  if FmtCount = 0 then
  begin
    Self.Emit(#9'ldr x0, [sp]');
    Self.Emit(#9'movz x1, #0');
    Self.Emit(#9'movz x2, #0');
    EmitCallSym('_StringFormatN');
    UnwStrOpndClose(ShadowHs[0]);
    FOpndTop := ShadowTop;
    if ArcBuiltinStrArgOwnsRef(TASTExpr(AArgs.Items[0])) then
    begin
      EmitPushX0();                          { [fmt][result] }
      Self.Emit(#9'ldr x0, [sp, #16]');
      EmitStrDisposeX0(TASTExpr(AArgs.Items[0]));
      EmitPopTo('x0');
    end;
    Self.Emit(#9'add sp, sp, #16');          { drop the fmt slot }
    Exit;
  end;
  TotalSize := ((FmtCount * 16) + 15) and (-16);
  EmitAddSubImm('sub', 'sp', 'sp', TotalSize);
  for I := 0 to FmtCount - 1 do
  begin
    Arg := TASTExpr(Elems.Items[I]);
    if (Arg.ResolvedType <> nil) and
       (Arg.ResolvedType.Kind in [tyDouble, tySingle]) then
    begin
      { float: tag 2, value = the raw binary64 bit pattern }
      Self.EmitExprToD0OrConvert(Arg);
      Self.Emit(#9'fmov x0, d0');
      Self.Emit(Format(#9'str x0, [sp, #%d]', [I * 16 + 8]));
      Self.Emit(#9'movz x9, #2');
      Self.Emit(Format(#9'str x9, [sp, #%d]', [I * 16]));
      Continue;
    end;
    IsIntArg := (Arg.ResolvedType = nil) or
      (Arg.ResolvedType.Kind in [tyInteger, tyBoolean, tyByte, tyUInt32,
                                 tyInt64, tyUInt64, tyInt8, tySmallInt, tyWord,
                                 tyEnum]);
    Self.EmitExprToX0(Arg);
    Self.Emit(Format(#9'str x0, [sp, #%d]', [I * 16 + 8]));
    if (Arg.ResolvedType <> nil) and (Arg.ResolvedType.Kind = tyString) and
       ArcBuiltinStrArgOwnsRef(Arg) then
      ShadowHs[I] := UnwShadowOpen(UnwStrKindOf(Arg));
    if (Arg.ResolvedType <> nil) and (Arg.ResolvedType.Kind = tyUInt64) then
      Self.Emit(#9'movz x9, #3')
    else if IsIntArg then
      Self.Emit(#9'movz x9, #0')
    else
      Self.Emit(#9'movz x9, #1');
    Self.Emit(Format(#9'str x9, [sp, #%d]', [I * 16]));
  end;
  Self.Emit(Format(#9'ldr x0, [sp, #%d]', [TotalSize]));  { parked fmt }
  Self.Emit(#9'mov x1, sp');
  EmitIntLiteral('x2', FmtCount);
  EmitCallSym('_StringFormatN');
  for I := 0 to FmtCount do
    UnwStrOpndClose(ShadowHs[I]);
  FOpndTop := ShadowTop;
  { transient disposal by shape: the block still holds every element
    pointer and the fmt sits above it — park the result, sweep, restore }
  EmitPushX0();                              { [fmt][block][result] }
  for I := 0 to FmtCount - 1 do
  begin
    Arg := TASTExpr(Elems.Items[I]);
    if (Arg.ResolvedType <> nil) and (Arg.ResolvedType.Kind = tyString)
       and ArcBuiltinStrArgOwnsRef(Arg) then
    begin
      Self.Emit(Format(#9'ldr x0, [sp, #%d]', [16 + I * 16 + 8]));
      EmitStrDisposeX0(Arg);
    end;
  end;
  if ArcBuiltinStrArgOwnsRef(TASTExpr(AArgs.Items[0])) then
  begin
    Self.Emit(Format(#9'ldr x0, [sp, #%d]', [16 + TotalSize]));
    EmitStrDisposeX0(TASTExpr(AArgs.Items[0]));
  end;
  EmitPopTo('x0');
  EmitAddSubImm('add', 'sp', 'sp', TotalSize);
  Self.Emit(#9'add sp, sp, #16');            { drop the fmt slot }
  finally
    Elems.Free();
  end;
end;

procedure TArm64Backend.EmitFirstCharToX0(AStr: TASTExpr);
var
  Owned: Boolean;
begin
  Owned := ArcBuiltinStrArgOwnsRef(AStr);
  Self.EmitExprToX0(AStr);
  if Owned then
    EmitPushX0();                   { parked for the release }
  Self.Emit(#9'mov x1, #0');
  EmitCallSym('_OrdAt');
  if Owned then
  begin
    Self.Emit(#9'ldr x1, [sp]');
    Self.Emit(#9'str x0, [sp]');    { the byte }
    Self.Emit(#9'mov x0, x1');
    EmitStrDisposeX0(AStr);
    EmitPopTo('x0');
  end;
end;

procedure TArm64Backend.EmitBuiltinStrCall2(AArg0, AArg1: TASTExpr;
  const ASym: string);
var
  ShadowTop, ShadowH: Int;
begin
  { two-arg twin: BOTH operands stay parked across the call so either
    transient can be disposed by shape afterwards (the concat emitter's
    slot scheme) }
  Self.EmitExprToX0(AArg0);
  EmitPushX0();                           { [a0] }
  { an owned first operand is the frame's while the second is evaluated }
  ShadowTop := FOpndTop;
  ShadowH := -1;
  if ArcBuiltinStrArgOwnsRef(AArg0) then
    ShadowH := UnwShadowOpen(UnwStrKindOf(AArg0));
  Self.EmitExprToX0(AArg1);
  EmitPushX0();                           { [a0][a1] }
  Self.Emit(#9'ldr x1, [sp]');
  Self.Emit(#9'ldr x0, [sp, #16]');
  EmitCallSym(ASym);
  UnwStrOpndClose(ShadowH);
  FOpndTop := ShadowTop;
  if ArcBuiltinStrArgOwnsRef(AArg0) or ArcBuiltinStrArgOwnsRef(AArg1) then
  begin
    EmitPushX0();                         { [a0][a1][result] }
    if ArcBuiltinStrArgOwnsRef(AArg1) then
    begin
      Self.Emit(#9'ldr x0, [sp, #16]');
      EmitStrDisposeX0(AArg1);
    end;
    if ArcBuiltinStrArgOwnsRef(AArg0) then
    begin
      Self.Emit(#9'ldr x0, [sp, #32]');
      EmitStrDisposeX0(AArg0);
    end;
    EmitPopTo('x0');
  end;
  Self.Emit(#9'add sp, sp, #32');
end;

{ Extend a by-value integer parameter arriving in x<ANum> from its own width
  before the prologue spills it.  Integer slots are 8 bytes and read back at
  full width, but the register's upper bits are not ours to trust: a caller
  may pass a wider value, AAPCS64 leaves the bits above a 32-bit argument
  unspecified, and a stack argument is loaded with a zero-extending ldr
  (BUG-20261027-int64-arg-to-integer-param-not-narrowed). }
procedure TArm64Backend.EmitExtendParamReg(const ANum: string; AType: TTypeDesc);

  procedure ShiftPair(const AShr: string; ABits: Int);
  begin
    Self.Emit(Format(#9'lsl x%s, x%s, #%d', [ANum, ANum, ABits]));
    Self.Emit(Format(#9'%s x%s, x%s, #%d', [AShr, ANum, ANum, ABits]));
  end;

begin
  if AType = nil then Exit;
  case AType.Kind of
    tyInteger, tyEnum: Self.Emit(Format(#9'sxtw x%s, w%s', [ANum, ANum]));
    tyUInt32: Self.Emit(Format(#9'mov w%s, w%s', [ANum, ANum]));
    tySmallInt: ShiftPair('asr', 48);
    tyWord: ShiftPair('lsr', 48);
    tyInt8: ShiftPair('asr', 56);
    tyByte: ShiftPair('lsr', 56);
  end;
end;

procedure TArm64Backend.EmitExtendX1(AType: TTypeDesc);
begin
  case AType.Kind of
    tyInteger:  Self.Emit(#9'sxtw x1, w1');
    tyUInt32:   Self.Emit(#9'mov w1, w1');
    tySmallInt: begin Self.Emit(#9'lsl x1, x1, #48'); Self.Emit(#9'asr x1, x1, #48') end;
    tyWord:     begin Self.Emit(#9'lsl x1, x1, #48'); Self.Emit(#9'lsr x1, x1, #48') end;
    tyInt8:     begin Self.Emit(#9'lsl x1, x1, #56'); Self.Emit(#9'asr x1, x1, #56') end;
    tyByte:     begin Self.Emit(#9'lsl x1, x1, #56'); Self.Emit(#9'lsr x1, x1, #56') end;
  end;
end;

{ The header of an immortal string literal, in runtime.str's layout:
  Capacity, pad, RefCount -1, Length.  The data follows at label +
  STR_LIT_HDR. }
procedure TArm64Backend.EmitStrLitHeader(ALen: Int64);
begin
  Self.Emit(Format(#9'.quad %d', [ALen]));    { capacity }
  Self.Emit(#9'.word 0');
  Self.Emit(#9'.word -1');                     { refcount = immortal }
  Self.Emit(Format(#9'.quad %d', [ALen]));    { length }
end;

procedure TArm64Backend.EmitInt64ArgToX0(AExpr: TASTExpr);
begin
  Self.EmitExprToX0(AExpr);
  EmitNarrowX0(AExpr.ResolvedType);
end;

procedure TArm64Backend.EmitNarrowX0(AType: TTypeDesc);
begin
  EmitNarrowReg('x0', AType);
end;

procedure TArm64Backend.EmitWidenNarrowX0(AType: TTypeDesc);
var
  W: Int;
begin
  { x0 holds a value read 64 bits wide from an 8-byte slot whose declared
    type is narrower.  Only the low RawSize bytes are the value: a write
    through memory (Move(..., Result, 2), an untyped var parameter, a
    pointer) stores just those bytes and leaves the rest as they were.
    Re-extend from the declared width and signedness exactly as
    EmitElemLoadFrom loads such a value from memory, so a caller widening
    the result sees the value, not the slot's stale upper bytes
    (BUG-20261217-arm64-narrow-result-move). }
  if AType = nil then Exit;
  W := AType.RawSize();
  case W of
    1:
    begin
      Self.Emit(#9'lsl x0, x0, #56');
      if AType.Kind = tyInt8 then
        Self.Emit(#9'asr x0, x0, #56')
      else
        Self.Emit(#9'lsr x0, x0, #56');
    end;
    2:
    begin
      Self.Emit(#9'lsl x0, x0, #48');
      if AType.Kind = tySmallInt then
        Self.Emit(#9'asr x0, x0, #48')
      else
        Self.Emit(#9'lsr x0, x0, #48');
    end;
    4:
      if AType.Kind in [tyUInt32, tySet, tySingle] then
        Self.Emit(#9'mov w0, w0')     { zero-extends into x0 }
      else
        Self.Emit(#9'sxtw x0, w0');
  else
    { 8 bytes and wider: the slot is the whole value }
  end;
end;

procedure TArm64Backend.EmitNarrowReg(const AReg: string; AType: TTypeDesc);
var
  W: string;
begin
  { normalise AReg to AType's width: truncate + re-extend so the 64-bit
    register value matches the target type's domain }
  if AType = nil then Exit;
  W := 'w' + Copy(AReg, 1, Length(AReg) - 1);
  case AType.Kind of
    tyInteger, tyEnum: Self.Emit(Format(#9'sxtw %s, %s', [AReg, W]));
    tyUInt32:  Self.Emit(Format(#9'mov %s, %s', [W, W]));
    tyByte:
    begin
      Self.Emit(Format(#9'lsl %s, %s, #56', [AReg, AReg]));
      Self.Emit(Format(#9'lsr %s, %s, #56', [AReg, AReg]));
    end;
    tyWord:
    begin
      Self.Emit(Format(#9'lsl %s, %s, #48', [AReg, AReg]));
      Self.Emit(Format(#9'lsr %s, %s, #48', [AReg, AReg]));
    end;
    tySmallInt:
    begin
      Self.Emit(Format(#9'lsl %s, %s, #48', [AReg, AReg]));
      Self.Emit(Format(#9'asr %s, %s, #48', [AReg, AReg]));
    end;
    tyInt8:
    begin
      Self.Emit(Format(#9'lsl %s, %s, #56', [AReg, AReg]));
      Self.Emit(Format(#9'asr %s, %s, #56', [AReg, AReg]));
    end;
    tyBoolean:
    begin
      Self.Emit(Format(#9'cmp %s, #0', [AReg]));
      Self.Emit(Format(#9'cset %s, ne', [AReg]));
    end;
  else
    { 64-bit integers, enums, pointer-like and class kinds pass through }
  end;
end;

procedure TArm64Backend.EmitElemWriteByAddress(AStmt: TStaticSubscriptAssign);
var
  Write: TPointerWriteStmt;
  SavedReady: TPointerWriteStmt;
  PreMark: Int;
begin
  Write := NewElemPointerWrite(AStmt);
  SavedReady := FPtrReady;
  PreMark := FPreNodes.Count;
  { the calls and the indexes, left to right, with their checks; then the
    value; then the element as the value left it }
  Self.PreEvalVarParts(TAddrOfExpr(Write.PtrExpr).Expr, True);
  if PlaceHasDynIndex(TAddrOfExpr(Write.PtrExpr).Expr) then
    Self.EmitExprToX0(Write.PtrExpr);
  FPtrReady := Write;
  EmitPointerWrite(Write);
  FPtrReady := SavedReady;
  DropPreNodes(PreMark);
  DropElemPointerWrite(Write);
end;

procedure TArm64Backend.EmitPointerWrite(AStmt: TPointerWriteStmt);
var
  Owned: Boolean;
  PreMark: Int;
begin
  { P^ := V.  Left to right: a pointer that makes a call comes first, any
    other is read after the value, which may change it.  An ARC release of
    the old pointee happens only after the new value holds its own reference
    (a self-assign through the pointer stays safe). }
  if (AStmt <> FPtrReady) and not PointerFirst(AStmt) and
     PlaceHasIndex(AStmt.PtrExpr) and ExprMayCall(AStmt.ValExpr) then
    { the indexes it is read through are checked before the value }
    Self.EmitExprToX0(AStmt.PtrExpr);
  if (AStmt <> FPtrReady) and (FPreNodes.IndexOf(AStmt.PtrExpr) < 0) and
     PointerFirst(AStmt) then
  begin
    PreMark := FPreNodes.Count;
    Self.PreEvalNode(AStmt.PtrExpr);
    EmitPointerWrite(AStmt);
    DropPreNodes(PreMark);
    Exit;
  end;
  if AStmt.BaseTy = nil then
    InternalError('pointer write with no pointee type (the front end ' +
      'resolves P^)', AStmt);
  { String, class and dynamic-array pointees share one retain/release shape —
    a single refcounted word — differing only in the RTL entry points. }
  if AStmt.BaseTy.IsString() or (AStmt.BaseTy.Kind = tyClass) or
     (AStmt.BaseTy.Kind = tyDynArray) then
  begin
    Self.EmitExprToX0(AStmt.ValExpr);
    if not ArcExprOwnsRef(AStmt.ValExpr) then
    begin
      EmitPushX0();
      if AStmt.BaseTy.IsString() then
        EmitCallSym('_StringAddRef')
      else if AStmt.BaseTy.Kind = tyDynArray then
        EmitCallSym('_DynArrayAddRef')
      else
        EmitCallSym('_ClassAddRef');
      EmitPopTo('x0');
    end;
    EmitPushX0();                          { [val] }
    { locating the target checks its indexes again: the value may have
      shrunk an array, and is released if that raises }
    ArmRngFailReleaseSticky(AStmt.BaseTy, 0, False);
    Self.EmitExprToX0(AStmt.PtrExpr);
    DisarmRngFailRelease();
    Self.Emit(#9'mov x9, x0');
    if AStmt.BaseTy.IsString() then
      EmitArcSwapAt('x9', '_StringRelease')
    else if AStmt.BaseTy.Kind = tyDynArray then
      EmitArcSwapAt('x9', '_DynArrayRelease')
    else
      EmitArcSwapAt('x9', '_ClassRelease');
    Exit;
  end;
  if AStmt.BaseTy.Kind = tyInterface then
  begin
    { P^ := Intf: the pointee is an (obj, itab) pair.  The new obj is
      retained, both halves written, then the old obj released. }
    if not EmitIntfPairToX0X1(AStmt.ValExpr, AStmt.BaseTy) then
    begin
      Self.Emit(#9'stp x0, x1, [sp, #-16]!');
      EmitCallSym('_ClassAddRef');
      Self.Emit(#9'ldp x0, x1, [sp], #16');
    end;
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');        { [pair] }
    ArmRngFailReleaseSticky(AStmt.BaseTy, 0, False);
    Self.EmitExprToX0(AStmt.PtrExpr);
    DisarmRngFailRelease();
    Self.Emit(#9'mov x9, x0');
    EmitPairSwapAt('x9', 0, 0);
    Exit;
  end;
  if IsMethodPtrType(AStmt.BaseTy) then
  begin
    { P^ := V through a pointer to a closure / method pointer: the (Code,
      Env) pair, with EmitFatPairToX0X1's ownership (a 'reference to'
      target holds its own Env: a copied one is retained, a call result's
      +1 transfers); the old Env is released once the new value is stored,
      so P^ := P^ stays safe.  It reached the closure-call refusal. }
    EmitFatPairToX0X1(AStmt.ValExpr, AStmt.BaseTy);
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');        { [pair] }
    ArmRngFailReleaseSticky(AStmt.BaseTy, 0, False);
    Self.EmitExprToX0(AStmt.PtrExpr);
    DisarmRngFailRelease();
    Self.Emit(#9'mov x9, x0');
    if TProceduralTypeDesc(AStmt.BaseTy).IsReference then
    begin
      EmitPairSwapAt('x9', 0, 8);
      Exit;
    end;
    Self.Emit(#9'ldp x0, x1, [sp], #16');
    Self.Emit(#9'stp x0, x1, [x9]');
    Exit;
  end;
  if AStmt.BaseTy.Kind in [tyDouble, tySingle] then
  begin
    Self.EmitExprToD0As(AStmt.ValExpr, AStmt.BaseTy.Kind = tySingle);
    Self.Emit(#9'str d0, [sp, #-16]!');
    Self.EmitExprToX0(AStmt.PtrExpr);
    Self.Emit(#9'ldr d0, [sp], #16');
    if AStmt.BaseTy.Kind = tySingle then
    begin
      Self.Emit(#9'fcvt s0, d0');
      Self.Emit(#9'str s0, [x0]');
    end
    else
      Self.Emit(#9'str d0, [x0]');
    Exit;
  end;
  if IsJumboSetType(AStmt.BaseTy) then
  begin
    { P^ := <jumbo set>: copy the bitmap }
    Self.EmitExprToX0(AStmt.ValExpr);
    EmitPushX0();
    Self.EmitExprToX0(AStmt.PtrExpr);
    EmitPopTo('x1');
    EmitIntLiteral('x2', AStmt.BaseTy.RawSize());
    EmitCallSym('memcpy');
    Exit;
  end;
  if AStmt.BaseTy.Kind in [tyRecord, tyStaticArray] then
  begin
    { P^ := R (TList<TRec>.Add's Dest^ := Value): the x86-64 record-copy
      discipline -- retain the source's managed fields, copy, release the
      destination's old ones (so P^ := P^ stays exact).  A
      record-returning call is materialised first and its +1 references
      TRANSFER, so it is not retained again; a static array's call result is
      borrowed scratch, so its elements are always retained.  The two
      addresses live in callee-saved x19/x22 across the walk calls. }
    Self.Emit(#9'stp x19, x22, [sp, #-16]!');
    Owned := IsRecordCallArg(AStmt.ValExpr);
    if Owned then
      EmitRecCallToRret(AStmt.ValExpr)            { x0 = the scratch }
    else
      EmitRecAddrToX0(AStmt.ValExpr);
    Self.Emit(#9'mov x19, x0');
    if Owned then
    begin
      EmitPushX0();
      ArmRngFailReleaseSticky(AStmt.BaseTy, 0, True);
      Self.Emit(#9'add sp, sp, #16');
    end;
    Self.EmitExprToX0(AStmt.PtrExpr);
    DisarmRngFailRelease();
    Self.Emit(#9'mov x22, x0');
    if (AStmt.BaseTy.Kind = tyRecord) and AggHasManaged(AStmt.BaseTy) then
    begin
      if not Owned then
        Self.EmitRecordFieldRetains(TRecordTypeDesc(AStmt.BaseTy), 'x19');
      Self.EmitAggCopyReleaseOld(AStmt.BaseTy);
    end
    else if (AStmt.BaseTy.Kind = tyStaticArray) and
            AggHasManaged(AStmt.BaseTy) then
    begin
      Self.EmitManagedAddRefAt(AStmt.BaseTy, 'x19');
      Self.EmitAggCopyReleaseOld(AStmt.BaseTy);
    end
    else
    begin
      Self.Emit(#9'mov x0, x22');
      Self.Emit(#9'mov x1, x19');
      EmitIntLiteral('x2', AStmt.BaseTy.RawSize());
      EmitCallSym('memcpy');
    end;
    Self.Emit(#9'ldp x19, x22, [sp], #16');
    Exit;
  end;
  Self.EmitExprToX0(AStmt.ValExpr);
  EmitPushX0();
  Self.EmitExprToX0(AStmt.PtrExpr);
  Self.Emit(#9'mov x9, x0');
  EmitPopTo('x0');
  case AStmt.BaseTy.RawSize() of
    1: Self.Emit(#9'strb w0, [x9]');
    2: Self.Emit(#9'strh w0, [x9]');
    4: Self.Emit(#9'str w0, [x9]');
    8: Self.Emit(#9'str x0, [x9]');
  else
    { every aggregate is copied above; a scalar is 1, 2, 4 or 8 bytes }
    InternalError('pointer write of an unhandled width', AStmt);
  end;
end;

procedure TArm64Backend.EmitExit(AStmt: TExitStmt);
begin
  if AStmt.ResultAssign <> nil then
    Self.EmitStmt(AStmt.ResultAssign)
  else if AStmt.Value <> nil then
    InternalError('Exit with a value but no Result assignment (the front ' +
      'end builds one for every function)', AStmt);
  { leaving through try regions runs their finally bodies on the way out }
  EmitNonLocalLeave(0, 0);
  Self.EmitLeavePendingReleases(0);
  Self.Emit(Format(#9'b %s', [FExitLabel]));
end;

{ ---- routines ------------------------------------------------------------ }

function TArm64Backend.DarwinSym(const AName: string): string;
begin
  { see the declaration — unconditional on Darwin, no classification }
  if FTarget.OS = osMacOS then
    Result := '_' + AName
  else
    Result := AName;
end;

procedure TArm64Backend.EmitCallSym(const AName: string);
begin
  Self.Emit(#9'bl ' + DarwinSym(AName));
end;

function TArm64Backend.SecRodata: string;
begin
  if FTarget.OS = osMacOS then
    Result := '.section __TEXT,__const'
  else
    Result := '.section .rodata';
end;

function TArm64Backend.SecData: string;
begin
  if FTarget.OS = osMacOS then
    Result := '.section __DATA,__data'
  else
    Result := '.section .data';
end;

procedure TArm64Backend.EmitWeakDef(const ASym: string);
begin
  if FTarget.OS = osMacOS then
  begin
    { both, and in this order — see the declaration }
    Self.Emit('.globl ' + ASym);
    Self.Emit('.weak_definition ' + ASym);
  end
  else
    Self.Emit('.weak ' + ASym);
end;

procedure TArm64Backend.EmitGloblDef(const ASym: string);
begin
  { '.globl' is spelled the same on ELF and Mach-O }
  Self.Emit('.globl ' + ASym);
end;

function TArm64Backend.SecBss: string;
begin
  { __DATA,__bss takes plain labels + .zero under clang — verified; it does not
    need Mach-O's .zerofill form. }
  if FTarget.OS = osMacOS then
    Result := '.section __DATA,__bss'
  else
    Result := '.section .bss';
end;

function TArm64Backend.TypeinfoSym(const ABase: string): string;
begin
  Result := DarwinSym('typeinfo.' + ABase);
end;

function TArm64Backend.VtableSym(const ABase: string): string;
begin
  Result := DarwinSym('vtable.' + ABase);
end;

function TArm64Backend.ImpllistSym(const ABase: string): string;
begin
  Result := DarwinSym('impllist.' + ABase);
end;

function TArm64Backend.FieldCleanupSym(const ABase: string): string;
begin
  { '_FieldCleanup.X' is the base name; on Darwin it becomes
    __FieldCleanup.X, which is what QBE emits for the same table }
  Result := DarwinSym('_FieldCleanup.' + ABase);
end;

function TArm64Backend.ImportsSectionDirective: string;
begin
  Result := '.section __BLAISE,__blaise_imports';
end;

function TArm64Backend.ImportSymbol(ADecl: TMethodDecl): string;
begin
  Result := Self.RoutineSym(ADecl, ADecl.Name);
end;

function TArm64Backend.RoutineSym(ADecl: TMethodDecl;
  const AName: string): string;
begin
  if (ADecl <> nil) and ADecl.IsExternal and (ADecl.ExternalName <> '') then
    { an external name takes the prefix like any other: 'getpid' -> _getpid is
      libSystem's real symbol, and '_StringAddRef' -> __StringAddRef matches the
      definition another RTL unit emits for it }
    Result := DarwinSym(ADecl.ExternalName)
  else if (ADecl <> nil) and (ADecl.ResolvedEmitName <> '') then
    Result := DarwinSym(CodegenMangle(ADecl.ResolvedEmitName))
  else if ADecl <> nil then
    Result := DarwinSym(CodegenMangle(ADecl.Name))
  else
    Result := DarwinSym(CodegenMangle(AName));
end;

function TArm64Backend.ItabBaseName(const AName: string): string;
begin
  { an interface variable's itab half ('X.itab') is no symbol of its own:
    it belongs to -- and resolves through -- the variable X }
  Result := AName;
  if (Length(AName) > 5) and
     (Copy(AName, Length(AName) - 5, 5) = '.itab') then
    Result := Copy(AName, 0, Length(AName) - 5);
end;

function TArm64Backend.IsSymTableVar(const AName: string): Boolean;
var
  Sym: TSymbol;
begin
  { a variable the symbol table knows -- a cross-unit global defined in a
    dependency's object; an itab half counts as its variable }
  Result := False;
  if FSymTable = nil then Exit;
  Sym := FSymTable.Lookup(ItabBaseName(AName));
  Result := (Sym <> nil) and (Sym.Kind = skVariable);
  { a static (class-level) var's mangled label, whose owning unit may be
    another translation unit (TFoo.StaticVar across units) }
  if not Result then
    Result := FSymTable.IsClassVarEmit(ItabBaseName(AName));
end;

function TArm64Backend.GlobalSym(const AName: string): string;
var
  Sym: TSymbol;
  Owner, Base: string;
begin
  { Owner resolution mirrors TX86_64Backend.GlobalSymName: an exported
    unit var carries its OwningUnit in the symbol table; an implementation-
    private one is invisible to Lookup and only ever referenced from its
    own unit, so the emitting unit is the owner.  The program name maps
    to a bare name; '_g.' keeps every variable apart from the routines. }
  Result := AName;
  Owner := '';
  Base := ItabBaseName(AName);
  { A module var the EMITTING unit declares belongs to that unit: its own
    declaration shadows a same-named var of any unit it uses, while the flat
    symbol table holds only the session's last-wins winner. }
  if FOwnModuleVars.IndexOf(FCurrentUnitName + '|' + Base) >= 0 then
  begin
    if FCurrentUnitName = '' then Exit;
    if (FProgramName <> '') and SameText(FCurrentUnitName, FProgramName) then Exit;
    Result := MangleUnitPrefix(FCurrentUnitName) + AName;
    Exit;
  end;
  if FSymTable <> nil then
  begin
    Sym := FSymTable.Lookup(Base);
    if (Sym <> nil) and (Sym.Kind = skVariable) and (Sym.OwningUnit <> '') then
      Owner := Sym.OwningUnit;
  end;
  if (Owner = '') and (FModuleVarNames.IndexOf(Base) >= 0) then
    Owner := FCurrentUnitName;
  if Owner = '' then Exit;
  if (FProgramName <> '') and SameText(Owner, FProgramName) then Exit;
  Result := MangleUnitPrefix(Owner) + AName;
end;

procedure TArm64Backend.RegisterTlvGlobal(const ASym: string; AVD: TVarDecl);
var
  Ty: TTypeDesc;
begin
  { A threadvar is a Mach-O TLV: per-thread storage reached through its
    descriptor (EmitTlvAddr), never an ordinary _g. global.  The storage has
    the layout a plain global of the type would have, because every access
    goes through the same EmitLoadSlot / EmitStoreSlot / EmitSlotAddr: an
    interface is ONE 16-byte obj+itab block (its <Name>_itab half resolves
    to the TLV address + 8, see TlvSlotAddrToX0), a closure or method pointer
    a 16-byte Code+Env pair, an aggregate its full size.  An initialiser
    becomes the TLV's __thread_data image, copied into every new thread.
    Threadvars are not on the program-exit release lists -- their lifetime is
    per-thread (as on x86-64): a managed one is released at THREAD exit
    through its node and finaliser (EmitThreadVarFini). }
  Ty := AVD.ResolvedType;
  FTlvGlobals.AddObject(ASym, AVD);
  if (Ty.Kind = tyInterface) or IsMethodPtrType(Ty) then
    FTlvSize.Items[ASym] := 16
  else if (Ty.Kind in [tyRecord, tyStaticArray]) or
          ((Ty is TSetTypeDesc) and TSetTypeDesc(Ty).IsJumbo()) then
    FTlvSize.Items[ASym] := Ty.RawSize()
  else
    FTlvSize.Items[ASym] := 8;
  if AVD.InitConst <> nil then
    RegisterGlobalInit(ASym, AVD);
end;

function TArm64Backend.IsTlvSlot(const AName, ASym: string): Boolean;
var
  Base: string;
  Sym: TSymbol;
begin
  { ASym (the mangled GlobalSym of AName) names threadvar storage: a TLV this
    object defines, the itab half <Name>_itab of an interface TLV, or a
    threadvar a USED unit defines -- its _tv. descriptor is a global symbol
    of that unit's object, so this one reaches it the same way }
  Base := ItabBaseName(ASym);
  Result := FTlvGlobals.IndexOf(Base) >= 0;
  if Result or (FSymTable = nil) then Exit;
  if FOwnModuleVars.IndexOf(FCurrentUnitName + '|' + ItabBaseName(AName)) >= 0 then
    Exit;
  Sym := FSymTable.Lookup(ItabBaseName(AName));
  Result := (Sym <> nil) and (Sym.Kind = skVariable) and Sym.IsThreadVar;
end;

function TArm64Backend.TlvSlotAddrToX0(const AName, ASym: string): Boolean;
var
  Base: string;
begin
  { x0 := this thread's address of threadvar slot ASym.  An interface TLV is
    ONE 16-byte block, so its itab half lives 8 bytes in.  False when ASym is
    no threadvar. }
  Result := IsTlvSlot(AName, ASym);
  if not Result then Exit;
  Base := ItabBaseName(ASym);
  NoteTlvTouch(AName, Base);
  EmitTlvAddr(Base);
  if Base <> ASym then
    Self.Emit(#9'add x0, x0, #8');
end;

procedure TArm64Backend.NoteTlvTouch(const AName, ABase: string);
var
  I: Int;
  Ty: TTypeDesc;
  Sym: TSymbol;
begin
  { A managed threadvar touched by the routine being lowered: it arms the
    variable's node on entry (the call TvArmEnd splices in).  The type comes
    from this object's own declaration, else from the symbol table -- the
    same type-only test EmitTlvSections uses to decide the node exists. }
  if FTvArmNodes = nil then Exit;
  Ty := nil;
  I := FTlvGlobals.IndexOf(ABase);
  if I >= 0 then
    Ty := TVarDecl(FTlvGlobals.Objects[I]).ResolvedType
  else if FSymTable <> nil then
  begin
    Sym := FSymTable.Lookup(ItabBaseName(AName));
    if Sym <> nil then
      Ty := Sym.TypeDesc;
  end;
  if ArcScopeExitReleaseKind(Ty) <> arkNone then
    NoteTvArm('_tvn.' + ABase);
end;

function TArm64Backend.TvArmCallText(const ANode: string): string;
begin
  Result := #9'adrp x0, ' + ANode + '@PAGE' + #10 +
            #9'add x0, x0, ' + ANode + '@PAGEOFF' + #10 +
            #9'bl ' + DarwinSym('_ThreadVarArm') + #10;
end;

procedure TArm64Backend.RegisterGlobalInit(const ASym: string; AVD: TVarDecl);
var
  SAT: TStaticArrayTypeDesc;
  ElemDir, Lines, ElemSym, Value: string;
  J, At, Off, Kind, Size: Int;
begin
  { Integer, float, string and static-array initialisers become .data
    entries; const-expression initialisers stay honest holes. }
  { the initialiser of a record or an array of records: the folded image,
    each entry at its offset and the bytes between them zero; a string field
    points at its own immortal blob, as an element of a string array does }
  if AVD.InitConst.RecordImage <> nil then
  begin
    Lines := '';
    At := 0;
    for J := 0 to AVD.InitConst.RecordImage.Count - 1 do
    begin
      DecodeRecordImageEntry(AVD.InitConst.RecordImage[J], Off, Kind, Size,
        Value);
      if Off > At then
        Lines := Lines + #10 + Format(#9'.zero %d', [Off - At]);
      if Kind = Ord('s') then
      begin
        ElemSym := Format('%s_f%d', [ASym, J]);
        FGlobalStrInits.Add(ElemSym);
        FGlobalStrVals.Add(Value);
        Lines := Lines + #10 + Format(#9'.quad __gi_%s_d', [ElemSym]);
      end
      else if Kind = Ord('b') then
        Lines := Lines + #10#9'.byte ' + Value
      else if Kind = Ord('h') then
        Lines := Lines + #10#9'.hword ' + Value
      else if Kind = Ord('w') then
        Lines := Lines + #10#9'.word ' + Value
      else if Kind = Ord('f') then
        Lines := Lines + #10#9'.float ' + Value
      else if Kind = Ord('d') then
        Lines := Lines + #10#9'.double ' + Value
      else
        Lines := Lines + #10#9'.quad ' + Value;
      At := Off + Size;
    end;
    if AVD.ResolvedType.RawSize() > At then
      Lines := Lines + #10 + Format(#9'.zero %d', [AVD.ResolvedType.RawSize() - At]);
    { every line was written after a newline }
    FGlobalInits.Add(ASym, Copy(Lines, 1, Length(Lines) - 1));
    Exit;
  end;
  if AVD.InitConst.IsArrayConst then
  begin
    if (AVD.ResolvedType = nil) or
       (AVD.ResolvedType.Kind <> tyStaticArray) then
      InternalError('parenthesised initialiser on a non-array global (the ' +
        'front end requires a static array type)', AVD);
    { multi-dim const arrays are nested static-array types: the directive
      is governed by the INNERMOST scalar element and the flat row-major
      element list already matches the contiguous layout }
    SAT := TStaticArrayTypeDesc(AVD.ResolvedType);
    while (SAT.ElementType <> nil) and
          (SAT.ElementType.Kind = tyStaticArray) do
      SAT := TStaticArrayTypeDesc(SAT.ElementType);
    if SAT.ElementType = nil then
      InternalError('initialised static array with no element type', AVD);
    Lines := '';
    if SAT.ElementType.Kind = tyString then
    begin
      { each element points at its own immortal blob — .quad takes a bare
        symbol only (no addend arithmetic), so the _d label sits AT the
        element's data, same scheme as scalar string globals }
      for J := 0 to AVD.InitConst.ArrayElements.Count - 1 do
      begin
        ElemSym := Format('%s_e%d', [ASym, J]);
        FGlobalStrInits.Add(ElemSym);
        FGlobalStrVals.Add(AVD.InitConst.ArrayElements.Strings[J]);
        if J > 0 then Lines := Lines + #10;
        Lines := Lines + Format(#9'.quad __gi_%s_d', [ElemSym]);
      end;
      FGlobalInits.Add(ASym, Lines);
      Exit;
    end;
    case SAT.ElementType.Kind of
      tyByte, tyInt8, tyBoolean: ElemDir := #9'.byte ';
      tySmallInt, tyWord: ElemDir := #9'.hword ';
      tyInt64, tyUInt64, tyPointer, tyPChar: ElemDir := #9'.quad ';
      tyDouble: ElemDir := #9'.double ';
      tySingle: ElemDir := #9'.float ';
    else
      ElemDir := #9'.word ';
    end;
    for J := 0 to AVD.InitConst.ArrayElements.Count - 1 do
    begin
      if J > 0 then Lines := Lines + #10;
      Lines := Lines + ElemDir + AVD.InitConst.ArrayElements.Strings[J];
    end;
    FGlobalInits.Add(ASym, Lines);
    Exit;
  end;
  if AVD.InitConst.IsSet and (AVD.ResolvedType <> nil) and
     (AVD.ResolvedType.Kind = tySet) then
  begin
    { a set initialiser: the jumbo byte bitmap padded to the storage size,
      else the small-set bitmask (one 8-byte data word, as for integers) }
    if TSetTypeDesc(AVD.ResolvedType).IsJumbo() then
    begin
      Lines := '';
      for J := 0 to AVD.InitConst.ConstSetBytes.Count - 1 do
      begin
        if J > 0 then Lines := Lines + #10;
        Lines := Lines + #9'.byte ' + AVD.InitConst.ConstSetBytes.Strings[J];
      end;
      if AVD.ResolvedType.RawSize() > AVD.InitConst.ConstSetBytes.Count then
        Lines := Lines + #10 + Format(#9'.zero %d',
          [AVD.ResolvedType.RawSize() - AVD.InitConst.ConstSetBytes.Count]);
      FGlobalInits.Add(ASym, Lines);
    end
    else
      FGlobalInits.Add(ASym, Format(#9'.quad %d', [AVD.InitConst.IntVal]));
    Exit;
  end;
  if AVD.InitConst.IsString then
  begin
    { the global points at an immortal blob emitted beside the .data
      entry; program-exit _StringRelease is a no-op on refcnt -1 }
    FGlobalStrInits.Add(ASym);
    FGlobalStrVals.Add(AVD.InitConst.StrVal);
    FGlobalInits.Add(ASym, Format(#9'.quad __gi_%s_d', [ASym]));
    Exit;
  end;
  if AVD.InitConst.IsFloat and (AVD.ResolvedType.Kind = tySingle) then
    { a Single in the low half of the 8-byte slot, where its reads find it }
    FGlobalInits.Add(ASym, #9'.float ' + AVD.InitConst.StrVal + #10#9'.long 0')
  else if AVD.InitConst.IsFloat then
    FGlobalInits.Add(ASym, #9'.double ' + AVD.InitConst.StrVal)
  else
    FGlobalInits.Add(ASym, Format(#9'.quad %d', [AVD.InitConst.IntVal]));
end;

procedure TArm64Backend.EmitDynArrayLiteral(AExpr: TArrayLiteralExpr);
var
  Elem: TTypeDesc;
  I:    Int;
  ShadowTop, ShadowH: Int;
begin
  { x0 := a fresh array (refcount 1) of the elements.  SetLength from nil
    allocates them zeroed, so each element store sees an empty slot: a
    borrowed managed value is retained, an owned one moves in. }
  if AExpr.Elements.Count = 0 then
  begin
    Self.Emit(#9'mov x0, xzr');
    Exit;
  end;
  Elem := TDynArrayTypeDesc(AExpr.ResolvedType).ElementType;
  Self.Emit(#9'mov x0, xzr');
  EmitIntLiteral('x1', AExpr.Elements.Count);
  EmitDynSetLengthCall(Elem);
  EmitPushX0();                                  { [data] }
  { the new array (and the elements stored so far) is the frame's while
    the later elements are evaluated }
  ShadowTop := FOpndTop;
  ShadowH := UnwShadowOpen(UNW_DYN);
  for I := 0 to AExpr.Elements.Count - 1 do
  begin
    Self.Emit(#9'ldr x0, [sp]');
    if I > 0 then
      EmitAddSubImm('add', 'x0', 'x0', I * Elem.RawSize());
    EmitPushX0();                                { [data][elemaddr] }
    EmitElemStoreStacked(Elem, TASTExpr(AExpr.Elements.Items[I]), AExpr);
  end;
  UnwStrOpndClose(ShadowH);
  FOpndTop := ShadowTop;
  EmitPopTo('x0');
end;

procedure TArm64Backend.EmitSmallSetLiteral(AExpr: TArrayLiteralExpr);
var
  Mask: Int64;
  I: Int;
  Elem: TASTExpr;
  HasRuntime: Boolean;
begin
  { small set (<= 64 members): compile-time members fold into an
    immediate mask; runtime members OR their bit in afterwards }
  Mask := 0;
  HasRuntime := False;
  for I := 0 to AExpr.Elements.Count - 1 do
  begin
    Elem := TASTExpr(AExpr.Elements.Items[I]);
    if Elem is TIntLiteral then
      Mask := Mask or (Int64(1) shl TIntLiteral(Elem).Value)
    else if (Elem is TIdentExpr) and TIdentExpr(Elem).IsConstant then
      Mask := Mask or (Int64(1) shl TIdentExpr(Elem).ConstValue)
    else
      HasRuntime := True;
  end;
  EmitIntLiteral('x0', Mask);
  if not HasRuntime then Exit;
  for I := 0 to AExpr.Elements.Count - 1 do
  begin
    Elem := TASTExpr(AExpr.Elements.Items[I]);
    if (Elem is TIntLiteral) or
       ((Elem is TIdentExpr) and TIdentExpr(Elem).IsConstant) then
      Continue;
    EmitPushX0();
    Self.EmitExprToX0(Elem);
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
    Self.Emit(#9'movz x2, #1');
    Self.Emit(#9'lsl x2, x2, x1');
    Self.Emit(#9'orr x0, x0, x2');
  end;
end;

procedure TArm64Backend.EmitJumboSetOp(ABE: TBinaryExpr);
var
  NBytes: Int;
  Slot: string;
begin
  { Jumbo set operators.  A jumbo set VALUE is its bitmap ADDRESS (in x0), so
    both operands evaluate to pointers and every operator is an RTL call.  The
    left address is parked across the evaluation of the right operand. }
  NBytes := TSetTypeDesc(ABE.Left.ResolvedType).RawByteSize();
  Self.EmitExprToX0(ABE.Left);
  if SetOperandNeedsCopy(ABE.Left, ABE.Right) then
  begin
    Slot := Self.NewSetSlot();
    Self.Emit(#9'mov x1, x0');
    EmitSlotAddr('x0', Slot);
    EmitIntLiteral('x2', ABE.Left.ResolvedType.RawSize());
    EmitCallSym('memcpy');
    EmitSlotAddr('x0', Slot);
  end;
  EmitPushX0();
  Self.EmitExprToX0(ABE.Right);         { x0 = B }

  if ABE.Op in [boEQ, boNE] then
  begin
    Self.Emit(#9'mov x1, x0');          { B }
    EmitPopTo('x0');                    { A }
    EmitIntLiteral('x2', NBytes);
    EmitCallSym('_SetEqual');
    if ABE.Op = boNE then
      Self.Emit(#9'eor x0, x0, #1');
    Exit;
  end;
  if ABE.Op in [boLE, boGE] then
  begin
    { _SetSubset(A, B) tests "A is a subset of B".  For >= the operands swap. }
    if ABE.Op = boLE then
    begin
      Self.Emit(#9'mov x1, x0');        { B }
      EmitPopTo('x0');                  { A }
    end
    else
      { A becomes the B-arg; x0 (the right operand) is the A-arg }
      EmitPopTo('x1');
    EmitIntLiteral('x2', NBytes);
    EmitCallSym('_SetSubset');
    Exit;
  end;
  { union, intersection and difference make a new bitmap }
  Slot := Self.NewSetSlot();
  Self.Emit(#9'mov x2, x0');            { B }
  EmitPopTo('x1');                      { A }
  EmitSlotAddr('x0', Slot);
  EmitIntLiteral('x3', NBytes);
  case ABE.Op of
    boAdd: EmitCallSym('_SetUnion');
    boMul: EmitCallSym('_SetInter');
    boSub: EmitCallSym('_SetDiff');
  else
    { unreachable: jumbo sets combine only with + * - }
  end;
  EmitSlotAddr('x0', Slot);
end;

procedure TArm64Backend.EmitJumboSetLiteral(AExpr: TArrayLiteralExpr);
var
  I: Int;
  Slot: string;
begin
  { jumbo set literal (>64 members): build the bitmap in a slot of its own,
    memset 0, then _SetInclude each member's ordinal; x0 = its address }
  Slot := Self.NewSetSlot();
  EmitSlotAddr('x0', Slot);
  Self.Emit(#9'movz x1, #0');
  EmitIntLiteral('x2', SET_SLOT_BYTES);
  EmitCallSym('memset');
  for I := 0 to AExpr.Elements.Count - 1 do
  begin
    Self.EmitExprToX0(TASTExpr(AExpr.Elements.Items[I]));   { ordinal }
    Self.Emit(#9'mov x1, x0');
    EmitSlotAddr('x0', Slot);
    EmitCallSym('_SetInclude');
  end;
  EmitSlotAddr('x0', Slot);
end;

function TArm64Backend.IsJumboSetType(AType: TTypeDesc): Boolean;
begin
  Result := (AType is TSetTypeDesc) and TSetTypeDesc(AType).IsJumbo();
end;

function TArm64Backend.NewSetSlot: string;
begin
  Result := '_jset.n' + IntToStr(FSetSlotsUsed);
  Inc(FSetSlotsUsed);
  if not FFrame.ContainsKey(Result) then
    AddLocal(Result, SET_SLOT_BYTES);
end;

procedure TArm64Backend.EmitStaticElemAddr(ASub: TStringSubscriptExpr);
var
  ESz: Int;
  Mark: Int;
begin
  if ExprMayCall(ASub.IndexExpr) and ExprMayCall(ASub.StrExpr) and
     (FPreNodes.IndexOf(ASub.IndexExpr) < 0) then
  begin
    { left to right, and never through a stale address: what the array's
      storage expression runs, the index, then the storage, which the index
      may have moved }
    Mark := FPreNodes.Count;
    Self.PreEvalVarParts(ASub, False);
    EmitStaticElemAddr(ASub);
    DropPreNodes(Mark);
    Exit;
  end;
  { x0 := &base[index].  The base must be a plain local/global array
    identifier or an array CONST (semantic hands us its data label);
    chained/field bases stay NotYet. }
  ESz := TStaticArrayTypeDesc(
    ASub.StrExpr.ResolvedType).ElementType.RawSize();
  if not (ASub.StrExpr is TIdentExpr) or
     (TIdentExpr(ASub.StrExpr).ParamMode = pmVar) or
     TIdentExpr(ASub.StrExpr).IsImplicitSelfMethod then
  begin
    { any other base -- an element of an outer array (G[I][J], the
      desugared G[I, J]), an array field, P^, a var array parameter: the
      base is the inner array's storage address }
    { left to right: the array's storage, then the index -- except that a
      storage expression free of calls (DA[I], R.Rows) is located after an
      index that may run code, which could move it (resize DA) }
    if ExprMayCall(ASub.IndexExpr) and not ExprMayCall(ASub.StrExpr) then
    begin
      Self.EmitExprToX0(ASub.IndexExpr);
      if TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound > 0 then
        EmitAddSubImm('sub', 'x0', 'x0',
          TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound)
      else if TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound < 0 then
        EmitAddSubImm('add', 'x0', 'x0',
          -TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound);
      EmitPushX0();
      EmitArrayStorageAddr(ASub.StrExpr);
      EmitPopTo('x1');
      EmitIntLiteral('x2', ESz);
      Self.Emit(#9'mul x1, x1, x2');
      Self.Emit(#9'add x0, x0, x1');
      Exit;
    end;
    EmitArrayStorageAddr(ASub.StrExpr);
    EmitPushX0();
    Self.EmitExprToX0(ASub.IndexExpr);
    if TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound > 0 then
      EmitAddSubImm('sub', 'x0', 'x0',
        TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound)
    else if TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound < 0 then
      EmitAddSubImm('add', 'x0', 'x0',
        -TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound);
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
    EmitIntLiteral('x2', ESz);
    Self.Emit(#9'mul x1, x1, x2');
    Self.Emit(#9'add x0, x0, x1');
    Exit;
  end;
  Self.EmitExprToX0(ASub.IndexExpr);
  { const arrays are 1-low sometimes (array[1..12]) — the semantic pass
    keeps the declared bounds, so subtract the low bound }
  if TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound <> 0 then
  begin
    EmitIntLiteral('x1',
      TStaticArrayTypeDesc(ASub.StrExpr.ResolvedType).LowBound);
    Self.Emit(#9'sub x0, x0, x1');
  end;
  EmitPushX0();
  if TIdentExpr(ASub.StrExpr).ConstArraySymbol <> '' then
  begin
    Self.Emit(Format(#9'adrp x0, %s@PAGE',
      [CodegenMangle(TIdentExpr(ASub.StrExpr).ConstArraySymbol)]));
    Self.Emit(Format(#9'add x0, x0, %s@PAGEOFF',
      [CodegenMangle(TIdentExpr(ASub.StrExpr).ConstArraySymbol)]));
  end
  else
    { a frame / global array, a static-array FIELD of Self (inline at
      Self+offset, no deref -- leg 16), or one captured from an enclosing
      routine (through '_cap.') }
    EmitRecIdentAddr('x0', TIdentExpr(ASub.StrExpr));
  EmitPopTo('x1');
  EmitIntLiteral('x2', ESz);
  Self.Emit(#9'mul x1, x1, x2');
  Self.Emit(#9'add x0, x0, x1');
end;

procedure TArm64Backend.EmitArrayStorageAddr(AExpr: TASTExpr);
var
  Sub: TStringSubscriptExpr;
begin
  if IsStaticArrayValueCast(AExpr) then
  begin
    { TArr(X): a value cast of a same-sized array reinterprets its storage,
      so the array lives at the operand's address (as TRec(R) does in
      EmitRecAddrToX0).  Tested before the call arm below: a cast is a
      TFuncCallExpr too, and that arm would send it straight back here. }
    EmitArrayStorageAddr(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]));
    Exit;
  end;
  if IsInlineBytesAgg(AExpr.ResolvedType) and IsAggCallValue(AExpr) then
  begin
    { MakeArr()[I], Obj.Prop[I], Prop[I] inside a method: a static-array-
      returning call (a getter included) evaluates to the address of its
      per-site result buffer -- it has no storage of its own to address }
    Self.EmitExprToX0(AExpr);
    Exit;
  end;
  if AExpr is TIdentExpr then
  begin
    if TIdentExpr(AExpr).ConstArraySymbol <> '' then
    begin
      Self.Emit(Format(#9'adrp x0, %s@PAGE',
        [CodegenMangle(TIdentExpr(AExpr).ConstArraySymbol)]));
      Self.Emit(Format(#9'add x0, x0, %s@PAGEOFF',
        [CodegenMangle(TIdentExpr(AExpr).ConstArraySymbol)]));
    end
    else
      { frame/global slot, Self field, captured or var parameter }
      EmitRecIdentAddr('x0', TIdentExpr(AExpr));
    Exit;
  end;
  if (AExpr is TStringSubscriptExpr) and
     (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType <> nil) then
  begin
    { an inner array that is itself an element: its storage IS the
      element's address }
    Sub := TStringSubscriptExpr(AExpr);
    case Sub.StrExpr.ResolvedType.Kind of
      tyStaticArray: EmitStaticElemAddr(Sub);
      tyDynArray, tyOpenArray: EmitDynElemAddr(Sub);
    else
      InternalError('inner array of a non-array subscript base', AExpr);
    end;
    Exit;
  end;
  if (AExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(AExpr).ConstArraySymbol <> '') then
  begin
    { a member const ARRAY (ShowOpen(TFoo.Names), for X in TFoo.Names): its
      storage is the data blob's label -- it has no field to address.  A
      folded outer subscript (TK.KG[I, J]) names one row of it }
    EmitMemberConstArrayAddrToX0(TFieldAccessExpr(AExpr));
    Exit;
  end;
  if AExpr is TFieldAccessExpr then
  begin
    EmitRecFieldAddrToX0(TFieldAccessExpr(AExpr));
    Exit;
  end;
  if AExpr is TDerefExpr then
  begin
    Self.EmitExprToX0(TDerefExpr(AExpr).Expr);
    Exit;
  end;
  InternalError('static-array storage of an expression that is not a ' +
    'variable, element, field, cast, call or dereference', AExpr);
end;

procedure TArm64Backend.EmitDynElemAddr(ASub: TStringSubscriptExpr);
var
  ESz: Int;
begin
  { x0 := dataptr + index*elemsize — the base VALUE is the element-0
    pointer (dyn-array header sits below it; an open-array param slot
    holds the caller's data pointer directly) }
  if ASub.StrExpr.ResolvedType.Kind = tyOpenArray then
    ESz := TOpenArrayTypeDesc(
      ASub.StrExpr.ResolvedType).ElementType.RawSize()
  else
    ESz := TDynArrayTypeDesc(
      ASub.StrExpr.ResolvedType).ElementType.RawSize();
  if not (ASub.StrExpr is TIdentExpr) then
  begin
    { a dyn array reached through an expression (an element of an outer
      array, a field): its VALUE is the data pointer -- a borrow.  An owned
      transient base (a call result: MakeArr()[I], D['k'][I]) holds the only
      reference, so its release is deferred to the statement boundary, after
      the element has been consumed -- releasing it here would leave the
      element address dangling }
    { left to right: the array, then the index.  An index that may run
      code could resize the array: an array expression free of calls is
      then evaluated after it (no side effect to reorder), and a borrowed
      array from an expression with calls is pinned while it runs }
    if ExprMayCall(ASub.IndexExpr) and not ExprMayCall(ASub.StrExpr) then
    begin
      Self.EmitExprToX0(ASub.IndexExpr);
      EmitPushX0();
      Self.EmitExprToX0(ASub.StrExpr);
      EmitPopTo('x1');
      if ASub.StrExpr.ResolvedType.Kind = tyDynArray then
        EmitDynIndexCheck('x0', 'x1');
      EmitIntLiteral('x2', ESz);
      Self.Emit(#9'mul x1, x1, x2');
      Self.Emit(#9'add x0, x0, x1');
      Exit;
    end;
    Self.EmitExprToX0(ASub.StrExpr);
    if ArcExprOwnsRef(ASub.StrExpr) then
      DeferNativeRelease('_DynArrayRelease')
    else if (ASub.StrExpr.ResolvedType.Kind = tyDynArray) and
            ExprMayCall(ASub.IndexExpr) then
    begin
      EmitPushX0();
      EmitCallSym('_DynArrayAddRef');
      EmitPopTo('x0');
      DeferNativeRelease('_DynArrayRelease');
    end;
    EmitPushX0();
    Self.EmitExprToX0(ASub.IndexExpr);
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
    if ASub.StrExpr.ResolvedType.Kind = tyDynArray then
      EmitDynIndexCheck('x0', 'x1');
    EmitIntLiteral('x2', ESz);
    Self.Emit(#9'mul x1, x1, x2');
    Self.Emit(#9'add x0, x0, x1');
    Exit;
  end;
  Self.EmitExprToX0(ASub.IndexExpr);
  EmitPushX0();
  if TIdentExpr(ASub.StrExpr).IsImplicitSelf and
     (TIdentExpr(ASub.StrExpr).ImplicitFieldInfo <> nil) then
  begin
    { dyn-array FIELD of Self: the data pointer sits at Self + offset }
    EmitLoadSlot('x0', 'Self');
    Self.Emit(Format(#9'ldr x0, [x0, #%d]',
      [TFieldInfo(TIdentExpr(ASub.StrExpr).ImplicitFieldInfo).Offset]));
  end
  else if IsCaptured(TIdentExpr(ASub.StrExpr).Name) then
  begin
    { captured: '_cap.' holds the storage address (a var param's storage
      holds the caller's address, one more deref); the data pointer is the
      value stored there }
    EmitLoadSlot('x0', '_cap.' + TIdentExpr(ASub.StrExpr).Name);
    if (TIdentExpr(ASub.StrExpr).ParamMode = pmVar) and
       (ASub.StrExpr.ResolvedType.Kind <> tyOpenArray) then
      Self.Emit(#9'ldr x0, [x0]');
    Self.Emit(#9'ldr x0, [x0]');
  end
  else
  begin
    EmitLoadSlot('x0', TIdentExpr(ASub.StrExpr).Name);
    { a var dyn-array parameter's slot holds the caller variable's address;
      a var OPEN array is still the plain (data, high) pair -- its slot
      already holds the element-0 pointer }
    if (TIdentExpr(ASub.StrExpr).ParamMode = pmVar) and
       (ASub.StrExpr.ResolvedType.Kind <> tyOpenArray) then
      Self.Emit(#9'ldr x0, [x0]');
  end;
  EmitPopTo('x1');
  if ASub.StrExpr.ResolvedType.Kind = tyDynArray then
    EmitDynIndexCheck('x0', 'x1');
  EmitIntLiteral('x2', ESz);
  Self.Emit(#9'mul x1, x1, x2');
  Self.Emit(#9'add x0, x0, x1');
end;

procedure TArm64Backend.EmitFieldElemAddr(AFAE: TFieldAccessExpr);
var
  ESz, LowB: Int;
  IdxFirst, Derefed: Boolean;
  Mark: Int;
begin
  if (AFAE.FieldInfo <> nil) and ExprMayCall(AFAE.PropIndexExpr) and
     ExprMayCall(AFAE.Base) and
     (FPreNodes.IndexOf(AFAE.PropIndexExpr) < 0) then
  begin
    { what the receiver runs, the index, then the receiver's place, which the
      index may have moved }
    Mark := FPreNodes.Count;
    Self.PreEvalVarParts(AFAE.Base, False);
    Self.CheckPlaceBefore(AFAE.Base, AFAE.PropIndexExpr);
    Self.PreEvalNode(AFAE.PropIndexExpr);
    EmitFieldElemAddr(AFAE);
    DropPreNodes(Mark);
    Exit;
  end;
  { x0 := address of AFAE (an array-typed field element: Obj.Arr[I]).
    Mirrors x86-64 @Rec.Arr[I] (:9765-9827).  First materialise the record/
    instance BASE into x0, then add the field offset, then add the scaled
    (low-bound-adjusted) index.  A CLASS base must be DEREFED to the instance
    pointer BEFORE adding the field offset (the QBE trap: adding the offset to
    the slot address yields a garbage pointer). }
  if AFAE.FieldInfo = nil then
    InternalError('address of an array-field element with no field info', AFAE);
  if AFAE.FieldInfo.TypeDesc.Kind = tyStaticArray then
  begin
    ESz := TStaticArrayTypeDesc(AFAE.FieldInfo.TypeDesc).ElementType.RawSize();
    LowB := TStaticArrayTypeDesc(AFAE.FieldInfo.TypeDesc).LowBound;
  end
  else if AFAE.FieldInfo.TypeDesc.Kind = tyDynArray then
  begin
    ESz := TDynArrayTypeDesc(AFAE.FieldInfo.TypeDesc).ElementType.RawSize();
    LowB := 0;
  end
  else if AFAE.FieldInfo.TypeDesc.Kind = tyOpenArray then
  begin
    ESz := TOpenArrayTypeDesc(AFAE.FieldInfo.TypeDesc).ElementType.RawSize();
    LowB := 0;
  end
  else
    InternalError('address of an element of a non-array field', AFAE);
  { left to right, and never through a stale data pointer: an index that
    may run code could replace the array.  A receiver free of calls is
    evaluated after such an index (no side effect to reorder); a receiver
    with calls comes first and is held (an owned one's release deferred, a
    borrowed object retained).  The field's data pointer is read after the
    index either way. }
  IdxFirst := ExprMayCall(AFAE.PropIndexExpr) and
    ((AFAE.Base = nil) or not ExprMayCall(AFAE.Base));
  Derefed := False;
  if IdxFirst then
  begin
    Self.EmitExprToX0(AFAE.PropIndexExpr);
    if LowB <> 0 then
    begin
      EmitIntLiteral('x1', LowB);
      Self.Emit(#9'sub x0, x0, x1');
    end;
    EmitPushX0();                                  { park index }
  end;
  { --- base into x0 --- }
  if (AFAE.Base <> nil) and (AFAE.Base.ResolvedType <> nil) and
     (AFAE.Base.ResolvedType.Kind = tyRecord) then
    { a RECORD-valued chained base (c.N.A[I] -- a record field of a class,
      O.Ora[X].Arr[C] -- a record element): its ADDRESS }
    EmitRecAddrToX0(AFAE.Base)
  else if AFAE.Base <> nil then
  begin
    Self.EmitExprToX0(AFAE.Base);                { chained receiver }
    { an OWNED transient instance (MkObj().Arr[1]) must outlive every use of
      the element address: its release is deferred to the statement end.
      It was never released at all. }
    if ArcExprOwnsRef(AFAE.Base) then
      DeferNativeClassRelease()
    else if (AFAE.Base.ResolvedType <> nil) and
            (AFAE.Base.ResolvedType.Kind = tyClass) and
            ExprMayCall(AFAE.PropIndexExpr) then
    begin
      EmitPushX0();
      EmitCallSym('_ClassAddRef');
      EmitPopTo('x0');
      DeferNativeClassRelease();
    end;
  end
  else if AFAE.IsImplicitSelf then
  begin
    { Self, stepped across the intermediate field (FInner.Arr[I]):
      EmitImplicitBaseStep already DEREFERENCES a class-typed intermediate.
      A further `ldr` for IsClassAccess loaded the instance's vtable word as
      the base, so @FInner.Arr[1] / FInner.Arr[1] read garbage silently --
      EmitRecFieldAddrToX0 composes the same shape without it. }
    EmitLoadSlot('x0', 'Self');
    EmitImplicitBaseStep('x0', TFieldInfo(AFAE.ImplicitBaseInfo));
  end
  else if AFAE.IsClassAccess then
  begin
    { the instance POINTER lives in the field's owner slot (captured -> _cap.,
      var-param -> extra deref); EmitCapturedBase handles both, else bare load }
    if not EmitCapturedBase('x0', AFAE.RecordName, True, AFAE.IsVarParam) then
    begin
      EmitLoadSlot('x0', AFAE.RecordName);
      if AFAE.IsVarParam then
        Self.Emit(#9'ldr x0, [x0]');   { var-param class: slot -> instance }
    end;
  end
  else
    { TRUE var record → deref slot to caller addr; by-value/local/global record
      → EmitSlotAddr (the '__pptr.' discriminator keeps a by-value param off the
      double-deref path). }
    EmitRecordBaseAddr('x0', AFAE.RecordName, AFAE.IsVarParam);
  { --- add field offset --- }
  if AFAE.FieldInfo.Offset <> 0 then
    EmitAddSubImm('add', 'x0', 'x0', AFAE.FieldInfo.Offset);
  { --- the index, then the data pointer (read after the index) --- }
  if IdxFirst then
  begin
    Self.Emit(#9'mov x1, x0');                     { field slot / storage }
    EmitPopTo('x0');                               { index }
  end
  else
  begin
    { an index that cannot run code cannot replace the array: the data
      pointer may be read first }
    Derefed := (AFAE.FieldInfo.TypeDesc.Kind in [tyDynArray, tyOpenArray]) and
      not ExprMayCall(AFAE.PropIndexExpr);
    if Derefed then
      Self.Emit(#9'ldr x0, [x0]');                 { the data pointer }
    EmitPushX0();                                  { park field slot / data }
    Self.EmitExprToX0(AFAE.PropIndexExpr);         { index -> x0 }
    if LowB <> 0 then
    begin
      EmitIntLiteral('x1', LowB);
      Self.Emit(#9'sub x0, x0, x1');
    end;
    EmitPopTo('x1');                               { field slot / data }
  end;
  if (AFAE.FieldInfo.TypeDesc.Kind in [tyDynArray, tyOpenArray]) and
     not Derefed then
    Self.Emit(#9'ldr x1, [x1]');                   { the data pointer }
  if AFAE.FieldInfo.TypeDesc.Kind = tyDynArray then
    EmitDynIndexCheck('x1', 'x0');
  EmitIntLiteral('x2', ESz);
  Self.Emit(#9'mul x0, x0, x2');
  Self.Emit(#9'add x0, x0, x1');
end;

procedure TArm64Backend.EmitElemLoad(AElem: TTypeDesc);
begin
  EmitElemLoadFrom('x0', AElem);
end;

procedure TArm64Backend.EmitElemLoadFrom(const ABase: string; AElem: TTypeDesc);
begin
  { load the element at [ABase] into x0, width by element kind }
  if AElem = nil then
    InternalError('element load with no element type', nil);
  { a jumbo set's VALUE is its bitmap's ADDRESS (every jumbo consumer --
    assignment, operators, membership, arguments -- takes it so), and x0
    already holds that address: there is nothing to load.  Loading it as a
    scalar was 'array element of this width' for every jumbo FIELD and
    ELEMENT read }
  if IsJumboSetType(AElem) then
  begin
    if ABase <> 'x0' then
      Self.Emit(#9'mov x0, ' + ABase);
    Exit;
  end;
  case AElem.RawSize() of
    1:
    begin
      Self.Emit(#9'ldrb w0, ['+ABase+']');
      { no ldrsb in the internal assembler either: sign-extend an Int8 with
        the shift pair (a Byte, Boolean or 1-byte set stays zero-extended) }
      if AElem.Kind = tyInt8 then
      begin
        Self.Emit(#9'lsl x0, x0, #56');
        Self.Emit(#9'asr x0, x0, #56');
      end;
    end;
    2:
    begin
      Self.Emit(#9'ldrh w0, ['+ABase+']');
      { no ldrsh in the internal assembler: sign-extend a SmallInt with the
        shift pair, as EmitNormaliseNarrowSlot does (a Word or a 2-byte set
        bitmask stays zero-extended) }
      if AElem.Kind = tySmallInt then
      begin
        Self.Emit(#9'lsl x0, x0, #48');
        Self.Emit(#9'asr x0, x0, #48');
      end;
    end;
    4:
      if (AElem.Kind = tyUInt32) or (AElem.Kind = tySet) then
        { unsigned / bitmask: zero-extend (a sign-extended set with bit 31
          set would compare unequal to the same set built in a register) }
        Self.Emit(#9'ldr w0, ['+ABase+']')
      else if AElem.Kind = tySingle then
        Self.Emit(#9'ldr w0, ['+ABase+']')
      else
        Self.Emit(#9'ldrsw x0, ['+ABase+']');
    8: Self.Emit(#9'ldr x0, ['+ABase+']');
    16:
      if (AElem.Kind = tyInterface) or IsMethodPtrType(AElem) then
        { an interface value in a scalar context (I <> nil, Assigned) is its
          obj half; the itab rides along in x1 for a pair consumer.  A method
          pointer / closure likewise: its Code half (Assigned(O.Handler)),
          Data / Env in x1 }
        Self.Emit(#9'ldp x0, x1, ['+ABase+']')
      else
        InternalError(Format('scalar load of a %d-byte %s (an aggregate is '
          + 'used by address)', [AElem.RawSize(), AElem.Name]), nil);
  else
    InternalError(Format('scalar load of a %d-byte %s (an aggregate is '
      + 'used by address)', [AElem.RawSize(), AElem.Name]), nil);
  end;
end;

procedure TArm64Backend.EmitDynArrayLengthOf(AArg: TASTExpr);
var
  Owned: Boolean;
begin
  Owned := ArcExprOwnsRef(AArg);
  Self.EmitExprToX0(AArg);
  if Owned then
    EmitPushX0();                    { the array, released below }
  EmitCallSym('_DynArrayLength');
  if Owned then
  begin
    Self.Emit(#9'ldr x1, [sp]');
    Self.Emit(#9'str x0, [sp]');     { the length }
    Self.Emit(#9'mov x0, x1');
    EmitCallSym('_DynArrayRelease');
    EmitPopTo('x0');
  end;
end;

function TArm64Backend.NeedsResultBuffer(AType: TTypeDesc): Boolean;
begin
  Result := IsAggregateReturn(AType) or IsInlineBytesAgg(AType);
end;

function TArm64Backend.IsInlineBytesAgg(AType: TTypeDesc): Boolean;
begin
  { a jumbo set or a static array, managed elements included: passed and
    returned as inline bytes by address.  The ARC walks of a managed array
    (retain on entry / copy, release on exit / overwrite) sit at the copy
    points -- see AggHasManaged. }
  Result := IsJumboSetType(AType) or
    ((AType <> nil) and (AType.Kind = tyStaticArray));
end;

procedure TArm64Backend.EmitInlineBytesAddr(AExpr: TASTExpr);
begin
  if (AExpr.ResolvedType <> nil) and
     (AExpr.ResolvedType.Kind = tyStaticArray) then
    EmitArrayStorageAddr(AExpr)
  else
    Self.EmitExprToX0(AExpr);
end;

function TArm64Backend.AggHasManaged(AType: TTypeDesc): Boolean;
begin
  { Delegates to the shared ARC content walk (records: any managed field
    INCLUDING static-array-of-managed fields since BUG-017; static arrays:
    managed content at any nesting depth).  The previous local version used
    RecretManagedClean, which at the time ignored static-array fields — that
    would let the retain-side walks (record copy / param entry) retain
    elements this gate then never released.  (RecretManagedClean has since
    grown a tyStaticArray arm delegating to this same walk —
    BUG-20260721-recretclean-static-array-of-managed — so the two now agree;
    the delegation here is kept for the direct any-type entry point.) }
  Result := ArcTypeHasManagedContent(AType) and
            (AType.Kind in [tyRecord, tyStaticArray]);
end;

function TArm64Backend.RecReturnShape(ARec: TRecordTypeDesc): Int;
var
  I, NDoubles: Int;
  F: TFieldInfo;
  AllDouble, AllSingle: Boolean;
begin
  { HFA check first: up to four Double fields return in d0..d(N-1), up to
    four Single fields in s0..s(N-1) -- AAPCS64's homogeneous float aggregate
    rule.  An all-Single record used to fall through to the x0:x1 memory
    image, which (besides breaking C interop) stored 16 bytes into a record
    as small as 4. }
  AllDouble := ARec.Fields.Count > 0;
  AllSingle := ARec.Fields.Count > 0;
  NDoubles := 0;
  for I := 0 to ARec.Fields.Count - 1 do
  begin
    F := TFieldInfo(ARec.Fields.Items[I]);
    if (F.TypeDesc = nil) or (F.TypeDesc.Kind <> tyDouble) then
      AllDouble := False;
    if (F.TypeDesc = nil) or (F.TypeDesc.Kind <> tySingle) then
      AllSingle := False;
    NDoubles := NDoubles + 1;
  end;
  if AllDouble and (NDoubles <= 4) then
  begin
    Result := 100 + NDoubles;
    Exit;
  end;
  if AllSingle and (NDoubles <= 4) then
  begin
    Result := 200 + NDoubles;
    Exit;
  end;
  { any other int/float record of at most 16 bytes is a MEMORY IMAGE in
    x0 / x0:x1 -- AAPCS64 has no per-eightbyte class split.  The System V
    classifier below returns sret for the mixes it cannot place in its
    registers (an 8-byte int+float record, a 16-byte one whose two halves
    are both mixed), which on arm64 sent a C callee a pointer where it read
    the record's bytes }
  if RecretManagedClean(ARec) and RecretAllIntOrFloatLeaves(ARec) and
     (ARec.Fields.Count > 0) and (ARec.TotalSize() <= 16) then
  begin
    if ARec.TotalSize() <= 8 then
      Result := 1
    else
      Result := 2;
    Exit;
  end;
  case Self.ClassifyRecordReturn(ARec) of
    rcSret: Result := 0;
    rcInt1: Result := 1;
  else
    { rcInt2 / rcIntSSE / rcSSEInt / rcSSE2: any non-HFA composite of at
      most 16 bytes returns as a MEMORY IMAGE in x0:x1 on AAPCS64 (no
      per-eightbyte class split like System V). }
    Result := 2;
  end;
end;

{ Store a register-returned record (shape 1, 2 or an HFA, see HfaCount) into
  the ASize-byte buffer at [x9].  Width-exact: a record of fewer than 8 or 16
  bytes gets exactly ASize bytes, never the whole register pair.  Storing
  x0:x1 wholesale wrote past the end of a small record -- harmless only while
  alignment padding happened to follow it.  x10 is the scratch; x0/x1 and the
  fp lanes are left intact. }
procedure TArm64Backend.EmitRecRegsStore(AShape, ASize: Int);

  procedure StorePart(const AReg: string; AOff, ANum: Int);
  begin
    if ANum >= 8 then
    begin
      if AOff = 0 then
        Self.Emit(Format(#9'str %s, [x9]', [AReg]))
      else
        Self.Emit(Format(#9'str %s, [x9, #%d]', [AReg, AOff]));
      Exit;
    end;
    Self.Emit(Format(#9'mov x10, %s', [AReg]));
    if ANum >= 4 then
    begin
      Self.Emit(Format(#9'str w10, [x9, #%d]', [AOff]));
      Self.Emit(#9'lsr x10, x10, #32');
      AOff := AOff + 4;
      ANum := ANum - 4;
    end;
    if ANum >= 2 then
    begin
      Self.Emit(Format(#9'strh w10, [x9, #%d]', [AOff]));
      Self.Emit(#9'lsr x10, x10, #16');
      AOff := AOff + 2;
      ANum := ANum - 2;
    end;
    if ANum >= 1 then
      Self.Emit(Format(#9'strb w10, [x9, #%d]', [AOff]));
  end;

var
  K: Int;
begin
  if AShape >= 100 then
  begin
    for K := 0 to HfaCount(AShape) - 1 do
      Self.Emit(Format(#9'str %s, [x9, #%d]',
        [HfaReg(AShape, K), K * HfaStride(AShape)]));
    Exit;
  end;
  if ASize > 8 then
  begin
    StorePart('x0', 0, 8);
    StorePart('x1', 8, ASize - 8);
  end
  else
    StorePart('x0', 0, ASize);
end;

{ x0 := lane AIdx of the HFA record at [x9], as the caller's argument walk
  pushes it.  A register-bound lane travels as its DOUBLE bit pattern (the pop
  walk rebuilds d(N) and, for an 's' entry, narrows it); a spilled lane is
  the raw value in an 8-byte slot, a Single in the low half. }
procedure TArm64Backend.EmitHfaLaneToX0(AShape, AIdx: Int; ASpill: Boolean);
begin
  if HfaStride(AShape) = 8 then
    Self.Emit(Format(#9'ldr x0, [x9, #%d]', [AIdx * 8]))
  else if ASpill then
    Self.Emit(Format(#9'ldr w0, [x9, #%d]', [AIdx * 4]))
  else
  begin
    Self.Emit(Format(#9'ldr s0, [x9, #%d]', [AIdx * 4]));
    Self.Emit(#9'fcvt d0, s0');
    Self.Emit(#9'fmov x0, d0');
  end;
end;

procedure TArm64Backend.RegisterForSlots(AStmt: TASTStmt);
var
  I: Int;
begin
  if AStmt = nil then Exit;
  if AStmt is TCompoundStmt then
  begin
    for I := 0 to TCompoundStmt(AStmt).Stmts.Count - 1 do
      RegisterForSlots(TASTStmt(TCompoundStmt(AStmt).Stmts.Items[I]));
    Exit;
  end;
  if AStmt is TForStmt then
  begin
    if not FForCountOnly then
      AddLocal('__for_end.n' + IntToStr(FForN), 8);
    FForN := FForN + 1;
    RegisterForSlots(TForStmt(AStmt).Body);
    Exit;
  end;
  if AStmt is TIfStmt then
  begin
    RegisterForSlots(TIfStmt(AStmt).ThenStmt);
    RegisterForSlots(TIfStmt(AStmt).ElseStmt);
    Exit;
  end;
  if AStmt is TWhileStmt then
  begin
    RegisterForSlots(TWhileStmt(AStmt).Body);
    Exit;
  end;
  if AStmt is TRepeatStmt then
  begin
    for I := 0 to TRepeatStmt(AStmt).Body.Stmts.Count - 1 do
      RegisterForSlots(TASTStmt(TRepeatStmt(AStmt).Body.Stmts.Items[I]));
    Exit;
  end;
  if AStmt is TCaseStmt then
  begin
    for I := 0 to TCaseStmt(AStmt).Branches.Count - 1 do
      RegisterForSlots(TCaseBranch(TCaseStmt(AStmt).Branches.Items[I]).Stmt);
    RegisterForSlots(TCaseStmt(AStmt).ElseStmt);
    Exit;
  end;
  if AStmt is TForInStmt then
  begin
    RegisterForSlots(TForInStmt(AStmt).WalkBody());
    Exit;
  end;
  { try bodies can hold for statements too — skipping them here would
    pair registration and emission on DIFFERENT walk orders and make two
    loops share one hidden end slot (silent wrong code, not a NotYet) }
  if AStmt is TTryFinallyStmt then
  begin
    RegisterForSlots(TTryFinallyStmt(AStmt).TryBody);
    RegisterForSlots(TTryFinallyStmt(AStmt).FinallyBody);
    Exit;
  end;
  if AStmt is TTryExceptStmt then
  begin
    RegisterForSlots(TTryExceptStmt(AStmt).TryBody);
    for I := 0 to TTryExceptStmt(AStmt).Handlers.Count - 1 do
      RegisterForSlots(TExceptHandlerClause(
        TTryExceptStmt(AStmt).Handlers.Items[I]).Body);
    RegisterForSlots(TTryExceptStmt(AStmt).ElseBody);
    RegisterForSlots(TTryExceptStmt(AStmt).ExceptBody);
  end;
end;

function TArm64Backend.CountForSlots(AStmt: TASTStmt): Int;
var
  SavedN: Int;
  SavedOnly: Boolean;
begin
  SavedN := FForN;
  SavedOnly := FForCountOnly;
  FForN := 0;
  FForCountOnly := True;
  RegisterForSlots(AStmt);
  Result := FForN;
  FForN := SavedN;
  FForCountOnly := SavedOnly;
end;

procedure TArm64Backend.RegisterFrameSlots(ADecl: TMethodDecl; ABody: TBlock);
var
  I, J: Int;
  VD: TVarDecl;
  Par: TMethodParam;
begin
  FFrame.Clear();
  FFrameSize := 0;
  FStrLocals.Clear();
  FRecLocals.Clear();
  FByValRecParams.Clear();
  FCapVarParams.Clear();
  FFrameVarParams.Clear();
  FObjLocals.Clear();
  FWeakLocals.Clear();
  FIntfLocals.Clear();
  FDynLocals.Clear();
  FRefLocals.Clear();
  if ADecl <> nil then
  begin
    { Captured outer-scope vars (leg 17): each gets a pointer-size '_cap.<Name>'
      slot holding &<Name>, filled from a hidden leading register param in the
      prologue.  A nested routine that captured the enclosing METHOD's Self also
      gets a REAL 'Self' slot (BUG-008 parity), filled by loading through
      _cap.Self, so every hardcoded implicit-Self path works unchanged.
      Mirrors x86-64 BuildFrame (:5502-5516). }
    if (ADecl.CapturedVars <> nil) and (ADecl.CapturedVars.Count > 0) then
    begin
      for I := 0 to ADecl.CapturedVars.Count - 1 do
      begin
        AddLocal('_cap.' + ADecl.CapturedVars.Strings[I], 8);
        if (ADecl.CapturedParam(ADecl.CapturedVars.Strings[I]) <> nil) and
           ADecl.CapturedParam(ADecl.CapturedVars.Strings[I]).IsVarParam then
          FCapVarParams.Add(ADecl.CapturedVars.Strings[I]);
      end;
      if (ADecl.OwnerTypeName = '') and
         (ADecl.CapturedVars.IndexOf('Self') >= 0) then
        AddLocal('Self', 8);
      { a captured OPEN-ARRAY parameter gets real (data, high) slots, filled
        through its two '_cap.' pointers in the prologue -- the pair never
        changes, so every open-array path reads it as in the owner }
      for I := 0 to ADecl.CapturedVars.Count - 1 do
        if ADecl.CapturesOpenArray(ADecl.CapturedVars.Strings[I]) then
        begin
          AddLocal(ADecl.CapturedVars.Strings[I], 8);
          AddLocal(ADecl.CapturedVars.Strings[I] + '.high', 8);
        end;
    end;
    if (ADecl.OwnerTypeName <> '') and not ADecl.IsStatic then
      AddLocal('Self', 8);
    { Anonymous-method capture (Phase 2/3): the env base slot plus one
      '_cap.<Name>' pointer slot per name promoted into the env record --
      EmitEnvPrologue fills them.  The promoted locals keep their ordinary,
      now dead, slots (zero-init and the scope-exit release see nil there);
      every real access redirects through IsCaptured.  A thunk lifted from a
      method gets a REAL Self slot, filled from the env.  Mirrors x86-64. }
    if ADecl.EnvCaptured <> nil then
    begin
      AddLocal('__envp.', 8);
      for I := 0 to ADecl.EnvCaptured.Count - 1 do
        if not IsLocal('_cap.' + ADecl.EnvCaptured.Strings[I]) then
          AddLocal('_cap.' + ADecl.EnvCaptured.Strings[I], 8);
      if ADecl.IsAnonThunk and (ADecl.EnvCaptured.IndexOf('Self') >= 0) and
         not IsLocal('Self') then
        AddLocal('Self', 8);
    end;
    { Block-scoped captures (Phase 4): one tracking slot per block env (the
      env of the block's CURRENT execution) and a '_cap.' pointer slot per
      captured block var, refilled each time the block's env is allocated
      (EmitVarDeclStmt).  Mirrors x86-64. }
    if ADecl.BlockEnvTypes <> nil then
      for I := 0 to ADecl.BlockEnvTypes.Count - 1 do
        if not IsLocal('__envp.b' + IntToStr(I)) then
          AddLocal('__envp.b' + IntToStr(I), 8);
    if ADecl.BlockEnvCaptured <> nil then
      for I := 0 to ADecl.BlockEnvCaptured.Count - 1 do
        if not IsLocal('_cap.' + ADecl.BlockEnvCaptured.Strings[I]) then
          AddLocal('_cap.' + ADecl.BlockEnvCaptured.Strings[I], 8);
    for I := 0 to ADecl.Params.Count - 1 do
    begin
      Par := TMethodParam(ADecl.Params.Items[I]);
      if Par.IsOpenArray then
      begin
        { open array (incl. 'array of const' = open array of TVarRec): the
          (data ptr, high index) pair is two 8-byte slots.  Elements are read
          through the pointer; the callee BORROWS the caller's storage (x86
          parity — no copy, no ARC on the slots).  TVarRec elements have a
          16-byte stride, which the subscript path derives from the record
          type, so no const-specific param setup is needed. }
        AddLocal(Par.ParamName, 8);
        AddLocal(Par.ParamName + '.high', 8);
        Continue;
      end;
      if Par.IsVarParam then
      begin
        { var/out param: the 8-byte slot holds the caller's ADDRESS.
          Record pointees are supported FIELD-WISE (assign/read deref the
          slot); whole-record stores into one stay NotYet.  A var CLASS
          pointee aliases the caller's class variable — reads deref twice
          (slot -> caller var -> instance), stores run ARC through the
          slot (release old, store new). }
        if not (IsIntFam(Par.ResolvedType) or
                ((Par.ResolvedType <> nil) and
                 (Par.ResolvedType.Kind in [tyDouble, tySingle, tyString,
                                            tyRecord, tyClass, tyDynArray,
                                            tyProcedural,
                                            tyPointer, tyPChar,
                                            tyMetaClass, tyInterface,
                                            tyStaticArray, tySet]))) then
          InternalError('var parameter ''' + Par.ParamName + ''' of a ' +
            'type that cannot be declared', ADecl);
        AddLocal(Par.ParamName, 8);
        FFrameVarParams.Add(Par.ParamName);
        Continue;
      end;
      if (Par.ResolvedType <> nil) and
         (Par.ResolvedType.Kind = tyInterface) then
      begin
        { fat pointer: two int-class registers (obj, itab).  A BY-VALUE
          interface param is the callee's co-owning copy — retained in the
          prologue, obj half released at exit; const params borrow. }
        AddIntfLocal(Par.ParamName);
        if not Par.IsConstParam then
          FIntfLocals.Add(Par.ParamName);
        Continue;
      end;
      if (Par.ResolvedType <> nil) and (Par.ResolvedType.Kind = tyRecord) then
      begin
        AddLocal(Par.ParamName, Par.ResolvedType.RawSize());
        { the callee's copy co-owns its managed fields (retained in prologue
          pass 3, released at exit) -- except a const param, which borrows,
          as for an interface param above }
        if not Par.IsConstParam then
          FRecLocals.AddObject(Par.ParamName, Par.ResolvedType);
        { A true var/out param already Continue'd above, so every record param
          reaching here is BY VALUE — record that explicitly.  The semantic pass
          marks them all IsVarParam=True, and only a shape-0 param gets the
          '__pptr.' slot, so this list is what tells a field read/write that the
          slot holds the value inline rather than the caller's address. }
        FByValRecParams.Add(Par.ParamName);
        if RecReturnShape(TRecordTypeDesc(Par.ResolvedType)) = 0 then
          { >16B records arrive as a pointer; park it until the
            prologue memcpy pass copies the bytes into our own slot }
          AddLocal('__pptr.' + Par.ParamName, 8);
      end
      else if IsMethodPtrType(Par.ResolvedType) then
      begin
        { closure / method-pointer param: a 16-byte fat value (Code, Env/Self).
          It arrives as a POINTER to the caller's fat value in ONE integer
          register (the jumbo-set / record-by-pointer convention); the prologue
          memcpy pass copies the 16 bytes into our own slot via the '__pptr.'
          companion.  BORROW — a by-value closure param does not retain the env
          (matches x86-64/QBE), so it is NOT registered in FRefLocals. }
        AddLocal(Par.ParamName, 16);
        AddLocal('__pptr.' + Par.ParamName, 8);
      end
      else if IsInlineBytesAgg(Par.ResolvedType) then
      begin
        { by-value JUMBO set (or unmanaged static array) param: inline bytes,
          passed by pointer like a
          closure (the caller snapshots it) and copied into our own slot by
          the prologue's pass 2, so writes in the callee stay local }
        AddLocal(Par.ParamName, Par.ResolvedType.RawSize());
        AddLocal('__pptr.' + Par.ParamName, 8);
        { a managed static array: the callee's copy co-owns its elements
          (retained in prologue pass 3, released at exit); a const param
          borrows them, as a const record param does }
        if (not Par.IsConstParam) and AggHasManaged(Par.ResolvedType) then
          FRecLocals.AddObject(Par.ParamName, Par.ResolvedType);
      end
      else
      begin
        { a by-value CLASS param is one pointer; the callee holds its own
          reference to it (retained in the prologue, released at exit -- the
          caller keeps its own).  A PLAIN procedural param is one code
          pointer. }
        { A small set is a one-register bitmask and arrives like an integer;
          a JUMBO set has its own byte-array ABI and stays a hole — the same
          split the local-var and call-argument gates make. }
        if not (IsIntFam(Par.ResolvedType) or
                ((Par.ResolvedType <> nil) and
                 (Par.ResolvedType.Kind in [tyDouble, tySingle, tyString,
                                            tyClass, tyProcedural,
                                            tyPointer, tyPChar, tyDynArray,
                                            tyMetaClass]))
                or ((Par.ResolvedType <> nil) and
                    (Par.ResolvedType.Kind = tySet) and
                    not TSetTypeDesc(Par.ResolvedType).IsJumbo())) then
          InternalError('parameter ''' + Par.ParamName + ''' of a type ' +
            'that cannot be declared', ADecl);
        AddLocal(Par.ParamName, 8);
        { a BY-VALUE string param is the callee's own copy: retained in the
          prologue, released with the string locals at scope exit.  A const
          string param is a borrow — no retain, no release. }
        if (Par.ResolvedType <> nil) and (Par.ResolvedType.Kind = tyString)
           and not Par.IsConstParam then
          FStrLocals.Add(Par.ParamName);
        { a BY-VALUE dyn-array param is likewise the callee's own co-owning
          reference (both are 8-byte ref-counted pointers): retain it in the
          prologue and release it with the dyn-array locals at scope exit.  A
          const dyn-array param borrows — no ARC.  (x86-64/QBE currently omit
          this retain for by-value dyn-array params — a latent under-retain gap
          logged separately; arm64 does it correctly.) }
        if (Par.ResolvedType <> nil) and (Par.ResolvedType.Kind = tyDynArray)
           and not Par.IsConstParam then
          FDynLocals.Add(Par.ParamName);
        { a BY-VALUE class param is the callee's own reference too (retained
          in the prologue -- see the retain loop for why) }
        if (Par.ResolvedType <> nil) and (Par.ResolvedType.Kind = tyClass)
           and not Par.IsConstParam then
          FObjLocals.Add(Par.ParamName);
      end;
    end;
    if ADecl.ResolvedReturnType <> nil then
    begin
      if ADecl.ResolvedReturnType.Kind = tyRecord then
      begin
        { the field refs a record Result holds TRANSFER to the caller —
          Result deliberately stays out of the FRecLocals release walk }
        AddLocal('Result', ADecl.ResolvedReturnType.RawSize());
        if RecReturnShape(TRecordTypeDesc(ADecl.ResolvedReturnType)) = 0 then
          AddLocal('__sret.', 8);   { the incoming x8 destination pointer }
      end
      else if IsMethodPtrType(ADecl.ResolvedReturnType) then
      begin
        { closure / method-pointer result: a 16-byte (Code, Env) Result,
          copied to the caller's x8 buffer at return.  Result stays out of
          the ref-local release walk: its Env reference TRANSFERS to the
          caller, exactly as an interface result's obj half does. }
        AddLocal('Result', 16);
        AddLocal('__sret.', 8);
      end
      else if ADecl.ResolvedReturnType.Kind = tyInterface then
      begin
        { fat-pointer result: written to the caller's 16-byte x8 buffer
          at return; the +1 on the obj half transfers to the caller }
        AddIntfLocal('Result');
        AddLocal('__sret.', 8);
      end
      else if IsInlineBytesAgg(ADecl.ResolvedReturnType) then
      begin
        { a jumbo-set (or unmanaged static-array) result: inline bytes in
          Result, copied to the caller's x8 buffer at return (the large-record
          sret convention) }
        AddLocal('Result', ADecl.ResolvedReturnType.RawSize());
        AddLocal('__sret.', 8);
      end
      else if not (IsIntFam(ADecl.ResolvedReturnType) or
                   (ADecl.ResolvedReturnType.Kind in [tyDouble, tySingle]) or
                   (ADecl.ResolvedReturnType.Kind in [tyString, tyClass,
                                                      tyPointer, tyPChar,
                                                      tyDynArray,
                                                      tyMetaClass]) or
                   { a small set is a one-register bitmask, returned in x0
                     like an integer (the zero-initialised 8-byte Result
                     slot keeps the bytes above its width clear) }
                   IsSmallSetType(ADecl.ResolvedReturnType) or
                   { a plain procedure pointer is one code word }
                   IsPlainProcType(ADecl.ResolvedReturnType)) then
        InternalError('function result of a type that cannot be declared', ADecl)
      else
        { a string/class/dyn-array Result is a plain 8-byte pointer slot.
          It is deliberately NOT in FStrLocals/FObjLocals/FDynLocals: the +1
          it holds transfers to the caller at return (ArcExprOwnsRef treats
          call results as owned), so the scope-exit release must skip it.
          Nil-inited (5977) and returned via the generic x0 load (6085). }
        AddLocal('Result', 8);
    end;
  end;
  for I := 0 to ABody.Decls.Count - 1 do
  begin
    VD := TVarDecl(ABody.Decls.Items[I]);
    if not (IsIntFam(VD.ResolvedType) or
            ((VD.ResolvedType <> nil) and
             (VD.ResolvedType.Kind in [tyDouble, tySingle, tyString,
                                       tyRecord, tyClass, tyInterface,
                                       tyMetaClass, tyStaticArray,
                                       tyDynArray, tySet, tyPointer,
                                       tyPChar, tyProcedural]))) then
      InternalError('local variable of a type that cannot be declared', VD);
    { A JUMBO set (> 64 members) is an inline byte-array bitmap, so its slot is
      sized from RawSize() -- see the jumbo arm below; it does NOT fall out of
      the generic 8-byte default.  The operations on it go through the _Set*
      RTL helpers. }
    for J := 0 to VD.Names.Count - 1 do
    begin
      if VD.ResolvedType.Kind in [tyRecord, tyStaticArray] then
      begin
        { managed fields/elements are fine: zero-init nils them, the
          base-class ARC walks handle the scope-exit release }
        AddLocal(VD.Names.Strings[J], VD.ResolvedType.RawSize());
        FRecLocals.AddObject(VD.Names.Strings[J], VD.ResolvedType);
      end
      else if IsMethodPtrType(VD.ResolvedType) then
        { closure / method-pointer local: a 16-byte fat value (Code, Env). }
        AddLocal(VD.Names.Strings[J], 16)
      else if VD.ResolvedType.Kind = tyInterface then
        AddIntfLocal(VD.Names.Strings[J])
      else if (VD.ResolvedType is TSetTypeDesc) and
              TSetTypeDesc(VD.ResolvedType).IsJumbo() then
        { a JUMBO set local holds its whole bitmap.  It used to fall to the
          8-byte default, so a 16-byte bitmap copied into the slot at x29-8
          overwrote the saved frame pointer }
        AddLocal(VD.Names.Strings[J], VD.ResolvedType.RawSize())
      else
        AddLocal(VD.Names.Strings[J], 8);
      if VD.ResolvedType.Kind = tyString then
        FStrLocals.Add(VD.Names.Strings[J]);
      { a 'reference to' closure local co-owns its Env — release it at scope
        exit (arkRefEnv); a method-pointer's Data half is a borrowed receiver. }
      if (VD.ResolvedType.Kind = tyProcedural) and
         TProceduralTypeDesc(VD.ResolvedType).IsReference then
        FRefLocals.Add(VD.Names.Strings[J]);
      if (VD.ResolvedType.Kind = tyClass) and not VD.IsWeak and not VD.IsUnretained then
        FObjLocals.Add(VD.Names.Strings[J]);
      if VD.ResolvedType.Kind = tyDynArray then
        FDynLocals.Add(VD.Names.Strings[J]);
      if VD.ResolvedType.Kind = tyInterface then
      begin
        { fat pointer: split obj/itab slots; the obj half co-owns the
          backing instance (weak slots hold no ref — not released) }
        if not (VD.IsWeak or VD.IsUnretained) then
          FIntfLocals.Add(VD.Names.Strings[J]);
      end;
      { a weak slot holds no reference to its object but one to a weak box:
        it must be deregistered before the frame dies, or freeing the target
        later nils a dead stack slot }
      if VD.IsWeak and (VD.ResolvedType.Kind in [tyClass, tyInterface]) then
        FWeakLocals.Add(VD.Names.Strings[J]);
    end;
  end;
  { 16-byte scratch for interface-returning calls (sret target).  Always
    reserved — cheap, and avoids a body pre-scan. }
  AddLocal('__iret.', 16);
  ReservePendRelSlots();   { BUG-048: statement-scoped deferred class releases }
  for I := 0 to ABody.Stmts.Count - 1 do
    RegisterForSlots(TASTStmt(ABody.Stmts.Items[I]));
end;

procedure TArm64Backend.EmitGenericFuncInstances(AInstances: TObjectList);
var
  I: Int;
  GFI: TGenericFuncInstance;
begin
  for I := 0 to AInstances.Count - 1 do
  begin
    GFI := TGenericFuncInstance(AInstances.Items[I]);
    if not ClaimGenericFuncEmit(GFI.MethodDecl) then Continue;
    FLeakSiteUnit := GFI.DefUnitName;
    EmitFunctionDef(GFI.MethodDecl, True);
  end;
  FLeakSiteUnit := '';
end;

{ The managed values this routine's frame owns, in epilogue release order:
  block environments, the closure environment (a thunk borrows its own),
  then the string, class, [Weak], interface, dynamic-array, closure and
  record locals RegisterFrameSlots collected (by-value managed parameters
  among them).  The epilogue releases exactly this list. }
function TArm64Backend.FrameSlotInventory(ADecl: TMethodDecl): TList<TUnwSlot>;
var
  I: Int;
  S: TUnwSlot;
begin
  Result := TList<TUnwSlot>.Create();
  { each block env's frame reference (the last execution's env lives on only
    if an escaped closure holds it) }
  if ADecl.BlockEnvTypes <> nil then
    for I := 0 to ADecl.BlockEnvTypes.Count - 1 do
      Result.Add(TUnwSlot.Create('__envp.b' + IntToStr(I), uskClass));
  { the enclosing frame's strong reference to the closure env; the env lives
    on iff an escaped closure still holds it.  A thunk BORROWS its env from
    the fat value it was called through. }
  if (ADecl.EnvCaptured <> nil) and not ADecl.IsAnonThunk then
    Result.Add(TUnwSlot.Create('__envp.', uskClass));
  { a [Weak Self] thunk holds the receiver it loaded for the call }
  if ThunkHoldsWeakSelf(ADecl) then
    Result.Add(TUnwSlot.Create('Self', uskClass));
  for I := 0 to FStrLocals.Count - 1 do
    Result.Add(TUnwSlot.Create(FStrLocals.Strings[I], uskStr));
  { borrowed Self is NOT in FObjLocals }
  for I := 0 to FObjLocals.Count - 1 do
    Result.Add(TUnwSlot.Create(FObjLocals.Strings[I], uskClass));
  for I := 0 to FWeakLocals.Count - 1 do
    Result.Add(TUnwSlot.Create(FWeakLocals.Strings[I], uskWeak));
  { the obj half of an interface local is its first word }
  for I := 0 to FIntfLocals.Count - 1 do
    Result.Add(TUnwSlot.Create(FIntfLocals.Strings[I], uskIntf));
  for I := 0 to FDynLocals.Count - 1 do
    Result.Add(TUnwSlot.Create(FDynLocals.Strings[I], uskDyn));
  for I := 0 to FRefLocals.Count - 1 do
    Result.Add(TUnwSlot.Create(FRefLocals.Strings[I], uskRefEnv));
  for I := 0 to FRecLocals.Count - 1 do
    if AggHasManaged(TTypeDesc(FRecLocals.Objects[I])) then
    begin
      S := TUnwSlot.Create(FRecLocals.Strings[I], uskAgg);
      S.AggType := TTypeDesc(FRecLocals.Objects[I]);
      Result.Add(S);
    end;
end;

{ The frame slots an exception unwinding past this routine releases: the
  epilogue's own list, at their x29 offsets.  Aggregates follow with their
  release hooks. }
procedure TArm64Backend.RecordUnwindSlots(ADecl: TMethodDecl;
  ASlots: TList<TUnwSlot>);
var
  I, Off: Int;
  S: TUnwSlot;
  K: TUnwSlotKind;
begin
  if FUnw = nil then Exit;
  for I := 0 to ASlots.Count - 1 do
  begin
    S := ASlots.Get(I);
    if not FFrame.TryGetValue(S.Name, Off) then Continue;
    if S.Kind = uskAgg then
      FUnw.AddSlot(-Off, UNW_AGG, 0, UnwAggHookPtr(S.AggType))
    else
      FUnw.AddSlot(-Off, UnwKindCode(S.Kind), 0, 0);
  end;
  { the routine's own Result: a frame slot on arm64 (the epilogue copies it
    out, through x8 where the ABI wants a buffer), the callee's until the
    routine returns }
  if FIsFunction and UnwResultKind(ADecl.ResolvedReturnType, K) and
     FFrame.TryGetValue('Result', Off) then
  begin
    if K = uskAgg then
      FUnw.AddSlot(-Off, UNW_AGG, 0, UnwAggHookPtr(ADecl.ResolvedReturnType))
    else
      FUnw.AddSlot(-Off, UnwKindCode(K), 0, 0);
  end;
end;

{ An owned call-argument temporary parked in '__strtrans.<AIdx>' (just
  stored): the frame owns it from here until its release after the call.
  Its kind is known at the release (UnwParkClose). }
procedure TArm64Backend.UnwParkOpen(AIdx: Int);
var
  Off, H: Int;
  Lbl: string;
begin
  if FUnw = nil then Exit;
  if not FFrame.TryGetValue(StrTransSlot(AIdx), Off) then Exit;
  H := FUnw.OpenRange(UNW_STR, -Off, 0, 0, False, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
  while FUnwTrans.Count <= AIdx do FUnwTrans.Add(-1);
  FUnwTrans.SetItem(AIdx, H);
end;

{ The park slot's value is about to be released (AShape: 'C' class, 'D'
  dynamic array, else string): the range ends before the release call, so
  a destructor that raises during it cannot make the walk release it again. }
procedure TArm64Backend.UnwParkClose(AIdx: Int; const AShape: string);
var
  H: Int;
  Lbl: string;
begin
  if (FUnw = nil) or (AIdx >= FUnwTrans.Count) then Exit;
  H := FUnwTrans.Get(AIdx);
  if H < 0 then Exit;
  if AShape = 'C' then FUnw.SetRangeKind(H, UNW_CLASS)
  else if AShape = 'D' then FUnw.SetRangeKind(H, UNW_DYN);
  FUnw.CloseRange(H, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
  FUnwTrans.SetItem(AIdx, -1);
end;

{ A deferred release just armed in '_pendrel.<AIdx>': the frame owns the
  base until the statement-end flush.  Its kind is known at the flush. }
procedure TArm64Backend.UnwPendOpen(AIdx: Int);
var
  Off, H: Int;
  Lbl: string;
begin
  if FUnw = nil then Exit;
  if not FFrame.TryGetValue(Format('_pendrel.n%d', [AIdx]), Off) then Exit;
  H := FUnw.OpenRange(0, -Off, 0, 0, False, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
  while FUnwPend.Count <= AIdx do FUnwPend.Add(-1);
  FUnwPend.SetItem(AIdx, H);
end;

{ The flush is about to release '_pendrel.<AIdx>': the range ends here, with
  the kind of its release (an aggregate scratch: the slot holds its address). }
procedure TArm64Backend.UnwPendClose(AIdx: Int);
var
  H, K: Int;
  Lbl: string;
begin
  if (FUnw = nil) or (AIdx >= FUnwPend.Count) then Exit;
  H := FUnwPend.Get(AIdx);
  if H < 0 then Exit;
  if FPendingRelTypes[AIdx] <> nil then
    FUnw.SetRangeShape(H, UNW_AGG, UNW_F_INDIRECT,
      UnwAggHookPtr(FPendingRelTypes[AIdx]))
  else
  begin
    K := UnwReleaseSymKind(FPendingRelSyms[AIdx]);
    FUnw.SetRangeShape(H, K, 0, 0);
  end;
  FUnw.CloseRange(H, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
  FUnwPend.SetItem(AIdx, -1);
end;

{ The pointer-table index of AType's unwind release hook, one per distinct
  aggregate type in the object (emitted by EmitUnwindBlock). }
function TArm64Backend.UnwAggHookPtr(AType: TTypeDesc): Int;
var
  I: Int;
begin
  for I := 0 to FUnwAggTypes.Count - 1 do
    if FUnwAggTypes.Get(I) = AType then
      Exit(FUnw.AddPtr(FUnwAggLbls.Strings[I]));
  FUnwAggTypes.Add(AType);
  FUnwAggLbls.Add(FUnw.NewLabel('agg'));
  Result := FUnw.AddPtr(FUnwAggLbls.Strings[FUnwAggLbls.Count - 1]);
end;

{ Scope-exit release of the frame's managed values (Exit statements land
  here too). }
procedure TArm64Backend.EmitFrameSlotReleases(ASlots: TList<TUnwSlot>);
var
  I: Int;
  S: TUnwSlot;
begin
  FAggCovered := FAggCovered + 1;        { the frame's slots cover them }
  for I := 0 to ASlots.Count - 1 do
  begin
    S := ASlots.Get(I);
    { each slot is cleared BEFORE its release: a destructor that raises
      here starts an unwind whose walk of this frame (its coverage runs to
      the end of these releases) releases the slots not yet released, and
      finds the ones already released nil }
    case S.Kind of
      uskStr:
      begin
        EmitLoadSlot('x0', S.Name);
        EmitStoreSlot('xzr', S.Name);
        EmitCallSym('_StringRelease');
      end;
      uskClass, uskIntf:
      begin
        EmitLoadSlot('x0', S.Name);
        EmitStoreSlot('xzr', S.Name);
        EmitCallSym('_ClassRelease');
      end;
      uskWeak:
      begin
        { drop the slot's weak reference }
        EmitSlotAddr('x0', S.Name);
        EmitCallSym('_WeakClear');
      end;
      uskDyn:
      begin
        EmitLoadSlot('x0', S.Name);
        EmitStoreSlot('xzr', S.Name);
        EmitCallSym('_DynArrayRelease');
      end;
      uskRefEnv:
      begin
        { the Env pointer at +8; nil-safe, so a capture-free closure is a no-op }
        EmitSlotAddr('x1', S.Name);
        Self.Emit(#9'ldr x0, [x1, #8]');
        Self.Emit(#9'str xzr, [x1, #8]');
        EmitCallSym('_ClassRelease');
      end;
      uskAgg:
      begin
        { the field walk needs a callee-saved base register across its
          release calls }
        Self.Emit(#9'str x19, [sp, #-16]!');
        EmitSlotAddr('x19', S.Name);
        Self.EmitManagedReleaseAt(S.AggType, 'x19', True);
        Self.Emit(#9'ldr x19, [sp], #16');
      end;
    end;
  end;
  FAggCovered := FAggCovered - 1;
end;

{ Emit the routines declared inside ADecl, as sibling top-level symbols
  mangled OuterName_InnerName.  They come before ADecl's own code and frame
  state, and once: ADecl itself may be emitted two or three times
  (EmitFunctionDef), and nested routines emitted with it took a time that
  doubled with each level.  The recursion handles deeper nesting. }
procedure TArm64Backend.EmitNestedRoutines(ADecl: TMethodDecl;
  AWeakBind: Boolean);
var
  I: Int;
  OuterPacked, ChildPacked, SavedParent: TStringList;
  SavedOuterDecl: TMethodDecl;
begin
  if ADecl.NoStackFrame then
    Exit;
  if (ADecl.OwningUnit <> '') and IsRtlUnit(ADecl.OwningUnit) and
     (RoutineSym(ADecl, ADecl.Name) <> DarwinSym('main')) then
    AWeakBind := True;
  OuterPacked := TStringList.Create();
  if (FParentPacked <> nil) and (ADecl.CapturedVars <> nil) then
    for I := 0 to ADecl.CapturedVars.Count - 1 do
      if FParentPacked.IndexOf(ADecl.CapturedVars[I]) >= 0 then
        OuterPacked.Add(ADecl.CapturedVars[I]);
  if ADecl.Body <> nil then
  begin
    ChildPacked := TStringList.Create();
    ChildPacked.AddStrings(OuterPacked);
    if ADecl.EnvCaptured <> nil then
      ChildPacked.AddStrings(ADecl.EnvCaptured);
    if ADecl.BlockEnvCaptured <> nil then
      ChildPacked.AddStrings(ADecl.BlockEnvCaptured);
    SavedParent := FParentPacked;
    FParentPacked := ChildPacked;
    SavedOuterDecl := FDbgOuterDecl;
    FDbgOuterDecl := ADecl;
    for I := 0 to ADecl.Body.ProcDecls.Count - 1 do
    begin
      if TMethodDecl(ADecl.Body.ProcDecls.Items[I]).Body = nil then
        Continue;
      { Prefix the nested name with the outer routine's RESOLVED symbol, not
        its bare name (BUG-20260720-method-nested-proc-mangle): a method
        TFoo.DoIt has ResolvedEmitName 'TFoo_DoIt', so its nested Inner becomes
        'TFoo_DoIt_Inner' — distinct from TBar.DoIt's Inner — and a multi-level
        chain composes to 'L1_L2_L3' because the parent's ResolvedEmitName is
        already set when its children are derived.  Un-mangled name-space; the
        platform prefix is applied downstream at label emission. }
      if ADecl.ResolvedEmitName <> '' then
        TMethodDecl(ADecl.Body.ProcDecls.Items[I]).ResolvedEmitName :=
          NestedEmitName(ADecl.ResolvedEmitName,
            TMethodDecl(ADecl.Body.ProcDecls.Items[I]))
      else
        TMethodDecl(ADecl.Body.ProcDecls.Items[I]).ResolvedEmitName :=
          NestedEmitName(ADecl.Name,
            TMethodDecl(ADecl.Body.ProcDecls.Items[I]));
      Self.EmitFunctionDef(
        TMethodDecl(ADecl.Body.ProcDecls.Items[I]), AWeakBind);
    end;
    FParentPacked := SavedParent;
    FDbgOuterDecl := SavedOuterDecl;
    ChildPacked.Free();
  end;
end;

procedure TArm64Backend.EmitFunctionDef(ADecl: TMethodDecl;
  AWeakBind: Boolean);
var
  Mark, UnwMark: Int;
  UnwFirst, Failure: string;
  Choice: TStringList;
begin
  NoteBodyConsts(ADecl.Body, FBodyConsts);
  Self.EmitNestedRoutines(ADecl, AWeakBind);
  Mark := Self.AsmMark();
  UnwFirst := '';
  UnwMark := 0;
  if FUnw <> nil then
  begin
    UnwMark := FUnw.RoutineCount();
    UnwFirst := FUnw.FirstStart;
  end;
  FPromoChoice := nil;
  Self.EmitFunctionDefCore(ADecl, AWeakBind);
  Choice := FPromoChoice;
  FPromoChoice := nil;
  if (Choice = nil) or (Choice.Count = 0) then
  begin
    Choice.Free();
    Exit;
  end;
  { The routine is emitted again with the chosen names in pool registers. }
  Self.AsmRollback(Mark);
  if FUnw <> nil then
  begin
    FUnw.TruncateTo(UnwMark);
    FUnw.FirstStart := UnwFirst;
  end;
  FPromoSecondPass := True;
  FPromoRequest := Choice;
  FPromoFailure := '';
  try
    Self.EmitFunctionDefCore(ADecl, AWeakBind);
  finally
    FPromoSecondPass := False;
    FPromoRequest := nil;
    Choice.Free();
  end;
  if FPromoFailure = '' then Exit;
  { a path still needed a promoted name's slot: emit it unpromoted }
  Failure := FPromoFailure;
  FPromoFailure := '';
  if GArm64PromoTrace <> nil then
    GArm64PromoTrace.Add(RoutineSym(ADecl, ADecl.Name) + ': failed (' + Failure + ')');
  if FPromoLog then
    WriteLn(StdErr, 'promo: ' + RoutineSym(ADecl, ADecl.Name) + ': failed (' + Failure + ')');
  Self.AsmRollback(Mark);
  if FUnw <> nil then
  begin
    FUnw.TruncateTo(UnwMark);
    FUnw.FirstStart := UnwFirst;
  end;
  FPromoSecondPass := True;
  try
    Self.EmitFunctionDefCore(ADecl, AWeakBind);
  finally
    FPromoSecondPass := False;
  end;
end;

procedure TArm64Backend.EmitFunctionDefCore(ADecl: TMethodDecl;
  AWeakBind: Boolean);
var
  I, J, K, FIdx: Int;
  UnwLbl, CovHi: string;
  FrameSlots: TList<TUnwSlot>;
  SPOff, SPSz: Int;
  SavedAsm, BodyBuf: TStringBuilder;
  FrameAligned: Int;
  Sym: string;
  RecShape, ParShape: Int;
  Par: TMethodParam;
  SavedArmNodes: TStringList;
  SavedArmPos: Int;
  OuterPacked: TStringList;
  SavedDbgCur: TDbgFunc;
  SavedPromo: TArm64PromoTracker;
  SecondPass: Boolean;
  Request: TStringList;
begin
  { The request is this routine's, and must be taken before a routine that
    its body emits (a closure thunk), which would take it: that one then
    kept its own variables of those names in registers though their addresses
    were taken, and left this routine without. }
  SecondPass := FPromoSecondPass;
  Request := FPromoRequest;
  FPromoSecondPass := False;
  FPromoRequest := nil;
  Sym := RoutineSym(ADecl, ADecl.Name);
  { a routine emitted while another is being emitted (a closure thunk) must
    not end the outer routine's facts entry }
  SavedDbgCur := FDbgCur;
  { nostackframe: the body is an inline-asm block that owns the entire
    frame (prologue, args-from-registers, ret).  No compiler prologue/
    epilogue, no frame registration, no param spill, no ARC — the
    verbatim block only. }
  { RTL-owned routines bind WEAK (GH #180): a whole-program-per-unit
    build inlines dependency bodies into every importing object, so two
    objects may define the same RTL symbol — weak copies collapse
    at link.  _main stays strong: it is the LC_MAIN entry. }
  if (ADecl.OwningUnit <> '') and IsRtlUnit(ADecl.OwningUnit) and
     (Sym <> DarwinSym('main')) then
    AWeakBind := True;
  if ADecl.NoStackFrame then
  begin
    Self.Emit('');
    if AWeakBind then
      EmitWeakDef(Sym)
    else
      EmitGloblDef(Sym);
    Self.DbgBeginFunc(Sym);
    Self.DbgSetParent(ADecl);
    Self.Emit(Sym + ':');
    EmitStmtList(ADecl.Body.Stmts);
    Self.DbgEndFunc();
    FDbgCur := SavedDbgCur;
    Exit;
  end;
  { The captures this routine reaches through '_cap.' that live in a PACKED
    closure env of an enclosing routine: a variable both a closure and a
    nested routine capture is hoisted into the env, so the nested routine's
    '_cap.' points at a field as wide as the variable's type, not at an
    8-byte frame slot.  An enclosing routine's own variable of the same name
    is not among its captures, so a shadowing declaration drops out here. }
  { a routine's handlers are its own: one emitted while an enclosing
    routine's handler is open (a closure thunk) does not inherit it }
  FHandlerVars.Add(HANDLER_ROUTINE_MARK);
  OuterPacked := TStringList.Create();
  if (FParentPacked <> nil) and (ADecl.CapturedVars <> nil) then
    for I := 0 to ADecl.CapturedVars.Count - 1 do
      if FParentPacked.IndexOf(ADecl.CapturedVars[I]) >= 0 then
        OuterPacked.Add(ADecl.CapturedVars[I]);
  FCapturedVars := ADecl.CapturedVars;
  FCurEnvCaptured := ADecl.EnvCaptured;
  CollectReachableLocals(ADecl, FAppendReach);
  if (ADecl.EnvCaptured <> nil) or (ADecl.BlockEnvCaptured <> nil) then
  begin
    { the routine's own nested-routine captures plus its env and block-env
      captures: all redirect through '_cap.<Name>'; the env ones are PACKED
      (width-exact access) }
    FEnvCaps.Clear();
    FEnvPacked.Clear();
    if ADecl.CapturedVars <> nil then
      FEnvCaps.AddStrings(ADecl.CapturedVars);
    if ADecl.EnvCaptured <> nil then
    begin
      FEnvCaps.AddStrings(ADecl.EnvCaptured);
      FEnvPacked.AddStrings(ADecl.EnvCaptured);
    end;
    if ADecl.BlockEnvCaptured <> nil then
    begin
      FEnvCaps.AddStrings(ADecl.BlockEnvCaptured);
      FEnvPacked.AddStrings(ADecl.BlockEnvCaptured);
    end;
    { a [Weak Self] thunk reads Self from the slot its prologue filled and
      holds, and the method around it from its own parameter: the env field
      is a weak reference }
    if EnvHoldsWeakSelf(ADecl) and (FEnvCaps.IndexOf('Self') >= 0) then
      FEnvCaps.Delete(FEnvCaps.IndexOf('Self'));
    FCapturedVars := FEnvCaps;
    FCurEnvCaptured := FEnvPacked;
  end;
  if OuterPacked.Count > 0 then
  begin
    if FCurEnvCaptured <> FEnvPacked then
      FEnvPacked.Clear();
    FEnvPacked.AddStrings(OuterPacked);
    FCurEnvCaptured := FEnvPacked;
  end;
  FIsFunction := ADecl.ResolvedReturnType <> nil;
  FResultFloat := FIsFunction and
    (ADecl.ResolvedReturnType.Kind = tyDouble);
  FResultSingle := FIsFunction and
    (ADecl.ResolvedReturnType.Kind = tySingle);
  RecShape := -1;
  if FIsFunction and (ADecl.ResolvedReturnType.Kind = tyRecord) then
    RecShape := RecReturnShape(TRecordTypeDesc(ADecl.ResolvedReturnType));
  if FIsFunction and ((ADecl.ResolvedReturnType.Kind = tyInterface) or
                      IsMethodPtrType(ADecl.ResolvedReturnType) or
                      IsInlineBytesAgg(ADecl.ResolvedReturnType)) then
    RecShape := 0;   { interface, closure, jumbo-set and static-array results
                       use the x8 sret path }
  FExitLabel := NewLabel('rexit');
  FForN := 0;
  Self.DbgBeginFunc(Sym);
  Self.DbgSetParent(ADecl);
  RegisterFrameSlots(ADecl, ADecl.Body);
  Self.DbgMarkParams(ADecl);
  FForN := 0;   { reset so EmitFor consumes slots in registration order }
  FrameAligned := (FFrameSize + 15) and (not 15);

  Self.Emit('');
  if AWeakBind then
    EmitWeakDef(Sym)
  else
    EmitGloblDef(Sym);
  Self.Emit(Sym + ':');
  if FUnw <> nil then
  begin
    UnwLbl := FUnw.NewLabel('s');
    Self.Emit(UnwLbl + ':');
    FUnw.BeginRoutine(UnwLbl);
  end;
  Self.Emit(#9'stp x29, x30, [sp, #-16]!');
  Self.Emit(#9'mov x29, sp');
  { the rest is buffered so try statements can lazily grow the frame —
    the frame-reserve sub is written with the FINAL size (BUG-045 lesson:
    never pre-count exception frames from source) }
  SavedAsm := FAsm;
  BodyBuf := TStringBuilder.Create();
  FAsm := BodyBuf;
  { a closure thunk emitted inside this routine observes itself }
  SavedPromo := FPromo;
  FPromo := TArm64PromoTracker.Create();
  FPromo.SecondPass := SecondPass;
  if Request <> nil then
  begin
    for I := 0 to Request.Count - 1 do
      FPromo.Assign(Request.Strings[I], PromoPoolReg(I));
    { the frame slots the pool registers are saved in }
    AddLocal('__promo.save', 8 * FPromo.PromotedNames().Count);
  end;
  TvArmBegin(SavedArmNodes, SavedArmPos);
  FExcDepth := 0;
  FExcSlotN := 0;
  FFinallyBodies.Clear();
  FFinallyForBase.Clear();
  FHeldKinds.Clear();
  FHeldLoops.Clear();
  FLoopExcDepth.Clear();
  { spill register args to their slots.  Integer and float parameters
    consume INDEPENDENT register sequences (x0.. / d0..) per AAPCS64;
    floats hop through x9 so the slot store machinery stays uniform. }
  J := 0;      { int register index }
  FIdx := 0;   { float register index }
  SPOff := 0;  { caller outgoing-area offset for stack params }
  { Captured-var pointer params arrive FIRST in x0.. (leg 17): spill each into
    its '_cap.<Name>' slot, then a captured method Self is loaded through
    _cap.Self into the real 'Self' slot.  Captures precede sret/Self/normal
    params, shifting them right — mirrors x86-64 EmitFunctionCore (:21005-21025).
    Past x7 they come from the caller's outgoing area like any parameter. }
  if (ADecl.CapturedVars <> nil) and (ADecl.CapturedVars.Count > 0) then
  begin
    for I := 0 to ADecl.CapturedVars.Count - 1 do
      if J >= 8 then
      begin
        { past x7 the caller passed the pointer in the outgoing area, ahead
          of every normal parameter }
        SPOff := AlignTo(SPOff, 8);
        Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff]));
        EmitStoreSlot('x9', '_cap.' + ADecl.CapturedVars.Strings[I]);
        SPOff := SPOff + 8;
      end
      else
      begin
        EmitStoreSlot('x' + IntToStr(J),
          '_cap.' + ADecl.CapturedVars.Strings[I]);
        Inc(J);
      end;
    if (ADecl.OwnerTypeName = '') and
       (ADecl.CapturedVars.IndexOf('Self') >= 0) then
    begin
      { _cap.Self holds &(enclosing method's Self slot) — deref to the
        receiver and store into this frame's real Self slot }
      EmitLoadSlot('x9', '_cap.Self');
      Self.Emit(#9'ldr x0, [x9]');
      EmitStoreSlot('x0', 'Self');
    end;
    for I := 0 to ADecl.CapturedVars.Count - 1 do
      if ADecl.CapturesOpenArray(ADecl.CapturedVars.Strings[I]) then
      begin
        EmitLoadSlot('x9', '_cap.' + ADecl.CapturedVars.Strings[I]);
        Self.Emit(#9'ldr x0, [x9]');
        EmitStoreSlot('x0', ADecl.CapturedVars.Strings[I]);
        EmitLoadSlot('x9', '_cap.' + ADecl.CapturedVars.Strings[I] + '.high');
        Self.Emit(#9'ldr x0, [x9]');
        EmitStoreSlot('x0', ADecl.CapturedVars.Strings[I] + '.high');
      end;
  end;
  if (ADecl.OwnerTypeName <> '') and not ADecl.IsStatic then
  begin
    { method: Self arrives after any captures }
    EmitStoreSlot('x' + IntToStr(J), 'Self');
    Inc(J);
  end;
  for I := 0 to ADecl.Params.Count - 1 do
  begin
    Par := TMethodParam(ADecl.Params.Items[I]);
    if Par.IsOpenArray then
    begin
      { open array: two consecutive int-class values (data ptr, high) —
        each half falls back to the caller's outgoing area independently,
        mirroring the scalar walk (both halves are always 8 bytes) }
      for K := 0 to 1 do
      begin
        if J >= 8 then
        begin
          SPOff := AlignTo(SPOff, 8);
          Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff]));
          if K = 0 then
            EmitStoreSlot('x9', Par.ParamName)
          else
            EmitStoreSlot('x9', Par.ParamName + '.high');
          SPOff := SPOff + 8;
        end
        else
        begin
          if K = 0 then
            EmitStoreSlot('x' + IntToStr(J), Par.ParamName)
          else
            EmitStoreSlot('x' + IntToStr(J), Par.ParamName + '.high');
          J := J + 1;
        end;
      end;
    end
    else if Par.IsVarParam then
    begin
      { var/out param: one x register carrying the caller's address }
      if J >= 8 then
      begin
        SPOff := AlignTo(SPOff, 8);
        Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff]));
        EmitStoreSlot('x9', Par.ParamName);
        SPOff := SPOff + 8;
      end
      else
      begin
        EmitStoreSlot('x' + IntToStr(J), Par.ParamName);
        J := J + 1;
      end;
    end
    else if (Par.ResolvedType <> nil) and (Par.ResolvedType.Kind = tyRecord) then
    begin
      ParShape := RecReturnShape(TRecordTypeDesc(Par.ResolvedType));
      case ParShape of
        0:
        begin
          { >16B: pointer in one x reg — park it, copy bytes in pass 2.  When
            the int bank is full the caller passed the pointer on the stack
            (leg 29); read it from the outgoing area.  Pass 2 is unchanged: it
            memcpys from '__pptr.' regardless of how the pointer arrived. }
          if J >= 8 then
          begin
            SPOff := AlignTo(SPOff, 8);
            Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff]));
            EmitStoreSlot('x9', '__pptr.' + Par.ParamName);
            SPOff := SPOff + 8;
          end
          else
          begin
            EmitStoreSlot('x' + IntToStr(J), '__pptr.' + Par.ParamName);
            J := J + 1;
          end;
        end;
        1:
        begin
          { <=8B record: one x reg holding the packed value (leg 29 overflow) }
          if J >= 8 then
          begin
            SPOff := AlignTo(SPOff, 8);
            Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff]));
            EmitStoreSlot('x9', Par.ParamName);
            SPOff := SPOff + 8;
          end
          else
          begin
            EmitStoreSlot('x' + IntToStr(J), Par.ParamName);
            J := J + 1;
          end;
        end;
        2:
        begin
          { 9..16B record: two consecutive eightbytes.  AAPCS64 does not split
            an aggregate across registers and the stack — if it does not fit
            entirely in the remaining int registers it goes wholly on the stack
            (leg 29). }
          if J >= 7 then
          begin
            SPOff := AlignTo(SPOff, 8);
            EmitSlotAddr('x9', Par.ParamName);
            Self.Emit(Format(#9'ldr x10, [x29, #%d]', [16 + SPOff]));
            Self.Emit(#9'str x10, [x9]');
            Self.Emit(Format(#9'ldr x10, [x29, #%d]', [16 + SPOff + 8]));
            Self.Emit(#9'str x10, [x9, #8]');
            SPOff := SPOff + 16;
          end
          else
          begin
            EmitStoreSlot('x' + IntToStr(J), Par.ParamName);
            EmitSlotAddr('x9', Par.ParamName);
            Self.Emit(Format(#9'str x%d, [x9, #8]', [J + 1]));
            J := J + 2;
          end;
        end;
      else
        { HFA of HfaCount(ParShape) lanes in d/s(FIdx).. — spills wholly to
          the stack when the fp bank cannot hold every lane (leg 29); each
          spilled lane occupies an 8-byte slot, a Single in its low half }
        if FIdx + HfaCount(ParShape) > 8 then
        begin
          SPOff := AlignTo(SPOff, 8);
          EmitSlotAddr('x9', Par.ParamName);
          for K := 0 to HfaCount(ParShape) - 1 do
            if HfaStride(ParShape) = 4 then
            begin
              Self.Emit(Format(#9'ldr w10, [x29, #%d]', [16 + SPOff + K * 8]));
              Self.Emit(Format(#9'str w10, [x9, #%d]', [K * 4]));
            end
            else
            begin
              Self.Emit(Format(#9'ldr x10, [x29, #%d]', [16 + SPOff + K * 8]));
              Self.Emit(Format(#9'str x10, [x9, #%d]', [K * 8]));
            end;
          SPOff := SPOff + HfaCount(ParShape) * 8;
        end
        else
        begin
          EmitSlotAddr('x9', Par.ParamName);
          for K := 0 to HfaCount(ParShape) - 1 do
            Self.Emit(Format(#9'str %s, [x9, #%d]',
              [HfaReg(ParShape, FIdx + K), K * HfaStride(ParShape)]));
          FIdx := FIdx + HfaCount(ParShape);
        end;
      end;
    end
    else if (Par.ResolvedType <> nil) and
            (Par.ResolvedType.Kind = tyInterface) then
    begin
      { fat pointer in two consecutive x registers; spills as two eightbytes
        when the int bank cannot hold both (leg 29) }
      if J >= 7 then
      begin
        SPOff := AlignTo(SPOff, 8);
        Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff]));
        EmitStoreSlot('x9', Par.ParamName);
        Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff + 8]));
        EmitStoreSlot('x9', Par.ParamName + '.itab');
        SPOff := SPOff + 16;
      end
      else
      begin
        EmitStoreSlot('x' + IntToStr(J), Par.ParamName);
        EmitStoreSlot('x' + IntToStr(J + 1), Par.ParamName + '.itab');
        J := J + 2;
      end;
    end
    else if (Par.ResolvedType <> nil) and
            (Par.ResolvedType.Kind = tyDouble) then
    begin
      if FIdx >= 8 then
      begin
        SPOff := AlignTo(SPOff, 8);
        Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff]));
        EmitStoreSlot('x9', Par.ParamName);
        SPOff := SPOff + 8;
      end
      else
      begin
        Self.Emit(Format(#9'fmov x9, d%d', [FIdx]));
        EmitStoreSlot('x9', Par.ParamName);
        FIdx := FIdx + 1;
      end;
    end
    else if (Par.ResolvedType <> nil) and
            (Par.ResolvedType.Kind = tySingle) then
    begin
      { Single arrives in s(FIdx); its slot holds the 4-byte value.  On overflow
        (leg 29) the caller pushed it through the float path as a PROMOTED
        DOUBLE (fmov x0, d0 of the widened value — see the IsFloatExpr push
        arm), occupying an 8-byte stack slot.  So the callee reads the 8-byte
        double from the outgoing area, narrows it back to Single with fcvt, and
        stores the 4-byte value — the two sides must agree on the double
        encoding, not a raw 32-bit single. }
      if FIdx >= 8 then
      begin
        SPOff := AlignTo(SPOff, 8);
        Self.Emit(Format(#9'ldr d0, [x29, #%d]', [16 + SPOff]));
        Self.Emit(#9'fcvt s0, d0');
        EmitSlotAddr('x10', Par.ParamName);
        Self.Emit(#9'str s0, [x10]');
        SPOff := SPOff + 8;
      end
      else
      begin
        EmitSlotAddr('x9', Par.ParamName);
        Self.Emit(Format(#9'str s%d, [x9]', [FIdx]));
        FIdx := FIdx + 1;
      end;
    end
    else if IsMethodPtrType(Par.ResolvedType) or
            IsInlineBytesAgg(Par.ResolvedType) then
    begin
      { closure / method-pointer param: a POINTER to the caller's 16-byte fat
        value arrives in one x reg (or on the stack when the int bank is full);
        park it in '__pptr.' — pass 2 memcpys the 16 bytes into our slot.
        A by-value jumbo set arrives the same way (its whole bitmap). }
      if J >= 8 then
      begin
        SPOff := AlignTo(SPOff, 8);
        Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff]));
        EmitStoreSlot('x9', '__pptr.' + Par.ParamName);
        SPOff := SPOff + 8;
      end
      else
      begin
        EmitStoreSlot('x' + IntToStr(J), '__pptr.' + Par.ParamName);
        J := J + 1;
      end;
    end
    else
    begin
      if J >= 8 then
      begin
        SPSz := StackParamSize(Par);
        SPOff := AlignTo(SPOff, SPSz);
        if SPSz = 4 then
          Self.Emit(Format(#9'ldr w9, [x29, #%d]', [16 + SPOff]))
        else
          Self.Emit(Format(#9'ldr x9, [x29, #%d]', [16 + SPOff]));
        EmitExtendParamReg('9', Par.ResolvedType);
        EmitStoreSlot('x9', Par.ParamName);
        SPOff := SPOff + SPSz;
      end
      else
      begin
        EmitExtendParamReg(IntToStr(J), Par.ResolvedType);
        EmitStoreSlot('x' + IntToStr(J), Par.ParamName);
        J := J + 1;
      end;
    end;
  end;
  { sret: park the incoming x8 destination pointer in its hidden slot }
  if RecShape = 0 then
    EmitStoreSlot('x8', '__sret.');
  { BY-VALUE string params: retain the callee's copy (the caller keeps its
    own reference).  Runs after every register is parked — _StringAddRef
    clobbers the caller-saved argument registers.

    A var/out param must be excluded as firmly as a const one.  Its slot holds
    the ADDRESS of the caller's variable, not a value, so retaining it does not
    merely over-retain — it hands _StringAddRef a pointer-to-a-pointer and the
    atomic refcount increment lands on unrelated memory.  On device that
    increment corrupted a global holding a TStringList pointer, which then
    crashed on the next use (macOS arm64, 2026-07-23).  The record-param retain
    loop just above already excludes var/out; these three never did.  The
    scope-exit RELEASE side is already safe: the frame-setup loop returns early
    for a var param, so it is never registered in FStrLocals/FIntfLocals/
    FDynLocals. }
  for I := 0 to ADecl.Params.Count - 1 do
  begin
    Par := TMethodParam(ADecl.Params.Items[I]);
    if (Par.ResolvedType = nil) or Par.IsConstParam or Par.IsVarParam then
      Continue;
    if Par.ResolvedType.Kind = tyString then
    begin
      EmitLoadSlot('x0', Par.ParamName);
      EmitCallSym('_StringAddRef');
    end;
    if Par.ResolvedType.Kind = tyInterface then
    begin
      EmitLoadSlot('x0', Par.ParamName);
      EmitCallSym('_ClassAddRef');
    end;
    { by-value CLASS param: the callee's own reference, exactly like a
      by-value string.  It used to be a pure borrow, but an assignment to the
      parameter (A := A.Next -- legal Pascal) runs the ordinary
      release-old / retain-new store, which released the CALLER's reference:
      the caller's object was freed mid-call and later double-freed, with no
      diagnostic.  Retained here, released with the class locals at exit, so
      the convention stays balanced inside the callee and the caller is
      unchanged. }
    if Par.ResolvedType.Kind = tyClass then
    begin
      EmitLoadSlot('x0', Par.ParamName);
      EmitCallSym('_ClassAddRef');
    end;
    { by-value dyn-array param: co-owning copy — retain here, released with the
      dyn-array locals at scope exit (registered in FDynLocals above). }
    if Par.ResolvedType.Kind = tyDynArray then
    begin
      EmitLoadSlot('x0', Par.ParamName);
      EmitCallSym('_DynArrayAddRef');
    end;
  end;
  { pass 2: copy the bytes of every pointer-passed record param into its
    own slot.  This runs only after every register is parked, because the
    memcpy call clobbers the caller-saved argument registers. }
  for I := 0 to ADecl.Params.Count - 1 do
  begin
    Par := TMethodParam(ADecl.Params.Items[I]);
    { A VAR/OUT record param is NOT copied — the caller keeps ownership and
      only its ADDRESS is passed (spilled to Par.ParamName, no __pptr. slot).
      The register loop's IsVarParam arm registers just the address slot, so a
      var-param record must be skipped here too, else this loads a
      never-registered '__pptr.<Name>' (BUG-20260720-arm64-managed-record-param
      for the var-param form). }
    if (Par.ResolvedType <> nil) and (Par.ResolvedType.Kind = tyRecord) and
       (not Par.IsVarParam) and
       (RecReturnShape(TRecordTypeDesc(Par.ResolvedType)) = 0) then
    begin
      EmitSlotAddr('x0', Par.ParamName);
      EmitLoadSlot('x1', '__pptr.' + Par.ParamName);
      EmitIntLiteral('x2', Par.ResolvedType.RawSize());
      EmitCallSym('memcpy');
    end
    else if IsInlineBytesAgg(Par.ResolvedType) and
            (not Par.IsVarParam) then
    begin
      { by-value jumbo set / static array: copy the caller's bytes into our
        own slot }
      EmitSlotAddr('x0', Par.ParamName);
      EmitLoadSlot('x1', '__pptr.' + Par.ParamName);
      EmitIntLiteral('x2', Par.ResolvedType.RawSize());
      EmitCallSym('memcpy');
    end
    else if IsMethodPtrType(Par.ResolvedType) and (not Par.IsVarParam) then
    begin
      { closure / method-pointer param: copy the 16-byte fat value from the
        caller's block (address parked in '__pptr.') into our own slot. }
      EmitLoadSlot('x1', '__pptr.' + Par.ParamName);
      Self.Emit(#9'ldp x9, x10, [x1]');
      EmitSlotAddr('x0', Par.ParamName);
      Self.Emit(#9'stp x9, x10, [x0]');
    end;
  end;
  { pass 3: by-value record params with managed fields — the callee owns its
    copy, so retain every managed field (walk anchored on callee-saved x19).
    A const param borrows its fields: no retain here, no release at exit.

    This MUST run AFTER pass 2's memcpy, not before it.  It used to be emitted
    up with the sret parking, which meant the retains read the callee's slot
    while it still held uninitialised stack bytes: _StringAddRef was handed
    whatever garbage lay at each managed field offset, and the atomic increment
    landed on unrelated memory.  With a record big enough to reach into live
    frame data the garbage was a .text address and the increment faulted
    outright (BUG-20260725-arm64-record-param-retain-before-copy — every one of
    the 8 remaining on-device crash suites bottomed out here, via the x86_64
    assembler's `const AParsed: TParsedLine`). }
  for I := 0 to ADecl.Params.Count - 1 do
  begin
    Par := TMethodParam(ADecl.Params.Items[I]);
    if (Par.ResolvedType <> nil) and (Par.ResolvedType.Kind = tyRecord) and
       not Par.IsVarParam and not Par.IsConstParam and
       not RecretManagedClean(TRecordTypeDesc(Par.ResolvedType)) then
    begin
      Self.Emit(#9'str x19, [sp, #-16]!');
      EmitSlotAddr('x19', Par.ParamName);
      Self.EmitRecordFieldRetains(TRecordTypeDesc(Par.ResolvedType), 'x19');
      Self.Emit(#9'ldr x19, [sp], #16');
    end
    else if (Par.ResolvedType <> nil) and
            (Par.ResolvedType.Kind = tyStaticArray) and
            not Par.IsVarParam and not Par.IsConstParam and
            AggHasManaged(Par.ResolvedType) then
    begin
      { a managed static array: the callee's copy co-owns every element }
      Self.Emit(#9'str x19, [sp, #-16]!');
      EmitSlotAddr('x19', Par.ParamName);
      Self.EmitManagedAddRefAt(Par.ResolvedType, 'x19');
      Self.Emit(#9'ldr x19, [sp], #16');
    end;
  end;
  { zero-initialise Result and every declared local (language rule: ALL
    variables are zero-initialised) }
  FPromo.Muted := True;
  if FIsFunction and (ADecl.ResolvedReturnType.Kind = tyInterface) then
  begin
    EmitStoreSlot('xzr', 'Result');
    EmitStoreSlot('xzr', 'Result.itab');
  end
  else if FIsFunction and IsMethodPtrType(ADecl.ResolvedReturnType) then
  begin
    EmitSlotAddr('x0', 'Result');
    Self.Emit(#9'stp xzr, xzr, [x0]');
  end
  else if FIsFunction and (RecShape >= 0) then
  begin
    EmitSlotAddr('x0', 'Result');
    Self.Emit(#9'movz w1, #0');
    EmitIntLiteral('x2', ADecl.ResolvedReturnType.RawSize());
    EmitCallSym('memset');
  end
  else if FIsFunction then
    EmitStoreSlot('xzr', 'Result');
  for I := 0 to ADecl.Body.Decls.Count - 1 do
    for J := 0 to TVarDecl(ADecl.Body.Decls.Items[I]).Names.Count - 1 do
    begin
      if (TVarDecl(ADecl.Body.Decls.Items[I]).ResolvedType.Kind in
          [tyRecord, tyStaticArray]) or
         ((TVarDecl(ADecl.Body.Decls.Items[I]).ResolvedType is TSetTypeDesc) and
          TSetTypeDesc(TVarDecl(ADecl.Body.Decls.Items[I]).ResolvedType).IsJumbo()) then
      begin
        { aggregates (and a jumbo set's bitmap) zero-initialise their whole
          storage }
        EmitSlotAddr('x0',
          TVarDecl(ADecl.Body.Decls.Items[I]).Names.Strings[J]);
        Self.Emit(#9'movz w1, #0');
        EmitIntLiteral('x2',
          TVarDecl(ADecl.Body.Decls.Items[I]).ResolvedType.RawSize());
        EmitCallSym('memset');
      end
      else if IsMethodPtrType(
                TVarDecl(ADecl.Body.Decls.Items[I]).ResolvedType) then
      begin
        { closure / method-pointer local: zero BOTH halves of the 16-byte fat
          value (Code at +0, Env/Data at +8) — a nil Env is a no-op for the
          scope-exit release. }
        EmitSlotAddr('x0',
          TVarDecl(ADecl.Body.Decls.Items[I]).Names.Strings[J]);
        Self.Emit(#9'stp xzr, xzr, [x0]');
      end
      else
        EmitStoreSlot('xzr',
          TVarDecl(ADecl.Body.Decls.Items[I]).Names.Strings[J]);
    end;
  FPromo.Muted := False;

  if ADecl.EnvCaptured <> nil then
    EmitEnvPrologue(ADecl);
  { block envs start empty: the first execution of each block allocates }
  if ADecl.BlockEnvTypes <> nil then
    for I := 0 to ADecl.BlockEnvTypes.Count - 1 do
      EmitStoreSlot('xzr', '__envp.b' + IntToStr(I));

  TvArmMark();   { arm managed threadvars here, after the spills }
  { unwind coverage starts here: every managed slot has been zeroed }
  if FUnw <> nil then
  begin
    UnwLbl := FUnw.NewLabel('c');
    Self.Emit(UnwLbl + ':');
  end;
  EmitStmtList(ADecl.Body.Stmts);

  Self.Emit(FExitLabel + ':');
  FrameSlots := FrameSlotInventory(ADecl);
  RecordUnwindSlots(ADecl, FrameSlots);
  EmitFrameSlotReleases(FrameSlots);
  { the coverage takes in the releases, which clear each slot first: a
    destructor that raises in one leaves the rest to the unwind }
  if FUnw <> nil then
  begin
    CovHi := FUnw.NewLabel('ce');
    Self.Emit(CovHi + ':');
    FUnw.SetCoverage(UnwLbl, CovHi);
  end;
  if FIsFunction and (RecShape >= 0) and
     (ADecl.ResolvedReturnType.Kind = tyRecord) then
  begin
    case RecShape of
      0:
      begin
        { sret: copy Result into the caller's x8 buffer }
        EmitLoadSlot('x0', '__sret.');
        EmitPushX0();
        EmitSlotAddr('x0', 'Result');
        Self.Emit(#9'mov x1, x0');
        EmitPopTo('x0');
        EmitIntLiteral('x2', ADecl.ResolvedReturnType.RawSize());
        EmitCallSym('memcpy');
      end;
      1:
      begin
        EmitSlotAddr('x9', 'Result');
        Self.Emit(#9'ldr x0, [x9]');
      end;
      2:
      begin
        EmitSlotAddr('x9', 'Result');
        Self.Emit(#9'ldr x0, [x9]');
        Self.Emit(#9'ldr x1, [x9, #8]');
      end;
    else
      begin
        { HFA: N lanes in d0..d(N-1) (Double) or s0..s(N-1) (Single) }
        EmitSlotAddr('x9', 'Result');
        for I := 0 to HfaCount(RecShape) - 1 do
          Self.Emit(Format(#9'ldr %s, [x9, #%d]',
            [HfaReg(RecShape, I), I * HfaStride(RecShape)]));
      end;
    end;
  end
  else if FIsFunction and IsInlineBytesAgg(ADecl.ResolvedReturnType) then
  begin
    { the whole bitmap / array to the caller's buffer }
    EmitLoadSlot('x0', '__sret.');
    EmitPushX0();
    EmitSlotAddr('x1', 'Result');
    EmitPopTo('x0');
    EmitIntLiteral('x2', ADecl.ResolvedReturnType.RawSize());
    EmitCallSym('memcpy');
  end
  else if FIsFunction and IsMethodPtrType(ADecl.ResolvedReturnType) then
  begin
    { both words to the caller's buffer; the Env reference moves with them }
    EmitLoadSlot('x9', '__sret.');
    EmitSlotAddr('x1', 'Result');
    Self.Emit(#9'ldp x10, x11, [x1]');
    Self.Emit(#9'stp x10, x11, [x9]');
  end
  else if FIsFunction and
          (ADecl.ResolvedReturnType.Kind = tyInterface) then
  begin
    EmitLoadSlot('x9', '__sret.');
    EmitLoadSlot('x0', 'Result');
    Self.Emit(#9'str x0, [x9]');
    EmitLoadSlot('x0', 'Result.itab');
    Self.Emit(#9'str x0, [x9, #8]');
  end
  else if FIsFunction and FResultSingle then
  begin
    { Single results return in s0 — the slot holds the 4-byte value }
    EmitSlotAddr('x9', 'Result');
    Self.Emit(#9'ldr s0, [x9]');
  end
  else if FIsFunction then
  begin
    EmitLoadSlot('x0', 'Result');
    if FResultFloat then
      Self.Emit(#9'fmov d0, x0')    { Double results return in d0 }
    else
      EmitWidenNarrowX0(ADecl.ResolvedReturnType);
  end;
  EmitPromoSaveRestore(False);
  Self.Emit(#9'mov sp, x29');
  Self.Emit(#9'ldp x29, x30, [sp], #16');
  Self.Emit(#9'ret');
  if FUnw <> nil then
  begin
    UnwLbl := FUnw.NewLabel('e');
    Self.Emit(UnwLbl + ':');
    FUnw.EndRoutine(UnwLbl);
  end;
  Self.DbgEndFunc();
  FDbgCur := SavedDbgCur;
  TvArmEnd(SavedArmNodes, SavedArmPos);
  PromoDecide(ADecl, Sym);
  PromoScanBody(BodyBuf.ToString());
  FAsm := SavedAsm;
  FrameAligned := (FFrameSize + 15) and (not 15);
  if FrameAligned > 0 then
    EmitAddSubImm('sub', 'sp', 'sp', FrameAligned);
  EmitPendRelSlotsZero();
  EmitPromoSaveRestore(True);
  FPromoFailure := FPromo.Failure;
  FPromo.Free();
  FPromo := SavedPromo;
  FAsm.Append(BodyBuf.ToString());
  BodyBuf.Free();
  if (ADecl.EnvCaptured <> nil) and not ADecl.IsAnonThunk then
    EmitEnvCleanupFn(TRecordTypeDesc(ADecl.EnvType));
  if ADecl.BlockEnvTypes <> nil then
    for I := 0 to ADecl.BlockEnvTypes.Count - 1 do
      EmitEnvCleanupFn(TRecordTypeDesc(ADecl.BlockEnvTypes.Items[I]));
  FFrame.Clear();
  FFrameSize := 0;
  FCapturedVars := nil;   { leg 17: end the capture window for this routine }
  FCurEnvCaptured := nil;
  OuterPacked.Free();
  FHandlerVars.Delete(FHandlerVars.Count - 1);
end;

function TArm64Backend.StackArgSize(AArg: TASTExpr): Int;
begin
  { An argument beyond the declared parameters is a VARIADIC one.  Apple's
    arm64 ABI passes every anonymous variadic argument on the stack in its
    own 8-byte slot (after the C promotions; clang does the same) -- only
    FIXED stack parameters are packed to natural size (StackParamSize).
    Sizing an Integer at 4 packed two per slot, so printf('%d %d %d', 1, 2,
    3) printed "1 3 <garbage>". }
  Result := 8;
end;

function TArm64Backend.StackParamSize(APar: TMethodParam): Int;
begin
  { natural size for a FIXED param passed on the stack.  Floats stay 8
    (a deliberate simplification also applied on the callee side —
    a fixed Single stack param occupies 8 bytes here, matching both
    ends of every Blaise-internal call). }
  Result := 8;
  if APar.IsVarParam then Exit;
  if IsIntFam(APar.ResolvedType) then
  begin
    Result := APar.ResolvedType.RawSize();
    if Result < 4 then Result := 4;
    if Result > 8 then Result := 8;
  end;
end;

{ The stack alignment of an ASize-byte (4 or 8) fixed argument lane in a
  call to a C routine: Darwin packs stack arguments at their natural
  alignment, standard AAPCS64 (Linux, FreeBSD) gives each an 8-byte slot. }
function TArm64Backend.ExtStackAlign(ASize: Int): Int;
begin
  if FTarget.OS = osMacOS then
    Result := ASize
  else
    Result := 8;
end;

function TArm64Backend.AlignTo(AValue, AAlign: Int): Int;
begin
  Result := (AValue + AAlign - 1) and (not (AAlign - 1));
end;

function TArm64Backend.IsRecordCallArg(AArg: TASTExpr): Boolean;
begin
  { a record-typed argument whose VALUE is produced by a call — it has no
    lvalue slot, so it must be materialised into a scratch buffer before
    it can be passed by value.  Constructors do not return records.  An
    interface method call (itab dispatch, no ResolvedMethod), an
    `inherited F(..)` expression and a call through the procedural value
    an expression yields (GetFn()(X)) are record calls too;
    EmitRecCallDispatch lowers them all. }
  Result := (AArg.ResolvedType <> nil) and
            (AArg.ResolvedType.Kind = tyRecord) and
            ((AArg is TIndirectFuncCallExpr) or
             ((AArg is TFieldAccessExpr) and
              TFieldAccessExpr(AArg).IsStaticPropGet) or
             ((AArg is TFuncCallExpr) and
              ((TFuncCallExpr(AArg).ResolvedDecl <> nil) or
               (TFuncCallExpr(AArg).IsIndirectCall and
                (TFuncCallExpr(AArg).ResolvedProcType <> nil)))) or
             ((AArg is TMethodCallExpr) and
              (TMethodCallExpr(AArg).ResolvedMethod <> nil) and
              not TMethodCallExpr(AArg).IsConstructorCall) or
             IsIntfRecordCall(AArg) or IsProcFieldCallExpr(AArg) or
             ((AArg is TInheritedCallExpr) and
              (TInheritedCallExpr(AArg).ResolvedMethod <> nil)));
end;

function TArm64Backend.IsIntfRecordCall(AExpr: TASTExpr): Boolean;
begin
  Result := (AExpr is TMethodCallExpr) and
            (TMethodCallExpr(AExpr).ResolvedClassType <> nil) and
            (TMethodCallExpr(AExpr).ResolvedClassType.Kind = tyInterface) and
            not TMethodCallExpr(AExpr).IsConstructorCall and
            ((TMethodCallExpr(AExpr).ObjectName <> '') or
             (TMethodCallExpr(AExpr).ObjExpr <> nil));
end;

function TArm64Backend.ComputeStackArgArea(ADecl: TMethodDecl;
  AArgs: TObjectList; ASelfPushed: Boolean): Int;
var
  LB, TB, RB: Int;
begin
  Result := ComputeStackArgAreaEx(ADecl, AArgs, ASelfPushed, LB, TB, RB);
end;

function TArm64Backend.ComputeStackArgAreaEx(ADecl: TMethodDecl;
  AArgs: TObjectList; ASelfPushed: Boolean; out ALitBase: Int;
  out ATransBase: Int; out ARecBase: Int): Int;
var
  I, H, NInt, NFloat, Off, Sz, Trans, Lit, ESz, Rec: Int;
  Arg: TASTExpr;
begin
  { dry-run of the classification walk in EmitCall — must stay in
    lockstep with it }
  NInt := 0;
  NFloat := 0;
  Trans := 0;
  Lit := 0;
  Rec := 0;
  if ASelfPushed then NInt := 1;
  { leg 17: captured-var pointer args occupy leading integer registers before
    the normal args — count them here or the register-vs-stack decision below
    drifts from EmitCall by CapturedVars.Count, under-reserving the outgoing
    stack area (mirrors x86-64 :18220-18221). }
  Off := 0;
  if (ADecl <> nil) and (ADecl.CapturedVars <> nil) then
    for I := 0 to ADecl.CapturedVars.Count - 1 do
      if NInt >= 8 then
        Off := AlignTo(Off, 8) + 8           { past x7: a stack slot }
      else
        Inc(NInt);
  for I := 0 to AArgs.Count - 1 do
  begin
    Arg := TASTExpr(AArgs.Items[I]);
    if (I < ADecl.Params.Count) and
       TMethodParam(ADecl.Params.Items[I]).IsOpenArray then
    begin
      { (ptr, high) pair — two int registers; a literal arg additionally
        reserves its element block in the literal park area }
      if IsOALitBlock(Arg) then
      begin
        ESz := TOpenArrayTypeDesc(
          TMethodParam(ADecl.Params.Items[I]).ResolvedType)
          .ElementType.RawSize();
        Lit := Lit +
          AlignTo(TArrayLiteralExpr(Arg).Elements.Count * ESz, 8);
      end;
      { an owned dyn array coerced to the open array parks for its release
        (shape 'D'), as in EmitCall }
      if (Arg.ResolvedType <> nil) and (Arg.ResolvedType.Kind = tyDynArray) and
         ArcExprOwnsRef(Arg) then
        Inc(Trans);
      { each half independently: register, else an 8-byte stack slot }
      for H := 0 to 1 do
        if NInt >= 8 then
          Off := AlignTo(Off, 8) + 8
        else
          Inc(NInt);
      Continue;
    end;
    { string transients get a release slot after the call when the CALLER
      must dispose them: rc=1 always (the callee pair nets to zero); rc=0
      only for const params (no callee pair — the caller pins).  A by-value
      rc=0 arg is freed by the callee's entry-retain/exit-release pair; a
      caller-side dispose would double-free.  A BORROWED aliasable source to a
      formal string param also parks (shape 'P': pin AddRef before / release
      after).  MUST stay in lockstep with the string-arg block in EmitCall. }
    if (Arg.ResolvedType <> nil) and (Arg.ResolvedType.Kind = tyString) then
    begin
      if ArcExprOwnsRef(Arg) then
        Inc(Trans)
      else if ArcExprIsUnownedStrTransient(Arg) and
              (I < ADecl.Params.Count) and
              TMethodParam(ADecl.Params.Items[I]).IsConstParam then
        Inc(Trans)
      else if (I < ADecl.Params.Count) and
              Self.IsPinnedBorrowedStrArg(Arg,
                Self.ParamsHaveVarString(ADecl.Params)) then
        Inc(Trans);
    end;
    { an owned CLASS or DYN-ARRAY transient (call-result argument) parks for
      one post-call release — the callee only borrows it }
    if (Arg.ResolvedType <> nil) and
       (Arg.ResolvedType.Kind in [tyClass, tyDynArray]) and
       ArcExprOwnsRef(Arg) then
      Inc(Trans);
    if (I < ADecl.Params.Count) and
       TMethodParam(ADecl.Params.Items[I]).IsVarParam then
    begin
      if NInt >= 8 then
      begin
        { 9th+ var arg spills its address — mirror the EmitCall walk }
        Off := AlignTo(Off, 8);
        Off := Off + 8;
      end
      else
        Inc(NInt);
      Continue;
    end;
    if (Arg.ResolvedType <> nil) and (Arg.ResolvedType.Kind = tyRecord) then
    begin
      { a record-CALL arg additionally reserves a scratch buffer in the RecBase
        region (materialised there before its slot is pushed).  Overflow (leg
        29): AAPCS64 does not split an aggregate across registers and the stack
        — if the whole record does not fit in the remaining int/fp registers it
        goes wholly on the stack.  Must stay in lockstep with EmitCall. }
      if IsRecordCallArg(Arg) or
         (ADecl.IsExternal and
          (RecReturnShape(TRecordTypeDesc(Arg.ResolvedType)) = 0)) then
        Rec := Rec + AlignTo(Arg.ResolvedType.RawSize(), 16);
      case RecReturnShape(TRecordTypeDesc(Arg.ResolvedType)) of
        0, 1:
          if NInt >= 8 then Off := AlignTo(Off, 8) + 8
          else Inc(NInt);
        2:
          if NInt >= 7 then Off := AlignTo(Off, 8) + 16
          else NInt := NInt + 2;
      else
        if ADecl.IsExternal and
           (NFloat + HfaCount(RecReturnShape(TRecordTypeDesc(Arg.ResolvedType))) > 8) then
        begin
          Sz := HfaStride(RecReturnShape(TRecordTypeDesc(Arg.ResolvedType)));
          Off := AlignTo(AlignTo(Off, ExtStackAlign(Sz)) +
            HfaCount(RecReturnShape(TRecordTypeDesc(Arg.ResolvedType))) * Sz,
            ExtStackAlign(Sz));
          NFloat := 8;
        end
        else if NFloat + HfaCount(RecReturnShape(TRecordTypeDesc(Arg.ResolvedType))) > 8 then
          Off := AlignTo(Off, 8) +
            HfaCount(RecReturnShape(TRecordTypeDesc(Arg.ResolvedType))) * 8
        else
          NFloat := NFloat +
            HfaCount(RecReturnShape(TRecordTypeDesc(Arg.ResolvedType)));
      end;
      Continue;
    end;
    if IsIntfArg(ADecl, I, Arg) then
    begin
      if NInt >= 7 then Off := AlignTo(Off, 8) + 16
      else NInt := NInt + 2;
      Continue;
    end;
    if FloatArgIsFloatClass(ADecl, I, Arg) then
    begin
      if (not (ADecl.IsVarArgs and (I >= ADecl.Params.Count))) and
         (NFloat >= 8) and ADecl.IsExternal and
         FloatArgIsSingle(ADecl, I, Arg) then
        Off := AlignTo(Off, ExtStackAlign(4)) + ExtStackAlign(4)
      else if (ADecl.IsVarArgs and (I >= ADecl.Params.Count)) or (NFloat >= 8) then
      begin
        Off := AlignTo(Off, 8) + 8;
      end
      else
        Inc(NFloat);
      Continue;
    end;
    { everything else travels int-class }
    if (ADecl.IsVarArgs and (I >= ADecl.Params.Count)) or (NInt >= 8) then
    begin
      if I < ADecl.Params.Count then
        Sz := StackParamSize(TMethodParam(ADecl.Params.Items[I]))
      else
        Sz := StackArgSize(Arg);
      Off := AlignTo(Off, Sz) + Sz;
    end
    else
      Inc(NInt);
  end;
  ALitBase := AlignTo(Off, 8);
  ATransBase := ALitBase + Lit;
  ARecBase := AlignTo(ATransBase + Trans * 8, 16);
  Result := AlignTo(ARecBase + Rec, 16);
end;

procedure TArm64Backend.DecodeMemArg(const AEntry: string;
  out AOff, ASize: Int);
var
  P: Int;
begin
  { entry shape: m<offset>_<size> }
  P := Pos('_', AEntry);
  AOff := StrToInt(Copy(AEntry, 1, P - 1));
  ASize := StrToInt(Copy(AEntry, P + 1, Length(AEntry) - P - 1));
end;

{ True when float argument AIdx travels in an s register.  The PARAMETER's
  type decides, not the argument's: a double literal passed to a Single
  parameter must be narrowed, and a Single value passed to a Double parameter
  must stay widened in a d register.  Arguments beyond the declared
  parameters (variadic) fall back to their own type. }
function FloatArgIsSingle(ADecl: TMethodDecl; AIdx: Int;
  AArg: TASTExpr): Boolean;
var
  PT: TTypeDesc;
begin
  if AIdx < ADecl.Params.Count then
    PT := TMethodParam(ADecl.Params.Items[AIdx]).ResolvedType
  else
    PT := AArg.ResolvedType;
  Result := (PT <> nil) and (PT.Kind = tySingle);
end;

{ True when argument AIdx travels float-class (a d/s register or a float
  stack slot).  A float EXPRESSION does; so does any argument bound to a
  by-value float PARAMETER -- F(1, 2) against (A, B: Single) passes integer
  literals that must be converted, and classifying them by their own type
  put them in x0/x1 and shifted every later float argument down a register
  (x86-64 makes the same decision in OverflowArgIsFloat). }
function TArm64Backend.FloatArgIsFloatClass(ADecl: TMethodDecl;
  AIdx: Int; AArg: TASTExpr): Boolean;
var
  P: TMethodParam;
begin
  Result := IsFloatExpr(AArg);
  if Result or (AIdx >= ADecl.Params.Count) then Exit;
  P := TMethodParam(ADecl.Params.Items[AIdx]);
  Result := (P.ResolvedType <> nil) and
            (P.ResolvedType.Kind in [tyDouble, tySingle]) and
            not P.IsVarParam and not P.IsOpenArray and
            (AArg.ResolvedType <> nil) and IsIntFam(AArg.ResolvedType);
end;

procedure TArm64Backend.EmitCall(ADecl: TMethodDecl; const AName: string;
  AArgs: TObjectList; const ASretDest: string;
  ASelfPushed: Boolean; AVirtSlot: Int; ASretSpOff: Int);
var
  I, K, Shape: Int;
  Arg: TASTExpr;
  NInt, NFloat: Int;
  PopRegs: TStringList;
  Reg: string;
  StackOff, StackArea, ASz: Int;
  TransBase, TransN, TransTop: Int;
  TransShapes: string;
  IsVariadicArg: Boolean;
  LitBase, LitOff, ESz, N: Int;
  RecBase, RecOff: Int;
  RecSaved: Boolean;
  NarrowFix: Boolean;
  JTmp: string;
  FatParTy: TTypeDesc;
  ElT: TTypeDesc;
  IndSlot: string;
  IntfT: TTypeDesc;
  RecH: array of Int;
  RecOpndTop: Int;
  Lbl: string;
  CtorAlloc, CtorAllocated: Boolean;
  CtorClass: TRecordTypeDesc;
  CtorSym, CtorSlot: string;
  CtorLine, RecvOff: Int;
  ResH: Int;
  HoldResult: Boolean;
  LastMayCall, PreMark: Int;
  LateArgs: TObjectList;
  LatePos: TList<Int>;

  { a reference (Arg, in x0; an interface's itab in x1) that an argument to
    its right may free while it waits on the stack takes a reference of its
    own, parked for one release after the call }
  procedure PinBorrowed(AShape: string);
  begin
    if (I >= LastMayCall) or not Self.PinsArg(Arg) then
      Exit;
    EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
    UnwParkOpen(TransTop + TransN);
    Self.Emit(#9'str x1, [sp, #-16]!');
    if AShape = 'D' then
      EmitCallSym('_DynArrayAddRef')
    else
      EmitCallSym('_ClassAddRef');
    Self.Emit(#9'ldr x1, [sp], #16');
    EmitLoadSlot('x0', StrTransSlot(TransTop + TransN));
    TransShapes := TransShapes + AShape;
    Inc(TransN);
    FStrTransTop := TransTop + TransN;
  end;

begin
  HoldResult := False;
  LastMayCall := AArgs.Count - 1;
  while (LastMayCall >= 0) and
        not ExprMayCall(TASTExpr(AArgs.Items[LastMayCall])) do
    LastMayCall := LastMayCall - 1;
  PreMark := FPreNodes.Count;
  LateArgs := TObjectList.Create(False);
  LatePos := TList<Int>.Create();
  SetLength(RecH, AArgs.Count);
  for I := 0 to AArgs.Count - 1 do
    RecH[I] := -1;
  RecOpndTop := FOpndTop;
  { a constructor's deferred allocation, captured now -- a constructor call
    among the arguments sets its own }
  if FCtorAllocPending and not ASelfPushed then
    InternalError('constructor call whose receiver was not pushed', nil);
  CtorAlloc := ASelfPushed and FCtorAllocPending;
  CtorAllocated := False;
  CtorClass := nil;
  CtorSym := '';
  CtorLine := 0;
  CtorSlot := '';
  if CtorAlloc then
  begin
    CtorClass := FCtorAllocClass;
    CtorSym := FCtorAllocSym;
    CtorLine := FCtorAllocLine;
    CtorSlot := FCtorAllocSlot;
    FCtorAllocPending := False;
    FCtorAllocClass := nil;
  end;
  { an indirect call's target slot, captured now -- a closure call among the
    arguments re-sets FIndirectSlot for itself }
  IndSlot := '';
  if AVirtSlot = VIRT_INDIRECT then
    IndSlot := FIndirectSlot;
  NInt := 0;
  NFloat := 0;
  StackOff := 0;
  if ADecl = nil then
    InternalError('call to ''' + AName + ''' with no resolved routine (the ' +
      'front end resolves every call it lets through)', nil);
  { a method receiver was pushed by the caller BEFORE this call: it is the
    first int-class value, popped last into x0 }
  if ASelfPushed then
    NInt := 1;
  { Outgoing stack-arg area: args past the register files, and ALL
    variadic anonymous args (Apple divergence — Linux AAPCS64 would
    continue the register sequence).  Apple packs stack args to natural
    size with the C default promotions; the area is allocated BEFORE the
    argument pushes so its offsets stay fixed during the pop walk. }
  StackArea := ComputeStackArgAreaEx(ADecl, AArgs, ASelfPushed, LitBase,
    TransBase, RecBase);
  TransN := 0;
  TransTop := FStrTransTop;
  TransShapes := '';
  LitOff := 0;
  RecOff := 0;
  if StackArea > 0 then
  begin
    { The outgoing area must sit BELOW every pushed eval slot, because the pop
      walk pops a contiguous LIFO run and the memory-class / transient offsets
      are all measured from sp with those slots still pushed.

      A method receiver, though, was already pushed by our CALLER (ASelfPushed)
      — before we got here.  Reserving underneath it would leave the area
      wedged BETWEEN Self and the argument pushes, so the final pop would read
      the reserved gap instead of Self, and the transient stash offset would
      land on Self's slot and clobber it.  That is exactly what happened for
      `Result.Add(GDrivers[I].Name())`: Add got raw stack content as Self
      (macOS arm64 on-device crash, 2026-07-23) — a nested call returning an
      ARC'd string is what makes the area non-zero in the first place.

      Re-seat the receiver: pop it, reserve, push it back.  The run is then
      contiguous again and every existing offset stays correct. }
    if ASelfPushed then
      EmitPopTo('x9');
    EmitAddSubImm('sub', 'sp', 'sp', StackArea);
    if ASelfPushed then
      Self.Emit(#9'str x9, [sp, #-16]!');
  end;
  { Evaluate args left-to-right onto the stack (calls inside an argument
    cannot clobber earlier args), floats as their 8-byte bit pattern.
    Integer and float args consume INDEPENDENT register sequences
    (x0.. / d0..) per AAPCS64.  Each pushed 8-byte value records its
    final register up front; the pop walk restores in reverse order. }
  PopRegs := TStringList.Create();
  try
    if ASelfPushed then
      PopRegs.Add('x0');
    { Nested-routine capture args (leg 17): prepend one pointer arg per var the
      callee captures, BEFORE the normal args, so they occupy the leading
      integer registers (x0..).  For each captured name — if it is itself
      captured in THIS (caller) frame, forward the caller's '_cap.' pointer;
      else if a caller local, take its slot address; else a global address.
      A captured method Self forwards the caller's Self address.  Mirrors x86-64
      EmitCall (:18243-18264). }
    if (ADecl.CapturedVars <> nil) and (ADecl.CapturedVars.Count > 0) then
    begin
      if ASelfPushed then
        InternalError('capture args on a receiver call (only nested routines capture, and a type with methods cannot be declared inside a routine)', nil);
      for I := 0 to ADecl.CapturedVars.Count - 1 do
      begin
        if IsCaptured(ADecl.CapturedVars.Strings[I]) then
          EmitLoadSlot('x0', '_cap.' + ADecl.CapturedVars.Strings[I])
        else if SameText(ADecl.CapturedVars.Strings[I], 'Self') then
          EmitSlotAddr('x0', 'Self')
        else
          EmitSlotAddr('x0', ADecl.CapturedVars.Strings[I]);
        EmitPushX0();
        { past x7 a capture pointer goes to the outgoing area, ahead of the
          normal arguments -- the callee prologue reads it from there }
        PopRegs.Add(Self.NextIntArgDest(NInt, StackOff));
      end;
    end;
    for I := 0 to AArgs.Count - 1 do
    begin
      Arg := TASTExpr(AArgs.Items[I]);
      if (I < ADecl.Params.Count) and
         TMethodParam(ADecl.Params.Items[I]).IsOpenArray then
      begin
        { open array: push (data ptr, high) as two int-class values.  Each
          half takes the next integer register, or else the next 8-byte slot
          of the outgoing area -- the two may split across x7 and the stack,
          which is how the callee prologue reads them back }
        if IsOALitBlock(Arg) then
        begin
          { materialise the element block in the pre-reserved literal
            park area.  The block's address is ABSOLUTE (sp moves as
            later args push, the block does not), computed against the
            CURRENT sp: park base sits PopRegs.Count*16 above it. }
          ESz := TOpenArrayTypeDesc(
            TMethodParam(ADecl.Params.Items[I]).ResolvedType)
            .ElementType.RawSize();
          N := TArrayLiteralExpr(Arg).Elements.Count;
          if TArrayLiteralExpr(Arg).IsConstArray then
          begin
            { 'array of const': each element is a 16-byte TVarRec (VType byte
              at +0, VValue at +8).  Borrow semantics — strings/objects stored
              without an AddRef; a double is heap-boxed (a PDouble in the slot)
              since it does not fit the integer value slot.  Mirrors x86-64
              EmitConstArrayLiteral. }
            for K := 0 to N - 1 do
              EmitConstArrayElemToVarRec(
                TASTExpr(TArrayLiteralExpr(Arg).Elements.Items[K]),
                PopRegs.Count * 16 + LitBase + LitOff + K * 16);
          end
          else
          for K := 0 to N - 1 do
          begin
            ElT := TOpenArrayTypeDesc(
              TMethodParam(ADecl.Params.Items[I]).ResolvedType).ElementType;
            if (ElT <> nil) and (ElT.Kind in [tyDouble, tySingle]) then
            begin
              { a float element is evaluated as a float -- a literal, an
                operator or a call has no integer form ([1.0, 2.0] was
                refused, [D * 2] stored garbage, [-D] stored -2D) -- and
                narrowed for a Single block }
              Self.EmitExprToD0As(
                TASTExpr(TArrayLiteralExpr(Arg).Elements.Items[K]),
                ElT.Kind = tySingle);
              EmitAddSubImm('add', 'x9', 'sp',
                PopRegs.Count * 16 + LitBase + LitOff + K * ESz);
              if ElT.Kind = tySingle then
              begin
                Self.Emit(#9'fcvt s0, d0');
                Self.Emit(#9'str s0, [x9]');
              end
              else
                Self.Emit(#9'str d0, [x9]');
              Continue;
            end;
            Self.EmitExprToX0(
              TASTExpr(TArrayLiteralExpr(Arg).Elements.Items[K]));
            if ArcExprOwnsRef(
                 TASTExpr(TArrayLiteralExpr(Arg).Elements.Items[K])) then
            begin
              { an owned transient element (['-o', MakeName(1)]): the literal
                BORROWS it for the call, so it parks for one post-call
                release like an owned string argument }
              ElT := TASTExpr(TArrayLiteralExpr(Arg).Elements.Items[K]).ResolvedType;
              if (ElT <> nil) and ElT.IsString() then
                TransShapes := TransShapes + '1'
              else if (ElT <> nil) and (ElT.Kind = tyClass) then
                TransShapes := TransShapes + 'C'
              else if (ElT <> nil) and (ElT.Kind = tyDynArray) then
                TransShapes := TransShapes + 'D'
              else
                { an interface, record or closure literal is a temporary
                  dynamic array (OALitNeedsDynArray), never a block }
                InternalError('owned transient of this type in an ' +
                  'open-array literal block', Arg);
              EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
              UnwParkOpen(TransTop + TransN);
              Inc(TransN);
              FStrTransTop := TransTop + TransN;
            end
            else if ArcExprIsUnownedStrTransient(
                      TASTExpr(TArrayLiteralExpr(Arg).Elements.Items[K])) then
            begin
              { an rc=0 string transient (['f', 'a' + S]) is pinned for the
                call and released after it, as an rc=0 const string
                argument is (shape '0').  Stored unpinned, nothing owned it:
                a callee that took and dropped a reference (Comp := AData;
                Comp := ...) took it 0 -> 1 -> 0 and freed it while the
                literal still pointed at it, and otherwise it leaked. }
              EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
              UnwParkOpen(TransTop + TransN);
              EmitCallSym('_StringAddRef');
              EmitLoadSlot('x0', StrTransSlot(TransTop + TransN));
              TransShapes := TransShapes + '0';
              Inc(TransN);
              FStrTransTop := TransTop + TransN;
            end;
            EmitAddSubImm('add', 'x9', 'sp',
              PopRegs.Count * 16 + LitBase + LitOff + K * ESz);
            case ESz of
              1: Self.Emit(#9'strb w0, [x9]');
              2: Self.Emit(#9'strh w0, [x9]');
              4: Self.Emit(#9'str w0, [x9]');
            else
              Self.Emit(#9'str x0, [x9]');
            end;
          end;
          EmitAddSubImm('add', 'x0', 'sp',
            PopRegs.Count * 16 + LitBase + LitOff);
          EmitPushX0();
          PopRegs.Add(Self.NextIntArgDest(NInt, StackOff));
          EmitIntLiteral('x0', N - 1);
          EmitPushX0();
          PopRegs.Add(Self.NextIntArgDest(NInt, StackOff));
          LitOff := LitOff + AlignTo(N * ESz, 8);
        end
        else if (Arg.ResolvedType <> nil) and
                (Arg.ResolvedType.Kind = tyStaticArray) then
        begin
          { static array: storage address + compile-time high (0-rebased).
            Any static-array expression -- a variable (incl. a var, by-value
            or captured parameter), a const array, a field (C.A), an element
            (M[1], RS[1].A), P^.A, or a call result (its per-site buffer). }
          EmitArrayStorageAddr(Arg);
          EmitPushX0();
          PopRegs.Add(Self.NextIntArgDest(NInt, StackOff));
          EmitIntLiteral('x0',
            TStaticArrayTypeDesc(Arg.ResolvedType).HighBound -
            TStaticArrayTypeDesc(Arg.ResolvedType).LowBound);
          EmitPushX0();
          PopRegs.Add(Self.NextIntArgDest(NInt, StackOff));
        end
        else if (Arg.ResolvedType <> nil) and
                (Arg.ResolvedType.Kind = tyDynArray) then
        begin
          { dyn array coerced to open array: data ptr + (length - 1).  An
            owned transient (Sum(MakeArr())) parks for one post-call release
            (shape 'D') -- the open array only borrows the data }
          Self.EmitExprToX0(Arg);
          if ArcExprOwnsRef(Arg) then
          begin
            EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
            UnwParkOpen(TransTop + TransN);
            TransShapes := TransShapes + 'D';
            Inc(TransN);
            FStrTransTop := TransTop + TransN;
          end
          else
            PinBorrowed('D');
          EmitPushX0();
          PopRegs.Add(Self.NextIntArgDest(NInt, StackOff));
          Self.Emit(#9'ldr x0, [sp]');
          EmitCallSym('_DynArrayLength');
          Self.Emit(#9'sub x0, x0, #1');
          EmitPushX0();
          PopRegs.Add(Self.NextIntArgDest(NInt, StackOff));
        end
        else if (Arg is TIdentExpr) and (Arg.ResolvedType <> nil) and
                (Arg.ResolvedType.Kind = tyOpenArray) then
        begin
          { forwarding an open-array param: both slots pass through }
          EmitLoadSlot('x0', TIdentExpr(Arg).Name);
          EmitPushX0();
          PopRegs.Add(Self.NextIntArgDest(NInt, StackOff));
          EmitLoadSlot('x0', TIdentExpr(Arg).Name + '.high');
          EmitPushX0();
          PopRegs.Add(Self.NextIntArgDest(NInt, StackOff));
        end
        else
          { the semantic pass binds an open-array formal only to a literal,
            a static array, a dynamic array or an open-array parameter }
          InternalError('open-array argument from this expression', Arg);
      end
      else if (I < ADecl.Params.Count) and
         TMethodParam(ADecl.Params.Items[I]).IsVarParam then
      begin
        { var/out param: pass the lvalue's address.  A var param handed
          straight through to another var param forwards the address it
          already holds; a field lvalue (CD.Field) passes the field's
          address computed from its owning record/instance.  Ahead of an
          argument that may call, a path's parts are read now and the
          address formed after the last argument (PreEvalVarParts). }
        if (I < LastMayCall) and not (Arg is TIdentExpr) then
        begin
          Self.PreEvalVarParts(Arg, False);
          LateArgs.Add(Arg);
          LatePos.Add(PopRegs.Count);
          Self.Emit(#9'mov x0, xzr');
        end
        else
          EmitVarArgAddrToX0(Arg);
        EmitPushX0();
        if NInt >= 8 then
        begin
          { 9th+ var arg: the address goes to the outgoing stack area —
            the callee prologue reads it from [x29, #16+off] }
          StackOff := AlignTo(StackOff, 8);
          PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
          StackOff := StackOff + 8;
        end
        else
        begin
          PopRegs.Add('x' + IntToStr(NInt));
          Inc(NInt);
        end;
      end
      else if (Arg.ResolvedType <> nil) and
         (Arg.ResolvedType.Kind = tyRecord) then
      begin
        Shape := RecReturnShape(TRecordTypeDesc(Arg.ResolvedType));
        { a C callee: the shapes below follow AAPCS64 -- any non-HFA record
          of at most 16 bytes travels as its memory image in x registers
          (float fields included: only an HFA uses the fp registers), an HFA
          in d/s registers, and a larger record as the address of a private
          copy the callee may scribble on (shape 0 below).  A spilled HFA
          and the arguments after it follow the external stack rules
          (ExtStackAlign). }
        if IsRecordCallArg(Arg) then
        begin
          { record-CALL argument (Foo(MakeRec(x))): the value has no lvalue
            slot.  Materialise it into a scratch buffer in the RecBase
            region — a fixed sp-relative home BELOW the arg-push slots, so
            the nested call's stack traffic and the later arg pushes cannot
            collide with it.  Register-returned shapes (1/2/HFA) store their
            result into the buffer; shape 0 (>16B, x8/memory return) needs
            an x8 destination address and stays an honest hole for now. }
          if Shape = 0 then
          begin
            { >16B return: the callee writes through x8, so hand it THIS
              buffer as its indirect-result destination, then pass the
              buffer's ADDRESS as the argument — the same >16B argument
              convention the lvalue case below uses.  Offsets are measured
              before this argument's own push, exactly like the register-
              returned shapes further down.  Mirrors x86-64's akRecCall
              hoist, which likewise materialises the sret buffer in the
              region below the argument slots. }
            EmitRecCallDispatch(Arg, '',
              PopRegs.Count * 16 + RecBase + RecOff);
            EmitAddSubImm('add', 'x0', 'sp',
              PopRegs.Count * 16 + RecBase + RecOff);
            RecH[I] := UnwRecArgOpen(Arg);
            EmitPushX0();
            if NInt >= 8 then
            begin
              StackOff := AlignTo(StackOff, 8);
              PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
              StackOff := StackOff + 8;
            end
            else
            begin
              PopRegs.Add('x' + IntToStr(NInt));
              Inc(NInt);
            end;
            RecOff := RecOff + AlignTo(Arg.ResolvedType.RawSize(), 16);
            Continue;
          end;
          EmitRecCallDispatch(Arg, '');   { result in x0 / x0:x1 / d0.. }
          { buffer address: sp + (still-pushed eval slots) + RecBase + off }
          EmitAddSubImm('add', 'x9', 'sp',
            PopRegs.Count * 16 + RecBase + RecOff);
          EmitRecRegsStore(Shape, Arg.ResolvedType.RawSize());
          EmitAddSubImm('add', 'x0', 'sp',
            PopRegs.Count * 16 + RecBase + RecOff);
          RecH[I] := UnwRecArgOpen(Arg);
          { now push the buffer's contents per shape, exactly like an
            lvalue record — the buffer address is re-derived each time
            because intervening pushes move sp but not the buffer }
          case Shape of
            1:
            begin
              EmitAddSubImm('add', 'x0', 'sp',
                PopRegs.Count * 16 + RecBase + RecOff);
              Self.Emit(#9'ldr x0, [x0]');
              EmitPushX0();
              if NInt >= 8 then
              begin
                StackOff := AlignTo(StackOff, 8);
                PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
                StackOff := StackOff + 8;
              end
              else
              begin
                PopRegs.Add('x' + IntToStr(NInt));
                Inc(NInt);
              end;
            end;
            2:
            begin
              if NInt >= 7 then
              begin
                EmitAddSubImm('add', 'x9', 'sp',
                  PopRegs.Count * 16 + RecBase + RecOff);
                StackOff := AlignTo(StackOff, 8);
                Self.Emit(#9'ldr x0, [x9]');
                EmitPushX0();
                PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
                StackOff := StackOff + 8;
                EmitAddSubImm('add', 'x9', 'sp',
                  (PopRegs.Count) * 16 + RecBase + RecOff);
                Self.Emit(#9'ldr x0, [x9, #8]');
                EmitPushX0();
                PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
                StackOff := StackOff + 8;
              end
              else
              begin
                EmitAddSubImm('add', 'x9', 'sp',
                  PopRegs.Count * 16 + RecBase + RecOff);
                Self.Emit(#9'ldr x0, [x9]');
                EmitPushX0();
                PopRegs.Add('x' + IntToStr(NInt));
                EmitAddSubImm('add', 'x9', 'sp',
                  (PopRegs.Count) * 16 + RecBase + RecOff);
                Self.Emit(#9'ldr x0, [x9, #8]');
                EmitPushX0();
                PopRegs.Add('x' + IntToStr(NInt + 1));
                NInt := NInt + 2;
              end;
            end;
          else
            if (NFloat + HfaCount(Shape) > 8) and ADecl.IsExternal then
            begin
              { a C callee: the HFA is copied to the stack as its memory
                image and no later fp argument goes in a register }
              StackOff := AlignTo(StackOff, ExtStackAlign(HfaStride(Shape)));
              for K := 0 to HfaCount(Shape) - 1 do
              begin
                EmitAddSubImm('add', 'x9', 'sp',
                  PopRegs.Count * 16 + RecBase + RecOff);
                EmitHfaLaneToX0(Shape, K, True);
                EmitPushX0();
                PopRegs.Add(Format('m%d_%d', [StackOff, HfaStride(Shape)]));
                StackOff := StackOff + HfaStride(Shape);
              end;
              StackOff := AlignTo(StackOff, ExtStackAlign(HfaStride(Shape)));
              NFloat := 8;
            end
            else if NFloat + HfaCount(Shape) > 8 then
              for K := 0 to HfaCount(Shape) - 1 do
              begin
                EmitAddSubImm('add', 'x9', 'sp',
                  PopRegs.Count * 16 + RecBase + RecOff);
                StackOff := AlignTo(StackOff, 8);
                EmitHfaLaneToX0(Shape, K, True);
                EmitPushX0();
                PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
                StackOff := StackOff + 8;
              end
            else
            begin
              for K := 0 to HfaCount(Shape) - 1 do
              begin
                EmitAddSubImm('add', 'x9', 'sp',
                  PopRegs.Count * 16 + RecBase + RecOff);
                EmitHfaLaneToX0(Shape, K, False);
                EmitPushX0();
                PopRegs.Add(HfaReg(Shape, NFloat + K));
              end;
              NFloat := NFloat + HfaCount(Shape);
            end;
          end;
          RecOff := RecOff + AlignTo(Arg.ResolvedType.RawSize(), 16);
        end
        else
        case Shape of
          0:
          begin
            { >16B: pass the lvalue address (the callee memcpies into its own
              slot at entry).  EmitRecAddrToX0 handles ident/subscript/field
              lvalues uniformly — Specs[I] included.  Overflow (leg 29): the
              address travels in an 8-byte stack slot. }
            EmitRecAddrToX0(Arg);
            if ADecl.IsExternal then
            begin
              { a C callee owns the memory it is handed: pass the address of
                a private copy in the RecBase region, never the variable }
              Self.Emit(#9'mov x1, x0');
              EmitAddSubImm('add', 'x0', 'sp',
                PopRegs.Count * 16 + RecBase + RecOff);
              EmitIntLiteral('x2', Arg.ResolvedType.RawSize());
              EmitCallSym('memcpy');
              EmitAddSubImm('add', 'x0', 'sp',
                PopRegs.Count * 16 + RecBase + RecOff);
              RecOff := RecOff + AlignTo(Arg.ResolvedType.RawSize(), 16);
            end;
            EmitPushX0();
            if NInt >= 8 then
            begin
              StackOff := AlignTo(StackOff, 8);
              PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
              StackOff := StackOff + 8;
            end
            else
            begin
              PopRegs.Add('x' + IntToStr(NInt));
              Inc(NInt);
            end;
          end;
          1:
          begin
            EmitRecAddrToX0(Arg);
            Self.Emit(#9'ldr x0, [x0]');
            EmitPushX0();
            if NInt >= 8 then
            begin
              StackOff := AlignTo(StackOff, 8);
              PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
              StackOff := StackOff + 8;
            end
            else
            begin
              PopRegs.Add('x' + IntToStr(NInt));
              Inc(NInt);
            end;
          end;
          2:
          begin
            EmitRecAddrToX0(Arg);
            Self.Emit(#9'mov x9, x0');
            if NInt >= 7 then
            begin
              { whole 16B aggregate on the stack — two eightbytes }
              StackOff := AlignTo(StackOff, 8);
              Self.Emit(#9'ldr x0, [x9]');
              EmitPushX0();
              PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
              StackOff := StackOff + 8;
              Self.Emit(#9'ldr x0, [x9, #8]');
              EmitPushX0();
              PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
              StackOff := StackOff + 8;
            end
            else
            begin
              Self.Emit(#9'ldr x0, [x9]');
              EmitPushX0();
              PopRegs.Add('x' + IntToStr(NInt));
              Self.Emit(#9'ldr x0, [x9, #8]');
              EmitPushX0();
              PopRegs.Add('x' + IntToStr(NInt + 1));
              NInt := NInt + 2;
            end;
          end;
        else
          { HFA of HfaCount(Shape) lanes in d/s(NFloat).. — address computed
            once into x9 (a subscript index is not re-evaluated).  Overflow
            (leg 29): all lanes travel as consecutive 8-byte stack slots. }
          EmitRecAddrToX0(Arg);
          Self.Emit(#9'mov x9, x0');
          if (NFloat + HfaCount(Shape) > 8) and ADecl.IsExternal then
          begin
            { a C callee: memory image on the stack, no later fp register }
            StackOff := AlignTo(StackOff, ExtStackAlign(HfaStride(Shape)));
            for K := 0 to HfaCount(Shape) - 1 do
            begin
              EmitHfaLaneToX0(Shape, K, True);
              EmitPushX0();
              PopRegs.Add(Format('m%d_%d', [StackOff, HfaStride(Shape)]));
              StackOff := StackOff + HfaStride(Shape);
            end;
            StackOff := AlignTo(StackOff, ExtStackAlign(HfaStride(Shape)));
            NFloat := 8;
          end
          else if NFloat + HfaCount(Shape) > 8 then
            for K := 0 to HfaCount(Shape) - 1 do
            begin
              StackOff := AlignTo(StackOff, 8);
              EmitHfaLaneToX0(Shape, K, True);
              EmitPushX0();
              PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
              StackOff := StackOff + 8;
            end
          else
          begin
            for K := 0 to HfaCount(Shape) - 1 do
            begin
              EmitHfaLaneToX0(Shape, K, False);
              EmitPushX0();
              PopRegs.Add(HfaReg(Shape, NFloat + K));
            end;
            NFloat := NFloat + HfaCount(Shape);
          end;
        end;
      end
      else if IsIntfArg(ADecl, I, Arg) then
      begin
        { fat pointer: obj + itab in two consecutive int registers.
          The callee makes its own co-owning copy (by-value retains in
          the prologue), so the caller passes a borrow. }
        { any interface source (variable, field, element, P^, call result,
          class narrowing) through the shared pair lowering.  An OWNED obj
          half (a call result) is parked for one post-call release, the
          class-transient rule (shape 'C'); a borrowed one is passed as is. }
        if I < ADecl.Params.Count then
          IntfT := TMethodParam(ADecl.Params.Items[I]).ResolvedType
        else
          IntfT := Arg.ResolvedType;
        if EmitIntfPairToX0X1(Arg, IntfT) then
        begin
          Self.Emit(#9'str x1, [sp, #-16]!');
          EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
          UnwParkOpen(TransTop + TransN);
          Self.Emit(#9'ldr x1, [sp], #16');
          TransShapes := TransShapes + 'C';
          Inc(TransN);
          FStrTransTop := TransTop + TransN;
        end
        else
          PinBorrowed('C');
        { obj then itab, matching the PopRegs order (pops run in reverse) }
        EmitPushX0();
        Self.Emit(#9'str x1, [sp, #-16]!');
        if NInt >= 7 then
        begin
          { whole fat pointer on the stack — obj then itab, two eightbytes }
          StackOff := AlignTo(StackOff, 8);
          PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
          StackOff := StackOff + 8;
          PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
          StackOff := StackOff + 8;
        end
        else
        begin
          PopRegs.Add('x' + IntToStr(NInt));
          PopRegs.Add('x' + IntToStr(NInt + 1));
          NInt := NInt + 2;
        end;
      end
      else if (Arg.ResolvedType <> nil) and
              (Arg.ResolvedType.Kind = tyString) then
      begin
        { the callee owns its copy (by-value params retain in the callee
          prologue; const params borrow), so the caller passes a BORROWED
          pointer.  Caller-side disposal by shape: rc=1 parks for ONE
          post-call release (also for const params); rc=0 parks only for
          const params (pin: AddRef+Release) — a by-value rc=0 arg is
          freed by the callee pair and must NOT be touched again.

          A BORROWED aliasable source (a const/by-value/var param read, a
          global, an implicit-Self field, or a captured local) handed to a
          formal string param must be PINNED: _StringAddRef BEFORE the call,
          _StringRelease AFTER (shape 'P').  Without the pin the callee's
          by-value entry-retain/exit-release pair could drop the borrowed
          source one too many and free it mid-call — the macOS arm64
          FFrame.TryGetValue(const AName) over-release cascade, 2026-07-24.
          x86-64 (ConstStrShape) and QBE (ConstArgMode) both pin this case;
          arm64 previously did not.  A variadic string arg (no formal param)
          has no callee retain/release pair, so it is never pinned. }
        Self.EmitExprToX0(Arg);
        EmitPushX0();
        if ArcExprOwnsRef(Arg) then
        begin
          EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
          UnwParkOpen(TransTop + TransN);
          TransShapes := TransShapes + '1';
          Inc(TransN);
          FStrTransTop := TransTop + TransN;
        end
        else if ArcExprIsUnownedStrTransient(Arg) and
                (I < ADecl.Params.Count) and
                TMethodParam(ADecl.Params.Items[I]).IsConstParam then
        begin
          EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
          UnwParkOpen(TransTop + TransN);
          { PIN NOW, before the call (BUG-20260725-arm64-const-str-param-alias).
            A callee that stores its const parameter into a local retains it and
            releases that local at scope exit; at rc=0 the cycle reaches zero
            and frees OUR transient mid-call, so the old post-call AddRef+Release
            operated on a freed, reused block ("_StringRelease corrupted header"
            from sysutils.ExpandFileName's `Base := APath`).  Pinned, the callee
            cycles 1 -> 2 -> 1 and the bare release after the call disposes it
            exactly once — the same rule shapes 'P', the closure call and the
            property setter already follow. }
          EmitCallSym('_StringAddRef');
          TransShapes := TransShapes + '0';
          Inc(TransN);
          FStrTransTop := TransTop + TransN;
        end
        else if (I < ADecl.Params.Count) and
                Self.IsPinnedBorrowedStrArg(Arg,
                  Self.ParamsHaveVarString(ADecl.Params)) then
        begin
          EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
          UnwParkOpen(TransTop + TransN);
          { pin NOW (value still in x0), before the call consumes it }
          EmitCallSym('_StringAddRef');
          TransShapes := TransShapes + 'P';
          Inc(TransN);
          FStrTransTop := TransTop + TransN;
        end;
        if (ADecl.IsVarArgs and (I >= ADecl.Params.Count)) or (NInt >= 8) then
        begin
          StackOff := AlignTo(StackOff, 8);
          PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
          StackOff := StackOff + 8;
        end
        else
        begin
          PopRegs.Add('x' + IntToStr(NInt));
          Inc(NInt);
        end;
      end
      else if FloatArgIsFloatClass(ADecl, I, Arg) then
      begin
        IsVariadicArg := ADecl.IsVarArgs and (I >= ADecl.Params.Count);
        Self.EmitExprToD0As(Arg, FloatArgIsSingle(ADecl, I, Arg));
        Self.Emit(#9'fmov x0, d0');
        EmitPushX0();
        if (not IsVariadicArg) and (NFloat >= 8) and ADecl.IsExternal and
           FloatArgIsSingle(ADecl, I, Arg) then
        begin
          { a fixed Single on a C callee's stack is its 4-byte value (Darwin
            packs it at 4, AAPCS64 gives it the low half of an 8-byte slot);
            the pushed word is the double pattern, so narrow it again }
          EmitPopTo('x0');
          Self.Emit(#9'fmov d0, x0');
          Self.Emit(#9'fcvt s0, d0');
          Self.Emit(#9'fmov w0, s0');
          EmitPushX0();
          StackOff := AlignTo(StackOff, ExtStackAlign(4));
          PopRegs.Add(Format('m%d_%d', [StackOff, 4]));
          StackOff := StackOff + ExtStackAlign(4);
        end
        else if IsVariadicArg or (NFloat >= 8) then
        begin
          { variadic floats promote to double (8 bytes) }
          StackOff := AlignTo(StackOff, 8);
          PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
          StackOff := StackOff + 8;
        end
        else if FloatArgIsSingle(ADecl, I, Arg) then
        begin
          PopRegs.Add('s' + IntToStr(NFloat));
          Inc(NFloat);
        end
        else
        begin
          PopRegs.Add('d' + IntToStr(NFloat));
          Inc(NFloat);
        end;
      end
      else if IsInlineBytesAgg(Arg.ResolvedType) then
      begin
        { by-value JUMBO set arg: pass the ADDRESS of a bitmap in ONE integer
          register; the callee copies it (prologue pass 2).  The value is
          snapshotted into a per-site frame slot first: a later argument may
          change the variable it comes from. }
        JTmp := '__jarg.n' + IntToStr(FJArgN);
        FJArgN := FJArgN + 1;
        if not FFrame.ContainsKey(JTmp) then
          AddLocal(JTmp, Arg.ResolvedType.RawSize());
        EmitInlineBytesAddr(Arg);                { source bytes address }
        Self.Emit(#9'mov x1, x0');
        EmitSlotAddr('x0', JTmp);
        EmitIntLiteral('x2', Arg.ResolvedType.RawSize());
        EmitCallSym('memcpy');
        EmitSlotAddr('x0', JTmp);
        EmitPushX0();
        if (ADecl.IsVarArgs and (I >= ADecl.Params.Count)) or (NInt >= 8) then
        begin
          StackOff := AlignTo(StackOff, 8);
          PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
          StackOff := StackOff + 8;
        end
        else
        begin
          PopRegs.Add('x' + IntToStr(NInt));
          Inc(NInt);
        end;
      end
      else if IsMethodPtrType(Arg.ResolvedType) or
              ((I < ADecl.Params.Count) and
               IsMethodPtrType(TMethodParam(ADecl.Params.Items[I]).ResolvedType)) then
      begin
        { closure / method-pointer arg (nil and @Obj.M included -- the
          PARAMETER says the slot is fat): pass the ADDRESS of the 16-byte
          value in ONE integer register; the callee copies it (prologue pass
          2).  The source lowering is the one every consumer shares; an owned
          value (a 'reference to' call result) is released at the statement
          end, the callee having borrowed it. }
        IsVariadicArg := ADecl.IsVarArgs and (I >= ADecl.Params.Count);
        if I < ADecl.Params.Count then
          FatParTy := TMethodParam(ADecl.Params.Items[I]).ResolvedType
        else
          FatParTy := Arg.ResolvedType;
        if EmitFatSourceAddrToX0(Arg, FatParTy) then
        begin
          if ArcTypeIsRefClosure(FatParTy) then
            DeferAggRelease(FatParTy)
          else
            DeferAggRelease(Arg.ResolvedType);
        end;
        EmitPushX0();
        if IsVariadicArg or (NInt >= 8) then
        begin
          StackOff := AlignTo(StackOff, 8);
          PopRegs.Add(Format('m%d_%d', [StackOff, 8]));
          StackOff := StackOff + 8;
        end
        else
        begin
          PopRegs.Add('x' + IntToStr(NInt));
          Inc(NInt);
        end;
      end
      else if IsIntFam(Arg.ResolvedType) or (Arg is TIntLiteral) or
              (Arg is TNilLiteral) or
              ((Arg.ResolvedType <> nil) and
               (Arg.ResolvedType.Kind in [tyPChar, tyPointer,
                                          tyClass, tyProcedural, tyDynArray,
                                          tyMetaClass])) or
              { A small set is a bitmask that lives in ONE integer register,
                so it passes exactly like an integer (IsUnsignedIntA64 already
                classes it unsigned).  A JUMBO set is a byte-array bitmap with
                its own ABI and is still a hole — the same split the local-var
                gate makes.  Without this, any call taking a set argument was
                unreachable on arm64 (e.g. AssertRunsOn(AllBackends, ...) in
                cp.test.e2e.base, which blocked the whole e2e test runner). }
              ((Arg.ResolvedType <> nil) and
               (Arg.ResolvedType.Kind = tySet) and
               not TSetTypeDesc(Arg.ResolvedType).IsJumbo()) then
      begin
        { A dyn-array argument is an 8-byte ref-counted data pointer.  The callee
          owns its copy (a by-value dyn-array param retains in the prologue; a
          const param borrows), so the caller passes a BORROWED pointer — the
          same single-register pass as a class/pointer arg.  An owned-transient
          dyn-array arg — a function returning a dyn-array passed straight to a
          call — is parked for one post-call release (shape 'D'), as an owned
          class is (shape 'C'); without it every such call leaked the whole
          array (BUG-20261011-owned-dynarray-arg-leak).  A fat proc (method-ptr / closure) is
          handled by the IsMethodPtrType arm above; only a PLAIN proc pointer
          reaches here. }
        IsVariadicArg := ADecl.IsVarArgs and (I >= ADecl.Params.Count);
        Self.EmitExprToX0(Arg);
        EmitPushX0();
        if (Arg.ResolvedType <> nil) and
           (Arg.ResolvedType.Kind = tyClass) and ArcExprOwnsRef(Arg) then
        begin
          { owned class transient: the callee borrows it — park the +1
            for one post-call release (shape 'C') }
          EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
          UnwParkOpen(TransTop + TransN);
          TransShapes := TransShapes + 'C';
          Inc(TransN);
          FStrTransTop := TransTop + TransN;
        end
        else if (Arg.ResolvedType <> nil) and
                (Arg.ResolvedType.Kind = tyDynArray) and ArcExprOwnsRef(Arg) then
        begin
          EmitStoreSlot('x0', StrTransSlot(TransTop + TransN));
          UnwParkOpen(TransTop + TransN);
          TransShapes := TransShapes + 'D';
          Inc(TransN);
          FStrTransTop := TransTop + TransN;
        end
        else if (Arg.ResolvedType <> nil) and
                (Arg.ResolvedType.Kind = tyDynArray) then
          PinBorrowed('D')
        else if (Arg.ResolvedType <> nil) and
                (Arg.ResolvedType.Kind = tyClass) then
          PinBorrowed('C');
        if IsVariadicArg or (NInt >= 8) then
        begin
          if I < ADecl.Params.Count then
            ASz := StackParamSize(TMethodParam(ADecl.Params.Items[I]))
          else
            ASz := StackArgSize(Arg);
          StackOff := AlignTo(StackOff, ASz);
          PopRegs.Add(Format('m%d_%d', [StackOff, ASz]));
          StackOff := StackOff + ASz;
        end
        else
        begin
          PopRegs.Add('x' + IntToStr(NInt));
          Inc(NInt);
        end;
      end
      else
        { every value type kind has an arm above; C variadic extras are
          limited to scalars by ValidateVarArgsExtras }
        InternalError('call argument of this type', Arg);
    end;
    { the late var addresses, into their places in the pushed run }
    for I := 0 to LateArgs.Count - 1 do
    begin
      EmitVarArgAddrToX0(TASTExpr(LateArgs.Items[I]));
      Self.Emit(Format(#9'str x0, [sp, #%d]',
        [(PopRegs.Count - 1 - LatePos.Get(I)) * 16]));
    end;
    DropPreNodes(PreMark);
    if CtorAlloc then
    begin
      CtorAllocated := True;
      { Every argument is evaluated and parked: only now allocate the
        instance (a raising argument must find none to destroy), into the
        receiver's place -- the deepest of the pushed run -- and the slot
        the unwind tables cover while the constructor runs. }
      RecvOff := (PopRegs.Count - 1) * 16;
      if CtorClass = nil then
      begin
        Self.Emit(Format(#9'ldr x0, [sp, #%d]', [RecvOff]));
        EmitDynamicClassCreate(CtorLine);
      end
      else
        EmitStaticClassAlloc(CtorClass, CtorSym, CtorLine);
      Self.Emit(Format(#9'str x0, [sp, #%d]', [RecvOff]));
      EmitStoreSlot('x0', CtorSlot);
    end;
    { pop last-pushed-first into each value's pre-assigned register }
    for I := PopRegs.Count - 1 downto 0 do
    begin
      Reg := PopRegs.Strings[I];
      if Copy(Reg, 0, 1) = 'm' then
      begin
        { memory-class arg: the outgoing area sits ABOVE the still-pushed
          eval slots — I of them remain (16 bytes each) at pop time }
        EmitPopTo('x9');
        DecodeMemArg(Reg, StackOff, ASz);
        if ASz = 4 then
          Self.Emit(Format(#9'str w9, [sp, #%d]', [I * 16 + StackOff]))
        else
          Self.Emit(Format(#9'str x9, [sp, #%d]', [I * 16 + StackOff]));
      end
      else if Copy(Reg, 0, 1) = 'd' then
      begin
        EmitPopTo('x9');
        Self.Emit(Format(#9'fmov %s, x9', [Reg]));
      end
      else if Copy(Reg, 0, 1) = 's' then
      begin
        { Single arg: the stacked value is the DOUBLE bit pattern —
          rebuild d(N) and narrow into s(N) (same register, legal) }
        EmitPopTo('x9');
        Self.Emit(Format(#9'fmov d%s, x9', [Copy(Reg, 1, Length(Reg) - 1)]));
        Self.Emit(Format(#9'fcvt %s, d%s',
          [Reg, Copy(Reg, 1, Length(Reg) - 1)]));
      end
      else
        EmitPopTo(Reg);
    end;
  finally
    PopRegs.Free();
  end;
  if ASretDest <> '' then
    { record sret: the callee writes through x8 (set AFTER the arg pops —
      nothing below clobbers it before the call) }
    EmitSlotAddr('x8', ASretDest)
  else if ASretSpOff >= 0 then
    { same, for a caller scratch buffer that has no slot name: the offset was
      measured at OUR entry, and our outgoing-arg area is still subtracted
      here (the pop walk above restored only the eval slots), so add it back. }
    EmitAddSubImm('add', 'x8', 'sp', ASretSpOff + StackArea);
  if AVirtSlot = VIRT_INDIRECT then
  begin
    { through the procedural value's code word (EmitFatPtrCall) }
    EmitLoadSlot('x10', IndSlot);
    Self.Emit(#9'ldr x9, [x10]');
    Self.Emit(#9'blr x9');
  end
  else if AVirtSlot >= 0 then
  begin
    { virtual dispatch: vtable at instance[0]; slot 0 is the typeinfo
      back-pointer, so method slots start at +8 }
    Self.Emit(#9'ldr x9, [x0]');
    Self.Emit(Format(#9'ldr x9, [x9, #%d]', [(AVirtSlot + 1) * 8]));
    Self.Emit(#9'blr x9');
  end
  else
    Self.Emit(Format(#9'bl %s', [RoutineSym(ADecl, AName)]));
  { C ABI boundary: a C function returning a 32-bit int leaves the value
    in w0 ONLY — bits 32-63 of x0 are UNDEFINED per AAPCS64.  Blaise
    code consumes full x0, so normalise an external's sub-64-bit result
    to its declared width here.  Intermittent by nature (the garbage
    depends on the libSystem build and code path) — open()/stat() on the
    M1 misread as negative/huge; SMOKE_MAC_FILEIO_HANDOVER.md has the
    interposer proof.  Internal Blaise calls stay untouched: both sides
    are ours and already 64-bit-clean. }
  if (ADecl <> nil) and ADecl.IsExternal and
     (ADecl.ResolvedReturnType <> nil) and
     (ADecl.ResolvedReturnType.RawSize() < 8) then
    EmitNarrowX0(ADecl.ResolvedReturnType);
  { Re-widen the slot of every NARROW variable we passed by var/out.  The callee
    stored only the declared width — it must, since the target could be a 4-byte
    record field — but a variable's SLOT is 8 bytes and is read 64-bit, so its
    upper bytes are now stale.  Same family as the external-result narrowing just
    above: a value that is correct at its own width but wrong when widened.
    Only a plain slot needs it: a var-param forward holds an ADDRESS, a captured
    var lives behind '_cap.', and an implicit-Self field is not a slot at all —
    those three are exactly the cases EmitRecIdentAddr routes away from
    EmitSlotAddr (BUG-20260726-arm64-varparam-slot-not-rewidened). }
  NarrowFix := False;
  for I := 0 to AArgs.Count - 1 do
    if (I < ADecl.Params.Count) and
       TMethodParam(ADecl.Params.Items[I]).IsVarParam then
    begin
      Arg := TASTExpr(AArgs.Items[I]);
      if IsRewidenableVarSlot(Arg) then
        NarrowFix := True;
    end;
  if NarrowFix then
  begin
    EmitPushX0();                     { the call result must survive this }
    for I := 0 to AArgs.Count - 1 do
      if (I < ADecl.Params.Count) and
         TMethodParam(ADecl.Params.Items[I]).IsVarParam then
      begin
        Arg := TASTExpr(AArgs.Items[I]);
        if IsRewidenableVarSlot(Arg) then
          EmitNormaliseNarrowSlot(TIdentExpr(Arg).Name, Arg.ResolvedType);
      end;
    EmitPopTo('x0');
  end;
  { an owned result is this frame's while the arguments are released: a
    destructor may raise (a string's release cannot) }
  ResH := -1;
  for I := 0 to AArgs.Count - 1 do
    if IsRecordCallArg(TASTExpr(AArgs.Items[I])) and
       not RecretManagedClean(
             TRecordTypeDesc(TASTExpr(AArgs.Items[I]).ResolvedType)) then
      HoldResult := True;
  if HoldResult or (Pos('C', TransShapes) >= 0) or
     (Pos('D', TransShapes) >= 0) then
    if not ADecl.IsConstructor then
    begin
      if ASretSpOff >= 0 then
        ResH := UnwResultOpen(ADecl.ResolvedReturnType, ASretDest,
          ASretSpOff + StackArea)
      else
        ResH := UnwResultOpen(ADecl.ResolvedReturnType, ASretDest, -1);
    end;
  if TransN > 0 then
  begin
    { the call result must survive the releases -- ALL of its registers: a
      two-eightbyte record comes back in x0:x1 and an HFA in d0..d3.  Saving
      only x0/d0 let the release call clobber x1, so B := F(S + ...) with a
      16-byte record result got a garbage second half (TUuid.Parse with an
      owned-transient string argument). }
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');
    Self.Emit(#9'stp d0, d1, [sp, #-16]!');
    Self.Emit(#9'stp d2, d3, [sp, #-16]!');
    for I := 0 to TransN - 1 do
    begin
      { reload from the x29-relative park slot — stable across the arg pushes,
        the pop-walk, and the two result-preserving pushes above (the old
        sp-relative offset drifted with all three and freed the wrong string). }
      EmitLoadSlot('x0', StrTransSlot(TransTop + I));
      UnwParkClose(TransTop + I, Copy(TransShapes, I, 1));
      if Copy(TransShapes, I, 1) = 'C' then
      begin
        { owned class transient: one release drops the borrowed +1 }
        EmitCallSym('_ClassRelease');
        Continue;
      end;
      if Copy(TransShapes, I, 1) = 'D' then
      begin
        { owned dyn-array transient: likewise }
        EmitCallSym('_DynArrayRelease');
        Continue;
      end;
      { shapes '0' and 'P' both had their _StringAddRef emitted BEFORE the
        call, so this bare release just balances it.  Shape '1' (rc=1 owned
        transient) also lands here for its single release. }
      EmitCallSym('_StringRelease');
    end;
    Self.Emit(#9'ldp d2, d3, [sp], #16');
    Self.Emit(#9'ldp d0, d1, [sp], #16');
    Self.Emit(#9'ldp x0, x1, [sp], #16');
  end;
  { this call's park slots are free again for the next argument of an
    enclosing call }
  FStrTransTop := TransTop;
  { A record-CALL argument (Consume(MakeRec())) was materialised into a
    scratch buffer in the RecBase region and holds the producing call's
    references to its managed fields.  The callee only co-owns (by value) or
    borrows (const) them, so the caller releases them now -- they leaked
    before (x86-64's call-result temp cleanup).  The buffers are still in
    place: sp is back at the outgoing area's base, so buffer I sits at
    sp + RecBase + its offset, in argument order (lockstep with the sizing
    walk and the materialisation above). }
  RecOff := 0;
  RecSaved := False;
  for I := 0 to AArgs.Count - 1 do
  begin
    Arg := TASTExpr(AArgs.Items[I]);
    if (I < ADecl.Params.Count) and
       (TMethodParam(ADecl.Params.Items[I]).IsOpenArray or
        TMethodParam(ADecl.Params.Items[I]).IsVarParam) then
      Continue;
    if not IsRecordCallArg(Arg) then
      Continue;
    if not RecretManagedClean(TRecordTypeDesc(Arg.ResolvedType)) then
    begin
      if not RecSaved then
      begin
        { the call result survives in ALL its registers (see TransN above) }
        Self.Emit(#9'stp x0, x1, [sp, #-16]!');
        Self.Emit(#9'stp d0, d1, [sp, #-16]!');
        Self.Emit(#9'stp d2, d3, [sp, #-16]!');
        Self.Emit(#9'str x19, [sp, #-16]!');
        RecSaved := True;
      end;
      if (FUnw <> nil) and (RecH[I] >= 0) then
      begin
        FUnw.CloseRange(RecH[I], Lbl);
        if Lbl <> '' then Self.Emit(Lbl + ':');
        RecH[I] := -1;
      end;
      EmitAddSubImm('add', 'x19', 'sp', 64 + RecBase + RecOff);
      Self.EmitRecordFieldReleases(TRecordTypeDesc(Arg.ResolvedType), 'x19',
        True);
    end;
    RecOff := RecOff + AlignTo(Arg.ResolvedType.RawSize(), 16);
  end;
  if RecSaved then
  begin
    Self.Emit(#9'ldr x19, [sp], #16');
    Self.Emit(#9'ldp d2, d3, [sp], #16');
    Self.Emit(#9'ldp d0, d1, [sp], #16');
    Self.Emit(#9'ldp x0, x1, [sp], #16');
  end;
  UnwStrOpndClose(ResH);
  FOpndTop := RecOpndTop;
  if StackArea > 0 then
    EmitAddSubImm('add', 'sp', 'sp', StackArea);
  if CtorAlloc and not CtorAllocated then
    InternalError('constructor call whose instance was never allocated', nil);
end;

{ ---- data sections ------------------------------------------------------- }

procedure TArm64Backend.EmitStrLitSection;
var
  I, Len: Int;
begin
  if FStrLits.Count = 0 then Exit;
  Self.Emit(SecRodata());
  for I := 0 to FStrLits.Count - 1 do
  begin
    Len := Length(FStrLits.Strings[I]);
    Self.Emit('.balign 8');
    Self.Emit(Format('__s.n%d:', [I]));
    Self.EmitStrLitHeader(Len);
    if Len > 0 then
      Self.Emit(Format(#9'.ascii "%s"', [AsmEscape(FStrLits.Strings[I])]));
    Self.Emit(#9'.byte 0');
  end;
end;

procedure TArm64Backend.EmitFloatLitSection;
var
  I: Int;
begin
  if FFloatLits.Count = 0 then Exit;
  Self.Emit(SecRodata());
  for I := 0 to FFloatLits.Count - 1 do
  begin
    Self.Emit('.balign 8');
    Self.Emit(Format('__d.n%d:', [I]));
    Self.Emit(Format(#9'.double %s', [FFloatLits.Strings[I]]));
  end;
end;

procedure TArm64Backend.EmitGlobalsSection;
var
  I, J: Int;
  Directive: string;
  AnyBss, AnyData: Boolean;
begin
  { a string-initialised THREADVAR has no _g. global but still needs its
    immortal blob below }
  if (FGlobalNames.Count = 0) and (FGlobalStrInits.Count = 0) then Exit;
  AnyBss := False;
  AnyData := False;
  for I := 0 to FGlobalNames.Count - 1 do
    if FGlobalInits.ContainsKey(FGlobalNames.Strings[I]) then
      AnyData := True
    else
      AnyBss := True;
  if AnyBss then
  begin
    Self.Emit(SecBss());
    for I := 0 to FGlobalNames.Count - 1 do
    begin
      if FGlobalInits.ContainsKey(FGlobalNames.Strings[I]) then Continue;
      { an interface global's itab half is emitted INSIDE its 16-byte pair
        block, right after the obj half (below), never on its own }
      if (I > 0) and
         (FGlobalNames.Strings[I] = FGlobalNames.Strings[I - 1] + '.itab') then
        Continue;
      Self.Emit('.balign 8');
      if FGlobalWeak.IndexOf(FGlobalNames.Strings[I]) >= 0 then
        EmitWeakDef('_g.' + FGlobalNames.Strings[I])
      else
        EmitGloblDef('_g.' + FGlobalNames.Strings[I]);
      Self.Emit(Format('_g.%s:', [FGlobalNames.Strings[I]]));
      if FGlobalSize.TryGetValue(FGlobalNames.Strings[I], J) then
        Self.Emit(Format(#9'.zero %d', [J]))
      else
        Self.Emit(#9'.zero 8');
      if (I + 1 < FGlobalNames.Count) and
         (FGlobalNames.Strings[I + 1] = FGlobalNames.Strings[I] + '.itab') then
      begin
        { the (obj, itab) pair is ONE contiguous 16-byte block, so &G is the
          address of the whole fat value -- what a var interface parameter
          receives (x86-64 lays it out the same way) }
        if FGlobalWeak.IndexOf(FGlobalNames.Strings[I + 1]) >= 0 then
          EmitWeakDef('_g.' + FGlobalNames.Strings[I + 1])
        else
          EmitGloblDef('_g.' + FGlobalNames.Strings[I + 1]);
        Self.Emit(Format('_g.%s:', [FGlobalNames.Strings[I + 1]]));
        Self.Emit(#9'.zero 8');
      end;
    end;
  end;
  if AnyData then
  begin
    Self.Emit(SecData());
    for I := 0 to FGlobalNames.Count - 1 do
    begin
      if not FGlobalInits.TryGetValue(FGlobalNames.Strings[I], Directive) then
        Continue;
      Self.Emit('.balign 8');
      if FGlobalWeak.IndexOf(FGlobalNames.Strings[I]) >= 0 then
        EmitWeakDef('_g.' + FGlobalNames.Strings[I])
      else
        EmitGloblDef('_g.' + FGlobalNames.Strings[I]);
      Self.Emit(Format('_g.%s:', [FGlobalNames.Strings[I]]));
      Self.Emit(Directive);
    end;
  end;
  if FGlobalStrInits.Count > 0 then
  begin
    { immortal blobs for string-initialised globals: the header
      (EmitStrLitHeader), bytes, NUL — the __gi_<sym>_d label sits AT the data so
      the .data pointer needs no symbol arithmetic }
    Self.Emit(SecRodata());
    for I := 0 to FGlobalStrInits.Count - 1 do
    begin
      Self.Emit('.balign 8');
      Self.Emit(Format('__gi_%s_h:', [FGlobalStrInits.Strings[I]]));
      Self.EmitStrLitHeader(Length(FGlobalStrVals.Strings[I]));
      Self.Emit(Format('__gi_%s_d:', [FGlobalStrInits.Strings[I]]));
      if Length(FGlobalStrVals.Strings[I]) > 0 then
        Self.Emit(Format(#9'.ascii "%s"',
          [AsmEscape(FGlobalStrVals.Strings[I])]));
      Self.Emit(#9'.byte 0');
    end;
  end;
end;

{ ---- classes ------------------------------------------------------------- }

function TArm64Backend.ClassPrefixOwner(const AOwner: string): string;
begin
  { mirror of TCodeGenQBE.ClassUnitPrefixOwner: the program name and
    System keep bare class symbols }
  Result := '';
  if AOwner = '' then Exit;
  if (FProgramName <> '') and SameText(AOwner, FProgramName) then Exit;
  Result := MangleUnitPrefix(AOwner);
end;

function TArm64Backend.PropAccessorSym(const AOwnerType: string;
  AOwnerDesc: TTypeDesc; const AMethod: string): string;
var
  D: TTypeDesc;
  Pfx: string;
begin
  { mirror of TCodeGenQBE.PropAccessorTarget's direct-call arm.  The owner
    comes from its descriptor: a name lookup would find a program type with
    the same name as the unit's (BUG-20261022-x86-name-only-type-refs). }
  Pfx := '';
  D := AOwnerDesc;
  if (D = nil) and (FSymTable <> nil) then
    D := FSymTable.FindType(AOwnerType);
  { an accessor marked `overload` has its signature in its symbol }
  if D is TRecordTypeDesc then
  begin
    Result := TRecordTypeDesc(D).FindMethodSym(AMethod);
    if Pos('$', Result) >= 0 then
      Exit(DarwinSym(CodegenMangle(Result)));
  end;
  { The prefix is spelled exactly as the method DEFINITION's name is, by the
    semantic pass's MangleUnitPrefix ('async.fibers.0.').  ClassPrefixOwner
    decides WHETHER a prefix applies (the program and System: none). }
  { A generic instance's methods are emitted unprefixed in whichever unit
    instantiates it (InstantiateGenericCore names them '<Type>_<Method>'), so
    its getter takes no prefix either -- as x86-64's ClassSymOf.  An instance
    first made by a unit (TContours = TList<TContour> in its interface)
    records that unit as its owner, and the reference dangled. }
  if (D <> nil) and (Pos('<', D.Name) < 0) and
     (ClassPrefixOwner(D.OwningUnit) <> '') then
    Pfx := MangleUnitPrefix(D.OwningUnit);
  Result := MemberSymName(Pfx + CodegenMangle(AOwnerType),
    CodegenMangle(AMethod));
  if (D <> nil) and (D.OwningUnit <> '') and not IsRtlUnit(D.OwningUnit) then
    Result := ProgramSymName(Result);
  Result := DarwinSym(Result);
end;

procedure TArm64Backend.EmitTypeinfoAddrDesc(const AReg: string;
  ADesc: TTypeDesc; const ATypeName: string);
var
  Sym: string;
begin
  { the reference is named from the descriptor, exactly as the definition
    is (ClassSym), so it always matches the definition and the impllist
    (LINK-1) -- and a program type never captures a unit's namesake }
  Sym := TypeinfoSymForDesc(ADesc, ATypeName);
  Self.Emit(Format(#9'adrp %s, %s@PAGE', [AReg, Sym]));
  Self.Emit(Format(#9'add %s, %s, %s@PAGEOFF', [AReg, AReg, Sym]));
end;

function TArm64Backend.IntfItabSym(AClass: TTypeDesc;
  const AClassName, AIntfName: string): string;
var
  D: TTypeDesc;
  Pfx: string;
begin
  { A GENERIC INSTANCE's itab is ALWAYS bare (like ClassSym / impllist) — its
    OwningUnit is the analysing compilation, not stable across units, so a
    unit prefix would give the emission site and the use site DIFFERENT itab
    names and defeat the weak cross-unit dedup (BUG-004).  Keep it bare so the
    weak itab matches the bare impllist and the H:=B assignment reference. }
  if Pos('<', AClassName) >= 0 then
    Exit(DarwinSym('itab.' + CodegenMangle(AClassName) + '.' +
      CodegenMangle(AIntfName)));
  { the owner comes from the class's descriptor: a name lookup would find a
    program class with the same name as the unit's }
  Pfx := '';
  D := AClass;
  if (D = nil) and (FSymTable <> nil) then
    D := FSymTable.FindType(AClassName);
  if D <> nil then
    Pfx := ClassPrefixOwner(D.OwningUnit);
  Result := DarwinSym('itab.' + Pfx + CodegenMangle(AClassName) + '.' +
    CodegenMangle(AIntfName));
end;

function TArm64Backend.ClassSym(ATD: TTypeDecl): string;
var
  D: TRecordTypeDesc;
begin
  { generic instances are ALWAYS bare — the same instance is materialised
    by every compilation that touches it, so its symbols must be
    unit-independent (emitted weak; the linker dedups — BUG-004) }
  if Pos('<', ATD.Name) >= 0 then
    Exit(CodegenMangle(ATD.Name));
  D := ClassDescOf(ATD);
  Result := ClassPrefixOwner(D.OwningUnit) + CodegenMangle(ATD.Name);
end;

function TArm64Backend.ClassDescOf(ATD: TTypeDecl): TRecordTypeDesc;
var
  D: TTypeDesc;
begin
  D := TTypeDesc(ATD.ResolvedDesc);
  if (D = nil) and (FSymTable <> nil) then
    D := FSymTable.FindType(ATD.Name);
  if (D = nil) or not (D is TRecordTypeDesc) then
    InternalError('class ''' + ATD.Name + ''' with no class descriptor',
      nil);
  Result := TRecordTypeDesc(D);
end;

{ The entry of a field cleanup routine, _FieldCleanup_<T>(self, fieldsonly):
  x19 = self.  Self also rests at [x29, #-8] under a DYING range, open until
  EmitCleanupLeave: when a destructor run here raises, the unwinder has
  _ClassAbandon finish the instance.  A fields-only run is _ClassAbandon's
  own, so its slot holds nil. }
function TArm64Backend.EmitCleanupEnter: Int;
var
  Lbl, LKeep: string;
begin
  Result := -1;
  if FUnw <> nil then
  begin
    Lbl := FUnw.NewLabel('s');
    Self.Emit(Lbl + ':');
    FUnw.BeginRoutine(Lbl);
    FUnw.SetCoverage(Lbl, Lbl);    { no slots, only the range }
  end;
  Self.Emit(#9'stp x29, x30, [sp, #-16]!');
  Self.Emit(#9'mov x29, sp');
  LKeep := NewLabel('fckeep');
  Self.Emit(#9'mov x9, x0');
  Self.Emit(#9'cbz x1, ' + LKeep);
  Self.Emit(#9'mov x9, xzr');
  Self.Emit(LKeep + ':');
  Self.Emit(#9'stp x19, x9, [sp, #-16]!');
  Self.Emit(#9'mov x19, x0');
  FAggCovered := FAggCovered + 1;      { _ClassAbandon finishes the fields }
  if FUnw <> nil then
  begin
    Result := FUnw.OpenRange(UNW_DYING, -8, 0, 0, False, Lbl);
    if Lbl <> '' then Self.Emit(Lbl + ':');
  end;
end;

procedure TArm64Backend.EmitCleanupLeave(AHandle: Int);
var
  Lbl: string;
begin
  UnwStrOpndClose(AHandle);
  FAggCovered := FAggCovered - 1;
  Self.Emit(#9'ldr x19, [x29, #-16]');
  { sp comes from the frame pointer, as in every other epilogue }
  Self.Emit(#9'mov sp, x29');
  Self.Emit(#9'ldp x29, x30, [sp], #16');
  Self.Emit(#9'ret');
  if FUnw <> nil then
  begin
    Lbl := FUnw.NewLabel('e');
    Self.Emit(Lbl + ':');
    FUnw.EndRoutine(Lbl);
  end;
end;

procedure TArm64Backend.EmitClassCleanupFns;
var
  I, H: Int;
  TD: TTypeDecl;
  RT, Walk: TRecordTypeDesc;
  Sym, SkipLbl: string;
begin
  { _FieldCleanup.<T>(self, fieldsonly): invoked by _ClassRelease at
    refcount zero.  Calls the nearest user Destroy in the chain once,
    unless fieldsonly is not 0 (the destructor raised), then releases the
    managed fields (inherited fields are merged into this class's list
    by the semantic pass, so one walk covers everything). }
  Self.Emit('');
  EmitWeakDef(FieldCleanupSym('TObject'));
  Self.Emit(FieldCleanupSym('TObject') + ':');
  Self.Emit(#9'ret');
  Self.Emit('');
  EmitWeakDef(FieldCleanupSym('TCustomAttribute'));
  Self.Emit(FieldCleanupSym('TCustomAttribute') + ':');
  Self.Emit(#9'ret');
  for I := 0 to FClassDecls.Count - 1 do
  begin
    TD := TTypeDecl(FClassDecls.Items[I]);
    RT := ClassDescOf(TD);
    Sym := FieldCleanupSym(ClassSym(TD));
    Self.Emit('');
    if (Pos('<', TD.Name) >= 0) or
       IsRtlUnit(ClassDescOf(TD).OwningUnit) then
      EmitWeakDef(Sym)
    else
      EmitGloblDef(Sym);
    Self.Emit(Sym + ':');
    H := EmitCleanupEnter();
    Walk := RT;
    while Walk <> nil do
    begin
      if Walk.HasDestroyMethod then
      begin
        { x1 <> 0: the destructor raised, and _ClassAbandon asks for the
          fields alone }
        SkipLbl := NewLabel('fcfields');
        Self.Emit(#9'cbnz x1, ' + SkipLbl);
        if Walk.DestroyResolvedEmitName <> '' then
          Self.Emit(Format(#9'bl %s',
            [DarwinSym(CodegenMangle(Walk.DestroyResolvedEmitName))]))
        else
          Self.Emit(Format(#9'bl %s',
            [DarwinSym(CodegenMangle(Walk.Name) + '_Destroy')]));
        Self.Emit(SkipLbl + ':');
        Break;
      end;
      Walk := Walk.Parent;
    end;
    Self.EmitRecordFieldReleases(RT, 'x19');
    EmitCleanupLeave(H);
  end;
end;

procedure TArm64Backend.EmitConstBlob(ACD: TConstDecl; const ALbl: string);
var
  E: Int;
  Dir: string;
  IsFloat: Boolean;
begin
  { A unit's INTERFACE-section const is referenced from other separately-
    compiled .o files under incremental compilation and must be exported;
    an implementation- or program-level const is never referenced across
    a .o boundary and stays local (its mangled label is only unique within
    one compile — see NewArrayConstLabel). }
  if ACD.IsExportedConst then
    Self.Emit(Format('.globl %s', [ALbl]));
  { jumbo-set byte blobs share this pass }
  if (ACD.ConstSetBytes <> nil) and (ACD.ConstSetBytes.Count > 0) then
  begin
    Self.Emit(SecRodata());
    Self.Emit('.balign 8');
    Self.Emit(ALbl + ':');
    for E := 0 to ACD.ConstSetBytes.Count - 1 do
      Self.Emit(Format(#9'.byte %s', [ACD.ConstSetBytes.Strings[E]]));
    Exit;
  end;
  if not ACD.IsArrayConst then Exit;
  if (ACD.ArrayElements = nil) or (ACD.ArrayElements.Count = 0) then Exit;
  if SameText(ACD.ArrayElemType, 'string') then
  begin
    { per-element immortal blobs, label-at-data (.quad takes bare
      symbols only) — same scheme as string-initialised globals.
      The POINTER TABLE goes to .data: dyld must rebase each entry
      (PIE), and rebases in a read-only segment are impossible —
      the Mach-O linker rejects them.  The character blobs are
      pointer-free and stay in .rodata. }
    Self.Emit(SecData());
    Self.Emit('.balign 8');
    Self.Emit(ALbl + ':');
    for E := 0 to ACD.ArrayElements.Count - 1 do
      Self.Emit(Format(#9'.quad __bce_%s_%d', [ALbl, E]));
    Self.Emit(SecRodata());
    for E := 0 to ACD.ArrayElements.Count - 1 do
    begin
      Self.Emit('.balign 8');
      Self.Emit(Format('__bce_%s_%d_h:', [ALbl, E]));
      Self.EmitStrLitHeader(Length(ACD.ArrayElements.Strings[E]));
      Self.Emit(Format('__bce_%s_%d:', [ALbl, E]));
      if Length(ACD.ArrayElements.Strings[E]) > 0 then
        Self.Emit(Format(#9'.ascii "%s"',
          [AsmEscape(ACD.ArrayElements.Strings[E])]));
      Self.Emit(#9'.byte 0');
    end;
    Exit;
  end;
  Self.Emit(SecRodata());
  Self.Emit('.balign 8');
  Self.Emit(ALbl + ':');
  case Self.ConstElemSize(ACD.ArrayElemType, IsFloat) of
    1: Dir := #9'.byte ';
    2: Dir := #9'.hword ';
    8: if IsFloat then Dir := #9'.double ' else Dir := #9'.quad ';
  else
    if IsFloat then Dir := #9'.float ' else Dir := #9'.word ';
  end;
  for E := 0 to ACD.ArrayElements.Count - 1 do
    Self.Emit(Dir + ACD.ArrayElements.Strings[E]);
end;

procedure TArm64Backend.EmitBodyConstData;
var
  I: Int;
  CD: TConstDecl;
begin
  for I := 0 to FBodyConsts.Count - 1 do
  begin
    CD := TConstDecl(FBodyConsts.Items[I]);
    if CD.ConstSetBytes <> nil then
      Self.EmitConstBlob(CD, CodegenMangle(CD.ResolvedSetEmitName))
    else
      Self.EmitConstBlob(CD, CodegenMangle(CD.ResolvedEmitName));
  end;
  FBodyConsts.Clear();
end;

procedure TArm64Backend.EmitArrayConstData(ABlock: TBlock);
var
  I, J: Int;
  CD: TConstDecl;
  Lbl: string;
  MemberConsts: TObjectList;

begin
  { array-typed (and jumbo-set) constants become .rodata blobs so subscripts
    resolve their ConstArraySymbol labels.  The consts of a routine body are
    emitted by EmitBodyConstData. }
  if ABlock = nil then Exit;
  for I := 0 to ABlock.ConstDecls.Count - 1 do
  begin
    CD := TConstDecl(ABlock.ConstDecls.Items[I]);
    if CD.ResolvedEmitName <> '' then
      Lbl := CodegenMangle(CD.ResolvedEmitName)
    else if CD.ResolvedSetEmitName <> '' then
      Lbl := CodegenMangle(CD.ResolvedSetEmitName)
    else
      Lbl := CodegenMangle(CD.Name);
    Self.EmitConstBlob(CD, Lbl);
  end;
  { MEMBER const arrays of this block's classes and records: the semantic
    pass mints every reference as <TypeName>_<ConstName> (ConstArraySymbol on
    the field-access node).  Always exported, as on x86-64 -- a unit's class
    const is read from other separately-compiled objects.  Without this the
    label was never defined and a read returned 0. }
  for I := 0 to ABlock.TypeDecls.Count - 1 do
  begin
    if TTypeDecl(ABlock.TypeDecls.Items[I]).Def is TClassTypeDef then
      MemberConsts := TClassTypeDef(TTypeDecl(ABlock.TypeDecls.Items[I]).Def).ConstDecls
    else if TTypeDecl(ABlock.TypeDecls.Items[I]).Def is TRecordTypeDef then
      MemberConsts := TRecordTypeDef(TTypeDecl(ABlock.TypeDecls.Items[I]).Def).ConstDecls
    else
      MemberConsts := nil;
    if MemberConsts = nil then Continue;
    for J := 0 to MemberConsts.Count - 1 do
    begin
      CD := TConstDecl(MemberConsts.Items[J]);
      if CD.ConstSetBytes <> nil then
        Lbl := CodegenMangle(CD.ResolvedSetEmitName)
      else if CD.IsArrayConst then
        Lbl := CodegenMangle(CD.ResolvedEmitName)
      else
        Continue;
      if not CD.IsExportedConst then
        Self.Emit(Format('.globl %s', [Lbl]));
      Self.EmitConstBlob(CD, Lbl);
    end;
  end;
end;

function TArm64Backend.TypeinfoSymFor(const ATypeName: string): string;
var
  D: TTypeDesc;
  Pfx: string;
  I: Int;
begin
  { typeinfo symbol for a class/interface NAME — the SINGLE source of truth for
    both the definition and every reference (so they always agree; a mismatch
    dangles at link and breaks Supports/is/as identity at runtime).  Mirrors
    x86-64 IntfTypeInfoName: a GENERIC INSTANCE (name carries '<') is bare
    (weak, dedup'd cross-unit), a plain class/interface is owning-unit prefixed. }
  if Pos('<', ATypeName) >= 0 then
    Exit(TypeinfoSym(CodegenMangle(ATypeName)));
  Pfx := '';
  if FSymTable <> nil then
  begin
    D := FSymTable.FindType(ATypeName);
    if D <> nil then
      Pfx := ClassPrefixOwner(D.OwningUnit);
  end;
  if Pfx = '' then
    { FindType cannot see a class declared in a unit's IMPLEMENTATION
      section, so its owning-unit prefix came back empty and the reference
      was emitted BARE while EmitClassMetaSections defined the symbol through
      ClassSym — i.e. prefixed.  The two disagreed and the reference dangled
      (page reference to undefined symbol typeinfo.<Class>, e.g. every
      RegisterTest of an implementation-section test class).  FClassDecls is
      the authoritative list of the classes being emitted, so resolve through
      the SAME ClassSym the definition uses. }
    for I := 0 to FClassDecls.Count - 1 do
      if SameText(TTypeDecl(FClassDecls.Items[I]).Name, ATypeName) then
        Exit(TypeinfoSym(ClassSym(TTypeDecl(FClassDecls.Items[I]))));
  Result := TypeinfoSym(Pfx + CodegenMangle(ATypeName));
end;

function TArm64Backend.TypeinfoSymForDesc(ADesc: TTypeDesc;
  const ATypeName: string): string;
begin
  if (ADesc is TMetaClassTypeDesc) and
     (TMetaClassTypeDesc(ADesc).BaseClass <> nil) then
    ADesc := TMetaClassTypeDesc(ADesc).BaseClass;
  if (ADesc = nil) or (ADesc.Name = '') or (Pos('<', ADesc.Name) >= 0) or
     not (ADesc.Kind in [tyClass, tyInterface]) then
    Exit(TypeinfoSymFor(ATypeName));
  Result := TypeinfoSym(ClassPrefixOwner(ADesc.OwningUnit) +
    CodegenMangle(ADesc.Name));
end;

procedure TArm64Backend.EmitAttrTables(ACD: TClassTypeDef;
  const ACSym: string; out AAttrsRef, AMethAttrsRef: string);
var
  J, K, N, Count: Int;
  AU: TAttributeUse;
  MD: TMethodDecl;
begin
  { attrs.<C>: count then (attr typeinfo, factory thunk) pairs;
    methattrs.<C>: count then (method name, attr typeinfo, thunk) triples
    for PUBLISHED methods.  Emitted into .data (the entries carry
    relocations); the method-name blobs go to .rodata first so the
    tables' .quad runs are not interleaved. }
  AAttrsRef := '0';
  AMethAttrsRef := '0';

  Count := 0;
  for J := 0 to ACD.AttrUses.Count - 1 do
    if TAttributeUse(ACD.AttrUses.Items[J]).ThunkDecl <> nil then
      Count := Count + 1;
  if Count > 0 then
  begin
    Self.Emit(SecData());
    Self.Emit('.balign 8');
    Self.Emit(Format('attrs.%s:', [ACSym]));
    Self.Emit(Format(#9'.quad %d', [Count]));
    for J := 0 to ACD.AttrUses.Count - 1 do
    begin
      AU := TAttributeUse(ACD.AttrUses.Items[J]);
      if AU.ThunkDecl = nil then Continue;
      Self.Emit(Format(#9'.quad %s', [TypeinfoSymForDesc(AU.ResolvedClassType,
        AU.ResolvedClassName)]));
      Self.Emit(Format(#9'.quad %s',
        [RoutineSym(TMethodDecl(AU.ThunkDecl), '')]));
    end;
    AAttrsRef := 'attrs.' + ACSym;
  end;

  Count := 0;
  for J := 0 to ACD.Methods.Count - 1 do
  begin
    MD := TMethodDecl(ACD.Methods.Items[J]);
    if not MD.IsPublished then Continue;
    for K := 0 to MD.AttrUses.Count - 1 do
      if TAttributeUse(MD.AttrUses.Items[K]).ThunkDecl <> nil then
        Count := Count + 1;
  end;
  if Count = 0 then Exit;
  { per-entry method-name blobs — the label sits AT the data (bare-symbol
    .quad, same scheme as string globals), prefixed by the class symbol
    so repeated method names across classes cannot collide }
  Self.Emit(SecRodata());
  N := 0;
  for J := 0 to ACD.Methods.Count - 1 do
  begin
    MD := TMethodDecl(ACD.Methods.Items[J]);
    if not MD.IsPublished then Continue;
    for K := 0 to MD.AttrUses.Count - 1 do
    begin
      if TAttributeUse(MD.AttrUses.Items[K]).ThunkDecl = nil then Continue;
      Self.Emit('.balign 8');
      Self.Emit(Format('__ma_%s_%d_h:', [ACSym, N]));
      Self.EmitStrLitHeader(Length(MD.Name));
      Self.Emit(Format('__ma_%s_%d:', [ACSym, N]));
      Self.Emit(Format(#9'.ascii "%s"', [MD.Name]));
      Self.Emit(#9'.byte 0');
      N := N + 1;
    end;
  end;
  Self.Emit(SecData());
  Self.Emit('.balign 8');
  Self.Emit(Format('methattrs.%s:', [ACSym]));
  Self.Emit(Format(#9'.quad %d', [Count]));
  N := 0;
  for J := 0 to ACD.Methods.Count - 1 do
  begin
    MD := TMethodDecl(ACD.Methods.Items[J]);
    if not MD.IsPublished then Continue;
    for K := 0 to MD.AttrUses.Count - 1 do
    begin
      AU := TAttributeUse(MD.AttrUses.Items[K]);
      if AU.ThunkDecl = nil then Continue;
      Self.Emit(Format(#9'.quad __ma_%s_%d', [ACSym, N]));
      Self.Emit(Format(#9'.quad %s', [TypeinfoSymForDesc(AU.ResolvedClassType,
        AU.ResolvedClassName)]));
      Self.Emit(Format(#9'.quad %s',
        [RoutineSym(TMethodDecl(AU.ThunkDecl), '')]));
      N := N + 1;
    end;
  end;
  AMethAttrsRef := 'methattrs.' + ACSym;
end;

{ Param-signature string for a published method: one character per parameter,
  matching the encoding the testing framework's typed [TestCase] dispatch
  expects.  Mirrors the x86-64 and QBE backends' MethodParamSig (each backend
  keeps its own copy today). }
function Arm64MethodParamSig(AMD: TMethodDecl): string;
var
  I:   Int;
  Par: TMethodParam;
begin
  Result := '';
  for I := 0 to AMD.Params.Count - 1 do
  begin
    Par := TMethodParam(AMD.Params.Items[I]);
    if Par.IsVarParam or Par.IsOutParam or Par.IsOpenArray or
       (Par.ResolvedType = nil) then
      Result := Result + 'x'
    else
      case Par.ResolvedType.Kind of
        tyInteger, tyUInt32, tySmallInt, tyInt8, tyWord, tyByte, tyEnum:
          Result := Result + 'i';
        tyInt64, tyUInt64:
          Result := Result + 'I';
        tyBoolean:
          Result := Result + 'b';
        tyString:
          Result := Result + 's';
        tyDouble, tySingle:
          Result := Result + 'd';
      else
        Result := Result + 'x';
      end;
  end;
end;

procedure TArm64Backend.EmitMethodsTable(ACD: TClassTypeDef;
  const ACSym: string; out AMethodsRef: string);
var
  J, N, Count: Int;
  MD:  TMethodDecl;
  Sig: string;
begin
  { The published-method table _MethodAddress walks (typeinfo[3]):
      methods[0]  = count (Int64)
      methods[1+] = (name-data-ptr, code-ptr, param-sig-data-ptr or 0)
    The name/sig blobs go to .rodata FIRST so the table's .quad run is not
    interleaved, and each label sits AT the data (bare-symbol .quad) — the
    same scheme as the attribute tables' __ma_ blobs above.  Without this
    table arm64 emitted 0 here, so MethodAddress could never resolve a
    published method and the testing framework's dispatch was dead. }
  AMethodsRef := '0';
  Count := 0;
  for J := 0 to ACD.Methods.Count - 1 do
    if TMethodDecl(ACD.Methods.Items[J]).IsPublished then
      Count := Count + 1;
  if Count = 0 then Exit;

  Self.Emit(SecRodata());
  N := 0;
  for J := 0 to ACD.Methods.Count - 1 do
  begin
    MD := TMethodDecl(ACD.Methods.Items[J]);
    if not MD.IsPublished then Continue;
    Self.Emit('.balign 8');
    Self.Emit(Format('__pm_%s_%d_h:', [ACSym, N]));
    Self.EmitStrLitHeader(Length(MD.Name));
    Self.Emit(Format('__pm_%s_%d:', [ACSym, N]));
    Self.Emit(Format(#9'.ascii "%s"', [MD.Name]));
    Self.Emit(#9'.byte 0');
    Sig := Arm64MethodParamSig(MD);
    if Sig <> '' then
    begin
      Self.Emit('.balign 8');
      Self.Emit(Format('__ps_%s_%d_h:', [ACSym, N]));
      Self.EmitStrLitHeader(Length(Sig));
      Self.Emit(Format('__ps_%s_%d:', [ACSym, N]));
      Self.Emit(Format(#9'.ascii "%s"', [Sig]));
      Self.Emit(#9'.byte 0');
    end;
    N := N + 1;
  end;

  Self.Emit(SecData());
  Self.Emit('.balign 8');
  Self.Emit(Format('methods.%s:', [ACSym]));
  Self.Emit(Format(#9'.quad %d', [Count]));
  N := 0;
  for J := 0 to ACD.Methods.Count - 1 do
  begin
    MD := TMethodDecl(ACD.Methods.Items[J]);
    if not MD.IsPublished then Continue;
    Self.Emit(Format(#9'.quad __pm_%s_%d', [ACSym, N]));
    Self.Emit(Format(#9'.quad %s', [RoutineSym(MD, '')]));
    if Arm64MethodParamSig(MD) <> '' then
      Self.Emit(Format(#9'.quad __ps_%s_%d', [ACSym, N]))
    else
      Self.Emit(#9'.quad 0');
    N := N + 1;
  end;
  AMethodsRef := 'methods.' + ACSym;
end;

procedure TArm64Backend.EmitClassMetaSections;
var
  I, S: Int;
  TD: TTypeDecl;
  RT: TRecordTypeDesc;
  E: TVTableEntry;
  Sym, ParentRef, AttrsRef, MethAttrsRef, MethodsRef: string;
begin
  { TObject stubs once per program: root typeinfo, a vtable carrying the
    built-in virtuals, and the class-name blob.  TObject_Destroy /
    TObject_ToString resolve from the RTL at link time. }
  Self.Emit('');
  Self.Emit(SecRodata());
  Self.Emit('.balign 8');
  Self.Emit('__cn.TObject.h:');
  Self.EmitStrLitHeader(7);
  Self.Emit('__cn.TObject:');
  Self.Emit(#9'.ascii "TObject"');
  Self.Emit(#9'.byte 0');
  Self.Emit(SecData());
  Self.Emit('.balign 8');
  EmitWeakDef(TypeinfoSym('TObject'));
  Self.Emit(TypeinfoSym('TObject') + ':');
  Self.Emit(#9'.quad 0');                       { parent }
  Self.Emit(#9'.quad 0');                       { impllist }
  Self.Emit(#9'.quad __cn.TObject');            { class name }
  Self.Emit(#9'.quad 0');                       { published methods }
  Self.Emit(#9'.quad 8');                       { instance size: vptr }
  Self.Emit(Format(#9'.quad %s', [FieldCleanupSym('TObject')]));
  Self.Emit(Format(#9'.quad %s', [VtableSym('TObject')]));
  Self.Emit(#9'.quad 0');                       { class attrs }
  Self.Emit(#9'.quad 0');                       { method attrs }
  EmitWeakDef(VtableSym('TObject'));
  Self.Emit(VtableSym('TObject') + ':');
  Self.Emit(Format(#9'.quad %s', [TypeinfoSym('TObject')]));
  { RTL method labels: RoutineSym prefixes the DEFINITION on Darwin, so these
    references must go through DarwinSym too or the vtable slot dangles }
  Self.Emit(Format(#9'.quad %s', [DarwinSym('TObject_Destroy')]));
  Self.Emit(Format(#9'.quad %s', [DarwinSym('TObject_ToString')]));
  Self.Emit(Format(#9'.quad %s', [DarwinSym('TObject_AfterConstruction')]));

  { TCustomAttribute base stubs: attribute classes declare it as their
    parent, so the typeinfo chain needs a real symbol here }
  Self.Emit(SecRodata());
  Self.Emit('.balign 8');
  Self.Emit('__cn.TCustomAttribute.h:');
  Self.EmitStrLitHeader(16);
  Self.Emit('__cn.TCustomAttribute:');
  Self.Emit(#9'.ascii "TCustomAttribute"');
  Self.Emit(#9'.byte 0');
  Self.Emit(SecData());
  Self.Emit('.balign 8');
  EmitWeakDef(TypeinfoSym('TCustomAttribute'));
  Self.Emit(TypeinfoSym('TCustomAttribute') + ':');
  Self.Emit(Format(#9'.quad %s', [TypeinfoSym('TObject')]));
  Self.Emit(#9'.quad 0');
  Self.Emit(#9'.quad __cn.TCustomAttribute');
  Self.Emit(#9'.quad 0');
  Self.Emit(#9'.quad 8');
  Self.Emit(Format(#9'.quad %s', [FieldCleanupSym('TCustomAttribute')]));
  Self.Emit(Format(#9'.quad %s', [VtableSym('TCustomAttribute')]));
  Self.Emit(#9'.quad 0');
  Self.Emit(#9'.quad 0');
  EmitWeakDef(VtableSym('TCustomAttribute'));
  Self.Emit(VtableSym('TCustomAttribute') + ':');
  Self.Emit(Format(#9'.quad %s', [TypeinfoSym('TCustomAttribute')]));
  Self.Emit(Format(#9'.quad %s', [DarwinSym('TObject_Destroy')]));
  Self.Emit(Format(#9'.quad %s', [DarwinSym('TObject_ToString')]));
  Self.Emit(Format(#9'.quad %s', [DarwinSym('TObject_AfterConstruction')]));

  for I := 0 to FClassDecls.Count - 1 do
  begin
    TD := TTypeDecl(FClassDecls.Items[I]);
    RT := ClassDescOf(TD);
    Sym := ClassSym(TD);
    Self.Emit(SecRodata());
    Self.Emit('.balign 8');
    Self.Emit(Format('__cn.%s.h:', [Sym]));
    Self.EmitStrLitHeader(Length(TD.Name));
    Self.Emit(Format('__cn.%s:', [Sym]));
    Self.Emit(Format(#9'.ascii "%s"', [TD.Name]));
    Self.Emit(#9'.byte 0');
    if (RT.Parent <> nil) and (RT.Parent.Name <> 'TObject') then
      { through TypeinfoSymForDesc, the definition's own naming: a generic
        instance parent (class(TList<TContour>)) is bare whichever unit
        instantiated it }
      ParentRef := TypeinfoSymForDesc(RT.Parent, RT.Parent.Name)
    else
      ParentRef := TypeinfoSym('TObject');
    EmitAttrTables(TClassTypeDef(TD.Def), Sym, AttrsRef, MethAttrsRef);
    EmitMethodsTable(TClassTypeDef(TD.Def), Sym, MethodsRef);
    Self.Emit(SecData());
    Self.Emit('.balign 8');
    if (Pos('<', TD.Name) >= 0) or
       IsRtlUnit(ClassDescOf(TD).OwningUnit) then
      EmitWeakDef(TypeinfoSym(Sym))
    else
      EmitGloblDef(TypeinfoSym(Sym));
    Self.Emit(TypeinfoSym(Sym) + ':');
    Self.Emit(Format(#9'.quad %s', [ParentRef]));
    if ClassImplementsAny(TD) then
      Self.Emit(Format(#9'.quad %s', [ImpllistSym(Sym)]))
    else
      Self.Emit(#9'.quad 0');
    Self.Emit(Format(#9'.quad __cn.%s', [Sym]));
    Self.Emit(Format(#9'.quad %s', [MethodsRef]));   { published methods }
    { INSTANCE size — the number of bytes ClassCreate allocates and zero-fills
      for one object, i.e. vptr + every field (TotalSize, unpadded for a class
      to match FPC/Delphi InstanceSize).  NOT RawSize(): for a tyClass that
      returns 8, the width of a REFERENCE to the object, so every class was
      allocated at 8 bytes and every field past the vptr read/wrote unmapped
      heap.  x86-64 has always emitted TotalSize() here. }
    Self.Emit(Format(#9'.quad %d', [RT.TotalSize()]));
    Self.Emit(Format(#9'.quad %s', [FieldCleanupSym(Sym)]));
    Self.Emit(Format(#9'.quad %s', [VtableSym(Sym)]));
    Self.Emit(Format(#9'.quad %s', [AttrsRef]));
    Self.Emit(Format(#9'.quad %s', [MethAttrsRef]));
    if (Pos('<', TD.Name) >= 0) or
       IsRtlUnit(ClassDescOf(TD).OwningUnit) then
      EmitWeakDef(VtableSym(Sym))
    else
      EmitGloblDef(VtableSym(Sym));
    Self.Emit(VtableSym(Sym) + ':');
    Self.Emit(Format(#9'.quad %s', [TypeinfoSym(Sym)]));
    for S := 0 to RT.VTableCount() - 1 do
    begin
      E := RT.VTableEntryAt(S);
      if E.IsAbstract then
        Self.Emit(#9'.quad ' + DarwinSym('_AbstractMethodError'))
      else if (Length(E.ImplName) > 0) and
              (StrAt(E.ImplName, 0) = Ord('$')) then
        { ImplName is a QBE label and may carry the $ sigil }
        Self.Emit(Format(#9'.quad %s',
          [DarwinSym(CodegenMangle(StrCopyTail(E.ImplName, 1)))]))
      else
        Self.Emit(Format(#9'.quad %s', [DarwinSym(CodegenMangle(E.ImplName))]));
    end;
  end;
end;

function TArm64Backend.IsIntfArg(ADecl: TMethodDecl; AIndex: Int;
  AArg: TASTExpr): Boolean;
begin
  { an argument travels as an (obj, itab) pair when its value is an
    interface OR the by-value parameter it binds is one: a CLASS value
    passed to an interface parameter (H.Bind(TC.Create())) is narrowed at
    the call -- passing just the instance pointer left the callee's itab
    half as whatever the next register held }
  Result := (AArg.ResolvedType <> nil) and
            (AArg.ResolvedType.Kind = tyInterface);
  if (not Result) and (AIndex < ADecl.Params.Count) and
     not TMethodParam(ADecl.Params.Items[AIndex]).IsVarParam and
     (TMethodParam(ADecl.Params.Items[AIndex]).ResolvedType <> nil) and
     (TMethodParam(ADecl.Params.Items[AIndex]).ResolvedType.Kind = tyInterface) and
     (AArg.ResolvedType <> nil) and
     (AArg.ResolvedType.Kind in [tyClass, tyPointer, tyNil]) then
    Result := True;
end;

procedure TArm64Backend.EmitVarArgAddrToX0(Arg: TASTExpr);
begin
  { x0 := the address a var/out parameter receives for the lvalue Arg }
  if Arg is TIdentExpr then
    { EmitRecIdentAddr handles all three: a var-param forward (slot
      holds the caller's address), an implicit-Self FIELD (Self + field
      offset — the leg-14 case, e.g. LkAddStr(var ..., FDynStrTab)), and
      a plain local/global slot.  Mirrors x86-64 EmitVarArgAddrToRax. }
    EmitRecIdentAddr('x0', TIdentExpr(Arg))
  else if (Arg is TFieldAccessExpr) and TFieldAccessExpr(Arg).IsClassVarRead then
  begin
    { a static var passed by reference: the shared global slot }
    EmitDroppedRecv(TFieldAccessExpr(Arg).Base);
    EmitSlotAddr('x0', TFieldAccessExpr(Arg).ClassVarEmitName);
  end
  else if (Arg is TFieldAccessExpr) and
          (TFieldAccessExpr(Arg).FieldInfo <> nil) then
    { (an owned transient base is kept alive to the statement boundary by
      EmitRecFieldAddrToX0) }
    EmitRecFieldAddrToX0(TFieldAccessExpr(Arg))
  else if (Arg is TStringSubscriptExpr) and
          (TStringSubscriptExpr(Arg).StrExpr.ResolvedType <> nil) and
          (TStringSubscriptExpr(Arg).StrExpr.ResolvedType.Kind = tyStaticArray) then
    { an array element: the address the element read would load from }
    EmitStaticElemAddr(TStringSubscriptExpr(Arg))
  else if (Arg is TStringSubscriptExpr) and
          (TStringSubscriptExpr(Arg).StrExpr.ResolvedType <> nil) and
          (TStringSubscriptExpr(Arg).StrExpr.ResolvedType.Kind in
            [tyDynArray, tyOpenArray]) then
    EmitDynElemAddr(TStringSubscriptExpr(Arg))
  else if Arg is TDerefExpr then
    { P^: the variable a pointer designates lives at the pointer's value }
    Self.EmitExprToX0(TDerefExpr(Arg).Expr)
  else
    { IsVarArgLValue admits only the forms above }
    InternalError('var argument from this expression', Arg);
end;

procedure TArm64Backend.EmitIntfDispatch(const AVarName: string;
  AIntf: TInterfaceTypeDesc; AIdx: Int; AResType: TTypeDesc;
  AArgs: TObjectList; AObjExpr: TASTExpr; AVarParam: Boolean; AImplicitBase: TFieldInfo;
  const ASret: string);
var
  I: Int;
  Arg: TASTExpr;
  Decl: TMethodDecl;
  Par: TMethodParam;
  Slot, RecvSlot: string;
  RecvH: Int;
  Owned: Boolean;
  NInt, NFloat: Int;
  Params: TObjectList;
  AllDeclared: Boolean;
begin
  RecvH := -1;
  { itab dispatch through the ordinary call path, like a closure call
    (EmitFatPtrCall): the synthesised declaration takes each parameter's
    declared type from the interface type, falling back to the ARGUMENT's
    type where it is unknown.  EmitCall then
    lowers every argument class it knows -- doubles in d registers, records
    by shape, interfaces as pairs, closures, var/out addresses, owned
    transients released after the call, stack overflow past 8 registers.

    The receiver pair is evaluated FIRST: the obj half becomes Self (pushed,
    ASelfPushed) and the ADDRESS of the method's itab slot is parked in a
    per-site frame slot for VIRT_INDIRECT, which branches through the word
    there.  ASret names a frame scratch the callee fills through x8. }
  { Stack-passed arguments need the DECLARED parameter types: Apple's arm64
    ABI packs stack arguments at their natural size, so an Integer literal
    classified by its own type would be written as 4 bytes where an Int64
    parameter reads 8.  The interface type now carries them (resolved by the
    semantic pass, BUG-20261004-intf-call-args-unchecked).  Only when one
    cannot be resolved -- its type name is not visible from the declaring or
    the calling scope -- does a call that would spill stay a hole;
    register-passed arguments classify by the argument as before. }
  Params := AIntf.MethodParams(AIdx);
  AllDeclared := (Params <> nil) and (Params.Count >= AArgs.Count);
  if AllDeclared then
    for I := 0 to AArgs.Count - 1 do
      if TIntfParamInfo(Params.Items[I]).TypeDesc = nil then
        AllDeclared := False;
  NInt := 1;                                    { Self }
  NFloat := 0;
  for I := 0 to AArgs.Count - 1 do
  begin
    Arg := TASTExpr(AArgs.Items[I]);
    if AIntf.MethodParamIsVar(AIdx, I) then
      Inc(NInt)
    else if (Arg.ResolvedType <> nil) and
            (Arg.ResolvedType.Kind = tyInterface) then
      NInt := NInt + 2
    else if (Arg.ResolvedType <> nil) and
            (Arg.ResolvedType.Kind = tyRecord) then
    begin
      case RecReturnShape(TRecordTypeDesc(Arg.ResolvedType)) of
        0, 1: Inc(NInt);
        2: NInt := NInt + 2;
      else
        NFloat := NFloat + RecReturnShape(TRecordTypeDesc(Arg.ResolvedType)) - 100;
      end;
    end
    else if IsFloatExpr(Arg) then
      Inc(NFloat)
    else
      Inc(NInt);
  end;
  if ((NInt > 8) or (NFloat > 8)) and not AllDeclared then
    NotYet('interface call with stack-passed arguments to a parameter of ' +
      'an unresolved type', AObjExpr);
  Owned := EmitIntfRecvPair(AVarName, AObjExpr, AVarParam, AImplicitBase,
    AObjExpr, AIntf);
  { the backing instance of a receiver the caller does not own is held for
    the call, as a class receiver is (see RecvNameIsHeld): only a strong
    interface local or by-value parameter of this frame is exempt }
  if not Owned and not FNoRecvHold and
     not ((AObjExpr = nil) and (AImplicitBase = nil) and not AVarParam and
          ((Pos('__forin.', AVarName) = 0) or
           (not IsCaptured(AVarName) and IsLocal(AVarName) and
            (FIntfLocals.IndexOf(AVarName) >= 0)))) then
  begin
    Self.Emit(#9'stp x0, x1, [sp, #-16]!');
    EmitCallSym('_ClassAddRef');
    Self.Emit(#9'ldp x0, x1, [sp], #16');
    DeferNativeClassRelease();
  end;
  Slot := '__icall.n' + IntToStr(FJArgN);
  FJArgN := FJArgN + 1;
  if not FFrame.ContainsKey(Slot) then
    AddLocal(Slot, 8);
  if AIdx <> 0 then
    EmitAddSubImm('add', 'x1', 'x1', AIdx * 8);
  EmitStoreSlot('x1', Slot);                    { &itab[AIdx] }
  RecvSlot := '';
  if Owned then
  begin
    { an owned receiver (a call result) outlives the call in its own slot
      and is released once afterwards }
    RecvSlot := '__irecv.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    if not FFrame.ContainsKey(RecvSlot) then
      AddLocal(RecvSlot, 8);
    EmitStoreSlot('x0', RecvSlot);
    { the frame's until the release below: the arguments or the call may
      raise }
    RecvH := UnwClassSlotOpen(RecvSlot);
  end;
  EmitPushX0();                                 { the receiver obj = Self }
  Decl := TMethodDecl.Create();
  try
    for I := 0 to AArgs.Count - 1 do
    begin
      Arg := TASTExpr(AArgs.Items[I]);
      Par := TMethodParam.Create();
      Par.ParamName := 'A' + IntToStr(I);
      Par.ResolvedType := Arg.ResolvedType;
      if (Par.ResolvedType = nil) and (Arg is TIntLiteral) then
        Par.ResolvedType := FSymTable.TypeInt64;
      Par.IsVarParam := AIntf.MethodParamIsVar(AIdx, I);
      if (Params <> nil) and (I < Params.Count) and
         (TIntfParamInfo(Params.Items[I]).TypeDesc <> nil) then
      begin
        { the declared parameter: width, float class, open array, const }
        Par.ResolvedType := TIntfParamInfo(Params.Items[I]).TypeDesc;
        Par.IsConstParam := TIntfParamInfo(Params.Items[I]).IsConst;
        Par.IsOpenArray := TIntfParamInfo(Params.Items[I]).IsOpenArray;
      end;
      Decl.Params.Add(Par);
    end;
    Decl.ResolvedReturnType := AResType;
    FIndirectSlot := Slot;
    EmitCall(Decl, '', AArgs, ASret, True, VIRT_INDIRECT);
  finally
    Decl.Free();
  end;
  if RecvSlot <> '' then
  begin
    UnwStrOpndClose(RecvH);
    EmitOwnedRecvRelease(RecvSlot, AResType, ASret, -1);
  end;
end;

procedure TArm64Backend.EmitIntfMetaSections;
var
  I, J, K: Int;
  ITD, TD: TTypeDecl;
  ID: TInterfaceTypeDesc;
  Intfs: TObjectList;                    { collected TInterfaceTypeDesc; not owned }
  ClassRT, RTWalk: TRecordTypeDesc;
  IntfWalk: TInterfaceTypeDesc;
  Sym, ISym: string;
  IsGen: Boolean;
  IsBareVis: Boolean;
  GII: TGenericInterfaceInstance;
  IDesc: TTypeDesc;
  VSlot: Int;
  MSym, Thunk: string;
  RetType: TTypeDesc;
  Thunks: TStringList;
begin
  if (FIntfDecls.Count = 0) and (FClassDecls.Count = 0) and
     (FGenericIntfInstances.Count = 0) then Exit;
  Thunks := TStringList.Create();
  try
  Self.Emit(SecData());
  { interface typeinfo: the address IS the identity token }
  for I := 0 to FIntfDecls.Count - 1 do
  begin
    ITD := TTypeDecl(FIntfDecls.Items[I]);
    { Define the typeinfo under the SAME owning-unit-prefixed symbol that every
      reference (impllist, Supports/is/as via EmitTypeinfoAddr) computes through
      TypeinfoSymFor — a bare definition here dangled the prefixed references at
      link (LINK-1: typeinfo.Streams_IReaderFrom).  A unit-mangled owner keeps
      it .globl; an RTL unit's copy binds weak so per-object copies
      collapse (GH #174 parity). }
    IDesc := TTypeDesc(ITD.ResolvedDesc);
    if (IDesc = nil) and (FSymTable <> nil) then
      IDesc := FSymTable.FindType(ITD.Name);
    ISym := TypeinfoSymForDesc(IDesc, ITD.Name);
    Self.Emit('.balign 8');
    if (IDesc <> nil) and IsRtlUnit(IDesc.OwningUnit) then
      EmitWeakDef(ISym)
    else
      EmitGloblDef(ISym);
    Self.Emit(Format('%s:', [ISym]));
    Self.Emit(#9'.quad 0');
  end;
  { typeinfo for generic INTERFACE instances (IComparer<Integer> etc): emitted
    WEAK (bare-named) so any object materialising the same instance carries a
    copy the linker dedups (BUG-004), mirroring x86-64/QBE.  Same 1-quad layout
    as a normal interface — the address is the identity token (leg 41). }
  for I := 0 to FGenericIntfInstances.Count - 1 do
  begin
    GII := TGenericInterfaceInstance(FGenericIntfInstances.Items[I]);
    { --no-incremental appends every module to one buffer, and each module
      that uses the instance carries it: define the label once per buffer,
      as the generic class/record/method instances are (the weak binding
      only dedups ACROSS objects; a repeated label is an assembler error:
      "duplicate label: _typeinfo.IMap_string_TGlyphRun"). }
    if not ClaimGenericTypeEmit('intf:' + GII.InstName) then Continue;
    { mangled as every reference to it is }
    Sym := TypeinfoSym(CodegenMangle(GII.InstName));
    Self.Emit('.balign 8');
    EmitWeakDef(Sym);
    Self.Emit(Sym + ':');
    Self.Emit(#9'.quad 0');
  end;
  { itab + impllist per implementing class.  DESCRIPTOR-driven (mirrors
    x86-64/QBE): the implemented-interface set is collected over TWO nested
    dimensions of the resolved type graph — (1) up the CLASS ancestor chain via
    RT.Parent (crosses unit boundaries, unlike a name lookup in FClassDecls;
    BUG-052 F3), and (2) for each implemented interface, up its OWN ancestor
    chain via IntfWalk.Parent (so a base interface of an implemented derived
    interface gets its own itab + impllist entry; BUG-052 F4).  Each collected
    interface — including each inherited base — gets a SEPARATE itab; a base's
    itab is the leading prefix of the derived's (same impl pointers). }
  for I := 0 to FClassDecls.Count - 1 do
  begin
    TD := TTypeDecl(FClassDecls.Items[I]);
    ClassRT := ClassDescOf(TD);
    Intfs := TObjectList.Create(False);   { not owned — descriptors live in the graph }
    try
      RTWalk := ClassRT;
      while RTWalk <> nil do
      begin
        for J := 0 to RTWalk.ImplementsCount() - 1 do
        begin
          IntfWalk := RTWalk.ImplementsIntfAt(J);
          while IntfWalk <> nil do
          begin
            if Intfs.IndexOf(IntfWalk) < 0 then
              Intfs.Add(IntfWalk);
            IntfWalk := IntfWalk.Parent;
          end;
        end;
        RTWalk := RTWalk.Parent;
      end;
      if Intfs.Count = 0 then Continue;
      Sym := ClassSym(TD);
      { A GENERIC INSTANCE (name carries '<') is materialised by every unit
        that touches it, so its itab + impllist must be WEAK bare symbols so
        the linker dedups the copies (BUG-004) — matching how typeinfo/vtable
        are already weak-bound for generics and the x86-64/QBE generic loops. }
      IsGen := Pos('<', TD.Name) >= 0;
      { Visibility of the itab + impllist definitions (LINK-2):
        * generic instance — WEAK bare, deduped across the many objects that
          materialise it (BUG-004);
        * a class in an RTL unit (System/rtl.*/runtime.*) — also WEAK,
          because such a class's symbols are re-emitted by every object
          that inlines it, so a strong .globl would collide (GH #174 parity,
          matching the typeinfo def above and x86-64's BareClass rule);
        * an ordinary class — GLOBL, so the definition in the class's own object
          is visible to an interface assignment / Supports in ANOTHER object
          (without this the cross-object reference dangles at link — LINK-2). }
      IsBareVis := IsGen
        or ((ClassRT <> nil) and IsRtlUnit(ClassRT.OwningUnit));
      for J := 0 to Intfs.Count - 1 do
      begin
        ID := TInterfaceTypeDesc(Intfs.Items[J]);
        { a GENERIC INTERFACE instance's typeinfo is now emitted weak by the
          FGenericIntfInstances loop above, so the impllist's typeinfo.<inst>
          reference resolves (leg 41) — no longer an honest hole. }
        ISym := IntfItabSym(ClassDescOf(TD), TD.Name, ID.Name);
        Self.Emit('.balign 8');
        if IsBareVis then
          EmitWeakDef(ISym)
        else
          EmitGloblDef(ISym);
        Self.Emit(Format('%s:', [ISym]));
        for K := 0 to ID.MethodCount() - 1 do
        begin
          { Resolved from the descriptors: a virtual method dispatches
            through a thunk on Self's vtable, so an override in a descendant
            is reached through this (possibly static-class) itab
            (BUG-20261215-intf-virtual-dispatch); any other method binds to
            its symbol. }
          if ResolveItabEntry(ClassRT, ID, K, VSlot, MSym,
            RetType) then
          begin
            if VSlot >= 0 then
            begin
              { local to the object, beside the itab that names it: a weak
                itab copy another object wins names that object's thunk }
              Thunk := ISym + '.ivt' + IntToStr(K);
              Thunks.Add('.balign 4');
              Thunks.Add(Thunk + ':');
              Thunks.Add(#9'ldr x16, [x0]');
              Thunks.Add(Format(#9'ldr x16, [x16, #%d]', [(VSlot + 1) * 8]));
              Thunks.Add(#9'br x16');
              Self.Emit(#9'.quad ' + Thunk);
            end
            else
              Self.Emit(#9'.quad ' + DarwinSym(CodegenMangle(MSym)));
          end
          { an ABSTRACT interface method (no implementation) points at the
            abort stub; otherwise the vtable-slot ImplName (correct across
            units and for generic-instance clones). }
          else if IsAbstractClassMethod(ClassRT, ID.MethodName(K)) then
            Self.Emit(#9'.quad ' + DarwinSym('_AbstractMethodError'))
          else
            Self.Emit(Format(#9'.quad %s',
              [ItabMethodRefArm64(ClassRT, TD, ID.MethodName(K))]));
        end;
      end;
      Self.Emit('.balign 8');
      { Same visibility rule as the itab above (IsBareVis): weak for a generic
        instance or an RTL unit's class, globl for an ordinary class so
        a cross-object Supports / interface-assignment reference resolves. }
      if IsBareVis then
        EmitWeakDef(ImpllistSym(Sym))
      else
        EmitGloblDef(ImpllistSym(Sym));
      Self.Emit(ImpllistSym(Sym) + ':');
      for J := 0 to Intfs.Count - 1 do
      begin
        ID := TInterfaceTypeDesc(Intfs.Items[J]);
        { the SAME symbol the typeinfo is DEFINED under (TypeinfoSymFor) — a bare
          CodegenMangle here mismatched a prefixed definition/reference (LINK-1). }
        Self.Emit(Format(#9'.quad %s', [TypeinfoSymForDesc(ID, ID.Name)]));
        Self.Emit(Format(#9'.quad %s', [IntfItabSym(ClassDescOf(TD), TD.Name,
          ID.Name)]));
      end;
      Self.Emit(#9'.quad 0');
    finally
      Intfs.Free();
    end;
  end;
  if Thunks.Count > 0 then
  begin
    Self.Emit('.text');
    for I := 0 to Thunks.Count - 1 do
      Self.Emit(Thunks.Strings[I]);
    Self.Emit(SecData());
  end;
  finally
    Thunks.Free();
  end;
end;

function TArm64Backend.ClassImplementsAny(ATD: TTypeDecl): Boolean;
var
  J: Int;
  Walk: TClassTypeDef;
  WalkName: string;
begin
  Result := False;
  Walk := TClassTypeDef(ATD.Def);
  WalkName := ATD.Name;
  while Walk <> nil do
  begin
    if Walk.ImplementsNames.Count > 0 then
    begin
      Result := True;
      Exit;
    end;
    WalkName := Walk.ParentName;
    Walk := nil;
    for J := 0 to FClassDecls.Count - 1 do
      if SameText(TTypeDecl(FClassDecls.Items[J]).Name, WalkName) then
      begin
        Walk := TClassTypeDef(TTypeDecl(FClassDecls.Items[J]).Def);
        Break;
      end;
  end;
end;

function TArm64Backend.FindClassMethodImpl(ATD: TTypeDecl;
  const AName: string): TMethodDecl;
var
  J, K: Int;
  Walk: TClassTypeDef;
  WalkName: string;
  MD: TMethodDecl;
begin
  { walk the ancestor chain for the nearest implementation }
  Result := nil;
  Walk := TClassTypeDef(ATD.Def);
  WalkName := ATD.Name;
  while Walk <> nil do
  begin
    for K := 0 to Walk.Methods.Count - 1 do
    begin
      MD := TMethodDecl(Walk.Methods.Items[K]);
      if SameText(MD.Name, AName) and (MD.Body <> nil) then
      begin
        Result := MD;
        Exit;
      end;
    end;
    WalkName := Walk.ParentName;
    Walk := nil;
    for J := 0 to FClassDecls.Count - 1 do
      if SameText(TTypeDecl(FClassDecls.Items[J]).Name, WalkName) then
      begin
        Walk := TClassTypeDef(TTypeDecl(FClassDecls.Items[J]).Def);
        Break;
      end;
  end;
end;

function TArm64Backend.IsAbstractClassMethod(AClassRT: TRecordTypeDesc;
  const AMethName: string): Boolean;
var
  Slot: Int;
begin
  Result := False;
  if AClassRT = nil then Exit;
  Slot := AClassRT.FindVTableSlot(AMethName);
  if Slot < 0 then Exit;
  Result := AClassRT.VTableEntryAt(Slot).IsAbstract;
end;

function TArm64Backend.ItabMethodRefArm64(AClassRT: TRecordTypeDesc;
  ATD: TTypeDecl; const AMethName: string): string;
var
  Slot: Int;
  E: TVTableEntry;
  Impl: TMethodDecl;
  AncRT: TRecordTypeDesc;
  Sym: string;
begin
  { Prefer the vtable slot's ImplName — it is the fully-qualified label of the
    nearest implementation, correct for a method INHERITED from a (possibly
    cross-unit) ancestor and for a generic-instance clone (CopyVTableFrom
    carries the ImplName down across units).  The QBE ImplName may carry a '$'
    sigil to strip. }
  if AClassRT <> nil then
  begin
    Slot := AClassRT.FindVTableSlot(AMethName);
    if Slot >= 0 then
    begin
      E := AClassRT.VTableEntryAt(Slot);
      if (E <> nil) and (E.ImplName <> '') then
      begin
        if StrAt(E.ImplName, 0) = 36 then   { 36 = '$' }
          Exit(DarwinSym(CodegenMangle(StrCopyTail(E.ImplName, 1))))
        else
          Exit(DarwinSym(CodegenMangle(E.ImplName)));
      end;
    end;
  end;
  { No vtable slot (a non-virtual interface method): fall back to the AST class
    chain for the nearest declaring class + its instance-mangled symbol.  A nil
    result means the implementation is not in this compilation (a non-virtual
    method inherited from a cross-unit ancestor, or an external method with no
    body) — bind it to a bare name would dangle or mis-bind to an unrelated
    global, so keep it an honest error (matching the pre-rewrite behaviour). }
  Impl := FindClassMethodImpl(ATD, AMethName);
  if Impl <> nil then
    Exit(RoutineSym(Impl, AMethName));
  { Not in this compilation's AST -- the declaring ancestor is in another unit.
    Climb the descriptor chain: Parent is populated across units and
    AddMethodSym records every method's emitted symbol, including non-virtual
    ones that have no vtable slot.  First hit is the nearest declarer.  This
    replaces the blanket NotYet below for the case it explicitly called out
    ("a non-virtual method inherited from a cross-unit ancestor"). }
  AncRT := AClassRT;
  while AncRT <> nil do
  begin
    Sym := AncRT.FindMethodSym(AMethName);
    if Sym <> '' then
      Exit(DarwinSym(CodegenMangle(Sym)));
    AncRT := AncRT.Parent;
  end;
  InternalError('no implementation of interface method ''' + AMethName +
    ''' in the class chain (the front end requires every one)', nil);
  Result := '';
end;

procedure TArm64Backend.EmitMethodCallCommon(AMethod: TMethodDecl;
  const AName: string; AArgs: TObjectList);
begin
  { receiver is in x0 — push it (EmitCall pops it back into x0 last) }
  EmitPushX0();
  EmitCall(AMethod, AName, AArgs, '', True, AMethod.VTableSlot);
end;

procedure TArm64Backend.EmitDiscardedPlainCall(AMethod: TMethodDecl;
  const AName: string; AArgs: TObjectList);
var
  RT: TTypeDesc;
  Tmp: string;
begin
  { A call with no receiver (a free routine, a static method) as a
    statement.  A result returned through x8 still needs a real buffer for
    the callee to write -- without one x8 held whatever was left in it --
    and every reference the callee handed over (a string, object or dynamic
    array; a managed record's fields or static array's elements; an
    interface's obj half; a closure's Env) is dropped (x86-64 parity). }
  RT := AMethod.ResolvedReturnType;
  if (RT <> nil) and
     ((RT.Kind = tyInterface) or IsInlineBytesAgg(RT) or IsMethodPtrType(RT) or
      ((RT.Kind = tyRecord) and
       (RecReturnShape(TRecordTypeDesc(RT)) = 0))) then
  begin
    Tmp := '__dret.n' + IntToStr(FJArgN);
    FJArgN := FJArgN + 1;
    if not FFrame.ContainsKey(Tmp) then
      AddLocal(Tmp, RT.RawSize());
    EmitCall(AMethod, AName, AArgs, Tmp);
    if RT.Kind = tyInterface then
    begin
      EmitLoadSlot('x0', Tmp);
      EmitCallSym('_ClassRelease');
    end
    else if ArcTypeHasManagedContent(RT) then
    begin
      Self.Emit(#9'str x19, [sp, #-16]!');
      EmitSlotAddr('x19', Tmp);
      Self.EmitManagedReleaseAt(RT, 'x19', True);
      Self.Emit(#9'ldr x19, [sp], #16');
    end;
    Exit;
  end;
  { a register-returned record holds no references (a managed one goes
    through x8), so only the one-word owned kinds remain }
  EmitCall(AMethod, AName, AArgs);
  if RT <> nil then
  begin
    if RT.IsString() then
      EmitCallSym('_StringRelease')
    else if RT.Kind = tyClass then
      EmitCallSym('_ClassRelease')
    else if RT.Kind = tyDynArray then
      EmitCallSym('_DynArrayRelease');
  end;
end;

procedure TArm64Backend.EmitDiscardedRecMethodCall(AMethod: TMethodDecl;
  const AName: string; AArgs: TObjectList; ART: TTypeDesc; ANode: TASTNode);
var
  Tmp: string;
  Shape: Int;
begin
  { A method call statement whose RECORD result is discarded (L.Next();),
    receiver already in x0.  An sret result still needs a real buffer for the
    callee to write -- without one x8 held whatever was left in it -- and the
    references the callee handed over (a managed record's fields) must be
    dropped.  The free-function twin is in EmitProcCall.  An interface result
    takes the same x8 contract; its owned obj half is released. }
  if not NeedsResultBuffer(ART) then
    InternalError('discarded method call routed to the aggregate path ' +
      'without an aggregate result', ANode);
  Tmp := '__dret.n' + IntToStr(FJArgN);
  FJArgN := FJArgN + 1;
  if not FFrame.ContainsKey(Tmp) then
    AddLocal(Tmp, ART.RawSize());
  if ART.Kind = tyInterface then
  begin
    EmitPushX0();
    EmitCall(AMethod, AName, AArgs, Tmp, True, AMethod.VTableSlot);
    EmitLoadSlot('x0', Tmp);
    EmitCallSym('_ClassRelease');
    Exit;
  end;
  if IsMethodPtrType(ART) then
  begin
    { a closure / method pointer: a 16-byte (Code, Env) value through x8; a
      'reference to' Env carries a +1 the callee handed over }
    EmitPushX0();
    EmitCall(AMethod, AName, AArgs, Tmp, True, AMethod.VTableSlot);
    if TProceduralTypeDesc(ART).IsReference then
    begin
      EmitSlotAddr('x9', Tmp);
      Self.Emit(#9'ldr x0, [x9, #8]');
      EmitCallSym('_ClassRelease');
    end;
    Exit;
  end;
  if IsInlineBytesAgg(ART) then
  begin
    { a static array or jumbo set always comes back through x8; it is not
      a record, so classifying it as one read a garbage shape (a discarded
      Obj.Tri(1) crashed).  A managed array's elements are released at the
      statement end. }
    EmitPushX0();
    EmitCall(AMethod, AName, AArgs, Tmp, True, AMethod.VTableSlot);
    DeferAggRelease(ART);
    Exit;
  end;
  Shape := RecReturnShape(TRecordTypeDesc(ART));
  EmitPushX0();
  if Shape = 0 then
    EmitCall(AMethod, AName, AArgs, Tmp, True, AMethod.VTableSlot)
  else
  begin
    EmitCall(AMethod, AName, AArgs, '', True, AMethod.VTableSlot);
    EmitSlotAddr('x9', Tmp);
    EmitRecRegsStore(Shape, ART.RawSize());
  end;
  if not RecretManagedClean(TRecordTypeDesc(ART)) then
    EmitRecTempFieldReleases(TRecordTypeDesc(ART), Tmp, 0);
end;

procedure TArm64Backend.EmitDiscardedRecStmtOnExpr(AStmt: TMethodCallStmt);
var
  Shim: TMethodCallExpr;
  Tmp: string;
  RT: TTypeDesc;
begin
  { The receiver-expression form (H.F.Make();, Make().Rec();): the
    expression-context dispatcher already owns every receiver shape, so route
    through it with a shim and drop what the discarded result owns -- a
    record's managed fields, an interface's obj half, a closure's Env. }
  RT := AStmt.ResolvedReturnTypeDesc;
  Tmp := '';
  Shim := TMethodCallExpr.Create();
  try
    Shim.ObjectName := AStmt.ObjectName;
    Shim.Name := AStmt.Name;
    Shim.Args := AStmt.Args;
    Shim.ObjExpr := AStmt.ObjExpr;
    Shim.ResolvedMethod := AStmt.ResolvedMethod;
    Shim.ResolvedClassType := AStmt.ResolvedClassType;
    Shim.ResolvedType := AStmt.ResolvedReturnTypeDesc;
    Shim.IsGlobal := AStmt.IsGlobal;
    Shim.IsVarParam := AStmt.IsVarParam;
    Shim.Line := AStmt.Line;
    Shim.Col := AStmt.Col;
    if RT.Kind = tyRecord then
      Tmp := EmitRecCallToRretSlot(Shim)
    else if RT.Kind = tyInterface then
    begin
      if EmitIntfPairToX0X1(Shim, RT) then
        EmitCallSym('_ClassRelease');
    end
    else if IsInlineBytesAgg(RT) then
      { a static array / jumbo set: the expression arm gives the call its
        x8 buffer and defers a managed array's element releases }
      Self.EmitExprToX0(Shim)
    else if not EmitClosureResultToTemp(Shim, Tmp) then
      InternalError('discarded closure-returning call on this receiver',
        AStmt);
  finally
    Shim.Args := nil;      { borrowed -- do not free }
    Shim.ObjExpr := nil;   { borrowed -- do not free }
    Shim.Free();
  end;
  if RT.Kind = tyRecord then
  begin
    if not RecretManagedClean(TRecordTypeDesc(RT)) then
      EmitRecTempFieldReleases(TRecordTypeDesc(RT), Tmp, 0);
  end
  else if IsMethodPtrType(RT) and TProceduralTypeDesc(RT).IsReference then
  begin
    EmitSlotAddr('x9', Tmp);
    Self.Emit(#9'ldr x0, [x9, #8]');
    EmitCallSym('_ClassRelease');
  end;
end;

{ The receiver of a built-in TObject method (InheritsFrom, ToString) to x0:
  an instance pointer, or a metaclass value.  Every receiver form an ordinary
  method call accepts is lowered the same way -- a chained expression, a
  captured variable, a var parameter.  Returns True when x0 is an OWNED +1
  reference (a function or constructor result) the caller must release once
  the call is done, as EmitMethodCallOnExpr does. }
function TArm64Backend.EmitBuiltinReceiverToX0(AExpr: TMethodCallExpr): Boolean;
begin
  Result := False;
  if AExpr.ObjExpr <> nil then
  begin
    Result := ArcExprOwnsRef(AExpr.ObjExpr);
    Self.EmitExprToX0(AExpr.ObjExpr);
    Exit;
  end;
  if AExpr.ObjectName = '' then
    InternalError('built-in method with no receiver (the front end ' +
      'rejects a bare InheritsFrom / ToString)', AExpr);
  if not EmitCapturedBase('x0', AExpr.ObjectName, True, AExpr.IsVarParam) then
  begin
    EmitLoadSlot('x0', AExpr.ObjectName);
    if AExpr.IsVarParam then
      Self.Emit(#9'ldr x0, [x0]');
  end;
end;

{ Release the owned receiver EmitBuiltinReceiverToX0 handed back, parked one
  stack slot up, keeping the call's result in x0. }
procedure TArm64Backend.EmitReleaseParkedReceiver;
begin
  EmitPushX0();               { park the result }
  Self.Emit(#9'ldr x0, [sp, #16]');
  EmitCallSym('_ClassRelease');
  EmitPopTo('x0');
  Self.Emit(#9'add sp, sp, #16');   { drop the receiver copy }
end;

{ A method that runs on the receiver can drop the last reference to it -- a
  dialog's button closing the dialog, Holder.Close() doing Holder := nil --
  and would then run on freed memory.  The caller therefore keeps the
  receiver alive for the call unless a reference of its own already does:
  Self (the caller's caller holds it), Result, and a strong local or by-value
  parameter this frame releases at scope exit.  Anything else -- a global, a
  field, an array element, a [Weak] or [Unretained] variable, a var or const
  parameter, a captured variable -- is retained before the call and released
  at the statement end through a _pendrel slot (so an exception releases it
  too). }
function TArm64Backend.RecvNameIsHeld(const AName: string;
  AIsVarParam: Boolean): Boolean;
begin
  Result := False;
  { a for-in loop's hidden enumerator variable ('__forin.<n>', a global at
    program level) is the loop's own reference and nothing else can assign
    it }
  if Pos('__forin.', AName) = 0 then
    Exit(True);
  if AIsVarParam or IsCaptured(AName) or not IsLocal(AName) then Exit;
  Result := SameText(AName, 'Self') or SameText(AName, 'Result') or
            (FObjLocals.IndexOf(AName) >= 0);
end;

function TArm64Backend.RecvExprIsHeld(AExpr: TASTExpr): Boolean;
var
  IE: TIdentExpr;
begin
  { a [Weak] read already holds its object to the end of the statement }
  if IsWeakSlotRead(AExpr) then
    Exit(True);
  Result := False;
  if not (AExpr is TIdentExpr) then Exit;
  IE := TIdentExpr(AExpr);
  if IE.IsGlobal or IE.IsThreadVar or IE.IsImplicitSelf or
     IE.IsImplicitSelfMethod or IE.IsMetaclassRef or IE.IsConstant or
     (IE.LoweredExpr <> nil) then
    Exit;
  Result := RecvNameIsHeld(IE.Name, IE.ParamMode = pmVar);
end;

function TArm64Backend.RecvCallHolds(AMethod: TMethodDecl;
  ARecvType: TTypeDesc): Boolean;
begin
  { only an INSTANCE receiver is reference counted: a record method's Self
    is an address, a static method has none, and a constructor or destructor
    is called on an instance whose count is not the caller's to touch }
  Result := not FNoRecvHold and (AMethod <> nil) and (ARecvType <> nil) and
            (ARecvType.Kind = tyClass) and not AMethod.IsRecordMethod and
            not AMethod.IsStatic and not AMethod.IsConstructor and
            not SameText(AMethod.Name, 'Destroy');
end;

{ x0 = the receiver: retain it and hand the reference to a _pendrel slot;
  x0 is kept. }
procedure TArm64Backend.EmitHoldRecv;
begin
  EmitPushX0();
  EmitCallSym('_ClassAddRef');
  EmitPopTo('x0');
  DeferNativeClassRelease();
end;

procedure TArm64Backend.EmitHoldNamedRecv(AMethod: TMethodDecl;
  ARecvType: TTypeDesc; const AName: string; AIsVarParam: Boolean);
begin
  if RecvCallHolds(AMethod, ARecvType) and
     not RecvNameIsHeld(AName, AIsVarParam) then
    EmitHoldRecv();
end;

procedure TArm64Backend.EmitMethodCallOnExpr(AMethod: TMethodDecl;
  const AName: string; AArgs: TObjectList; AObjExpr: TASTExpr);
var
  Owned: Boolean;
  Sz: Int;
  SaveTop, RecvH, ResH: Int;
  RecvSlot: string;
begin
  if AMethod.IsRecordMethod and (AObjExpr.ResolvedType <> nil) and
     (AObjExpr.ResolvedType.Kind = tyRecord) and
     ((AObjExpr is TFuncCallExpr) or (AObjExpr is TMethodCallExpr)) then
  begin
    { a record VALUE returned by a call is the receiver
      (TUuid.RandomUuid().ToBytes()).  A record method's Self is an ADDRESS,
      so the result is materialised and copied into a stack temp that lives
      across the call -- the result's scratch may be reused while the arguments
      evaluate.  The bitwise copy MOVES the call result's field references
      into the temp, so a managed record's temp has its fields released once
      the method returns (MoneyFromStr(..).ToString()). }
    Sz := (AObjExpr.ResolvedType.RawSize() + 15) and (not 15);
    EmitRecCallToRret(AObjExpr);           { x0 = the scratch }
    EmitAddSubImm('sub', 'sp', 'sp', Sz);
    Self.Emit(#9'mov x1, x0');
    Self.Emit(#9'mov x0, sp');
    EmitIntLiteral('x2', AObjExpr.ResolvedType.RawSize());
    EmitCallSym('memcpy');
    Self.Emit(#9'mov x0, sp');
    { a managed temp's address, parked: the arguments or the call may raise }
    SaveTop := FOpndTop;
    RecvH := UnwRecArgOpen(AObjExpr);
    EmitPushX0();                          { the receiver EmitCall pops }
    EmitCall(AMethod, AName, AArgs, '', True, AMethod.VTableSlot);
    UnwStrOpndClose(RecvH);
    FOpndTop := SaveTop;
    if not RecretManagedClean(TRecordTypeDesc(AObjExpr.ResolvedType)) then
    begin
      ResH := UnwResultOpen(AMethod.ResolvedReturnType, '', -1);
      EmitRecTempFieldReleases(TRecordTypeDesc(AObjExpr.ResolvedType), '', 0);
      UnwStrOpndClose(ResH);
      FOpndTop := SaveTop;
    end;
    EmitAddSubImm('add', 'sp', 'sp', Sz);  { drop the temp }
    Exit;
  end;
  { chained receiver: the object pointer is the value of AObjExpr.  An
    OWNED +1 receiver (Create()/call result) is kept in a stack slot
    across the call and released afterwards — the transient must outlive
    the method invocation. }
  Owned := ArcExprOwnsRef(AObjExpr);
  if AMethod.IsRecordMethod and (AObjExpr.ResolvedType <> nil) and
     (AObjExpr.ResolvedType.Kind = tyRecord) then
    { a record method's Self is the record's ADDRESS: R.Sum() with R a field
      of Self passed R's first word as the pointer (a segfault) }
    EmitRecAddrToX0(AObjExpr)
  else
  begin
    Self.EmitExprToX0(AObjExpr);
    if not Owned and RecvCallHolds(AMethod, AObjExpr.ResolvedType) and
       not RecvExprIsHeld(AObjExpr) then
      EmitHoldRecv();
  end;
  SaveTop := FOpndTop;
  RecvSlot := '';
  RecvH := -1;
  if Owned then
  begin
    { the copy for the post-call release lives in an x29-relative operand
      slot, the frame's while the arguments and the call run }
    RecvSlot := OpndSlot(FOpndTop);
    FOpndTop := FOpndTop + 1;
    EmitStoreSlot('x0', RecvSlot);
    RecvH := UnwClassSlotOpen(RecvSlot);
  end;
  EmitPushX0();                 { the receiver EmitCall pops into x0 }
  EmitCall(AMethod, AName, AArgs, '', True, AMethod.VTableSlot);
  if Owned then
  begin
    UnwStrOpndClose(RecvH);
    EmitOwnedRecvRelease(RecvSlot, AMethod.ResolvedReturnType, '', -1);
  end;
  FOpndTop := SaveTop;
end;

procedure TArm64Backend.EmitMethodCallStmt(AStmt: TMethodCallStmt);
var
  MD: TMethodDecl;
  PT: TProceduralTypeDesc;
  IsAgg: Boolean;
  Tmp, Dest: string;
  Shape: Int;
begin
  if AStmt.IsProcFieldCall then
  begin
    { Obj.Handler(args); / FInner.Handler(args); -- a call THROUGH a
      procedural-typed field (BUG-20260922) }
    if (AStmt.ProcFieldInfo = nil) or
       not (AStmt.ProcFieldInfo.TypeDesc is TProceduralTypeDesc) then
      InternalError('procedural-field call on a field that is not procedural (the front end resolves only those)', AStmt);
    PT := TProceduralTypeDesc(AStmt.ProcFieldInfo.TypeDesc);
    if AStmt.IsImplicitSelf and (AStmt.ImplicitBaseInfo <> nil) then
    begin
      { FInner.Handler(args) inside a method: Self -> the FInner base (a
        class value or a record address), then the field
        (BUG-20260923-implicit-field-procfield-stmt) }
      EmitLoadSlot('x0', 'Self');
      EmitImplicitBaseStep('x0', AStmt.ImplicitBaseInfo);
      if AStmt.ProcFieldInfo.Offset <> 0 then
        EmitAddSubImm('add', 'x0', 'x0', AStmt.ProcFieldInfo.Offset);
      EmitFatPtrCall('x0', PT, AStmt.Args, IsMethodPtrType(PT));
    end
    else
      EmitProcFieldCall(AStmt.ObjectName, AStmt.ObjExpr, AStmt.IsVarParam,
        False, AStmt.ResolvedClassType, AStmt.ProcFieldInfo, AStmt.Args, AStmt);
    EmitDiscardedProcResult(PT);
    Exit;
  end;
  if AStmt.IsImplicitSelf and (AStmt.ImplicitBaseInfo <> nil) and
     (TMethodDecl(AStmt.ResolvedMethod) = nil) and
     SameText(AStmt.Name, 'Free') and (AStmt.Args.Count = 0) then
  begin
    { FField.Free(): release through the field's address and NIL it —
      the same stale-alias rule as the local-slot Free }
    EmitLoadSlot('x0', 'Self');
    if AStmt.ImplicitBaseInfo.Offset <> 0 then
      EmitAddSubImm('add', 'x0', 'x0', AStmt.ImplicitBaseInfo.Offset);
    Self.Emit(#9'mov x9, x0');
    EmitArcClearAt('x9', '_ClassRelease');
    Exit;
  end;
  if AStmt.IsImplicitSelf and (AStmt.ImplicitBaseInfo <> nil) and
     not AStmt.IsConstructorCall and (AStmt.ResolvedMethod <> nil) and
     ((AStmt.ResolvedClassType = nil) or
      (AStmt.ResolvedClassType.Kind <> tyInterface)) then
  begin
    { method call on a FIELD of Self: FLexer.Next() on a class-typed field
      loads the instance pointer through Self; FC.Inc() on a RECORD-typed
      field passes the field's ADDRESS (a record method's Self) -- loading it
      handed the record's first 8 bytes over as Self and crashed.
      EmitImplicitBaseStep makes exactly that choice. }
    if (AStmt.ResolvedReturnTypeDesc <> nil) and
       NeedsResultBuffer(AStmt.ResolvedReturnTypeDesc) then
    begin
      EmitLoadSlot('x0', 'Self');
      EmitImplicitBaseStep('x0', AStmt.ImplicitBaseInfo);
      if RecvCallHolds(TMethodDecl(AStmt.ResolvedMethod),
           AStmt.ImplicitBaseInfo.TypeDesc) then
        EmitHoldRecv();
      EmitDiscardedRecMethodCall(TMethodDecl(AStmt.ResolvedMethod), AStmt.Name,
        AStmt.Args, AStmt.ResolvedReturnTypeDesc, AStmt);
      Exit;
    end;
    EmitLoadSlot('x0', 'Self');
    EmitImplicitBaseStep('x0', AStmt.ImplicitBaseInfo);
    if RecvCallHolds(TMethodDecl(AStmt.ResolvedMethod),
         AStmt.ImplicitBaseInfo.TypeDesc) then
      EmitHoldRecv();
    EmitMethodCallCommon(TMethodDecl(AStmt.ResolvedMethod), AStmt.Name,
      AStmt.Args);
    if AStmt.ResolvedReturnTypeDesc <> nil then
    begin
      if AStmt.ResolvedReturnTypeDesc.Kind = tyString then
        EmitCallSym('_StringRelease')
      else if AStmt.ResolvedReturnTypeDesc.Kind = tyClass then
        EmitCallSym('_ClassRelease')
      else if AStmt.ResolvedReturnTypeDesc.Kind = tyDynArray then
        EmitCallSym('_DynArrayRelease');
    end;
    Exit;
  end;
  if (AStmt.ResolvedClassType <> nil) and
     (AStmt.ResolvedClassType.Kind = tyInterface) and
     not AStmt.IsConstructorCall and
     ((AStmt.ObjectName <> '') or (AStmt.ObjExpr <> nil)) then
  begin
    { itab dispatch on an interface-typed receiver: a named variable, a var
      parameter, a field of Self (FIntf.M()), or a receiver expression }
    if AStmt.IsImplicitSelf and (AStmt.ImplicitBaseInfo = nil) then
      InternalError('interface dispatch on an implicit-Self receiver with ' +
        'no field (Self is a class value, not an interface)', AStmt);
    if (AStmt.ResolvedReturnTypeDesc <> nil) and
       NeedsResultBuffer(AStmt.ResolvedReturnTypeDesc) then
    begin
      if AStmt.ResolvedReturnTypeDesc.Kind = tyRecord then
      begin
        { a discarded RECORD result: an sret callee still needs a real
          buffer behind x8, and the fields it hands over are released (the
          class-method twin is EmitDiscardedRecMethodCall) }
        Tmp := '__dret.n' + IntToStr(FJArgN);
        FJArgN := FJArgN + 1;
        if not FFrame.ContainsKey(Tmp) then
          AddLocal(Tmp, AStmt.ResolvedReturnTypeDesc.RawSize());
        Shape := RecReturnShape(TRecordTypeDesc(AStmt.ResolvedReturnTypeDesc));
        if Shape = 0 then
          Dest := Tmp
        else
          Dest := '';
        EmitIntfDispatch(AStmt.ObjectName,
          TInterfaceTypeDesc(AStmt.ResolvedClassType),
          TInterfaceTypeDesc(AStmt.ResolvedClassType).MethodIndex(AStmt.Name),
          AStmt.ResolvedReturnTypeDesc,
          AStmt.Args, AStmt.ObjExpr, AStmt.IsVarParam, AStmt.ImplicitBaseInfo,
          Dest);
        if not RecretManagedClean(
                 TRecordTypeDesc(AStmt.ResolvedReturnTypeDesc)) then
        begin
          if Shape <> 0 then
          begin
            EmitSlotAddr('x9', Tmp);
            EmitRecRegsStore(Shape, AStmt.ResolvedReturnTypeDesc.RawSize());
          end;
          EmitRecTempFieldReleases(
            TRecordTypeDesc(AStmt.ResolvedReturnTypeDesc), Tmp, 0);
        end;
        Exit;
      end;
      if IsMethodPtrType(AStmt.ResolvedReturnTypeDesc) then
      begin
        { a discarded closure result: the 16-byte value through x8, its
          'reference to' Env (the callee's +1) dropped }
        Dest := NewFretSlot();
        EmitIntfDispatch(AStmt.ObjectName,
          TInterfaceTypeDesc(AStmt.ResolvedClassType),
          TInterfaceTypeDesc(AStmt.ResolvedClassType).MethodIndex(AStmt.Name),
          AStmt.ResolvedReturnTypeDesc,
          AStmt.Args, AStmt.ObjExpr, AStmt.IsVarParam, AStmt.ImplicitBaseInfo,
          Dest);
        if TProceduralTypeDesc(AStmt.ResolvedReturnTypeDesc).IsReference then
        begin
          EmitSlotAddr('x9', Dest);
          Self.Emit(#9'ldr x0, [x9, #8]');
          EmitCallSym('_ClassRelease');
        end;
        Exit;
      end;
      if IsInlineBytesAgg(AStmt.ResolvedReturnTypeDesc) then
      begin
        { a discarded jumbo-set / static-array result: the callee still
          writes through x8, so it needs a real buffer; a managed static
          array's elements are released at the statement end }
        Tmp := '__jret.n' + IntToStr(FJArgN);
        FJArgN := FJArgN + 1;
        if not FFrame.ContainsKey(Tmp) then
          AddLocal(Tmp, AStmt.ResolvedReturnTypeDesc.RawSize());
        EmitIntfDispatch(AStmt.ObjectName,
          TInterfaceTypeDesc(AStmt.ResolvedClassType),
          TInterfaceTypeDesc(AStmt.ResolvedClassType).MethodIndex(AStmt.Name),
          AStmt.ResolvedReturnTypeDesc,
          AStmt.Args, AStmt.ObjExpr, AStmt.IsVarParam, AStmt.ImplicitBaseInfo,
          Tmp);
        DeferAggRelease(AStmt.ResolvedReturnTypeDesc);
        Exit;
      end;
      { a discarded interface result still uses the x8 sret contract; the
        owned obj half is dropped straight away }
      if AStmt.ResolvedReturnTypeDesc.Kind <> tyInterface then
        InternalError('discarded interface call with a result of this kind',
          AStmt);
      EmitIntfDispatch(AStmt.ObjectName,
        TInterfaceTypeDesc(AStmt.ResolvedClassType),
        TInterfaceTypeDesc(AStmt.ResolvedClassType).MethodIndex(AStmt.Name),
        AStmt.ResolvedReturnTypeDesc,
        AStmt.Args, AStmt.ObjExpr, AStmt.IsVarParam, AStmt.ImplicitBaseInfo,
        '__iret.');
      EmitLoadSlot('x0', '__iret.');
      EmitCallSym('_ClassRelease');
      Exit;
    end;
    EmitIntfDispatch(AStmt.ObjectName,
      TInterfaceTypeDesc(AStmt.ResolvedClassType),
      TInterfaceTypeDesc(AStmt.ResolvedClassType).MethodIndex(AStmt.Name),
      AStmt.ResolvedReturnTypeDesc,
      AStmt.Args, AStmt.ObjExpr, AStmt.IsVarParam, AStmt.ImplicitBaseInfo);
    EmitReleaseDiscardedResult(AStmt.ResolvedReturnTypeDesc);
    Exit;
  end;
  if AStmt.IsConstructorCall and AStmt.IsMetaclassDispatch then
  begin
    { Cls.Create(args); with the result discarded: _ClassCreate hands back
      the instance at +1, the constructor runs for its side effects (through
      the NEW instance's vtable when virtual), and nothing holds the
      reference, so it is released straight away (x86-64 parity).  Cls is
      a variable or any class-reference expression. }
    EmitMetaclassRecvToX0(AStmt.ObjectName, AStmt.ObjExpr, AStmt.IsVarParam);
    MD := TMethodDecl(AStmt.ResolvedMethod);
    if MD <> nil then
      EmitCtorBodyCall(MD, AStmt.Args, nil, '', AStmt.Line)
    else
      EmitDynamicClassCreate(AStmt.Line);
    EmitAfterConstruction(AStmt.ResolvedClassType, True);
    EmitCallSym('_ClassRelease');
    Exit;
  end;
  if AStmt.IsConstructorCall or AStmt.IsImplicitSelf or
     ((AStmt.ObjectName = '') and (AStmt.ObjExpr = nil)
      and not AStmt.IsStaticCall) then
    InternalError('method-call statement with no receiver arm (a ' +
      'constructor statement is metaclass dispatch; a field of Self ' +
      'resolves its method or is Free)', AStmt);
  if (TMethodDecl(AStmt.ResolvedMethod) = nil) and
     SameText(AStmt.Name, 'Free') and (AStmt.Args.Count = 0) then
  begin
    { Obj.Free(): release AND nil the slot — a stale pointer left here
      aliases the next same-size allocation and the following ARC store
      double-releases it (QBE/x86 parity: both nil the slot) }
    if (AStmt.ObjExpr is TFieldAccessExpr) and
       TFieldAccessExpr(AStmt.ObjExpr).IsClassVarRead then
    begin
      { TFoo.StaticVar.Free(): release AND nil the shared global slot }
      EmitDroppedRecv(TFieldAccessExpr(AStmt.ObjExpr).Base);
      EmitArcClearSlot(TFieldAccessExpr(AStmt.ObjExpr).ClassVarEmitName,
        '_ClassRelease');
      Exit;
    end;
    if (AStmt.ObjExpr is TFieldAccessExpr) and
       (TFieldAccessExpr(AStmt.ObjExpr).FieldInfo = nil) and
       ArcExprOwnsRef(AStmt.ObjExpr) then
    begin
      { a GETTER read (H.Foo.Free(), Foo read GetFoo): no slot to nil; the
        getter handed back a +1 and Free drops it }
      Self.EmitExprToX0(AStmt.ObjExpr);
      EmitCallSym('_ClassRelease');
      Exit;
    end;
    if AStmt.ObjExpr is TFieldAccessExpr then
    begin
      { X.Field.Free(): release AND nil through the field's address }
      if TFieldAccessExpr(AStmt.ObjExpr).FieldInfo = nil then
        InternalError('Free on a field access with no field (a getter or ' +
          'static read is owned and took the arm above)', AStmt);
      if TFieldAccessExpr(AStmt.ObjExpr).IsArrayAccess then
      begin
        { X.Arr[I].Free(): release AND nil the ELEMENT the index selects
          (the field's own address is element 0) }
        EmitFieldElemAddr(TFieldAccessExpr(AStmt.ObjExpr));
        Self.Emit(#9'mov x9, x0');
        EmitArcClearAt('x9', '_ClassRelease');
        Exit;
      end;
      if TFieldAccessExpr(AStmt.ObjExpr).Base <> nil then
      begin
        { chained receiver: the base expression yields the instance.  An
          owned transient base (MakeObj().FChild.Free()) is released at the
          statement boundary, after its field has been freed and nilled.
          A RECORD base (A.List.Free(), A a record) is an address: its
          value is its first field, which the field offset would then index
          (BUG-20261128-record-field-free-offset) }
        if (TFieldAccessExpr(AStmt.ObjExpr).Base.ResolvedType <> nil) and
           (TFieldAccessExpr(AStmt.ObjExpr).Base.ResolvedType.Kind = tyRecord) then
          EmitRecAddrToX0(TFieldAccessExpr(AStmt.ObjExpr).Base)
        else
        begin
          Self.EmitExprToX0(TFieldAccessExpr(AStmt.ObjExpr).Base);
          if ArcExprOwnsRef(TFieldAccessExpr(AStmt.ObjExpr).Base) then
            DeferNativeClassRelease();
        end;
        Self.Emit(#9'mov x9, x0');
      end
      else if TFieldAccessExpr(AStmt.ObjExpr).IsImplicitSelf then
        EmitLoadSlot('x9', 'Self')
      else if TFieldAccessExpr(AStmt.ObjExpr).IsClassAccess then
      begin
        EmitLoadSlot('x9', TFieldAccessExpr(AStmt.ObjExpr).RecordName);
        if TFieldAccessExpr(AStmt.ObjExpr).IsVarParam then
          Self.Emit(#9'ldr x9, [x9]');
      end
      else
        EmitRecordBaseAddr('x9', TFieldAccessExpr(AStmt.ObjExpr).RecordName,
          TFieldAccessExpr(AStmt.ObjExpr).IsVarParam);
      if TFieldAccessExpr(AStmt.ObjExpr).FieldInfo.Offset <> 0 then
        EmitAddSubImm('add', 'x9', 'x9',
          TFieldAccessExpr(AStmt.ObjExpr).FieldInfo.Offset);
      Self.Emit(#9'mov x0, x9');
      Self.Emit(#9'mov x9, x0');
      EmitArcClearAt('x9', '_ClassRelease');
      Exit;
    end;
    if ArcIsArrayElemSlot(AStmt.ObjExpr) then
    begin
      { array-element receiver (A[I].Free()): release AND nil the element
        slot — parity with the QBE/x86-64 lowerings.  A stale element
        pointer double-frees when the scope-exit ARC walk releases the
        array's elements again (BUG-016). }
      case TStringSubscriptExpr(AStmt.ObjExpr).StrExpr.ResolvedType.Kind of
        tyStaticArray:
          EmitStaticElemAddr(TStringSubscriptExpr(AStmt.ObjExpr));
      else
        EmitDynElemAddr(TStringSubscriptExpr(AStmt.ObjExpr));
      end;
      Self.Emit(#9'mov x9, x0');
      EmitArcClearAt('x9', '_ClassRelease');
      Exit;
    end;
    if AStmt.ObjExpr <> nil then
    begin
      { general-expression receiver (Sections.Get(I).Free()): the receiver
        is an owned +1 temporary — ArcExprOwnsRef is True for any
        non-constructor method-call result — so Free is a single balanced
        release with no slot to nil (mirrors the x86-64 general branch). }
      Self.EmitExprToX0(AStmt.ObjExpr);
      EmitCallSym('_ClassRelease');
      Exit;
    end;
    if AStmt.IsImplicitSelf then
      InternalError('Free on an implicit-Self receiver with no field (the ' +
        'field form took the arm at the top)', AStmt);
    if EmitCapturedBase('x0', AStmt.ObjectName, False, AStmt.IsVarParam) then
    begin
      { a variable captured from the enclosing routine has no frame slot of
        its own here: free through its storage address (the _cap. pointer)
        and nil it there, in the enclosing routine's frame or env }
      Self.Emit(#9'mov x9, x0');
      EmitArcClearAt('x9', '_ClassRelease');
      Exit;
    end;
    if AStmt.IsVarParam then
    begin
      { the slot holds the caller's ADDRESS: free through it, nil it }
      EmitLoadSlot('x0', AStmt.ObjectName);
      Self.Emit(#9'mov x9, x0');
      EmitArcClearAt('x9', '_ClassRelease');
      Exit;
    end;
    EmitArcClearSlot(AStmt.ObjectName, '_ClassRelease');
    Exit;
  end;
  MD := TMethodDecl(AStmt.ResolvedMethod);
  if MD = nil then
    InternalError('method call ''' + AStmt.Name + ''' with no resolved ' +
      'method (interface calls and Free are lowered above)', AStmt);
  if AStmt.IsStaticCall or MD.IsStatic then
  begin
    EmitDiscardedPlainCall(MD, AStmt.Name, AStmt.Args);
    Exit;
  end;
  { a static array or jumbo set result needs its x8 buffer too: without
    one the callee wrote through whatever x8 held (a discarded K.Tri(3)
    crashed) }
  IsAgg := (AStmt.ResolvedReturnTypeDesc <> nil) and
    NeedsResultBuffer(AStmt.ResolvedReturnTypeDesc);
  if IsAgg and (AStmt.ObjExpr <> nil) then
  begin
    EmitDiscardedRecStmtOnExpr(AStmt);
    Exit;
  end;
  if AStmt.ObjExpr <> nil then
    EmitMethodCallOnExpr(MD, AStmt.Name, AStmt.Args, AStmt.ObjExpr)
  else
  begin
    if MD.IsRecordMethod then
      { Self is the record's ADDRESS — see the expression-call twin below. }
      EmitRecordBaseAddr('x0', AStmt.ObjectName, AStmt.IsVarParam)
    else if not EmitCapturedBase('x0', AStmt.ObjectName, True, AStmt.IsVarParam) then
    begin
      EmitLoadSlot('x0', AStmt.ObjectName);
      if AStmt.IsVarParam then
        Self.Emit(#9'ldr x0, [x0]');
    end;
    EmitHoldNamedRecv(MD, AStmt.ResolvedClassType, AStmt.ObjectName,
      AStmt.IsVarParam);
    if IsAgg then
    begin
      EmitDiscardedRecMethodCall(MD, AStmt.Name, AStmt.Args,
        AStmt.ResolvedReturnTypeDesc, AStmt);
      Exit;
    end;
    EmitMethodCallCommon(MD, AStmt.Name, AStmt.Args);
  end;
  EmitReleaseDiscardedResult(AStmt.ResolvedReturnTypeDesc);
end;

{ A discarded owned result in x0 -- a string, a class reference or a
  dynamic array -- is the caller's to release.  (A dynamic array here
  leaked until the leak tracker learned to see SetLength's blocks.) }
procedure TArm64Backend.EmitReleaseDiscardedResult(AType: TTypeDesc);
begin
  if AType = nil then Exit;
  if AType.Kind = tyString then
    EmitCallSym('_StringRelease')
  else if AType.Kind = tyClass then
    EmitCallSym('_ClassRelease')
  else if AType.Kind = tyDynArray then
    EmitCallSym('_DynArrayRelease');
end;

procedure TArm64Backend.EmitRaiseInvalidCast;
begin
  EmitCallSym('_Raise_InvalidCast');
end;

procedure TArm64Backend.EmitDynIndexCheck(const ABase, AIdx: string);
var
  FailL, OkL: string;
begin
  { One unsigned compare against the Length header (data - 8) rejects a
    negative index too: it reads as a huge unsigned value.  A nil array has
    no header and length 0, so every index fails.  The failure call sits
    inline and is branched over: the RTL routine never returns, so nothing
    follows it but the trap. }
  FailL := NewLabel('rngfail');
  OkL := NewLabel('rngok');
  Self.Emit(Format(#9'cbz %s, %s', [ABase, FailL]));
  Self.Emit(Format(#9'ldur x16, [%s, #-8]', [ABase]));
  Self.Emit(Format(#9'cmp %s, x16', [AIdx]));
  Self.Emit(Format(#9'b.lo %s', [OkL]));
  Self.Emit(FailL + ':');
  EmitRangeFail();
  Self.Emit(OkL + ':');
end;

procedure TArm64Backend.EmitRangeFail();
begin
  { an owned value parked for the store this check guards is released
    first: the raise skips the store that would have taken it over }
  if FRngFailLoad <> '' then
  begin
    if FRngFailSlot <> '' then
      EmitLoadSlot(FRngFailReg, FRngFailSlot)
    else
      Self.Emit(FRngFailLoad);
    if FRngFailRec <> nil then
      Self.EmitRecordFieldReleases(FRngFailRec, FRngFailReg, False)
    else
      EmitCallSym(FRngFailSym);
  end;
  EmitCallSym('_Raise_RangeError');
  Self.Emit(#9'brk #1');
end;

procedure TArm64Backend.EmitIndexCheck(ACall: TFuncCallExpr);
var
  OkL: string;
  Lo, Hi: Int64;
begin
  { x0 := the index, checked (ADR-0144).  One unsigned compare of
    index - Lo against Hi - Lo rejects an index below Lo too: it wraps to a
    huge unsigned value.  An open array's count, High + 1, is 0 when it is
    empty, so every index fails. }
  OkL := NewLabel('rngok');
  Self.EmitExprToX0(TASTExpr(ACall.Args.Items[0]));
  if ACall.Args.Count = 3 then
  begin
    Lo := TIntLiteral(ACall.Args.Items[1]).Value;
    Hi := TIntLiteral(ACall.Args.Items[2]).Value;
    EmitIntLiteral('x16', Lo);
    Self.Emit(#9'sub x16, x0, x16');
    EmitIntLiteral('x17', Hi - Lo);
    Self.Emit(#9'cmp x16, x17');
    Self.Emit(Format(#9'b.ls %s', [OkL]));
  end
  else
  begin
    EmitPushX0();
    Self.EmitExprToX0(TASTExpr(ACall.Args.Items[1]));
    Self.Emit(#9'add x17, x0, #1');
    EmitPopTo('x0');
    Self.Emit(#9'cmp x0, x17');
    Self.Emit(Format(#9'b.lo %s', [OkL]));
  end;
  EmitRangeFail();
  Self.Emit(OkL + ':');
end;

procedure TArm64Backend.ArmRngFailRelease(AElem: TTypeDesc; AOff: Int;
  AOwnedRec: Boolean);
begin
  DisarmRngFailRelease();
  if AElem = nil then
    Exit;
  if AOwnedRec then
  begin
    if (AElem.Kind <> tyRecord) or
       RecretManagedClean(TRecordTypeDesc(AElem)) then
      Exit;
    FRngFailLoad := Format(#9'ldr x19, [sp, #%d]', [AOff]);
    FRngFailReg := 'x19';
    FRngFailRec := TRecordTypeDesc(AElem);
    Exit;
  end;
  if AElem.IsString() then
    FRngFailSym := '_StringRelease'
  else if AElem.Kind in [tyClass, tyInterface] then
    FRngFailSym := '_ClassRelease'
  else if AElem.Kind = tyDynArray then
    FRngFailSym := '_DynArrayRelease'
  else if ArcTypeIsRefClosure(AElem) then
  begin
    { the Env half, retained by the value's evaluation }
    FRngFailSym := '_ClassRelease';
    FRngFailLoad := Format(#9'ldr x0, [sp, #%d]', [AOff + 8]);
    FRngFailReg := 'x0';
    Exit;
  end
  else
    Exit;
  FRngFailLoad := Format(#9'ldr x0, [sp, #%d]', [AOff]);
  FRngFailReg := 'x0';
end;

procedure TArm64Backend.ArmRngFailReleaseSticky(AElem: TTypeDesc; AOff: Int;
  AOwnedRec: Boolean);
var
  SrcOff: Int;
begin
  ArmRngFailRelease(AElem, AOff, AOwnedRec);
  if FRngFailLoad = '' then
    Exit;
  SrcOff := AOff;
  if (not AOwnedRec) and ArcTypeIsRefClosure(AElem) then
    SrcOff := AOff + 8;                         { the Env half }
  FRngFailSlot := '__rngv.n' + IntToStr(FJArgN);
  FJArgN := FJArgN + 1;
  if not FFrame.ContainsKey(FRngFailSlot) then
    AddLocal(FRngFailSlot, 8);
  { copied through x0 (x19 belongs to the caller here) }
  Self.Emit(Format(#9'ldr x0, [sp, #%d]', [SrcOff]));
  EmitStoreSlot('x0', FRngFailSlot);
end;

procedure TArm64Backend.DisarmRngFailRelease;
begin
  FRngFailSlot := '';
  FRngFailLoad := '';
  FRngFailReg := '';
  FRngFailSym := '';
  FRngFailRec := nil;
end;

{ ClassCreate(Cls, args...): construction from a metaclass VALUE.  The
  same lowering as Cls.Create(args) (the IsMetaclassDispatch arm of
  EmitMethodCallExpr): _ClassCreate(typeinfo) allocates, installs the vtable
  and returns the owned +1; the constructor uSemantic resolved on the base
  class then runs on the new instance, dispatching through ITS vtable when
  virtual (EmitMethodCallCommon keys on the VTableSlot), so a derived
  override runs.  No resolved Create means the implicit default ctor. }
procedure TArm64Backend.EmitClassCreate(AExpr: TFuncCallExpr);
var
  CtorArgs: TObjectList;
  I: Int;
begin
  Self.EmitExprToX0(TASTExpr(AExpr.Args.Items[0]));
  if AExpr.ResolvedDecl <> nil then
  begin
    CtorArgs := TObjectList.Create(False);
    try
      for I := 1 to AExpr.Args.Count - 1 do
        CtorArgs.Add(AExpr.Args.Items[I]);
      EmitCtorBodyCall(TMethodDecl(AExpr.ResolvedDecl), CtorArgs, nil, '',
        AExpr.Line);
    finally
      CtorArgs.Free();
    end;
  end
  else
    EmitDynamicClassCreate(AExpr.Line);
  EmitAfterConstruction(nil, True);
end;

procedure TArm64Backend.EmitMethodCallExpr(AExpr: TMethodCallExpr);
var
  MD: TMethodDecl;
  TD: TTypeDecl;
  I: Int;
  Sym: string;
  Owned: Boolean;
  RecvH: Int;
  RecvSlot: string;
begin
  if AExpr.IsConstructorCall then
  begin
    { TFoo.Create(args): _ClassCreate(typeinfo) allocates, installs the
      vtable and takes the +1; a declared constructor body then runs as a
      plain method on the new instance.  A metaclass receiver loads the
      typeinfo VALUE from its variable — _ClassCreate reads size/cleanup/
      vtable from it at runtime, and a virtual constructor dispatches
      through the NEW INSTANCE's vtable (EmitMethodCallCommon keys on the
      ctor's VTableSlot). }
    if AExpr.IsMetaclassDispatch then
    begin
      EmitMetaclassRecvToX0(AExpr.ObjectName, AExpr.ObjExpr, AExpr.IsVarParam);
      MD := TMethodDecl(AExpr.ResolvedMethod);
      { a resolved ctor is CALLED even when Body = nil — imported unit
        interfaces carry declaration stubs; the body lives in the
        owning unit's object }
      if MD <> nil then
        EmitCtorBodyCall(MD, AExpr.Args, nil, '', AExpr.Line)
      else
        EmitDynamicClassCreate(AExpr.Line);
      { MD = nil here means a parameterless ctor with no user body (the
        implicit default constructor).  An undeclared Create* variant WITH
        args never reaches codegen — the semantic pass desugars CreateFmt
        and rejects any other arg-bearing undeclared ctor (BUG-046 fix). }
      EmitAfterConstruction(AExpr.ResolvedClassType, True);
      Exit;
    end;
    Sym := '';
    if AExpr.ResolvedClassType is TRecordTypeDesc then
    begin
      { mangle from the resolved desc, as the class's own emission does
        (ClassSym) -- matching a declaration by NAME picked a unit's class
        over a program class of the same name.  The owning unit's emission
        defines the typeinfo/vtable symbols. }
      if Pos('<', TRecordTypeDesc(AExpr.ResolvedClassType).Name) >= 0 then
        Sym := CodegenMangle(TRecordTypeDesc(AExpr.ResolvedClassType).Name)
      else
        Sym := ClassPrefixOwner(
          TRecordTypeDesc(AExpr.ResolvedClassType).OwningUnit) +
          CodegenMangle(TRecordTypeDesc(AExpr.ResolvedClassType).Name);
    end
    else
      for I := 0 to FClassDecls.Count - 1 do
      begin
        TD := TTypeDecl(FClassDecls.Items[I]);
        if SameText(TD.Name, AExpr.ObjectName) then
        begin
          Sym := ClassSym(TD);
          Break;
        end;
      end;
    if Sym = '' then
      InternalError('constructor for class ''' + AExpr.ObjectName +
        ''' with no resolved class type', AExpr);
    if not (AExpr.ResolvedClassType is TRecordTypeDesc) then
      InternalError('constructor for class ''' + AExpr.ObjectName +
        ''' with no resolved class type', AExpr);
    MD := TMethodDecl(AExpr.ResolvedMethod);
    { called even when Body = nil — imported unit interfaces carry
      declaration stubs; the body lives in the owning unit's object.  The
      instance is allocated once the arguments are evaluated. }
    if MD <> nil then
      EmitCtorBodyCall(MD, AExpr.Args,
        TRecordTypeDesc(AExpr.ResolvedClassType), Sym, AExpr.Line)
    else
      { MD = nil here means a parameterless ctor with no user body (the
        implicit default constructor).  An undeclared Create* variant WITH
        args never reaches codegen — the semantic pass desugars CreateFmt
        and rejects any other arg-bearing undeclared ctor (BUG-046 fix). }
      EmitStaticClassAlloc(TRecordTypeDesc(AExpr.ResolvedClassType), Sym,
        AExpr.Line);
    EmitAfterConstruction(AExpr.ResolvedClassType, False);
    Exit;
  end;
  if AExpr.IsBuiltinToString then
  begin
    { built-in TObject.ToString: always-virtual through vtable slot 1
      (offset 16 past the typeinfo back-pointer).  Returns an owned +1
      string. }
    Owned := EmitBuiltinReceiverToX0(AExpr);
    RecvH := -1;
    if Owned then
    begin
      { the copy for the post-call release, in an x29-relative operand slot:
        an override may raise }
      RecvSlot := OpndSlot(FOpndTop);
      FOpndTop := FOpndTop + 1;
      EmitStoreSlot('x0', RecvSlot);
      RecvH := UnwClassSlotOpen(RecvSlot);
    end;
    Self.Emit(#9'ldr x9, [x0]');
    Self.Emit(#9'ldr x9, [x9, #16]');
    Self.Emit(#9'blr x9');
    if Owned then
    begin
      UnwStrOpndClose(RecvH);
      EmitPushX0();               { park the result }
      EmitLoadSlot('x0', RecvSlot);
      EmitCallSym('_ClassRelease');
      EmitPopTo('x0');
      FOpndTop := FOpndTop - 1;
    end;
    Exit;
  end;
  if AExpr.IsBuiltinInheritsFrom then
  begin
    { _InheritsFrom(child_ti, parent_ti): the receiver is a class
      instance (typeinfo from vtable[0]) or a metaclass variable }
    Owned := EmitBuiltinReceiverToX0(AExpr);
    if Owned then
      EmitPushX0();               { copy for the post-call release }
    if (AExpr.ResolvedClassType <> nil) and
       (AExpr.ResolvedClassType.Kind = tyClass) then
    begin
      Self.Emit(#9'ldr x0, [x0]');    { vtable }
      Self.Emit(#9'ldr x0, [x0]');    { slot 0 = typeinfo }
    end;
    EmitPushX0();
    Self.EmitExprToX0(TASTExpr(AExpr.Args.Items[0]));
    Self.Emit(#9'mov x1, x0');
    EmitPopTo('x0');
    EmitCallSym('_InheritsFrom');
    if Owned then
      EmitReleaseParkedReceiver();
    Exit;
  end;
  if AExpr.IsProcFieldCall then
  begin
    { Obj.Handler(args) in expression position (BUG-20260922); the result
      is left in x0 / d0 by the indirect call }
    EmitProcFieldCall(AExpr.ObjectName, AExpr.ObjExpr, AExpr.IsVarParam,
      False, AExpr.ResolvedClassType, AExpr.ProcFieldInfo, AExpr.Args, AExpr);
    Exit;
  end;
  if AExpr.IsMetaclassDispatch or
     ((AExpr.ObjectName = '') and (AExpr.ObjExpr = nil)
      and not AExpr.IsStaticCall) then
    InternalError('method-call expression with no receiver arm (metaclass ' +
      'dispatch is always a constructor call)', AExpr);
  if (AExpr.ResolvedClassType <> nil) and
     (AExpr.ResolvedClassType.Kind = tyInterface) then
  begin
    if (AExpr.ResolvedType <> nil) and
       IsAggregateReturn(AExpr.ResolvedType) then
      InternalError('aggregate-returning interface call reached the scalar ' +
        'method-call emitter', AExpr);
    EmitIntfDispatch(AExpr.ObjectName,
      TInterfaceTypeDesc(AExpr.ResolvedClassType),
      TInterfaceTypeDesc(AExpr.ResolvedClassType).MethodIndex(AExpr.Name),
      AExpr.ResolvedType,
      AExpr.Args, AExpr.ObjExpr, AExpr.IsVarParam);
    Exit;
  end;
  MD := TMethodDecl(AExpr.ResolvedMethod);
  if MD = nil then
    InternalError('method call ''' + AExpr.Name + ''' with no resolved ' +
      'method (interface calls are lowered above)', AExpr);
  if AExpr.IsStaticCall or MD.IsStatic then
  begin
    { static (class-level) call: no Self, plain call to the mangled name }
    EmitCall(MD, AExpr.Name, AExpr.Args);
    Exit;
  end;
  if AExpr.ObjExpr <> nil then
  begin
    EmitMethodCallOnExpr(MD, AExpr.Name, AExpr.Args, AExpr.ObjExpr);
    Exit;
  end;
  if MD.IsRecordMethod then
    { A record is a VALUE, so Self is its ADDRESS — never its contents.  Loading
      the slot here would pass the record's first 8 bytes as if they were a
      pointer.  EmitRecordBaseAddr also handles the one exception: a true
      var/out receiver whose slot ALREADY holds the caller's address is loaded
      rather than address-taken again. }
    EmitRecordBaseAddr('x0', AExpr.ObjectName, AExpr.IsVarParam)
  else if not EmitCapturedBase('x0', AExpr.ObjectName, True, AExpr.IsVarParam) then
  begin
    EmitLoadSlot('x0', AExpr.ObjectName);
    if AExpr.IsVarParam then
      Self.Emit(#9'ldr x0, [x0]');
  end;
  EmitHoldNamedRecv(MD, AExpr.ResolvedClassType, AExpr.ObjectName,
    AExpr.IsVarParam);
  EmitMethodCallCommon(MD, AExpr.Name, AExpr.Args);
end;

{ ---- program / unit ------------------------------------------------------ }

procedure TArm64Backend.EmitProgram(AProg: TProgram);
var
  MainUnw: string;
  I, J: Int;
  VD:   TVarDecl;
  Decl: TMethodDecl;
  FrameAligned: Int;
  TDcl: TTypeDecl;
  CDef: TClassTypeDef;
  RDef: TRecordTypeDef;
  GRDef: TRecordTypeDef;
  GI: TGenericInstance;
  SavedAsm, BodyBuf: TStringBuilder;
  SavedArmNodes: TStringList;
  SavedArmPos: Int;
begin
  FProgramName := AProg.Name;
  FCurrentUnitName := '';
  FDbgSrcFile := '';
  for I := 0 to AProg.Block.TypeDecls.Count - 1 do
  begin
    TDcl := TTypeDecl(AProg.Block.TypeDecls.Items[I]);
    if TDcl.Def is TClassTypeDef then
      FClassDecls.Add(TDcl)
    else if TDcl.Def is TInterfaceTypeDef then
      FIntfDecls.Add(TDcl)
    else if (TDcl.Def is TTypeAliasDef) or (TDcl.Def is TEnumTypeDef) or
            (TDcl.Def is TSetTypeDef) or (TDcl.Def is TProceduralTypeDef) or
            (TDcl.Def is TGenericTypeDef) or
            (TDcl.Def is TGenericInterfaceDef) or
            (TDcl.Def is TGenericRecordDef) or
            (TDcl.Def is TGenericProcDef) then
      { declaration-only: aliases (incl. 'class of'), enums, sets and
        procedural types need no emission; generic TEMPLATES emit nothing
        either — their INSTANCES arrive monomorphised via the
        GenericInstances lists }
    else if not (TDcl.Def is TRecordTypeDef) then
      InternalError('type declaration of an unknown kind (' +
        TDcl.Def.ClassName + ')', nil)
    else if TRecordTypeDef(TDcl.Def).Methods.Count > 0 then
      { A record with methods: collect it so the bodies emit with the class
        bodies below.  The record itself needs no metadata — no typeinfo, no
        vtable — because record methods are statically bound. }
      FRecordDecls.Add(TDcl);
  end;

  { Program-level variables become globals (int-family only for now). }
  for I := 0 to AProg.Block.Decls.Count - 1 do
  begin
    VD := TVarDecl(AProg.Block.Decls.Items[I]);
    if not (IsIntFam(VD.ResolvedType) or
            ((VD.ResolvedType <> nil) and
             (VD.ResolvedType.Kind in [tyDouble, tySingle, tyString,
                                       tyRecord, tyClass, tyInterface,
                                       tyMetaClass, tyStaticArray,
                                       tyDynArray, tySet,
                                       tyPointer, tyPChar, tyProcedural]))) then
      InternalError('program variable of a type that cannot be declared', VD);
    { A JUMBO set (> 64 members) is an inline byte-array bitmap, so its slot is
      sized from RawSize() -- see the jumbo arm below; it does NOT fall out of
      the generic 8-byte default.  The operations on it go through the _Set*
      RTL helpers. }
    for J := 0 to VD.Names.Count - 1 do
    begin
      FOwnModuleVars.Add('|' + VD.Names.Strings[J]);
      if VD.IsThreadVar then
      begin
        RegisterTlvGlobal(VD.Names.Strings[J], VD);
        Continue;
      end;
      FGlobalNames.Add(VD.Names.Strings[J]);
      { a closure / method-pointer global is a 16-byte fat value (Code, Env). }
      if IsMethodPtrType(VD.ResolvedType) then
        FGlobalSize.Add(VD.Names.Strings[J], 16);
      if VD.InitConst <> nil then
        RegisterGlobalInit(VD.Names.Strings[J], VD);
      NoteManagedGlobal(VD.Names.Strings[J], VD.ResolvedType, VD.IsWeak,
        VD.IsUnretained);
      if VD.ResolvedType.Kind = tyInterface then
      begin
        FGlobalNames.Add(VD.Names.Strings[J] + '.itab');
        FGlobalSize.Add(VD.Names.Strings[J] + '.itab', 8);
      end;
      if VD.ResolvedType.Kind in [tyRecord, tyStaticArray] then
        FGlobalSize.Add(VD.Names.Strings[J], VD.ResolvedType.RawSize())
      else if (VD.ResolvedType is TSetTypeDesc) and
              TSetTypeDesc(VD.ResolvedType).IsJumbo() then
        { a JUMBO set is an inline byte bitmap; RawSize is already rounded
          to 8.  The generic 8 below let Include/_SetInclude write past the
          global into the next one. }
        FGlobalSize.Add(VD.Names.Strings[J], VD.ResolvedType.RawSize())
      else if not IsMethodPtrType(VD.ResolvedType) then
        { a closure / method-pointer global was sized 16 above; this generic
          8 used to overwrite it, so the Env half spilled into the NEXT
          global (it zeroed _g.GRtlPlatform and the next WriteLn crashed) }
        FGlobalSize.Add(VD.Names.Strings[J], 8);
    end;
  end;
  { after the variables, as a unit's teardown releases them }
  RegisterClassVars(AProg.Block.TypeDecls);
  RegisterGenericStatics(AProg.GenericInstances, AProg.GenericRecordInstances);

  { Generic RECORD instances need no registration here — a record carries no
    typeinfo and no vtable, so unlike a generic CLASS instance there is nothing
    to wrap in a synthetic TTypeDecl.  Their method bodies emit with the other
    instance walks in the .text pass below. }

  { generic CLASS instances: wrap each monomorphised clone in a synthetic
    TTypeDecl so it flows through the ordinary class machinery (methods,
    metadata, cleanup, constructor lookup).  All instance symbols emit
    WEAK with bare names — see ClassSym. }
  for I := 0 to AProg.GenericInstances.Count - 1 do
  begin
    GI := TGenericInstance(AProg.GenericInstances.Items[I]);
    { a unit appended to this buffer before the program (a whole-program
      build) already emitted the same instance }
    if not ClaimGenericTypeEmit(GI.TypeName) then Continue;
    { instances that implement interfaces flow through the ordinary class
      machinery too — EmitIntfMetaSections weak-binds their itab + impllist
      (leg 15); the method pointers bind to the clone's own bodies. }
    TDcl := TTypeDecl.Create();
    TDcl.Name := GI.TypeName;
    TDcl.Def := GI.ClassDef;
    TDcl.ResolvedDesc := GI.TypeDesc;
    FGenericDecls.Add(TDcl);
    FClassDecls.Add(TDcl);
    if GI.DefUnitName <> '' then
      FGenericDefUnits.AddObject(GI.DefUnitName, TDcl);
  end;

  { Generic INTERFACE instances (IComparer<Integer> etc): collect them so
    EmitIntfMetaSections can emit their weak typeinfo — the itab/impllist of a
    class implementing them references typeinfo.<inst> (leg 41). }
  for I := 0 to AProg.GenericIntfInstances.Count - 1 do
    FGenericIntfInstances.Add(AProg.GenericIntfInstances.Items[I]);

  Self.Emit('.text');

  { Standalone procedures/functions before $main. }
  for I := 0 to AProg.Block.ProcDecls.Count - 1 do
  begin
    Decl := TMethodDecl(AProg.Block.ProcDecls.Items[I]);
    if Decl.OwnerTypeName <> '' then Continue;   { method stubs: bodies below }
    if Decl.TypeParams <> nil then Continue;     { generic templates }
    if Decl.Body = nil then Continue;            { forward decls }
    if Decl.IsExternal then Continue;            { externals: call-site only }
    EmitFunctionDef(Decl);
  end;

  { Generic function instances: concrete monomorphised bodies, weak-bound
    like every other instance symbol. }
  EmitGenericFuncInstances(AProg.GenericFuncInstances);

  { Generic RECORD instances: each monomorphised clone's method bodies.  A
    record instance needs no typeinfo or vtable, so unlike a generic CLASS
    instance there is no wrapper to build — the bodies emit directly, weak-bound
    so two units instantiating the same specialisation collapse to one
    definition rather than colliding. }
  for I := 0 to AProg.GenericRecordInstances.Count - 1 do
  begin
    if not ClaimGenericTypeEmit(TGenericRecordInstance(
             AProg.GenericRecordInstances.Items[I]).TypeName) then
      Continue;
    GRDef := TGenericRecordInstance(
               AProg.GenericRecordInstances.Items[I]).RecordDef;
    { the clone's Line fields refer to the template's declaring unit }
    FLeakSiteUnit := TGenericRecordInstance(
                       AProg.GenericRecordInstances.Items[I]).DefUnitName;
    for J := 0 to GRDef.Methods.Count - 1 do
    begin
      Decl := TMethodDecl(GRDef.Methods.Items[J]);
      if Decl.Body = nil then Continue;
      EmitFunctionDef(Decl, True);
    end;
  end;
  FLeakSiteUnit := '';

  { Generic METHOD instances (leg 37): a method with its own <T> monomorphised
    at a call site.  Its MethodDecl is a fully concrete method (mangled name via
    ResolvedEmitName, OwnerTypeName set), so it emits exactly like a generic
    function instance — weak-bound for cross-unit dedup. }
  for I := 0 to AProg.GenericMethodInstances.Count - 1 do
    if (TGenericMethodInstance(
          AProg.GenericMethodInstances.Items[I]).MethodDecl.Body <> nil) and
       ClaimGenericTypeEmit(TGenericMethodInstance(
         AProg.GenericMethodInstances.Items[I]).OwnerType + '.' +
         TGenericMethodInstance(AProg.GenericMethodInstances.Items[I]).InstName) then
      EmitFunctionDef(
        TGenericMethodInstance(AProg.GenericMethodInstances.Items[I]).MethodDecl,
        True);

  { Class method bodies (LinkClassMethodImpls placed them on the class
    defs), then the ARC field-cleanup functions.  Skip any unit class already
    emitted by EmitUnit in its own context — re-emitting here (program context,
    FCurrentUnitName='') would mis-resolve impl-section unit globals and emit a
    duplicate method label (leg 39).  Generic-instance wrappers and the
    program's own classes are NOT in FUnitEmittedClasses, so they still emit. }
  for I := 0 to FClassDecls.Count - 1 do
  begin
    if FUnitEmittedClasses.IndexOf(TTypeDecl(FClassDecls.Items[I])) >= 0 then
      Continue;
    CDef := TClassTypeDef(TTypeDecl(FClassDecls.Items[I]).Def);
    { a generic clone's Line fields refer to the template's declaring unit:
      report its allocations there, like x86-64 }
    FLeakSiteUnit := '';
    for J := 0 to FGenericDefUnits.Count - 1 do
      if FGenericDefUnits.Objects[J] = FClassDecls.Items[I] then
        FLeakSiteUnit := FGenericDefUnits.Strings[J];
    for J := 0 to CDef.Methods.Count - 1 do
    begin
      Decl := TMethodDecl(CDef.Methods.Items[J]);
      if Decl.Body = nil then Continue;
      { A generic method TEMPLATE (its own <T>) is not concrete code — skip it,
        like the standalone-func skip above; its monomorphised instances are
        emitted from GenericMethodInstances (leg 37). }
      if Decl.TypeParams <> nil then Continue;
      EmitFunctionDef(Decl,
        Pos('<', TTypeDecl(FClassDecls.Items[I]).Name) >= 0);
    end;
  end;
  FLeakSiteUnit := '';

  { Record method bodies.  Identical to the class walk above — a record method
    is an ordinary function (statically bound, no vtable slot); only its Self
    differs, and that is handled at the CALL site, where the receiver's ADDRESS
    is passed rather than its value. }
  for I := 0 to FRecordDecls.Count - 1 do
  begin
    RDef := TRecordTypeDef(TTypeDecl(FRecordDecls.Items[I]).Def);
    for J := 0 to RDef.Methods.Count - 1 do
    begin
      Decl := TMethodDecl(RDef.Methods.Items[J]);
      if Decl.Body = nil then Continue;      { forward/interface-only decl }
      if Decl.TypeParams <> nil then Continue; { generic template, not code }
      EmitFunctionDef(Decl,
        Pos('<', TTypeDecl(FRecordDecls.Items[I]).Name) >= 0);
    end;
  end;
  EmitClassCleanupFns();

  { _main's frame holds only the hidden for-loop bound slots (program vars
    are globals). }
  FIsFunction := False;
  FExitLabel := NewLabel('mainexit');
  FFrame.Clear();
  FFrameSize := 0;
  FForN := 0;
  Self.DbgBeginFunc('_main');   { the label emitted below }
  AddLocal('__iret.', 16);   { interface-returning call scratch }
  ReservePendRelSlots();   { BUG-048: statement-scoped deferred class releases }
  for I := 0 to AProg.Block.Stmts.Count - 1 do
    RegisterForSlots(TASTStmt(AProg.Block.Stmts.Items[I]));
  FForN := 0;
  FrameAligned := (FFrameSize + 15) and (not 15);

  Self.Emit('');
  EmitGloblDef(DarwinSym('main'));
  Self.Emit('_main:');
  { _main is a routine to the unwind tables too: it owns no slots (program
    variables are globals), but its temporaries -- call arguments, operands
    -- are ranges like any frame's }
  if FUnw <> nil then
  begin
    MainUnw := FUnw.NewLabel('s');
    Self.Emit(MainUnw + ':');
    FUnw.BeginRoutine(MainUnw);
    FUnw.SetCoverage(MainUnw, MainUnw);
  end;
  { Prologue: fp/lr pair + frame chain — ALWAYS (Darwin unwind).  argc/argv
    arrive in x0/x1 and pass straight through to _SetArgs, which must run
    before _BlaiseInit (that clobbers the argument registers).  The body is
    buffered so try statements can lazily grow the frame (see
    EmitFunctionDef). }
  Self.Emit(#9'stp x29, x30, [sp, #-16]!');
  Self.Emit(#9'mov x29, sp');
  SavedAsm := FAsm;
  BodyBuf := TStringBuilder.Create();
  FAsm := BodyBuf;
  TvArmBegin(SavedArmNodes, SavedArmPos);
  FExcDepth := 0;
  FExcSlotN := 0;
  FFinallyBodies.Clear();
  FFinallyForBase.Clear();
  FHeldKinds.Clear();
  FHeldLoops.Clear();
  FLoopExcDepth.Clear();
  EmitCallSym('_SetArgs');
  EmitCallSym('_BlaiseInit');
  { hand the runtime the linked unwind tables, before any unit
    initialisation can raise }
  if FUnw <> nil then
  begin
    Self.Emit(#9'adrp x0, section$start$__DATA$__blaise_unw@PAGE');
    Self.Emit(#9'add x0, x0, section$start$__DATA$__blaise_unw@PAGEOFF');
    Self.Emit(#9'adrp x1, section$end$__DATA$__blaise_unw@PAGE');
    Self.Emit(#9'add x1, x1, section$end$__DATA$__blaise_unw@PAGEOFF');
    EmitCallSym('_UnwindInit');
  end;
  { The target's layout unit (rtl.platform.layout.<os>) is linked by the driver
    but imported by no unit, so it is not among FUnitInits: call its init by
    name, and first, as x86-64 does.  On macOS it prepares the buckets an idle
    fiber worker waits in. }
  EmitCallSym(PlatformLayoutInitSym(FTarget));
  { unit initialization sections, in dependency (append) order }
  for I := 0 to FUnitInits.Count - 1 do
    Self.Emit(Format(#9'bl %s', [FUnitInits.Strings[I]]));
  EmitGenStaticRegistrations(AProg.GenericInstances,
    AProg.GenericRecordInstances);
  { every unit is initialised: hand the runtime the program's teardown, so
    a Halt runs it before it exits, as the end of main does (ADR-0054;
    BUG-20261214-halt-skips-finalization) }
  Self.Emit(Format(#9'adrp x0, %s@PAGE', [DarwinSym(PROG_TEARDOWN_SYM)]));
  Self.Emit(Format(#9'add x0, x0, %s@PAGEOFF', [DarwinSym(PROG_TEARDOWN_SYM)]));
  EmitCallSym('_SetProgramTeardown');
  { --debug: switch the ARC leak tracker on (it registers its own exit-time
    report); strings and dyn-arrays are then tracked by the RTL, class
    instances at each construction site (EmitLeakTrackerRegister).  Mirrors
    x86-64, which enables it at the same point. }
  if FDebugMode then
    EmitCallSym('_LeakTrackerEnable');

  TvArmMark();
  EmitStmtList(AProg.Block.Stmts);

  Self.Emit(FExitLabel + ':');
  { the teardown routine (EmitProgramTeardown), unless a Halt has
    already run it }
  EmitCallSym('_RunProgramTeardown');
  Self.Emit(#9'movz w0, #0');
  Self.Emit(#9'mov sp, x29');
  Self.Emit(#9'ldp x29, x30, [sp], #16');
  Self.Emit(#9'ret');
  if FUnw <> nil then
  begin
    MainUnw := FUnw.NewLabel('e');
    Self.Emit(MainUnw + ':');
    FUnw.EndRoutine(MainUnw);
  end;
  Self.DbgEndFunc();
  TvArmEnd(SavedArmNodes, SavedArmPos);
  FAsm := SavedAsm;
  FrameAligned := (FFrameSize + 15) and (not 15);
  if FrameAligned > 0 then
    EmitAddSubImm('sub', 'sp', 'sp', FrameAligned);
  EmitPendRelSlotsZero();
  FAsm.Append(BodyBuf.ToString());
  BodyBuf.Free();

  EmitProgramTeardown();
  EmitGenStaticReleaseRoutines();
  EmitDynElemHooks();
  EmitUnwindBlock();
  EmitArrayConstData(AProg.Block);
  EmitBodyConstData();
  EmitStrLitSection();
  EmitFloatLitSection();
  EmitGlobalsSection();
  if FClassDecls.Count > 0 then
    EmitClassMetaSections();
  EmitIntfMetaSections();
  EmitTlvSections();
end;

procedure TArm64Backend.EmitTlvSections;
var
  I, Sz: Int;
  Directive: string;
  AnyInit: Boolean;

  procedure EmitStorageLabel(const ASym: string);
  begin
    Self.Emit('.balign 8');
    { threadvars follow the same GH #174 collapse rule as plain globals —
      per-unit objects may each carry a copy of an RTL threadvar, and the
      copies MUST collapse to one (separate TLS slots would be wrong) }
    if FGlobalWeak.IndexOf('__tlv_' + ASym) >= 0 then
      EmitWeakDef('_ts.' + ASym)
    else
      EmitGloblDef('_ts.' + ASym);
    Self.Emit(Format('_ts.%s:', [ASym]));
  end;

begin
  if FTlvGlobals.Count = 0 then Exit;
  { per-thread storage.  An initialised threadvar's initial value goes in
    __thread_data, the image dyld copies into every new thread; the rest are
    zerofill in __thread_bss, sized per variable. }
  AnyInit := False;
  for I := 0 to FTlvGlobals.Count - 1 do
  begin
    if not FGlobalInits.TryGetValue(FTlvGlobals.Strings[I], Directive) then
      Continue;
    if not AnyInit then
      Self.Emit('.section __DATA,__thread_data');
    AnyInit := True;
    EmitStorageLabel(FTlvGlobals.Strings[I]);
    Self.Emit(Directive);
  end;
  Self.Emit('.section __DATA,__thread_bss');
  for I := 0 to FTlvGlobals.Count - 1 do
  begin
    if FGlobalInits.ContainsKey(FTlvGlobals.Strings[I]) then Continue;
    if not FTlvSize.TryGetValue(FTlvGlobals.Strings[I], Sz) then
      Sz := 8;
    EmitStorageLabel(FTlvGlobals.Strings[I]);
    Self.Emit(Format(#9'.zero %d', [Sz]));
  end;
  { TLV descriptors: three quads — thunk, key, storage.  The thunk names dyld's
    bootstrap whose C name is _tlv_bootstrap, so the emitted symbol is
    __tlv_bootstrap (DarwinSym) — the same spelling dyld exports.  dyld rewrites
    the descriptor at load; the access sequence calls through it. }
  Self.Emit('.section __DATA,__thread_vars');
  for I := 0 to FTlvGlobals.Count - 1 do
  begin
    Self.Emit('.balign 8');
    if FGlobalWeak.IndexOf('__tlv_' + FTlvGlobals.Strings[I]) >= 0 then
      EmitWeakDef('_tv.' + FTlvGlobals.Strings[I])
    else
      EmitGloblDef('_tv.' + FTlvGlobals.Strings[I]);
    Self.Emit(Format('_tv.%s:', [FTlvGlobals.Strings[I]]));
    Self.Emit(#9'.quad ' + DarwinSym('_tlv_bootstrap'));
    Self.Emit(#9'.quad 0');
    Self.Emit(Format(#9'.quad _ts.%s', [FTlvGlobals.Strings[I]]));
  end;
  { thread-exit teardown of the managed ones }
  for I := 0 to FTlvGlobals.Count - 1 do
    if ArcScopeExitReleaseKind(
         TVarDecl(FTlvGlobals.Objects[I]).ResolvedType) <> arkNone then
      EmitThreadVarFini(FTlvGlobals.Strings[I],
        TVarDecl(FTlvGlobals.Objects[I]));
end;

{ A managed threadvar's thread-exit teardown: the finaliser _tvf.<Sym>
  releases the CALLING thread's copy and leaves the slot nil (nil first, then
  release, so a destructor that reads the variable sees nil), and the node
  _tvn.<Sym> -- Next, Fini, Registered: runtime.mem's TThreadVarNode --
  that every routine touching the variable arms on entry.  [Weak] slots are
  cleared through _WeakClear; an [Unretained] one owns nothing and is
  only nilled. }
procedure TArm64Backend.EmitThreadVarFini(const ASym: string; AVD: TVarDecl);
var
  Ty: TTypeDesc;
begin
  Ty := AVD.ResolvedType;
  Self.Emit('.text');
  Self.Emit('.p2align 2');
  Self.Emit(Format('_tvf.%s:', [ASym]));
  Self.Emit(#9'stp x29, x30, [sp, #-16]!');
  Self.Emit(#9'mov x29, sp');
  Self.Emit(#9'str x19, [sp, #-16]!');
  EmitTlvAddr(ASym);
  Self.Emit(#9'mov x19, x0');
  case ArcScopeExitReleaseKind(Ty) of
    arkString, arkDynArray, arkClass:
      if AVD.IsWeak then
      begin
        Self.Emit(#9'mov x0, x19');
        EmitCallSym('_WeakClear');
      end
      else if AVD.IsUnretained then
        Self.Emit(#9'str xzr, [x19]')
      else
      begin
        Self.Emit(#9'ldr x0, [x19]');
        Self.Emit(#9'str xzr, [x19]');
        if Ty.IsString() then
          EmitCallSym('_StringRelease')
        else if Ty.Kind = tyDynArray then
          EmitCallSym('_DynArrayRelease')
        else
          EmitCallSym('_ClassRelease');
      end;
    arkIntf:
      { one 16-byte block: object at +0, itab at +8 }
      if AVD.IsWeak then
      begin
        Self.Emit(#9'mov x0, x19');
        EmitCallSym('_WeakClear');
        Self.Emit(#9'str xzr, [x19, #8]');
      end
      else if AVD.IsUnretained then
        Self.Emit(#9'stp xzr, xzr, [x19]')
      else
      begin
        Self.Emit(#9'ldr x0, [x19]');
        Self.Emit(#9'stp xzr, xzr, [x19]');
        EmitCallSym('_ClassRelease');
      end;
    arkRefEnv:
      begin
        { closure: Code at +0, Env at +8 -- the Env is the reference }
        Self.Emit(#9'ldr x0, [x19, #8]');
        Self.Emit(#9'stp xzr, xzr, [x19]');
        EmitCallSym('_ClassRelease');
      end;
    arkAggregate:
      Self.EmitManagedReleaseAt(Ty, 'x19', True);
  else
    { arkNone: an unmanaged threadvar needs no release }
  end;
  Self.Emit(#9'ldr x19, [sp], #16');
  Self.Emit(#9'ldp x29, x30, [sp], #16');
  Self.Emit(#9'ret');
  Self.Emit(SecData());
  Self.Emit('.balign 8');
  if FGlobalWeak.IndexOf('__tlv_' + ASym) >= 0 then
    EmitWeakDef('_tvn.' + ASym)
  else
    EmitGloblDef('_tvn.' + ASym);
  Self.Emit(Format('_tvn.%s:', [ASym]));
  Self.Emit(#9'.quad 0');
  Self.Emit(Format(#9'.quad _tvf.%s', [ASym]));
  Self.Emit(#9'.quad 0');
end;

procedure TArm64Backend.EmitUnit(AUnit: TUnit);
var
  I, J: Int;
  Decl: TMethodDecl;
  UTD: TTypeDecl;
  GI: TGenericInstance;
  GICDef: TClassTypeDef;
  URGDef: TRecordTypeDef;
  SavedUnit: string;
  OwnInstances: TObjectList;  { not owned -- this unit's class instances
                                that no earlier module in the buffer emitted }

  procedure CheckTypeSubset(ATypeDecls: TObjectList);
  var
    K, M: Int;
    UDcl: TTypeDecl;
    UDef: TClassTypeDef;
    URDef: TRecordTypeDef;
    MDcl: TMethodDecl;
  begin
    { pass 1: REGISTER every class/interface decl before any method body
      is emitted — a body may reference a class declared later in the
      same unit (constructor sites resolve through FClassDecls) }
    for K := 0 to ATypeDecls.Count - 1 do
    begin
      UDcl := TTypeDecl(ATypeDecls.Items[K]);
      if UDcl.Def is TClassTypeDef then
        FClassDecls.Add(UDcl)
      else if UDcl.Def is TInterfaceTypeDef then
        FIntfDecls.Add(UDcl);
    end;
    for K := 0 to ATypeDecls.Count - 1 do
    begin
      UDcl := TTypeDecl(ATypeDecls.Items[K]);
      if UDcl.Def is TClassTypeDef then
      begin
        UDef := TClassTypeDef(UDcl.Def);
        { record that this unit class's method bodies are emitted HERE (in unit
          context) so EmitProgram's FClassDecls walk skips them (leg 39). }
        FUnitEmittedClasses.Add(UDcl);
        for M := 0 to UDef.Methods.Count - 1 do
        begin
          MDcl := TMethodDecl(UDef.Methods.Items[M]);
          if MDcl.Body = nil then Continue;
          { generic method template — not concrete code; instances emitted from
            GenericMethodInstances below (leg 37) }
          if MDcl.TypeParams <> nil then Continue;
          EmitFunctionDef(MDcl);
        end;
        Continue;
      end;
      if UDcl.Def is TInterfaceTypeDef then
        { registered in pass 1; typeinfo arrives via EmitIntfMetaSections }
        Continue;
      if (UDcl.Def is TTypeAliasDef) or (UDcl.Def is TEnumTypeDef) or
         (UDcl.Def is TSetTypeDef) or (UDcl.Def is TProceduralTypeDef) or
         (UDcl.Def is TGenericTypeDef) or
         (UDcl.Def is TGenericInterfaceDef) or
         (UDcl.Def is TGenericRecordDef) or
         (UDcl.Def is TGenericProcDef) then
        { declaration-only, same set the program path accepts }
      else if not (UDcl.Def is TRecordTypeDef) then
        InternalError('type declaration of an unknown kind (' +
          UDcl.Def.ClassName + ') in unit ' + AUnit.Name, nil)
      else if TRecordTypeDef(UDcl.Def).Methods.Count > 0 then
      begin
        { Emit the record's method bodies HERE, in this unit's context, exactly
          as the class branch above does — a record method is an ordinary
          statically-bound function.  Emitting in unit context matters for the
          same reason it does for classes: the program-context walk would
          mis-resolve implementation-section unit globals (leg 39). }
        URDef := TRecordTypeDef(UDcl.Def);
        for M := 0 to URDef.Methods.Count - 1 do
        begin
          MDcl := TMethodDecl(URDef.Methods.Items[M]);
          if MDcl.Body = nil then Continue;
          if MDcl.TypeParams <> nil then Continue;
          EmitFunctionDef(MDcl);
        end;
      end;
    end;
  end;

begin
  { Same deliberately-incremental subset as EmitProgram: routines and
    record types lower; everything else stays an honest hole.  Cross-unit
    call sites need nothing here — RoutineSym mangles through the
    semantic pass's ResolvedEmitName on both the definition and the call. }
  FCurrentUnitName := AUnit.Name;
  FDbgSrcFile := AUnit.SourceFile;
  RegisterUnitVars(AUnit.IntfBlock);
  RegisterUnitVars(AUnit.ImplBlock);
  RegisterClassVars(AUnit.IntfBlock.TypeDecls);
  RegisterClassVars(AUnit.ImplBlock.TypeDecls);
  RegisterGenericStatics(AUnit.GenericInstances, AUnit.GenericRecordInstances);
  Self.Emit('.text');
  CheckTypeSubset(AUnit.IntfBlock.TypeDecls);
  CheckTypeSubset(AUnit.ImplBlock.TypeDecls);
  { Generic RECORD instances declared in this unit: emit their method bodies
    here, in unit context, exactly as the program path does.  No wrapper decl
    is built — a record instance has no typeinfo and no vtable — and the bodies
    are weak-bound so duplicates across units collapse at link time. }
  for I := 0 to AUnit.GenericRecordInstances.Count - 1 do
  begin
    if not ClaimGenericTypeEmit(TGenericRecordInstance(
             AUnit.GenericRecordInstances.Items[I]).TypeName) then
      Continue;
    URGDef := TGenericRecordInstance(
                AUnit.GenericRecordInstances.Items[I]).RecordDef;
    FLeakSiteUnit := TGenericRecordInstance(
                       AUnit.GenericRecordInstances.Items[I]).DefUnitName;
    for J := 0 to URGDef.Methods.Count - 1 do
    begin
      Decl := TMethodDecl(URGDef.Methods.Items[J]);
      if Decl.Body = nil then Continue;
      EmitFunctionDef(Decl, True);
    end;
  end;
  FLeakSiteUnit := '';
  { an instance an earlier module in this buffer emitted (a whole-program
    build appends every unit) is left to that copy: a second one redefined
    its vtable, typeinfo and every method label }
  OwnInstances := TObjectList.Create(False);
  for I := 0 to AUnit.GenericInstances.Count - 1 do
    if ClaimGenericTypeEmit(
         TGenericInstance(AUnit.GenericInstances.Items[I]).TypeName) then
      OwnInstances.Add(AUnit.GenericInstances.Items[I]);
  for I := 0 to OwnInstances.Count - 1 do
  begin
    { interface-implementing instances flow through too — their itab +
      impllist are weak-bound in EmitIntfMetaSections (leg 15). }
    UTD := TTypeDecl.Create();
    UTD.Name := TGenericInstance(OwnInstances.Items[I]).TypeName;
    UTD.Def := TGenericInstance(OwnInstances.Items[I]).ClassDef;
    UTD.ResolvedDesc :=
      TGenericInstance(OwnInstances.Items[I]).TypeDesc;
    FGenericDecls.Add(UTD);
    FClassDecls.Add(UTD);
    { This unit emits these instance bodies itself, further down (the
      AUnit.GenericInstances EmitFunctionDef walk).  Register the wrapper so
      EmitProgram's FClassDecls walk skips it — exactly the leg-39 guard used
      for a unit's ordinary classes.  Without this, a whole-program build emits
      the body TWICE into ONE assembly unit and the internal assembler rejects
      the duplicate label (e.g. TListEnumerator_String_Create for any program
      that `uses Classes`).  Weak linkage does not help here: it collapses
      duplicates across OBJECTS, not within a single object. }
    FUnitEmittedClasses.Add(UTD);
  end;
  { generic INTERFACE instances from this unit — weak typeinfo, like the program
    path (leg 41).  Omitting this leaves a unit-scoped instance's typeinfo
    dangling at link. }
  for I := 0 to AUnit.GenericIntfInstances.Count - 1 do
    FGenericIntfInstances.Add(AUnit.GenericIntfInstances.Items[I]);
  EmitGenericFuncInstances(AUnit.GenericFuncInstances);
  { generic METHOD instances (leg 37) — weak-bound like the func instances }
  for I := 0 to AUnit.GenericMethodInstances.Count - 1 do
    if (TGenericMethodInstance(
          AUnit.GenericMethodInstances.Items[I]).MethodDecl.Body <> nil) and
       ClaimGenericTypeEmit(TGenericMethodInstance(
         AUnit.GenericMethodInstances.Items[I]).OwnerType + '.' +
         TGenericMethodInstance(AUnit.GenericMethodInstances.Items[I]).InstName) then
      EmitFunctionDef(
        TGenericMethodInstance(AUnit.GenericMethodInstances.Items[I]).MethodDecl,
        True);

  Self.Emit('.text');

  { Generic CLASS instance method bodies (leg 43).  A unit that materialises
    TList<TMoSymbol>, TDictionary<string,Integer>, etc. must emit those clones'
    method bodies in its own object — weak-bound (bare name) so the linker
    dedups the copies across every object that materialises the same instance
    (BUG-004).  Without this the vtable/itab .quad references (emitted by
    FinalizeEmit's metadata pass) point at symbols nothing defines and the
    link binds them from libSystem → dyld abort at launch (GH #189-class link
    gap; x86-64 does this in EmitClassMethods).  The clone's Line fields refer
    to the DECLARING unit, so swap FCurrentUnitName to DefUnitName for correct
    allocation-site tracking, exactly like x86-64. }
  SavedUnit := FCurrentUnitName;
  for I := 0 to OwnInstances.Count - 1 do
  begin
    GI := TGenericInstance(OwnInstances.Items[I]);
    if GI.DefUnitName <> '' then
      FCurrentUnitName := GI.DefUnitName
    else
      FCurrentUnitName := SavedUnit;
    GICDef := TClassTypeDef(GI.ClassDef);
    for J := 0 to GICDef.Methods.Count - 1 do
    begin
      Decl := TMethodDecl(GICDef.Methods.Items[J]);
      if Decl.Body = nil then Continue;
      if Decl.TypeParams <> nil then Continue;   { generic-method template }
      EmitFunctionDef(Decl, True);               { weak: bare generic-instance name }
    end;
  end;
  FCurrentUnitName := SavedUnit;
  OwnInstances.Free();

  for I := 0 to AUnit.ImplBlock.ProcDecls.Count - 1 do
  begin
    Decl := TMethodDecl(AUnit.ImplBlock.ProcDecls.Items[I]);
    if Decl.OwnerTypeName <> '' then Continue;   { method stubs — types NotYet above }
    if Decl.TypeParams <> nil then Continue;     { generic templates }
    if Decl.Body = nil then Continue;            { forward decls }
    if Decl.IsExternal then Continue;            { externals: call-site only }
    EmitFunctionDef(Decl);
  end;

  { Initialization section: a parameterless <unit>_init routine that _main
    calls (in dependency order) right after _BlaiseInit.  Teardown is
    <unit>.0fini, called at program exit in REVERSE order.  It is emitted on
    the shared UnitNeedsFini predicate -- a finalization section AND/OR
    managed module globals -- the same one the driver uses to register a
    dependency's final call (NoteDepFiniUnit), so the call list and the
    defined symbols cannot drift.  The release walk lives in the unit's OWN
    object, where implementation-section privates are reachable (x86-64
    parity: <Unit>.0fini). }
  if UnitNeedsInit(AUnit) then
    EmitUnitInit(AUnit);
  EmitGenStaticReleaseRoutines();
  if UnitNeedsFini(AUnit) then
    EmitUnitSection(AUnit, AUnit.FinalStmts,
      DarwinSym(UnitFiniSym(AUnit.Name)), FUnitFinals, AUnit);
  EmitArrayConstData(AUnit.IntfBlock);
  EmitArrayConstData(AUnit.ImplBlock);
  FCurrentUnitName := '';
end;

procedure TArm64Backend.EmitUnitInit(AUnit: TUnit);
begin
  EmitUnitSection(AUnit, AUnit.InitStmts,
    DarwinSym(UnitInitSym(AUnit.Name)), FUnitInits, nil);
end;

procedure TArm64Backend.NoteDepInitUnit(const AUnitName: string;
  AHasInit: Boolean);
begin
  { Separate compilation: the dep's <Unit>_init lives in the dep's own object,
    so EmitUnit never ran here to register it.  Record the mangled name so
    EmitProgram's _main still calls it. }
  if AHasInit then
    FUnitInits.Add(DarwinSym(UnitInitSym(AUnitName)));
end;

procedure TArm64Backend.NoteDepFiniUnit(const AUnitName: string;
  AHasFini: Boolean);
begin
  { Teardown twin: the dep's <Unit>.0fini lives in its own object.  AHasFini
    is the shared UnitNeedsFini predicate EmitUnit emits the final on, and the
    mangling matches EmitUnit's exactly.  _main calls the finals in REVERSE
    registration order. }
  if AHasFini then
    FUnitFinals.Add(DarwinSym(UnitFiniSym(AUnitName)));
end;

procedure TArm64Backend.EmitUnitSection(AUnit: TUnit; AStmts: TObjectList;
  const ASym: string; ARegistry: TStringList; AReleaseUnit: TUnit);
var
  I: Int;
  FrameAligned: Int;
  SavedAsm, BodyBuf: TStringBuilder;
  SavedArmNodes: TStringList;
  SavedArmPos: Int;
begin
  ARegistry.Add(ASym);
  FIsFunction := False;
  FResultFloat := False;
  FResultSingle := False;
  FExitLabel := NewLabel('usectexit');
  FFrame.Clear();
  FFrameSize := 0;
  FStrLocals.Clear();
  FRecLocals.Clear();
  FByValRecParams.Clear();
  FCapVarParams.Clear();
  FFrameVarParams.Clear();
  FObjLocals.Clear();
  FWeakLocals.Clear();
  FIntfLocals.Clear();
  FForN := 0;
  AddLocal('__iret.', 16);
  ReservePendRelSlots();   { BUG-048: statement-scoped deferred class releases }
  if AStmts <> nil then
    for I := 0 to AStmts.Count - 1 do
      RegisterForSlots(TASTStmt(AStmts.Items[I]));
  FForN := 0;
  FrameAligned := (FFrameSize + 15) and (not 15);
  Self.Emit('');
  { An RTL unit's final is WEAK, like its globals: every object
    that inlines the RTL unit carries a copy, and the copies must collapse
    rather than multiply-define (x86-64 <Unit>.0fini, GH #191). }
  if (AReleaseUnit <> nil) and IsRtlUnit(AReleaseUnit.Name) then
    EmitWeakDef(ASym)
  else
    EmitGloblDef(ASym);
  Self.Emit(ASym + ':');
  Self.Emit(#9'stp x29, x30, [sp, #-16]!');
  Self.Emit(#9'mov x29, sp');
  SavedAsm := FAsm;
  BodyBuf := TStringBuilder.Create();
  FAsm := BodyBuf;
  TvArmBegin(SavedArmNodes, SavedArmPos);
  FExcDepth := 0;
  FExcSlotN := 0;
  FFinallyBodies.Clear();
  FFinallyForBase.Clear();
  FHeldKinds.Clear();
  FHeldLoops.Clear();
  FLoopExcDepth.Clear();
  TvArmMark();
  { a unit init registers the managed static vars of the generic instances
    the unit instantiates, before its own initialization code runs }
  if ARegistry = FUnitInits then
    EmitGenStaticRegistrations(AUnit.GenericInstances,
      AUnit.GenericRecordInstances);
  if AStmts <> nil then
    EmitStmtList(AStmts);
  Self.Emit(FExitLabel + ':');
  { Teardown: the user finalization code above runs FIRST (it may still read
    the unit's globals), then the unit's managed globals are released --
    after the exit label, so an Exit inside the finalization section does not
    skip them. }
  if AReleaseUnit <> nil then
  begin
    EmitUnitGlobalReleases(AReleaseUnit.IntfBlock);
    EmitUnitGlobalReleases(AReleaseUnit.ImplBlock);
  end;
  Self.Emit(#9'mov sp, x29');
  Self.Emit(#9'ldp x29, x30, [sp], #16');
  Self.Emit(#9'ret');
  TvArmEnd(SavedArmNodes, SavedArmPos);
  FAsm := SavedAsm;
  FrameAligned := (FFrameSize + 15) and (not 15);
  if FrameAligned > 0 then
    EmitAddSubImm('sub', 'sp', 'sp', FrameAligned);
  EmitPendRelSlotsZero();
  FAsm.Append(BodyBuf.ToString());
  BodyBuf.Free();
  FFrame.Clear();
  FFrameSize := 0;
end;

procedure TArm64Backend.NoteManagedGlobal(const AName: string;
  ATy: TTypeDesc; AIsWeak, AIsUnretained: Boolean);
begin
  if AIsUnretained or (ArcScopeExitReleaseKind(ATy) = arkNone) then Exit;
  FManagedGlobals.AddObject(AName, ATy);
  if AIsWeak then
    FWeakGlobals.Add(AName);
end;

{ Release one global in a teardown: the slot AName, of type ATy. }
procedure TArm64Backend.EmitGlobalRelease(const AName: string;
  ATy: TTypeDesc; AIsWeak: Boolean);
begin
  case ArcScopeExitReleaseKind(ATy) of
    arkString:
      begin
        EmitArcClearSlot(AName, '_StringRelease');
      end;
    arkClass, arkIntf:
      if AIsWeak then
      begin
        EmitSlotAddr('x0', AName);
        EmitCallSym('_WeakClear');
      end
      else
      begin
        EmitArcClearSlot(AName, '_ClassRelease');
      end;
    arkDynArray:
      begin
        EmitArcClearSlot(AName, '_DynArrayRelease');
      end;
    arkRefEnv:
      begin
        EmitSlotAddr('x9', AName);
        Self.Emit(#9'ldr x0, [x9, #8]');
        Self.Emit(#9'stp xzr, xzr, [x9]');
        EmitCallSym('_ClassRelease');
      end;
    arkAggregate:
      begin
        Self.Emit(#9'str x19, [sp, #-16]!');
        EmitSlotAddr('x19', AName);
        Self.EmitManagedReleaseAt(ATy, 'x19', True);
        Self.Emit(#9'ldr x19, [sp], #16');
      end;
  else
    { arkNone: an unmanaged global needs no release }
  end;
  FFiniReleased.Add(AName);
end;

{ Release one unit's ARC-managed module globals -- the body of the unit's
  teardown in <unit>.0fini.  Dispatches on the shared ArcScopeExitReleaseKind
  classifier and skips exactly what UnitBlockHasManagedGlobals skips (thread
  vars, [Unretained]), so the predicate that decides whether a final exists
  and the walk inside it agree.  Every symbol released here is recorded in
  FFiniReleased: in a whole-program build the unit's globals also sit in the
  program-exit list, and _main must not release them a second time. }
procedure TArm64Backend.EmitUnitGlobalReleases(ABlock: TBlock);
var
  I, J: Int;
  VD: TVarDecl;
  N: string;
  Statics: TObjectList;
  F: TFieldDecl;
begin
  if ABlock = nil then Exit;
  for I := 0 to ABlock.Decls.Count - 1 do
  begin
    VD := TVarDecl(ABlock.Decls.Items[I]);
    if VD.ResolvedType = nil then Continue;
    if VD.IsThreadVar then Continue;
    if VD.IsUnretained then Continue;
    if ArcScopeExitReleaseKind(VD.ResolvedType) = arkNone then Continue;
    for J := 0 to VD.Names.Count - 1 do
    begin
      N := GlobalSym(VD.Names.Strings[J]);
      EmitGlobalRelease(N, VD.ResolvedType, VD.IsWeak);
    end;
  end;
  Statics := TObjectList.Create(False);
  CollectManagedStatics(ABlock, Statics);
  for I := 0 to Statics.Count - 1 do
  begin
    F := TFieldDecl(Statics.Items[I]);
    EmitGlobalRelease(F.ClassVarEmitName, F.ResolvedType, F.IsWeak);
  end;
end;

{ Static (class-level) variables -- `static var` in a class or record --
  are one shared global each, under the mangled ClassVarEmitName the semantic
  pass stamps (x86-64 parity: RegisterClassVars).  Inside the class's own
  methods the semantic pass rewrites a bare reference to an identifier of
  that name, so registering the global is what makes those loads and stores
  resolve; the qualified TFoo.X forms are lowered against the same slot.
  Managed kinds join the program-exit release list like any global. }
procedure TArm64Backend.RegisterClassVars(ATypeDecls: TObjectList);
var
  I, J: Int;
  TD: TTypeDecl;
  Fields: TObjectList;
  FDecl: TFieldDecl;
  N: string;
  T: TTypeDesc;
begin
  for I := 0 to ATypeDecls.Count - 1 do
  begin
    TD := TTypeDecl(ATypeDecls.Items[I]);
    if TD.Def is TClassTypeDef then
      Fields := TClassTypeDef(TD.Def).Fields
    else if TD.Def is TRecordTypeDef then
      Fields := TRecordTypeDef(TD.Def).Fields
    else
      Continue;
    if Fields = nil then Continue;
    for J := 0 to Fields.Count - 1 do
    begin
      FDecl := TFieldDecl(Fields.Items[J]);
      if not FDecl.IsClassVar or (FDecl.ClassVarEmitName = '') or
         (FDecl.ResolvedType = nil) then
        Continue;
      N := FDecl.ClassVarEmitName;
      T := FDecl.ResolvedType;
      if FGlobalNames.IndexOf(N) >= 0 then Continue;
      FGlobalNames.Add(N);
      NoteManagedGlobal(N, T, FDecl.IsWeak, FDecl.IsUnretained);
      if T.Kind = tyInterface then
      begin
        FGlobalNames.Add(N + '.itab');
        FGlobalSize.Items[N + '.itab'] := 8;
      end;
      if T.Kind in [tyRecord, tyStaticArray] then
        FGlobalSize.Items[N] := T.RawSize()
      else if IsMethodPtrType(T) then
        FGlobalSize.Items[N] := 16
      else
        FGlobalSize.Items[N] := 8;
    end;
  end;
end;

{ The static vars of generic instances: one WEAK global each under the
  bare emit name the semantic pass gives it (DefineGenericStaticVar), so the
  copies every instantiating object carries collapse into one slot at link
  time, as the instance's methods do (BUG-004).  A managed one is NOT added
  to the release list: releasing it in this object's teardown
  would free it while a unit finalized later may still read it, and every
  instantiating object would release the one merged slot.  It is recorded
  in FGenStatic for a release routine and an RTL registration instead. }
procedure TArm64Backend.RegisterGenericStaticFields(AFields: TObjectList);
var
  J: Int;
  F: TFieldDecl;
  N: string;
  T: TTypeDesc;
begin
  if AFields = nil then Exit;
  for J := 0 to AFields.Count - 1 do
  begin
    F := TFieldDecl(AFields.Items[J]);
    if not F.IsClassVar or (F.ClassVarEmitName = '') or
       (F.ResolvedType = nil) then
      Continue;
    N := F.ClassVarEmitName;
    T := F.ResolvedType;
    if FGlobalNames.IndexOf(N) >= 0 then Continue;
    FGlobalNames.Add(N);
    FGlobalWeak.Add(N);
    if T.Kind = tyInterface then
    begin
      FGlobalNames.Add(N + '.itab');
      FGlobalWeak.Add(N + '.itab');
      FGlobalSize.Items[N + '.itab'] := 8;
    end;
    if T.Kind in [tyRecord, tyStaticArray] then
      FGlobalSize.Items[N] := T.RawSize()
    else if IsMethodPtrType(T) then
      FGlobalSize.Items[N] := 16
    else
      FGlobalSize.Items[N] := 8;
    if GenericStaticNeedsRelease(F) then
      FGenStatic.AddObject(N, T);
  end;
end;

procedure TArm64Backend.RegisterGenericStatics(AInstances,
  ARecInstances: TObjectList);
var
  I: Int;
begin
  if AInstances <> nil then
    for I := 0 to AInstances.Count - 1 do
      if TGenericInstance(AInstances.Items[I]).ClassDef <> nil then
        RegisterGenericStaticFields(
          TGenericInstance(AInstances.Items[I]).ClassDef.Fields);
  if ARecInstances <> nil then
    for I := 0 to ARecInstances.Count - 1 do
      if TGenericRecordInstance(ARecInstances.Items[I]).RecordDef <> nil then
        RegisterGenericStaticFields(
          TGenericRecordInstance(ARecInstances.Items[I]).RecordDef.Fields);
end;

{ _StaticSlotRegister(@slot, @slot.release) for each managed static var of
  the instances in the lists; the RTL keeps one entry per slot however many
  objects register it. }
procedure TArm64Backend.EmitGenStaticRegistrations(AInstances,
  ARecInstances: TObjectList);

  procedure RegisterFields(AFields: TObjectList);
  var
    J: Int;
    F: TFieldDecl;
    Rel: string;
  begin
    if AFields = nil then Exit;
    for J := 0 to AFields.Count - 1 do
    begin
      F := TFieldDecl(AFields.Items[J]);
      if not GenericStaticNeedsRelease(F) then Continue;
      Rel := DarwinSym(F.ClassVarEmitName + '.release');
      EmitSlotAddr('x0', F.ClassVarEmitName);
      Self.Emit(Format(#9'adrp x1, %s@PAGE', [Rel]));
      Self.Emit(Format(#9'add x1, x1, %s@PAGEOFF', [Rel]));
      EmitCallSym('_StaticSlotRegister');
    end;
  end;

var
  I: Int;
begin
  if AInstances <> nil then
    for I := 0 to AInstances.Count - 1 do
      if TGenericInstance(AInstances.Items[I]).ClassDef <> nil then
        RegisterFields(TGenericInstance(AInstances.Items[I]).ClassDef.Fields);
  if ARecInstances <> nil then
    for I := 0 to ARecInstances.Count - 1 do
      if TGenericRecordInstance(ARecInstances.Items[I]).RecordDef <> nil then
        RegisterFields(
          TGenericRecordInstance(ARecInstances.Items[I]).RecordDef.Fields);
end;

{ <slot>.release for each managed generic static var this object defines:
  WEAK, like the slot, so the linker keeps one.  It releases the value with
  the same per-kind code the program-exit walk uses, then clears the slot
  (an interface's itab half too), so a second call is harmless. }
procedure TArm64Backend.EmitProgramTeardown;
var
  I: Int;
begin
  Self.Emit('.text');
  Self.Emit('.balign 4');
  Self.Emit(DarwinSym(PROG_TEARDOWN_SYM) + ':');
  Self.Emit(#9'stp x29, x30, [sp, #-16]!');
  Self.Emit(#9'mov x29, sp');
  { the main thread's managed threadvars: it ends with exit(), not a thread
    exit, so its copies are released here -- first, as a worker's are while
    every unit is still alive (runtime.mem _ThreadVarsRelease) }
  EmitCallSym('_ThreadVarsRelease');
  { Then the program's own globals, BEFORE any unit is finalised: teardown
    is reverse initialisation order and the program body ran after every
    unit's initialisation (x86-64 parity; language-rationale, "Unit
    Teardown").  Each is cleared before its release, so a destructor the
    release runs finds it nil, as after an assignment of nil.  A unit-owned global is released by its unit's final below,
    never here (FFiniReleased) -- in a whole-program build the unit's
    globals share this list with the program's. }
  for I := 0 to FManagedGlobals.Count - 1 do
    if FFiniReleased.IndexOf(FManagedGlobals.Strings[I]) < 0 then
      EmitGlobalRelease(FManagedGlobals.Strings[I],
        TTypeDesc(FManagedGlobals.Objects[I]),
        FWeakGlobals.IndexOf(FManagedGlobals.Strings[I]) >= 0);
  { last, the unit teardowns in REVERSE initialisation order: each runs its
    finalization section, then releases the unit's managed globals }
  for I := FUnitFinals.Count - 1 downto 0 do
    Self.Emit(Format(#9'bl %s', [FUnitFinals.Strings[I]]));
  { the static vars of generic instances, after EVERY unit's final: a unit
    finalized late may still read one (runtime.arc _StaticSlotsRelease) }
  EmitCallSym('_StaticSlotsRelease');
  Self.Emit(#9'ldp x29, x30, [sp], #16');
  Self.Emit(#9'ret');
end;

procedure TArm64Backend.EmitGenStaticReleaseRoutines;
var
  I, K, Sz, Off: Int;
  N, Rel: string;
  T: TTypeDesc;
begin
  for I := 0 to FGenStatic.Count - 1 do
  begin
    N := FGenStatic.Strings[I];
    if FGenStaticEmitted.IndexOf(N) >= 0 then Continue;
    FGenStaticEmitted.Add(N);
    T := TTypeDesc(FGenStatic.Objects[I]);
    Rel := DarwinSym(N + '.release');
    Self.Emit('.text');
    Self.Emit('.balign 4');
    EmitWeakDef(Rel);
    Self.Emit(Rel + ':');
    Self.Emit(#9'stp x29, x30, [sp, #-16]!');
    Self.Emit(#9'mov x29, sp');
    case ArcScopeExitReleaseKind(T) of
      arkString:
        begin
          EmitArcClearSlot(N, '_StringRelease');
        end;
      arkClass, arkIntf:
        begin
          EmitArcClearSlot(N, '_ClassRelease');
        end;
      arkDynArray:
        begin
          EmitArcClearSlot(N, '_DynArrayRelease');
        end;
      arkRefEnv:
        begin
          EmitSlotAddr('x9', N);
          Self.Emit(#9'ldr x0, [x9, #8]');
          Self.Emit(#9'stp xzr, xzr, [x9]');
          EmitCallSym('_ClassRelease');
        end;
      arkAggregate:
        begin
          Self.Emit(#9'str x19, [sp, #-16]!');
          EmitSlotAddr('x19', N);
          Self.EmitManagedReleaseAt(T, 'x19', True);
          Self.Emit(#9'ldr x19, [sp], #16');
        end;
    end;
    { clear the slot, a word at a time (any size is a multiple of 8: a
      global's .zero block is) }
    if not FGlobalSize.TryGetValue(N, Sz) then
      Sz := 8;
    EmitSlotAddr('x9', N);
    Off := 0;
    K := 0;
    while K < Sz do
    begin
      if Off > 32760 then
      begin
        Self.Emit(#9'add x9, x9, #4096');
        Off := Off - 4096;
      end;
      if Sz - K >= 8 then
      begin
        Self.Emit(Format(#9'str xzr, [x9, #%d]', [Off]));
        K := K + 8;
        Off := Off + 8;
      end
      else
      begin
        Self.Emit(Format(#9'strb wzr, [x9, #%d]', [Off]));
        K := K + 1;
        Off := Off + 1;
      end;
    end;
    if T.Kind = tyInterface then
    begin
      EmitSlotAddr('x9', N + '.itab');
      Self.Emit(#9'str xzr, [x9]');
    end;
    Self.Emit(#9'ldp x29, x30, [sp], #16');
    Self.Emit(#9'ret');
  end;
end;

procedure TArm64Backend.RegisterUnitVars(ABlock: TBlock);
var
  I, J: Int;
  VD: TVarDecl;
  N: string;
begin
  for I := 0 to ABlock.Decls.Count - 1 do
  begin
    VD := TVarDecl(ABlock.Decls.Items[I]);
    if not (IsIntFam(VD.ResolvedType) or
            ((VD.ResolvedType <> nil) and
             (VD.ResolvedType.Kind in [tyDouble, tySingle, tyString,
                                       tyRecord, tyClass, tyInterface,
                                       tyMetaClass, tyStaticArray,
                                       tyDynArray, tySet,
                                       tyPointer, tyPChar,
                                       tyProcedural]))) then
      InternalError('unit variable of a type that cannot be declared', VD);
    { A JUMBO set (> 64 members) is an inline byte-array bitmap, so its slot is
      sized from RawSize() -- see the jumbo arm below; it does NOT fall out of
      the generic 8-byte default.  The operations on it go through the _Set*
      RTL helpers. }

    for J := 0 to VD.Names.Count - 1 do
    begin
      FModuleVarNames.Add(VD.Names.Strings[J]);
      FOwnModuleVars.Add(FCurrentUnitName + '|' + VD.Names.Strings[J]);
      { register under the owning-unit-prefixed symbol so same-named vars
        in different units (or the program) cannot collide }
      N := GlobalSym(VD.Names.Strings[J]);
      if VD.IsThreadVar then
      begin
        { an RTL-unit threadvar collapses across objects like a plain RTL
          global (GH #174) -- separate TLS slots would be wrong }
        if (FCurrentUnitName <> '') and IsRtlUnit(FCurrentUnitName) then
          FGlobalWeak.Add('__tlv_' + N);
        RegisterTlvGlobal(N, VD);
        Continue;
      end;
      FGlobalNames.Add(N);
      { an RTL-unit global is one every inlining object
        re-defines — weak binding lets the copies collapse (GH #174) }
      if (FCurrentUnitName <> '') and IsRtlUnit(FCurrentUnitName) then
        FGlobalWeak.Add(N);
      if VD.InitConst <> nil then
        RegisterGlobalInit(N, VD);
      NoteManagedGlobal(N, VD.ResolvedType, VD.IsWeak, VD.IsUnretained);
      if VD.ResolvedType.Kind = tyInterface then
      begin
        FGlobalNames.Add(N + '.itab');
        FGlobalSize.Add(N + '.itab', 8);
      end;
      if VD.ResolvedType.Kind in [tyRecord, tyStaticArray] then
        FGlobalSize.Add(N, VD.ResolvedType.RawSize())
      else if IsMethodPtrType(VD.ResolvedType) then
        FGlobalSize.Add(N, 16)    { closure / method-pointer: Code + Env }
      else if (VD.ResolvedType is TSetTypeDesc) and
              TSetTypeDesc(VD.ResolvedType).IsJumbo() then
        FGlobalSize.Add(N, VD.ResolvedType.RawSize())   { inline bitmap }
      else
        FGlobalSize.Add(N, 8);
    end;
  end;
end;

const
  { the start of an object's text, for its unwind table }
  TEXT_START = 'Lunw.lo';

{ The object's unwind block (docs/exception-unwind-cleanup-design.adoc):
  a label closing the object's text, then the block in __DATA,__blaise_unw.
  Once per object; the section is .text again afterwards. }
procedure TArm64Backend.EmitUnwindBlock;
var
  Hi, Lo: string;
  I: Int;
begin
  if (FUnw = nil) or FUnwDone then Exit;
  FUnwDone := True;
  Hi := FUnw.NewLabel('hi');
  Lo := '';
  if FTarget.OS = osMacOS then
    Lo := TEXT_START;
  { the label closes the object's text: switch back to it, since the last
    thing emitted may have been data (an RTL unit's tail is) }
  if FUnw.HasText() then
  begin
    Self.Emit('.text');
    { each aggregate's release hook (x0 = its address): releases and zeroes
      every managed field or element }
    for I := 0 to FUnwAggTypes.Count - 1 do
    begin
      Self.Emit(FUnwAggLbls.Strings[I] + ':');
      Self.Emit(#9'stp x29, x30, [sp, #-16]!');
      Self.Emit(#9'mov x29, sp');
      Self.Emit(#9'str x19, [sp, #-16]!');
      Self.Emit(#9'mov x19, x0');
      Self.EmitManagedReleaseAt(FUnwAggTypes.Get(I), 'x19', True);
      Self.Emit(#9'ldr x19, [sp], #16');
      Self.Emit(#9'ldp x29, x30, [sp], #16');
      Self.Emit(#9'ret');
    end;
    Self.Emit(Hi + ':');
  end;
  FAsm.Append(FUnw.BlockText(#9'.section __DATA,__blaise_unw', #9'.p2align 3',
    '.word', Hi, Lo));
  Self.Emit('.text');
end;

function TArm64Backend.OutputText: string;
var
  Lead: string;
begin
  Result := inherited OutputText();
  if FTarget.OS <> osMacOS then
    Exit;
  Lead := '';
  if Pos(TEXT_START, Result) >= 0 then
    Lead := TEXT_START + ':' + #10;
  if Pos('.weak_definition ', Result) >= 0 then
    Lead := Lead + #9'nop' + #10 +
      SecData() + #10 + '.balign 8' + #10 + #9'.quad 0' + #10 +
      SecBss() + #10 + '.balign 8' + #10 + #9'.zero 8' + #10 +
      '.text' + #10;
  if Lead <> '' then
    Result := '.text' + #10 + Lead + Result;
end;

procedure TArm64Backend.FinalizeEmit;
begin
  { once per buffer, as on x86-64: GenerateUnit finalises, and GetOutput
    finalises a separate compile that has not been -- without the guard a
    unit's output read back through GetOutput carried every data section,
    threadvar and finaliser twice }
  if FFinalized then Exit;
  FFinalized := True;
  { unit-as-top compiles (separate compilation) emit their data sections
    here — EmitProgram has its own inline tail.  Without this a unit
    object DEFINES none of its globals/literals/metadata/cleanup fns and
    every cross-object reference dangles at link (or worse: the Mach-O
    linker's underscore rule turns a missing _FieldCleanup.X into a
    phantom libSystem import). }
  Self.Emit('.text');
  if FClassDecls.Count > 0 then
    EmitClassCleanupFns();
  EmitDynElemHooks();
  EmitUnwindBlock();
  EmitBodyConstData();
  EmitStrLitSection();
  EmitFloatLitSection();
  EmitGlobalsSection();
  if FClassDecls.Count > 0 then
    EmitClassMetaSections();
  EmitIntfMetaSections();
  EmitTlvSections();
end;

{ ---- ARC walk primitives ------------------------------------------------- }

function TArm64Backend.ArcNestedBaseReg: string;
begin
  Result := 'x20';
end;

function TArm64Backend.UnwAggBaseOpen(AType: TTypeDesc;
  const ABaseReg: string): Int;
var
  Slot, Lbl: string;
  Off: Int;
begin
  Result := -1;
  if (FUnw = nil) or (not FUnw.InRoutine()) then Exit;
  Slot := OpndSlot(FOpndTop);
  if not FFrame.TryGetValue(Slot, Off) then Exit;
  FOpndTop := FOpndTop + 1;
  EmitStoreSlot(ABaseReg, Slot);
  Result := FUnw.OpenRange(UNW_AGG, -Off, UNW_F_INDIRECT,
    UnwAggHookPtr(AType), False, Lbl);
  if Lbl <> '' then Self.Emit(Lbl + ':');
end;

procedure TArm64Backend.UnwAggBaseClose(AHandle: Int);
begin
  UnwStrOpndClose(AHandle);
  FOpndTop := FOpndTop - 1;
end;

procedure TArm64Backend.ArcPushNestedBase(AOffset: Int;
  const ABaseReg: string);
begin
  { Save the nested-base scratch as a full 16-byte slot (sp alignment holds
    across the recursion's runtime calls), then derive parent+offset. }
  Self.Emit(#9'str x20, [sp, #-16]!');
  if AOffset > 0 then
    Self.Emit(Format(#9'add x20, %s, #%d', [ABaseReg, AOffset]))
  else
    Self.Emit(Format(#9'mov x20, %s', [ABaseReg]));
end;

procedure TArm64Backend.ArcPopNestedBase;
begin
  Self.Emit(#9'ldr x20, [sp], #16');
end;

procedure TArm64Backend.EmitWeakReleaseAt(AOffset: Int;
  const ABaseReg: string; AZero: Boolean);
begin
  if not AZero then
  begin
    Self.Emit(Format(#9'ldr x0, [%s, #%d]', [ABaseReg, AOffset]));
    EmitCallSym('_WeakRelease');
    Exit;
  end;
  if AOffset > 0 then
    Self.Emit(Format(#9'add x0, %s, #%d', [ABaseReg, AOffset]))
  else
    Self.Emit(Format(#9'mov x0, %s', [ABaseReg]));
  EmitCallSym('_WeakClear');
end;

procedure TArm64Backend.EmitWeakRetainAt(AOffset: Int;
  const ABaseReg: string);
begin
  Self.Emit(Format(#9'ldr x0, [%s, #%d]', [ABaseReg, AOffset]));
  EmitCallSym('_WeakAddRef');
end;

procedure TArm64Backend.EmitReleaseSlotAt(AType: TTypeDesc; AOffset: Int;
  const ABaseReg: string; AZero: Boolean);
begin
  { a zeroed slot is cleared BEFORE its release: code the release runs (a
    destructor) then finds it nil, not the instance being destroyed
    (BUG-20261217-arc-store-releases-before-store), and a destructor that
    raises mid-walk, starting an unwind that may run the same release
    hook again, finds the field already nil }
  Self.Emit(Format(#9'ldr x0, [%s, #%d]', [ABaseReg, AOffset]));
  if AZero then
    Self.Emit(Format(#9'str xzr, [%s, #%d]', [ABaseReg, AOffset]));
  if AType.IsString() then
    EmitCallSym('_StringRelease')
  else if AType.Kind = tyDynArray then
    EmitCallSym('_DynArrayRelease')
  else
    { tyClass and tyInterface release the obj slot via _ClassRelease }
    EmitCallSym('_ClassRelease');
end;

procedure TArm64Backend.EmitRetainSlotAt(AType: TTypeDesc; AOffset: Int;
  const ABaseReg: string);
begin
  Self.Emit(Format(#9'ldr x0, [%s, #%d]', [ABaseReg, AOffset]));
  if AType.IsString() then
    EmitCallSym('_StringAddRef')
  else if AType.Kind = tyDynArray then
    EmitCallSym('_DynArrayAddRef')
  else
    EmitCallSym('_ClassAddRef');
end;

procedure TArm64Backend.ArcEnterArrayWalk(const ABaseReg: string);
begin
  { x21 anchors the array base, x20 derives each element — saved as a PAIR
    so sp stays 16-aligned at the per-element release/retain calls. }
  Self.Emit(#9'stp x21, x20, [sp, #-16]!');
  Self.Emit(Format(#9'mov x21, %s', [ABaseReg]));
end;

procedure TArm64Backend.ArcArrayElemAddr(AByteOffset: Int);
begin
  { The element offset is unbounded — an array of 6000 managed elements walks
    past 48000 bytes — but an add-immediate encodes only 12 bits.  Go through
    EmitAddSubImm, which materialises anything over 4095 via x16, instead of
    emitting a raw `add #imm` that the assembler then rejects outright
    ("add/sub immediate out of range: 4096", 2026-07-23). }
  if AByteOffset > 0 then
    EmitAddSubImm('add', 'x20', 'x21', AByteOffset)
  else
    Self.Emit(#9'mov x20, x21');
end;

function TArm64Backend.ArcArrayElemReg: string;
begin
  Result := 'x20';
end;

procedure TArm64Backend.ArcLeaveArrayWalk;
begin
  Self.Emit(#9'ldp x21, x20, [sp], #16');
end;

end.
