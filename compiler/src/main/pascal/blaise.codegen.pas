{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit blaise.codegen;

{ Backend-neutral code-generator contract.

  The native backend (blaise.codegen.native.TCodeGenNative) implements
  ICodeGen, so the driver in Blaise.pas runs one codegen sequence against the
  interface rather than branching per backend.

  ICodeGen covers only what the driver invokes polymorphically.  Backend-
  specific configuration (e.g. the native backend's SetTarget) stays on the
  concrete class and is applied before the object is assigned to an ICodeGen
  variable.

  Lifetime: ICodeGen is ARC-managed.  Assign a freshly-created concrete
  codegen to an ICodeGen variable and let it go out of scope — no manual
  Free.  (Mixing an explicit Free with ARC would double-free.) }

interface

uses
  SysUtils, Classes, contnrs, uAST, uSymbolTable, uDebugFacts, blaise.codegen.target,
  uStrCompat, uRtlNames;

const
  { A buffer for the bitmap of a set too large for a register: 256 members,
    the most a set can have. }
  SET_SLOT_BYTES = 32;

type
  TRecReturnClass = (
    rcSret,
    rcInt1,
    rcInt2,
    rcSSE1,
    rcSSE2,
    rcIntSSE,
    rcSSEInt
  );

  { How a scope-exit ARC teardown walk must dispose of one variable, keyed on
    its type alone.  See ArcScopeExitReleaseKind. }
  TArcReleaseKind = (
    arkNone,        { no ARC content — emit nothing }
    arkString,      { _StringRelease on the slot value }
    arkClass,       { _ClassRelease on the slot value (or _WeakClear on the
                      slot ADDRESS when the decl is [Weak]) }
    arkIntf,        { _ClassRelease on the _obj half (or _WeakClear on its
                      address when [Weak]); the itab half is static rodata }
    arkDynArray,    { _DynArrayRelease on the slot value }
    arkRefEnv,      { 'reference to' fat value: _ClassRelease the env pointer
                      in the Data half at offset +8 }
    arkAggregate    { record or static array with managed content — walk it
                      via the shared EmitManagedReleaseAt/EmitRecordFieldReleases
                      helpers rather than a direct release call }
  );

  ICodeGen = interface
    { Single-file program compilation: reset output and emit all IR. }
    procedure Generate(AProg: TProgram);

    { Single-unit compilation in isolation. }
    procedure GenerateUnit(AUnit: TUnit);

    { Provide the global symbol table before AppendUnit/AppendProgram so
      class typeinfo, vtable, and field-cleanup data can be emitted. }
    procedure SetSymbolTable(ASymTable: TSymbolTable);

    { Enable backend debug/leak-tracking behaviour. }
    procedure SetDebugMode(AEnabled: Boolean);

    { Enable OPDF-debug code shaping.  When on, the backend emits class vtables
      as exported (global) symbols so the separately-assembled .opdf section can
      reference them across object files (the OPDF class record stores each
      class's VMTAddress for runtime dynamic-type resolution).  Off by default,
      so normal builds are byte-for-byte unchanged. }
    procedure SetOpdfMode(AEnabled: Boolean);

    { Codegen-collected debug facts for the OPDF emitter (exact frame
      offsets, per-statement line labels, function extents).  Only the
      native backend produces them; a codegen that returns nil leaves the
      OPDF emitter to its approximate AST walk. }
    function  GetDebugFacts: TDbgFacts;

    { Multi-unit compilation: append unit IR to existing output without
      resetting the output buffer or string-literal table. }
    procedure AppendUnit(AUnit: TUnit);

    { Append program IR after one or more AppendUnit calls. }
    procedure AppendProgram(AProg: TProgram);

    { Incremental / separate-compilation: when a dependency unit's BODY is
      compiled elsewhere (its own .o) and therefore NOT emitted here via
      AppendUnit, the program startup must still call that unit's
      <Unit>_init() if it has an initialization section.  This registers the
      unit name into the init-call list (in dependency order) WITHOUT emitting
      any body, so AppendProgram's $main emits `call $<Unit>_init()` and the
      call resolves against the symbol exported by the per-unit object.
      AHasInit selects whether the unit actually has an init section; units
      without one are skipped (no spurious call). }
    procedure NoteDepInitUnit(const AUnitName: string; AHasInit: Boolean);

    { The teardown twin of NoteDepInitUnit: when a dependency unit's body is
      compiled elsewhere, the program epilogue must still call that unit's
      <Unit>.0fini() (user finalization section + ARC release of the unit's
      managed globals) at main_exit.  Registration order matches the init
      list; the emitter calls the fini list in REVERSE (last initialised,
      first finalised).  AHasFini mirrors the shared UnitNeedsFini predicate
      (TUnitInterface.HasFinalization for cached deps); units without a fini
      are skipped so no dangling call is emitted. }
    procedure NoteDepFiniUnit(const AUnitName: string; AHasFini: Boolean);

    { Retrieve the complete generated output (target assembly text). }
    function GetOutput: string;

    { Link libraries the emitted code depends on.  The driver unions these
      into its -l<name> list so a lib is linked only when actually used.  The
      native backend emits float math inline and returns an empty list. }
    function GetRequiredLibs: TStringList;
  end;

{ ----------------------------------------------------------------------
  Shared System V / Win64 record-return ABI classifier.

  Every x86-64 lowering site must agree, byte for byte, on how a record-typed
  return value is passed (sret vs register, and which register class).  The
  decision is a pure walk over the record's field layout plus the target OS —
  no backend state — so it lives here as free functions rather than as
  drift-prone per-site copies.  Only RecretClassify consults the target (the Win64
  aggregate rule); the leaf predicates are target-independent type walks. }

{ True when ARec (and every nested record) contains no managed content
  (string / class / interface / dynamic array, or a static array of such
  elements) — a precondition for any register return. }
function RecretManagedClean(ARec: TRecordTypeDesc): Boolean;
{ True when every leaf field is an integer-class scalar (or a nested record
  thereof). }
function RecretAllIntegerLeaves(ARec: TRecordTypeDesc): Boolean;
{ True when every leaf field is a float (Double/Single) or a nested record
  thereof. }
function RecretAllFloatLeaves(ARec: TRecordTypeDesc): Boolean;
{ True when every leaf field is an integer- or float-class scalar. }
function RecretAllIntOrFloatLeaves(ARec: TRecordTypeDesc): Boolean;
{ True when the eightbyte starting at AStartByte holds any float leaf — i.e.
  the eightbyte is SSE-classified under the SysV mixed-class rules. }
function RecretEightbyteIsSSE(ARec: TRecordTypeDesc; AStartByte: Int): Boolean;
{ Classify ARec's return-passing under the internal convention, System V on
  every target (Windows design decision D1); a foreign routine's result
  follows its boundary ABI instead. }
{ Type of the outer variable AName captured by nested routine ADecl: walks
  the EnclosingDecl chain's local var decls and parameters.  nil when the
  name is not found (e.g. a method's captured 'Self').  Both backends use
  this to give interface-typed captures (16-byte fat pointers) their own
  hidden-capture ABI (BUG-038). }
function NestedCapturedVarType(ADecl: TMethodDecl;
  const AName: string): TTypeDesc;

{ True when AType is an interface (nil-safe) — the fat-pointer capture ABI
  test both backends share. }
function IsIntfType(AType: TTypeDesc): Boolean;

function RecretClassify(ARec: TRecordTypeDesc): TRecReturnClass;

{ ----------------------------------------------------------------------
  Shared ARC ownership-transfer predicate.

  True when AExpr, used as an r-value, leaves an ARC-managed value at
  refcount +1 that the consuming site must NOT AddRef again (it consumes the
  transferred reference).  Covers function/method calls and method-backed
  property reads returning a class, string, or dynamic array.  The decision is
  a pure walk over the AST node + its resolved type — no backend state — so it
  is single-sourced here and both backends call it (formerly the byte-identical
  twins ExprOwnsRef / NativeExprOwnsRef). }
function ArcExprOwnsRef(AExpr: TASTExpr): Boolean;

{ True when AExpr reads a [Weak] slot as a value -- a [Weak] variable, a
  [Weak] field of Self, or a [Weak] field of an object (W, FParent,
  Node.Parent) of class or interface type.  Both backends read such a slot
  through _WeakLoad, which loads it and retains the object it names as one
  step under a lock, and release that reference at the end of the statement: a plain load followed by a retain can retain an object whose
  last owner, on another thread, is freeing it (BUG-20261219-weak-read-race).
  The value is therefore a borrow to every consumer, like any variable's. }
function IsWeakSlotRead(AExpr: TASTExpr): Boolean;

{ The [Weak] slot read a nil test reads -- W = nil, W <> nil, nil = W,
  Assigned(W) with IsWeakSlotRead(W) -- or nil for any other expression.  A
  nil test reads the slot, and the target in the weak box it holds
  (runtime.weak), with plain loads, not _WeakLoad: it never dereferences or
  retains the target, a box's memory stays a box's for good, aligned 8-byte
  loads are atomic, and the answer is the same snapshot _WeakLoad would give
  (a box that still names an object being destroyed is emptied before any
  code but the releasing thread's runs on it, and on another thread either
  answer can be stale by the next instruction). }
function WeakNilTestOperand(AExpr: TASTExpr): TASTExpr;

{ True for a closure thunk whose literal captured [Weak Self]: its prologue
  reads Self from the env through _WeakLoad and holds it for the call (a nil
  Self when the receiver is gone), and its epilogue releases it, so the
  receiver cannot die under the body however its owners are released. }
function ThunkHoldsWeakSelf(ADecl: TMethodDecl): Boolean;

{ True for a routine whose closure env holds Self as a [Weak] field: such a
  thunk, or the method the literal is in.  Neither reads Self from the env,
  whose word is a weak box: the thunk reads the slot its prologue filled, the
  method its own parameter. }
function EnvHoldsWeakSelf(ADecl: TMethodDecl): Boolean;

{ True when the ClassName / ClassType access AFA reads a class reference --
  a type name or a metaclass value, which IS the class's typeinfo pointer --
  rather than an instance, which reaches the typeinfo through its vtable
  (BUG-20261214-metaclass-classname).  The semantic pass gives such an access
  an analysed Base of metaclass type. }
function IsClassRefIntrinsicBase(AFA: TFieldAccessExpr): Boolean;

{ The dynamic-array intrinsics both backends lower to runtime.str calls:
  Copy(A[, Index[, Count]]) on a dynamic array (_DynArrayCopy), and A + B of
  two dynamic arrays (_DynArrayConcat; Concat(...) reaches the backends as
  this chain). }
function IsDynArrayCopyCall(AExpr: TASTExpr): Boolean;
function IsDynArrayConcatExpr(AExpr: TASTExpr): Boolean;

{ True when AExpr is an INDEXED-property read L[I] / Obj.Items[I] that the
  semantic pass folded into its StrExpr: a TStringSubscriptExpr whose StrExpr
  is a property-read TFieldAccessExpr carrying the index in PropIndexExpr, and
  whose own IndexExpr is nil.  Every backend arm that delegates such a
  subscript to its StrExpr must test this, not just PropRead <> nil: a
  subscript OF a non-indexed property's value, (Obj.Prop)[I], also has a
  property-read StrExpr but keeps its index, and delegating it dropped the
  index (the whole string / array pointer came back as the element). }
function IsFoldedPropSubscript(AExpr: TASTExpr): Boolean;

{ True for a constructor call's result, TFoo.Create(..): a fresh instance at
  refcount 0 that nothing owns (ArcExprOwnsRef is False for it -- a store
  takes the first reference).  Used directly as a method RECEIVER,
  TFoo.Create().Run(), nothing ever took that reference, so the instance
  leaked; a receiver site pins it (0 -> 1) and releases it after the call. }

{ True when AExpr's value is produced by a CALL -- a function or method call,
  a method-backed property read (Obj.Prop, or a bare Prop inside a method),
  or an indexed-property read -- rather than read from storage.  An aggregate
  (static array / record) value of that shape lives in a per-site result
  buffer: a consumer that needs its address (a subscript base) takes the
  buffer's, since the expression has no storage of its own. }
{ Obj.Handler(..) or, inside a method, Handler(..): a call through a
  procedural-typed field, as a value }
function IsProcFieldCallExpr(AExpr: TASTExpr): Boolean;
function IsAggCallValue(AExpr: TASTExpr): Boolean;

{ True when evaluating AExpr may run a CALL anywhere along its access path --
  the expression itself, a base it is read through (F(3).A, O.R.A where R has
  a getter, MkObj().Arr), or an index (Arr[G()]).  False only for a pure
  storage path: identifiers, fields, subscripts with call-free indexes, P^,
  and literals.  A consumer that re-derives an address on every use (a for-in
  over an l-value) must evaluate such an expression ONCE instead, or it runs
  the call again each time.  An unfamiliar node kind counts as a call:
  evaluating once is always correct. }
{ True for an open-array literal argument the backends build as an element
  block in the caller's frame.  A literal whose elements need a managed or
  wide copy (records, interfaces, closures) is typed by the semantic pass as
  a dynamic array instead, and passes as any dynamic array does. }
function IsOALitBlock(AExpr: TASTExpr): Boolean;
function AccessPathHasCall(AExpr: TASTExpr): Boolean;
{ True unless AExpr is plainly free of calls: a literal, a variable, or
  fields / elements / operators over those.  Conservative -- an unknown
  node counts as a call, and so does a property getter or a method call
  reached through a field -- since a call can run arbitrary code. }
function ExprMayCall(AExpr: TASTExpr): Boolean;
{ True for a write to a field, through a receiver expression, whose address
  must be formed after the value: the value may call, and what it calls may
  resize the array, or replace the object, that the address leads through
  (DA[I].F := Grow()).  Not for a class receiver that makes a call itself: its
  instance is evaluated first and held (FieldRecvFirst). }
function FieldAddrAfterValue(AStmt: TFieldAssignment): Boolean;
{ True for a write to a field of the object in a variable (G.F := V, FInner.F
  := V in a method) whose value may call: it may put another object there and
  free the first, so the variable is read after the value. }
function FieldRecvMayMove(AStmt: TFieldAssignment): Boolean;
{ True for P^ := V whose pointer makes a call, which comes before the value. }
function PointerFirst(AStmt: TPointerWriteStmt): Boolean;
{ True for a field write whose receiver expression makes a call, which comes
  before the index and the value; a value that nothing can change may be
  loaded before it. }
function FieldRecvFirst(AStmt: TFieldAssignment): Boolean;
{ True when AExpr, a step on the way to a place, is a value that evaluating
  makes: a call, a property read by a getter, a [Weak] reference.  It is
  evaluated once and kept, not run again when the place is located. }
function PathStepIsValue(AExpr: TASTExpr): Boolean;
{ True for a pointer or an object AExpr, on the way to a place that is
  written, that nothing in it calls to make: it is read after the value.  The
  address of a place and a cast are what they are made of. }
function PathStepWaits(AExpr: TASTExpr): Boolean;
{ The place or the operand inside the address or the cast AExpr, or nil. }
function PathStepInner(AExpr: TASTExpr): TASTExpr;
{ What the semantic pass lowered the step AExpr of a path to, or nil. }
function LoweredPathStep(AExpr: TASTExpr): TASTExpr;
{ True for Base[I] := V, Base an expression that yields an array, whose
  address must be formed after V: V, or an index, may call, and that may resize
  or replace the arrays the address leads through (D[I].Grid[J][K] := Grow()).
  An interface element goes the same way.  False when Base is an element of an
  outer array and a dynamic array itself (M[I][J] := V): that inner array is
  read once, before V, and held for the store (ADR-0134). }
function ElemWriteByAddress(AStmt: TStaticSubscriptAssign): Boolean;
{ The write '(@Base[I])^ := V' for AStmt, on AStmt's own expressions:
  DropElemPointerWrite takes them out again. }
function NewElemPointerWrite(AStmt: TStaticSubscriptAssign): TPointerWriteStmt;
procedure DropElemPointerWrite(AWrite: TPointerWriteStmt);
{ True when forming the address of the place AExpr checks an index. }
function PlaceHasIndex(AExpr: TASTExpr): Boolean;
{ True when one of those indexes is checked against a length that only the
  array itself knows: a dynamic array's, a string's. }
function PlaceHasDynIndex(AExpr: TASTExpr): Boolean;
{ True when the left operand of an operator on large sets (their value is an
  address) must be copied before ARight is evaluated: it is a variable, a
  field or an element, and ARight may make a call, which may change it. }
function SetOperandNeedsCopy(ALeft, ARight: TASTExpr): Boolean;

{ The setter call a property-write statement was lowered to by the semantic
  pass (TAssignment / TFieldAssignment / TStaticSubscriptAssign.SetterCall),
  or nil.  Every backend emits that call in place of the statement. }
{ The statement the semantic pass lowered a call statement to -- a call
  through a getter-backed procedural property (TMethodCallStmt /
  TProcCall.LoweredCall) -- or nil.  Codegen emits it in place of the
  original node. }
function LoweredCallStmt(AStmt: TASTStmt): TASTStmt;
function LoweredSetterCall(AStmt: TASTStmt): TMethodCallStmt;

{ True when AExpr is an ARRAY-ELEMENT l-value — a subscript whose base is a
  static, dynamic, or open array — i.e. a slot with a stable address that a
  consuming site (notably the Free lowering) can write through.  All three
  backends use this so `A[I].Free()` releases AND nils the element slot,
  exactly like the identifier/field receiver forms: a stale pointer left in
  the slot double-frees when the scope-exit ARC walk (or a later element
  store) releases it again (BUG-016). }
function ArcIsArrayElemSlot(AExpr: TASTExpr): Boolean;

{ True for a 'reference to' closure type — a 16-byte [Code; Env] fat value
  whose Env half at +8 strongly references an ARC environment record.  A
  plain procedural type is a bare code pointer, and an 'of object' method
  pointer's Data half is a BORROWED receiver; neither is managed content, so
  only IsReference answers True here.  This is the single discriminator every
  ARC walk must use — IsMethodPtrType (the 16-byte-ABI predicate) covers both
  shapes and is NOT a substitute
  (BUG-20260922-record-closure-field-not-managed). }
function ArcTypeIsRefClosure(AType: TTypeDesc): Boolean;

{ True when AType transitively contains any ARC-managed leaf: a managed
  scalar (string / class / interface / dynamic array), a static array of
  managed elements (at any nesting depth), or a record with such content.
  The native backends gate the scope-exit release of
  static-array LOCALS on this (BUG-016 stage 2) so unmanaged arrays emit no
  dead walk code.  RecretManagedClean (the register-return ABI predicate)
  delegates its static-array-field arm to this walk, so the two agree that
  a static array of managed elements is managed content. }
function ArcTypeHasManagedContent(AType: TTypeDesc): Boolean;

{ Classify how a scope-exit ARC teardown walk must dispose of a variable of
  AType.  This is the SHARED dispatch key for every such walk in the compiler:
  on x86-64 both the procedure-epilogue decl walk and EmitGlobalReleases (the
  program-exit global walk), and the per-unit teardown walks of both ISAs.

  Those walks were three independently hand-maintained if/else-if chains over
  the same TTypeKind values, and they drifted: the x86-64 global walk lacked
  the tyStaticArray arm the procedure walk had, so a program-level
  `array[0..N] of TFoo` leaked every element while the identical array inside
  a procedure was released correctly.  Routing all three through one
  classifier makes such a gap a MISSING CASE ARM in every driver at once
  rather than a silent omission in one.

  The result depends on the TYPE only.  Two orthogonal facts stay with the
  caller because they are properties of the DECLARATION, not the type:

    * [Weak] — modifies how arkClass/arkIntf are emitted (_WeakClear against
      the slot address instead of a strong release of the slot value).
    * storage/addressing — frame offset vs <name>(%rip) vs a GOT load, and
      whether the slot is skipped entirely (env fields, thread-vars).

  arkAggregate deliberately merges tyRecord and tyStaticArray: both are walked
  through the shared EmitManagedReleaseAt family, which already dispatches
  record fields and array elements and recurses between them.  Adding a new
  managed AGGREGATE shape is therefore a change inside that helper which every
  driver inherits; only a new managed SCALAR needs a new TArcReleaseKind and,
  with it, a compiler-visible gap in each driver's case statement. }
function ArcScopeExitReleaseKind(AType: TTypeDesc): TArcReleaseKind;

{ True when ABlock (a unit's interface or implementation block) declares at
  least one module-level variable that needs an ARC release at program exit:
  not a thread-var (per-thread lifetime, matching the data-section split),
  not [Unretained] (non-owning), and of a kind the scope-exit classifier
  covers.  [Weak] declarations count — the weak slot must be _WeakClear'd. }
function UnitBlockHasManagedGlobals(ABlock: TBlock): Boolean;

{ Add to ADest the static vars (TFieldDecl) that the classes and records of
  ABlock declare and a unit's teardown releases, by the same rule as its
  module-level variables. }
procedure CollectManagedStatics(ABlock: TBlock; ADest: TObjectList);

{ True when AUnit must export a <Unit>.0fini procedure: it has a user
  `finalization` section and/or managed module-level globals or static vars
  to release.
  This is THE shared predicate for per-unit ARC teardown — the unit's own
  translation unit emits the fini exactly when it is True, and the driver
  registers a fini CALL for a dependency unit under the same predicate
  (NoteDepFiniUnit / TUnitInterface.HasFinalization), so the call list and
  the emitted symbols can never drift apart.  Units with nothing to do get
  NO fini and no call — binaries do not grow. }
function UnitNeedsFini(AUnit: TUnit): Boolean;

{ True when AField is the static var of a GENERIC instance whose value must
  be released at program exit: one shared slot (ClassVarEmitName), of a
  managed kind, not [Unretained]/[Weak].  Such a slot is registered with the
  RTL (_StaticSlotRegister) by the initialization of every translation unit
  that instantiates the type, and released once after the last unit's
  finalization (_StaticSlotsRelease). }
function GenericStaticNeedsRelease(AField: TFieldDecl): Boolean;

{ True when an instance in AInstances (TGenericInstance) or ARecInstances
  (TGenericRecordInstance) has a static var GenericStaticNeedsRelease
  accepts.  Either list may be nil. }
function InstancesHaveManagedStatics(AInstances, ARecInstances: TObjectList): Boolean;

{ True when AUnit must export a <Unit>_init procedure: it has a user
  `initialization` section, or it instantiates a generic type with a managed
  static var it must register.  THE shared predicate for unit init -- the
  unit's own object emits <Unit>_init exactly when it is True, the .bif
  records it (HasInitialization), and the driver calls a dependency's init
  under it, so they cannot drift (the fini twin is UnitNeedsFini). }
function UnitNeedsInit(AUnit: TUnit): Boolean;

{ True if evaluating AExpr MIGHT defer a release to the statement end: a
  field read whose base is an owned transient (MakeObj().Field), or a call
  that holds its receiver for the call (a method, getter or interface call
  on a receiver the caller does not own, a call through a method pointer or
  closure).  The backends use this to decide
  whether a condition/branch site needs the flush-and-materialise path
  (BUG-049): when it returns False the fast fused compare-branch is safe (no
  deferred base to leak).  Conservative — a false positive only costs the
  fused-branch optimisation; a false negative would leak, so the walk covers
  every subexpression that EmitExpr descends into. }
function ExprMayDeferTransientBase(AExpr: TASTExpr): Boolean;

{ String transients come in TWO refcount shapes, and disposing them
  differs:

    rc = 1 (owned)    — user function/method/getter results: the callee's
                        `Result := x` AddRef'd.  ArcExprOwnsRef is True.
                        Dispose with ONE _StringRelease (1 -> 0 frees).
    rc = 0 (unowned)  — RTL-built strings: built-in call results (IntToStr,
                        Trim, Copy, ...) and _StringConcat results all come
                        from StrAlloc with RefCount = 0 ("caller must
                        AddRef").  A bare _StringRelease drives the count to
                        -1 = IMMORTAL and the block leaks silently (the leak
                        tracker never saw it either — it registers on the
                        0 -> 1 AddRef).  Dispose with _StringAddRef THEN
                        _StringRelease (0 -> 1 -> 0 frees).

  ArcExprIsUnownedStrTransient identifies the rc = 0 shapes. }
function ArcExprIsUnownedStrTransient(AExpr: TASTExpr): Boolean;
{ True for an = / <> comparison with an OWNED class operand (MakeObj() <> nil):
  the backends park the operands, compare, then release the owned one --
  comparing in place leaked the +1 the call returned. }
function ArcIsOwnedClassCompare(AExpr: TASTExpr): Boolean;

{ Ownership predicate for a STRING argument to a BUILT-IN (FileAge, Trim,
  Length, StrToInt, ...) or a string-operator operand: True when the
  argument is a transient of either refcount shape that the emitting site
  must dispose after the call.  Consult ArcExprIsUnownedStrTransient to
  pick the disposal sequence (release vs addref+release).  Without the
  disposal the temp leaks (e.g. the luhmann directory watcher leaked one
  string per note per poll via FileAge(AbsPathOf(Id))). }
function ArcBuiltinStrArgOwnsRef(AExpr: TASTExpr): Boolean;

{ Add to AList the constants of routine body ABody that lie in the data
  section: arrays, and sets too large for a value.  A back end calls it for
  each body it emits -- a generic's, a record's, a nested routine's -- so that
  no reference is without its data (BUG-20261224-body-constant-data). }
procedure NoteBodyConsts(ABody: TBlock; AList: TObjectList);

{ How two ordinals, or two pointers, are compared: True when the order of
  their bits as unsigned numbers is that of their values.  A signed operand
  beside an unsigned one of up to 32 bits compares signed, in 64 bits when
  the other has 32 (CompareNeeds64Bits), since both then fit an Int64.
  Beside a UInt64 it compares signed too, the UInt64 clamped first
  (ClampsForCompare), unless the signed operand is a constant that is not
  negative: the bits then order as the values do. }
function CompareIsUnsigned(ALeft, ARight: TASTExpr): Boolean;

{ The upper bound of AFor (the end of 'to', the start of 'downto') when the
  counter is unsigned and the bound may be negative, else nil.  The range of a
  negative one holds no value of the counter's type, so the loop is empty;
  converted to that type the bound would be a huge one. }
function ForBoundToTest(AFor: TForStmt; AVarType: TTypeDesc): TASTExpr;

{ True when AExpr is a UInt64 that must be cut to High(Int64) before it is
  compared with AOther, a narrower signed value.  Both then fit an Int64, and
  the order is kept, since AOther is below High(Int64). }
function ClampsForCompare(AExpr, AOther: TASTExpr): Boolean;

{ True when a 32-bit comparison of the two would be wrong although neither
  has 64 bits: a signed operand beside a UInt32. }
function CompareNeeds64Bits(ALeft, ARight: TTypeDesc): Boolean;

{ A Blaise symbol name as an assembler's: each character that no assembler
  takes in a name, such as the '<' of an instance or the '$' before an
  overload's signature, becomes a dot and a digit (MangledChar).  No part of
  a name starts with a digit, so two names never give one symbol: TBox<Int64>
  is TBox.1Int64.3, whatever is called TBox_Int64.  A name without such a
  character is returned unchanged. }
function CodegenMangle(const AName: string): string;

{ The symbol of unit AUnitName's initialisation routine: 'Net.Tcp.0init'.
  '.init' was also the type label of a class init when a unit was called
  typeinfo. }
function UnitInitSym(const AUnitName: string): string;

{ The symbol of its teardown routine: 'Net.Tcp.0fini'. }
function UnitFiniSym(const AUnitName: string): string;

{ The interface name a typeinfo REFERENCE must be emitted under: the resolved
  descriptor's own name when the semantic pass supplied one, else the source
  spelling.

  These differ exactly when the source names the interface through a type
  ALIAS (`IIntBox = IBox<Integer>`).  An alias IS the aliased type, so it has
  no typeinfo of its own — only the instance's token is defined, and only that
  token appears in the implementing class's impllist.  Emitting a reference
  under the alias spelling left typeinfo.IIntBox undefined, which before the
  link guard bound it to a garbage address and made Supports() answer False
  for an interface the class genuinely implements
  (BUG-20260919-intf-alias-typeinfo).

  Nil-safe on purpose: ResolvedIntfType is filled in by uSemantic, and a
  codegen-only or partially-analysed path may not have it. }
function IntfRefName(AResolved: TTypeDesc; const ASourceName: string): string;

implementation

function ArcTypeIsRefClosure(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and (AType.Kind = tyProcedural)
            and TProceduralTypeDesc(AType).IsReference;
end;

function RecretManagedClean(ARec: TRecordTypeDesc): Boolean;
var
  I: Int;
  F: TFieldInfo;
begin
  Result := False;
  if ARec = nil then Exit;
  for I := 0 to ARec.Fields.Count - 1 do
  begin
    F := TFieldInfo(ARec.Fields.Items[I]);
    { A 'reference to' closure field co-owns its Env: register-returning or
      memcpy-copying the record would share the env with no retain
      (BUG-20260922-record-closure-field-not-managed). }
    if ArcTypeIsRefClosure(F.TypeDesc) then Exit;
    case F.TypeDesc.Kind of
      tyString, tyClass, tyInterface, tyDynArray:
        Exit;
      tyRecord:
        if not RecretManagedClean(TRecordTypeDesc(F.TypeDesc)) then Exit;
      tyStaticArray:
        { A static array of managed elements (at any nesting depth) is
          managed content: register-returning or memcpy-copying it would
          share the element refs without retain/release
          (BUG-20260721-recretclean-static-array-of-managed). }
        if ArcTypeHasManagedContent(F.TypeDesc) then Exit;
    else
      { every other kind is unmanaged: it does not block a register return }
    end;
  end;
  Result := True;
end;

function RecretAllIntegerLeaves(ARec: TRecordTypeDesc): Boolean;
var
  I: Int;
  F: TFieldInfo;
begin
  Result := False;
  if ARec = nil then Exit;
  for I := 0 to ARec.Fields.Count - 1 do
  begin
    F := TFieldInfo(ARec.Fields.Items[I]);
    case F.TypeDesc.Kind of
      tyInteger, tyInt64, tyUInt32, tyUInt64,
      tySmallInt, tyInt8, tyWord, tyByte, tyBoolean,
      tyEnum, tyPointer, tyProcedural, tyMetaClass:
        ;
      tyRecord:
        if not RecretAllIntegerLeaves(TRecordTypeDesc(F.TypeDesc)) then Exit;
    else
      Exit;
    end;
  end;
  Result := True;
end;

function RecretAllFloatLeaves(ARec: TRecordTypeDesc): Boolean;
var
  I: Int;
  F: TFieldInfo;
begin
  Result := False;
  if ARec = nil then Exit;
  for I := 0 to ARec.Fields.Count - 1 do
  begin
    F := TFieldInfo(ARec.Fields.Items[I]);
    case F.TypeDesc.Kind of
      tyDouble, tySingle: ;
      tyRecord:
        if not RecretAllFloatLeaves(TRecordTypeDesc(F.TypeDesc)) then Exit;
    else
      Exit;
    end;
  end;
  Result := True;
end;

function RecretAllIntOrFloatLeaves(ARec: TRecordTypeDesc): Boolean;
var
  I: Int;
  F: TFieldInfo;
begin
  Result := False;
  if ARec = nil then Exit;
  for I := 0 to ARec.Fields.Count - 1 do
  begin
    F := TFieldInfo(ARec.Fields.Items[I]);
    case F.TypeDesc.Kind of
      tyInteger, tyInt64, tyUInt32, tyUInt64,
      tySmallInt, tyInt8, tyWord, tyByte, tyBoolean,
      tyEnum, tyPointer, tyProcedural, tyMetaClass,
      tyDouble, tySingle: ;
      tyRecord:
        if not RecretAllIntOrFloatLeaves(TRecordTypeDesc(F.TypeDesc)) then Exit;
    else
      Exit;
    end;
  end;
  Result := True;
end;

{ True when a scalar leaf of AType (laid out from byte ABase) overlaps the
  eightbyte at AStart and is a float (AFloat) or a non-float (not AFloat).
  Walks nested records and static arrays. }
function RecretEightbyteHasLeaf(AType: TTypeDesc; ABase, AStart: Int;
  AFloat: Boolean): Boolean;
var
  I, ESz: Int;
  F: TFieldInfo;
  AT: TStaticArrayTypeDesc;
begin
  Result := False;
  if AType = nil then Exit;
  if AType.Kind = tyRecord then
  begin
    for I := 0 to TRecordTypeDesc(AType).Fields.Count - 1 do
    begin
      F := TFieldInfo(TRecordTypeDesc(AType).Fields.Items[I]);
      if RecretEightbyteHasLeaf(F.TypeDesc, ABase + F.Offset, AStart, AFloat) then
        Exit(True);
    end;
    Exit;
  end;
  if AType.Kind = tyStaticArray then
  begin
    AT := TStaticArrayTypeDesc(AType);
    ESz := AT.ElementType.RawSize();
    for I := 0 to AT.HighBound - AT.LowBound do
      if RecretEightbyteHasLeaf(AT.ElementType, ABase + I * ESz, AStart, AFloat) then
        Exit(True);
    Exit;
  end;
  if (ABase + AType.RawSize() <= AStart) or (ABase >= AStart + 8) then
    Exit;
  Result := (AType.Kind in [tyDouble, tySingle]) = AFloat;
end;

{ System V eightbyte class: SSE when every scalar in the eightbyte at
  AStartByte is a float; one integer leaf makes it INTEGER. }
function RecretEightbyteIsSSE(ARec: TRecordTypeDesc; AStartByte: Int): Boolean;
begin
  Result := (ARec <> nil) and
    RecretEightbyteHasLeaf(ARec, 0, AStartByte, True) and
    not RecretEightbyteHasLeaf(ARec, 0, AStartByte, False);
end;

function RecretClassify(ARec: TRecordTypeDesc): TRecReturnClass;
var
  Sz:               Int;
  Eb0SSE, Eb1SSE:   Boolean;
begin
  Result := rcSret;
  if (ARec = nil) or (ARec.Kind <> tyRecord) then Exit;
  if ARec.Fields.Count = 0 then Exit;
  if not RecretManagedClean(ARec) then Exit;
  Sz := ARec.TotalSize();

  if RecretAllIntegerLeaves(ARec) then
  begin
    case Sz of
      1, 2, 4, 8:                       Result := rcInt1;
      9, 10, 11, 12, 13, 14, 15, 16:    Result := rcInt2;
    end;
    Exit;
  end;

  if RecretAllFloatLeaves(ARec) then
  begin
    case Sz of
      4, 8:                            Result := rcSSE1;
      9, 10, 11, 12, 13, 14, 15, 16:   Result := rcSSE2;
    end;
    Exit;
  end;

  if not RecretAllIntOrFloatLeaves(ARec) then Exit;
  { a mixed int/float record: an eightbyte holding any integer is INTEGER
    class, one holding only floats SSE (System V) }
  case Sz of
    8:
      if RecretEightbyteIsSSE(ARec, 0) then Result := rcSSE1
      else Result := rcInt1;
    9, 10, 11, 12, 13, 14, 15, 16:
      begin
        Eb0SSE := RecretEightbyteIsSSE(ARec, 0);
        Eb1SSE := RecretEightbyteIsSSE(ARec, 8);
        if      (not Eb0SSE) and Eb1SSE then Result := rcIntSSE
        else if Eb0SSE and (not Eb1SSE) then Result := rcSSEInt
        else if Eb0SSE then Result := rcSSE2
        else Result := rcInt2;
      end;
  end;
end;

function ArcTypeHasManagedContent(AType: TTypeDesc): Boolean;
begin
  { The rule itself lives on TTypeDesc so the semantic pass shares it. }
  Result := (AType <> nil) and AType.HasManagedContent();
end;

function ArcScopeExitReleaseKind(AType: TTypeDesc): TArcReleaseKind;
begin
  Result := arkNone;
  if AType = nil then Exit;
  { Scalars first — each is a single direct release call in every driver.
    IsString() is Kind = tyString; both spellings appear in the drivers this
    replaces and they are equivalent. }
  if AType.IsString() then Exit(arkString);
  if AType.Kind = tyClass then Exit(arkClass);
  if AType.Kind = tyInterface then Exit(arkIntf);
  if AType.Kind = tyDynArray then Exit(arkDynArray);
  { 'reference to' procedurals carry a strong env reference in the Data half.
    A plain (non-reference) procedural type is a bare code pointer with no
    ARC content, so it stays arkNone. }
  if AType.Kind = tyProcedural then
  begin
    if TProceduralTypeDesc(AType).IsReference then Exit(arkRefEnv);
    Exit(arkNone);
  end;
  { Aggregates: only worth walking when something managed is actually in
    there.  This guard is what keeps an unmanaged record or an
    array[0..N] of Integer from emitting a dead walk. }
  if AType.Kind in [tyRecord, tyStaticArray] then
  begin
    if ArcTypeHasManagedContent(AType) then Exit(arkAggregate);
    Exit(arkNone);
  end;
end;

function UnitBlockHasManagedGlobals(ABlock: TBlock): Boolean;
var
  I:  Int;
  VD: TVarDecl;
begin
  Result := False;
  if ABlock = nil then Exit;
  for I := 0 to ABlock.Decls.Count - 1 do
  begin
    VD := TVarDecl(ABlock.Decls.Items[I]);
    if VD.IsThreadVar then Continue;
    if VD.IsUnretained then Continue;
    if ArcScopeExitReleaseKind(VD.ResolvedType) <> arkNone then
      Exit(True);
  end;
end;

procedure CollectManagedStatics(ABlock: TBlock; ADest: TObjectList);
var
  I, J: Int;
  Def: TASTTypeDef;
  Fields: TObjectList;
  F: TFieldDecl;
begin
  if ABlock = nil then Exit;
  for I := 0 to ABlock.TypeDecls.Count - 1 do
  begin
    Def := TTypeDecl(ABlock.TypeDecls.Items[I]).Def;
    if Def is TClassTypeDef then
      Fields := TClassTypeDef(Def).Fields
    else if Def is TRecordTypeDef then
      Fields := TRecordTypeDef(Def).Fields
    else
      Continue;
    if Fields = nil then Continue;
    for J := 0 to Fields.Count - 1 do
    begin
      F := TFieldDecl(Fields.Items[J]);
      if F.IsClassVar and (F.ClassVarEmitName <> '') and
         (F.ResolvedType <> nil) and not F.IsUnretained and
         (ArcScopeExitReleaseKind(F.ResolvedType) <> arkNone) then
        ADest.Add(F);
    end;
  end;
end;

function GenericStaticNeedsRelease(AField: TFieldDecl): Boolean;
begin
  Result := AField.IsClassVar and (AField.ClassVarEmitName <> '') and
    (AField.ResolvedType <> nil) and not AField.IsUnretained and
    not AField.IsWeak and
    (ArcScopeExitReleaseKind(AField.ResolvedType) <> arkNone);
end;

function FieldsHaveManagedStatics(AFields: TObjectList): Boolean;
var
  I: Int;
begin
  Result := False;
  if AFields = nil then Exit;
  for I := 0 to AFields.Count - 1 do
    if GenericStaticNeedsRelease(TFieldDecl(AFields.Items[I])) then
      Exit(True);
end;

function InstancesHaveManagedStatics(AInstances, ARecInstances: TObjectList): Boolean;
var
  I: Int;
begin
  Result := False;
  if AInstances <> nil then
    for I := 0 to AInstances.Count - 1 do
      if (TGenericInstance(AInstances.Items[I]).ClassDef <> nil) and
         FieldsHaveManagedStatics(
           TGenericInstance(AInstances.Items[I]).ClassDef.Fields) then
        Exit(True);
  if ARecInstances <> nil then
    for I := 0 to ARecInstances.Count - 1 do
      if (TGenericRecordInstance(ARecInstances.Items[I]).RecordDef <> nil) and
         FieldsHaveManagedStatics(
           TGenericRecordInstance(ARecInstances.Items[I]).RecordDef.Fields) then
        Exit(True);
end;

function UnitNeedsInit(AUnit: TUnit): Boolean;
begin
  Result := ((AUnit.InitStmts <> nil) and (AUnit.InitStmts.Count > 0))
    or InstancesHaveManagedStatics(AUnit.GenericInstances,
         AUnit.GenericRecordInstances);
end;

function UnitNeedsFini(AUnit: TUnit): Boolean;
var
  Statics: TObjectList;
begin
  Result := ((AUnit.FinalStmts <> nil) and (AUnit.FinalStmts.Count > 0))
    or UnitBlockHasManagedGlobals(AUnit.IntfBlock)
    or UnitBlockHasManagedGlobals(AUnit.ImplBlock);
  if Result then Exit;
  Statics := TObjectList.Create(False);
  CollectManagedStatics(AUnit.IntfBlock, Statics);
  CollectManagedStatics(AUnit.ImplBlock, Statics);
  Result := Statics.Count > 0;
end;

function ArcIsArrayElemSlot(AExpr: TASTExpr): Boolean;
begin
  Result := (AExpr is TStringSubscriptExpr) and
    (TStringSubscriptExpr(AExpr).StrExpr <> nil) and
    (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType <> nil) and
    (TStringSubscriptExpr(AExpr).StrExpr.ResolvedType.Kind in
      [tyStaticArray, tyDynArray, tyOpenArray]);
end;

function IsDynArrayCopyCall(AExpr: TASTExpr): Boolean;
begin
  Result := (AExpr is TFuncCallExpr) and (AExpr.ResolvedType <> nil) and
    (AExpr.ResolvedType.Kind = tyDynArray) and
    (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
    not TFuncCallExpr(AExpr).IsIndirectCall and
    not TFuncCallExpr(AExpr).IsProcFieldCall and
    IsBuiltinCall(TFuncCallExpr(AExpr), 'Copy');
end;

function IsDynArrayConcatExpr(AExpr: TASTExpr): Boolean;
begin
  Result := (AExpr is TBinaryExpr) and (AExpr.ResolvedType <> nil) and
    (AExpr.ResolvedType.Kind = tyDynArray) and
    (TBinaryExpr(AExpr).Op = boAdd) and
    (TBinaryExpr(AExpr).LoweredCall = nil);
end;

function WeakNilTestOperand(AExpr: TASTExpr): TASTExpr;
var
  BE: TBinaryExpr;
  FC: TFuncCallExpr;
begin
  Result := nil;
  if AExpr is TBinaryExpr then
  begin
    BE := TBinaryExpr(AExpr);
    if not (BE.Op in [boEQ, boNE]) or (BE.LoweredCall <> nil) then
      Exit;
    if (BE.Right is TNilLiteral) and IsWeakSlotRead(BE.Left) then
      Result := BE.Left
    else if (BE.Left is TNilLiteral) and IsWeakSlotRead(BE.Right) then
      Result := BE.Right;
    Exit;
  end;
  if AExpr is TFuncCallExpr then
  begin
    FC := TFuncCallExpr(AExpr);
    if IsBuiltinCall(FC, 'Assigned') and (FC.Args.Count = 1) and
       IsWeakSlotRead(TASTExpr(FC.Args.Items[0])) then
      Result := TASTExpr(FC.Args.Items[0]);
  end;
end;

function ThunkHoldsWeakSelf(ADecl: TMethodDecl): Boolean;
begin
  Result := EnvHoldsWeakSelf(ADecl) and ADecl.IsAnonThunk;
end;

function EnvHoldsWeakSelf(ADecl: TMethodDecl): Boolean;
var
  F: TFieldInfo;
begin
  Result := False;
  if (ADecl = nil) or (ADecl.EnvCaptured = nil) or
     (ADecl.EnvCaptured.IndexOf('Self') < 0) or (ADecl.EnvType = nil) then
    Exit;
  F := TRecordTypeDesc(ADecl.EnvType).FindField('Self');
  Result := (F <> nil) and F.IsWeak;
end;

function IsWeakSlotRead(AExpr: TASTExpr): Boolean;
var
  FA: TFieldAccessExpr;
begin
  Result := False;
  if (AExpr = nil) or (AExpr.ResolvedType = nil) or
     not (AExpr.ResolvedType.Kind in [tyClass, tyInterface]) then
    Exit;
  if AExpr is TIdentExpr then
    Exit(TIdentExpr(AExpr).IsWeakRef and
         (TIdentExpr(AExpr).ParamMode = pmNone) and
         not TIdentExpr(AExpr).IsConstant and
         not TIdentExpr(AExpr).IsImplicitSelfMethod and
         (TIdentExpr(AExpr).LoweredExpr = nil));
  if not (AExpr is TFieldAccessExpr) then
    Exit;
  FA := TFieldAccessExpr(AExpr);
  { TFoo.StaticVar: the static var's own slot }
  if FA.IsClassVarRead then
    Exit(FA.IsWeakRef);
  Result := (FA.FieldInfo <> nil) and FA.FieldInfo.IsWeak and
    not FA.IsArrayAccess and not FA.IsCharAccess and not FA.IsMethodCall and
    not FA.IsInterfaceCall and not FA.IsClassVarRead and
    not FA.IsStaticPropGet and not FA.IsConstructorCall and
    not FA.IsConstant and
    ((FA.PropRead = nil) or (FA.PropRead.ReadMethod = ''));
end;

function IsClassRefIntrinsicBase(AFA: TFieldAccessExpr): Boolean;
begin
  Result := (AFA.Base <> nil) and (AFA.Base.ResolvedType <> nil) and
    (AFA.Base.ResolvedType.Kind = tyMetaClass);
end;

function ArcExprOwnsRef(AExpr: TASTExpr): Boolean;
var
  FA: TFieldAccessExpr;
  IE: TIdentExpr;
begin
  Result := False;
  if AExpr = nil then Exit;
  if AExpr.ResolvedType = nil then Exit;
  { Ownership transfer applies to every ARC-managed return value, not just
    classes: a function/method returning a String or dynamic array leaves
    its Result at refcount +1 (the callee AddRef'd on `Result := x` and did
    not release Result at scope exit).  The caller's assignment site must
    therefore NOT AddRef again — it consumes that transferred reference.
    Without covering tyString/tyDynArray here the assignment branches emit a
    spurious _StringAddRef/_DynArrayAddRef on the call result, which is never
    balanced and leaks one buffer per call. }
  if not (AExpr.ResolvedType.Kind in [tyClass, tyDynArray])
     and not AExpr.ResolvedType.IsString() then Exit;
  { a dynamic-array literal ([1, 2] given a dyn-array type) is a fresh array }
  if AExpr is TArrayLiteralExpr then
    Exit(True);
  { so are A + B and Copy(A, ...) on dynamic arrays: _DynArrayConcat and
    _DynArrayCopy return a new rc=1 block }
  if IsDynArrayConcatExpr(AExpr) or IsDynArrayCopyCall(AExpr) or
     IsArrayConstCopy(AExpr) then
    Exit(True);
  if AExpr is TIdentExpr then
  begin
    IE := TIdentExpr(AExpr);
    if IE.IsImplicitSelfMethod then
      Exit(True);
  end;
  { A constructor call (TFoo.Create) hands back an OWNED reference: the
    instance is retained right after allocation, so it is never at
    refcount 0 while its constructor runs (a retain/release pair inside the
    constructor -- a closure capturing Self, a worker thread started from
    it -- took it 0 -> 1 -> 0 and freed it under the constructor), and the
    consumer takes that reference over like a function result's. }
  if AExpr is TFieldAccessExpr then
  begin
    FA := TFieldAccessExpr(AExpr);
    if FA.IsConstructorCall then begin Result := True; Exit end;
    if FA.IsMethodCall then begin Result := True; Exit end;
    { a STATIC property read through its getter (TFoo.SP, H.SP, SP) is the
      static getter call, which returns +1 like any function result: not
      counting it, a consumer retained it again (X := TFoo.SP) or never
      released it (TFoo.SP.N), leaking the object }
    if FA.IsStaticPropGet then begin Result := True; Exit end;
    { Method-backed property read (read GetX): the getter returns +1.
      Field-backed reads (read FX) emit a plain load and do NOT own. }
    if (FA.PropRead <> nil) and (FA.PropRead.ReadMethod <> '') then
      Exit(True);
  end;
  { TMethodCallExpr: every method call owns its class result, a constructor
    call included (allocated at +1, like _ClassCreate through a metaclass) }
  if AExpr is TMethodCallExpr then
    Exit(True);
  { A class CAST of an owned value -- MakeObj() as TFoo, TFoo(MakeObj()) --
    is the same pointer, so it carries the operand's +1: a consuming site
    that saw only the cast retained it again (a store) or never released it
    (a receiver, an argument), leaking the object on both backends. }
  if (AExpr is TAsExpr) and (AExpr.ResolvedType.Kind = tyClass) then
    Exit(ArcExprOwnsRef(TAsExpr(AExpr).Obj));
  if (AExpr is TFuncCallExpr) and (AExpr.ResolvedType.Kind = tyClass) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (not TFuncCallExpr(AExpr).IsProcFieldCall) and
     (TFuncCallExpr(AExpr).Args <> nil) and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     SameText(TFuncCallExpr(AExpr).Name, AExpr.ResolvedType.Name) then
    Exit(ArcExprOwnsRef(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])));
  if AExpr is TFuncCallExpr then
  begin
    { ClassCreate(Cls, ...) is _ClassCreate (+1) whether or not a declared
      constructor runs afterwards -- ResolvedDecl is nil for the implicit one }
    { an implicit-Self procedural-FIELD call (C(2) inside a method, C a
      closure / function-pointer field) returns +1 exactly like the
      procedural-variable form -- not counting it leaked one string per
      call on both backends }
    if (TFuncCallExpr(AExpr).ResolvedDecl <> nil) or
       IsBuiltinCall(TFuncCallExpr(AExpr), 'ClassCreate') or
       TFuncCallExpr(AExpr).IsIndirectCall or
       TFuncCallExpr(AExpr).IsProcFieldCall then
      Result := True;
    Exit;
  end;
  { FuncPtrExpr(args) -- a call through the procedure pointer an expression
    yields (GetFn()(X), Fns[I](X)) -- returns +1 exactly like the
    procedural-variable form above.  Missing here, the assignment retained
    the result again and leaked one reference per call. }
  if AExpr is TIndirectFuncCallExpr then
    Exit(True);
  { inherited F(...) is a call like any other }
  if AExpr is TInheritedCallExpr then
    Exit(True);
  { Indexed property subscript: L[I] desugars to Subscript(FieldAccess(Items))
    where Items has a ReadMethod.  The subscript emitter delegates to the
    getter — the result inherits the +1. }
  if IsFoldedPropSubscript(AExpr) and
     (TFieldAccessExpr(TStringSubscriptExpr(AExpr).StrExpr).PropRead.ReadMethod <> '') then
    Result := True;
end;

function LoweredCallStmt(AStmt: TASTStmt): TASTStmt;
begin
  Result := nil;
  if AStmt is TMethodCallStmt then
    Result := TMethodCallStmt(AStmt).LoweredCall
  else if AStmt is TProcCall then
    Result := TProcCall(AStmt).LoweredCall;
end;

function LoweredSetterCall(AStmt: TASTStmt): TMethodCallStmt;
var
  S: TASTStmt;
begin
  S := nil;
  if AStmt is TAssignment then
    S := TAssignment(AStmt).SetterCall
  else if AStmt is TFieldAssignment then
    S := TFieldAssignment(AStmt).SetterCall
  else if AStmt is TStaticSubscriptAssign then
    S := TStaticSubscriptAssign(AStmt).SetterCall;
  Result := nil;
  if S is TMethodCallStmt then
    Result := TMethodCallStmt(S);
end;

function IsProcFieldCallExpr(AExpr: TASTExpr): Boolean;
begin
  Result := ((AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsProcFieldCall) or
            ((AExpr is TMethodCallExpr) and
             TMethodCallExpr(AExpr).IsProcFieldCall);
end;

function IsAggCallValue(AExpr: TASTExpr): Boolean;
var
  FA: TFieldAccessExpr;
begin
  Result := False;
  if AExpr = nil then Exit;
  if (AExpr is TFuncCallExpr) or (AExpr is TMethodCallExpr) or
     (AExpr is TIndirectFuncCallExpr) or (AExpr is TInheritedCallExpr) or
     IsFoldedPropSubscript(AExpr) then
    Exit(True);
  if AExpr is TIdentExpr then
    Exit(TIdentExpr(AExpr).IsImplicitSelfMethod);
  if AExpr is TFieldAccessExpr then
  begin
    FA := TFieldAccessExpr(AExpr);
    Result := FA.IsMethodCall or
              ((FA.PropRead <> nil) and (FA.PropRead.ReadMethod <> ''));
  end;
end;

function IsOALitBlock(AExpr: TASTExpr): Boolean;
begin
  Result := (AExpr is TArrayLiteralExpr) and
    not ((AExpr.ResolvedType <> nil) and
         (AExpr.ResolvedType.Kind = tyDynArray));
end;

function IsWordValue(AExpr: TASTExpr): Boolean;
begin
  Result := (AExpr.ResolvedType <> nil) and
    (AExpr.ResolvedType.Kind in [tyClass, tyPointer, tyPChar, tyMetaClass,
       tyInteger, tyInt64, tyUInt32, tyUInt64]);
end;

function ExprMayCall(AExpr: TASTExpr): Boolean;
var
  FA: TFieldAccessExpr;
begin
  if AExpr = nil then
    Exit(False);
  { a weak read is a call to _WeakLoad }
  if IsWeakSlotRead(AExpr) then
    Exit(True);
  if (AExpr is TIntLiteral) or (AExpr is TFloatLiteral) or
     (AExpr is TStringLiteral) or (AExpr is TNilLiteral) then
    Exit(False);
  if AExpr is TIdentExpr then
  begin
    { a bare getter property or zero-arg method of Self is a call; a lowered
      identifier is whatever it was lowered to }
    if TIdentExpr(AExpr).IsImplicitSelfMethod then
      Exit(True);
    Exit(ExprMayCall(TIdentExpr(AExpr).LoweredExpr));
  end;
  if AExpr is TFieldAccessExpr then
  begin
    FA := TFieldAccessExpr(AExpr);
    if FA.IsMethodCall or FA.IsInterfaceCall or FA.IsConstructorCall or
       FA.IsBuiltinToString or (FA.PropRead <> nil) or FA.IsStaticPropGet then
      Exit(True);
    if FA.LoweredSubscript <> nil then
      Exit(ExprMayCall(FA.LoweredSubscript));
    Exit(ExprMayCall(FA.Base) or ExprMayCall(FA.PropIndexExpr));
  end;
  if AExpr is TStringSubscriptExpr then
    Exit(ExprMayCall(TStringSubscriptExpr(AExpr).StrExpr) or
         ExprMayCall(TStringSubscriptExpr(AExpr).IndexExpr));
  if AExpr is TDerefExpr then
    Exit(ExprMayCall(TDerefExpr(AExpr).Expr));
  if AExpr is TBinaryExpr then
    Exit((TBinaryExpr(AExpr).LoweredCall <> nil) or
         ExprMayCall(TBinaryExpr(AExpr).Left) or
         ExprMayCall(TBinaryExpr(AExpr).Right));
  if AExpr is TNotExpr then
    Exit(ExprMayCall(TNotExpr(AExpr).Expr));
  if AExpr is TNegExpr then
    Exit((TNegExpr(AExpr).LoweredCall <> nil) or
         ExprMayCall(TNegExpr(AExpr).Expr));
  { an index check is inline code around its index (ADR-0144) }
  if IsIndexCheck(AExpr) then
    Exit(ExprMayCall(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])));
  { a cast between values of one word is its operand }
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsTypeCast and
     (TFuncCallExpr(AExpr).Args.Count = 1) and
     IsWordValue(AExpr) and
     IsWordValue(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) then
    Exit(ExprMayCall(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])));
  Result := True;
end;

{ True for a value that runs no code of the program although ExprMayCall
  has to say it may call: a set of such values, the address of a place or a
  method. }
function ValueRunsNoCode(AExpr: TASTExpr): Boolean;
begin
  if AExpr is TAddrOfExpr then
    Exit((TAddrOfExpr(AExpr).Expr is TIdentExpr) or
         not ExprMayCall(TAddrOfExpr(AExpr).Expr));
  if (AExpr is TArrayLiteralExpr) and (AExpr.ResolvedType <> nil) and
     (AExpr.ResolvedType.Kind = tySet) then
    Exit(not SetOperandMayCall(AExpr));
  Result := not ExprMayCall(AExpr);
end;

function PathStepIsValue(AExpr: TASTExpr): Boolean;
var
  FA: TFieldAccessExpr;
begin
  if (AExpr.ResolvedType <> nil) and
     (AExpr.ResolvedType.Kind = tyInterface) then
    Exit(False);
  if IsAggCallValue(AExpr) or IsWeakSlotRead(AExpr) then
    Exit(True);
  if not (AExpr is TFieldAccessExpr) then
    Exit(False);
  FA := TFieldAccessExpr(AExpr);
  Result := FA.IsInterfaceCall or FA.IsStaticPropGet or FA.IsConstructorCall;
end;

function PathStepInner(AExpr: TASTExpr): TASTExpr;
begin
  Result := nil;
  if (AExpr is TFuncCallExpr) and TFuncCallExpr(AExpr).IsTypeCast and
     (TFuncCallExpr(AExpr).Args.Count = 1) then
  begin
    Result := TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]);
    if not (IsWordValue(AExpr) and IsWordValue(Result)) then
      Result := nil;
  end
  else if AExpr is TAddrOfExpr then
    Result := TAddrOfExpr(AExpr).Expr;
end;

function PathStepWaits(AExpr: TASTExpr): Boolean;
var
  E: TASTExpr;
begin
  E := AExpr;
  while PathStepInner(E) <> nil do
    E := PathStepInner(E);
  Result := not ExprMayCall(E);
end;

function LoweredPathStep(AExpr: TASTExpr): TASTExpr;
begin
  Result := nil;
  if AExpr is TIdentExpr then
    Result := TIdentExpr(AExpr).LoweredExpr
  else if AExpr is TFieldAccessExpr then
    Result := TFieldAccessExpr(AExpr).LoweredSubscript;
end;

{ True when AExpr reads an element of an array, however it is written. }
function IsArrayElementRead(AExpr: TASTExpr): Boolean;
var
  E: TASTExpr;
begin
  E := AExpr;
  while LoweredPathStep(E) <> nil do
    E := LoweredPathStep(E);
  Result := (E is TStringSubscriptExpr) or
    ((E is TFieldAccessExpr) and (TFieldAccessExpr(E).PropIndexExpr <> nil));
end;

function ElemWriteByAddress(AStmt: TStaticSubscriptAssign): Boolean;
var
  Elem: TTypeDesc;
begin
  if (AStmt.BaseExpr = nil) or (AStmt.ResolvedArrayType = nil) then
    Exit(False);
  if (AStmt.ResolvedArrayType.Kind = tyDynArray) and
     IsArrayElementRead(AStmt.BaseExpr) then
    Exit(False);
  if AStmt.ResolvedArrayType.Kind = tyDynArray then
    Elem := TDynArrayTypeDesc(AStmt.ResolvedArrayType).ElementType
  else if AStmt.ResolvedArrayType.Kind = tyStaticArray then
    Elem := TStaticArrayTypeDesc(AStmt.ResolvedArrayType).ElementType
  else
    Exit(False);
  Result := (Elem.Kind = tyInterface) or
    not ValueRunsNoCode(AStmt.ValueExpr) or ExprMayCall(AStmt.IndexExpr) or
    ExprMayCall(AStmt.BaseExpr);
end;

function NewElemPointerWrite(AStmt: TStaticSubscriptAssign): TPointerWriteStmt;
var
  Sub: TStringSubscriptExpr;
  Addr: TAddrOfExpr;
begin
  Sub := TStringSubscriptExpr.Create();
  Sub.Line := AStmt.Line;
  Sub.Col := AStmt.Col;
  Sub.StrExpr := AStmt.BaseExpr;
  Sub.IndexExpr := AStmt.IndexExpr;
  if AStmt.ResolvedArrayType.Kind = tyDynArray then
    Sub.ResolvedType := TDynArrayTypeDesc(AStmt.ResolvedArrayType).ElementType
  else
    Sub.ResolvedType := TStaticArrayTypeDesc(AStmt.ResolvedArrayType).ElementType;
  Addr := TAddrOfExpr.Create();
  Addr.Line := AStmt.Line;
  Addr.Col := AStmt.Col;
  Addr.Expr := Sub;
  Result := TPointerWriteStmt.Create();
  Result.Line := AStmt.Line;
  Result.Col := AStmt.Col;
  Result.PtrExpr := Addr;
  Result.ValExpr := AStmt.ValueExpr;
  Result.BaseTy := Sub.ResolvedType;
end;

procedure DropElemPointerWrite(AWrite: TPointerWriteStmt);
var
  Sub: TStringSubscriptExpr;
begin
  Sub := TStringSubscriptExpr(TAddrOfExpr(AWrite.PtrExpr).Expr);
  Sub.StrExpr := nil;
  Sub.IndexExpr := nil;
  AWrite.ValExpr := nil;
  AWrite.Free();
end;

function FieldRecvIsClass(AStmt: TFieldAssignment): Boolean;
begin
  Result := (AStmt.ObjExpr.ResolvedType <> nil) and
    (AStmt.ObjExpr.ResolvedType.Kind = tyClass);
end;

function FieldAddrAfterValue(AStmt: TFieldAssignment): Boolean;
begin
  Result := (AStmt.ObjExpr <> nil) and (AStmt.FieldInfo <> nil) and
    not AStmt.IsElemWrite and not ValueRunsNoCode(AStmt.Expr) and
    not (FieldRecvIsClass(AStmt) and ExprMayCall(AStmt.ObjExpr));
end;

function FieldRecvMayMove(AStmt: TFieldAssignment): Boolean;
begin
  Result := (AStmt.ObjExpr = nil) and AStmt.IsClassAccess and
    (AStmt.FieldInfo <> nil) and not AStmt.IsElemWrite and
    not ValueRunsNoCode(AStmt.Expr);
end;

function FieldRecvFirst(AStmt: TFieldAssignment): Boolean;
var
  V: TASTExpr;
begin
  V := AStmt.Expr;
  { an element of an array field: the indexes on the way to it are checked
    before a value that may run code }
  if (AStmt.ObjExpr <> nil) and (AStmt.FieldInfo <> nil) and
     AStmt.IsElemWrite and not ValueRunsNoCode(V) and
     PlaceHasDynIndex(AStmt.ObjExpr) then
    Exit(True);
  Result := (AStmt.ObjExpr <> nil) and (AStmt.FieldInfo <> nil) and
    ExprMayCall(AStmt.ObjExpr) and
    (AStmt.IsElemWrite or
     not ((V is TIntLiteral) or (V is TFloatLiteral) or
          (V is TStringLiteral) or (V is TNilLiteral)));
end;

function PointerFirst(AStmt: TPointerWriteStmt): Boolean;
var
  V: TASTExpr;
begin
  V := AStmt.ValExpr;
  Result := not PathStepWaits(AStmt.PtrExpr) and
    not ((V is TIntLiteral) or (V is TFloatLiteral) or
         (V is TStringLiteral) or (V is TNilLiteral));
end;

function PlaceHasIndex(AExpr: TASTExpr): Boolean;
var
  FA: TFieldAccessExpr;
begin
  if AExpr is TStringSubscriptExpr then
    Exit(True);
  if AExpr is TDerefExpr then
    Exit(PlaceHasIndex(TDerefExpr(AExpr).Expr));
  if PathStepInner(AExpr) <> nil then
    Exit(PlaceHasIndex(PathStepInner(AExpr)));
  if not (AExpr is TFieldAccessExpr) then
    Exit(False);
  FA := TFieldAccessExpr(AExpr);
  Result := (FA.PropIndexExpr <> nil) or PlaceHasIndex(FA.Base);
end;

function PlaceHasDynIndex(AExpr: TASTExpr): Boolean;
var
  FA: TFieldAccessExpr;
  Base: TASTExpr;
begin
  if LoweredPathStep(AExpr) <> nil then
    Exit(PlaceHasDynIndex(LoweredPathStep(AExpr)));
  if AExpr is TStringSubscriptExpr then
  begin
    Base := TStringSubscriptExpr(AExpr).StrExpr;
    Exit((Base.ResolvedType = nil) or
      (Base.ResolvedType.Kind <> tyStaticArray) or PlaceHasDynIndex(Base));
  end;
  if AExpr is TDerefExpr then
    Exit(PlaceHasDynIndex(TDerefExpr(AExpr).Expr));
  if PathStepInner(AExpr) <> nil then
    Exit(PlaceHasDynIndex(PathStepInner(AExpr)));
  if not (AExpr is TFieldAccessExpr) then
    Exit(False);
  FA := TFieldAccessExpr(AExpr);
  if (FA.PropIndexExpr <> nil) and ((FA.FieldInfo = nil) or
     (FA.FieldInfo.TypeDesc.Kind <> tyStaticArray)) then
    Exit(True);
  Result := PlaceHasDynIndex(FA.Base);
end;

function SetOperandMayCall(AExpr: TASTExpr): Boolean;
var
  I: Int;
begin
  if AExpr is TArrayLiteralExpr then
  begin
    for I := 0 to TArrayLiteralExpr(AExpr).Elements.Count - 1 do
      if SetOperandMayCall(
           TASTExpr(TArrayLiteralExpr(AExpr).Elements.Items[I])) then
        Exit(True);
    Exit(False);
  end;
  if AExpr is TSetRangeExpr then
    Exit(SetOperandMayCall(TSetRangeExpr(AExpr).LowExpr) or
         SetOperandMayCall(TSetRangeExpr(AExpr).HighExpr));
  if (AExpr is TBinaryExpr) and (TBinaryExpr(AExpr).LoweredCall = nil) then
    Exit(SetOperandMayCall(TBinaryExpr(AExpr).Left) or
         SetOperandMayCall(TBinaryExpr(AExpr).Right));
  Result := ExprMayCall(AExpr);
end;

function SetOperandNeedsCopy(ALeft, ARight: TASTExpr): Boolean;
begin
  { an operator, a literal and a call have a buffer of their own }
  if (ALeft is TBinaryExpr) or (ALeft is TArrayLiteralExpr) or
     (ALeft is TFuncCallExpr) or (ALeft is TMethodCallExpr) then
    Exit(False);
  Result := SetOperandMayCall(ARight);
end;

function AccessPathHasCall(AExpr: TASTExpr): Boolean;
var
  FA: TFieldAccessExpr;
begin
  if AExpr = nil then
    Exit(False);
  { a weak read is a call to _WeakLoad, and defers a release: evaluated on
    every use it would take a new reference each time }
  if IsWeakSlotRead(AExpr) then
    Exit(True);
  if IsAggCallValue(AExpr) then
    Exit(True);
  if (AExpr is TIntLiteral) or (AExpr is TFloatLiteral) or
     (AExpr is TStringLiteral) or (AExpr is TNilLiteral) then
    Exit(False);
  if AExpr is TIdentExpr then
    Exit(False);
  if AExpr is TFieldAccessExpr then
  begin
    FA := TFieldAccessExpr(AExpr);
    Exit(AccessPathHasCall(FA.Base) or AccessPathHasCall(FA.PropIndexExpr));
  end;
  if AExpr is TStringSubscriptExpr then
    Exit(AccessPathHasCall(TStringSubscriptExpr(AExpr).StrExpr) or
         AccessPathHasCall(TStringSubscriptExpr(AExpr).IndexExpr));
  if AExpr is TDerefExpr then
    Exit(AccessPathHasCall(TDerefExpr(AExpr).Expr));
  if AExpr is TBinaryExpr then
    Exit((TBinaryExpr(AExpr).LoweredCall <> nil) or
         AccessPathHasCall(TBinaryExpr(AExpr).Left) or
         AccessPathHasCall(TBinaryExpr(AExpr).Right));
  if AExpr is TNotExpr then
    Exit(AccessPathHasCall(TNotExpr(AExpr).Expr));
  if AExpr is TNegExpr then
    Exit((TNegExpr(AExpr).LoweredCall <> nil) or
         AccessPathHasCall(TNegExpr(AExpr).Expr));
  if IsIndexCheck(AExpr) then
    Exit(AccessPathHasCall(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])));
  Result := True;
end;

function IsFoldedPropSubscript(AExpr: TASTExpr): Boolean;
begin
  Result := (AExpr is TStringSubscriptExpr) and
            (TStringSubscriptExpr(AExpr).IndexExpr = nil) and
            (TStringSubscriptExpr(AExpr).StrExpr is TFieldAccessExpr) and
            (TFieldAccessExpr(TStringSubscriptExpr(AExpr).StrExpr).PropRead <> nil);
end;

function ExprMayDeferTransientBase(AExpr: TASTExpr): Boolean;
var
  FA: TFieldAccessExpr;
  I: Int;
  Weak: TASTExpr;
begin
  Result := False;
  if AExpr = nil then Exit;
  { a weak read defers the release of the reference _WeakLoad took; a nil
    test of a weak slot is a plain load, so only the bases under it can }
  if IsWeakSlotRead(AExpr) then
    Exit(True);
  Weak := WeakNilTestOperand(AExpr);
  if Weak <> nil then
  begin
    if Weak is TFieldAccessExpr then
      Exit(ExprMayDeferTransientBase(TFieldAccessExpr(Weak).Base) or
           ExprMayDeferTransientBase(TFieldAccessExpr(Weak).PropIndexExpr));
    Exit(False);
  end;
  if (AExpr is TIntLiteral) or (AExpr is TFloatLiteral) or
     (AExpr is TStringLiteral) or (AExpr is TNilLiteral) then
    Exit;
  if AExpr is TIdentExpr then
    { a bare name; a bare property read is lowered to Self.Prop }
    Exit(ExprMayDeferTransientBase(TIdentExpr(AExpr).LoweredExpr));
  if AExpr is TFieldAccessExpr then
  begin
    FA := TFieldAccessExpr(AExpr);
    { a field read whose base is an owned transient (MakeObj().Field):
      x86-64 defers the base's release for a field of any type, an ordinal
      as well as a class or interface }
    if (FA.Base <> nil) and FA.IsClassAccess and (FA.FieldInfo <> nil) and
       (not FA.IsConstant) and ArcExprOwnsRef(FA.Base) then
      Exit(True);
    { a static var read through a property: its receiver, evaluated only for
      its effects, is released at the statement end }
    if FA.IsClassVarRead and (FA.Base <> nil) and ArcExprOwnsRef(FA.Base) then
      Exit(True);
    { a getter or a parenless method call holds its receiver unless that is
      Self itself (a bare Prop inside a method) }
    if FA.IsMethodCall or
       ((FA.PropRead <> nil) and (FA.PropRead.ReadMethod <> '') and
        not (FA.IsImplicitSelf and (FA.Base = nil) and
             (FA.ImplicitBaseInfo = nil))) then
      Exit(True);
    Exit(ExprMayDeferTransientBase(FA.Base) or
         ExprMayDeferTransientBase(FA.PropIndexExpr));
  end;
  { recurse through every subexpression EmitExpr descends into }
  if AExpr is TBinaryExpr then
  begin
    if TBinaryExpr(AExpr).LoweredCall <> nil then
      Exit(ExprMayDeferTransientBase(TBinaryExpr(AExpr).LoweredCall));
    Result := ExprMayDeferTransientBase(TBinaryExpr(AExpr).Left) or
              ExprMayDeferTransientBase(TBinaryExpr(AExpr).Right);
  end
  else if AExpr is TNotExpr then
    Result := ExprMayDeferTransientBase(TNotExpr(AExpr).Expr)
  else if AExpr is TNegExpr then
  begin
    if TNegExpr(AExpr).LoweredCall <> nil then
      Exit(ExprMayDeferTransientBase(TNegExpr(AExpr).LoweredCall));
    Result := ExprMayDeferTransientBase(TNegExpr(AExpr).Expr);
  end
  else if AExpr is TIsExpr then
    Result := ExprMayDeferTransientBase(TIsExpr(AExpr).Obj)
  else if AExpr is TAsExpr then
    Result := ExprMayDeferTransientBase(TAsExpr(AExpr).Obj)
  else if AExpr is TStringSubscriptExpr then
  begin
    { GetS()[I] parks the string it indexes until the statement ends
      (BUG-20261223-x86-loop-condition-parked-leak) }
    if ArcExprOwnsRef(TStringSubscriptExpr(AExpr).StrExpr) or
       ArcExprIsUnownedStrTransient(TStringSubscriptExpr(AExpr).StrExpr) then
      Exit(True);
    Result := ExprMayDeferTransientBase(TStringSubscriptExpr(AExpr).StrExpr) or
              ExprMayDeferTransientBase(TStringSubscriptExpr(AExpr).IndexExpr)
  end
  else if AExpr is TDerefExpr then
    Result := ExprMayDeferTransientBase(TDerefExpr(AExpr).Expr)
  else if AExpr is TMethodCallExpr then
  begin
    { a call on an instance, an interface or through a procedural field
      holds its receiver for the call; a static call or a constructor has
      none to hold }
    if not (TMethodCallExpr(AExpr).IsStaticCall or
            TMethodCallExpr(AExpr).IsConstructorCall) then
      Exit(True);
    Result := ExprMayDeferTransientBase(TMethodCallExpr(AExpr).ObjExpr);
    if not Result and (TMethodCallExpr(AExpr).Args <> nil) then
      for I := 0 to TMethodCallExpr(AExpr).Args.Count - 1 do
        if ExprMayDeferTransientBase(
             TASTExpr(TMethodCallExpr(AExpr).Args.Items[I])) then
          Exit(True);
  end
  else if AExpr is TFuncCallExpr then
  begin
    { a call through a procedural variable or field holds the closure's
      environment / the method pointer's receiver }
    if TFuncCallExpr(AExpr).IsIndirectCall or
       TFuncCallExpr(AExpr).IsProcFieldCall then
      Exit(True);
    { a cast or builtin of a string or class transient -- PChar(GetS()),
      Pointer(MakeObj()), UInt(MakeObj()) -- parks its operand until the
      statement ends: a loop condition that took the fused branch never
      released it, once per iteration on x86-64
      (BUG-20261223-x86-loop-condition-parked-leak) }
    if (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
       (TFuncCallExpr(AExpr).Args <> nil) and
       (TFuncCallExpr(AExpr).Args.Count = 1) and
       (ArcExprOwnsRef(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0])) or
        ArcExprIsUnownedStrTransient(TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]))) then
      Exit(True);
    if TFuncCallExpr(AExpr).Args <> nil then
      for I := 0 to TFuncCallExpr(AExpr).Args.Count - 1 do
        if ExprMayDeferTransientBase(
             TASTExpr(TFuncCallExpr(AExpr).Args.Items[I])) then
          Exit(True);
  end
  else
    { anything else (an indirect call, a cast, a set or array literal, ...):
      assume it may }
    Result := True;
end;

function ArcExprIsUnownedStrTransient(AExpr: TASTExpr): Boolean;
begin
  Result := False;
  if AExpr = nil then Exit;
  if AExpr.ResolvedType = nil then Exit;
  if not AExpr.ResolvedType.IsString() then Exit;
  { String concatenation: _StringConcat returns an rc = 0 StrAlloc buffer. }
  if AExpr is TBinaryExpr then
    Exit(True);
  { Built-in call (no resolved decl, not an indirect call through a proc
    variable): the RTL helpers return rc = 0 StrAlloc buffers.  The
    'string(x)' conversion is one of them only when x is a PChar:
    string(pchar) always allocates (_StringFromPChar), so an unstored
    result must be disposed or it leaks one buffer per evaluation -- a
    file-system call in a loop grew the arena without bound on arm64.
    string(string) can be a pointer-preserving no-op, and disposing that
    would free the source, so every other cast-shaped call stays borrowed. }
  { (an implicit-Self procedural-field call has no resolved decl either, but
    it is a real call returning +1 -- ArcExprOwnsRef -- not a built-in) }
  if (AExpr is TFuncCallExpr) and
     (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
     (not TFuncCallExpr(AExpr).IsIndirectCall) and
     (not TFuncCallExpr(AExpr).IsProcFieldCall) then
  begin
    if not IsBuiltinCall(TFuncCallExpr(AExpr), 'string') then
      Exit(True);
    if (TFuncCallExpr(AExpr).Args.Count = 1) and
       (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType <> nil) and
       (TASTExpr(TFuncCallExpr(AExpr).Args.Items[0]).ResolvedType.Kind = tyPChar) then
      Exit(True);
  end;
end;

function ArcIsOwnedClassCompare(AExpr: TASTExpr): Boolean;
var
  BE: TBinaryExpr;
begin
  Result := False;
  if not (AExpr is TBinaryExpr) then Exit;
  BE := TBinaryExpr(AExpr);
  if not (BE.Op in [boEQ, boNE]) then Exit;
  Result :=
    ((BE.Left.ResolvedType <> nil) and (BE.Left.ResolvedType.Kind = tyClass) and
     ArcExprOwnsRef(BE.Left)) or
    ((BE.Right.ResolvedType <> nil) and (BE.Right.ResolvedType.Kind = tyClass) and
     ArcExprOwnsRef(BE.Right));
end;

function ArcBuiltinStrArgOwnsRef(AExpr: TASTExpr): Boolean;
begin
  Result := False;
  if AExpr = nil then Exit;
  if AExpr.ResolvedType = nil then Exit;
  if not AExpr.ResolvedType.IsString() then Exit;
  Result := ArcExprOwnsRef(AExpr) or ArcExprIsUnownedStrTransient(AExpr);
end;

function IsSignedOrdinal(AType: TTypeDesc): Boolean;
begin
  { an enumeration's ordinals may be negative }
  Result := (AType <> nil) and
    (AType.Kind in [tyInt8, tySmallInt, tyInteger, tyInt64, tyEnum]);
end;

{ True for an integer constant whose 64 bits read as a signed number are not
  negative. }
function IsNonNegativeConst(AExpr: TASTExpr): Boolean;
begin
  if AExpr is TIntLiteral then
    Exit(TIntLiteral(AExpr).Value >= 0);
  if AExpr is TIdentExpr then
    Exit(TIdentExpr(AExpr).IsConstant and (TIdentExpr(AExpr).ConstValue >= 0));
  Result := (AExpr is TFieldAccessExpr) and
    TFieldAccessExpr(AExpr).IsConstant and
    (TFieldAccessExpr(AExpr).ConstArraySymbol = '') and
    (TFieldAccessExpr(AExpr).ConstValue >= 0);
end;

{ True when AExpr is a UInt64 and AOther a narrower signed value that may be
  negative. }
function IsUInt64BesideSigned(AExpr, AOther: TASTExpr): Boolean;
begin
  Result := (AExpr.ResolvedType <> nil) and
    (AExpr.ResolvedType.Kind = tyUInt64) and
    IsSignedOrdinal(AOther.ResolvedType) and
    (AOther.ResolvedType.Kind <> tyInt64) and not IsNonNegativeConst(AOther);
end;

function ClampsForCompare(AExpr, AOther: TASTExpr): Boolean;
begin
  Result := IsUInt64BesideSigned(AExpr, AOther) and
    not IsNonNegativeConst(AExpr);
end;

function ForBoundToTest(AFor: TForStmt; AVarType: TTypeDesc): TASTExpr;
begin
  Result := nil;
  if (AVarType = nil) or
     not (AVarType.Kind in [tyByte, tyWord, tyUInt32, tyUInt64]) then
    Exit;
  if AFor.IsDownTo then
    Result := AFor.StartExpr
  else
    Result := AFor.EndExpr;
  if not IsSignedOrdinal(Result.ResolvedType) or IsNonNegativeConst(Result) then
    Result := nil;
end;

function TypesCompareUnsigned(ALeft, ARight: TTypeDesc): Boolean;
begin
  if (ALeft <> nil) and (ALeft.Kind in [tyPointer, tyClass, tyInterface,
    tyString, tyPChar, tyDynArray, tyProcedural, tyUInt64, tySet]) then
    Exit(True);
  if (ARight <> nil) and (ARight.Kind in [tyUInt64, tySet]) then
    Exit(True);
  if IsSignedOrdinal(ALeft) or IsSignedOrdinal(ARight) then
    Exit(False);
  Result :=
    ((ALeft <> nil) and
     (ALeft.Kind in [tyByte, tyBoolean, tyWord, tyUInt32])) or
    ((ARight <> nil) and
     (ARight.Kind in [tyByte, tyBoolean, tyWord, tyUInt32]));
end;

procedure NoteBodyConsts(ABody: TBlock; AList: TObjectList);
var
  I: Int;
  CD: TConstDecl;
begin
  if ABody = nil then
    Exit;
  for I := 0 to ABody.ConstDecls.Count - 1 do
  begin
    CD := TConstDecl(ABody.ConstDecls.Items[I]);
    if (CD.ConstSetBytes <> nil) or
       (CD.IsArrayConst and (CD.ArrayElements <> nil) and
        (CD.ArrayElements.Count > 0)) then
      AList.Add(CD);
  end;
end;

function CompareIsUnsigned(ALeft, ARight: TASTExpr): Boolean;
begin
  Result := not IsUInt64BesideSigned(ALeft, ARight) and
    not IsUInt64BesideSigned(ARight, ALeft) and
    TypesCompareUnsigned(ALeft.ResolvedType, ARight.ResolvedType);
end;

function CompareNeeds64Bits(ALeft, ARight: TTypeDesc): Boolean;
begin
  if (ALeft = nil) or (ARight = nil) then
    Exit(False);
  Result := ((ALeft.Kind = tyUInt32) and IsSignedOrdinal(ARight)) or
    ((ARight.Kind = tyUInt32) and IsSignedOrdinal(ALeft));
end;

function UnitInitSym(const AUnitName: string): string;
begin
  Result := CodegenMangle(AUnitName) + '.0init';
end;

function UnitFiniSym(const AUnitName: string): string;
begin
  Result := CodegenMangle(AUnitName) + '.0fini';
end;

{ What stands for the character C in an assembler's symbol; '' when C stays. }
function MangledChar(C: Int): string;
begin
  case C of
    Ord('<'): Result := '.1';
    Ord(','): Result := '.2';
    Ord('>'): Result := '.3';
    Ord(' '): Result := '.4';
    Ord('$'): Result := '.5';
    Ord('@'): Result := '.6';
    Ord('^'): Result := '.7';
    Ord('['): Result := '.8';
    Ord(']'): Result := '.9';
    { a bound's sign, so a digit follows; a letter follows the others' }
    Ord('-'): Result := '.0';
    Ord('('): Result := '.0a';
    Ord(')'): Result := '.0b';
    Ord(':'): Result := '.0c';
    Ord(';'): Result := '.0d';
  else
    Result := '';
  end;
end;

function CodegenMangle(const AName: string): string;
var
  I, Kept: Int;
  Sub: string;
begin
  Result := '';
  Kept := 0;
  for I := 0 to Length(AName) - 1 do
  begin
    Sub := MangledChar(StrAt(AName, I));
    if Sub = '' then Continue;
    Result := Result + Copy(AName, Kept, I - Kept) + Sub;
    Kept := I + 1;
  end;
  if Kept = 0 then
    Exit(AName);
  Result := Result + Copy(AName, Kept, Length(AName) - Kept);
end;

function IntfRefName(AResolved: TTypeDesc; const ASourceName: string): string;
begin
  if (AResolved <> nil) and (AResolved.Name <> '') then
    Result := AResolved.Name
  else
    Result := ASourceName;
end;

function IsIntfType(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and (AType.Kind = tyInterface);
end;

function NestedCapturedVarType(ADecl: TMethodDecl;
  const AName: string): TTypeDesc;
var
  Encl: TMethodDecl;
  I, J: Int;
  VD:   TVarDecl;
begin
  Result := nil;
  if ADecl = nil then Exit;
  Encl := ADecl.EnclosingDecl;
  while Encl <> nil do
  begin
    if Encl.Body <> nil then
      for I := 0 to Encl.Body.Decls.Count - 1 do
      begin
        VD := TVarDecl(Encl.Body.Decls.Items[I]);
        for J := 0 to VD.Names.Count - 1 do
          if SameText(VD.Names.Strings[J], AName) then
          begin
            Result := VD.ResolvedType;
            Exit;
          end;
      end;
    for I := 0 to Encl.Params.Count - 1 do
      if SameText(TMethodParam(Encl.Params.Items[I]).ParamName, AName) then
      begin
        Result := TMethodParam(Encl.Params.Items[I]).ResolvedType;
        Exit;
      end;
    Encl := Encl.EnclosingDecl;
  end;
end;

end.