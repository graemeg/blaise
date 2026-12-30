{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit blaise.codegen.native.backend;

{ Abstract per-architecture machine-code lowering base for the native code
  generator.

  Lives in its own unit (separate from blaise.codegen.native) so the concrete
  per-CPU backends — blaise.codegen.native.x86_64 etc. — can subclass it
  without a circular dependency back to the driver unit that constructs them.

  A concrete subclass implements instruction selection, register allocation,
  ABI lowering, and assembly printing for one target CPU.  Shared, non-abstract
  helpers (the naive stack-slot allocator, cross-target emit utilities) will be
  added here as the backend grows.

  ARC lowering note: the *decision* logic for ARC is target-independent —
  `NativeExprOwnsRef` (a free function over the AST) decides whether a value
  owns +1, and the field-kind walk (EmitRecordFieldReleases /
  EmitRecordFieldRetains / EmitManagedReleaseAt / EmitStaticArrayReleaseElems
  below) decides *which* fields/elements need a release or retain.  Those
  walks live HERE as Template Methods: the walk order, field-kind dispatch,
  weak/unretained filtering and record/static-array recursion are shared,
  while the leaf steps (which scratch register holds a derived base across a
  call, which mnemonic loads a slot, which runtime helper is called) are the
  abstract Arc*/Emit*SlotAt primitives each per-CPU backend implements.  A
  new CPU backend (arm64) implements only the primitives and inherits the
  walk — the field-kind dispatch is never duplicated per subclass. }

interface

uses
  SysUtils, Classes, contnrs, uAST, uSymbolTable, blaise.codegen, strutils,
  blaise.codegen.target, uDebugFacts, uUnwindFacts, uStrCompat;

const
  { The string header the RTL lays out (runtime.str's layout block):
    Capacity (8), pad (4), RefCount (4, -1 = immortal), Length (8), then
    the data.  STR_LIT_HDR is the bytes from an immortal literal's label
    to its data pointer. }
  STR_LIT_HDR = 24;
  STR_LEN_OFS = -8;    { the Int64 Length, from the data pointer }
  { The program's teardown routine: EmitProgram emits it beside main and
    registers it with the runtime (_SetProgramTeardown) once every unit is
    initialised; the end of main or a Halt, whichever comes first, runs it
    (runtime.exc _RunProgramTeardown). }
  PROG_TEARDOWN_SYM = 'blaise_program_teardown';

type
  ENativeCodeGenError = class(Exception);

  { One managed value a routine's frame owns and releases at scope exit: the
    single inventory both the epilogue and the exception unwind table are
    built from, so the two cannot disagree about what a frame owns
    (docs/exception-unwind-cleanup-design.adoc, "Slot inventory").  Each
    backend fills the list in its own epilogue order. }
  TUnwSlotKind = (
    uskStr,      { string: _StringRelease }
    uskClass,    { class reference, closure or block environment: _ClassRelease }
    uskIntf,     { interface: _ClassRelease of the obj half }
    uskDyn,      { dynamic array: _DynArrayRelease }
    uskRefEnv,   { 'reference to' closure: _ClassRelease of the Env at +8 }
    uskWeak,     { [Weak] reference: _WeakClear of the slot }
    uskAgg);     { record with managed fields / static array of managed }

  TUnwSlot = class
  public
    Name: string;           { frame slot (local, parameter or synthesised) }
    Kind: TUnwSlotKind;
    Indirect: Boolean;      { the slot holds the value's address }
    IntfHalf: Boolean;      { x86-64: addressed as an interface's obj half }
    AggType: TTypeDesc;     { uskAgg: the aggregate's type }
    AggForm: Int;           { uskAgg: which release walk (backend-defined) }
    constructor Create(const AName: string; AKind: TUnwSlotKind);
  end;

  TNativeBackend = class
  protected
    FTarget:    TTargetDesc;
    FSymTable:  TSymbolTable;     { not owned }
    FDebugMode: Boolean;
    { Separate-compilation (incremental unit) mode: suppress the once-per-program
      TObject/TCustomAttribute system defs, which the program object provides —
      emitting them in each unit object would collide at link time. }
    FSeparateCompile: Boolean;
    FFinalized: Boolean;
    { Assembly text is built append-only and read once at the end, so a
      TStringBuilder (single growable buffer, no per-line heap string and no
      O(N^2) final concat) is the right structure — the same approach the QBE
      backend's TIRBuffer uses. }
    FAsm:      TStringBuilder;
    { > 0 while an aggregate is released whose storage the unwinder already
      finishes (see AggReleaseBegin) }
    FAggCovered: Int;
    { the backend's exception unwind facts, shown every emitted line while
      a temporary's range is open, to learn whether a call that can raise
      lies inside it (nil: no tables) }
    [Unretained] FUnwObserve: TUnwindFacts;
    { Generic function instances already emitted into FAsm, by instance
      name.  Every module monomorphises its own copy (weak-bound across
      objects), so a whole-program build that appends several modules to one
      buffer would otherwise define the same label twice. }
    FEmittedGenericFuncs: TStringList;
    { Generic class, record and method instances already emitted into FAsm,
      by instance name.  Each module that uses TList<string> carries its own
      instance (weak-bound across objects); a whole-program build appends
      them all to one buffer, where a second copy redefined every label
      (--no-incremental: "duplicate label: TList_string_Grow"). }
    FEmittedGenericTypes: TStringList;
    { (symbol, library) pairs for the `external '<lib>'` routines declared by
      the units and program lowered into this buffer, as 'symbol'#9'library'.
      Emitted once, at the end of the output, as the .blaise.imports
      metadata section (EmitImportsSection). }
    FImportPairs: TStringList;
    { Record the library-qualified external routines among ADecls. }
    procedure NoteImports(ADecls: TObjectList);
    { Record ASym as a C entry this buffer defines: a pair with an empty
      library, so a linker that keeps the internal and C conventions apart
      lets a library-qualified reference bind to it (blaise.linker.pe). }
    procedure NoteCEntry(const ASym: string);
    { Emit the recorded pairs, sorted and deduplicated, then forget them.
      Emits nothing when no routine names a library. }
    procedure EmitImportsSection;
    { --debug allocation-site unit override while emitting a generic clone
      whose Line fields refer to the template's declaring unit; '' = the
      unit being emitted. }
    FLeakSiteUnit: string;
    function ClaimGenericFuncEmit(ADecl: TMethodDecl): Boolean;
    function ClaimGenericTypeEmit(const AInstName: string): Boolean;
    { What the itab of interface AIntf on class AClassRT holds for interface
      method AIndex (BUG-20261215-intf-virtual-dispatch).  The method is
      resolved as Delphi resolves it: in the scope of the nearest class at or
      above AClassRT that DECLARES the interface (a descendant that only
      inherits it shares its ancestor's resolution), as the method the
      analyser bound to it, the nearest one of its name and signature.  When that method is virtual,
      AVSlot is its vtable slot and ARetType its result type: the entry must
      dispatch through Self's vtable, because a conversion picks the itab of
      the expression's STATIC class and the object may be a descendant that
      overrides the method.  Otherwise AVSlot is -1 and ASym the method's
      emitted symbol (unmangled), bound statically.  False when the
      descriptors do not name the method; the caller falls back. }
    function ResolveItabEntry(AClassRT: TRecordTypeDesc;
      AIntf: TInterfaceTypeDesc; AIndex: Int; out AVSlot: Int;
      out ASym: string; out ARetType: TTypeDesc): Boolean;
    { The class, record or method instances of AList (one kind per list)
      that ClaimGenericTypeEmit grants this buffer; not owning. }
    function ClaimGenericInstances(AList: TObjectList): TObjectList;

    { Append one line of assembly (a newline is added).  Virtual so a target
      backend can observe the emitted stream (the x86-64 backend tracks the
      stack depth here to keep call sites 16-byte aligned). }
    procedure Emit(const ALine: string); virtual;
    { Append a blank separator line. }
    procedure EmitBlank;

    { Roll-back support for two-pass function emission (stage-1 register
      promotion): mark the buffer, emit a function, inspect the emitted
      region, and optionally truncate back to the mark and re-emit. }
    function  AsmMark: Int;
    procedure AsmRollback(AMark: Int);
    function  AsmContainsFrom(AMark: Int; const ANeedle: string): Boolean;
    function  AsmCountFrom(AMark: Int; const ANeedle: string): Int;

    { ---- managed threadvar arming ----

      A routine that touches a managed threadvar (string, dyn array, class,
      interface, closure, or an aggregate holding one) calls
      _ThreadVarArm(@node) on entry, so the thread's exit hook releases its
      copy (runtime.mem).  Which nodes a routine needs is known only once its
      body is lowered, so the TLS-address leaf of each backend notes the touch
      (NoteTvArm) and TvArmEnd splices the calls in at the offset TvArmMark
      recorded -- just before the first statement, where no argument register
      is still live.  Scopes nest: a routine emitted while another is open
      (a nested or lifted body) saves and restores the outer state. }
    FTvArmNodes: TStringList;   { nodes the open routine arms; nil = none open }
    FTvArmPos: Int;         { splice offset in FAsm; -1 = not marked yet }
    procedure TvArmBegin(var ASavedNodes: TStringList; var ASavedPos: Int);
    procedure TvArmMark;
    procedure TvArmEnd(ASavedNodes: TStringList; ASavedPos: Int);
    procedure NoteTvArm(const ANode: string);
    { The ISA's call sequence _ThreadVarArm(@ANode), as assembly lines. }
    function  TvArmCallText(const ANode: string): string; virtual; abstract;

    function IsRecordManagedClean(ARec: TRecordTypeDesc): Boolean;
    function IsRecordAllIntegerLeaves(ARec: TRecordTypeDesc): Boolean;
    function IsRecordAllFloatLeaves(ARec: TRecordTypeDesc): Boolean;
    function IsRecordAllIntOrFloatLeaves(ARec: TRecordTypeDesc): Boolean;
    function EightbyteIsSSE(ARec: TRecordTypeDesc; AStartByte: Int): Boolean;
    function ClassifyRecordReturn(ARec: TRecordTypeDesc): TRecReturnClass;

    { ---- ARC field-kind walk (Template Method) ----

      The walks below are shared by every CPU backend; register operands are
      opaque strings the leaf primitives interpret (AT&T '%rbx' today, an
      AArch64 'x19' tomorrow).  ABaseReg must be callee-saved — the walk
      emits runtime calls between uses. }

    { Release every ARC-managed field of ART whose storage starts at the
      address in ABaseReg.  Strings, classes, dyn-arrays and interface
      obj-slots are released and their slots zeroed; weak fields cleared;
      unretained fields skipped; nested record fields recursed into at their
      offset; static-array-of-managed fields walked element-by-element
      (BUG-017) — kept symmetric with EmitRecordFieldRetains / record copy,
      which retain the same elements. }
    procedure EmitRecordFieldReleases(ART: TRecordTypeDesc;
                                      const ABaseReg: string;
                                      AZero: Boolean = True);
    { Release one ARC-managed value of type AType whose storage is at the
      address in ABaseReg.  Scalars (string/class/intf/dynarray) release
      directly; records recurse via EmitRecordFieldReleases; static arrays
      recurse element-by-element via EmitStaticArrayReleaseElems.  When AZero
      is set the scalar managed slot is zeroed after release. }
    procedure EmitManagedReleaseAt(AType: TTypeDesc; const ABaseReg: string;
                                   AZero: Boolean);
    { Release every managed element of a static array whose inline storage
      starts at the address in ABaseReg. }
    procedure EmitStaticArrayReleaseElems(AType: TStaticArrayTypeDesc;
                                          const ABaseReg: string;
                                          AZero: Boolean);
    { Retain every ARC-managed field of ART (the copy-side twin of
      EmitRecordFieldReleases): weak and unretained fields are skipped,
      nested records and static-array-of-managed fields recursed. }
    procedure EmitRecordFieldRetains(ART: TRecordTypeDesc;
                                     const ABaseReg: string);
    { Retain one ARC-managed value of type AType whose storage is at the
      address in ABaseReg — the retain-side mirror of EmitManagedReleaseAt:
      scalars retain directly, records recurse via EmitRecordFieldRetains,
      static arrays via EmitStaticArrayAddRefElems (BUG-017). }
    procedure EmitManagedAddRefAt(AType: TTypeDesc; const ABaseReg: string);
    { Retain every managed element of a static array whose inline storage
      starts at the address in ABaseReg — the retain-side mirror of
      EmitStaticArrayReleaseElems. }
    procedure EmitStaticArrayAddRefElems(AType: TStaticArrayTypeDesc;
                                         const ABaseReg: string);

    { The storage width in bytes of one element of a const array whose
      element type is named AElemType, and whether it is a float (then 4 is
      Single, 8 is Double).  The name resolves through the symbol table, so
      every spelling of a type -- a builtin alias such as Int16 or QWord, or a
      user alias -- gets its real width; builtin names map directly when
      there is no table.  Unknown names default to 4 (an Integer). }
    function  ConstElemSize(ADecl: TConstDecl; out AIsFloat: Boolean): Int;

    { ---- ARC walk primitives (abstract per-CPU leaves) ---- }

    { The callee-saved scratch register a nested-record recursion walks with
      (x86-64: '%r14'). }
    function  ArcNestedBaseReg: string; virtual; abstract;
    { Save the nested-base scratch register and derive ABaseReg+AOffset into
      it (the recursion base must survive the recursive walk's calls). }
    procedure ArcPushNestedBase(AOffset: Int;
                                const ABaseReg: string); virtual; abstract;
    { Restore the nested-base scratch register. }
    procedure ArcPopNestedBase; virtual; abstract;
    { Drop the weak reference in the slot at ABaseReg+AOffset: zeroing the
      slot (_WeakClear with the SLOT ADDRESS) when AZero is set, else leaving
      its word for the copy that overwrites it (_WeakRelease). }
    procedure EmitWeakReleaseAt(AOffset: Int; const ABaseReg: string;
                                AZero: Boolean); virtual; abstract;
    { Add a reference for the weak slot at ABaseReg+AOffset, whose word was
      copied with the record around it (_WeakAddRef). }
    procedure EmitWeakRetainAt(AOffset: Int;
                               const ABaseReg: string); virtual; abstract;
    { Load the managed pointer at ABaseReg+AOffset, call the release helper
      AType selects (_StringRelease/_DynArrayRelease/_ClassRelease), and
      zero the slot when AZero is set. }
    procedure EmitReleaseSlotAt(AType: TTypeDesc; AOffset: Int;
                                const ABaseReg: string;
                                AZero: Boolean); virtual; abstract;
    { Load the managed pointer at ABaseReg+AOffset and call the retain helper
      AType selects (_StringAddRef/_DynArrayAddRef/_ClassAddRef). }
    procedure EmitRetainSlotAt(AType: TTypeDesc; AOffset: Int;
                               const ABaseReg: string); virtual; abstract;
    { Begin a static-array element walk: save two callee-saved scratch
      registers and anchor the array base (x86-64: %r15 base, %r14 element). }
    procedure ArcEnterArrayWalk(const ABaseReg: string); virtual; abstract;
    { Derive the element address at AByteOffset from the anchored array base
      into the element scratch register. }
    procedure ArcArrayElemAddr(AByteOffset: Int); virtual; abstract;
    { The element scratch register ArcArrayElemAddr targets. }
    function  ArcArrayElemReg: string; virtual; abstract;
    { End the static-array element walk (restore the scratch registers). }
    procedure ArcLeaveArrayWalk; virtual; abstract;
    { Hold the address in ABaseReg under an indirect AGG range while the
      aggregate of type AType there is released (-1: no tables here). }
    function  UnwAggBaseOpen(AType: TTypeDesc;
                             const ABaseReg: string): Int; virtual; abstract;
    procedure UnwAggBaseClose(AHandle: Int); virtual; abstract;
    function  AggReleaseBegin(AType: TTypeDesc; const ABaseReg: string;
                              AZero: Boolean): Int;
    procedure AggReleaseEnd(ACover: Int);
    procedure WalkRecordReleases(ART: TRecordTypeDesc;
                                 const ABaseReg: string; AZero: Boolean);
    procedure WalkElemReleases(AType: TStaticArrayTypeDesc;
                               const ABaseReg: string; AZero: Boolean);

    { ---- target-specific program lowering (abstract) ---- }

    { Emit the program entry function ($main): label, frame setup, the
      _SetArgs runtime call, then lower the program body, then return 0. }
    procedure EmitProgram(AProg: TProgram); virtual; abstract;
    { Emit a dependency unit's bodies + data (no $main) into the shared buffer
      for the whole-program multi-unit model. }
    procedure EmitUnit(AUnit: TUnit); virtual; abstract;
    { Emit accumulated data (.data/.bss/.rodata) after all units have been
      processed.  Called once from GenerateUnit or GetOutput — never from
      EmitUnit itself, because in unit-mode the driver appends dep units
      first and the data section must materialise only once at the end. }
    procedure FinalizeEmit; virtual;
    { The whole text, with what the target's linker needs around it. }
    function OutputText: string; virtual;
    { The directive that opens the .blaise.imports metadata section in this
      ISA's assembly dialect. }
    function ImportsSectionDirective: string; virtual; abstract;
    { The symbol under which an external routine is referenced in this
      backend's objects. }
    function ImportSymbol(ADecl: TMethodDecl): string; virtual; abstract;
  public
    constructor Create(const ATarget: TTargetDesc); virtual;
    destructor Destroy; override;

    { Multi-unit (whole-program) codegen: AppendUnit per dependency, then
      AppendProgram — neither clears the buffer, so units + program accumulate
      into one assembly text retrieved via GetOutput. }
    procedure AppendUnit(AUnit: TUnit);
    procedure AppendProgram(AProg: TProgram);
    { Separate-compilation init-call registration: record a dep unit whose body
      is compiled elsewhere so $main still calls its <Unit>_init.  Concrete
      backends that maintain an init-call list override this; the default is a
      no-op. }
    procedure NoteDepInitUnit(const AUnitName: string;
      AHasInit: Boolean); virtual;
    { Teardown twin of NoteDepInitUnit: register a dep unit whose
      <Unit>.0fini (user finalization + managed-global release) is compiled
      elsewhere so $main calls it at main_exit, in reverse init order.
      Concrete backends that maintain a fini-call list override this; the
      default is a no-op (the arm64 backend does not emit per-unit fini
      yet). }
    procedure NoteDepFiniUnit(const AUnitName: string;
      AHasFini: Boolean); virtual;
    function  GetOutput: string;

    procedure SetSymbolTable(ASymTable: TSymbolTable);
    procedure SetSeparateCompile(AEnabled: Boolean);
    { OPDF debug-facts sink — concrete backends that support exact debug
      info override this; the default ignores the facts object. }
    procedure SetDebugFacts(AFacts: TDbgFacts); virtual;
    procedure SetDebugMode(AEnabled: Boolean);

    { Lower a whole program to assembly text and return it. }
    function GenerateProgram(AProg: TProgram): string;
    { Lower a single unit (in isolation) to assembly text and return it. }
    function GenerateUnit(AUnit: TUnit): string;

    property Target: TTargetDesc read FTarget;
  end;

  TNativeBackendClass = class of TNativeBackend;

{ The unwind table's code for a slot kind (uUnwindFacts.UNW_*). }
function UnwKindCode(AKind: TUnwSlotKind): Int;
{ How a routine's own managed Result is released when an exception unwinds
  the routine before it returns (the epilogue hands it to the caller
  instead): False when the type owns nothing -- an 'of object' method
  pointer holds its receiver unretained. }
function UnwResultKind(AType: TTypeDesc; out AKind: TUnwSlotKind): Boolean;
{ The unwind kind of a deferred release by its RTL routine (0: none the
  tables describe). }
function UnwReleaseSymKind(const ASym: string): Int;

implementation

function UnwResultKind(AType: TTypeDesc; out AKind: TUnwSlotKind): Boolean;
begin
  Result := True;
  AKind := uskStr;
  if AType = nil then Exit(False);
  if AType.IsString() then AKind := uskStr
  else if AType.Kind = tyClass then AKind := uskClass
  else if AType.Kind = tyDynArray then AKind := uskDyn
  else if AType.Kind = tyInterface then AKind := uskIntf
  else if ArcTypeIsRefClosure(AType) then AKind := uskRefEnv
  else if (AType.Kind in [tyRecord, tyStaticArray]) and
          ArcTypeHasManagedContent(AType) then AKind := uskAgg
  else
    Result := False;
end;

function UnwReleaseSymKind(const ASym: string): Int;
begin
  if ASym = '_ClassRelease' then Result := UNW_CLASS
  else if ASym = '_DynArrayRelease' then Result := UNW_DYN
  else if ASym = '_StringRelease' then Result := UNW_STR
  else Result := 0;
end;

function UnwKindCode(AKind: TUnwSlotKind): Int;
begin
  case AKind of
    uskStr: Result := UNW_STR;
    uskClass: Result := UNW_CLASS;
    uskIntf: Result := UNW_INTF;
    uskDyn: Result := UNW_DYN;
    uskRefEnv: Result := UNW_REFENV;
    uskWeak: Result := UNW_WEAK;
    uskAgg: Result := UNW_AGG;
  end;
end;

constructor TUnwSlot.Create(const AName: string; AKind: TUnwSlotKind);
begin
  inherited Create();
  Name := AName;
  Kind := AKind;
end;

procedure TNativeBackend.SetDebugFacts(AFacts: TDbgFacts);
begin
  { Default: backend does not collect debug facts. }
end;

function TNativeBackend.OutputText: string;
begin
  Result := FAsm.ToString();
end;

procedure TNativeBackend.FinalizeEmit;
begin
end;

constructor TNativeBackend.Create(const ATarget: TTargetDesc);
begin
  inherited Create();
  FTarget   := ATarget;
  FSymTable := nil;
  FAsm      := TStringBuilder.Create();
  FEmittedGenericFuncs := TStringList.Create();
  FEmittedGenericFuncs.CaseSensitive := True;
  FEmittedGenericTypes := TStringList.Create();
  FEmittedGenericTypes.CaseSensitive := True;
  FImportPairs := TStringList.Create();
  FImportPairs.CaseSensitive := True;
end;

destructor TNativeBackend.Destroy;
begin
  FImportPairs.Free();
  FAsm.Free();
  FEmittedGenericFuncs.Free();
  FEmittedGenericTypes.Free();
  inherited Destroy();
end;

{ True the first time ADecl's instance is emitted into this buffer. }
function TNativeBackend.ClaimGenericFuncEmit(ADecl: TMethodDecl): Boolean;
begin
  Result := FEmittedGenericFuncs.IndexOf(ADecl.Name) < 0;
  if Result then
    FEmittedGenericFuncs.Add(ADecl.Name);
end;

{ True the first time the generic instance AInstName (a class or record
  instance's type name, a method instance's Owner.Name<Args>) is emitted
  into this buffer. }
{ True when ART itself lists AIntf, or an interface descending from it, in
  its implements clause. }
function DeclaresIntf(ART: TRecordTypeDesc; AIntf: TInterfaceTypeDesc): Boolean;
var
  J: Int;
  Walk: TInterfaceTypeDesc;
begin
  Result := False;
  for J := 0 to ART.ImplementsCount() - 1 do
  begin
    Walk := ART.ImplementsIntfAt(J);
    while Walk <> nil do
    begin
      if Walk = AIntf then
        Exit(True);
      Walk := Walk.Parent;
    end;
  end;
end;

function TNativeBackend.ResolveItabEntry(AClassRT: TRecordTypeDesc;
  AIntf: TInterfaceTypeDesc; AIndex: Int; out AVSlot: Int;
  out ASym: string; out ARetType: TTypeDesc): Boolean;
var
  Scope, Walk: TRecordTypeDesc;
  E: TVTableEntry;
  Impl: string;
  I: Int;
begin
  Result := False;
  AVSlot := -1;
  ASym := '';
  ARetType := nil;
  if AClassRT = nil then Exit;
  Scope := AClassRT;
  while (Scope <> nil) and not DeclaresIntf(Scope, AIntf) do
    Scope := Scope.Parent;
  if Scope = nil then
    Scope := AClassRT;
  Walk := Scope;
  ASym := Scope.IntfMethodSym(AIntf, AIndex);
  { not bound: the nearest method of that name }
  if ASym = '' then
    while Walk <> nil do
    begin
      ASym := Walk.FindMethodSym(AIntf.MethodName(AIndex));
      if ASym <> '' then
        Break;
      Walk := Walk.Parent;
    end;
  if ASym = '' then Exit;
  Result := True;
  { Virtual when a slot of the declarer's vtable holds that very method --
    the slot it introduced or overrides.  Newest first: a reintroduced
    method's slot comes after the one it hides. }
  for I := Walk.VTableCount() - 1 downto 0 do
  begin
    E := Walk.VTableEntryAt(I);
    Impl := E.ImplName;
    if (Impl <> '') and (StrAt(Impl, 0) = 36) then   { 36 = '$' }
      Impl := StrCopyTail(Impl, 1);
    if SameText(Impl, ASym) then
    begin
      AVSlot := I;
      ARetType := E.RetType;
      Exit;
    end;
  end;
end;

function TNativeBackend.ClaimGenericTypeEmit(const AInstName: string): Boolean;
begin
  Result := FEmittedGenericTypes.IndexOf(AInstName) < 0;
  if Result then
    FEmittedGenericTypes.Add(AInstName);
end;

function TNativeBackend.ClaimGenericInstances(AList: TObjectList): TObjectList;
var
  I: Int;
  Item: TObject;
  Key: string;
begin
  Result := TObjectList.Create(False);
  if AList = nil then Exit;
  for I := 0 to AList.Count - 1 do
  begin
    Item := AList.Items[I];
    if Item is TGenericInstance then
      Key := TGenericInstance(Item).TypeName
    else if Item is TGenericRecordInstance then
      Key := TGenericRecordInstance(Item).TypeName
    else if Item is TGenericMethodInstance then
      Key := TGenericMethodInstance(Item).OwnerType + '.' +
             TGenericMethodInstance(Item).InstName
    else
      Key := '';
    if (Key = '') or Self.ClaimGenericTypeEmit(Key) then
      Result.Add(Item);
  end;
end;

procedure TNativeBackend.SetSymbolTable(ASymTable: TSymbolTable);
begin
  FSymTable := ASymTable;
end;

procedure TNativeBackend.SetSeparateCompile(AEnabled: Boolean);
begin
  FSeparateCompile := AEnabled;
end;

procedure TNativeBackend.SetDebugMode(AEnabled: Boolean);
begin
  FDebugMode := AEnabled;
end;

procedure TNativeBackend.Emit(const ALine: string);
begin
  FAsm.AppendLine(ALine);
  if (FUnwObserve <> nil) and FUnwObserve.HasOpenRanges() then
    FUnwObserve.NoteLine(ALine);
end;

procedure TNativeBackend.EmitBlank;
begin
  FAsm.AppendLine();
end;

function TNativeBackend.AsmMark: Int;
begin
  Result := FAsm.Length;
end;

procedure TNativeBackend.AsmRollback(AMark: Int);
begin
  FAsm.Truncate(AMark);
end;

function TNativeBackend.AsmContainsFrom(AMark: Int;
  const ANeedle: string): Boolean;
begin
  Result := FAsm.ContainsFrom(AMark, ANeedle);
end;

function TNativeBackend.AsmCountFrom(AMark: Int;
  const ANeedle: string): Int;
begin
  Result := FAsm.CountFrom(AMark, ANeedle);
end;

procedure TNativeBackend.TvArmBegin(var ASavedNodes: TStringList;
  var ASavedPos: Int);
begin
  ASavedNodes := FTvArmNodes;
  ASavedPos := FTvArmPos;
  FTvArmNodes := TStringList.Create();
  FTvArmPos := -1;
end;

procedure TNativeBackend.TvArmMark;
begin
  FTvArmPos := FAsm.Length;
end;

procedure TNativeBackend.NoteTvArm(const ANode: string);
begin
  if (FTvArmNodes <> nil) and (FTvArmNodes.IndexOf(ANode) < 0) then
    FTvArmNodes.Add(ANode);
end;

procedure TNativeBackend.TvArmEnd(ASavedNodes: TStringList; ASavedPos: Int);
var
  I: Int;
  S, Calls: string;
begin
  if (FTvArmNodes.Count > 0) and (FTvArmPos >= 0) then
  begin
    Calls := '';
    for I := 0 to FTvArmNodes.Count - 1 do
      Calls := Calls + TvArmCallText(FTvArmNodes.Strings[I]);
    S := FAsm.ToString();
    FAsm.Truncate(FTvArmPos);
    FAsm.Append(Calls);
    FAsm.Append(Copy(S, FTvArmPos, Length(S) - FTvArmPos));
  end;
  FTvArmNodes.Free();
  FTvArmNodes := ASavedNodes;
  FTvArmPos := ASavedPos;
end;

{ The record-return ABI classifier and its leaf predicates now live as shared
  free functions in blaise.codegen (byte-identical to the QBE backend's former
  twin).  These methods delegate so existing Self.X call sites are unchanged. }
function TNativeBackend.IsRecordManagedClean(ARec: TRecordTypeDesc): Boolean;
begin
  Result := RecretManagedClean(ARec);
end;

function TNativeBackend.IsRecordAllIntegerLeaves(ARec: TRecordTypeDesc): Boolean;
begin
  Result := RecretAllIntegerLeaves(ARec);
end;

function TNativeBackend.IsRecordAllFloatLeaves(ARec: TRecordTypeDesc): Boolean;
begin
  Result := RecretAllFloatLeaves(ARec);
end;

function TNativeBackend.IsRecordAllIntOrFloatLeaves(ARec: TRecordTypeDesc): Boolean;
begin
  Result := RecretAllIntOrFloatLeaves(ARec);
end;

function TNativeBackend.EightbyteIsSSE(ARec: TRecordTypeDesc;
  AStartByte: Int): Boolean;
begin
  Result := RecretEightbyteIsSSE(ARec, AStartByte);
end;

function TNativeBackend.ClassifyRecordReturn(ARec: TRecordTypeDesc): TRecReturnClass;
begin
  Result := RecretClassify(ARec);
end;

{ ---- ARC field-kind walk (Template Method bodies) ----

  The walk order and field-kind decisions here must stay byte-identical in
  effect to the historical x86-64 walk: any change to which fields are
  touched, or in which order, changes emitted release/retain sequences on
  every backend at once. }

function ArcFieldIsManagedScalar(AType: TTypeDesc): Boolean;
begin
  Result := AType.IsString() or (AType.Kind = tyClass)
    or (AType.Kind = tyDynArray) or (AType.Kind = tyInterface);
end;

{ What releasing the managed content of AType takes: ACount values, at least
  one of which can run a destructor (ARaises). }
procedure CountReleases(AType: TTypeDesc; var ACount: Int; var ARaises: Boolean);
var
  I, Before: Int;
  F: TFieldInfo;
begin
  if AType = nil then Exit;
  if AType.Kind = tyRecord then
  begin
    for I := 0 to TRecordTypeDesc(AType).Fields.Count - 1 do
    begin
      F := TFieldInfo(TRecordTypeDesc(AType).Fields.Items[I]);
      if not (F.IsUnretained or F.IsWeak) then
        CountReleases(F.TypeDesc, ACount, ARaises)
      else if F.IsWeak then
        ACount := ACount + 1;
    end;
  end
  else if AType.Kind = tyStaticArray then
  begin
    Before := ACount;
    CountReleases(TStaticArrayTypeDesc(AType).ElementType, ACount, ARaises);
    if TStaticArrayTypeDesc(AType).HighBound >
       TStaticArrayTypeDesc(AType).LowBound then
      ACount := ACount + (ACount - Before);
  end
  else if ArcTypeIsRefClosure(AType) or ArcFieldIsManagedScalar(AType) then
  begin
    ACount := ACount + 1;
    if not AType.IsString() then
      ARaises := True;
  end;
end;

{ A destructor that raises in the middle of an aggregate's release leaves the
  rest of it to the unwinder: the outermost walk holds the aggregate's
  address under an AGG range, whose hook releases what is not yet nil.  Not
  where the storage is covered already (an epilogue's slots, an instance's
  fields: FAggCovered), nor where nothing would be left. }
function TNativeBackend.AggReleaseBegin(AType: TTypeDesc;
  const ABaseReg: string; AZero: Boolean): Int;
var
  N: Int;
  Raises: Boolean;
begin
  Result := -1;
  FAggCovered := FAggCovered + 1;
  if (FAggCovered > 1) or not AZero then Exit;
  N := 0;
  Raises := False;
  CountReleases(AType, N, Raises);
  if Raises and (N > 1) then
    Result := Self.UnwAggBaseOpen(AType, ABaseReg);
end;

procedure TNativeBackend.AggReleaseEnd(ACover: Int);
begin
  FAggCovered := FAggCovered - 1;
  if ACover >= 0 then
    Self.UnwAggBaseClose(ACover);
end;

procedure TNativeBackend.EmitRecordFieldReleases(ART: TRecordTypeDesc;
  const ABaseReg: string; AZero: Boolean);
var
  Cover: Int;
begin
  Cover := Self.AggReleaseBegin(ART, ABaseReg, AZero);
  Self.WalkRecordReleases(ART, ABaseReg, AZero);
  Self.AggReleaseEnd(Cover);
end;

procedure TNativeBackend.WalkRecordReleases(ART: TRecordTypeDesc;
  const ABaseReg: string; AZero: Boolean);
var
  I: Int;
  F: TFieldInfo;
begin
  if ART = nil then Exit;
  for I := 0 to ART.Fields.Count - 1 do
  begin
    F := TFieldInfo(ART.Fields.Items[I]);
    if F.TypeDesc = nil then Continue;
    { Nested record field: recurse into its managed sub-fields.  ABaseReg
      must stay pointed at the parent record (each iteration derives field
      addresses from it), so the recursion walks with its own callee-saved
      scratch register. }
    if F.TypeDesc.Kind = tyRecord then
    begin
      Self.ArcPushNestedBase(F.Offset, ABaseReg);
      Self.EmitRecordFieldReleases(TRecordTypeDesc(F.TypeDesc),
        Self.ArcNestedBaseReg(), AZero);
      Self.ArcPopNestedBase();
      Continue;
    end;
    { 'reference to' closure field: the Env half at +8 is a strong ARC
      reference; the Code half at +0 is a bare pointer.  EmitReleaseSlotAt
      selects _ClassRelease for a non-string/non-dynarray type, which is the
      right helper for the env (BUG-20260922-record-closure-field-not-managed). }
    if ArcTypeIsRefClosure(F.TypeDesc) then
    begin
      Self.EmitReleaseSlotAt(F.TypeDesc, F.Offset + 8, ABaseReg, AZero);
      Continue;
    end;
    { Static-array-of-managed field (BUG-017): release each element via the
      array walk.  Kept symmetric with EmitRecordFieldRetains and the copy
      paths, which retain the elements — release-only or retain-only here
      over/under-releases on every record copy / by-value param pass. }
    if F.TypeDesc.Kind = tyStaticArray then
    begin
      if ArcTypeHasManagedContent(F.TypeDesc) then
      begin
        Self.ArcPushNestedBase(F.Offset, ABaseReg);
        Self.EmitStaticArrayReleaseElems(TStaticArrayTypeDesc(F.TypeDesc),
          Self.ArcNestedBaseReg(), AZero);
        Self.ArcPopNestedBase();
      end;
      Continue;
    end;
    if not ArcFieldIsManagedScalar(F.TypeDesc) then
      Continue;
    if F.IsUnretained then
      Continue;
    if F.IsWeak then
    begin
      Self.EmitWeakReleaseAt(F.Offset, ABaseReg, AZero);
      Continue;
    end;
    { AZero: normally the released slot is zeroed (dtor, teardown, sret pre-
      release — a live nil is required).  On a record COPY path the dest is
      immediately memcpy-overwritten, so zeroing is redundant AND breaks a
      self-copy (R := R): with src==dest the zero clobbers the shared field
      before memcpy reads it, losing the value and orphaning the +1 retain.
      Copy sites pass AZero=False (BUG-20260720-managed-record-self-assign). }
    Self.EmitReleaseSlotAt(F.TypeDesc, F.Offset, ABaseReg, AZero);
  end;
end;

procedure TNativeBackend.EmitManagedReleaseAt(AType: TTypeDesc;
  const ABaseReg: string; AZero: Boolean);
begin
  if AType = nil then Exit;
  if AType.Kind = tyRecord then
  begin
    { thread AZero: a static-array-OF-record element reached on a record-copy
      path must not zero its managed fields either (BUG-20260720-managed-record-
      self-assign — the array-of-record field shape). }
    Self.EmitRecordFieldReleases(TRecordTypeDesc(AType), ABaseReg, AZero);
    Exit;
  end;
  if AType.Kind = tyStaticArray then
  begin
    Self.EmitStaticArrayReleaseElems(TStaticArrayTypeDesc(AType), ABaseReg,
      AZero);
    Exit;
  end;
  { A bare 'reference to' closure (e.g. a static-array ELEMENT of closure
    type): release the Env half at +8
    (BUG-20260922-record-closure-field-not-managed). }
  if ArcTypeIsRefClosure(AType) then
  begin
    Self.EmitReleaseSlotAt(AType, 8, ABaseReg, AZero);
    Exit;
  end;
  if not ArcFieldIsManagedScalar(AType) then
    Exit;
  Self.EmitReleaseSlotAt(AType, 0, ABaseReg, AZero);
end;

procedure TNativeBackend.EmitStaticArrayReleaseElems(
  AType: TStaticArrayTypeDesc; const ABaseReg: string; AZero: Boolean);
var
  Cover: Int;
begin
  Cover := Self.AggReleaseBegin(AType, ABaseReg, AZero);
  Self.WalkElemReleases(AType, ABaseReg, AZero);
  Self.AggReleaseEnd(Cover);
end;

procedure TNativeBackend.WalkElemReleases(
  AType: TStaticArrayTypeDesc; const ABaseReg: string; AZero: Boolean);
var
  I, ElemSize: Int;
begin
  if (AType = nil) or (AType.ElementType = nil) then Exit;
  ElemSize := AType.ElementType.RawSize();
  Self.ArcEnterArrayWalk(ABaseReg);
  for I := 0 to AType.HighBound - AType.LowBound do
  begin
    Self.ArcArrayElemAddr(I * ElemSize);
    Self.EmitManagedReleaseAt(AType.ElementType, Self.ArcArrayElemReg(),
      AZero);
  end;
  Self.ArcLeaveArrayWalk();
end;

procedure TNativeBackend.EmitRecordFieldRetains(ART: TRecordTypeDesc;
  const ABaseReg: string);
var
  I: Int;
  F: TFieldInfo;
begin
  if ART = nil then Exit;
  for I := 0 to ART.Fields.Count - 1 do
  begin
    F := TFieldInfo(ART.Fields.Items[I]);
    if F.TypeDesc = nil then Continue;
    if F.TypeDesc.Kind = tyRecord then
    begin
      Self.ArcPushNestedBase(F.Offset, ABaseReg);
      Self.EmitRecordFieldRetains(TRecordTypeDesc(F.TypeDesc),
        Self.ArcNestedBaseReg());
      Self.ArcPopNestedBase();
      Continue;
    end;
    { 'reference to' closure field: retain the Env half at +8 — the
      retain-side mirror of the release arm in EmitRecordFieldReleases
      (BUG-20260922-record-closure-field-not-managed). }
    if ArcTypeIsRefClosure(F.TypeDesc) then
    begin
      Self.EmitRetainSlotAt(F.TypeDesc, F.Offset + 8, ABaseReg);
      Continue;
    end;
    { Static-array-of-managed field (BUG-017): retain each element — the
      retain-side mirror of the release arm in EmitRecordFieldReleases. }
    if F.TypeDesc.Kind = tyStaticArray then
    begin
      if ArcTypeHasManagedContent(F.TypeDesc) then
      begin
        Self.ArcPushNestedBase(F.Offset, ABaseReg);
        Self.EmitStaticArrayAddRefElems(TStaticArrayTypeDesc(F.TypeDesc),
          Self.ArcNestedBaseReg());
        Self.ArcPopNestedBase();
      end;
      Continue;
    end;
    if not ArcFieldIsManagedScalar(F.TypeDesc) then
      Continue;
    if F.IsUnretained then
      Continue;
    { The slot's word is a counted reference to a weak box (runtime.weak),
      which the copy shares. }
    if F.IsWeak then
    begin
      Self.EmitWeakRetainAt(F.Offset, ABaseReg);
      Continue;
    end;
    Self.EmitRetainSlotAt(F.TypeDesc, F.Offset, ABaseReg);
  end;
end;

procedure TNativeBackend.EmitManagedAddRefAt(AType: TTypeDesc;
  const ABaseReg: string);
begin
  if AType = nil then Exit;
  if AType.Kind = tyRecord then
  begin
    Self.EmitRecordFieldRetains(TRecordTypeDesc(AType), ABaseReg);
    Exit;
  end;
  if AType.Kind = tyStaticArray then
  begin
    Self.EmitStaticArrayAddRefElems(TStaticArrayTypeDesc(AType), ABaseReg);
    Exit;
  end;
  { A bare 'reference to' closure: retain the Env half at +8 — the mirror of
    the release arm above (BUG-20260922-record-closure-field-not-managed). }
  if ArcTypeIsRefClosure(AType) then
  begin
    Self.EmitRetainSlotAt(AType, 8, ABaseReg);
    Exit;
  end;
  if not ArcFieldIsManagedScalar(AType) then
    Exit;
  Self.EmitRetainSlotAt(AType, 0, ABaseReg);
end;

procedure TNativeBackend.EmitStaticArrayAddRefElems(
  AType: TStaticArrayTypeDesc; const ABaseReg: string);
var
  I, ElemSize: Int;
begin
  if (AType = nil) or (AType.ElementType = nil) then Exit;
  ElemSize := AType.ElementType.RawSize();
  Self.ArcEnterArrayWalk(ABaseReg);
  for I := 0 to AType.HighBound - AType.LowBound do
  begin
    Self.ArcArrayElemAddr(I * ElemSize);
    Self.EmitManagedAddRefAt(AType.ElementType, Self.ArcArrayElemReg());
  end;
  Self.ArcLeaveArrayWalk();
end;

function TNativeBackend.ConstElemSize(ADecl: TConstDecl;
  out AIsFloat: Boolean): Int;
var
  ElemType: string;
  TD: TTypeDesc;
begin
  AIsFloat := False;
  ElemType := ADecl.ArrayElemType;
  { another unit's type may have its name }
  TD := ADecl.ArrayElemDesc;
  if (TD = nil) and (FSymTable <> nil) then
    TD := FSymTable.FindType(ElemType);
  if TD <> nil then
  begin
    if TD.Kind = tyDouble then
    begin
      AIsFloat := True;
      Exit(8);
    end;
    if TD.Kind = tySingle then
    begin
      AIsFloat := True;
      Exit(4);
    end;
    Result := TD.RawSize();
    if (Result = 1) or (Result = 2) or (Result = 4) or (Result = 8) then
      Exit;
    Exit(4);
  end;
  { No table (some callers build a codegen without one): the builtin
    spellings. }
  if SameText(ElemType, 'Double') or SameText(ElemType, 'Float') or
     SameText(ElemType, 'Float64') then
  begin
    AIsFloat := True;
    Exit(8);
  end;
  if SameText(ElemType, 'Single') or SameText(ElemType, 'Float32') then
  begin
    AIsFloat := True;
    Exit(4);
  end;
  if SameText(ElemType, 'Boolean') or SameText(ElemType, 'Byte') or
     SameText(ElemType, 'UInt8') or SameText(ElemType, 'Int8') or
     SameText(ElemType, 'ShortInt') or SameText(ElemType, 'AnsiChar') then
    Exit(1);
  if SameText(ElemType, 'SmallInt') or SameText(ElemType, 'Int16') or
     SameText(ElemType, 'Word') or SameText(ElemType, 'UInt16') then
    Exit(2);
  if SameText(ElemType, 'Int64') or SameText(ElemType, 'UInt64') or
     SameText(ElemType, 'QWord') or SameText(ElemType, 'PtrUInt') or
     SameText(ElemType, 'Int') or SameText(ElemType, 'UInt') or
     SameText(ElemType, 'Pointer') then
    Exit(8);
  Result := 4;
end;

procedure TNativeBackend.NoteImports(ADecls: TObjectList);
var
  I: Int;
  D: TMethodDecl;
  Pair: string;
begin
  if ADecls = nil then Exit;
  for I := 0 to ADecls.Count - 1 do
  begin
    D := TMethodDecl(ADecls.Items[I]);
    if (not D.IsExternal) or (D.ExternalLib = '') then Continue;
    Pair := Self.ImportSymbol(D) + #9 + D.ExternalLib;
    if FImportPairs.IndexOf(Pair) < 0 then
      FImportPairs.Add(Pair);
  end;
end;

procedure TNativeBackend.NoteCEntry(const ASym: string);
var
  Pair: string;
begin
  Pair := ASym + #9;
  if FImportPairs.IndexOf(Pair) < 0 then
    FImportPairs.Add(Pair);
end;

{ A string as a gas .ascii operand body: backslash and quote escaped. }
function AsciiOperand(const AText: string): string;
var
  I, C: Int;
begin
  Result := '';
  for I := 0 to Length(AText) - 1 do
  begin
    C := StrAt(AText, I);
    if (C = Ord('\')) or (C = Ord('"')) then
      Result := Result + '\';
    Result := Result + Chr(C);
  end;
end;

procedure TNativeBackend.EmitImportsSection;
var
  I, Tab: Int;
  Pair: string;
begin
  if FImportPairs.Count = 0 then Exit;
  { sorted: the section bytes must not depend on declaration order }
  FImportPairs.Sort();
  Self.Emit(Self.ImportsSectionDirective());
  for I := 0 to FImportPairs.Count - 1 do
  begin
    Pair := FImportPairs.Strings[I];
    Tab := Pos(#9, Pair);
    Self.Emit(#9'.ascii "' + AsciiOperand(Copy(Pair, 0, Tab)) + '"');
    Self.Emit(#9'.byte 0');
    Self.Emit(#9'.ascii "' +
      AsciiOperand(Copy(Pair, Tab + 1, Length(Pair) - Tab - 1)) + '"');
    Self.Emit(#9'.byte 0');
  end;
  FImportPairs.Clear();
end;

function TNativeBackend.GenerateProgram(AProg: TProgram): string;
begin
  FAsm.Clear();
  FEmittedGenericTypes.Clear();   { a claim is per buffer }
  Self.EmitProgram(AProg);
  Self.NoteImports(AProg.Block.ProcDecls);
  Self.EmitImportsSection();
  Result := Self.OutputText();
end;

function TNativeBackend.GenerateUnit(AUnit: TUnit): string;
begin
  FAsm.Clear();
  FEmittedGenericTypes.Clear();
  FSeparateCompile := True;
  Self.EmitUnit(AUnit);
  Self.FinalizeEmit();
  Self.NoteImports(AUnit.IntfBlock.ProcDecls);
  Self.NoteImports(AUnit.ImplBlock.ProcDecls);
  Self.EmitImportsSection();
  Result := Self.OutputText();
end;

procedure TNativeBackend.AppendUnit(AUnit: TUnit);
begin
  { No clear — units and the program accumulate into one buffer. }
  Self.EmitUnit(AUnit);
  Self.NoteImports(AUnit.IntfBlock.ProcDecls);
  Self.NoteImports(AUnit.ImplBlock.ProcDecls);
end;

procedure TNativeBackend.AppendProgram(AProg: TProgram);
begin
  { No clear — emit the program after the already-appended units. }
  Self.EmitProgram(AProg);
  Self.NoteImports(AProg.Block.ProcDecls);
end;

procedure TNativeBackend.NoteDepInitUnit(const AUnitName: string;
  AHasInit: Boolean);
begin
  { Default: no init-call list to maintain.  The x86_64 backend overrides. }
end;

procedure TNativeBackend.NoteDepFiniUnit(const AUnitName: string;
  AHasFini: Boolean);
begin
  { Default: no fini-call list to maintain.  The x86_64 backend overrides. }
end;

function TNativeBackend.GetOutput: string;
begin
  if FSeparateCompile and (not FFinalized) then
    Self.FinalizeEmit();
  { last, so no later text depends on the section it leaves current }
  Self.EmitImportsSection();
  Result := Self.OutputText();
end;

end.
