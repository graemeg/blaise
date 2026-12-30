{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Andrew Haines
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ uSemanticImport — registers a previously-exported TUnitInterface into
  a TSymbolTable, mirroring the interface-section side-effects of
  uSemantic.AnalyseUnitForExport without re-running semantic on the
  source unit.

  Pipeline position:
    uSemantic.AnalyseUnitForExport(DepUnit, FTable)   ← legacy path
    uSemanticImport.ImportUnitInterface(Iface, FTable) ← new path

  Both end with the same TSymbolTable state for downstream consumers
  (semantic of the main unit, then codegen).

  Scope of this commit (6c-A):
    * Constants — IntVal/StrVal already evaluated, just register.
    * Variables — interface-section global vars (IsGlobal=True).
    * Enumeration types — and their members as skConstant.
    * Set types over enum bases.
    * Type aliases (simple name → existing type).
    * Free routines — skFunction/skProcedure with resolved params/return.

  Out of scope (deferred to 6c-B/C):
    * Class & record types — vtable, parent, fields, interface impls.
    * Procedural types.
    * Generics.
    * Inline-body wiring (codegen still walks bodies). }

unit uSemanticImport;

interface

uses
  Classes, Contnrs, SysUtils, uAST, uSymbolTable, uUnitInterface,
  uSemantic, uStrCompat;

type
  EImportError = class(Exception);

{ Enters a generic (an entry of TUnitInterface.GenericNames) of unit AUnit, of
  which the program links the object, and raises EImportError when another
  unit declares one of the same name (ADR-0126). }
procedure LinkUnitGeneric(const AKey, AUnit: string; ATable: TSymbolTable);

{ Register everything in AIface into ATable.  ATable must already have
  the dependencies of AIface (the units in AIface.UsedUnits) imported,
  so cross-unit type references can be resolved by simple name lookup
  against ATable.  Builtin types must also be present (RegisterBuiltins).

  When ASemantic is non-nil, free routines are *also* pushed into
  the analyser's FProcIndex via RegisterImportedRoutine — needed
  because AnalyseFuncCall looks up callees in that index rather
  than going through the symbol table.  The synthesised
  TMethodDecls are owned by ATable.OwnImportedDecl so the symbol
  table's lifetime covers them. }
procedure ImportUnitInterface(AIface: TUnitInterface;
                              ATable: TSymbolTable;
                              ASemantic: TSemanticAnalyser = nil);

implementation

type
  { What the names in a cached unit's interface mean: its own declarations
    come first (TSymbolTable.Lookup), then those of the units it uses, the last
    first, whatever other unit's declaration holds the name's place in the
    table. }
  TImportUses = class(TUsesChainProvider)
    [Unretained] FAnalyser: TSemanticAnalyser;
    [Unretained] FTable: TSymbolTable;
    [Unretained] FIface: TUnitInterface;
    FInImpl: Boolean;    { its implementation section, with the uses of both }
    function FindIn(AUnits: TStringList; const AName: string): TSymbol;
  public
    constructor Create(AIface: TUnitInterface; ATable: TSymbolTable;
      AAnalyser: TSemanticAnalyser);
    function LookupViaUsesChain(const AName: string): TSymbol; override;
    function FindUnitSymbol(const AUnit, AName: string): TSymbol; override;
  end;

var
  { set while a unit is imported }
  GImportUses: TImportUses;

  { Name of the type whose own members are currently being rebuilt from a
    cached interface, or '' outside that window.  Scopes the bare spelling
    of a nested type to its declaring type on the import path, exactly as
    uSemantic.FNestedTypeOwner does on the source path (GH #175 Stage 3).
    Import runs single-threaded, one entry at a time, and every setter
    restores the previous value in a finally. }
  GNestedTypeOwner: string;

constructor TImportUses.Create(AIface: TUnitInterface; ATable: TSymbolTable;
  AAnalyser: TSemanticAnalyser);
begin
  inherited Create();
  FIface := AIface;
  FTable := ATable;
  FAnalyser := AAnalyser;
end;

function TImportUses.FindIn(AUnits: TStringList; const AName: string): TSymbol;
var
  I: Int;
begin
  for I := AUnits.Count - 1 downto 0 do
  begin
    Result := FAnalyser.FindUnitSymbol(AUnits.Strings[I], AName);
    if (Result <> nil) and not Result.IsImplPrivate then
      Exit;
  end;
  Result := nil;
end;

function TImportUses.LookupViaUsesChain(const AName: string): TSymbol;
begin
  { the last unit to declare a name has its place }
  Result := FTable.GlobalScope().LookupLocal(AName);
  if (Result = nil) or (Result.OwningUnit = '') then
    Exit(nil);
  Result := nil;
  if FInImpl then
    Result := Self.FindIn(FIface.ImplUsedUnits, AName);
  if Result = nil then
    Result := Self.FindIn(FIface.UsedUnits, AName);
  if Result = nil then
    Result := FAnalyser.FindUnitSymbol('System', AName);
end;

function TImportUses.FindUnitSymbol(const AUnit, AName: string): TSymbol;
begin
  Result := FAnalyser.FindUnitSymbol(AUnit, AName);
end;

{ From here on the declaration AName of AIface is imported. }
procedure StartEntry(AIface: TUnitInterface; ATable: TSymbolTable;
  const AName: string);
begin
  ATable.DefineImplPrivate := AIface.ImplNames.IndexOf(AName) >= 0;
  if GImportUses <> nil then
    GImportUses.FInImpl := ATable.DefineImplPrivate;
end;

{ ----- Type-ref resolution -------------------------------------- }

{ Return the bare type name from a possibly unit-qualified name.  The
  unit qualifier may itself be dotted (e.g. 'blaise.codegen.ICodeGen'),
  so everything up to and including the LAST '.' is removed.  Names with
  no '.' are returned unchanged.  Uses StrAt (0-based) per house style. }
function StripUnitQualifier(const AName: string): string;
var
  I, LastDot: Int;
begin
  LastDot := -1;
  for I := 0 to Length(AName) - 1 do
    if StrAt(AName, I) = Ord('.') then
      LastDot := I;
  if LastDot < 0 then
    Result := AName
  else
    Result := StrCopyTail(AName, LastDot + 1);
end;

{ Resolve a TQualTypeRef to a TTypeDesc by name lookup.  After topo-
  order import, every referenced symbol is already in ATable. }
function ResolveTypeName(const ATypeName: string; ATable: TSymbolTable): TTypeDesc;
begin
  if ATypeName = '' then begin Result := nil; Exit; end;
  Result := ATable.FindType(ATypeName);
end;

{ The named type that TypeKeyName writes as AKey: 'TEn', or 'Unit.TEn', which
  the table knows by its last part.  nil when that is another unit's type. }
function FindKeyedType(const AKey: string; ATable: TSymbolTable): TTypeDesc;
var
  Dot: Int;
  Sym: TSymbol;
begin
  Result := nil;
  Dot := Length(AKey) - 1;
  while (Dot >= 0) and (StrAt(AKey, Dot) <> Ord('.')) do
    Dot := Dot - 1;
  Sym := ATable.Lookup(StrCopyTail(AKey, Dot + 1));
  if (Sym = nil) or (Sym.Kind <> skType) then Exit;
  if SameText(TypeKeyName(Sym.TypeDesc), AKey) then
    Result := Sym.TypeDesc;
end;

{ The symbol AName names in an imported interface: a type nested in the class
  or record whose members are being rebuilt before any other, and a unit's
  type before a nested one of a class named like the unit. }
function LookupImportName(const AName: string; ATable: TSymbolTable;
                          ASemantic: TSemanticAnalyser): TSymbol;
var
  Tail: string;
begin
  Result := nil;
  Tail := UnitQualifierTail(AName);
  if (Tail <> '') and (ASemantic <> nil) then
    Result := ASemantic.FindUnitSymbol(
      Copy(AName, 0, Length(AName) - Length(Tail) - 1), Tail);
  { the unit being imported is not known to the analyser yet }
  if (Tail <> '') and SameText(Copy(AName, 0, Length(AName) - Length(Tail) - 1),
     ATable.DefineOwningUnit) then
    Exit(ATable.Lookup(Tail));
  if (Tail = '') and (ASemantic <> nil) then
    Result := ASemantic.FindImportedBodyType(AName, ATable.DefineOwningUnit);
  if (Result = nil) or (Result.Kind <> skType) then
    Result := ATable.Lookup(AName);
end;

{ Resolve an inline type name that is not a registered symbol.
  Handles:
    - '^BaseName'         → pointer to BaseName
    - 'array[L..H] of E', 'array[L..H:TEnum] of E' → static array
    - 'array of E'        → dynamic array
    - 'class of X'        → metaclass
  Returns nil if the pattern is not recognised. }
function ResolveInlineTypeName(const ATypeName: string;
                               ATable: TSymbolTable;
                               ASemantic: TSemanticAnalyser): TTypeDesc;
var
  DotDot, OfPos: Int;
  LowStr, HighStr, ElemName: string;
  Lo, Hi: Int;
  ElemSym: TSymbol;
  BaseSym: TSymbol;
  ElemType: TTypeDesc;
  IndexEnum: TTypeDesc;
  Colon: Int;
begin
  Result := nil;
  if Length(ATypeName) < 2 then Exit;

  if StrAt(ATypeName, 0) = Ord('^') then
  begin
    BaseSym := LookupImportName(StrCopyTail(ATypeName, 1), ATable,
      ASemantic);
    if (BaseSym <> nil) and (BaseSym.Kind = skType) then
      Result := ATable.NewPointerType('', BaseSym.TypeDesc)
    else
      Result := ATable.NewPointerType('', nil);
    Exit;
  end;

  if StrHead(ATypeName, 6) = 'array[' then
  begin
    DotDot := StrPos('..', ATypeName);
    OfPos  := StrPos('] of ', ATypeName);
    if (DotDot < 0) or (OfPos < 0) then Exit;
    LowStr   := StrCopyTail(StrHead(ATypeName, DotDot), 6);
    HighStr  := StrCopyTail(StrHead(ATypeName, OfPos), DotDot + 2);
    ElemName := StrCopyTail(ATypeName, OfPos + 5);
    { 'array[0..2:TEn] of T': the enumeration that indexes it }
    IndexEnum := nil;
    Colon := StrPos(':', HighStr);
    if Colon >= 0 then
    begin
      IndexEnum := FindKeyedType(StrCopyTail(HighStr, Colon + 1), ATable);
      if IndexEnum = nil then
        Exit;                                    { the analyser's to find }
      HighStr := StrHead(HighStr, Colon);
    end;
    Lo := StrToInt(LowStr);
    Hi := StrToInt(HighStr);
    ElemSym := LookupImportName(ElemName, ATable,
      ASemantic);
    if (ElemSym <> nil) and (ElemSym.Kind = skType) then
      Result := ATable.StaticArrayTypeFor(ElemSym.TypeDesc, Lo, Hi, IndexEnum)
    else
    begin
      { an array of arrays (array[1..8] of array[0..2] of Integer): the
        element is itself an inline type with no symbol of its own }
      ElemType := ResolveInlineTypeName(ElemName, ATable, ASemantic);
      if ElemType <> nil then
        Result := ATable.StaticArrayTypeFor(ElemType, Lo, Hi, IndexEnum);
    end;
    Exit;
  end;

  if (Length(ATypeName) > 9) and (StrHead(ATypeName, 9) = 'array of ') then
  begin
    ElemName := StrCopyTail(ATypeName, 9);
    ElemSym := LookupImportName(ElemName, ATable,
      ASemantic);
    if (ElemSym <> nil) and (ElemSym.Kind = skType) then
      Result := ATable.DynArrayTypeFor(ElemSym.TypeDesc);
    Exit;
  end;

  if (Length(ATypeName) > 9) and (StrHead(ATypeName, 9) = 'class of ') then
  begin
    BaseSym := LookupImportName(StrCopyTail(ATypeName, 9), ATable,
      ASemantic);
    if (BaseSym <> nil) and (BaseSym.Kind = skType) then
      Result := ATable.NewMetaClassType('', BaseSym.TypeDesc);
    Exit;                    { one qualified with its unit is the analyser's }
  end;
end;

{ From here on the members of AType are resolved, which may name its nested
  types bare.  Returns the class or record that was so before. }
function SetImportedBody(AType: TRecordTypeDesc;
  ASemantic: TSemanticAnalyser): TRecordTypeDesc;
begin
  Result := nil;
  if ASemantic <> nil then
    Result := ASemantic.SetBody(AType);
end;

{ Resolve a type-name string from a cached iface entry to a TTypeDesc,
  trying every avenue the source-compile path has: a registered symbol,
  an inline type pattern ('^T', 'array of T', etc.), and finally the
  semantic analyser's on-demand resolver, which instantiates generics
  ('TList<TFoo>') and synthesises anonymous array/set types.  The last
  step is only available when ASemantic is non-nil (the Blaise.pas
  prebuilt-iface path always passes it); without it generic-instance
  field types from a .bif cannot be resolved. }
function ResolveImportTypeName(const ATypeName: string;
                               ATable: TSymbolTable;
                               ASemantic: TSemanticAnalyser): TTypeDesc;
var
  Sym: TSymbol;
begin
  Result := nil;
  if ATypeName = '' then Exit;
  Sym := LookupImportName(ATypeName, ATable, ASemantic);
  if (Sym <> nil) and (Sym.Kind = skType) then
  begin
    Result := Sym.TypeDesc;
    Exit;
  end;
  { A nested type is registered under its QUALIFIED name only, so a member
    that names one BARE — a field's type, or a method signature's parameter
    or return type — needs the owner-scoped retry.  GNestedTypeOwner is the
    import analogue of uSemantic's FNestedTypeOwner: set while a type entry's
    own members are being rebuilt, nil everywhere else, so the bare spelling
    never resolves outside the declaring type (GH #175 Stage 3).  Without
    this a ctor whose parameter is a nested subrange round-tripped as an
    UNRESOLVED param, and the warm build rejected the call with "No matching
    overload" on source a cold build accepted. }
  if GNestedTypeOwner <> '' then
  begin
    Sym := ATable.Lookup(GNestedTypeOwner + '.' + ATypeName);
    if (Sym <> nil) and (Sym.Kind = skType) then
    begin
      Result := Sym.TypeDesc;
      Exit;
    end;
  end;
  Result := ResolveInlineTypeName(ATypeName, ATable, ASemantic);
  if Result <> nil then Exit;
  if ASemantic <> nil then
    Result := ASemantic.ResolveImportedTypeName(ATypeName);
end;

{ ----- Type-entry registration ---------------------------------- }

{ An imported enum must be indistinguishable from a source-visible one.  The
  source path (TSemanticAnalyser.AnalyseTypeDecls) records every member in the
  analyser's reverse index via RegisterEnumMember; consumers that have no
  target type in hand — ArgMatchScore inferring a bracket literal's base enum
  through SetLiteralBaseEnum, the ambiguity diagnostics, the inline-enum dedup
  scan — read ONLY that index and have no symbol-table fallback.  So the
  importer must populate it too, or a warm --unit-cache rebuild silently loses
  every enum member the cached unit declared.

  Members are NOT defined as bare global skConstant symbols, matching the
  source path: a bare member name resolves through ResolveEnumMember (by
  context type, uniqueness, or last-wins), so two enums in scope may
  legitimately share a member name.  Defining them here made a warm build
  hard-error on a duplicate member name where a cold build compiled. }
{ Define an imported type symbol (a pass-1 class / record / interface stub, or
  an enum, set, alias or procedural type).  A name
  already taken by a type from a DIFFERENT unit is a cross-unit collision:
  last-in-uses wins, as DefineTypeLastWins does on the source path and
  RegisterVars / RegisterConsts do here.  The prior unit's type stays
  reachable for a qualified Unit.Type through its per-unit cache, filled by
  RegisterUnitIface when that unit was imported.  Freeing the stub instead
  left the earlier unit's descriptor in the slot, and pass 2 then filled it
  with THIS unit's members, merging two classes into one.  A built-in type
  (no owning unit) is still reused, as before.  A System constant of the
  same name is shadowed, as DefineTypeLastWins does on the source path. }
procedure DefineImportedType(ASym: TSymbol; ATable: TSymbolTable;
  const AUnitName: string);
var
  Existing: TSymbol;
begin
  ATable.DisplaceBuiltin(ASym.Name);
  if ATable.Define(ASym) then Exit;
  Existing := ATable.CurrentScope.LookupLocal(ASym.Name);
  if (Existing <> nil) and (Existing.Kind = skType) and
     (Existing.OwningUnit <> '') and
     not SameText(Existing.OwningUnit, AUnitName) then
  begin
    ATable.ExtractLocal(ASym.Name);
    if ATable.Define(ASym) then Exit;
  end;
  ASym.Free();
end;

procedure RegisterEnum(AEntry: TTypeEntry; ATable: TSymbolTable;
                       const AUnitName: string;
                       ASemantic: TSemanticAnalyser);
var
  EnumDef:  TEnumTypeDef;
  EnumDesc: TEnumTypeDesc;
  Sym: TSymbol;
  K: Int;
  MName: string;
begin
  EnumDef  := TEnumTypeDef(AEntry.Def);
  EnumDesc := ATable.NewEnumType(AEntry.Name);
  for K := 0 to EnumDef.Members.Count - 1 do
  begin
    MName := EnumDef.Members.Strings[K];
    { Carry the ordinal across the unit boundary so an imported explicit-ordinal
      enum's High/Low still fold correctly
      (BUG-20260720-enum-explicit-ordinal-highlow). }
    EnumDesc.AddMember(MName, EnumDef.OrdinalAt(K));
    if ASemantic <> nil then
      ASemantic.RegisterEnumMember(MName, EnumDesc, EnumDef.OrdinalAt(K));
  end;
  EnumDesc.DisplayNames.AddStrings(EnumDef.DisplayNames);
  Sym := TSymbol.Create(AEntry.Name, skType, EnumDesc);
  Sym.OwningUnit := AUnitName;
  DefineImportedType(Sym, ATable, AUnitName);
end;

procedure RegisterSet(AEntry: TTypeEntry; ATable: TSymbolTable;
                      const AUnitName: string;
                      ASemantic: TSemanticAnalyser);
var
  SetDef:   TSetTypeDef;
  Base:     TTypeDesc;
  SetDesc:  TSetTypeDesc;
  Sym:      TSymbol;
  DDotPos:  Int;
  Hi:       Int;
begin
  SetDef := TSetTypeDef(AEntry.Def);
  { Integer-subrange base ('set of lo..hi'): rebuild a Byte-backed ordinal set
    sized by the high bound, mirroring TSemanticAnalyser.ResolveSubrangeSetType.
    The importer must accept every base form the semantic pass accepts —
    otherwise a named set type round-tripped through a cached .bif fails to
    import and an incremental rebuild breaks. }
  DDotPos := StrPos('..', SetDef.BaseTypeName);
  if DDotPos >= 0 then
  begin
    Hi := StrToIntDef(StrCopyTail(SetDef.BaseTypeName, DDotPos + 2), -1);
    if (Hi < 0) or (Hi > 255) then
      raise EImportError.CreateFmt(
        'Set %s subrange base ''%s'' is out of range (0..255)',
        [AEntry.Name, SetDef.BaseTypeName]);
    SetDesc := ATable.NewOrdinalSetType(AEntry.Name, ATable.TypeByte, Hi + 1);
    Sym := TSymbol.Create(AEntry.Name, skType, SetDesc);
    Sym.OwningUnit := AUnitName;
    DefineImportedType(Sym, ATable, AUnitName);
    Exit;
  end;
  Base := ResolveImportTypeName(SetDef.BaseTypeName, ATable, ASemantic);
  if Base = nil then
    raise EImportError.CreateFmt(
      'Set %s base ''%s'' is not a known type (import order?)',
      [AEntry.Name, SetDef.BaseTypeName]);
  { An enum base carries its own member count; Byte and Boolean are the
    ordinal bases the language allows (256 and 2 elements respectively). }
  if Base is TEnumTypeDesc then
    SetDesc := ATable.NewSetType(AEntry.Name, TEnumTypeDesc(Base))
  else if Base.Kind = tyByte then
    SetDesc := ATable.NewOrdinalSetType(AEntry.Name, Base, 256)
  else if Base.Kind = tyBoolean then
    SetDesc := ATable.NewOrdinalSetType(AEntry.Name, Base, 2)
  else
    raise EImportError.CreateFmt(
      'Set %s base ''%s'' must be an enumeration, Byte, or Boolean',
      [AEntry.Name, SetDef.BaseTypeName]);
  Sym := TSymbol.Create(AEntry.Name, skType, SetDesc);
  Sym.OwningUnit := AUnitName;
  DefineImportedType(Sym, ATable, AUnitName);
end;

{ Resolve a class parent reference into the symbol table.  Returns nil
  if AEntry has no parent (root) or if the parent name resolves to
  something that is not a class. }
{ Add or override a single vtable slot on ART for ASig.
  Virtual → AddVTableSlot, Override → OverrideVTableSlot at the
  inherited slot.  Static methods are no-ops on the descriptor side
  (they live as direct-call symbols only). }
procedure RegisterClassMethod(ART: TRecordTypeDesc; ASig: TRoutineSig);
var
  ImplName: string;
begin
  { Place every vtable-carrying method at its AUTHORITATIVE slot index,
    taken from the exported .bif (ASig.VTableSlot).  The earlier append-only
    approach assumed the .bif method order matched the source-side slot
    order, which it does not: the exporter lists newly-introduced virtual
    methods first and parent overrides last, and a non-virtual constructor
    named 'Create' takes an implicit slot (metaclass dispatch) that the
    append path skipped entirely.  Skipping it dropped Create's slot and
    shifted every later virtual method down by one, so a Cls.Create call or
    a descendant's virtual dispatch landed on the wrong method.  Honouring
    VTableSlot directly reproduces the exact source-side layout regardless
    of .bif ordering and is robust to import order.

    VTableSlot < 0 means the method does not occupy a vtable slot (static /
    non-dispatch), so there is nothing to place. }
  { Record the emitted symbol on the descriptor FIRST, before the vtable-slot
    early-out below.  A non-virtual method (VTableSlot < 0) has no slot to
    place, but the .bif still carries its exact symbol -- and that is the only
    record of it a backend can reach when a DESCENDANT in another unit has to
    name this method in its itab.  Discarding it here is what produced
    "undefined symbol: TDerived_Id" at load. }
  if ASig.ResolvedEmitName <> '' then
    ART.AddMethodSym(ASig.Name, ASig.ResolvedEmitName);
  { Mark the destructor as the from-source path does (uSemantic.
    AnalyseTypeDecls): a descendant's _FieldCleanup walks Parent for the
    nearest class with HasDestroyMethod and calls it.  Unmarked, a class
    imported from a cached interface looked destructor-less, so a
    descendant without its own Destroy never ran the ancestor's. }
  if SameText(ASig.Name, 'Destroy') then
  begin
    ART.HasDestroyMethod := True;
    if ((ASig.Params = nil) or (ASig.Params.Count = 0)) and
       (ART.DestroyResolvedEmitName = '') and (ASig.ResolvedEmitName <> '') then
      ART.DestroyResolvedEmitName := ASig.ResolvedEmitName;
  end;
  if ASig.VTableSlot < 0 then Exit;
  if ASig.ResolvedEmitName = '' then Exit;
  ImplName := '$' + ASig.ResolvedEmitName;
  ART.SetVTableSlotAt(ASig.VTableSlot, ASig.Name, ImplName);
  { As the source path does: an abstract slot gets the abstract-method stub
    and makes the class abstract; an override clears what the parent's copy
    carried.  Unmarked, a descendant compiled from source named the abstract
    method's own symbol, which no object defines, and could be instantiated
    (BUG-20261221-cached-abstract-slot-loses-abstract). }
  ART.VTableEntryAt(ASig.VTableSlot).IsAbstract := ASig.IsAbstract;
end;

{ Register the shared globals for a `static var` (class variable) imported
  from a .bif.  Mirrors uSemantic.AnalyseTypeDecls (the IsClassVar branch):
  a static var is NOT an instance field, so it must not advance the type
  layout — instead it becomes one shared global, 'TFoo.Name'.

  CRITICAL: ClassVarEmitName is the mangled label computed at the DEFINING
  unit's export time and serialised verbatim.  The importer must use the
  DECODED value, never recompute it — the importing unit's own prefix
  differs, so re-deriving would produce a label that does not match the data
  slot the exporting unit emitted. }
procedure RegisterImportedClassVar(AOwner: TRecordTypeDesc;
                                   AField: TFieldDecl;
                                   AFieldType: TTypeDesc;
                                   ATable: TSymbolTable;
                                   const AUnitName: string);
var
  FldName: string;
  Sym: TSymbol;
begin
  FldName := AField.Names.Strings[0];
  ATable.NoteClassVarEmit(AField.ClassVarEmitName, AUnitName);
  { The qualified name only, as in uSemantic.AnalyseTypeDecls: the bare one is
    in scope in the type's own methods. }
  Sym := TSymbol.Create(AOwner.Name + '.' + FldName, skVariable, AFieldType);
  Sym.IsGlobal       := True;
  Sym.IsClassVar     := True;
  Sym.IsWeak := AField.IsWeak;
  Sym.IsUnretained := AField.IsUnretained;
  Sym.GlobalEmitName := AField.ClassVarEmitName;
  Sym.Visibility     := AField.Visibility;
  Sym.OwnerTypeName  := AOwner.Name;
  Sym.OwningUnit     := AUnitName;
  if not ATable.DefineMember(AOwner, FldName, Sym) then Sym.Free();
end;

{ Register class/record-level `static const` declarations imported from a
  .bif.  Mirrors the within-unit registration in uSemantic.AnalyseTypeDecls:
  each const is registered under its QUALIFIED name ('TFoo.Tag') carrying the
  member visibility and declaring unit, so private/strict-private are enforced
  identically whether the declaring unit was compiled from source or loaded
  from a cached interface.  An array const is rebuilt from its resolved type,
  data label and elements, as RegisterConsts does for a unit-level one. }
procedure RegisterImportedTypeConsts(AOwner: TRecordTypeDesc;
                                     AConstDecls: TObjectList;
                                     ATable: TSymbolTable;
                                     const AUnitName: string;
                                     ASemantic: TSemanticAnalyser);
var
  J, K: Int;
  CD:  TConstDecl;
  Par: TTypeDesc;
  Sym: TSymbol;
begin
  if AConstDecls = nil then Exit;
  for J := 0 to AConstDecls.Count - 1 do
  begin
    CD := TConstDecl(AConstDecls.Items[J]);
    if CD.IsArrayConst then
    begin
      Par := nil;
      if CD.ResolvedArrayType <> '' then
        Par := ResolveImportTypeName(CD.ResolvedArrayType, ATable, ASemantic);
      if Par = nil then Continue;
      Sym := TSymbol.Create(AOwner.Name + '.' + CD.Name, skConstant, Par);
      Sym.IsGlobal := True;
      Sym.Visibility := CD.Visibility;
      Sym.OwnerTypeName := AOwner.Name;
      Sym.OwningUnit := AUnitName;
      Sym.ConstArrayLabel := CD.ResolvedEmitName;
      Sym.ConstArray := TStringList.Create();
      for K := 0 to CD.ArrayElements.Count - 1 do
        Sym.ConstArray.Add(CD.ArrayElements.Strings[K]);
      if not ATable.DefineMember(AOwner, CD.Name, Sym) then Sym.Free();
      Continue;
    end;
    { The type the cold path folded (recorded in TypeName), else the
      literal kind -- mirroring RegisterConsts for a unit-level const.
      Typing every member const Int32 lost a Float64 one's value (0). }
    Par := nil;
    if CD.TypeName <> '' then
      Par := ResolveImportTypeName(CD.TypeName, ATable, ASemantic);
    if Par = nil then
    begin
      if CD.IsString then
        Par := ATable.FindType('string')
      else if CD.IsFloat then
        Par := ATable.FindType('Float64')
      else if CD.IsUInt64 then
        Par := ATable.FindType('UInt64')
      else
        Par := ATable.FindType('Int32');
    end;
    { Qualified name only — TFoo.Tag.  This mirrors the from-source
      registration in uSemantic.AnalyseTypeDecls: the bare member name is NOT
      defined globally (it is resolved through the owning type's scope), and
      the visibility metadata is carried so that a strict-private const stays
      unreachable when the declaring unit came from a CACHED interface.
      Before GH #175 Stage 0 this path defined both names with no visibility,
      so a warm-cache rebuild silently accepted an access that a cold build
      correctly rejected. }
    Sym := TSymbol.Create(AOwner.Name + '.' + CD.Name, skConstant, Par);
    Sym.ConstValue  := CD.IntVal;
    Sym.ConstString := CD.StrVal;
    if CD.ConstSetBytes <> nil then
    begin
      Sym.ConstSetLabel := CD.ResolvedSetEmitName;
      Sym.ConstSetBytes := TStringList.Create();
      for K := 0 to CD.ConstSetBytes.Count - 1 do
        Sym.ConstSetBytes.Add(CD.ConstSetBytes.Strings[K]);
    end;
    Sym.Visibility := CD.Visibility;
    Sym.OwnerTypeName := AOwner.Name;
    Sym.OwningUnit := AUnitName;
    if not ATable.DefineMember(AOwner, CD.Name, Sym) then Sym.Free();
  end;
end;

{ Register a type's nested `type` section imported from a .bif.  The warm
  TWIN of uSemantic.RegisterNestedTypes — any change to how a nested type is
  registered must be made in BOTH, or a cold build and a warm (cached) build
  disagree about what compiles.  That divergence is not hypothetical: the
  const half of this pair drifted exactly that way before GH #175 Stage 0.

  Registered under the QUALIFIED name only (TCfg.TEntry), carrying the member
  visibility and declaring unit, so the enclosing type is a namespace on the
  warm path too.  Runs BEFORE the enclosing type's own fields are resolved,
  because a field may be declared with a nested type. }
{ A nested plain alias's target, nil while it is not yet registered.  A
  sibling is registered qualified only, so a bare name is retried under the
  owner, and so is the base of a pointer -- ResolveInlineTypeName would build
  a pointer with a NIL base for a base it cannot see yet. }
function ResolveNestedAliasTarget(const ATypeName, AOwner: string;
                                  ATable: TSymbolTable;
                                  ASemantic: TSemanticAnalyser): TTypeDesc;
var
  Sym:  TSymbol;
  Base: TTypeDesc;
begin
  Result := nil;
  if ATypeName = '' then Exit;
  if StrAt(ATypeName, 0) = Ord('^') then
  begin
    Base := ResolveNestedAliasTarget(StrCopyTail(ATypeName, 1), AOwner, ATable,
      ASemantic);
    { Interned under its canonical '^Base' name, as the cold path's
      FindTypeOrInstantiate does: an anonymous pointer named a generic
      instance over it 'TList<>' (TList<TBox.PNode>). }
    if Base <> nil then
      Result := ATable.PointerTypeFor(Base);
    Exit;
  end;
  { The sibling first, as the cold path does; then the bare name, and the
    owner's again for an importer without an analyser. }
  Sym := LookupImportName(ATypeName, ATable, ASemantic);
  if (Sym <> nil) and (Sym.Kind = skType) then
    Exit(Sym.TypeDesc);
  Result := ATable.FindType(ATypeName);
  if Result <> nil then Exit;
  Sym := ATable.Lookup(AOwner + '.' + ATypeName);
  if (Sym <> nil) and (Sym.Kind = skType) then
    Result := Sym.TypeDesc;
end;

procedure ResolveImportedNestedAliases(AOwner: TRecordTypeDesc;
                                       ANested: TObjectList;
                                       ATable: TSymbolTable;
                                       const AUnitName: string;
                                       ASemantic: TSemanticAnalyser);
var
  J:        Int;
  ND:       TTypeDecl;
  AD:       TTypeAliasDef;
  Desc:     TTypeDesc;
  Sym:      TSymbol;
  Progress: Boolean;
begin
  { Phase A2 — plain aliases, mirroring uSemantic.RegisterNestedTypes: the
    target may be a later sibling record or another alias, so sweep until a
    pass resolves nothing new (BUG-20260921-nested-forward-pointer-alias). }
  repeat
    Progress := False;
    for J := 0 to ANested.Count - 1 do
    begin
      ND := TTypeDecl(ANested.Items[J]);
      if not (ND.Def is TTypeAliasDef) or (ND.ResolvedDesc <> nil) then
        Continue;
      AD := TTypeAliasDef(ND.Def);
      if AD.IsSubrange then Continue;
      Desc := ResolveNestedAliasTarget(AD.TypeName, AOwner.Name, ATable,
        ASemantic);
      { array[0..1] of TOwner.TItem, TList<TOwner.TItem> }
      if Desc = nil then
        Desc := ResolveImportTypeName(AD.TypeName, ATable, ASemantic);
      if Desc = nil then Continue;
      Sym := TSymbol.Create(AOwner.Name + '.' + ND.Name, skType, Desc);
      Sym.Visibility := ND.Visibility;
      Sym.OwnerTypeName := AOwner.Name;
      Sym.OwningUnit := AUnitName;
      if not ATable.DefineMember(AOwner, ND.Name, Sym) then Sym.Free();
      ND.ResolvedDesc := Desc;
      Progress := True;
    end;
  until not Progress;
end;

procedure RegisterImportedNestedTypes(AOwner: TRecordTypeDesc;
                                      ANested: TObjectList;
                                      ATable: TSymbolTable;
                                      const AUnitName: string;
                                      ASemantic: TSemanticAnalyser);
var
  J:        Int;
  ND:       TTypeDecl;
  AD:       TTypeAliasDef;
  NRT:      TRecordTypeDesc;
  Desc:     TTypeDesc;
  Sym:      TSymbol;
  QName:    string;
begin
  if ANested = nil then Exit;
  { Phase A — define every nested name, so siblings resolve in either order. }
  for J := 0 to ANested.Count - 1 do
  begin
    ND    := TTypeDecl(ANested.Items[J]);
    QName := AOwner.Name + '.' + ND.Name;
    Desc  := nil;
    if ND.Def is TRecordTypeDef then
    begin
      NRT := ATable.NewRecordType(QName);
      NRT.IsPacked := TRecordTypeDef(ND.Def).IsPacked;
      NRT.FieldsPending := True;
      Desc := NRT;
    end
    else if ND.Def is TTypeAliasDef then
    begin
      AD := TTypeAliasDef(ND.Def);
      { A plain alias may name a later sibling: phase A2 below. }
      if not AD.IsSubrange then Continue;
      Desc := ResolveImportTypeName(AD.TypeName, ATable, ASemantic);
      if Desc = nil then Continue;
      Desc := ATable.NewSubrangeType(QName, Desc, AD.SubrangeLow,
                                     AD.SubrangeHigh);
    end;
    if Desc = nil then Continue;
    Sym := TSymbol.Create(QName, skType, Desc);
    Sym.Visibility := ND.Visibility;
    Sym.OwnerTypeName := AOwner.Name;
    Sym.OwningUnit := AUnitName;
    if not ATable.DefineMember(AOwner, ND.Name, Sym) then Sym.Free();
    ND.ResolvedDesc := Desc;
  end;
  ResolveImportedNestedAliases(AOwner, ANested, ATable, AUnitName, ASemantic);
end;

{ The fields of the nested records, once every type of the unit is there. }
procedure FillImportedNestedTypes(AOwner: TRecordTypeDesc;
                                  ANested: TObjectList;
                                  ATable: TSymbolTable;
                                  const AUnitName: string;
                                  ASemantic: TSemanticAnalyser);
var
  J, K, L:  Int;
  ND:       TTypeDecl;
  RD:       TRecordTypeDef;
  NRT:      TRecordTypeDesc;
  FDecl:    TFieldDecl;
  FldType:  TTypeDesc;
  SavedOwner: string;
  Body: TRecordTypeDesc;
begin
  if ANested = nil then Exit;
  SavedOwner := GNestedTypeOwner;
  GNestedTypeOwner := AOwner.Name;
  Body := SetImportedBody(AOwner, ASemantic);
  try
    { aliases that name one of the unit that waited }
    ResolveImportedNestedAliases(AOwner, ANested, ATable, AUnitName,
      ASemantic);
    for J := 0 to ANested.Count - 1 do
    begin
      ND := TTypeDecl(ANested.Items[J]);
      if not (ND.Def is TRecordTypeDef) then Continue;
      if ND.ResolvedDesc = nil then Continue;
      RD  := TRecordTypeDef(ND.Def);
      NRT := TRecordTypeDesc(ND.ResolvedDesc);
      for K := 0 to RD.Fields.Count - 1 do
      begin
        FDecl   := TFieldDecl(RD.Fields.Items[K]);
        FldType := ResolveImportTypeName(FDecl.TypeName, ATable, ASemantic);
        if FldType = nil then Continue;
        FDecl.ResolvedType := FldType;
        for L := 0 to FDecl.Names.Count - 1 do
          NRT.AddField(FDecl.Names.Strings[L], FldType);
      end;
      NRT.FieldsPending := False;
    end;
  finally
    GNestedTypeOwner := SavedOwner;
    SetImportedBody(Body, ASemantic);
  end;
end;

function ResolveParentClassByName(const AParentName: string;
                                  ATable: TSymbolTable;
                                  ASemantic: TSemanticAnalyser): TRecordTypeDesc;
var
  TD: TTypeDesc;
begin
  Result := nil;
  if AParentName = '' then Exit;
  { The unit named says which class is meant: the heir may have the name of
    its parent (TItem = class(ma1.TItem)), and the tail would find the heir. }
  if (Pos('.', AParentName) >= 0) and (ASemantic <> nil) then
  begin
    TD := ASemantic.ResolveImportedTypeName(AParentName);
    if TD is TRecordTypeDesc then
      Exit(TRecordTypeDesc(TD));
  end;
  { Use FindType, not a bare Lookup: a cross-unit parent is serialised in the
    .bif with its unit qualifier (e.g. `testing.TTestCase`), and FindType
    strips the qualifier and resolves the tail through the uses chain.  A bare
    Lookup of the qualified name returns nil, leaving the parent unlinked — the
    warm-cache "Undeclared procedure 'Ignore'" bug (inherited method on a
    grandparent in another cached unit could not be reached). }
  TD := ATable.FindType(AParentName);
  if TD is TRecordTypeDesc then
    Result := TRecordTypeDesc(TD);
end;

{ Build the comma-separated '1'/'0' var-flag string AddMethod expects.
  '1' for var params, '0' otherwise.  Matches the semantic-side
  string built in AnalyseTypeDecls pass-2 for interfaces. }
function ParamVarFlags(AMethod: TMethodDecl): string;
var
  K: Int;
  P: TMethodParam;
begin
  Result := '';
  for K := 0 to AMethod.Params.Count - 1 do
  begin
    P := TMethodParam(AMethod.Params.Items[K]);
    if K > 0 then Result := Result + ',';
    if P.IsVarParam then Result := Result + '1' else Result := Result + '0';
  end;
end;

{ The declared parameters of an imported interface method (see
  TIntfParamInfo): a plain type name resolves against the importing table
  now; an open-array or generic one waits for the first call site. }
function ImportIntfParamInfos(AMethod: TMethodDecl;
  ATable: TSymbolTable; const AUnitName: string): TObjectList;
var
  K: Int;
  P: TMethodParam;
  Info: TIntfParamInfo;
begin
  Result := TObjectList.Create(True);
  for K := 0 to AMethod.Params.Count - 1 do
  begin
    P := TMethodParam(AMethod.Params.Items[K]);
    Info := TIntfParamInfo.Create();
    Info.TypeName := P.TypeName;
    Info.IsVar := P.IsVarParam;
    Info.IsConst := P.IsConstParam;
    Info.IsOpenArray := P.IsOpenArray;
    if (P.DefaultValue <> nil) or P.HasDefault then
      Info.DefaultParam := P;
    Info.DeclUnit := AUnitName;
    if (not Info.IsOpenArray) and (StrPos('<', Info.TypeName) < 0) then
      Info.TypeDesc := ResolveTypeName(Info.TypeName, ATable);
    Result.Add(Info);
  end;
end;

{ Return AName in the casing of the matching method declaration, or AName
  unchanged when no declaration matches — emitted method symbols are
  case-sensitive at link time. }
function DeclaredMethodCaseOf(AMethods: TObjectList; const AName: string): string;
var
  I: Int;
begin
  Result := AName;
  if AMethods = nil then Exit;
  for I := 0 to AMethods.Count - 1 do
    if SameText(TMethodDecl(AMethods.Items[I]).Name, AName) then
      Exit(TMethodDecl(AMethods.Items[I]).Name);
end;

procedure RegisterInterface(AEntry: TTypeEntry; AIface: TUnitInterface;
  ATable: TSymbolTable; ASemantic: TSemanticAnalyser); forward;

{ AIntf, an ancestor of an interface of AIface, gets its methods, if it is one
  of AIface whose turn is still to come or an instance that waits for one. }
procedure CompleteAncestor(AIntf: TInterfaceTypeDesc; AIface: TUnitInterface;
  ATable: TSymbolTable; ASemantic: TSemanticAnalyser);
var
  I: Int;
  Entry: TTypeEntry;
  Sym: TSymbol;
begin
  if AIntf = nil then
    Exit;
  if AIntf.Open <> nil then
  begin
    CompleteAncestor(AIntf.Parent, AIface, ATable, ASemantic);
    if ASemantic <> nil then
      ASemantic.FillImportedInterface(AIntf);
    Exit;
  end;
  if not AIntf.MethodsPending then
    Exit;
  for I := 0 to AIface.Types.Count - 1 do
  begin
    Entry := TTypeEntry(AIface.Types.Items[I]);
    if not (Entry.Def is TInterfaceTypeDef) then
      Continue;
    Sym := ATable.Lookup(Entry.Name);
    if (Sym <> nil) and (Sym.TypeDesc = AIntf) then
    begin
      RegisterInterface(Entry, AIface, ATable, ASemantic);
      Exit;
    end;
  end;
end;

procedure RegisterInterface(AEntry: TTypeEntry; AIface: TUnitInterface;
  ATable: TSymbolTable; ASemantic: TSemanticAnalyser);
var
  IntfDef:  TInterfaceTypeDef;
  IntfDesc: TInterfaceTypeDesc;
  Sym:      TSymbol;
  Parent:   TTypeDesc;
  AUnitName: string;
  M:        TMethodDecl;
  I:        Int;
  PropDecl: TPropertyDecl;
  PropInfo: TPropertyInfo;
begin
  AUnitName := AIface.Name;
  IntfDef  := TInterfaceTypeDef(AEntry.Def);

  Sym := ATable.Lookup(AEntry.Name);
  if (Sym <> nil) and (Sym.Kind = skType) and (Sym.TypeDesc is TInterfaceTypeDesc) then
    IntfDesc := TInterfaceTypeDesc(Sym.TypeDesc)
  else
  begin
    IntfDesc := ATable.NewInterfaceType(AEntry.Name);
    IntfDesc.MethodsPending := True;
    Sym := TSymbol.Create(AEntry.Name, skType, IntfDesc);
    Sym.OwningUnit := AUnitName;
    if not ATable.Define(Sym) then
    begin
      Sym.Free();
      Exit;
    end;
  end;

  { an interface derived from it had it registered already }
  if not IntfDesc.MethodsPending then
    Exit;
  IntfDesc.MethodsPending := False;

  if IntfDef.ParentName <> '' then
  begin
    Parent := ResolveImportTypeName(IntfDef.ParentName, ATable, ASemantic);
    if Parent is TInterfaceTypeDesc then
    begin
      IntfDesc.Parent := TInterfaceTypeDesc(Parent);
      CompleteAncestor(IntfDesc.Parent, AIface, ATable, ASemantic);
      { Inherit parent methods so FindMethod walks transparently. }
      IntfDesc.InheritMethods(IntfDesc.Parent);
    end;
  end;

  for I := 0 to IntfDef.Methods.Count - 1 do
  begin
    M := TMethodDecl(IntfDef.Methods.Items[I]);
    IntfDesc.AddMethod(M.Name, M.ReturnTypeName, ParamVarFlags(M),
      ImportIntfParamInfos(M, ATable, AUnitName), AUnitName);
  end;

  { Register interface properties.  Accessors are always interface methods
    (interfaces have no fields); the type resolves against the importing
    table like class property types do. }
  for I := 0 to IntfDef.Properties.Count - 1 do
  begin
    PropDecl := TPropertyDecl(IntfDef.Properties.Items[I]);
    if IntfDesc.HasOwnProperty(PropDecl.Name) then Continue;
    PropInfo := TPropertyInfo.Create();
    PropInfo.Name := PropDecl.Name;
    PropInfo.TypeDesc :=
      ResolveImportTypeName(PropDecl.TypeName, ATable, ASemantic);
    if PropDecl.ReadName <> '' then
    begin
      if IntfDesc.MethodIndex(PropDecl.ReadName) >= 0 then
        PropInfo.ReadMethod :=
          IntfDesc.MethodName(IntfDesc.MethodIndex(PropDecl.ReadName))
      else
        PropInfo.ReadMethod := PropDecl.ReadName;
    end;
    if PropDecl.WriteName <> '' then
    begin
      if IntfDesc.MethodIndex(PropDecl.WriteName) >= 0 then
        PropInfo.WriteMethod :=
          IntfDesc.MethodName(IntfDesc.MethodIndex(PropDecl.WriteName))
      else
        PropInfo.WriteMethod := PropDecl.WriteName;
    end;
    PropInfo.IndexParamName := PropDecl.IndexParamName;
    PropInfo.IndexTypeDesc :=
      ResolveImportTypeName(PropDecl.IndexTypeName, ATable, ASemantic);
    PropInfo.IsDefault := PropDecl.IsDefault;
    IntfDesc.AddProperty(PropInfo);
  end;
end;

{ True when AName is a static var of the type RT, named ATypeName, or of an
  ancestor (registered under the qualified key 'TFoo.Name' by
  RegisterImportedClassVar). }
function IsImportedStaticVar(ATable: TSymbolTable; RT: TRecordTypeDesc;
  const ATypeName, AName: string): Boolean;
var
  Sym: TSymbol;
  Walk: TRecordTypeDesc;
begin
  Sym := ATable.Lookup(ATypeName + '.' + AName);
  Walk := RT.Parent;
  while (Sym = nil) and (Walk <> nil) do
  begin
    Sym := ATable.Lookup(Walk.Name + '.' + AName);
    Walk := Walk.Parent;
  end;
  Result := (Sym <> nil) and (Sym.Kind = skVariable) and Sym.IsClassVar;
end;

{ Register the properties AProps of the class or record ATypeName (methods
  AMethods) on RT -- the cached-interface twin of the property pass in
  uSemantic.AnalyseTypeDecls.  An accessor may be a static var of the type (a
  field accessor, as there). }
procedure ImportProperties(RT: TRecordTypeDesc; AProps, AMethods: TObjectList;
  ATable: TSymbolTable; const AUnitName, ATypeName: string;
  ASemantic: TSemanticAnalyser);
var
  I:        Int;
  PropDecl: TPropertyDecl;
  PropInfo: TPropertyInfo;
begin
  for I := 0 to AProps.Count - 1 do
  begin
    PropDecl := TPropertyDecl(AProps.Items[I]);
    PropInfo := TPropertyInfo.Create();
    PropInfo.Name := PropDecl.Name;
    PropInfo.TypeDesc :=
      ResolveImportTypeName(PropDecl.TypeName, ATable, ASemantic);
    if PropDecl.ReadName <> '' then
    begin
      PropInfo.ReadIsStaticVar := (RT.FindField(PropDecl.ReadName) = nil) and
        IsImportedStaticVar(ATable, RT, ATypeName, PropDecl.ReadName);
      if PropInfo.ReadIsStaticVar or
         (RT.FindField(PropDecl.ReadName) <> nil) then
        PropInfo.ReadField := PropDecl.ReadName
      else
        PropInfo.ReadMethod :=
          DeclaredMethodCaseOf(AMethods, PropDecl.ReadName);
    end;
    if PropDecl.WriteName <> '' then
    begin
      PropInfo.WriteIsStaticVar := (RT.FindField(PropDecl.WriteName) = nil) and
        IsImportedStaticVar(ATable, RT, ATypeName, PropDecl.WriteName);
      if PropInfo.WriteIsStaticVar or
         (RT.FindField(PropDecl.WriteName) <> nil) then
        PropInfo.WriteField := PropDecl.WriteName
      else
        PropInfo.WriteMethod :=
          DeclaredMethodCaseOf(AMethods, PropDecl.WriteName);
    end;
    PropInfo.IndexParamName := PropDecl.IndexParamName;
    PropInfo.IndexTypeDesc :=
      ResolveImportTypeName(PropDecl.IndexTypeName, ATable, ASemantic);
    { Static-property facts — TypeName.Prop reads/writes dispatch with no
      implicit Self.  Mirrors the within-unit pass (PropInfo.IsStatic). }
    PropInfo.IsDefault := PropDecl.IsDefault;
    PropInfo.IsStatic  := PropDecl.IsStatic;
    PropInfo.Visibility    := PropDecl.Visibility;
    PropInfo.DeclaringUnit := AUnitName;
    PropInfo.DeclaringType := ATypeName;
    RT.AddProperty(PropInfo);
  end;
end;

{ The descriptor of a class with its parent, nested types and constants: all
  that other types of the unit may ask for before FillClass. }
function OpenClass(AEntry: TTypeEntry; ATable: TSymbolTable;
                    const AUnitName: string;
                    ASemantic: TSemanticAnalyser = nil): TRecordTypeDesc;
var
  ClassDef: TClassTypeDef;
  RT:       TRecordTypeDesc;
  ParentRT: TRecordTypeDesc;
  ParentName: string;
  ParentTD:   TTypeDesc;
  Sym:      TSymbol;
  SavedOwner: string;
  Body: TRecordTypeDesc;
begin
  Result := nil;
  ClassDef := TClassTypeDef(AEntry.Def);

  { Scope this entry's own members so a nested type may be named bare by a
    field, a parameter or a return type — the import twin of the window
    uSemantic opens with FNestedTypeOwner. }
  SavedOwner := GNestedTypeOwner;
  GNestedTypeOwner := AEntry.Name;
  Body := SetImportedBody(nil, ASemantic);
  try

  Sym := ATable.Lookup(AEntry.Name);
  if (Sym <> nil) and (Sym.Kind = skType) and (Sym.TypeDesc is TRecordTypeDesc) then
    RT := TRecordTypeDesc(Sym.TypeDesc)
  else
  begin
    RT := ATable.NewClassType(AEntry.Name);
    Sym := TSymbol.Create(AEntry.Name, skType, RT);
    Sym.OwningUnit := AUnitName;
    if not ATable.Define(Sym) then
    begin
      Sym.Free();
      Exit;
    end;
  end;

  { Parent resolution mirrors uSemantic.AnalyseTypeDecls pass-2:
    explicit ParentName → look it up; empty + not TObject → implicit
    TObject.  The generic-interface-as-parent special case is not
    handled here; that's a class-import edge case for 6c-C generics. }
  ParentName := ClassDef.ParentName;
  if ParentName <> '' then
  begin
    ParentRT := ResolveParentClassByName(ParentName, ATable, ASemantic);
    { a generic instance parent (class(TList<TContour>)) is made on demand,
      as the source path does; without it the warm build lost every
      inherited member }
    if (ParentRT = nil) and (StrPos('<', ParentName) >= 0) then
    begin
      ParentTD := ResolveImportTypeName(ParentName, ATable, ASemantic);
      if ParentTD is TRecordTypeDesc then
        ParentRT := TRecordTypeDesc(ParentTD);
    end;
  end
  else if AEntry.Name <> 'TObject' then
  begin
    Sym := ATable.Lookup('TObject');
    if (Sym <> nil) and (Sym.TypeDesc is TRecordTypeDesc) then
      ParentRT := TRecordTypeDesc(Sym.TypeDesc)
    else
      ParentRT := nil;
  end
  else
    ParentRT := nil;

  if ParentRT <> nil then
    RT.Parent := ParentRT;

  SetImportedBody(RT, ASemantic);
  { Nested `type` section, BEFORE own fields — a field may be declared with
    a nested type, and until GH #175 Stage 3 that raised "field type X
    unresolved" on the warm path for source a cold build accepted. }
  RegisterImportedNestedTypes(RT, ClassDef.NestedTypeDecls,
    ATable, AUnitName, ASemantic);

  { Class-level `static const` declarations — reachable bare and qualified. }
  RegisterImportedTypeConsts(RT, ClassDef.ConstDecls, ATable, AUnitName,
    ASemantic);

  Result := RT;
  finally
    GNestedTypeOwner := SavedOwner;
    SetImportedBody(Body, ASemantic);
  end;
end;

{ The members of a class that OpenClass opened; its parent has its own. }
procedure FillClass(AEntry: TTypeEntry; ART: TRecordTypeDesc;
                    ATable: TSymbolTable; const AUnitName: string;
                    ASemantic: TSemanticAnalyser = nil);
var
  Intf:     TTypeDesc;
  ClassDef: TClassTypeDef;
  RT:       TRecordTypeDesc;
  ParentRT: TRecordTypeDesc;
  ParentName: string;
  FldDecl:  TFieldDecl;
  FldType:  TTypeDesc;
  FldInfo:  TFieldInfo;
  MDecl:    TMethodDecl;
  I, J:     Int;
  SavedOwner: string;
  Problem: string;
  Body: TRecordTypeDesc;
begin
  ClassDef := TClassTypeDef(AEntry.Def);
  RT := ART;
  SavedOwner := GNestedTypeOwner;
  GNestedTypeOwner := AEntry.Name;
  Body := SetImportedBody(RT, ASemantic);
  try

  ParentRT := RT.Parent;
  if ParentRT <> nil then
  begin
    RT.CopyVTableFrom(ParentRT);
    { Inherit parent fields so offsets continue past the parent. }
    for I := 0 to ParentRT.Fields.Count - 1 do
    begin
      FldInfo := TFieldInfo(ParentRT.Fields.Items[I]);
      RT.AddField(FldInfo.Name, FldInfo.TypeDesc);
      { Inherited field keeps the ancestor's ownership flags (a [Weak] or
        [Unretained] field must stay non-owning in every descendant, or the
        descendant's cleanup releases what was never retained), visibility
        and declaring origin. }
      RT.FindField(FldInfo.Name).IsWeak        := FldInfo.IsWeak;
      RT.FindField(FldInfo.Name).IsUnretained  := FldInfo.IsUnretained;
      RT.FindField(FldInfo.Name).Visibility    := FldInfo.Visibility;
      RT.FindField(FldInfo.Name).DeclaringUnit := FldInfo.DeclaringUnit;
      RT.FindField(FldInfo.Name).DeclaringType := FldInfo.DeclaringType;
    end;
  end;

  { Own fields. }
  for I := 0 to ClassDef.Fields.Count - 1 do
  begin
    FldDecl := TFieldDecl(ClassDef.Fields.Items[I]);
    FldType := ResolveImportTypeName(FldDecl.TypeName, ATable, ASemantic);
    if FldType = nil then
      { A nested type is registered under its QUALIFIED name only, so a
        field naming one bare needs the owner-scoped retry. }
      FldType := ResolveImportTypeName(AEntry.Name + '.' + FldDecl.TypeName,
        ATable, ASemantic);
    if FldType = nil then
      raise EImportError.CreateFmt(
        'Class %s field type %s unresolved',
        [AEntry.Name, FldDecl.TypeName]);
    if FldDecl.IsClassVar then
      { `static var`: a shared global, NOT an instance field — do not AddField
        (that would advance the layout).  Register the global under the
        DECODED emit label.  Multi-name static-var decls are not produced by
        the parser (ClassVarEmitName is only set for single-name decls), so
        the single decoded label applies to FldDecl.Names[0]. }
      RegisterImportedClassVar(RT, FldDecl, FldType, ATable, AUnitName)
    else
      for J := 0 to FldDecl.Names.Count - 1 do
      begin
        RT.AddField(FldDecl.Names.Strings[J], FldType);
        { [Weak] / [Unretained] as declared: dropping them made the importer
          retain on store and release on cleanup. }
        RT.FindField(FldDecl.Names.Strings[J]).IsWeak       := FldDecl.IsWeak;
        RT.FindField(FldDecl.Names.Strings[J]).IsUnretained := FldDecl.IsUnretained;
        { An imported field's privacy boundary is its own declaring unit, not
          the importing unit — carry both so cross-unit private/protected is
          enforced exactly as in the declaring unit. }
        RT.FindField(FldDecl.Names.Strings[J]).Visibility    := FldDecl.Visibility;
        RT.FindField(FldDecl.Names.Strings[J]).DeclaringUnit := AUnitName;
        RT.FindField(FldDecl.Names.Strings[J]).DeclaringType := AEntry.Name;
      end;
  end;

  { Methods: walk TRoutineSig list; for virtual/override, register
    vtable slots.  ResolvedEmitName comes pre-mangled from semantic,
    so ImplName is '$' + ResolvedEmitName.  The MethodName used as
    the vtable lookup key is just the unqualified routine name; for
    overloaded methods the mangled suffix is included in
    ResolvedEmitName but the lookup-key dance is left to a follow-up
    (overloaded class methods are not in the 6c-B happy path). }
  for I := 0 to AEntry.Methods.Count - 1 do
  begin
    RegisterClassMethod(RT, TRoutineSig(AEntry.Methods.Items[I]));
    if ASemantic <> nil then
    begin
      MDecl := SynthesiseMethodDecl(
        TRoutineSig(AEntry.Methods.Items[I]), AUnitName, ATable, ASemantic);
      { A method's decl must name its owner, exactly as the from-source
        decl does (uSemantic.AnalyseTypeDecls).  An empty OwnerTypeName is
        how a free routine looks, and arm64's statement-call path dropped
        Self for an inherited method imported from a cached .bif. }
      MDecl.OwnerTypeName := AEntry.Name;
      ASemantic.NameOverloadSlot(RT, MDecl);
      { an itab thunk dispatching through the slot needs the result type }
      if (MDecl.VTableSlot >= 0) and not MDecl.IsConstructor then
        RT.SetVTableRetType(MDecl.VTableSlot, MDecl.ResolvedReturnType);
      ATable.OwnImportedDecl(MDecl);
      ASemantic.RegisterImportedMethod(AEntry.Name, MDecl);
    end;
  end;

  { Interface implements list — names are 'Unit.Type' (cross-unit) or
    just 'Type' (local). }
  SetImportedBody(nil, ASemantic);
  for I := 0 to AEntry.Implements.Count - 1 do
  begin
    ParentName := AEntry.Implements.Strings[I];
    { '$builtin.IHas<ua.TRec>' is how the writer marks a name it has no unit
      for.  A unit's name before the interface's says which of two of one
      name is meant, so it stays; an instance ('IHas<Int>') may have to be
      made here. }
    if Pos('$builtin.', ParentName) = 0 then
      ParentName := StrCopyTail(ParentName, 9);
    Intf := ResolveImportTypeName(ParentName, ATable, ASemantic);
    if (Intf = nil) and (Pos('<', ParentName) < 0) then
      Intf := ResolveImportTypeName(StripUnitQualifier(ParentName), ATable,
        ASemantic);
    if Intf is TInterfaceTypeDesc then
    begin
      RT.AddImplements(TInterfaceTypeDesc(Intf));
      if ASemantic <> nil then
        ASemantic.BindIntfMethods(RT, TInterfaceTypeDesc(Intf), Problem);
    end;
  end;

  SetImportedBody(RT, ASemantic);

  { Properties. }
  ImportProperties(RT, ClassDef.Properties, ClassDef.Methods, ATable,
    AUnitName, AEntry.Name, ASemantic);

  { Class attributes.  uSemanticExport currently copies the raw
    attribute names ('Threaded', not 'ThreadedAttribute') — but
    AddClassAttribute downstream wants the resolved-name form.
    For now, append the literal 'Attribute' suffix when missing;
    this works for the common Delphi-style attribute convention
    and matches what the symbol table receives from semantic.
    A cleaner fix is to have uSemanticExport copy resolved names
    out of the source TRecordTypeDesc.ClassAttributes — left as
    an audit item. }
  for I := 0 to AEntry.Attributes.Count - 1 do
  begin
    ParentName := AEntry.Attributes.Strings[I];
    if (Length(ParentName) < 9) or
       (Copy(ParentName, Length(ParentName) - 8, 9) <> 'Attribute') then
      ParentName := ParentName + 'Attribute';
    RT.AddClassAttribute(ParentName);
  end;
  RT.MembersPending := False;

  finally
    GNestedTypeOwner := SavedOwner;
    SetImportedBody(Body, ASemantic);
  end;
end;

function OpenRecord(AEntry: TTypeEntry; ATable: TSymbolTable;
                     const AUnitName: string;
                     ASemantic: TSemanticAnalyser = nil): TRecordTypeDesc;
var
  RecDef:   TRecordTypeDef;
  RecDesc:  TRecordTypeDesc;
  Sym:      TSymbol;
  SavedOwner: string;
  Body: TRecordTypeDesc;
begin
  Result := nil;
  RecDef  := TRecordTypeDef(AEntry.Def);

  { Scope this entry's own members — see OpenClass. }
  SavedOwner := GNestedTypeOwner;
  GNestedTypeOwner := AEntry.Name;
  Body := SetImportedBody(nil, ASemantic);
  try

  Sym := ATable.Lookup(AEntry.Name);
  if (Sym <> nil) and (Sym.Kind = skType) and (Sym.TypeDesc is TRecordTypeDesc) then
    RecDesc := TRecordTypeDesc(Sym.TypeDesc)
  else
  begin
    RecDesc := ATable.NewRecordType(AEntry.Name);
    Sym := TSymbol.Create(AEntry.Name, skType, RecDesc);
    Sym.OwningUnit := AUnitName;
    if not ATable.Define(Sym) then
    begin
      Sym.Free();
      Exit;
    end;
  end;
  RecDesc.IsPacked := RecDef.IsPacked;

  SetImportedBody(RecDesc, ASemantic);
  { Nested `type` section, BEFORE own fields — see the class path. }
  RegisterImportedNestedTypes(RecDesc, RecDef.NestedTypeDecls,
    ATable, AUnitName, ASemantic);

  { record-level `static const` declarations — reachable bare and qualified. }
  RegisterImportedTypeConsts(RecDesc, RecDef.ConstDecls, ATable, AUnitName,
    ASemantic);

  Result := RecDesc;
  finally
    GNestedTypeOwner := SavedOwner;
    SetImportedBody(Body, ASemantic);
  end;
end;

{ The members of a record that OpenRecord opened. }
procedure FillRecord(AEntry: TTypeEntry; ARecDesc: TRecordTypeDesc;
                     ATable: TSymbolTable; const AUnitName: string;
                     ASemantic: TSemanticAnalyser = nil);
var
  RecDef:   TRecordTypeDef;
  RecDesc:  TRecordTypeDesc;
  I, J:     Int;
  FldDecl:  TFieldDecl;
  FldType:  TTypeDesc;
  MDecl:    TMethodDecl;
  SavedOwner: string;
  Body: TRecordTypeDesc;
begin
  RecDef := TRecordTypeDef(AEntry.Def);
  RecDesc := ARecDesc;
  SavedOwner := GNestedTypeOwner;
  GNestedTypeOwner := AEntry.Name;
  Body := SetImportedBody(RecDesc, ASemantic);
  try

  for I := 0 to RecDef.Fields.Count - 1 do
  begin
    FldDecl := TFieldDecl(RecDef.Fields.Items[I]);
    FldType := ResolveImportTypeName(FldDecl.TypeName, ATable, ASemantic);
    if FldType = nil then
      { Nested types are registered qualified only. }
      FldType := ResolveImportTypeName(AEntry.Name + '.' + FldDecl.TypeName,
        ATable, ASemantic);
    if FldType = nil then
      raise EImportError.CreateFmt(
        'Record %s field type %s unresolved',
        [AEntry.Name, FldDecl.TypeName]);
    if FldDecl.IsClassVar then
      { record-level `static var`: shared global, not an instance field. }
      RegisterImportedClassVar(RecDesc, FldDecl, FldType, ATable, AUnitName)
    else
      for J := 0 to FldDecl.Names.Count - 1 do
      begin
        RecDesc.AddField(FldDecl.Names.Strings[J], FldType);
        RecDesc.FindField(FldDecl.Names.Strings[J]).IsWeak       := FldDecl.IsWeak;
        RecDesc.FindField(FldDecl.Names.Strings[J]).IsUnretained := FldDecl.IsUnretained;
        RecDesc.FindField(FldDecl.Names.Strings[J]).Visibility    := FldDecl.Visibility;
        RecDesc.FindField(FldDecl.Names.Strings[J]).DeclaringUnit := AUnitName;
        RecDesc.FindField(FldDecl.Names.Strings[J]).DeclaringType := AEntry.Name;
      end;
  end;

  RecDesc.FieldsPending := False;

  { Record properties (v26) }
  ImportProperties(RecDesc, RecDef.Properties, RecDef.Methods, ATable,
    AUnitName, AEntry.Name, ASemantic);

  { Record METHODS (instance and static — e.g. TUuid.RandomUuid): register
    the synthesised decls so call sites against the cached interface resolve,
    mirroring the class path.  Without this every record method silently
    vanished on a warm-cache import and callers failed with
    "Type 'X' has no method 'M'" (BUG-043 follow-on). }
  for I := 0 to AEntry.Methods.Count - 1 do
    if ASemantic <> nil then
    begin
      MDecl := SynthesiseMethodDecl(
        TRoutineSig(AEntry.Methods.Items[I]), AUnitName, ATable, ASemantic);
      { The receiver of a RECORD method is the record's ADDRESS, not a class
        instance pointer — codegen keys that on IsRecordMethod, which the
        sig does not carry (the import context knows the owner is a record). }
      MDecl.IsRecordMethod := True;
      MDecl.OwnerTypeName := AEntry.Name;
      ATable.OwnImportedDecl(MDecl);
      ASemantic.RegisterImportedMethod(AEntry.Name, MDecl);
    end;

  finally
    GNestedTypeOwner := SavedOwner;
    SetImportedBody(Body, ASemantic);
  end;
end;

{ A procedural type, without its parameters and result, which may be of a type
  that comes later in the unit: FillProcType adds them. }
procedure RegisterProcType(AEntry: TTypeEntry; ATable: TSymbolTable;
                           const AUnitName: string);
var
  Def:       TProceduralTypeDef;
  ProcDesc:  TProceduralTypeDesc;
  Sym:       TSymbol;
begin
  Def      := TProceduralTypeDef(AEntry.Def);
  ProcDesc := ATable.NewProceduralType(AEntry.Name);
  ProcDesc.IsMethodPtr := Def.IsMethodPtr;
  { 'reference to' closures: without this flag the imported type is a plain
    procedural pointer — anon-method arguments then fail overload scoring
    and the 16-byte fat-value ABI is lost (BUG-043 follow-on). }
  ProcDesc.IsReference := Def.IsReference;
  ProcDesc.CallingConv := Def.CallingConv;
  Sym := TSymbol.Create(AEntry.Name, skType, ProcDesc);
  Sym.OwningUnit := AUnitName;
  DefineImportedType(Sym, ATable, AUnitName);
end;

procedure FillProcType(AEntry: TTypeEntry; ProcDesc: TProceduralTypeDesc;
                       ATable: TSymbolTable; ASemantic: TSemanticAnalyser);
var
  Def:       TProceduralTypeDef;
  K:         Int;
  MParam:    TMethodParam;
  ParamInfo: TProcParamInfo;
  ParType:   TTypeDesc;
begin
  Def := TProceduralTypeDef(AEntry.Def);
  { Parameter and result types resolve as the source path resolves them,
    instantiating a generic one on demand.  A plain lookup found no
    TAction<TLoaderChoice> (an instance nothing in the importing unit had
    made yet), and the parameter was DROPPED: the warm-cache build saw a
    one-parameter TPickLoader, and assigning a two-parameter closure to it
    failed with "expected 'TPickLoader' but got ''" where a cold build
    compiled. }
  for K := 0 to Def.Params.Count - 1 do
  begin
    MParam  := TMethodParam(Def.Params.Items[K]);
    ParType := ResolveImportTypeName(MParam.TypeName, ATable, ASemantic);
    if ParType <> nil then
    begin
      ParamInfo := TProcParamInfo.Create();
      ParamInfo.Name         := MParam.ParamName;
      ParamInfo.TypeDesc     := ATable.ParamTypeFor(ParType, MParam.IsOpenArray);
      ParamInfo.IsVarParam   := MParam.IsVarParam;
      ParamInfo.IsConstParam := MParam.IsConstParam;
      ProcDesc.Params.Add(ParamInfo);
    end;
  end;
  if Def.IsFunction then
    ProcDesc.ReturnType := ResolveImportTypeName(Def.ReturnTypeName, ATable,
      ASemantic);
end;

procedure RegisterAlias(AEntry: TTypeEntry; ATable: TSymbolTable;
                        const AUnitName: string; ASemantic: TSemanticAnalyser);
var
  AliasDef:   TTypeAliasDef;
  AliasName:  string;
  AliasDesc:  TTypeDesc;
  Sym:        TSymbol;
  K:          Int;
begin
  AliasDef  := TTypeAliasDef(AEntry.Def);
  AliasName := AliasDef.TypeName;
  { which also instantiates a generic base (TContours = TList<TContour>), as
    the source path's alias does }
  AliasDesc := ResolveImportTypeName(AliasName, ATable, ASemantic);
  if AliasDesc = nil then
    raise EImportError.CreateFmt(
      'Type alias %s = %s: base not found', [AEntry.Name, AliasName]);
  { A `type TStd = 1..5;` alias targets the narrowest fitting base int, but the
    declared bounds are compile-time metadata the base type cannot carry.
    Binding the alias straight to the base descriptor dropped them, so a WARM
    --unit-cache rebuild of unchanged source disagreed with a cold one:
    High/Low read the base int's 255/0 instead of 5/1, and array[TStd] was
    rejected as "not a valid array index type" (IsArrayIndex requires the
    flag).  Rebuild the subrange descriptor instead — the .bif already carries
    IsSubrange + both bounds, and the NESTED type importer above already does
    exactly this. }
  if AliasDef.IsSubrange and (AliasDesc <> nil) then
  begin
    { An ENUM-member subrange (type TMid = eB..eC) must come back as an ENUM
      descriptor carrying a copy of the base enum's members, exactly as
      AnalyseTypeDecls builds it on the cold path.  NewSubrangeType would call
      NewType(ABase.Kind, ...), which for tyEnum yields a bare TTypeDesc with
      no Members list at all — every tyEnum path (Ord, Low/High, array index,
      case) would then read an empty enum
      (BUG-20260922-enum-subrange-bif-import-fails). }
    if AliasDesc is TEnumTypeDesc then
      AliasDesc := ATable.NewEnumSubrangeType(AEntry.Name,
        TEnumTypeDesc(AliasDesc), AliasDef.SubrangeLow, AliasDef.SubrangeHigh)
    else
      AliasDesc := ATable.NewSubrangeType(AEntry.Name, AliasDesc,
                                          AliasDef.SubrangeLow,
                                          AliasDef.SubrangeHigh);
  end;
  { A pointer alias (type PPt = ^TPt) is a descriptor of its own named after
    the alias, as AnalyseTypeDecls builds it on the cold path.  The inline
    resolver above returns an anonymous ('') pointer, and a generic instance
    is named from its arguments' descriptor names, so TList<PPt> from a
    cached unit was instantiated as 'TList<>' and failed with "Undeclared
    identifier 'TList<T>'" where a cold build compiled. }
  if (AliasDesc is TPointerTypeDesc) and (AliasDesc.Name = '') then
    AliasDesc.Name := AEntry.Name;
  Sym := TSymbol.Create(AEntry.Name, skType, AliasDesc);
  Sym.OwningUnit := AUnitName;
  DefineImportedType(Sym, ATable, AUnitName);
end;

procedure RegisterTypes(AIface: TUnitInterface; ATable: TSymbolTable;
                        ASemantic: TSemanticAnalyser = nil);
var
  I: Int;
  Entry: TTypeEntry;
  Sym: TSymbol;
  PrevUnit: string;
  RT: TRecordTypeDesc;
  Opened: array of TRecordTypeDesc;  { classes and records, by entry }
  Progress, Left: Boolean;
  Pointers: TObjectList;  { pointer aliases, and what each points at }
  Bases: TStringList;
  Enums: TObjectList;  { the enumerations in the order of the source }
  At: Int;
begin
  SetLength(Opened, AIface.Types.Count);
  Pointers := TObjectList.Create(False);
  Bases := TStringList.Create();
  Enums := TObjectList.Create(False);
  if ASemantic <> nil then
    ASemantic.BeginImportedTypes();
  { Pass 1: pre-register class, record, and interface names, the generics and
    the enumerations, so forward references (field types pointing at later
    types in the same unit) resolve during pass 2. }
  for I := 0 to AIface.Types.Count - 1 do
  begin
    Entry := TTypeEntry(AIface.Types.Items[I]);
    StartEntry(AIface, ATable, Entry.Name);
    if Entry.IsGeneric or (Entry.Def is TGenericInterfaceDef) or
       (Entry.Def is TGenericProcDef) then
    begin
      { Record the declaring unit on class and record templates so allocation sites
        inside cloned method bodies are attributed to the template source. }
      if Entry.Def is TGenericTypeDef then
        TGenericTypeDef(Entry.Def).DefUnitName := AIface.Name;
      if Entry.Def is TGenericRecordDef then
        TGenericRecordDef(Entry.Def).DefUnitName := AIface.Name;
      PrevUnit := ATable.RegisterGeneric(Entry.Name, Entry.Def, AIface.Name);
      if PrevUnit <> '' then
        raise EImportError.Create(
          GenericCollisionMsg('Generic type', Entry.Name, PrevUnit, AIface.Name));
      Continue;
    end;

    if Entry.Def is TEnumTypeDef then
    begin
      At := Enums.Count;
      while (At > 0) and
            (TEnumTypeDef(TTypeEntry(Enums.Items[At - 1]).Def).Place >
             TEnumTypeDef(Entry.Def).Place) do
        At := At - 1;
      Enums.Insert(At, Entry);
    end
    else if Entry.Def is TClassTypeDef then
    begin
      RT := ATable.NewClassType(Entry.Name);
      RT.MembersPending := True;
      Sym := TSymbol.Create(Entry.Name, skType, RT);
      Sym.OwningUnit := AIface.Name;
      DefineImportedType(Sym, ATable, AIface.Name);
    end
    else if Entry.Def is TRecordTypeDef then
    begin
      RT := ATable.NewRecordType(Entry.Name);
      RT.FieldsPending := True;
      Sym := TSymbol.Create(Entry.Name, skType, RT);
      Sym.OwningUnit := AIface.Name;
      DefineImportedType(Sym, ATable, AIface.Name);
    end
    else if Entry.Def is TInterfaceTypeDef then
    begin
      Sym := TSymbol.Create(Entry.Name, skType, ATable.NewInterfaceType(Entry.Name));
      TInterfaceTypeDesc(Sym.TypeDesc).MethodsPending := True;
      Sym.OwningUnit := AIface.Name;
      DefineImportedType(Sym, ATable, AIface.Name);
    end;
  end;

  for I := 0 to Enums.Count - 1 do
  begin
    Entry := TTypeEntry(Enums.Items[I]);
    StartEntry(AIface, ATable, Entry.Name);
    RegisterEnum(Entry, ATable, AIface.Name, ASemantic);
  end;

  { Pass 2: sets, aliases, interfaces and procedural types in full; of a
    class or record what others may ask for.  Its members come after, as in
    the analysis of the source (uSemantic.AnalyseTypeDecls). }
  for I := 0 to AIface.Types.Count - 1 do
  begin
    Entry := TTypeEntry(AIface.Types.Items[I]);
    StartEntry(AIface, ATable, Entry.Name);
    if Entry.IsGeneric or (Entry.Def is TGenericInterfaceDef) or
       (Entry.Def is TGenericProcDef) or (Entry.Def is TEnumTypeDef) then
      Continue;

    if (Entry.Def is TTypeAliasDef) and
       (StrPos('^', TTypeAliasDef(Entry.Def).TypeName) = 0) then
    begin
      { what it points at may come later }
      Sym := TSymbol.Create(Entry.Name, skType,
        ATable.NewPointerType(Entry.Name, nil));
      Sym.OwningUnit := AIface.Name;
      DefineImportedType(Sym, ATable, AIface.Name);
      Pointers.Add(Sym.TypeDesc);
      Bases.Add(StrCopyTail(TTypeAliasDef(Entry.Def).TypeName, 1));
    end
    else if Entry.Def is TSetTypeDef then
      RegisterSet(Entry, ATable, AIface.Name, ASemantic)
    else if Entry.Def is TTypeAliasDef then
      RegisterAlias(Entry, ATable, AIface.Name, ASemantic)
    else if Entry.Def is TInterfaceTypeDef then
      RegisterInterface(Entry, AIface, ATable, ASemantic)
    else if Entry.Def is TClassTypeDef then
      Opened[I] := OpenClass(Entry, ATable, AIface.Name, ASemantic)
    else if Entry.Def is TRecordTypeDef then
      Opened[I] := OpenRecord(Entry, ATable, AIface.Name, ASemantic)
    else if Entry.Def is TProceduralTypeDef then
      RegisterProcType(Entry, ATable, AIface.Name)
    else
      raise EImportError.CreateFmt(
        'Type %s.%s: import of %s not yet implemented',
        [AIface.Name, Entry.Name, Entry.Def.ClassName]);
  end;

  for I := 0 to Pointers.Count - 1 do
    TPointerTypeDesc(Pointers.Items[I]).BaseType :=
      ResolveImportTypeName(Bases.Strings[I], ATable, ASemantic);

  for I := 0 to AIface.Types.Count - 1 do
  begin
    Entry := TTypeEntry(AIface.Types.Items[I]);
    if not (Entry.Def is TProceduralTypeDef) then
      Continue;
    StartEntry(AIface, ATable, Entry.Name);
    Sym := ATable.CurrentScope.LookupLocal(Entry.Name);
    if (Sym <> nil) and (Sym.TypeDesc is TProceduralTypeDesc) then
      FillProcType(Entry, TProceduralTypeDesc(Sym.TypeDesc), ATable, ASemantic);
  end;

  { Pass 3: the members of the records, whose sizes are known then, and of
    each class once its parent has its own. }
  for I := 0 to AIface.Types.Count - 1 do
  begin
    Entry := TTypeEntry(AIface.Types.Items[I]);
    if Opened[I] = nil then
      Continue;
    StartEntry(AIface, ATable, Entry.Name);
    if Entry.Def is TClassTypeDef then
      FillImportedNestedTypes(Opened[I],
        TClassTypeDef(Entry.Def).NestedTypeDecls, ATable,
        AIface.Name, ASemantic)
    else
    begin
      FillImportedNestedTypes(Opened[I],
        TRecordTypeDef(Entry.Def).NestedTypeDecls, ATable,
        AIface.Name, ASemantic);
      FillRecord(Entry, Opened[I], ATable, AIface.Name, ASemantic);
      Opened[I] := nil;
    end;
  end;
  if ASemantic <> nil then
    ASemantic.EndImportedNames();
  repeat
    Progress := False;
    Left := False;
    { the instances that classes derive from }
    if ASemantic <> nil then
      ASemantic.FinishImportedInstances();
    for I := 0 to AIface.Types.Count - 1 do
    begin
      if Opened[I] = nil then
        Continue;
      if (Opened[I].Parent <> nil) and Opened[I].Parent.MembersPending then
      begin
        Left := True;
        Continue;
      end;
      Entry := TTypeEntry(AIface.Types.Items[I]);
      StartEntry(AIface, ATable, Entry.Name);
      FillClass(Entry, Opened[I], ATable, AIface.Name, ASemantic);
      Opened[I] := nil;
      Progress := True;
    end;
    if Left and not Progress then
      raise EImportError.CreateFmt(
        'Unit %s: a class whose ancestors are incomplete', [AIface.Name]);
  until not Progress;
  ATable.DefineImplPrivate := False;
  if GImportUses <> nil then
    GImportUses.FInImpl := False;
end;

{ ----- Const registration --------------------------------------- }

procedure RegisterConsts(AIface: TUnitInterface; ATable: TSymbolTable;
                         ASemantic: TSemanticAnalyser);
var
  I, J: Int;
  Entry: TConstEntry;
  Sym: TSymbol;
  TypeDesc: TTypeDesc;
begin
  for I := 0 to AIface.Consts.Count - 1 do
  begin
    Entry := TConstEntry(AIface.Consts.Items[I]);
    if Entry.Decl.IsArrayConst and (Entry.Decl.ResolvedArrayType <> '') then
    begin
      { an ARRAY const: rebuild exactly what the source path
        (AnalyseArrayConstDecls) defines -- its static-array type, its data
        label in the declaring unit's object, and its elements }
      TypeDesc := ResolveImportTypeName(Entry.Decl.ResolvedArrayType, ATable,
        ASemantic);
      if TypeDesc <> nil then
      begin
        Sym := TSymbol.Create(Entry.Decl.Name, skConstant, TypeDesc);
        Sym.IsGlobal := True;
        Sym.ConstArrayLabel := Entry.Decl.ResolvedEmitName;
        Sym.ConstArray := TStringList.Create();
        for J := 0 to Entry.Decl.ArrayElements.Count - 1 do
          Sym.ConstArray.Add(Entry.Decl.ArrayElements.Strings[J]);
        Sym.OwningUnit := AIface.Name;
        if not ATable.Define(Sym) then
        begin
          ATable.ExtractLocal(Entry.Decl.Name);
          ATable.Define(Sym);
        end;
        Continue;
      end;
    end;
    { also 'set of TEnum', the type of an untyped set constant, and
      'Unit.TEnum', of a unit this one does not use }
    TypeDesc := ResolveImportTypeName(Entry.TypeRef.TypeName, ATable,
      ASemantic);

    { Untyped const: derive a builtin TTypeDesc from the literal kind.
      Matches the shape AnalyseConstDecls registers — see uSemantic. }
    if TypeDesc = nil then
    begin
      if Entry.Decl.IsString then
        TypeDesc := ATable.FindType('string')
      else if Entry.Decl.IsFloat then
        TypeDesc := ATable.FindType('Float64')
      else
        TypeDesc := ATable.FindType('Int32');
    end;

    Sym := TSymbol.Create(Entry.Decl.Name, skConstant, TypeDesc);
    Sym.ConstValue  := Entry.Decl.IntVal;
    Sym.ConstString := Entry.Decl.StrVal;
    Sym.OwningUnit  := AIface.Name;
    if Entry.Decl.ConstSetBytes <> nil then
    begin
      { a set too large for ConstValue is read from its data }
      Sym.IsGlobal := True;
      Sym.ConstSetLabel := Entry.Decl.ResolvedSetEmitName;
      Sym.ConstSetBytes := TStringList.Create();
      for J := 0 to Entry.Decl.ConstSetBytes.Count - 1 do
        Sym.ConstSetBytes.Add(Entry.Decl.ConstSetBytes.Strings[J]);
    end;
    if not ATable.Define(Sym) then
    begin
      { EXPERIMENT (last-wins): on a duplicate name, detach the slot the
        table already holds (kept alive via the per-unit cache for
        qualified access) and store this later unit's symbol instead. }
      ATable.ExtractLocal(Entry.Decl.Name);
      ATable.Define(Sym);
    end;
  end;
end;

{ ----- Var registration ----------------------------------------- }

procedure RegisterVars(AIface: TUnitInterface; ATable: TSymbolTable;
                       ASemantic: TSemanticAnalyser);
var
  I: Int;
  Entry: TVarEntry;
  Sym: TSymbol;
  TypeDesc: TTypeDesc;
begin
  for I := 0 to AIface.Vars.Count - 1 do
  begin
    Entry := TVarEntry(AIface.Vars.Items[I]);
    { ResolveImportTypeName (not the FindType-only ResolveTypeName) so an
      ANONYMOUS array type — 'array[0..2] of string' / 'array of string' — is
      parsed and instantiated via the inline-type path, matching how record
      fields and routine params round-trip (BUG-20260720-unit-iface-static-
      array-bif-roundtrip). }
    TypeDesc := ResolveImportTypeName(Entry.TypeRef.TypeName, ATable, ASemantic);
    if TypeDesc = nil then
      raise EImportError.CreateFmt(
        'Var %s.%s: type %s unresolved',
        [AIface.Name, Entry.Name, Entry.TypeRef.TypeName]);
    Sym := TSymbol.Create(Entry.Name, skVariable, TypeDesc);
    Sym.IsGlobal    := True;
    Sym.IsThreadVar := Entry.IsThreadVar;
    Sym.IsTypedConst := Entry.IsTypedConst;
    Sym.IsWeak := Entry.IsWeak;
    Sym.IsUnretained := Entry.IsUnretained;
    Sym.OwningUnit  := AIface.Name;
    if not ATable.Define(Sym) then
    begin
      { Cross-unit collision (last-wins): detach the slot the table already
        holds — kept alive via the per-unit cache (RegisterUnitIface) for
        qualified access — and store this later unit's symbol instead.
        Mirrors RegisterConsts and the source-path DefineGlobalLastWins. }
      ATable.ExtractLocal(Entry.Name);
      ATable.Define(Sym);
      if ASemantic <> nil then
        ASemantic.NoteContestedGlobal(Entry.Name);
    end;
  end;
end;

{ ----- Routine registration ------------------------------------- }

{ Build a TParamDesc for the symbol table from a cloned TMethodParam.
  Param types must already be registered in ATable (caller imported
  the dep, or it's a builtin). }
{ Resolve an imported parameter's type, honouring the open-array shape.

  For an OPEN ARRAY parameter (`const Parts: array of string`) TypeName names
  the ELEMENT type, not the parameter's own type — so resolving TypeName alone
  yields `string` and the parameter looks scalar.  A call site passing an array
  then matches no overload, and the routine is uncallable from a cached iface
  even though the .bif round-tripped the flag correctly
  (BUG-20260906-openarray-param-bif-roundtrip).  Mirror the source path
  (TSemanticAnalyser.ResolveParamType) and wrap the element type. }
function ResolveImportParamType(AParam: TMethodParam; ATable: TSymbolTable;
                                ASemantic: TSemanticAnalyser): TTypeDesc;
begin
  { Generic-aware resolution so an instance param type (e.g.
    'TList<TArchiveMember>') resolves rather than leaving TypeDesc nil. }
  Result := ResolveImportTypeName(AParam.TypeName, ATable, ASemantic);
  if AParam.IsOpenArray and (Result <> nil) then
    Result := ATable.NewOpenArrayType(Result);
end;

function BuildParamDesc(AParam: TMethodParam; ATable: TSymbolTable;
                        ASemantic: TSemanticAnalyser = nil): TParamDesc;
begin
  Result := TParamDesc.Create();
  Result.Name     := AParam.ParamName;
  Result.IsConst  := AParam.IsConstParam;
  Result.IsVar    := AParam.IsVarParam;
  Result.TypeDesc := ResolveImportParamType(AParam, ATable, ASemantic);
end;

{ Synthesise a TMethodDecl from a TRoutineSig + its return-type
  qual-ref, sufficient for downstream call-site analysis: param
  list with ResolvedType set, ResolvedReturnType, ResolvedEmitName,
  IsOverload.  Body stays nil.  AOwningUnit is the iface's unit name
  — combined with the routine's bare Name through UnitSymName
  to produce ResolvedEmitName, so the call site emits the same global
  symbol the exporting unit defines. }
function SynthesiseMethodDecl(ASig: TRoutineSig;
                              const AOwningUnit: string;
                              ATable: TSymbolTable;
                              ASemantic: TSemanticAnalyser = nil): TMethodDecl;
var
  J:     Int;
  Param: TMethodParam;
  PSyn:  TMethodParam;
begin
  Result := TMethodDecl.Create();
  Result.Name           := ASig.Name;
  Result.OwningUnit     := AOwningUnit;
  Result.ReturnTypeName := ASig.ReturnType.TypeName;
  Result.ResolvedReturnType :=
    ResolveImportTypeName(ASig.ReturnType.TypeName, ATable, ASemantic);
  if ASig.ResolvedEmitName <> '' then
    Result.ResolvedEmitName := ASig.ResolvedEmitName
  else
    Result.ResolvedEmitName := UnitSymName(AOwningUnit, ASig.Name);
  { Carry external-name linkage: a free routine declared `external name 'x'`
    has no Blaise wrapper symbol, so the call site must link to the C name.
    Without these the codegen falls back to NativeMangle(ResolvedEmitName) — the
    non-existent 'Unit_Name' — and a caller built against the cached .bif fails
    to link (undefined symbol).  See WriteRoutines (IFACE v9). }
  Result.IsExternal   := ASig.IsExternal;
  Result.IsVarArgs    := ASig.IsVarArgs;
  Result.ExternalName := ASig.ExternalName;
  { Propagate the vtable-dispatch facts.  Without these, a call to a virtual
    method resolved from a cached .bif keeps VTableSlot = -1 (the TMethodDecl
    default) and codegen emits a DIRECT call to the base/abstract symbol
    instead of a vtable dispatch — e.g. an incremental rebuild miscompiles
    Driver.CreateUnitCodeGen into a call to the abstract TBackendDriver stub,
    aborting at run time.  The .bif already carries these (EncodeMethodSig). }
  Result.VTableSlot := ASig.VTableSlot;
  Result.IsVirtual  := ASig.IsVirtual;
  Result.IsOverride := ASig.IsOverride;
  { Carry static-ness so the semantic pass's TypeName.StaticMethod() resolution
    (which checks MDecl.IsStatic) succeeds for a method imported from a .bif. }
  Result.IsStatic   := ASig.IsStatic;
  Result.IsConstructor := ASig.IsConstructor;
  { Carry the `overload` directive so ResolveMethodOverload's hiding walk treats
    an imported overload as overloadable — otherwise an overload set split
    across an imported class and its ancestor is truncated to the derived level. }
  Result.IsOverload := ASig.IsOverload;
  { Carry operator-ness: operator resolution only considers methods flagged
    IsOperator with the matching OperatorKind. }
  Result.IsOperator   := ASig.IsOperator;
  Result.OperatorKind := ASig.OperatorKind;
  { Carry visibility so cross-unit private/protected method access is enforced. }
  Result.Visibility := ASig.Visibility;
  { Carry a generic method's type parameters.  Without them the method looks
    ordinary to ResolveMethodOverload, which then scores the call against
    params of the unresolved type T: a call relying on type-argument
    inference was "No matching overload" on a warm rebuild while the cold
    build compiled. }
  if ASig.TypeParams <> nil then
  begin
    Result.TypeParams := TStringList.Create();
    Result.TypeParams.AddStrings(ASig.TypeParams);
    if ASig.TypeParamConstraints <> nil then
    begin
      Result.TypeParamConstraints := TStringList.Create();
      Result.TypeParamConstraints.AddStrings(ASig.TypeParamConstraints);
    end;
  end;
  for J := 0 to ASig.Params.Count - 1 do
  begin
    Param := TMethodParam(ASig.Params.Items[J]);
    PSyn := TMethodParam.Create();
    PSyn.ParamName    := Param.ParamName;
    PSyn.TypeName     := Param.TypeName;
    PSyn.IsVarParam   := Param.IsVarParam;
    PSyn.IsConstParam := Param.IsConstParam;
    PSyn.IsOpenArray  := Param.IsOpenArray;
    PSyn.HasDefault   := Param.HasDefault;
    { Carry the default-value expression through so call sites that omit
      the trailing arguments can synthesise them (AppendDefaultArgs).  The
      .bif round-trips the literal/ident default expression; ownership of
      the cloned node passes to PSyn. }
    PSyn.DefaultValue := Param.DefaultValue;
    Param.DefaultValue := nil;
    { Resolve the param type, including generic instances such as
      'TList<TArchiveMember>' — a plain symbol Lookup cannot, so without the
      generic-aware resolver the param's ResolvedType stays nil and the
      call-site overload scorer rejects every candidate.  Open-array params
      are wrapped, not resolved bare — see ResolveImportParamType. }
    PSyn.ResolvedType := ResolveImportParamType(Param, ATable, ASemantic);
    Result.Params.Add(PSyn);
  end;
end;

procedure RegisterRoutines(AIface: TUnitInterface; ATable: TSymbolTable;
                           ASemantic: TSemanticAnalyser);
var
  I, J: Int;
  Sig: TRoutineSig;
  Sym: TSymbol;
  RetType: TTypeDesc;
  Param: TMethodParam;
  PDesc: TParamDesc;
  MDecl: TMethodDecl;
begin
  for I := 0 to AIface.Routines.Count - 1 do
  begin
    Sig := TRoutineSig(AIface.Routines.Items[I]);

    if Sig.IsFunction then
    begin
      RetType := ResolveImportTypeName(Sig.ReturnType.TypeName, ATable, ASemantic);
      Sym := TSymbol.Create(Sig.Name, skFunction, RetType);
    end
    else
      Sym := TSymbol.Create(Sig.Name, skProcedure, nil);

    Sym.IsOverload := Sig.IsOverload;

    for J := 0 to Sig.Params.Count - 1 do
    begin
      Param := TMethodParam(Sig.Params.Items[J]);
      PDesc := BuildParamDesc(Param, ATable, ASemantic);
      Sym.Params.Add(PDesc);
    end;

    { Build a synthetic TMethodDecl so call-site analysis can resolve
      via FProcIndex.  Owned by the symbol table to outlive imports. }
    if ASemantic <> nil then
    begin
      MDecl := SynthesiseMethodDecl(Sig, AIface.Name, ATable, ASemantic);
      ATable.OwnImportedDecl(MDecl);
      Sym.Decl := MDecl;
      ASemantic.RegisterImportedRoutine(Sig.Name, MDecl);
    end;

    Sym.OwningUnit := AIface.Name;
    if not ATable.Define(Sym) then
    begin
      { Cross-unit collision (last-wins), as for consts and vars: a later
        unit's routine takes the flat slot and the earlier one stays
        reachable as Unit.Name through the per-unit cache.  Overload-marked
        routines on both sides were already chained by Define.  It kept the
        FIRST unit's routine, so a warm build resolved a bare call to a
        different routine than the cold build did. }
      ATable.ExtractLocal(Sym.Name);
      ATable.Define(Sym);
      if ASemantic <> nil then
        ASemantic.NoteShadowedRoutine(Sym.Name);
    end;
  end;
end;

{ ----- Top-level ------------------------------------------------ }

{ The visibility a cached unit recorded for generic method AMethod of type
  AOwner: the GENROUT payload carries no visibility, the TYPE block's method
  signature does. }
function GenericMethodVisibility(AIface: TUnitInterface;
  const AOwner, AMethod: string): TMemberVisibility;
var
  I, J: Int;
  E: TTypeEntry;
  Sig: TRoutineSig;
begin
  Result := mvPublic;
  for I := 0 to AIface.Types.Count - 1 do
  begin
    E := TTypeEntry(AIface.Types.Items[I]);
    if not SameText(E.Name, AOwner) or (E.Methods = nil) then Continue;
    for J := 0 to E.Methods.Count - 1 do
    begin
      Sig := TRoutineSig(E.Methods.Items[J]);
      if SameText(Sig.Name, AMethod) and (Sig.TypeParams <> nil) then
        Exit(Sig.Visibility);
    end;
  end;
end;

procedure RegisterGenericRoutines(AIface: TUnitInterface; ATable: TSymbolTable;
                                  ASemantic: TSemanticAnalyser);
var
  I: Int;
  G: TGenericBody;
  PrevUnit: string;
  Dot: Int;
begin
  for I := 0 to AIface.GenericBodies.Count - 1 do
  begin
    G := TGenericBody(AIface.GenericBodies.Items[I]);
    if G.IsType then Continue;
    if G.MethodDecl = nil then Continue;
    { 'Owner.Method': a generic method of a non-generic class or record }
    Dot := StrPos('.', G.Name);
    if Dot >= 0 then
    begin
      if ASemantic <> nil then
      begin
        G.MethodDecl.Visibility := GenericMethodVisibility(AIface,
          StrHead(G.Name, Dot), G.MethodDecl.Name);
        ASemantic.RegisterImportedGenericMethod(StrHead(G.Name, Dot),
          G.MethodDecl, AIface.Name);
      end;
      Continue;
    end;
    PrevUnit := ATable.RegisterGenericRoutine(G.Name, G.MethodDecl, AIface.Name);
    if AIface.ImplNames.IndexOf(G.Name) >= 0 then
      ATable.NotePrivateGeneric(G.Name);
    if PrevUnit <> '' then
      raise EImportError.Create(
        GenericCollisionMsg('Generic routine', G.Name, PrevUnit, AIface.Name));
  end;
end;

procedure LinkUnitGeneric(const AKey, AUnit: string; ATable: TSymbolTable);
var
  Prev, Kind: string;
begin
  Prev := ATable.LinkGeneric(AKey, AUnit);
  if Prev = '' then
    Exit;
  if StrAt(AKey, 0) = Ord('T') then
    Kind := 'Generic type'
  else
    Kind := 'Generic routine';
  raise EImportError.Create(
    GenericCollisionMsg(Kind, StrCopyTail(AKey, 1), Prev, AUnit));
end;

procedure ImportUnitInterface(AIface: TUnitInterface;
                              ATable: TSymbolTable;
                              ASemantic: TSemanticAnalyser = nil);
var
  I: Int;
  Saved: string;
  Provider: TUsesChainProvider;
begin
  { Belt-and-braces: even though each Register* now sets OwningUnit
    on its created TSymbols explicitly (task #44 step 1), also set
    the table's auto-tag context so any helper that grows a new
    Define site picks up OwningUnit by default.  Restored on exit. }
  Saved := ATable.DefineOwningUnit;
  ATable.DefineOwningUnit := AIface.Name;
  Provider := ATable.UsesChainProvider;
  if ASemantic <> nil then
  begin
    GImportUses := TImportUses.Create(AIface, ATable, ASemantic);
    ATable.UsesChainProvider := GImportUses;
  end;
  { the names were judged when the unit was compiled }
  ATable.SuppressVisibility := ATable.SuppressVisibility + 1;
  try
    for I := 0 to AIface.GenericNames.Count - 1 do
      LinkUnitGeneric(AIface.GenericNames.Strings[I], AIface.Name, ATable);
    RegisterTypes  (AIface, ATable, ASemantic);
    RegisterConsts (AIface, ATable, ASemantic);
    RegisterVars   (AIface, ATable, ASemantic);
    RegisterRoutines(AIface, ATable, ASemantic);
    RegisterGenericRoutines(AIface, ATable, ASemantic);
  finally
    ATable.SuppressVisibility := ATable.SuppressVisibility - 1;
    ATable.UsesChainProvider := Provider;
    GImportUses := nil;
    ATable.DefineOwningUnit := Saved;
  end;
end;

end.
