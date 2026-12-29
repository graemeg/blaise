{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Andrew Haines
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ uSemanticExport — produces a self-contained TUnitInterface from a
  source TUnit that has already had uSemantic.AnalyseUnit run on it.

  Pipeline position:
    uUnitLoader.LoadOne  → parsed TUnit
    uSemantic.AnalyseUnit → TUnit + populated TSymbolTable
    uSemanticExport.Export → TUnitInterface (this unit)

  After Export returns, the caller may free the source TUnit; the
  returned TUnitInterface is self-contained.  See uUnitInterface
  unit header for the full discipline.

  Phase 2 scope (current): structural carry-over.
    - Name / SourceFile / UsedUnits
    - Interface-section type declarations  → TTypeEntry (Def cloned)
    - Interface-section const declarations → TConstEntry
    - Interface-section free routines      → TRoutineSig

  Phase 3+ scope (not yet):
    - InstanceSize / VTableLayout / class-method export
    - Inline-body extraction (impl-side body paired with intf sig)
    - Generic-body extraction
    - Cross-unit type-ref resolution against ADeps
    - Forward-declared class impl-side completion }

unit uSemanticExport;

interface

uses
  Classes, Contnrs, uAST, uSymbolTable, uUnitInterface, uCompilerId,
  uUnitInterfaceIO, blaise.codegen, blaise.codegen.target;

{ Build a TUnitInterface from AUnit.  AUnit must have been semantically
  analysed already.  ADeps holds the already-exported interfaces of
  every unit listed in AUnit's interface uses clause, in any order.

  ASymbolTable is optional.  Pass the table populated by
  TSemanticAnalyser.AnalyseUnitForExport(AUnit) when you want
  VTableSlot / InstanceSize / resolved type info to flow into the
  produced TUnitInterface.  Pass nil to skip — the artifact still
  builds, just without semantic-derived fields. }
function ExportUnitInterface(AUnit:        TUnit;
                             ADeps:        TObjectList;
                             ASymbolTable: TSymbolTable = nil)
                             : TUnitInterface;

implementation

uses
  SysUtils, uStrCompat;

{ An inline static-array type spelled in the source -- array[0..N - 1] of
  Byte -- as the analysed type's own name, which NewStaticArrayType spells
  with LITERAL bounds (array[0..3] of Byte).  The importer parses the bounds
  as integers and has no constants in scope at that point, so a bound
  written as a constant expression made every warm rebuild of the declaring
  unit fail ("'N_SIZE-1' is not a valid integer value").  Any other type
  name is returned unchanged. }
function ExportTypeSpelling(const ATypeName: string; ATD: TTypeDesc): string;
begin
  Result := ATypeName;
  if ATD = nil then
    Exit;
  if (ATD.Kind = tyStaticArray) and
     SameText(Copy(ATypeName, 0, 6), 'array[') and
     SameText(Copy(ATD.Name, 0, 6), 'array[') then
  begin
    Result := ATD.Name;
    if ATD.IndexKey <> '' then
      Result := ATD.IndexKey;
  end
  { A generic instance, dynamic array, pointer or set is exported under its
    canonical name, whose unit-qualified arguments (TList<ub.TOutcome>) say
    which same-named type the declaring unit meant; the importer's own
    scope may resolve the bare spelling to another unit's
    (BUG-20261103-generic-arg-same-name-cross-unit). }
  else if (Pos('<', ATypeName) >= 0) and (Pos('<', ATD.Name) >= 0) then
    Result := ATD.Name
  else if (ATD.Kind = tyDynArray) and SameText(Copy(ATypeName, 0, 9), 'array of ') and
     SameText(Copy(ATD.Name, 0, 9), 'array of ') then
  begin
    Result := ATD.Name;
    if ATD.IndexKey <> '' then
      Result := ATD.IndexKey;
  end;
end;

{ Rewrite the cloned field list's inline array types (see ExportTypeSpelling);
  ASrc is the analysed source list, AClone its parallel copy. }
procedure CanonicaliseFieldTypes(ASrc, AClone: TObjectList);
var
  I: Int;
begin
  if (ASrc = nil) or (AClone = nil) or (ASrc.Count <> AClone.Count) then Exit;
  for I := 0 to ASrc.Count - 1 do
    TFieldDecl(AClone.Items[I]).TypeName := ExportTypeSpelling(
      TFieldDecl(ASrc.Items[I]).TypeName, TFieldDecl(ASrc.Items[I]).ResolvedType);
end;

{ The enumeration of the subrange ADesc, qualified when it is another unit's
  than AUnit, which may declare one of that name as well. }
function HostSpelling(ADesc: TEnumTypeDesc; const AUnit: string): string;
var
  Host: TEnumTypeDesc;
begin
  Host := ADesc.Host();
  Result := Host.Name;
  if (Host.OwningUnit <> '') and not SameText(Host.OwningUnit, AUnit) then
    Result := Host.OwningUnit + '.' + Result;
end;

{ The same for a class's or record's nested types: the target of an alias and
  the fields of a record. }
procedure CanonicaliseNestedTypes(ASrc, AClone: TObjectList;
  const AUnit: string);
var
  I: Int;
  Src, Copy: TTypeDecl;
begin
  if (ASrc = nil) or (AClone = nil) or (ASrc.Count <> AClone.Count) then Exit;
  for I := 0 to ASrc.Count - 1 do
  begin
    Src := TTypeDecl(ASrc.Items[I]);
    Copy := TTypeDecl(AClone.Items[I]);
    if (Src.Def is TTypeAliasDef) and TTypeAliasDef(Src.Def).IsSubrange and
       (TTypeDesc(Src.ResolvedDesc) is TEnumTypeDesc) then
      TTypeAliasDef(Copy.Def).TypeName := HostSpelling(
        TEnumTypeDesc(Src.ResolvedDesc), AUnit)
    else if Src.Def is TTypeAliasDef then
      TTypeAliasDef(Copy.Def).TypeName := ExportTypeSpelling(
        TTypeAliasDef(Src.Def).TypeName, TTypeDesc(Src.ResolvedDesc))
    else if Src.Def is TRecordTypeDef then
      CanonicaliseFieldTypes(TRecordTypeDef(Src.Def).Fields,
        TRecordTypeDef(Copy.Def).Fields);
  end;
end;

{ Rewrite the cloned property list's types under their canonical names
  (see ExportTypeSpelling), from ADesc's analysed properties: a property
  typed TList<TFrame> over the unit's own record was exported as spelt,
  which an importer cannot resolve, and S.Frames.Count crashed the
  compiler (BUG-20261104-generic-property-type-from-unit-cache). }
procedure CanonicalisePropertyTypes(AClone: TObjectList; ADesc: TTypeDesc);
var
  I: Int;
  P: TPropertyDecl;
  Info: TPropertyInfo;
begin
  if (AClone = nil) or (ADesc = nil) then Exit;
  for I := 0 to AClone.Count - 1 do
  begin
    P := TPropertyDecl(AClone.Items[I]);
    Info := nil;
    if ADesc is TRecordTypeDesc then
      Info := TRecordTypeDesc(ADesc).FindProperty(P.Name)
    else if ADesc is TInterfaceTypeDesc then
      Info := TInterfaceTypeDesc(ADesc).FindProperty(P.Name);
    if Info = nil then Continue;
    P.TypeName := ExportTypeSpelling(P.TypeName, Info.TypeDesc);
    if P.IndexTypeName <> '' then
      P.IndexTypeName := ExportTypeSpelling(P.IndexTypeName, Info.IndexTypeDesc);
  end;
end;

{ ----- Type-reference resolution ---------------------------------

  Given a type name appearing in a declaration, figure out which unit
  owns it.  Search order:
    1. The unit currently being exported (local types take precedence)
    2. The supplied dependencies
    3. Fall back to '$builtin'

  This is intentionally name-based for Phase 2 — no TTypeDesc
  introspection.  Good enough to populate TQualTypeRef correctly for
  the common cases; classes that need full resolution against
  TSymbolTable will revisit this in Phase 3. }

function ResolveTypeRef(const ATypeName: string;
                        AIface:          TUnitInterface;
                        ADeps:           TObjectList)
                        : TQualTypeRef;
var
  I: Int;
begin
  if ATypeName = '' then
  begin
    Result := MakeQualRef('', '');
    Exit;
  end;

  if AIface.FindType(ATypeName) <> nil then
  begin
    Result := MakeLocalRef(ATypeName);
    Exit;
  end;

  if ADeps <> nil then
    for I := 0 to ADeps.Count - 1 do
      if TUnitInterface(ADeps.Items[I]).FindType(ATypeName) <> nil then
      begin
        Result := MakeQualRef(TUnitInterface(ADeps.Items[I]).Name, ATypeName);
        Exit;
      end;

  Result := MakeBuiltinRef(ATypeName);
end;

{ ----- Per-declaration builders ---------------------------------- }

{ Populate the class-specific fields of a TTypeEntry from its
  TClassTypeDef.  Parent and implements references are resolved
  against ADeps (and the in-progress AIface for forward-references
  inside the same unit).  Methods are exported as TRoutineSig — no
  bodies; downstream consumers re-emit them from the class
  declaration when instantiating the class. }
procedure PopulateClassEntry(AEntry:       TTypeEntry;
                             ASrc:         TClassTypeDef;
                             AIface:       TUnitInterface;
                             ADeps:        TObjectList;
                             ASymbolTable: TSymbolTable);
var
  I:        Int;
  M:        TMethodDecl;
  Sig:      TRoutineSig;
  IRef:     TQualTypeRef;
  TypeDesc: TTypeDesc;
begin
  AEntry.ParentClass := ResolveTypeRef(ASrc.ParentName, AIface, ADeps);

  for I := 0 to ASrc.ImplementsNames.Count - 1 do
  begin
    IRef := ResolveTypeRef(ASrc.ImplementsNames.Strings[I], AIface, ADeps);
    if IRef.UnitName = '' then
      AEntry.Implements.Add(IRef.TypeName)
    else
      AEntry.Implements.Add(IRef.UnitName + '.' + IRef.TypeName);
  end;

  for I := 0 to ASrc.Attributes.Count - 1 do
    AEntry.Attributes.Add(ASrc.Attributes.Strings[I]);

  for I := 0 to ASrc.Methods.Count - 1 do
  begin
    M   := TMethodDecl(ASrc.Methods.Items[I]);
    Sig := BuildRoutineSig(M, AIface, ADeps);
    AEntry.Methods.Add(Sig);
  end;

  { InstanceSize — read the resolved TRecordTypeDesc from the
    symbol table.  Without a symbol table (parse-only export) this
    stays 0. }
  if ASymbolTable <> nil then
  begin
    TypeDesc := ASymbolTable.FindType(AEntry.Name);
    if (TypeDesc <> nil) and (TypeDesc is TRecordTypeDesc) then
      AEntry.InstanceSize := TRecordTypeDesc(TypeDesc).TotalSize();
  end;

  { VTableLayout: TRoutineSig.VTableSlot is populated by
    BuildRoutineSig from the source TMethodDecl.  Pre-semantic every
    slot is -1; once AnalyseUnitForExport has run, slot indices are
    filled in. }
end;

procedure PopulateRecordMethods(AEntry: TTypeEntry;
                                ASrc:   TRecordTypeDef;
                                AIface: TUnitInterface;
                                ADeps:  TObjectList);
var
  I:   Int;
  M:   TMethodDecl;
  Sig: TRoutineSig;
begin
  for I := 0 to ASrc.Methods.Count - 1 do
  begin
    M   := TMethodDecl(ASrc.Methods.Items[I]);
    Sig := BuildRoutineSig(M, AIface, ADeps);
    AEntry.Methods.Add(Sig);
  end;
end;

{ Locate the enum declared in this interface that has AMember as a member.
  Returns its entry name in ATypeName and the member's ordinal in AOrdinal;
  False when no exported enum declares that member.  The base enum of an
  enum-member subrange is always declared BEFORE the subrange in the same
  interface section, so by the time the subrange's entry is built its enum
  entry is already in AIface. }
function FindEnumMemberOwner(AIface: TUnitInterface;
                             const AMember: string;
                             out ATypeName: string;
                             out AOrdinal: Int64): Boolean;
var
  I, J: Int;
  E:    TTypeEntry;
  ED:   TEnumTypeDef;
begin
  Result    := False;
  ATypeName := '';
  AOrdinal  := 0;
  if AIface = nil then Exit;
  for I := 0 to AIface.Types.Count - 1 do
  begin
    E := TTypeEntry(AIface.Types.Items[I]);
    if not (E.Def is TEnumTypeDef) then Continue;
    ED := TEnumTypeDef(E.Def);
    for J := 0 to ED.Members.Count - 1 do
      if SameText(ED.Members.Strings[J], AMember) then
      begin
        ATypeName := E.Name;
        AOrdinal  := ED.OrdinalAt(J);
        Exit(True);
      end;
  end;
end;

{ Give an enum-member subrange alias entry a RESOLVED base: the base enum's
  name in TypeName and the members' ordinals as the bounds.  A no-op for every
  other alias form, and for a subrange whose base is not an enum exported by
  this same interface (the cold path diagnoses those).

  ADesc, the analysed subrange, says which enumeration the bounds belong to: a
  bound may be qualified (TEn.eB), name a member that several enumerations
  declare, or belong to an enumeration of another unit.  Without it (nil: the
  analyser has not run) the member names are looked up in the exported ENUM
  entries, which keeps the .bif writer usable from a parse-only path. }
procedure ResolveEnumSubrangeAliasForExport(AEntry: TTypeEntry;
                                            AIface: TUnitInterface;
                                            ADesc: TTypeDesc);
var
  AliasDef: TTypeAliasDef;
  LoName, HiName: string;
  LoOrd,  HiOrd:  Int64;
begin
  if not (AEntry.Def is TTypeAliasDef) then Exit;
  AliasDef := TTypeAliasDef(AEntry.Def);
  if not AliasDef.IsSubrange then Exit;
  if (ADesc is TEnumTypeDesc) and ADesc.IsSubrange then
  begin
    AliasDef.TypeName     := HostSpelling(TEnumTypeDesc(ADesc), AIface.Name);
    AliasDef.SubrangeLow  := ADesc.SubrangeLow;
    AliasDef.SubrangeHigh := ADesc.SubrangeHigh;
    Exit;
  end;
  { Only the enum-member form: the integer form already carries a base name
    and has round-tripped since .bif v8. }
  if AliasDef.SubrangeLowName = '' then Exit;
  if AliasDef.TypeName <> '' then Exit;

  if not FindEnumMemberOwner(AIface, AliasDef.SubrangeLowName, LoName, LoOrd) then
    Exit;
  if not FindEnumMemberOwner(AIface, AliasDef.SubrangeHighName, HiName, HiOrd) then
    Exit;
  { Bounds from two different enums, or descending, are cold-path errors —
    leave the entry unresolved rather than encode something incoherent. }
  if not SameText(LoName, HiName) then Exit;
  if HiOrd < LoOrd then Exit;

  AliasDef.TypeName     := LoName;
  AliasDef.SubrangeLow  := LoOrd;
  AliasDef.SubrangeHigh := HiOrd;
end;

{ The data label and resolved type of each member array constant of AFrom,
  for its clone ATo: a clone leaves them for its own analysis to make, and an
  exported entry is not analysed again. }
procedure CopyMemberArrayConsts(AFrom, ATo: TASTTypeDef);
var
  I: Int;
  Src, Dst: TObjectList;
begin
  if AFrom is TClassTypeDef then
  begin
    Src := TClassTypeDef(AFrom).ConstDecls;
    Dst := TClassTypeDef(ATo).ConstDecls;
  end
  else if AFrom is TRecordTypeDef then
  begin
    Src := TRecordTypeDef(AFrom).ConstDecls;
    Dst := TRecordTypeDef(ATo).ConstDecls;
  end
  else
    Exit;
  for I := 0 to Src.Count - 1 do
  begin
    TConstDecl(Dst.Items[I]).ResolvedEmitName :=
      TConstDecl(Src.Items[I]).ResolvedEmitName;
    TConstDecl(Dst.Items[I]).ResolvedArrayType :=
      TConstDecl(Src.Items[I]).ResolvedArrayType;
  end;
end;

{ The type text AText of ADecl with each name of ADecl.OtherNames qualified by
  its unit. }
function QualifyOtherUnits(const AText: string; ADecl: TTypeDecl): string;
var
  P, Start, At: Int;
  Name: string;
begin
  if ADecl.OtherNames = nil then
    Exit(AText);
  Result := '';
  P := 0;
  while P < Length(AText) do
  begin
    Start := P;
    while (P < Length(AText)) and IsNameChar(AText[P]) do
      P := P + 1;
    if P = Start then
    begin
      Result := Result + Copy(AText, P, 1);
      P := P + 1;
      Continue;
    end;
    Name := Copy(AText, Start, P - Start);
    At := ADecl.OtherNames.IndexOf(Name);
    { not a member, nor a name with its unit already }
    if (At >= 0) and
       ((Start = 0) or (AText[Start - 1] <> '.') or
        (Start > 1) and (AText[Start - 2] = '.')) then
      Result := Result + ADecl.OtherUnits.Strings[At] + '.';
    Result := Result + Name;
  end;
end;

function BuildTypeEntry(ASrc:         TTypeDecl;
                        AIface:       TUnitInterface;
                        ADeps:        TObjectList;
                        ASymbolTable: TSymbolTable): TTypeEntry;
var
  GenDef:   TGenericTypeDef;
  GenRecDef: TGenericRecordDef;
  AliasDesc: TTypeDesc;
begin
  Result := TTypeEntry.Create();
  Result.Name := ASrc.Name;
  Result.Def  := CloneTypeDef(ASrc.Def);
  CopyMemberArrayConsts(ASrc.Def, Result.Def);
  Result.IsClass   := ASrc.Def is TClassTypeDef;
  { A generic RECORD is a generic too.  Flagging only TGenericTypeDef (the
    generic CLASS form) meant a generic record template declared in a unit
    interface was exported as an ordinary type, so the consumer never
    registered it as a template and reported "Unknown type 'TPair<Integer>'"
    on the cached path (BUG-20260919-clonetypedef-generic-record-in-unit). }
  Result.IsGeneric := (ASrc.Def is TGenericTypeDef) or
                      (ASrc.Def is TGenericRecordDef);

  { An ENUM-MEMBER subrange (type TMid = eB..eC) is the one alias form the
    parser cannot give a base NAME: it leaves TypeName empty and records the
    two member names instead, which the semantic pass resolves to a base enum
    plus ordinals.  The .bif alias record has no slot for those names, so the
    consumer saw a blank base and failed with "Type alias TMid = : base not
    found" (BUG-20260922-enum-subrange-bif-import-fails).

    Resolve it HERE and write the fully-resolved form the record can already
    carry: the base ENUM's name in TypeName plus the resolved ordinal bounds.
    The member names have already done their job by this point (the cold build
    validated same-enum and ascending), so nothing checkable is lost, and no
    new .bif field is needed.  Mutating Result.Def is safe — it is a clone,
    not the AST node. }
  AliasDesc := TTypeDesc(ASrc.ResolvedDesc);
  if (AliasDesc = nil) and (ASymbolTable <> nil) and
     (Result.Def is TTypeAliasDef) then
    AliasDesc := ASymbolTable.FindType(ASrc.Name);
  ResolveEnumSubrangeAliasForExport(Result, AIface, AliasDesc);
  { A type that NAMES an inline array -- TArr = array[Boolean] of Integer,
    array[TEnum], array[Byte], array[False..True] -- is written with the
    analysed type's literal bounds too, as a field's is: the importer parses
    only integer bounds, so the source spelling failed every warm rebuild
    ("Type alias TArr = array[@boolean] of integer: base not found", GH #240). }
  if Result.Def is TTypeAliasDef then
    TTypeAliasDef(Result.Def).TypeName := QualifyOtherUnits(
      ExportTypeSpelling(TTypeAliasDef(Result.Def).TypeName, AliasDesc),
      ASrc)
  else if Result.Def is TSetTypeDef then
    TSetTypeDef(Result.Def).BaseTypeName := QualifyOtherUnits(
      TSetTypeDef(Result.Def).BaseTypeName, ASrc);
  if ASrc.Def is TRecordTypeDef then
  begin
    CanonicaliseFieldTypes(TRecordTypeDef(ASrc.Def).Fields,
      TRecordTypeDef(Result.Def).Fields);
    CanonicaliseNestedTypes(TRecordTypeDef(ASrc.Def).NestedTypeDecls,
      TRecordTypeDef(Result.Def).NestedTypeDecls, AIface.Name);
  end
  else if ASrc.Def is TClassTypeDef then
  begin
    CanonicaliseFieldTypes(TClassTypeDef(ASrc.Def).Fields,
      TClassTypeDef(Result.Def).Fields);
    CanonicaliseNestedTypes(TClassTypeDef(ASrc.Def).NestedTypeDecls,
      TClassTypeDef(Result.Def).NestedTypeDecls, AIface.Name);
  end;
  if ASymbolTable <> nil then
  begin
    AliasDesc := ASymbolTable.FindType(ASrc.Name);
    if ASrc.Def is TRecordTypeDef then
      CanonicalisePropertyTypes(TRecordTypeDef(Result.Def).Properties, AliasDesc)
    else if ASrc.Def is TClassTypeDef then
      CanonicalisePropertyTypes(TClassTypeDef(Result.Def).Properties, AliasDesc)
    else if ASrc.Def is TInterfaceTypeDef then
      CanonicalisePropertyTypes(TInterfaceTypeDef(Result.Def).Properties, AliasDesc);
  end;

  if ASrc.Def is TClassTypeDef then
    PopulateClassEntry(Result, TClassTypeDef(ASrc.Def), AIface, ADeps, ASymbolTable)
  else if ASrc.Def is TRecordTypeDef then
    { Record methods (instance + static) export as TRoutineSig like class
      methods — without this, cached imports lost every record method
      (BUG-043 follow-on; .bif v13). }
    PopulateRecordMethods(Result, TRecordTypeDef(ASrc.Def), AIface, ADeps)
  else if ASrc.Def is TGenericTypeDef then
  begin
    { Generic class — the class body lives inside the wrapper. }
    GenDef := TGenericTypeDef(ASrc.Def);
    if GenDef.ClassDef <> nil then
      PopulateClassEntry(Result, GenDef.ClassDef, AIface, ADeps, ASymbolTable);
  end
  else if ASrc.Def is TGenericRecordDef then
  begin
    { Generic record — the record body lives inside the wrapper, exactly as a
      generic class's does.  Without this the entry carried NO method
      signatures, so the .bif writer emitted one body per template method while
      recording zero sigs; the reader then read zero bodies and ran off the end
      of the TYPE block ("missing END marker"). }
    GenRecDef := TGenericRecordDef(ASrc.Def);
    if GenRecDef.RecordDef <> nil then
      PopulateRecordMethods(Result, GenRecDef.RecordDef, AIface, ADeps);
  end;
end;

function BuildConstEntry(ASrc:        TConstDecl;
                         AIface:      TUnitInterface;
                         ADeps: TObjectList)
                         : TConstEntry;
begin
  Result := TConstEntry.Create();
  Result.Decl    := CloneConstDecl(ASrc);
  { an array const's resolved type and data label travel with it, so an
    importer can rebuild the const instead of reading it as a scalar }
  Result.Decl.ResolvedEmitName  := ASrc.ResolvedEmitName;
  Result.Decl.ResolvedArrayType := ASrc.ResolvedArrayType;
  Result.TypeRef := ResolveTypeRef(ASrc.TypeName, AIface, ADeps);
end;

{ The implementation-section routine that gives interface routine ADecl its
  body; nil if there is none.  An ordinary routine, a generic one and a
  method may share a name, so it is the free routine that is generic exactly
  when ADecl is, and not a 'forward' declaration of it. }
function FindImplBody(AUnit: TUnit; ADecl: TMethodDecl): TMethodDecl;
var
  I: Int;
  M: TMethodDecl;
begin
  Result := nil;
  if AUnit.ImplBlock = nil then Exit;
  for I := 0 to AUnit.ImplBlock.ProcDecls.Count - 1 do
  begin
    M := TMethodDecl(AUnit.ImplBlock.ProcDecls.Items[I]);
    if (M.OwnerTypeName = '') and (M.Body <> nil) and
       ((M.TypeParams <> nil) = (ADecl.TypeParams <> nil)) and
       SameText(M.Name, ADecl.Name) then
    begin
      Result := M;
      Exit;
    end;
  end;
end;

function BuildRoutineSig(ASrc:        TMethodDecl;
                         AIface:      TUnitInterface;
                         ADeps: TObjectList)
                         : TRoutineSig;
var
  I:      Int;
  PSrc:   TMethodParam;
  PCopy:  TMethodParam;
begin
  Result := TRoutineSig.Create();
  Result.Name         := ASrc.Name;
  Result.IsFunction   := ASrc.ReturnTypeName <> '';
  Result.IsInline     := ASrc.IsInline or ASrc.IsInlineCandidate;
  Result.IsPublished  := ASrc.IsPublished;
  Result.VTableSlot   := ASrc.VTableSlot;
  Result.IsExternal   := ASrc.IsExternal;
  Result.IsVarArgs    := ASrc.IsVarArgs;
  Result.ExternalName := ASrc.ExternalName;
  Result.CallingConv  := ASrc.CallingConv;
  Result.ResolvedEmitName := ASrc.ResolvedEmitName;
  Result.IsVirtual    := ASrc.IsVirtual;
  Result.IsOverride   := ASrc.IsOverride;
  { Carry abstractness: the importer marks the vtable slot abstract, so a
    descendant compiled from source gets the abstract-method stub there,
    not the method's own symbol, which no object defines. }
  Result.IsAbstract   := ASrc.IsAbstract;
  { Carry static-ness so a cross-unit TypeName.StaticMethod() call resolves —
    VTableSlot alone cannot distinguish a static method from a final
    non-virtual instance method (both are -1). }
  Result.IsStatic     := ASrc.IsStatic;
  Result.IsConstructor := ASrc.IsConstructor;
  { Carry the `overload` directive so a cross-unit overload set whose members
    are split across an imported class and its ancestor is not truncated by
    ResolveMethodOverload's hiding walk (which stops at a non-overload). }
  Result.IsOverload   := ASrc.IsOverload;
  { Carry operator-ness: operator resolution filters on it. }
  Result.IsOperator   := ASrc.IsOperator;
  Result.OperatorKind := ASrc.OperatorKind;
  { Generic-method type params survive the .bif so the importer clones a
    real template (Phase 10: TList<T>.Map<R>). }
  if ASrc.TypeParams <> nil then
  begin
    Result.TypeParams := TStringList.Create();
    Result.TypeParams.AddStrings(ASrc.TypeParams);
    if ASrc.TypeParamConstraints <> nil then
    begin
      Result.TypeParamConstraints := TStringList.Create();
      Result.TypeParamConstraints.AddStrings(ASrc.TypeParamConstraints);
    end;
  end;
  { Carry visibility so cross-unit member access enforces private/protected. }
  Result.Visibility   := ASrc.Visibility;
  Result.ReturnType   := ResolveTypeRef(ExportTypeSpelling(ASrc.ReturnTypeName, ASrc.ResolvedReturnType),
    AIface, ADeps);

  for I := 0 to ASrc.Params.Count - 1 do
  begin
    PSrc  := TMethodParam(ASrc.Params.Items[I]);
    PCopy := CloneMethodParam(PSrc);
    if not PSrc.IsOpenArray then
      PCopy.TypeName := ExportTypeSpelling(PSrc.TypeName, PSrc.ResolvedType);
    Result.Params.Add(PCopy);
  end;
end;

{ ----- Walk passes ----------------------------------------------- }

{ Forward-declared class merging: a `type TFoo = class;` in the
  interface section parses to a TClassTypeDef with empty Fields and
  Methods.  The full body is in the implementation section.  For
  separate compilation the exported interface must carry the full
  body — locate the impl-side completion and substitute it.

  This is the documented impl-leak (see TUnitInterface unit header). }
function FindImplClassCompletion(AUnit: TUnit;
                                 const AName: string): TClassTypeDef;
var
  I: Int;
  D: TTypeDecl;
begin
  Result := nil;
  if AUnit.ImplBlock = nil then Exit;
  for I := 0 to AUnit.ImplBlock.TypeDecls.Count - 1 do
  begin
    D := TTypeDecl(AUnit.ImplBlock.TypeDecls.Items[I]);
    if not SameText(D.Name, AName) then Continue;
    if D.Def is TClassTypeDef then
    begin
      Result := TClassTypeDef(D.Def);
      Exit;
    end;
  end;
end;

function IsForwardClass(ADef: TClassTypeDef): Boolean;
begin
  Result := (ADef.Fields.Count = 0) and (ADef.Methods.Count = 0);
end;

{ The types of ABlock in the order in which they were registered: the importer
  finds in it what an alias names, and no other unit's type of the name.  Its
  enumerations take their places in the source, after the ABefore types of the
  unit's interface. }
function TypesInTurn(ABlock: TBlock; ABefore: Int = 0): TObjectList;
var
  I, At: Int;
  Decl: TTypeDecl;
begin
  Result := TObjectList.Create(False);
  for I := 0 to ABlock.TypeDecls.Count - 1 do
  begin
    Decl := TTypeDecl(ABlock.TypeDecls.Items[I]);
    if Decl.Def is TEnumTypeDef then
      TEnumTypeDef(Decl.Def).Place := ABefore + I + 1;
    At := Result.Count;
    while (At > 0) and (TTypeDecl(Result.Items[At - 1]).Turn > Decl.Turn) do
      At := At - 1;
    Result.Insert(At, Decl);
  end;
end;

procedure ExportTypes(AUnit:        TUnit;
                      AIface:       TUnitInterface;
                      ADeps:        TObjectList;
                      ASymbolTable: TSymbolTable);
var
  I:        Int;
  Decls:    TObjectList;
  Decl:     TTypeDecl;
  ClassDef: TClassTypeDef;
  ImplDef:  TClassTypeDef;
  Entry:    TTypeEntry;
begin
  if AUnit.IntfBlock = nil then Exit;
  Decls := TypesInTurn(AUnit.IntfBlock);
  for I := 0 to Decls.Count - 1 do
  begin
    Decl := TTypeDecl(Decls.Items[I]);

    if Decl.Def is TClassTypeDef then
    begin
      ClassDef := TClassTypeDef(Decl.Def);
      if IsForwardClass(ClassDef) then
      begin
        ImplDef := FindImplClassCompletion(AUnit, Decl.Name);
        if ImplDef <> nil then
        begin
          Entry := TTypeEntry.Create();
          Entry.Name    := Decl.Name;
          Entry.Def     := CloneClassTypeDef(ImplDef);
          CopyMemberArrayConsts(ImplDef, Entry.Def);
          Entry.IsClass := True;
          PopulateClassEntry(Entry, ImplDef, AIface, ADeps, ASymbolTable);
          AIface.AddType(Entry);
          Continue;
        end;
      end;
    end;

    AIface.AddType(BuildTypeEntry(Decl, AIface, ADeps, ASymbolTable));
  end;
end;

procedure ExportVars(AUnit:  TUnit;
                     AIface: TUnitInterface;
                     ADeps:  TObjectList);
var
  I, J:  Int;
  Decl:  TVarDecl;
  Entry: TVarEntry;
begin
  if AUnit.IntfBlock = nil then Exit;
  for I := 0 to AUnit.IntfBlock.Decls.Count - 1 do
  begin
    Decl := TVarDecl(AUnit.IntfBlock.Decls.Items[I]);
    for J := 0 to Decl.Names.Count - 1 do
    begin
      Entry := TVarEntry.Create();
      Entry.Name        := Decl.Names.Strings[J];
      Entry.TypeRef     := ResolveTypeRef(
        ExportTypeSpelling(Decl.TypeName, Decl.ResolvedType), AIface, ADeps);
      Entry.IsThreadVar := Decl.IsThreadVar;
      Entry.IsTypedConst := Decl.IsTypedConst;
      Entry.IsWeak := Decl.IsWeak;
      Entry.IsUnretained := Decl.IsUnretained;
      AIface.AddVar(Entry);
    end;
  end;
end;

procedure ExportConsts(AUnit:       TUnit;
                       AIface:      TUnitInterface;
                       ADeps: TObjectList);
var
  I:    Int;
  Decl: TConstDecl;
begin
  if AUnit.IntfBlock = nil then Exit;
  for I := 0 to AUnit.IntfBlock.ConstDecls.Count - 1 do
  begin
    Decl := TConstDecl(AUnit.IntfBlock.ConstDecls.Items[I]);
    AIface.AddConst(BuildConstEntry(Decl, AIface, ADeps));
  end;
end;

procedure ExportRoutines(AUnit:       TUnit;
                         AIface:      TUnitInterface;
                         ADeps: TObjectList);
var
  I:    Int;
  Decl: TMethodDecl;
begin
  if AUnit.IntfBlock = nil then Exit;
  for I := 0 to AUnit.IntfBlock.ProcDecls.Count - 1 do
  begin
    Decl := TMethodDecl(AUnit.IntfBlock.ProcDecls.Items[I]);
    { A generic free routine travels as a template in GENROUT, and each
      instantiation resolves its own signature.  Exported here as well, the
      importer resolved the signature like a plain routine's and
      instantiated a type such as TBox<T> over a literal T. }
    if Decl.TypeParams <> nil then Continue;
    AIface.AddRoutine(BuildRoutineSig(Decl, AIface, ADeps));
  end;
end;

{ Pair interface-section inline routines with their impl-side body
  and stash the cloned Block as a TInlineBody. }
procedure ExportInlineBodies(AUnit: TUnit; AIface: TUnitInterface);
var
  I:        Int;
  Decl:     TMethodDecl;
  ImplDecl: TMethodDecl;
  Body:     TInlineBody;
begin
  if AUnit.IntfBlock = nil then Exit;
  for I := 0 to AUnit.IntfBlock.ProcDecls.Count - 1 do
  begin
    Decl := TMethodDecl(AUnit.IntfBlock.ProcDecls.Items[I]);
    if not Decl.IsInline then Continue;
    if Decl.TypeParams <> nil then Continue;  { generic handled below }

    ImplDecl := FindImplBody(AUnit, Decl);
    if ImplDecl = nil then Continue;

    Body := TInlineBody.Create();
    Body.RoutineName := Decl.Name;
    Body.Block       := CloneBlock(ImplDecl.Body);
    AIface.AddInlineBody(Body);
  end;
end;

{ Pair interface-section generic routine declarations with their
  impl-side body, and emit TGenericBody entries for generic types
  (whose Def is TGenericTypeDef). }
{ Adds generic routine ADecl, whose body AImpl has, to AIface. }
procedure AddGenericRoutine(ADecl, AImpl: TMethodDecl; AIface: TUnitInterface);
var
  GBody: TGenericBody;
  J: Int;
begin
  GBody := TGenericBody.Create();
  GBody.Name := ADecl.Name;
  GBody.IsType := False;
  GBody.RoutineSig := BuildRoutineSig(ADecl, AIface, nil);
  GBody.Body := CloneBlock(AImpl.Body);
  { Clone the impl-side TMethodDecl (with body) so the AST template
    is self-contained.  CloneMethodDecl owns the body it copies. }
  GBody.MethodDecl := CloneMethodDecl(AImpl);
  for J := 0 to ADecl.TypeParams.Count - 1 do
  begin
    GBody.TypeParams.Add(ADecl.TypeParams.Strings[J]);
    if ADecl.TypeParamConstraints <> nil then
      GBody.Constraints.Add(ADecl.TypeParamConstraints.Strings[J])
    else
      GBody.Constraints.Add('');
  end;
  AIface.AddGenericBody(GBody);
end;

procedure ExportGenericBodies(AUnit: TUnit; AIface: TUnitInterface);
var
  I:        Int;
  Decl:     TMethodDecl;
  ImplDecl: TMethodDecl;
  TDecl:    TTypeDecl;
  GenDef:   TGenericTypeDef;
  GBody:    TGenericBody;
  J, K:     Int;
  Methods:  TObjectList;
begin
  if AUnit.IntfBlock = nil then Exit;

  { Generic free routines. }
  for I := 0 to AUnit.IntfBlock.ProcDecls.Count - 1 do
  begin
    Decl := TMethodDecl(AUnit.IntfBlock.ProcDecls.Items[I]);
    if Decl.TypeParams = nil then Continue;

    ImplDecl := FindImplBody(AUnit, Decl);
    if ImplDecl = nil then Continue;

    AddGenericRoutine(Decl, ImplDecl, AIface);
  end;

  { Generic types — Def is already cloned into the TTypeEntry; we
    just register the parallel TGenericBody for body access. }
  for I := 0 to AUnit.IntfBlock.TypeDecls.Count - 1 do
  begin
    TDecl := TTypeDecl(AUnit.IntfBlock.TypeDecls.Items[I]);
    if not (TDecl.Def is TGenericTypeDef) then Continue;

    GenDef := TGenericTypeDef(TDecl.Def);
    GBody := TGenericBody.Create();
    GBody.Name    := TDecl.Name;
    GBody.IsType  := True;
    GBody.TypeDef := CloneTypeDef(TDecl.Def);
    for J := 0 to GenDef.ParamNames.Count - 1 do
    begin
      GBody.TypeParams.Add(GenDef.ParamNames.Strings[J]);
      if GenDef.ParamConstraints <> nil then
        GBody.Constraints.Add(GenDef.ParamConstraints.Strings[J])
      else
        GBody.Constraints.Add('');
    end;
    AIface.AddGenericBody(GBody);
  end;

  { Generic METHODS of a non-generic class or record (method-level <T>).
    A consumer monomorphises them itself, so the template travels with its
    body, in the GENROUT block under 'Owner.Method'.  Without it a cached
    unit's generic method was "no generic method" to every consumer
    (BUG-20261106-static-generic-method-call). }
  for I := 0 to AUnit.IntfBlock.TypeDecls.Count - 1 do
  begin
    TDecl := TTypeDecl(AUnit.IntfBlock.TypeDecls.Items[I]);
    if TDecl.Def is TClassTypeDef then
      Methods := TClassTypeDef(TDecl.Def).Methods
    else if TDecl.Def is TRecordTypeDef then
      Methods := TRecordTypeDef(TDecl.Def).Methods
    else
      Continue;
    for K := 0 to Methods.Count - 1 do
    begin
      Decl := TMethodDecl(Methods.Items[K]);
      if (Decl.TypeParams = nil) or (Decl.Body = nil) then Continue;
      GBody := TGenericBody.Create();
      GBody.Name       := TDecl.Name + '.' + Decl.Name;
      GBody.IsType     := False;
      GBody.MethodDecl := CloneMethodDecl(Decl);
      for J := 0 to Decl.TypeParams.Count - 1 do
      begin
        GBody.TypeParams.Add(Decl.TypeParams.Strings[J]);
        if Decl.TypeParamConstraints <> nil then
          GBody.Constraints.Add(Decl.TypeParamConstraints.Strings[J])
        else
          GBody.Constraints.Add('');
      end;
      AIface.AddGenericBody(GBody);
    end;
  end;
end;

{ The body of a generic is analysed where it is instantiated, and may name
  the types and generic routines of its unit's implementation section.  Those
  the interface's generics reach, also through one another, travel with them,
  marked as private (AIface.ImplNames).  A name counts as reached when it
  occurs anywhere in the text of the interface: one too many does no harm. }
procedure ExportImplNames(AUnit: TUnit; AIface: TUnitInterface;
                          ADeps: TObjectList; ASymbolTable: TSymbolTable);
var
  Decls: TObjectList;
  I: Int;
  TDecl: TTypeDecl;
  Decl: TMethodDecl;
  Entry: TTypeEntry;
  Text: string;
  Found: Boolean;
begin
  if (AUnit.ImplBlock = nil) or not AIface.HasGenericBodies() then
    Exit;
  repeat
    Found := False;
    Text := LowerCase(WriteUnitInterface(AIface));
    for I := 0 to AUnit.ImplBlock.TypeDecls.Count - 1 do
    begin
      TDecl := TTypeDecl(AUnit.ImplBlock.TypeDecls.Items[I]);
      if (AIface.FindType(TDecl.Name) <> nil) or
         (Pos(LowerCase(TDecl.Name), Text) < 0) then
        Continue;
      if (TDecl.Def is TClassTypeDef) and
         IsForwardClass(TClassTypeDef(TDecl.Def)) then
        Continue;
      AIface.ImplNames.Add(TDecl.Name);
      AIface.AddType(BuildTypeEntry(TDecl, AIface, ADeps, ASymbolTable));
      Found := True;
    end;
    for I := 0 to AUnit.ImplBlock.ProcDecls.Count - 1 do
    begin
      Decl := TMethodDecl(AUnit.ImplBlock.ProcDecls.Items[I]);
      if (Decl.TypeParams = nil) or (Decl.Body = nil) or
         (Decl.OwnerTypeName <> '') or
         (AIface.FindGeneric(Decl.Name) <> nil) or
         (Pos(LowerCase(Decl.Name), Text) < 0) then
        Continue;
      AIface.ImplNames.Add(Decl.Name);
      AddGenericRoutine(Decl, Decl, AIface);
      Found := True;
    end;
  until not Found;
  { in the order of their registration, which the importer relies on }
  if AUnit.IntfBlock <> nil then
    Decls := TypesInTurn(AUnit.ImplBlock, AUnit.IntfBlock.TypeDecls.Count)
  else
    Decls := TypesInTurn(AUnit.ImplBlock);
  for I := 0 to Decls.Count - 1 do
  begin
    TDecl := TTypeDecl(Decls.Items[I]);
    if AIface.ImplNames.IndexOf(TDecl.Name) < 0 then
      Continue;
    Entry := AIface.FindType(TDecl.Name);
    AIface.Types.Extract(Entry);
    AIface.Types.Add(Entry);
  end;
end;

procedure CopyUsedUnits(AUnit: TUnit; AIface: TUnitInterface);
var
  I: Int;
begin
  if AUnit.UsedUnits <> nil then
    for I := 0 to AUnit.UsedUnits.Count - 1 do
      AIface.UsedUnits.Add(AUnit.UsedUnits.Strings[I]);
  if AUnit.ImplUsedUnits <> nil then
    for I := 0 to AUnit.ImplUsedUnits.Count - 1 do
      AIface.ImplUsedUnits.Add(AUnit.ImplUsedUnits.Strings[I]);
  { Link libraries — hoisted from every 'external ''lib''' decl (interface or
    implementation), deduped.  Carries the unit's link dependencies into the
    .bif even when the importing routine is implementation-private. }
  for I := 0 to AUnit.BoundNames.Count - 1 do
    AIface.BoundNames.Add(AUnit.BoundNames.Strings[I]);
  if AUnit.LinkLibs <> nil then
    for I := 0 to AUnit.LinkLibs.Count - 1 do
      if AIface.LinkLibs.IndexOf(TLinkLibDecl(AUnit.LinkLibs.Items[I]).LibName) < 0 then
        AIface.LinkLibs.Add(TLinkLibDecl(AUnit.LinkLibs.Items[I]).LibName);
  { the init flag mirrors the codegen-side predicate too (UnitNeedsInit):
    a unit that instantiates a generic type with a managed static var has
    an init that registers the slot, even with no initialization section }
  AIface.HasInitialization := UnitNeedsInit(AUnit);
  { The fini flag mirrors the codegen-side emission predicate EXACTLY (shared
    UnitNeedsFini): the unit's own object exports <Unit>_fini iff this is
    True, and the driver emits the main_exit call iff this is True — one
    predicate, no drift. }
  AIface.HasFinalization := UnitNeedsFini(AUnit);
end;

{ The units AUnit's analysis reached through the uses-chain leak, less any
  it does list (a chain lookup can miss a unit that IS used, when its
  per-unit symbol cache was not populated -- the in-process harness path).
  See TUnitInterface.ImplicitDeps. }
procedure CopyImplicitDeps(AUnit: TUnit; AIface: TUnitInterface;
                           ASymbolTable: TSymbolTable);
var
  Leaked: TStringList;
  I: Int;
  Dep: string;
begin
  Leaked := TStringList.Create();
  try
    ASymbolTable.LeakedDepsOf(AUnit.Name, Leaked);
    for I := 0 to Leaked.Count - 1 do
    begin
      Dep := Leaked.Strings[I];
      if (AIface.UsedUnits.IndexOf(Dep) < 0) and
         (AIface.ImplUsedUnits.IndexOf(Dep) < 0) and
         (AIface.ImplicitDeps.IndexOf(Dep) < 0) then
        AIface.ImplicitDeps.Add(Dep);
    end;
  finally
    Leaked.Free();
  end;
end;

{ ----- Top-level ------------------------------------------------- }

function ExportUnitInterface(AUnit:        TUnit;
                             ADeps:        TObjectList;
                             ASymbolTable: TSymbolTable): TUnitInterface;
begin
  Result := TUnitInterface.Create(AUnit.Name);
  Result.SourceFile    := AUnit.SourceFile;
  Result.CompilerId    := EffectiveCompilerId();
  Result.Target := TargetName(GTarget);
  { mtime + hash get populated by the iface writer once it has a
    handle on the source path on disk.  Doing it here from AUnit
    alone is unsafe — AUnit may have been parsed from a string
    source or stdin and never had a backing file. }

  CopyUsedUnits(AUnit, Result);
  if ASymbolTable <> nil then
  begin
    CopyImplicitDeps(AUnit, Result, ASymbolTable);
    ASymbolTable.GenericNamesOf(AUnit.Name, Result.GenericNames);
  end;

  { Types FIRST — subsequent passes' ResolveTypeRef calls need to be
    able to find local types in the index. }
  ExportTypes   (AUnit, Result, ADeps, ASymbolTable);
  ExportConsts  (AUnit, Result, ADeps);
  ExportVars    (AUnit, Result, ADeps);
  ExportRoutines(AUnit, Result, ADeps);

  ExportInlineBodies (AUnit, Result);
  ExportGenericBodies(AUnit, Result);
  ExportImplNames(AUnit, Result, ADeps, ASymbolTable);
end;

end.
