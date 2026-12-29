{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit uDebugOPDF;

{ OPDF debug information emitter.
  Produces a companion .opdf.s GNU assembly file that the linker folds into
  the ELF .opdf section.  The existing pdr debugger reads that section without
  modification.

  Platform note: the `.section .opdf` directive is accepted by both internal
  assemblers.  On macOS arm64 it lands in (__OPDF,__opdf) of each object and
  the Mach-O linker keeps it in a read-only __OPDF segment, its pointers at
  their link-time addresses (no rebase -- the debugger adds the ASLR slide).
  DarwinSymbols gives every .quad symbol the platform's leading '_'. }

interface

uses
  SysUtils, StrUtils, Classes, contnrs, uAST, uSymbolTable, uRtlNames, uDebugFacts, blaise.codegen;

type
  TOPDFEmitter = class
  private
    FProgram:    TProgram;
    FUnit:       TUnit;        { non-nil in unit mode; FProgram is nil then }
    [Unretained] FUnitSymTable: TSymbolTable;  { unit-mode symbol table (not owned) }
    FSourceFile: string;
    [Unretained] FFacts: TDbgFacts;  { non-owned — provided by the driver }
    FOutput:     TStringList;
    FTypeNames:  TStringList;   { sorted; Objects[i] = Pointer(PtrUInt(TypeID)) }
    FEmitted:    TStringList;   { sorted canonical names already written }
    FRecordCount:       Int;
    FTotRecIdx:         Int;  { FOutput line index of the TotalRecords placeholder }
    FUnitDirRecCountIdx: Int;  { FOutput line index of the UnitDirectory RecordCount placeholder }
    FDone:        Boolean;
    { OPDF header TargetArch (opdf_types.TTargetArch): archX86_64 = 2,
      archAArch64 = 4.  Set by the driver from the build target; the debugger
      picks its architecture adapter from it. }
    FTargetArch:  Byte;
    { Darwin targets: every assembly symbol the backend emits carries one
      leading '_' (TArm64Backend.DarwinSym), so each .quad <symbol> here must
      too.  Record NAMES stay unprefixed -- they are what the user types. }
    FDarwinSymbols: Boolean;

    function  AsmSym(const AName: string): string;
    function  DisplayName(const ASymbol: string): string;
    function  ProgramHasRoutine(const AName: string): Boolean;
    function  GlobalVarSym(const AVarName: string; AType: TTypeDesc;
      AIsClassVar: Boolean): string;
    function  FNV1a32(const S: string): UInt32;
    function  GetOrAllocTypeID(const AName: string): UInt32;
    function  HasBeenEmitted(const AName: string): Boolean;
    procedure MarkEmitted(const AName: string);
    { AText as the target's assemblers take it. }
    function  Line(const AText: string): string;
    procedure L(const AText: string);
    procedure EmitRecHdr(ARecType: Byte; ARecSize: Int);
    procedure EmitNameLen(const AStr: string);
    procedure EmitNameData(const AStr: string);
    procedure EmitStrField(const AStr: string);
    procedure EmitSection;
    procedure EmitHeader;
    procedure EmitTypeDesc(AType: TTypeDesc);
    procedure EmitPrimitive(AType: TTypeDesc);
    procedure EmitEnum(AType: TEnumTypeDesc);
    procedure EmitRecord(AType: TRecordTypeDesc);
    procedure EmitClass(AType: TRecordTypeDesc);
    procedure EmitUtf8Str;
    procedure EmitGlobalVar(const AVarName: string; AType: TTypeDesc;
      AIsClassVar: Boolean = False; AIsWeak: Boolean = False);
    procedure EmitFunctionScope(AMethod: TMethodDecl; AScopeID: Int;
                                ADeclIdx: Int; const ANextLabel: string;
                                const ALabel: string);
    procedure EmitParameters(AMethod: TMethodDecl);
    procedure EmitLocalVars(ABlock: TBlock; AScopeID: Int);
    procedure EmitFunctionScope_Main(AScopeID, ADeclIdx: Int);
    procedure EmitUnitDirectory;
    procedure EmitRuntimeHelper(AKind: Int; const ASymbol: string);
    procedure EmitRuntimeHelpers;
    procedure EmitPointer(AType: TPointerTypeDesc);
    { A [Weak] slot holds a weak box, not the value: the type of such a
      slot is a recWeakRef naming AType, under WeakRefName(AType). }
    function  WeakRefName(AType: TTypeDesc): string;
    procedure EmitWeakRef(AType: TTypeDesc);
    { Emit the type of a slot of type AType, weak when AIsWeak, and return
      the canonical name its TypeID is allocated under. }
    function  EmitSlotType(AType: TTypeDesc; AIsWeak: Boolean): string;
    { The canonical name of a slot's type, as EmitSlotType, without
      emitting anything. }
    function  SlotTypeName(AType: TTypeDesc; AIsWeak: Boolean): string;
    procedure EmitOpaquePointer(AType: TTypeDesc);
    procedure EmitArray(AType: TTypeDesc);
    procedure EmitSet(AType: TSetTypeDesc);
    procedure EmitInterface(AType: TInterfaceTypeDesc);
    procedure EmitProperties(AClass: TRecordTypeDesc);
    procedure EmitConstants;
    procedure EmitConstantsFromList(AList: TObjectList);
    procedure EmitTypesFromBlock(ABlock: TBlock);
    procedure EmitGlobalVarsFromList(AList: TObjectList);
    procedure EmitStaticVarsFromFields(Flds: TObjectList);
    procedure EmitStaticVarsFromBlock(ABlock: TBlock);
    procedure EmitStaticVarsFromInstances(AInstances, ARecInstances: TObjectList);
    procedure EmitAllTypes;
    procedure EmitGlobalVars;
    procedure EmitFunctionScopes;
    function ClassOwnerUnit(AType: TTypeDesc): string;
    function MangledClassSym(AType: TTypeDesc): string;
    function MethodOwnerSym(AType: TTypeDesc): string;
    procedure EmitFactsTypes;
    procedure EmitFunctionScopesFromFacts;
    procedure EmitFactParameter(AVar: TDbgVar; var ADeclIdx: Int);
    procedure EmitFactLocalVar(AVar: TDbgVar; AScopeID: Int;
      var ADeclIdx: Int);
    procedure CollectStmtLines(AStmt: TASTStmt; ALines: TStringList);
    procedure EmitLineInfoForBlock(ABlock: TBlock; const AFuncLabel, AFuncName: string);
    procedure EmitLineInfoForScope(AMethod: TMethodDecl);
    procedure PatchTotalRecords;
    procedure PatchUnitDirRecordCount;
    procedure DoEmit;
    function  FuncLabel(AMethod: TMethodDecl): string;
    { The name that identifies AType's record, and whose hash is its TypeID.
      Two units, or two routines, may each declare a type of one name, so a
      declared type's is qualified ('ue.TRec', 'TRec$p$1'). }
    function  CanonicalName(AType: TTypeDesc): string;
    { The name a debugger shows for AType: as its declaration writes it. }
    function  ShownName(AType: TTypeDesc): string;
    { The type ATypeDecl declares; nil if unknown. }
    function  DeclaredType(ATypeDecl: TTypeDecl): TTypeDesc;
    { The type named AName, as a constant of this unit or program means it. }
    function  FindNamedType(const AName: string): TTypeDesc;
    function  FieldsPayloadSize(ARec: TRecordTypeDesc): Int;
    procedure EmitFields(ARec: TRecordTypeDesc);
    function  ActiveSymTable: TSymbolTable;
  public
    constructor Create(AProgram: TProgram; const ASourceFile: string);
    { Unit-mode emitter: produces a complete, self-contained .opdf section for
      a single unit's object file (no program directory, no 'main' scope).
      The same section is concatenated by the linker with every other unit's
      and the program's .opdf section. }
    constructor CreateForUnit(AUnit: TUnit; ASymTable: TSymbolTable;
                              const ASourceFile: string);
    { Header TargetArch code; defaults to archX86_64 (2). }
    property TargetArch: Byte read FTargetArch write FTargetArch;
    { Set for a Darwin (Mach-O) target: symbol references get the platform's
      leading underscore. }
    property DarwinSymbols: Boolean read FDarwinSymbols write FDarwinSymbols;
    { Optional codegen facts: when set, scopes/locals/lines are emitted
      from exact backend data instead of the approximate AST walk. }
    procedure SetFacts(AFacts: TDbgFacts);
    destructor Destroy; override;
    procedure EmitToFile(const AFileName: string);
    function  GetOutput: string;
  end;

implementation

const
  REC_PRIMITIVE = 1;
  REC_GLOBALVAR = 2;
  REC_ANSISTR   = 4;   { kept for reference; Blaise now emits recUtf8Str instead }
  REC_UTF8STR   = 23;
  REC_POINTER   = 6;
  REC_ARRAY     = 7;
  REC_RECORD    = 8;
  REC_CLASS     = 9;
  REC_PROPERTY  = 10;
  REC_LOCALVAR  = 12;
  REC_PARAMETER = 13;
  REC_LINEINFO  = 14;
  REC_FUNCSCOPE = 15;
  REC_INTERFACE = 16;
  REC_ENUM      = 17;
  REC_SET       = 18;
  REC_UNITDIR   = 19;
  REC_CONSTANT  = 20;
  REC_RUNTIMEHELPER = 25;
  REC_WEAKREF   = 26;

  { TRuntimeHelperKind ordinals (mirror opdf_types.TRuntimeHelperKind) }
  RHK_STRING_RELEASE   = 0;
  RHK_DYNARRAY_RELEASE = 1;
  RHK_RAISE            = 2;
  RHK_RUNTIME_ERROR    = 3;

  SK_INTEGER = 0;
  SK_BOOLEAN = 1;
  { SK_CHAR = 2; SK_WIDECHAR = 3; — reserved by the OPDF spec, not emitted yet }
  SK_FLOAT   = 4;  { Single, Double — pdr renders via TFloatEvaluator }

  LOC_RBP = 1;
  LOC_RBP_INDIRECT = 3;  { frame slot holds the value's address }
  LOC_OPENARRAY = 5;     { open-array: data ptr at LocationData, element count
                           from companion _high slot (trailing SmallInt) }

  PAT_FIELD  = 0;  { property accessor: direct field offset }
  PAT_METHOD = 1;  { property accessor: method call }
  PAT_NONE   = 2;  { property accessor: no accessor }

  CK_ORD    = 0;  { constant kind: ordinal (Int64) }
  CK_STRING = 1;  { constant kind: string bytes }
  CK_REAL   = 2;  { constant kind: floating-point (Double, 8 bytes) }

constructor TOPDFEmitter.Create(AProgram: TProgram; const ASourceFile: string);
begin
  inherited Create();
  FProgram    := AProgram;
  FUnit       := nil;
  FUnitSymTable := nil;
  FSourceFile := ASourceFile;
  FOutput     := TStringList.Create();
  FTypeNames  := TStringList.Create();
  FTypeNames.Sorted        := True;
  FTypeNames.CaseSensitive := True;
  FEmitted    := TStringList.Create();
  FEmitted.Sorted        := True;
  FEmitted.CaseSensitive := True;
  FRecordCount        := 0;
  FTotRecIdx          := -1;
  FUnitDirRecCountIdx := -1;
  FDone               := False;
  FTargetArch         := 2;
  FDarwinSymbols      := False;
end;

constructor TOPDFEmitter.CreateForUnit(AUnit: TUnit; ASymTable: TSymbolTable;
  const ASourceFile: string);
begin
  inherited Create();
  FProgram      := nil;
  FUnit         := AUnit;
  FUnitSymTable := ASymTable;
  FSourceFile   := ASourceFile;
  FOutput       := TStringList.Create();
  FTypeNames    := TStringList.Create();
  FTypeNames.Sorted        := True;
  FTypeNames.CaseSensitive := True;
  FEmitted      := TStringList.Create();
  FEmitted.Sorted        := True;
  FEmitted.CaseSensitive := True;
  FRecordCount        := 0;
  FTotRecIdx          := -1;
  FUnitDirRecCountIdx := -1;
  FDone               := False;
  FTargetArch         := 2;
  FDarwinSymbols      := False;
end;

{ Escape a raw string value for a GNU-as / internal-assembler `.ascii "..."`
  literal.  A string CONSTANT's value is arbitrary user text — it may contain a
  double-quote, backslash, `#`, or control characters, any of which would break
  the surrounding `.ascii "<val>"  # Value` line (an unescaped `"` closes the
  literal early, leaving `..."  # Value` as a garbage mnemonic).  We emit the
  C-style escapes both assemblers understand.  The OPDF ValueLen field is the
  RAW byte count (Length before escaping), which `.ascii` with these escapes
  reproduces exactly, so escaping does not change the emitted byte length. }
function EscapeAsciiStr(const S: string): string;
var
  I, B: Int;
begin
  Result := '';
  for I := 0 to Length(S) - 1 do
  begin
    B := OrdAt(S, I) and $FF;
    case B of
      Ord('\'): Result := Result + '\\';
      Ord('"'): Result := Result + '\"';
      10:       Result := Result + '\n';
      13:       Result := Result + '\r';
      9:        Result := Result + '\t';
    else
      { Printable ASCII passes through; anything else (including '#', which is a
        comment start OUTSIDE a quoted literal but harmless inside one, and any
        non-printable byte) is emitted as a 3-digit octal escape so the line
        stays a single well-formed token. }
      if (B >= 32) and (B < 127) then
        Result := Result + Chr(B)
      else
        Result := Result + '\' +
          Chr(Ord('0') + ((B shr 6) and 7)) +
          Chr(Ord('0') + ((B shr 3) and 7)) +
          Chr(Ord('0') + (B and 7));
    end;
  end;
end;

function TOPDFEmitter.ActiveSymTable: TSymbolTable;
begin
  if FUnit <> nil then
    Result := FUnitSymTable
  else if FProgram <> nil then
    Result := FProgram.SymbolTable
  else
    Result := nil;
end;

destructor TOPDFEmitter.Destroy;
begin
  FEmitted.Free();
  FTypeNames.Free();
  FOutput.Free();
  inherited Destroy();
end;

{ ALine with the '#' that starts its trailing comment written as '//': to an
  arm64 assembler a '#' after an operand is an immediate's, and clang refuses
  the line.  One inside a string is data, and one that opens a line is a
  comment to every assembler. }
function SlashedComment(const ALine: string): string;
var
  I, C: Int;
  InString, Blank: Boolean;
begin
  InString := False;
  Blank := True;
  I := 0;
  while I < Length(ALine) do
  begin
    C := OrdAt(ALine, I);
    if InString and (C = Ord('\')) then
      I := I + 1
    else if C = Ord('"') then
      InString := not InString
    else if (C = Ord('#')) and not InString then
    begin
      if Blank then
        Exit(ALine);
      Exit(Copy(ALine, 0, I) + '//' + Copy(ALine, I + 1, Length(ALine) - I - 1));
    end;
    Blank := Blank and (C = 32);
    I := I + 1;
  end;
  Result := ALine;
end;

function TOPDFEmitter.Line(const AText: string): string;
begin
  if FDarwinSymbols then
    Result := SlashedComment(AText)
  else
    Result := AText;
end;

procedure TOPDFEmitter.L(const AText: string);
begin
  FOutput.Add(Self.Line(AText));
end;

function TOPDFEmitter.FNV1a32(const S: string): UInt32;
const
  FNV_PRIME  = $01000193;
  FNV_OFFSET = $811C9DC5;
var
  B: Byte;
begin
  Result := FNV_OFFSET;
  for B in S do
  begin
    Result := Result xor UInt32(B);
    Result := Result * FNV_PRIME;
  end;
  if Result = 0 then
    Result := 1;
end;

function TOPDFEmitter.GetOrAllocTypeID(const AName: string): UInt32;
var
  Idx: Int;
begin
  if FTypeNames.Find(AName, Idx) then
    Result := UInt32(UInt(FTypeNames.Objects[Idx]))
  else
  begin
    Result := FNV1a32(AName);
    FTypeNames.AddObject(AName, TObject(UInt(Result)));
  end;
end;

function TOPDFEmitter.HasBeenEmitted(const AName: string): Boolean;
var
  Idx: Int;
begin
  Result := FEmitted.Find(AName, Idx);
end;

procedure TOPDFEmitter.MarkEmitted(const AName: string);
begin
  if not HasBeenEmitted(AName) then
    FEmitted.Add(AName);
end;

procedure TOPDFEmitter.EmitRecHdr(ARecType: Byte; ARecSize: Int);
begin
  L('    .byte ' + IntToStr(ARecType) + '  # RecType');
  L('    .4byte ' + IntToStr(ARecSize) + '  # RecSize');
  FRecordCount := FRecordCount + 1;
end;

procedure TOPDFEmitter.EmitNameLen(const AStr: string);
begin
  L('    .2byte ' + IntToStr(Length(AStr)) + '  # NameLen');
end;

procedure TOPDFEmitter.EmitNameData(const AStr: string);
begin
  if Length(AStr) > 0 then
    L('    .ascii "' + AStr + '"');
end;

procedure TOPDFEmitter.EmitStrField(const AStr: string);
begin
  EmitNameLen(AStr);
  EmitNameData(AStr);
end;

function TOPDFEmitter.CanonicalName(AType: TTypeDesc): string;
var
  SA: TStaticArrayTypeDesc;
begin
  if AType = nil then
  begin
    Exit('Pointer');
  end;
  case AType.Kind of
    tyString:
      Result := 'Utf8String';
    tyPointer:
      if TPointerTypeDesc(AType).BaseType = nil then
        Result := 'Pointer'
      else
        Result := '^' + CanonicalName(TPointerTypeDesc(AType).BaseType);
    tyStaticArray:
    begin
      SA := TStaticArrayTypeDesc(AType);
      if SA.Name <> '' then
        Result := WithoutProgramQualifier(SA.Name)
      else
        Result := 'array[' + IntToStr(SA.LowBound) + '..' +
                  IntToStr(SA.HighBound) + '] of ' +
                  CanonicalName(SA.ElementType);
    end;
    tyOpenArray:
      { An open array is a distinct kind from a dynamic array (no heap header;
        length in a companion slot).  Give it a distinct canonical name so it
        gets its own TypeID and recArray(ArrayKind=2) — otherwise it would
        alias a same-element 'array of T' dynamic-array record and inherit
        ArrayKind=1. }
      Result := 'open array of ' +
                CanonicalName(TOpenArrayTypeDesc(AType).ElementType);
  else
    if AType.Name = '' then
    begin
      if AType.Kind = tySet then
        Exit('set of ' + CanonicalName(TSetTypeDesc(AType).BaseType));
      Exit('Pointer');
    end;
    Result := WithoutProgramQualifier(TypeKeyName(AType));
    { TypeKeyName leaves a named subrange unqualified, as it is compatible
      with its base; but two units' subranges differ in size and bounds }
    if AType.IsSubrange and (Result = AType.Name) and
       (ClassOwnerUnit(AType) <> '') then
      Result := AType.OwningUnit + '.' + AType.Name;
  end;
end;

function TOPDFEmitter.ShownName(AType: TTypeDesc): string;
begin
  if (AType.Kind = tyPointer) and (TPointerTypeDesc(AType).BaseType <> nil) then
    Exit('^' + ShownName(TPointerTypeDesc(AType).BaseType));
  Result := CanonicalName(AType);
  if (AType.OwningUnit <> '') and
     (Result = AType.OwningUnit + '.' + AType.Name) then
    Result := AType.Name;
  Result := WithoutLocalKeys(Result);
end;

function TOPDFEmitter.FindNamedType(const AName: string): TTypeDesc;

  function FindIn(ABlock: TBlock): TTypeDesc;
  var
    I: Int;
  begin
    Result := nil;
    for I := 0 to ABlock.TypeDecls.Count - 1 do
      if SameText(TTypeDecl(ABlock.TypeDecls.Items[I]).Name, AName) then
        Result := DeclaredType(TTypeDecl(ABlock.TypeDecls.Items[I]));
  end;

begin
  if (AName = '') or (Self.ActiveSymTable() = nil) then
    Exit(nil);
  if FUnit <> nil then
  begin
    Result := FindIn(FUnit.ImplBlock);
    if Result = nil then
      Result := FindIn(FUnit.IntfBlock);
  end
  else
    Result := FindIn(FProgram.Block);
  if Result = nil then
    Result := Self.ActiveSymTable().FindType(AName);
end;

function TOPDFEmitter.DeclaredType(ATypeDecl: TTypeDecl): TTypeDesc;
begin
  { a name may find another unit's type }
  Result := TTypeDesc(ATypeDecl.ResolvedDesc);
  if Result = nil then
    Result := Self.ActiveSymTable().FindType(ATypeDecl.Name);
end;

function TOPDFEmitter.FieldsPayloadSize(ARec: TRecordTypeDesc): Int;
var
  I: Int;
  F: TFieldInfo;
begin
  Result := 0;
  for I := 0 to ARec.Fields.Count - 1 do
  begin
    F := TFieldInfo(ARec.Fields.Items[I]);
    Result := Result + 4 + 4 + 2 + Length(F.Name);
  end;
end;

procedure TOPDFEmitter.EmitFields(ARec: TRecordTypeDesc);
var
  I: Int;
  F: TFieldInfo;
  FTypeName: string;
begin
  for I := 0 to ARec.Fields.Count - 1 do
  begin
    F := TFieldInfo(ARec.Fields.Items[I]);
    FTypeName := Self.SlotTypeName(F.TypeDesc, F.IsWeak);
    L('    # field: ' + F.Name);
    L('    .4byte ' + IntToStr(GetOrAllocTypeID(FTypeName)) + '  # FieldTypeID');
    L('    .4byte ' + IntToStr(F.Offset) + '  # Offset');
    EmitStrField(F.Name);
  end;
end;

procedure TOPDFEmitter.EmitTypeDesc(AType: TTypeDesc);
var
  CName: string;
begin
  if AType = nil then Exit;
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  case AType.Kind of
    tyInteger, tyInt64, tyUInt32, tyUInt64,
    tySmallInt, tyInt8, tyWord, tyByte, tyBoolean,
    tyDouble, tySingle:
      EmitPrimitive(AType);
    tyString:
      EmitUtf8Str();
    tyEnum:
      EmitEnum(TEnumTypeDesc(AType));
    tyRecord:
      EmitRecord(TRecordTypeDesc(AType));
    tyClass:
      EmitClass(TRecordTypeDesc(AType));
    tyPointer:
      EmitPointer(TPointerTypeDesc(AType));
    tyStaticArray, tyOpenArray, tyDynArray:
      EmitArray(AType);
    tySet:
      EmitSet(TSetTypeDesc(AType));
    tyInterface:
      EmitInterface(TInterfaceTypeDesc(AType));
    tyPChar:
      EmitOpaquePointer(AType);
  else
    { tyVoid, tyNil: no OPDF record }
  end;
end;

procedure TOPDFEmitter.EmitPrimitive(AType: TTypeDesc);
var
  CName: string;
  SubKind, IsSigned: Byte;
  SzB, RecSize: Int;
begin
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);

  SzB      := AType.RawSize();
  case AType.Kind of
    tyBoolean:         begin SubKind := SK_BOOLEAN; IsSigned := 0; end;
    tyInt64, tyInteger, tySmallInt, tyInt8:
                       begin SubKind := SK_INTEGER;  IsSigned := 1; end;
    tyDouble, tySingle:
                       { Single (4B) / Double (8B) — pdr keys off SubKind=skFloat
                         and reads the IEEE 754 value by SizeInBytes. }
                       begin SubKind := SK_FLOAT;    IsSigned := 1; end;
  else
    SubKind := SK_INTEGER; IsSigned := 0;
  end;
  RecSize := 9 + Length(ShownName(AType));

  L('');
  L('    # recPrimitive: ' + CName);
  EmitRecHdr(REC_PRIMITIVE, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .byte ' + IntToStr(SzB) + '  # SizeInBytes');
  L('    .byte ' + IntToStr(IsSigned) + '  # IsSigned');
  L('    .byte ' + IntToStr(SubKind) + '  # SubKind');
  EmitStrField(ShownName(AType));
end;

procedure TOPDFEmitter.EmitUtf8Str;
const
  CNAME    = 'Utf8String';
  { Data-pointer convention: variable holds pointer to char data.
    The 24-byte header lives before it at negative offsets (runtime.str):
      data_ptr − 24 = Capacity  (Int64)
      data_ptr − 12 = RefCount  (Int32)
      data_ptr −  8 = Length    (Int64; byte count; the LEN64 header flag)
    Encoding is always UTF-8; no code-page or element-size fields. }
  RC_OFFSET  = -12;
  LEN_OFFSET = -8;
  CAP_OFFSET = -24;
var
  RecSize: Int;
begin
  if HasBeenEmitted(CNAME) then Exit;
  MarkEmitted(CNAME);
  RecSize := 12 + Length(CNAME);   { TDefUtf8String fixed part = 12 bytes }
  L('');
  L('    # recUtf8Str: Utf8String (data_ptr-24=Cap, data_ptr-12=RC, data_ptr-8=Len, data_ptr+0=chars)');
  EmitRecHdr(REC_UTF8STR, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CNAME)) + '  # TypeID');
  L('    .2byte ' + IntToStr(RC_OFFSET)  + '  # RefCountOffset');
  L('    .2byte ' + IntToStr(LEN_OFFSET) + '  # LengthOffset');
  L('    .2byte ' + IntToStr(CAP_OFFSET) + '  # CapacityOffset');
  EmitStrField(CNAME);
end;

procedure TOPDFEmitter.EmitEnum(AType: TEnumTypeDesc);
var
  CName: string;
  RecSize, MembSize, I: Int;
begin
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);

  MembSize := 0;
  for I := 0 to AType.Members.Count - 1 do
    MembSize := MembSize + 8 + 2 + Length(AType.Members.Strings[I]);

  RecSize := 11 + Length(ShownName(AType)) + MembSize;

  L('');
  L('    # recEnum: ' + CName);
  EmitRecHdr(REC_ENUM, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .byte 4                          # SizeInBytes');
  L('    .4byte ' + IntToStr(AType.Members.Count) + '  # MemberCount');
  EmitStrField(ShownName(AType));
  for I := 0 to AType.Members.Count - 1 do
  begin
    L('    # member: ' + AType.Members.Strings[I]);
    { The real stored ordinal, not the positional index — an explicit-ordinal
      enum's members carry their own values, and the debugger must show them
      (BUG-20260720-enum-explicit-ordinal-highlow). }
    L('    .quad ' + IntToStr(AType.OrdinalAt(I)) + '  # Value');
    EmitStrField(AType.Members.Strings[I]);
  end;
end;

procedure TOPDFEmitter.EmitRecord(AType: TRecordTypeDesc);
var
  CName: string;
  RecSize, I: Int;
  F: TFieldInfo;
begin
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);

  for I := 0 to AType.Fields.Count - 1 do
  begin
    F := TFieldInfo(AType.Fields.Items[I]);
    EmitSlotType(F.TypeDesc, F.IsWeak);
  end;

  RecSize := 14 + Length(ShownName(AType)) + FieldsPayloadSize(AType);

  L('');
  L('    # recRecord: ' + CName);
  EmitRecHdr(REC_RECORD, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .4byte ' + IntToStr(AType.Fields.Count) + '  # FieldCount');
  L('    .4byte ' + IntToStr(AType.TotalSize()) + '  # TotalSize');
  EmitStrField(ShownName(AType));
  EmitFields(AType);
  { record properties (Delphi/FPC advanced records), recorded exactly as a
    class's: field offset or getter/setter symbol }
  EmitProperties(AType);
end;

function TOPDFEmitter.ClassOwnerUnit(AType: TTypeDesc): string;
begin
  { The unit whose prefix the backend puts on AType's symbols, or '' when
    they are bare.  It comes from the type itself, as in the backends
    (ClassSymOf, PropAccessorSym): a lookup by name finds the program's class
    for a unit's of the same name.  Generic instances are ALWAYS bare: the
    same instance is materialised (weak) by every compilation that touches
    it, so its symbols are unit-independent, and its OwningUnit is merely the
    unit that first instantiated it (StrUtils for TList<String>), which a
    dependent unit's section must not name (GH #253).  The program's own
    classes and System's are bare as well. }
  if Pos('<', AType.Name) >= 0 then
    Exit('');
  Result := AType.OwningUnit;
  if (Result = '') or (Result = '<program>') or
     SameText(Result, GProgramOwner) or
     ((FProgram <> nil) and SameText(Result, FProgram.Name)) or
     SameText(Result, 'System') then
    Result := '';
end;

function TOPDFEmitter.MangledClassSym(AType: TTypeDesc): string;
var
  Owner: string;
begin
  { The class part of AType's vtable / typeinfo symbol, spelled exactly
    as the backend DEFINES it (vtable.My.Unit.0.TFoo). }
  Owner := ClassOwnerUnit(AType);
  if Owner = '' then
    Result := CodegenMangle(AType.Name)
  else
    Result := MangleUnitPrefix(Owner) + CodegenMangle(AType.Name);
end;

function TOPDFEmitter.MethodOwnerSym(AType: TTypeDesc): string;
begin
  { The '<Owner>' part of a method symbol '<Owner>..<Method>'.  Method
    definitions take the semantic pass's MangleUnitPrefix on both ISAs, so a
    dotted unit's dots are always underscores here. }
  Result := MangleUnitPrefix(ClassOwnerUnit(AType)) + CodegenMangle(AType.Name);
end;

procedure TOPDFEmitter.EmitClass(AType: TRecordTypeDesc);
var
  CName: string;
  ParentID: UInt32;
  RecSize, I: Int;
  F: TFieldInfo;
begin
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);

  if AType.Parent <> nil then
  begin
    EmitClass(AType.Parent);
    ParentID := GetOrAllocTypeID(CanonicalName(AType.Parent));
  end
  else
    ParentID := 0;

  for I := 0 to AType.Fields.Count - 1 do
  begin
    F := TFieldInfo(AType.Fields.Items[I]);
    EmitSlotType(F.TypeDesc, F.IsWeak);
  end;

  RecSize := 26 + Length(ShownName(AType)) + FieldsPayloadSize(AType);

  L('');
  L('    # recClass: ' + CName);
  EmitRecHdr(REC_CLASS, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .4byte ' + IntToStr(ParentID) + '  # ParentTypeID');
  if AType.HasVTable() then
    L('    .quad ' + AsmSym('vtable.' + MangledClassSym(AType)) + '  # VMTAddress')
  else
    L('    .quad 0  # VMTAddress (no vtable)');
  L('    .4byte ' + IntToStr(AType.TotalSize()) + '  # InstanceSize');
  L('    .4byte ' + IntToStr(AType.Fields.Count) + '  # FieldCount');
  EmitStrField(ShownName(AType));
  EmitFields(AType);
  EmitProperties(AType);
end;

{ The assembly name of symbol AName on the build target. }
function TOPDFEmitter.AsmSym(const AName: string): string;
begin
  if FDarwinSymbols then
    Result := '_' + AName
  else
    Result := AName;
end;

{ The name a debugger's user types for a symbol, as the records always had it:
  TFoo_Bar for the member TFoo..Bar (uRtlNames.MemberSymName), TBox_Int64 for
  TBox.1Int64.3, F_D_S for F.5S (CodegenMangle), Net_Tcp_Connect for
  Net.Tcp.0.Connect, u.init for u.0init and runtime.str.WriteDecimal for runtime.str.0.WriteDecimal
  (MangleUnitPrefix). }
function ShownMember(const ASymbol: string): string;
const
  { what '.0' to '.9' stand for (CodegenMangle), and how a name shows it }
  Meant: array[0..9] of string = ('-', '<', ',', '>', ' ', '$', '@', '^', '[',
    ']');
  Shown: array[0..9] of string = ('m', '_', '_', '', '_', '_D_', '_V_', '_P_',
    '_', '');
var
  I, P: Int;
  UnitPart: string;
begin
  Result := ReplaceAll(ReplaceAll(ASymbol, '.0init', '.init'), '.0fini', '.fini');
  P := Pos('.0.', Result);
  if P > 0 then
  begin
    UnitPart := Copy(Result, 0, P);
    if IsRtlUnit(UnitPart) then
      UnitPart := UnitPart + '.'
    else
      UnitPart := ReplaceAll(UnitPart, '.', '_') + '_';
    Result := UnitPart + Copy(Result, P + 3, Length(Result) - P - 3);
  end;
  Result := ReplaceAll(Result, '..', '_');
  for I := Ord('a') to Ord('d') do
    Result := ReplaceAll(Result, '.0' + Chr(I), '_');
  for I := 0 to High(Meant) do
    Result := ReplaceAll(Result, '.' + IntToStr(I), Meant[I]);
  Result := WithoutProgramQualifier(Result);
  for I := 0 to High(Shown) do
    Result := ReplaceAll(Result, Meant[I], Shown[I]);
end;

{ The user-facing name of an emitted symbol: AsmSym, ProgramSymName and
  MemberSymName undone. }
function TOPDFEmitter.DisplayName(const ASymbol: string): string;
begin
  Result := ASymbol;
  if FDarwinSymbols and (Length(ASymbol) > 1) and (Copy(ASymbol, 0, 1) = '_') then
    Result := Copy(ASymbol, 1, Length(ASymbol) - 1);
  if Copy(Result, 0, 8) = 'program.' then
    Result := Copy(Result, 8, Length(Result) - 8);
  Result := ShownMember(Result);
end;

function TOPDFEmitter.ProgramHasRoutine(const AName: string): Boolean;
var
  I: Int;
  D: TMethodDecl;
begin
  { x86-64 gives such a variable a '__pv.' label (FProgVarClash) }
  Result := False;
  if FProgram = nil then Exit;
  for I := 0 to FProgram.Block.ProcDecls.Count - 1 do
  begin
    D := TMethodDecl(FProgram.Block.ProcDecls.Items[I]);
    if (D.OwnerTypeName = '') and SameText(D.Name, AName) then
      Exit(True);
  end;
end;

{ The storage symbol of a global (or class) variable, as the backend names it.
  A unit's module variable carries its owner's prefix on both CPUs
  (MangleUnitPrefix: empty for the program).
  x86-64: the prefixed name (TX86_64Backend.GlobalSymName); an interface
  global's object half is <sym>.0obj.  arm64: '_g.' + the prefixed name on
  every OS (TArm64Backend.GlobalSym and EmitGlobalsSection) -- never
  DarwinSym'd; an interface global's object half is the '_g.' symbol itself,
  its itab half '<sym>.0itab' follows it. }
function TOPDFEmitter.GlobalVarSym(const AVarName: string; AType: TTypeDesc;
  AIsClassVar: Boolean): string;
var
  Prefix: string;
begin
  if FTargetArch = 4 then
  begin
    Prefix := '';
    if (not AIsClassVar) and (FUnit <> nil) then
      Prefix := MangleUnitPrefix(FUnit.Name);
    Exit('_g.' + Prefix + AVarName);
  end;
  if AIsClassVar then
    Result := AVarName
  else if FUnit <> nil then
    Result := UnitSymName(FUnit.Name, AVarName)
  else if ProgramHasRoutine(AVarName) then
    Result := '__pv.' + AVarName
  else
    Result := ProgramSymName(AVarName);
  { Interface globals are two labels, <sym>.0obj + <sym>.0itab -- there is
    no bare symbol.  Point the record at the object-pointer half. }
  if (AType <> nil) and (AType.Kind = tyInterface) then
    Result := Result + '.0obj';
end;

procedure TOPDFEmitter.EmitGlobalVar(const AVarName: string; AType: TTypeDesc;
  AIsClassVar: Boolean; AIsWeak: Boolean);
var
  CName, Shown: string;
  RecSize: Int;
begin
  CName := EmitSlotType(AType, AIsWeak);

  Shown := AVarName;
  if AIsClassVar then
    Shown := ShownMember(AVarName);
  RecSize := 14 + Length(Shown);

  L('');
  L('    # recGlobalVar: ' + Shown);
  EmitRecHdr(REC_GLOBALVAR, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .quad ' + GlobalVarSym(AVarName, AType, AIsClassVar) +
    '  # Address (linker-resolved)');
  EmitStrField(Shown);
end;

procedure TOPDFEmitter.EmitFunctionScope(AMethod: TMethodDecl; AScopeID: Int;
  ADeclIdx: Int; const ANextLabel: string; const ALabel: string);
var
  FuncName, Label_: string;
  RecSize: Int;
begin
  { The record name doubles as the symbol a debugger resolves for
    break-by-function-name — use the qualified label (TThing_Bump), which
    equals the bare name for plain functions. }
  FuncName := ShownMember(ALabel);
  Label_   := ALabel;
  RecSize  := 28 + Length(FuncName);

  L('');
  L('    # recFunctionScope: ' + FuncName);
  EmitRecHdr(REC_FUNCSCOPE, RecSize);
  L('    .4byte ' + IntToStr(AScopeID) + '  # ScopeID');
  L('    .quad ' + AsmSym(Label_) + '  # LowPC');
  if ANextLabel <> '' then
    L('    .quad ' + AsmSym(ANextLabel) + '  # HighPC (approx: next function start)')
  else
    L('    .quad 0  # HighPC (last function)');
  L('    .2byte ' + IntToStr(ADeclIdx) + '  # DeclIndex');
  EmitStrField(FuncName);
  { the AST walk emits top-level routines and methods only }
  L('    .4byte 0  # ParentScopeID');
end;

procedure TOPDFEmitter.EmitRuntimeHelper(AKind: Int; const ASymbol: string);
begin
  { recRuntimeHelper: 1-byte kind + 8-byte linker-resolved RTL entry-point
    address.  Lets the debugger inject a call to the RTL release routine for a
    +1 transient an injected property getter returns — see uDebugOPDF rationale
    and opdf-specification.adoc (recRuntimeHelper = 25). }
  L('');
  L('    # recRuntimeHelper: ' + ASymbol);
  EmitRecHdr(REC_RUNTIMEHELPER, 9);
  L('    .byte ' + IntToStr(AKind) + '  # Kind');
  L('    .quad ' + AsmSym(ASymbol) + '  # Address (linker-resolved)');
end;

procedure TOPDFEmitter.EmitRuntimeHelpers;
begin
  { Emitted once per binary (program object only).  The RTL release routines
    are global symbols the linker resolves; the addresses land in the same
    image as the OPDF section, so the ASLR slide applies uniformly. }
  EmitRuntimeHelper(RHK_STRING_RELEASE,   '_StringRelease');
  EmitRuntimeHelper(RHK_DYNARRAY_RELEASE, '_DynArrayRelease');
  { The debugger's hooks, which it breaks on rather than injects: every
    raise enters _Raise(Obj), and every fatal runtime error without an
    exception object enters _RuntimeError(ACode, AMsg) (runtime.exc;
    docs/language-rationale.adoc, "Fatal runtime errors"). }
  EmitRuntimeHelper(RHK_RAISE,         '_Raise');
  EmitRuntimeHelper(RHK_RUNTIME_ERROR, '_RuntimeError');
end;

procedure TOPDFEmitter.EmitParameters(AMethod: TMethodDecl);
var
  I: Int;
  P: TMethodParam;
  CName: string;
  RecSize: Int;
begin
  for I := 0 to AMethod.Params.Count - 1 do
  begin
    P := TMethodParam(AMethod.Params.Items[I]);
    if P.ResolvedType <> nil then
    begin
      CName := CanonicalName(P.ResolvedType);
      { Ensure the parameter's type record is emitted (e.g. an open-array
        param's recArray with ArrayKind=2) — otherwise the TypeID below
        references a record that was never written. }
      EmitTypeDesc(P.ResolvedType);
    end
    else
      CName := 'Pointer';
    RecSize := 9 + Length(P.ParamName);
    L('');
    L('    # recParameter: ' + P.ParamName);
    EmitRecHdr(REC_PARAMETER, RecSize);
    L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
    L('    .byte ' + IntToStr(Ord(P.IsVarParam)) + '  # IsVar');
    L('    .byte ' + IntToStr(Ord(P.IsConstParam)) + '  # IsConst');
    L('    .byte 0  # IsOut');
    EmitStrField(P.ParamName);
  end;
end;

procedure TOPDFEmitter.EmitLocalVars(ABlock: TBlock; AScopeID: Int);
var
  DeclIdx, RBPOffset: Int;
  I, J: Int;
  V: TVarDecl;
  CName, VarName: string;
  RawSz, RecSize: Int;
begin
  DeclIdx   := 0;
  RBPOffset := 0;
  for I := 0 to ABlock.Decls.Count - 1 do
  begin
    V := TVarDecl(ABlock.Decls.Items[I]);
    if V.IsGlobal then Continue;
    if V.ResolvedType <> nil then
    begin
      CName  := Self.SlotTypeName(V.ResolvedType, V.IsWeak);
      RawSz  := V.ResolvedType.RawSize();
      { the slot's recWeakRef exists only for weak slots: emit it here }
      if V.IsWeak then
        Self.EmitSlotType(V.ResolvedType, True);
    end
    else
    begin
      CName := 'Pointer';
      RawSz := 8;
    end;
    RBPOffset := RBPOffset - ((RawSz + 7) and (-8));  { round up to 8-byte alignment; -8 = not 7 }
    for J := 0 to V.Names.Count - 1 do
    begin
      VarName := V.Names.Strings[J];
      RecSize := 17 + Length(VarName);
      L('');
      L('    # recLocalVar: ' + VarName);
      EmitRecHdr(REC_LOCALVAR, RecSize);
      L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
      L('    .4byte ' + IntToStr(AScopeID) + '  # ScopeID');
      L('    .byte ' + IntToStr(LOC_RBP) + '  # LocationExpr (RBP-relative)');
      L('    .2byte ' + IntToStr(DeclIdx) + '  # DeclIndex');
      EmitNameLen(VarName);
      L('    .4byte ' + IntToStr(RBPOffset) + '  # LocationData (RBP offset)');
      EmitNameData(VarName);
      DeclIdx := DeclIdx + 1;
    end;
  end;
end;

function TOPDFEmitter.FuncLabel(AMethod: TMethodDecl): string;
begin
  if AMethod.OwnerTypeName = '' then
    Result := AMethod.Name
  else
    Result := MemberSymName(AMethod.OwnerTypeName, AMethod.Name);
end;

procedure TOPDFEmitter.EmitSection;
begin
  L('    # OPDF debug companion file — generated by Blaise compiler');
  L('    # Platform: linux-x86_64 (ELF)');
  if FDarwinSymbols then
    L('    .section __OPDF,__opdf')
  else
    L('    .section .opdf, "aw", @progbits');
  L('');
  L('.Lopdf_start:');
end;

procedure TOPDFEmitter.EmitHeader;
begin
  L('    # OPDF header (32 bytes)');
  L('    .byte 79, 80, 68, 70           # Magic: OPDF');
  { The format version pdr checks (opdf_types.OPDF_VERSION).  Bump it with
    every layout change an older reader would misread, so a mismatched
    pdr says so instead of showing wrong values.  2: LocalVar
    LocationData/CompanionData and Constant ValueLen are 4 bytes. }
  L('    .2byte 2                        # Version');
  L('    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0  # BuildID (zeroed)');
  if FTargetArch = 4 then
    L('    .byte 4                        # TargetArch: archAArch64')
  else
    L(Format('    .byte %d                        # TargetArch: archX86_64',
      [FTargetArch]));
  L('    .byte 8                        # PointerSize: 8');
  FTotRecIdx := FOutput.Count;
  { TotalRecords = 0 selects stream-terminated mode: the reader does not trust
    a count, it reads records until section EOF and skips any further 32-byte
    'OPDF' magic headers (the next unit's block).  This is what makes per-unit
    .opdf sections concatenate cleanly at link time.  pdr ignores this field. }
  L('    .4byte 0                        # TotalRecords (0 = stream-terminated)');
  { Flags: HAS_DIRECTORY (1) or LEN64 (4) or SCOPE_PARENT (8).  LEN64: a
    string's and a dynamic array's Length is an Int64 at data_ptr - 8 (type
    standardisation 4.5); it replaces DYNARRAY_LEN32 (2), the Int32
    dynamic-array length at data_ptr - 4 that earlier compilers set.
    SCOPE_PARENT: every recFunctionScope ends with the ScopeID of its
    enclosing routine (0 for a top-level one), so the debugger looks up an
    outer variable in the real parent rather than guessing. }
  L('    .4byte 13                       # Flags: HAS_DIRECTORY or LEN64 or SCOPE_PARENT');
end;

procedure TOPDFEmitter.EmitFunctionScope_Main(AScopeID, ADeclIdx: Int);
var
  ProgName: string;
  RecSize: Int;
begin
  ProgName := FProgram.Name;
  RecSize  := 28 + Length(ProgName);
  L('');
  L('    # recFunctionScope: ' + ProgName);
  EmitRecHdr(REC_FUNCSCOPE, RecSize);
  L('    .4byte ' + IntToStr(AScopeID) + '  # ScopeID');
  L('    .quad ' + AsmSym('main') + '  # LowPC (program entry point)');
  L('    .quad 0  # HighPC (last scope)');
  L('    .2byte ' + IntToStr(ADeclIdx) + '  # DeclIndex');
  EmitStrField(ProgName);
  L('    .4byte 0  # ParentScopeID');
  EmitLineInfoForBlock(FProgram.Block, 'main', ProgName);
end;

procedure TOPDFEmitter.EmitUnitDirectory;
var
  DirName: string;
  RecSize: Int;
begin
  DirName := FProgram.Name;
  RecSize := 14 + Length(DirName);  { 4(UnitCount)+4(Offset)+4(Count)+2(NameLen) }
  L('');
  L('    # recUnitDirectory');
  EmitRecHdr(REC_UNITDIR, RecSize);
  L('    .4byte 1  # UnitCount');
  L('    .4byte .Lopdf_unit0_start - .Lopdf_start  # RecordOffset');
  FUnitDirRecCountIdx := FOutput.Count;
  L('    .4byte 0  # RecordCount (patched)');
  EmitStrField(DirName);
  L('');
  L('.Lopdf_unit0_start:');
end;

procedure TOPDFEmitter.EmitPointer(AType: TPointerTypeDesc);
var
  CName: string;
  TargetID: UInt32;
  RecSize: Int;
begin
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);

  if AType.BaseType <> nil then
  begin
    EmitTypeDesc(AType.BaseType);
    TargetID := GetOrAllocTypeID(CanonicalName(AType.BaseType));
  end
  else
    TargetID := 0;

  RecSize := 10 + Length(ShownName(AType));
  L('');
  L('    # recPointer: ' + CName);
  EmitRecHdr(REC_POINTER, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .4byte ' + IntToStr(TargetID) + '  # TargetTypeID (0 = untyped)');
  EmitStrField(ShownName(AType));
end;

{ Only a class or an interface can be [Weak]; any other type keeps its own
  record, so a stray flag cannot describe a value as a box. }
function IsWeakable(AType: TTypeDesc): Boolean;
begin
  Result := (AType <> nil) and
            ((AType.Kind = tyClass) or (AType.Kind = tyInterface));
end;

function TOPDFEmitter.WeakRefName(AType: TTypeDesc): string;
begin
  Result := 'weak ' + CanonicalName(AType);
end;

function TOPDFEmitter.SlotTypeName(AType: TTypeDesc; AIsWeak: Boolean): string;
begin
  if AType = nil then
    Result := 'Pointer'
  else if AIsWeak and IsWeakable(AType) then
    Result := WeakRefName(AType)
  else
    Result := CanonicalName(AType);
end;

function TOPDFEmitter.EmitSlotType(AType: TTypeDesc; AIsWeak: Boolean): string;
begin
  Result := Self.SlotTypeName(AType, AIsWeak);
  if AType = nil then
    Exit;
  if AIsWeak and IsWeakable(AType) then
    Self.EmitWeakRef(AType)
  else
    EmitTypeDesc(AType);
end;

{ recWeakRef (26): the type of a [Weak] slot.  The slot holds the address of
  a weak box, or nil; the box's first word is the instance, nil once it has
  been destroyed, and for an interface its second word is the interface
  table, so the box reads as a strong value of the target type.  Laid out as
  recPointer: TypeID, TargetTypeID, Name. }
procedure TOPDFEmitter.EmitWeakRef(AType: TTypeDesc);
var
  CName, Shown: string;
  RecSize: Int;
begin
  CName := WeakRefName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);
  EmitTypeDesc(AType);

  Shown := '[Weak] ' + ShownName(AType);
  RecSize := 10 + Length(Shown);
  L('');
  L('    # recWeakRef: ' + CanonicalName(AType));
  EmitRecHdr(REC_WEAKREF, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CanonicalName(AType))) +
    '  # TargetTypeID');
  EmitStrField(Shown);
end;

procedure TOPDFEmitter.EmitOpaquePointer(AType: TTypeDesc);
var
  CName: string;
  RecSize: Int;
begin
  { tyPChar is an opaque C pointer with no tracked element type (see
    uSymbolTable.pas) — emit it as a recPointer with TargetTypeID = 0,
    the same "untyped pointer" encoding EmitPointer uses for Pointer. }
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);

  RecSize := 10 + Length(ShownName(AType));
  L('');
  L('    # recPointer: ' + CName);
  EmitRecHdr(REC_POINTER, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .4byte 0  # TargetTypeID (0 = untyped)');
  EmitStrField(ShownName(AType));
end;

procedure TOPDFEmitter.EmitArray(AType: TTypeDesc);
var
  CName, ElemName: string;
  ElemID: UInt32;
  SA: TStaticArrayTypeDesc;
  IsDyn, RecSize: Int;
begin
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);

  if AType.Kind = tyStaticArray then
  begin
    SA := TStaticArrayTypeDesc(AType);
    EmitTypeDesc(SA.ElementType);
    ElemName := CanonicalName(SA.ElementType);
    ElemID   := GetOrAllocTypeID(ElemName);
    IsDyn    := 0;
    { 12 fixed + name + 1×TArrayBound (16 bytes) }
    RecSize  := 12 + Length(ShownName(AType)) + 16;
    L('');
    L('    # recArray (static): ' + CName);
    EmitRecHdr(REC_ARRAY, RecSize);
    L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
    L('    .4byte ' + IntToStr(ElemID) + '  # ElementTypeID');
    L('    .byte 1  # Dimensions');
    L('    .byte ' + IntToStr(IsDyn) + '  # IsDynamic');
    EmitStrField(ShownName(AType));
    L('    .quad ' + IntToStr(SA.LowBound) + '  # LowerBound');
    L('    .quad ' + IntToStr(SA.HighBound) + '  # UpperBound');
  end
  else if AType.Kind = tyDynArray then
  begin
    EmitTypeDesc(TDynArrayTypeDesc(AType).ElementType);
    ElemName := CanonicalName(TDynArrayTypeDesc(AType).ElementType);
    ElemID   := GetOrAllocTypeID(ElemName);
    IsDyn    := 1;
    RecSize  := 12 + Length(ShownName(AType));
    L('');
    L('    # recArray (dynamic): ' + CName);
    EmitRecHdr(REC_ARRAY, RecSize);
    L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
    L('    .4byte ' + IntToStr(ElemID) + '  # ElementTypeID');
    L('    .byte 1  # Dimensions');
    L('    .byte ' + IntToStr(IsDyn) + '  # IsDynamic');
    EmitStrField(ShownName(AType));
  end
  else
  begin
    { Open array: a (data ptr, high) pair with no heap header.  ArrayKind=2
      tells the debugger to read the length from the variable's companion
      slot, not from data-4.  (FPC's dbgopdf.pas has no open-array concept;
      this is a Blaise extension to the OPDF format.) }
    EmitTypeDesc(TOpenArrayTypeDesc(AType).ElementType);
    ElemName := CanonicalName(TOpenArrayTypeDesc(AType).ElementType);
    ElemID   := GetOrAllocTypeID(ElemName);
    RecSize  := 12 + Length(ShownName(AType));
    L('');
    L('    # recArray (open): ' + CName);
    EmitRecHdr(REC_ARRAY, RecSize);
    L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
    L('    .4byte ' + IntToStr(ElemID) + '  # ElementTypeID');
    L('    .byte 1  # Dimensions');
    L('    .byte 2  # ArrayKind');
    EmitStrField(ShownName(AType));
  end;
end;

procedure TOPDFEmitter.EmitSet(AType: TSetTypeDesc);
var
  CName: string;
  BaseID: UInt32;
  SzB, RecSize: Int;
begin
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);

  EmitTypeDesc(AType.BaseType);
  BaseID := GetOrAllocTypeID(CanonicalName(AType.BaseType));

  SzB := AType.RawSize();
  { 4(TypeID)+4(BaseTypeID)+1(SzB)+4(LBound)+2(NameLen) }
  RecSize := 15 + Length(ShownName(AType));

  L('');
  L('    # recSet: ' + CName);
  EmitRecHdr(REC_SET, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .4byte ' + IntToStr(BaseID) + '  # BaseTypeID');
  L('    .byte ' + IntToStr(SzB) + '  # SizeInBytes');
  L('    .4byte 0  # LowerBound');
  EmitStrField(ShownName(AType));
end;

procedure TOPDFEmitter.EmitInterface(AType: TInterfaceTypeDesc);
var
  CName: string;
  ParentID: UInt32;
  I, MethodRecSize, RecSize: Int;
  MName: string;
begin
  CName := CanonicalName(AType);
  if HasBeenEmitted(CName) then Exit;
  MarkEmitted(CName);

  if AType.Parent <> nil then
  begin
    EmitInterface(AType.Parent);
    ParentID := GetOrAllocTypeID(CanonicalName(AType.Parent));
  end
  else
    ParentID := 0;

  MethodRecSize := 0;
  for I := 0 to AType.MethodCount() - 1 do
    MethodRecSize := MethodRecSize + 7 + Length(AType.MethodName(I));

  RecSize := 31 + Length(ShownName(AType)) + MethodRecSize;
  { 4(TypeID)+4(ParentID)+1(IntfType)+16(GUID)+4(MethodCount)+2(NameLen) = 31 }

  L('');
  L('    # recInterface: ' + CName);
  EmitRecHdr(REC_INTERFACE, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .4byte ' + IntToStr(ParentID) + '  # ParentTypeID');
  L('    .byte 0  # IntfType: itfCOM');
  L('    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0  # GUID (zeroed)');
  L('    .4byte ' + IntToStr(AType.MethodCount()) + '  # MethodCount');
  EmitStrField(ShownName(AType));
  for I := 0 to AType.MethodCount() - 1 do
  begin
    MName := AType.MethodName(I);
    L('    # method: ' + MName);
    L('    .4byte 0  # ReturnTypeID (0 = procedure)');
    L('    .byte 0  # ParamCount');
    EmitStrField(MName);
  end;
end;

procedure TOPDFEmitter.EmitProperties(AClass: TRecordTypeDesc);
var
  I: Int;
  PI: TPropertyInfo;
  PropTypeID, ClassTypeID: UInt32;
  ReadType, WriteType: Int;
  RecSize: Int;
  RF: TFieldInfo;
  ReadMethSym, WriteMethSym: string;
begin
  if AClass.Properties.Count = 0 then Exit;
  ClassTypeID := GetOrAllocTypeID(CanonicalName(AClass));
  for I := 0 to AClass.Properties.Count - 1 do
  begin
    PI := TPropertyInfo(AClass.Properties.Items[I]);
    if PI.TypeDesc <> nil then
      PropTypeID := GetOrAllocTypeID(CanonicalName(PI.TypeDesc))
    else
      PropTypeID := 0;

    { Determine read accessor type }
    if PI.ReadIsStaticVar then
      ReadType := PAT_NONE   { not in the instance }
    else if PI.ReadField <> '' then
      ReadType := PAT_FIELD
    else if PI.ReadMethod <> '' then
      ReadType := PAT_METHOD
    else
      ReadType := PAT_NONE;

    { Determine write accessor type }
    if PI.WriteIsStaticVar then
      WriteType := PAT_NONE
    else if PI.WriteField <> '' then
      WriteType := PAT_FIELD
    else if PI.WriteMethod <> '' then
      WriteType := PAT_METHOD
    else
      WriteType := PAT_NONE;

    { Method-backed accessors carry the getter/setter SYMBOL name so the
      debugger can resolve it via FindFunctionByName (which matches against the
      recFunctionScope name = ShownMember of the symbol) and inject the call.  The
      symbol itself is written as ReadAddr/WriteAddr below. }
    if ReadType = PAT_METHOD then
      ReadMethSym := MemberSymName(MethodOwnerSym(AClass), PI.ReadMethod)
    else
      ReadMethSym := '';
    if WriteType = PAT_METHOD then
      WriteMethSym := MemberSymName(MethodOwnerSym(AClass), PI.WriteMethod)
    else
      WriteMethSym := '';

    { Fixed-size payload (30 bytes) + the three variable-length strings.
      4(ClassTypeID)+4(PropTypeID)+1(ReadType)+1(WriteType)+8(ReadAddr)+
      8(WriteAddr)+2(ReadMethodNameLen)+2(WriteMethodNameLen)+2(NameLen). }
    RecSize := 32 + Length(ShownMember(ReadMethSym)) +
      Length(ShownMember(WriteMethSym)) + Length(PI.Name);

    L('');
    L('    # recProperty: ' + PI.Name);
    EmitRecHdr(REC_PROPERTY, RecSize);
    L('    .4byte ' + IntToStr(ClassTypeID) + '  # ClassTypeID');
    L('    .4byte ' + IntToStr(PropTypeID) + '  # PropertyTypeID');
    L('    .byte ' + IntToStr(ReadType) + '  # ReadType');
    L('    .byte ' + IntToStr(WriteType) + '  # WriteType');

    { ReadAddr }
    if ReadType = PAT_FIELD then
    begin
      RF := AClass.FindField(PI.ReadField);
      if RF <> nil then
        L('    .quad ' + IntToStr(RF.Offset) + '  # ReadAddr (field offset)')
      else
        L('    .quad 0  # ReadAddr (field not found)');
    end
    else if ReadType = PAT_METHOD then
      L('    .quad ' + AsmSym(ReadMethSym) + '  # ReadAddr (getter)')
    else
      L('    .quad 0  # ReadAddr (none)');

    { WriteAddr }
    if WriteType = PAT_FIELD then
    begin
      RF := AClass.FindField(PI.WriteField);
      if RF <> nil then
        L('    .quad ' + IntToStr(RF.Offset) + '  # WriteAddr (field offset)')
      else
        L('    .quad 0  # WriteAddr (field not found)');
    end
    else if WriteType = PAT_METHOD then
      L('    .quad ' + AsmSym(WriteMethSym) + '  # WriteAddr (setter)')
    else
      L('    .quad 0  # WriteAddr (none)');

    { The reader (TDefProperty) expects all three length words FIRST, then the
      three strings in order: ReadMethodName, WriteMethodName, Name. }
    L('    .2byte ' + IntToStr(Length(ShownMember(ReadMethSym))) + '  # ReadMethodNameLen');
    L('    .2byte ' + IntToStr(Length(ShownMember(WriteMethSym))) + '  # WriteMethodNameLen');
    L('    .2byte ' + IntToStr(Length(PI.Name)) + '  # NameLen');
    EmitNameData(ShownMember(ReadMethSym));
    EmitNameData(ShownMember(WriteMethSym));
    EmitNameData(PI.Name);
  end;
end;

procedure TOPDFEmitter.EmitConstantsFromList(AList: TObjectList);
var
  I: Int;
  C: TConstDecl;
  T: TTypeDesc;
  TypeID: UInt32;
  RecSize: Int;
begin
  for I := 0 to AList.Count - 1 do
  begin
    C := TConstDecl(AList.Items[I]);
    if C.IsFloat then
    begin
      { Floating-point constant: emit the 8-byte IEEE-754 Double via GAS
        .double (StrVal holds the raw literal text).  The debugger decodes
        ckReal as a Double. }
      TypeID  := GetOrAllocTypeID('Float64');
      RecSize := 19 + Length(C.Name);  { 11 fixed + 8 (Double value) + name }
      L('');
      L('    # recConstant: ' + C.Name);
      EmitRecHdr(REC_CONSTANT, RecSize);
      L('    .4byte ' + IntToStr(TypeID) + '  # TypeID');
      L('    .byte ' + IntToStr(CK_REAL) + '  # ConstKind: ckReal');
      L('    .4byte 8  # ValueLen');
      EmitNameLen(C.Name);
      L('    .double ' + C.StrVal + '  # Value');
      EmitNameData(C.Name);
    end
    else if C.IsString then
    begin
      TypeID  := GetOrAllocTypeID('AnsiString');
      RecSize := 11 + Length(C.StrVal) + Length(C.Name);
      L('');
      L('    # recConstant: ' + C.Name);
      EmitRecHdr(REC_CONSTANT, RecSize);
      L('    .4byte ' + IntToStr(TypeID) + '  # TypeID');
      L('    .byte ' + IntToStr(CK_STRING) + '  # ConstKind: ckString');
      L('    .4byte ' + IntToStr(Length(C.StrVal)) + '  # ValueLen');
      EmitNameLen(C.Name);
      if Length(C.StrVal) > 0 then
        L('    .ascii "' + EscapeAsciiStr(C.StrVal) + '"  # Value');
      EmitNameData(C.Name);
    end
    else
    begin
      { Ordinal constant.  A typed ordinal (e.g. Boolean) carries its type so
        the debugger renders it symbolically (True/False); untyped integers
        use TypeID 0. }
      TypeID := 0;
      T := FindNamedType(C.TypeName);
      if (T <> nil) and HasBeenEmitted(CanonicalName(T)) then
        TypeID := GetOrAllocTypeID(CanonicalName(T));
      RecSize := 19 + Length(C.Name);  { 11 fixed + 8 (Int64 value) + name }
      L('');
      L('    # recConstant: ' + C.Name);
      EmitRecHdr(REC_CONSTANT, RecSize);
      L('    .4byte ' + IntToStr(TypeID) + '  # TypeID');
      L('    .byte ' + IntToStr(CK_ORD) + '  # ConstKind: ckOrd');
      L('    .4byte 8  # ValueLen');
      EmitNameLen(C.Name);
      L('    .quad ' + IntToStr(C.IntVal) + '  # Value');
      EmitNameData(C.Name);
    end;
  end;
end;

procedure TOPDFEmitter.EmitConstants;
begin
  if FUnit <> nil then
  begin
    EmitConstantsFromList(FUnit.IntfBlock.ConstDecls);
    EmitConstantsFromList(FUnit.ImplBlock.ConstDecls);
  end
  else if FProgram <> nil then
    EmitConstantsFromList(FProgram.Block.ConstDecls);
end;

procedure TOPDFEmitter.EmitTypesFromBlock(ABlock: TBlock);
var
  I, J: Int;
  TD: TTypeDecl;
  TDesc: TTypeDesc;
  NestedList: TObjectList;
begin
  if Self.ActiveSymTable() = nil then Exit;
  for I := 0 to ABlock.TypeDecls.Count - 1 do
  begin
    TD := TTypeDecl(ABlock.TypeDecls.Items[I]);
    TDesc := DeclaredType(TD);
    if TDesc <> nil then
      EmitTypeDesc(TDesc);
    { A nested `type` section is not in ABlock.TypeDecls — it hangs off the
      enclosing class/record def.  Without this the debugger has no layout
      for TOuter.TInner, so a variable of that type is uninspectable
      (GH #175 Stage 3). }
    NestedList := nil;
    if TD.Def is TClassTypeDef then
      NestedList := TClassTypeDef(TD.Def).NestedTypeDecls
    else if TD.Def is TRecordTypeDef then
      NestedList := TRecordTypeDef(TD.Def).NestedTypeDecls;
    if NestedList <> nil then
      for J := 0 to NestedList.Count - 1 do
      begin
        TDesc := TTypeDesc(TTypeDecl(NestedList.Items[J]).ResolvedDesc);
        if TDesc <> nil then
          EmitTypeDesc(TDesc);
      end;
  end;
end;

procedure TOPDFEmitter.EmitAllTypes;
var
  I: Int;
  GI: TGenericInstance;
  ST: TSymbolTable;
  GIList: TObjectList;
begin
  EmitUtf8Str();
  ST := Self.ActiveSymTable();
  if ST <> nil then
  begin
    EmitPrimitive(ST.TypeInteger);
    EmitPrimitive(ST.TypeInt64);
    EmitPrimitive(ST.TypeByte);
    EmitPrimitive(ST.TypeBoolean);
  end;
  if FUnit <> nil then
  begin
    EmitTypesFromBlock(FUnit.IntfBlock);
    EmitTypesFromBlock(FUnit.ImplBlock);
    GIList := FUnit.GenericInstances;
  end
  else
  begin
    EmitTypesFromBlock(FProgram.Block);
    GIList := FProgram.GenericInstances;
  end;
  for I := 0 to GIList.Count - 1 do
  begin
    GI := TGenericInstance(GIList.Items[I]);
    if (GI.TypeDesc <> nil) and (GI.TypeDesc.Kind = tyClass) then
      EmitTypeDesc(GI.TypeDesc);
  end;
  { Facts path: parameter/local types are often anonymous (e.g. an
    open-array param 'array of Integer') and never appear in TypeDecls,
    so emit every frame slot's type here.  EmitTypeDesc dedupes against
    types already written above. }
  EmitFactsTypes();
end;

procedure TOPDFEmitter.EmitFactsTypes;
var
  I, J: Int;
  F: TDbgFunc;
  V: TDbgVar;
begin
  if FFacts = nil then Exit;
  for I := 0 to FFacts.Funcs.Count - 1 do
  begin
    F := TDbgFunc(FFacts.Funcs.Items[I]);
    for J := 0 to F.Vars.Count - 1 do
    begin
      V := TDbgVar(F.Vars.Items[J]);
      EmitSlotType(V.TypeDesc, V.IsWeak);
    end;
  end;
end;

procedure TOPDFEmitter.EmitGlobalVarsFromList(AList: TObjectList);
var
  I, J: Int;
  V: TVarDecl;
begin
  for I := 0 to AList.Count - 1 do
  begin
    V := TVarDecl(AList.Items[I]);
    if not V.IsGlobal then Continue;
    { an arm64 threadvar is a Mach-O TLV with no '_g.' storage symbol; the
      record would point at nothing }
    if V.IsThreadVar and (FTargetArch = 4) then Continue;
    for J := 0 to V.Names.Count - 1 do
      EmitGlobalVar(V.Names.Strings[J], V.ResolvedType, False, V.IsWeak);
  end;
end;

{ Static (class-level) variables are shared global pointer/value slots, not
  instance fields, so they are not in any block's var-decl list and EmitFields
  (instance fields only) skips them.  Emit one recGlobalVar per IsClassVar field
  under its mangled ClassVarEmitName so a debugger can print TFoo.FInstance. }
procedure TOPDFEmitter.EmitStaticVarsFromFields(Flds: TObjectList);
var
  K, N: Int;
  FDecl: TFieldDecl;
  Nm: string;
begin
  if Flds = nil then Exit;
  for K := 0 to Flds.Count - 1 do
  begin
    FDecl := TFieldDecl(Flds.Items[K]);
    if not FDecl.IsClassVar then Continue;
    for N := 0 to FDecl.Names.Count - 1 do
    begin
      if (FDecl.ClassVarEmitName <> '') and (FDecl.Names.Count = 1) then
        Nm := FDecl.ClassVarEmitName
      else
        Continue;  { multi-name static vars carry no per-name emit label yet }
      EmitGlobalVar(Nm, FDecl.ResolvedType, True, FDecl.IsWeak);
    end;
  end;
end;

procedure TOPDFEmitter.EmitStaticVarsFromBlock(ABlock: TBlock);
var
  I: Int;
  TD: TTypeDecl;
begin
  if ABlock = nil then Exit;
  for I := 0 to ABlock.TypeDecls.Count - 1 do
  begin
    TD := TTypeDecl(ABlock.TypeDecls.Items[I]);
    if TD.Def is TClassTypeDef then
      EmitStaticVarsFromFields(TClassTypeDef(TD.Def).Fields)
    else if TD.Def is TRecordTypeDef then
      EmitStaticVarsFromFields(TRecordTypeDef(TD.Def).Fields);
  end;
end;

{ The static vars of generic instances: one shared slot each, under the
  bare emit name every instantiating object agrees on. }
procedure TOPDFEmitter.EmitStaticVarsFromInstances(AInstances,
  ARecInstances: TObjectList);
var
  I: Int;
begin
  if AInstances <> nil then
    for I := 0 to AInstances.Count - 1 do
      if TGenericInstance(AInstances.Items[I]).ClassDef <> nil then
        EmitStaticVarsFromFields(
          TGenericInstance(AInstances.Items[I]).ClassDef.Fields);
  if ARecInstances <> nil then
    for I := 0 to ARecInstances.Count - 1 do
      if TGenericRecordInstance(ARecInstances.Items[I]).RecordDef <> nil then
        EmitStaticVarsFromFields(
          TGenericRecordInstance(ARecInstances.Items[I]).RecordDef.Fields);
end;

procedure TOPDFEmitter.EmitGlobalVars;
begin
  if FUnit <> nil then
  begin
    EmitGlobalVarsFromList(FUnit.IntfBlock.Decls);
    EmitGlobalVarsFromList(FUnit.ImplBlock.Decls);
    EmitStaticVarsFromBlock(FUnit.IntfBlock);
    EmitStaticVarsFromBlock(FUnit.ImplBlock);
    EmitStaticVarsFromInstances(FUnit.GenericInstances,
      FUnit.GenericRecordInstances);
  end
  else if FProgram <> nil then
  begin
    EmitGlobalVarsFromList(FProgram.Block.Decls);
    EmitStaticVarsFromBlock(FProgram.Block);
    EmitStaticVarsFromInstances(FProgram.GenericInstances,
      FProgram.GenericRecordInstances);
  end;
end;

procedure TOPDFEmitter.SetFacts(AFacts: TDbgFacts);
begin
  FFacts := AFacts;
end;

procedure TOPDFEmitter.EmitFactParameter(AVar: TDbgVar; var ADeclIdx: Int);
var
  CName: string;
  RecSize: Int;
begin
  CName := Self.SlotTypeName(AVar.TypeDesc, AVar.IsWeak);
  RecSize := 9 + Length(AVar.Name);
  L('');
  L('    # recParameter: ' + AVar.Name);
  EmitRecHdr(REC_PARAMETER, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  if AVar.IsVarParam then
    L('    .byte 1  # IsVar')
  else
    L('    .byte 0  # IsVar');
  if AVar.IsConstParam then
    L('    .byte 1  # IsConst')
  else
    L('    .byte 0  # IsConst');
  L('    .byte 0  # IsOut');
  EmitNameLen(AVar.Name);
  EmitNameData(AVar.Name);
  ADeclIdx := ADeclIdx + 1;
end;

procedure TOPDFEmitter.EmitFactLocalVar(AVar: TDbgVar; AScopeID: Int;
  var ADeclIdx: Int);
var
  CName: string;
  RecSize: Int;
begin
  CName := Self.SlotTypeName(AVar.TypeDesc, AVar.IsWeak);
  RecSize := 17 + Length(AVar.Name);
  { Open-array locals carry an extra trailing 4-byte field: the companion
    '.high' slot offset.  Account for it in the record size. }
  if AVar.IsOpenArray then
    RecSize := RecSize + 4;
  L('');
  L('    # recLocalVar: ' + AVar.Name + ' (rbp' +
    IntToStr(AVar.RbpOffset) + ')');
  EmitRecHdr(REC_LOCALVAR, RecSize);
  L('    .4byte ' + IntToStr(GetOrAllocTypeID(CName)) + '  # TypeID');
  L('    .4byte ' + IntToStr(AScopeID) + '  # ScopeID');
  if AVar.IsOpenArray then
    L('    .byte ' + IntToStr(LOC_OPENARRAY) + '  # LocationExpr (open-array)')
  else if AVar.Indirect then
    L('    .byte ' + IntToStr(LOC_RBP_INDIRECT) +
      '  # LocationExpr (RBP-relative indirect)')
  else
    L('    .byte ' + IntToStr(LOC_RBP) + '  # LocationExpr (RBP-relative)');
  L('    .2byte ' + IntToStr(ADeclIdx) + '  # DeclIndex');
  EmitNameLen(AVar.Name);
  L('    .4byte ' + IntToStr(AVar.RbpOffset) + '  # LocationData (RBP offset)');
  if AVar.IsOpenArray then
    L('    .4byte ' + IntToStr(AVar.HighRbpOffset) +
      '  # CompanionData (_high RBP offset)');
  EmitNameData(AVar.Name);
  ADeclIdx := ADeclIdx + 1;
end;

{ Facts-driven scopes: exact LowPC/HighPC from codegen labels, every frame
  slot with its real %rbp offset (parameters get BOTH a recParameter for
  signature info and a recLocalVar so the debugger can locate the value),
  and one recLineInfo per STATEMENT label — line breakpoints and stepping
  work at statement granularity. }
procedure TOPDFEmitter.EmitFunctionScopesFromFacts;
var
  I, J, ScopeID, DeclIdx, ParamIdx, RecSize, ParentID: Int;
  F: TDbgFunc;
  V: TDbgVar;
  LineF: TDbgLine;
  LineFile: string;
begin
  ScopeID := 0;
  DeclIdx := 0;
  for I := 0 to FFacts.Funcs.Count - 1 do
  begin
    F := TDbgFunc(FFacts.Funcs.Items[I]);
    ScopeID := ScopeID + 1;
    { the I-th function is ScopeID I + 1; a nested routine may be emitted
      before the routine enclosing it, so search the whole list }
    ParentID := 0;
    if F.ParentSymbol <> '' then
      for J := 0 to FFacts.Funcs.Count - 1 do
        if TDbgFunc(FFacts.Funcs.Items[J]).SymbolName = F.ParentSymbol then
        begin
          ParentID := J + 1;
          Break;
        end;

    RecSize := 28 + Length(DisplayName(F.SymbolName));
    L('');
    L('    # recFunctionScope: ' + F.SymbolName);
    EmitRecHdr(REC_FUNCSCOPE, RecSize);
    L('    .4byte ' + IntToStr(ScopeID) + '  # ScopeID');
    L('    .quad ' + F.SymbolName + '  # LowPC');
    if F.EndLabel <> '' then
      L('    .quad ' + F.EndLabel + '  # HighPC (exact end label)')
    else
      L('    .quad 0  # HighPC (no end label recorded)');
    L('    .2byte ' + IntToStr(DeclIdx) + '  # DeclIndex');
    EmitStrField(DisplayName(F.SymbolName));
    L('    .4byte ' + IntToStr(ParentID) + '  # ParentScopeID');
    DeclIdx := DeclIdx + 1;

    ParamIdx := 0;
    for J := 0 to F.Vars.Count - 1 do
    begin
      V := TDbgVar(F.Vars.Items[J]);
      if V.IsParam then
        EmitFactParameter(V, ParamIdx);
    end;
    ParamIdx := 0;
    for J := 0 to F.Vars.Count - 1 do
    begin
      V := TDbgVar(F.Vars.Items[J]);
      EmitFactLocalVar(V, ScopeID, ParamIdx);
    end;

    { Per-function source file: unit functions carry their own .pas path
      (recorded by the backend at emission time) so break file:line works
      inside units; empty means the program's main source file. }
    if F.SourceFile <> '' then
      LineFile := F.SourceFile
    else
      LineFile := FSourceFile;
    RecSize := 16 + Length(LineFile);
    for J := 0 to F.Lines.Count - 1 do
    begin
      LineF := TDbgLine(F.Lines.Items[J]);
      L('');
      L('    # recLineInfo: line ' + IntToStr(LineF.Line) + ' in ' + F.SymbolName);
      EmitRecHdr(REC_LINEINFO, RecSize);
      L('    .quad ' + LineF.LabelName + '  # Address (statement label)');
      L('    .4byte ' + IntToStr(LineF.Line) + '  # LineNumber');
      L('    .2byte ' + IntToStr(LineF.Col) + '  # ColumnNumber');
      EmitStrField(LineFile);
    end;
  end;
end;

procedure TOPDFEmitter.EmitFunctionScopes;
var
  I, J, ScopeID, DeclIdx: Int;
  M: TMethodDecl;
  Decls: TObjectList;
  Labels: TStringList;
  NextLabel: string;
  TD: TTypeDecl;
  CD: TClassTypeDef;
  RD: TRecordTypeDef;
begin
  { Gather every function with a body: standalone procedures/functions from
    ProcDecls, plus class and record METHODS — after semantic analysis the
    implementation bodies live on the type declarations' method lists (the
    ProcDecls impl entries are body-less matching stubs).  Without this walk
    no method — destructors included — ever got a scope record. }
  if FFacts <> nil then
  begin
    EmitFunctionScopesFromFacts();
    Exit;
  end;
  { Non-facts (approximate AST-walk) path is whole-program only.  Per-unit
    incremental compilation only embeds OPDF when the backend produced exact
    debug facts (native); the QBE backend produces none, so a unit-mode
    emitter without facts emits no function scopes (acceptable: native is the
    debug backend, see CLAUDE.md). }
  if FProgram = nil then Exit;
  Decls  := TObjectList.Create(False);
  Labels := TStringList.Create();
  try
    for I := 0 to FProgram.Block.ProcDecls.Count - 1 do
    begin
      M := TMethodDecl(FProgram.Block.ProcDecls.Items[I]);
      if M.IsExternal or (M.Body = nil) then Continue;
      Decls.Add(M);
      Labels.Add(FuncLabel(M));
    end;
    for I := 0 to FProgram.Block.TypeDecls.Count - 1 do
    begin
      TD := TTypeDecl(FProgram.Block.TypeDecls.Items[I]);
      if TD.Def is TClassTypeDef then
      begin
        CD := TClassTypeDef(TD.Def);
        for J := 0 to CD.Methods.Count - 1 do
        begin
          M := TMethodDecl(CD.Methods.Items[J]);
          if M.IsExternal or (M.Body = nil) then Continue;
          Decls.Add(M);
          if M.OwnerTypeName <> '' then
            Labels.Add(FuncLabel(M))
          else
            Labels.Add(MemberSymName(TD.Name, M.Name));
        end;
      end
      else if TD.Def is TRecordTypeDef then
      begin
        RD := TRecordTypeDef(TD.Def);
        if RD.Methods <> nil then
          for J := 0 to RD.Methods.Count - 1 do
          begin
            M := TMethodDecl(RD.Methods.Items[J]);
            if M.IsExternal or (M.Body = nil) then Continue;
            Decls.Add(M);
            if M.OwnerTypeName <> '' then
              Labels.Add(FuncLabel(M))
            else
              Labels.Add(MemberSymName(TD.Name, M.Name));
          end;
      end;
    end;

    ScopeID := 0;
    DeclIdx := 0;
    for I := 0 to Decls.Count - 1 do
    begin
      M := TMethodDecl(Decls.Items[I]);
      ScopeID := ScopeID + 1;
      NextLabel := '';
      if I + 1 < Labels.Count then
        NextLabel := Labels.Strings[I + 1];
      EmitFunctionScope(M, ScopeID, DeclIdx, NextLabel, Labels.Strings[I]);
      EmitParameters(M);
      if M.Body <> nil then
        EmitLocalVars(M.Body, ScopeID);
      EmitLineInfoForBlock(M.Body, Labels.Strings[I], Labels.Strings[I]);
      DeclIdx := DeclIdx + 1;
    end;

    { Main program body — emit as a function scope keyed on 'main' }
    if FProgram.Block.Stmts.Count > 0 then
    begin
      ScopeID := ScopeID + 1;
      EmitFunctionScope_Main(ScopeID, DeclIdx);
    end;
  finally
    Labels.Free();
    Decls.Free();
  end;
end;

procedure TOPDFEmitter.CollectStmtLines(AStmt: TASTStmt; ALines: TStringList);
var
  I: Int;
  Key: string;
begin
  if AStmt = nil then Exit;
  if AStmt.Line > 0 then
  begin
    Key := IntToStr(AStmt.Line);
    if ALines.IndexOf(Key) < 0 then
      ALines.AddObject(Key, TObject(UInt(AStmt.Col)));
  end;
  if AStmt is TCompoundStmt then
  begin
    for I := 0 to TCompoundStmt(AStmt).Stmts.Count - 1 do
      CollectStmtLines(TASTStmt(TCompoundStmt(AStmt).Stmts.Items[I]), ALines);
  end
  else if AStmt is TIfStmt then
  begin
    CollectStmtLines(TIfStmt(AStmt).ThenStmt, ALines);
    CollectStmtLines(TIfStmt(AStmt).ElseStmt, ALines);
  end
  else if AStmt is TWhileStmt then
    CollectStmtLines(TWhileStmt(AStmt).Body, ALines)
  else if AStmt is TRepeatStmt then
    CollectStmtLines(TRepeatStmt(AStmt).Body, ALines)
  else if AStmt is TForStmt then
    CollectStmtLines(TForStmt(AStmt).Body, ALines)
  else if AStmt is TForInStmt then
    CollectStmtLines(TForInStmt(AStmt).WalkBody(), ALines)
  else if AStmt is TTryFinallyStmt then
  begin
    CollectStmtLines(TTryFinallyStmt(AStmt).TryBody, ALines);
    CollectStmtLines(TTryFinallyStmt(AStmt).FinallyBody, ALines);
  end
  else if AStmt is TTryExceptStmt then
  begin
    CollectStmtLines(TTryExceptStmt(AStmt).TryBody, ALines);
    CollectStmtLines(TTryExceptStmt(AStmt).ExceptBody, ALines);
  end
  else if AStmt is TCaseStmt then
  begin
    for I := 0 to TCaseStmt(AStmt).Branches.Count - 1 do
      CollectStmtLines(TCaseBranch(TCaseStmt(AStmt).Branches.Items[I]).Stmt, ALines);
    CollectStmtLines(TCaseStmt(AStmt).ElseStmt, ALines);
  end;
end;

procedure TOPDFEmitter.EmitLineInfoForBlock(ABlock: TBlock;
  const AFuncLabel, AFuncName: string);
var
  Lines: TStringList;
  I, LineNum, ColNum, RecSize: Int;
begin
  Lines := TStringList.Create();
  try
    for I := 0 to ABlock.Stmts.Count - 1 do
      CollectStmtLines(TASTStmt(ABlock.Stmts.Items[I]), Lines);
    if Lines.Count = 0 then Exit;
    RecSize := 16 + Length(FSourceFile);
    for I := 0 to Lines.Count - 1 do
    begin
      LineNum := StrToInt(Lines.Strings[I]);
      ColNum := Int(UInt(Lines.Objects[I]));
      L('');
      L('    # recLineInfo: line ' + Lines.Strings[I] + ' in ' + AFuncName);
      EmitRecHdr(REC_LINEINFO, RecSize);
      L('    .quad ' + AsmSym(AFuncLabel) + '  # Address (function start; per-stmt addr needs QBE label support)');
      L('    .4byte ' + IntToStr(LineNum) + '  # LineNumber');
      L('    .2byte ' + IntToStr(ColNum) + '  # ColumnNumber');
      EmitStrField(FSourceFile);
    end;
  finally
    Lines.Free();
  end;
end;

procedure TOPDFEmitter.EmitLineInfoForScope(AMethod: TMethodDecl);
begin
  if AMethod.Body = nil then Exit;
  EmitLineInfoForBlock(AMethod.Body, FuncLabel(AMethod), AMethod.Name);
end;

procedure TOPDFEmitter.PatchTotalRecords;
begin
  { Stream-terminated mode: TotalRecords stays 0.  Readers (pdr) ignore the
    field and read records until section EOF, skipping any subsequent 32-byte
    'OPDF' headers from concatenated per-unit blocks.  Patching a real count
    here would be wrong once the linker concatenates sections, so this is a
    deliberate no-op. }
end;

procedure TOPDFEmitter.PatchUnitDirRecordCount;
begin
  { RecordCount for the unit = all records except the directory record itself }
  if FUnitDirRecCountIdx >= 0 then
    FOutput.Strings[FUnitDirRecCountIdx] := Self.Line('    .4byte ' +
      IntToStr(FRecordCount - 1) + '  # RecordCount');
end;

procedure TOPDFEmitter.DoEmit;
begin
  if FDone then Exit;
  FDone := True;
  EmitSection();
  EmitHeader();
  { recUnitDirectory is emitted ONLY by the program object (pdr ignores it).
    Units omit it; their records are read in stream-terminated mode. }
  if FProgram <> nil then
    EmitUnitDirectory();
  EmitAllTypes();
  EmitGlobalVars();
  EmitConstants();
  { recRuntimeHelper records are emitted ONLY by the program object (one set
    per binary) — the RTL release routines are global symbols, not per-unit. }
  if FProgram <> nil then
    EmitRuntimeHelpers();
  EmitFunctionScopes();
  PatchTotalRecords();
  PatchUnitDirRecordCount();
end;

procedure TOPDFEmitter.EmitToFile(const AFileName: string);
begin
  DoEmit();
  FOutput.SaveToFile(AFileName);
end;

function TOPDFEmitter.GetOutput: string;
begin
  DoEmit();
  Result := FOutput.Text;
end;

end.
