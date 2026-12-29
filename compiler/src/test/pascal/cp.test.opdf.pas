{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.opdf;

interface

uses
  Classes, SysUtils, StrUtils, blaise.testing,
  uLexer, uParser, uAST, uSemantic, uDebugOPDF, uDebugFacts,
  blaise.codegen.native, blaise.codegen.target, cp.test.harness, uStrCompat;

type
  TOPDFTests = class(TTestCase)
  private
    FOPDF: string;   { the OPDF text of the last UnitOPDFUndefinedSyms }
    function GenOPDF(const ASrc: string): string;
    function Contains(const AText, AFragment: string): Boolean;
    { Compiles AProgSrc together with the unit AUnitSrc for ATarget with
      OPDF enabled, and returns the linker symbols the OPDF section
      references (.quad <sym>) that the generated assembly never defines,
      one per line ('' = all resolve).  AUnitMode emits the unit's own
      section (CreateForUnit), as the driver does for a unit compiled to an
      object of its own; otherwise the program's whole-program section. }
    function UnitOPDFUndefinedSyms(const AUnitSrc, AProgSrc,
      ATarget: string; AUnitMode: Boolean = False): string;
    { the record that '# ' + AHeader introduces in FOPDF, and its TypeID
      line; '' if there is none }
    function RecordText(const AHeader: string): string;
    function TypeIDOf(const AHeader: string): string;
    procedure CheckSameNamedTypes(const ATarget: string);
    { The TypeID line of the first record whose header starts with APrefix,
      or of field AField inside it when AField is not empty. }
    function TypeIDAt(const APrefix, AField: string): string;
    procedure CheckWeakRefs(const ATarget: string);
  published
    { BUG-20261214-opdf-unit-global-bare-symbol.  A unit compiled on its own
      with --debug-opdf describes its module variables with the symbols the
      backend stores them under: owner-prefixed (My_Dotted_GCount) on x86-64
      as on arm64.  x86-64 named the bare variable, which nothing defines;
      the link turned it into a libc import that lazy binding never touched,
      and binding at load time (full RELRO) refused to start the program. }
    procedure TestOPDF_UnitMode_ModuleVars_SymbolsDefined_X86_64;
    procedure TestOPDF_UnitMode_ModuleVars_SymbolsDefined_Arm64;
    procedure TestOPDF_SectionDeclaration;
    procedure TestOPDF_HeaderMagic;
    procedure TestOPDF_HeaderVersion;
    procedure TestOPDF_HeaderTargetArch;
    procedure TestOPDF_TotalRecordsStreamTerminated;
    procedure TestOPDF_Primitive_Integer;
    procedure TestOPDF_Primitive_Boolean;
    procedure TestOPDF_Primitive_Int64;
    procedure TestOPDF_Primitive_Double_SubKindFloat;
    procedure TestOPDF_Primitive_Single_SubKindFloat;
    { Int8 is described as a signed 1-byte integer, so pdr sign-extends it }
    procedure TestOPDF_Primitive_Int8_Signed;
    procedure TestOPDF_AnsiStr_Record;
    { A string constant whose value contains a double-quote, newline or
      backslash must be C-escaped in the recConstant `.ascii` line, else the
      literal closes early and the assembler sees a garbage mnemonic. }
    procedure TestOPDF_StringConst_SpecialChars_Escaped;
    procedure TestOPDF_GlobalVar_QuadLabel;
    procedure TestOPDF_GlobalVar_RecType;
    procedure TestOPDF_Enum_RecType;
    procedure TestOPDF_Enum_MemberName;
    procedure TestOPDF_Class_RecType;
    procedure TestOPDF_Class_VtableRef;
    procedure TestOPDF_FunctionScope_RecType;
    procedure TestOPDF_MethodScope_Emitted;
    procedure TestOPDF_DestructorScope_Emitted;
    { each function scope ends with the ScopeID of its enclosing routine
      (0 for a top-level one), resolved even when the nested routine is
      emitted before its parent; the record size counts the field }
    procedure TestOPDF_Facts_ParentScopeID;
    { Facts-driven emission (native backend): exact HighPC end labels, real
      RBP offsets, per-statement line records. }
    procedure TestOPDF_Facts_ExactScopeAndLocals;
    procedure TestOPDF_Facts_PerStatementLines;
    procedure TestOPDF_FunctionScope_LowPC;
    { TBox<TRec>'s method over the program's TRec, whose symbol has the
      program's name in it }
    procedure TestOPDF_InstanceOverAProgramType;
    procedure TestOPDF_Parameter_RecType;
    procedure TestOPDF_LocalVar_RecType;
    procedure TestOPDF_LocalVar_RBPOffset;
    procedure TestOPDF_LineInfo_RecType;
    procedure TestOPDF_LineInfo_FileName;
    procedure TestOPDF_LineInfo_LineNumber;
    procedure TestOPDF_MainScope_RecType;
    procedure TestOPDF_MainScope_LowPC;
    procedure TestOPDF_MainScope_LineInfo;
    { Step 6c }
    procedure TestOPDF_Pointer_RecType;
    procedure TestOPDF_Array_Static_RecType;
    procedure TestOPDF_Array_Static_IsDynamic;
    procedure TestOPDF_Array_MultiDim_EmitsNestedRecords;
    procedure TestOPDF_Array_OpenArray_ArrayKind;
    procedure TestOPDF_OpenArray_CompanionLocation;
    procedure TestOPDF_LocationData_BeyondSixteenBits;
    procedure TestOPDF_StringConst_ValueLen_BeyondSixteenBits;
    procedure TestOPDF_Set_RecType;
    procedure TestOPDF_Set_SizeInBytes;
    procedure TestOPDF_Property_RecType;
    procedure TestOPDF_Property_MethodBacked_LayoutIntact;
    procedure TestOPDF_Property_OverStaticVar_HasNoFieldAccess;
    procedure TestOPDF_Interface_RecType;
    procedure TestOPDF_Constant_OrdRecord;
    procedure TestOPDF_Constant_OrdValue;
    procedure TestOPDF_Constant_StrRecord;
    procedure TestOPDF_Constant_BooleanTyped;
    procedure TestOPDF_Constant_Real;
    procedure TestOPDF_UnitDir_Present;
    procedure TestOPDF_UnitDir_UnitCount;
    { recRuntimeHelper — RTL release routines the debugger injects to free a
      +1 transient an injected property getter returns. }
    procedure TestOPDF_RuntimeHelper_StringRelease;
    procedure TestOPDF_RuntimeHelper_DynArrayRelease;
    procedure TestOPDF_RuntimeHelper_KindOrdinals;
    { the two debugger hooks: pdr breaks on _Raise (kind 2) and on
      _RuntimeError (kind 3) to stop where an exception is raised or a
      fatal runtime error ends the program }
    procedure TestOPDF_RuntimeHelper_Raise;
    procedure TestOPDF_RuntimeHelper_RuntimeError;
    { GH #253: every symbol a unit's OPDF section references must be one the
      unit's own codegen defines -- a generic instance's vtable and property
      accessors are bare (unit-independent), and arm64 spells a dotted
      unit's class prefix with its dot. }
    procedure TestOPDF_Unit_GenericInstance_SymbolsDefined_X86_64;
    procedure TestOPDF_Unit_GenericInstance_SymbolsDefined_Arm64;
    procedure TestOPDF_Unit_DottedUnitClass_SymbolsDefined_X86_64;
    procedure TestOPDF_Unit_DottedUnitClass_SymbolsDefined_Arm64;
    { two routines' types of one name have a record each, under the name as
      written; the second routine's variables were described by the first's }
    procedure TestOPDF_SameNamedLocalTypes_EachDescribed;
    { a unit's type and the program's of one name: each section describes its
      own, and a variable refers to the one it has }
    procedure TestOPDF_SameNamedUnitTypes_EachDescribed_X86_64;
    procedure TestOPDF_SameNamedUnitTypes_EachDescribed_Arm64;
    { a [Weak] slot holds a weak box, not the instance: every weak field,
      global and local is typed by a recWeakRef naming its class or
      interface, and a strong slot keeps the class itself }
    procedure TestOPDF_WeakSlots_TypedByWeakRef_X86_64;
    procedure TestOPDF_WeakSlots_TypedByWeakRef_Arm64;
    { without backend facts, a weak local is described from its declaration
      and its recWeakRef is emitted with it }
    procedure TestOPDF_WeakLocal_WithoutFacts;
  end;

implementation

function TOPDFTests.GenOPDF(const ASrc: string): string;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  E:  TOPDFEmitter;
begin
  L  := TLexer.Create(ASrc);
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    E := TOPDFEmitter.Create(Pr, 'test.pas');
    try
      Result := E.GetOutput();
    finally
      E.Free();
    end;
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

function TOPDFTests.Contains(const AText, AFragment: string): Boolean;
begin
  Result := Pos(AFragment, AText) > 0;
end;

{ ------------------------------------------------------------------ }

procedure TOPDFTests.TestOPDF_SectionDeclaration;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('section directive present', Contains(IR, '.section .opdf'));
end;

procedure TOPDFTests.TestOPDF_HeaderMagic;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('OPDF magic bytes present', Contains(IR, '.byte 79, 80, 68, 70'));
end;

procedure TOPDFTests.TestOPDF_HeaderVersion;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  { Version 2: LocalVar LocationData/CompanionData and Constant ValueLen
    are 4 bytes.  pdr reads this version only, and names a mismatch. }
  AssertTrue('version 2', Contains(IR, '.2byte 2                        # Version'));
end;

procedure TOPDFTests.TestOPDF_HeaderTargetArch;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  E:  TOPDFEmitter;
  IR: string;
begin
  { TargetArch selects the debugger's architecture adapter (opdf_types:
    archX86_64 = 2, archAArch64 = 4).  It was hard-coded to 2 for every
    target; the driver now sets it from the build target. }
  IR := GenOPDF('program P; begin end.');
  AssertTrue('default is archX86_64', Contains(IR, '.byte 2                        # TargetArch'));
  L  := TLexer.Create('program P; begin end.');
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  try
    A.Analyse(Pr);
    E := TOPDFEmitter.Create(Pr, 'test.pas');
    try
      E.TargetArch := 4;
      IR := E.GetOutput();
    finally
      E.Free();
    end;
  finally
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
  AssertTrue('arm64 is archAArch64', Contains(IR, '.byte 4                        # TargetArch: archAArch64'));
end;

procedure TOPDFTests.TestOPDF_TotalRecordsStreamTerminated;
var
  IR: string;
begin
  { Stream-terminated mode: TotalRecords stays 0 so per-unit .opdf sections
    concatenate at link time (the reader reads to section EOF, skipping any
    further 'OPDF' magic headers).  pdr ignores the count entirely. }
  IR := GenOPDF('program P; var X: Int; begin end.');
  AssertTrue('TotalRecords is the stream-terminated zero',
    Contains(IR, '.4byte 0                        # TotalRecords (0 = stream-terminated)'));
end;

procedure TOPDFTests.TestOPDF_Primitive_Integer;
var
  IR: string;
begin
  IR := GenOPDF('program P; var X: Int32; begin end.');
  AssertTrue('recPrimitive Int32 comment', Contains(IR, '# recPrimitive: Int32'));
  AssertTrue('Int32 name emitted', Contains(IR, '.ascii "Int32"'));
end;

procedure TOPDFTests.TestOPDF_Primitive_Boolean;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('recPrimitive Boolean present', Contains(IR, '# recPrimitive: Boolean'));
end;

procedure TOPDFTests.TestOPDF_Primitive_Int64;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('recPrimitive Int64 present', Contains(IR, '# recPrimitive: Int64'));
end;

procedure TOPDFTests.TestOPDF_Primitive_Int8_Signed;
var
  IR: string;
  P:  Int;
  Rec: string;
begin
  IR := GenOPDF('program P; var X: Int8; begin X := -1 end.');
  P := Pos('# recPrimitive: Int8', IR);
  AssertTrue('Int8 recPrimitive present', P >= 0);
  Rec := Copy(IR, P, 220);
  AssertTrue('Int8 is one byte', Pos('.byte 1  # SizeInBytes', Rec) >= 0);
  AssertTrue('Int8 is signed', Pos('.byte 1  # IsSigned', Rec) >= 0);
end;

procedure TOPDFTests.TestOPDF_Primitive_Double_SubKindFloat;
{ Regression: float types emitted NO recPrimitive at all, so a Double/Single
  variable referenced a TypeID with no type record and pdr could not print it
  (locals/print/gl all failed for floats).  A Double must now emit a recPrimitive
  with SubKind=SK_FLOAT(4) and SizeInBytes=8 so pdr's TFloatEvaluator
  (Category=tcFloat, keyed off SubKind in [skFloat, skCurrency]) renders it. }
var
  IR: string;
  P:  Int;
begin
  IR := GenOPDF('program P; var D: Float64; begin D := 1.5 end.');
  AssertTrue('recPrimitive Float64 comment', Contains(IR, '# recPrimitive: Float64'));
  AssertTrue('Float64 name emitted', Contains(IR, '.ascii "Float64"'));
  P := Pos('# recPrimitive: Float64', IR);
  AssertTrue('Float64 recPrimitive present', P >= 0);
  { SubKind must be SK_FLOAT (4) and size 8, in the Double record's payload. }
  AssertTrue('Float64 SubKind = 4 (skFloat)',
    Pos('.byte 4  # SubKind', Copy(IR, P, 220)) >= 0);
  AssertTrue('Float64 SizeInBytes = 8',
    Pos('.byte 8  # SizeInBytes', Copy(IR, P, 220)) >= 0);
end;

procedure TOPDFTests.TestOPDF_Primitive_Single_SubKindFloat;
{ Single is the 4-byte float counterpart; same recPrimitive shape, size 4. }
var
  IR: string;
  P:  Int;
begin
  IR := GenOPDF('program P; var S: Float32; begin S := 1.5 end.');
  AssertTrue('recPrimitive Float32 comment', Contains(IR, '# recPrimitive: Float32'));
  P := Pos('# recPrimitive: Float32', IR);
  AssertTrue('Float32 recPrimitive present', P >= 0);
  AssertTrue('Float32 SubKind = 4 (skFloat)',
    Pos('.byte 4  # SubKind', Copy(IR, P, 220)) >= 0);
  AssertTrue('Float32 SizeInBytes = 4',
    Pos('.byte 4  # SizeInBytes', Copy(IR, P, 220)) >= 0);
end;

procedure TOPDFTests.TestOPDF_AnsiStr_Record;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('recUtf8Str present', Contains(IR, '# recUtf8Str'));
  AssertTrue('Utf8String name emitted', Contains(IR, '.ascii "Utf8String"'));
  { the 64-bit length header (type standardisation 4.5): RefCount -12,
    Length -8, Capacity -24, and the LEN64 header flag (4) instead of
    DYNARRAY_LEN32 (2) }
  AssertTrue('RefCountOffset -12', Contains(IR, '.2byte -12  # RefCountOffset'));
  AssertTrue('LengthOffset -8', Contains(IR, '.2byte -8  # LengthOffset'));
  AssertTrue('CapacityOffset -24', Contains(IR, '.2byte -24  # CapacityOffset'));
  AssertTrue('header flags HAS_DIRECTORY or LEN64 or SCOPE_PARENT',
    Contains(IR, '.4byte 13                       # Flags: HAS_DIRECTORY or LEN64 or SCOPE_PARENT'));
end;

procedure TOPDFTests.TestOPDF_StringConst_SpecialChars_Escaped;
var
  IR: string;
begin
  { A string const whose value is a single double-quote must be emitted as
    `.ascii "\""`, NOT `.ascii """` (which closes the literal after the first
    quote and leaves `"  # Value` as a stray token). }
  IR := GenOPDF(
    '''
        program P;
        const Q = '"';
        begin end.
        ''');
  AssertTrue('quote value is escaped', Contains(IR, '.ascii "\""  # Value'));
  AssertFalse('no unescaped triple-quote', Contains(IR, '.ascii """  # Value'));

  { A newline in the value must become \n, not a literal line break. }
  IR := GenOPDF(
    '''
        program P;
        const NL = 'a'#10'b';
        begin end.
        ''');
  AssertTrue('newline escaped as \n', Contains(IR, '.ascii "a\nb"  # Value'));

  { A backslash must be doubled. }
  IR := GenOPDF(
    '''
        program P;
        const BS = 'a\b';
        begin end.
        ''');
  AssertTrue('backslash doubled', Contains(IR, '.ascii "a\\b"  # Value'));
end;

procedure TOPDFTests.TestOPDF_GlobalVar_QuadLabel;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        var MyVar: Int;
        begin end.
        ''');
  AssertTrue('global var .quad label', Contains(IR, '.quad MyVar'));
end;

procedure TOPDFTests.TestOPDF_GlobalVar_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        var MyVar: Int;
        begin end.
        ''');
  AssertTrue('recGlobalVar comment', Contains(IR, '# recGlobalVar: MyVar'));
end;

procedure TOPDFTests.TestOPDF_Enum_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        type TColor = (clRed, clGreen, clBlue);
        begin end.
        ''');
  AssertTrue('recEnum comment', Contains(IR, '# recEnum: TColor'));
end;

procedure TOPDFTests.TestOPDF_Enum_MemberName;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        type TColor = (clRed, clGreen, clBlue);
        begin end.
        ''');
  AssertTrue('enum member name in output', Contains(IR, '.ascii "clRed"'));
  AssertTrue('second member', Contains(IR, '.ascii "clBlue"'));
end;

procedure TOPDFTests.TestOPDF_Class_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        type
          TDog = class
            FName: string;
          end;
        begin end.
        ''');
  AssertTrue('recClass comment', Contains(IR, '# recClass: TDog'));
end;

procedure TOPDFTests.TestOPDF_Class_VtableRef;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        type
          TDog = class
            FName: string;
          end;
        begin end.
        ''');
  AssertTrue('vtable reference in class record', Contains(IR, 'vtable.TDog'));
end;

procedure TOPDFTests.TestOPDF_FunctionScope_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        procedure Greet;
        begin end;
        begin end.
        ''');
  AssertTrue('recFunctionScope comment', Contains(IR, '# recFunctionScope: Greet'));
end;

procedure TOPDFTests.TestOPDF_FunctionScope_LowPC;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        procedure Greet;
        begin end;
        begin end.
        ''');
  AssertTrue('LowPC label reference', Contains(IR, '.quad Greet'));
end;

procedure TOPDFTests.TestOPDF_Parameter_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        procedure Greet(Name: string);
        begin end;
        begin end.
        ''');
  AssertTrue('recParameter comment', Contains(IR, '# recParameter: Name'));
end;

procedure TOPDFTests.TestOPDF_LocalVar_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        procedure Compute;
        var Total: Int;
        begin end;
        begin end.
        ''');
  AssertTrue('recLocalVar comment', Contains(IR, '# recLocalVar: Total'));
end;

procedure TOPDFTests.TestOPDF_LocalVar_RBPOffset;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        procedure Compute;
        var Total: Int;
        begin end;
        begin end.
        ''');
  AssertTrue('RBP offset is 4 bytes',
    Contains(IR, '.4byte -8  # LocationData (RBP offset)'));
end;

procedure TOPDFTests.TestOPDF_LineInfo_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        procedure Work;
        var X: Int;
        begin
          X := 1;
        end;
        begin end.
        ''');
  AssertTrue('recLineInfo record present', Contains(IR, '# recLineInfo'));
end;

procedure TOPDFTests.TestOPDF_LineInfo_FileName;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        procedure Work;
        var X: Int;
        begin
          X := 1;
        end;
        begin end.
        ''');
  AssertTrue('source filename in line info', Contains(IR, '.ascii "test.pas"'));
end;

procedure TOPDFTests.TestOPDF_LineInfo_LineNumber;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        procedure Work;
        var X: Int;
        begin
          X := 1;
        end;
        begin end.
        ''');
  AssertTrue('line 5 recorded', Contains(IR, '.4byte 5  # LineNumber'));
end;

procedure TOPDFTests.TestOPDF_MainScope_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        var X: Int;
        begin
          X := 1;
        end.
        ''');
  AssertTrue('recFunctionScope for main', Contains(IR, '# recFunctionScope: P'));
end;

procedure TOPDFTests.TestOPDF_MainScope_LowPC;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        var X: Int;
        begin
          X := 1;
        end.
        ''');
  AssertTrue('main LowPC label', Contains(IR, '.quad main'));
end;

procedure TOPDFTests.TestOPDF_MainScope_LineInfo;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        var X: Int;
        begin
          X := 1;
        end.
        ''');
  AssertTrue('line 4 in main body recorded', Contains(IR, '.4byte 4  # LineNumber'));
end;

procedure TOPDFTests.TestOPDF_Pointer_RecType;
var
  IR: string;
begin
  { Use ^Integer as a class field type — inline pointer types work
    in field/var positions even though 'type T = ^Foo' in the type
    section is not yet parsed }
  IR := GenOPDF(
    '''
        program P;
        type TFoo = class
          FNext: ^Int32;
        end;
        begin end.
        ''');
  AssertTrue('recPointer comment', Contains(IR, '# recPointer: ^Int32'));
end;

procedure TOPDFTests.TestOPDF_Array_Static_RecType;
var
  IR: string;
begin
  { Inline array type in global var — type section array decls not yet parsed }
  IR := GenOPDF(
    '''
        program P;
        var A: array[1..5] of Int32;
        begin end.
        ''');
  AssertTrue('recArray comment',
    Contains(IR, '# recArray (static): array[1..5] of Int32'));
end;

procedure TOPDFTests.TestOPDF_Array_Static_IsDynamic;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        var A: array[1..5] of Int;
        begin end.
        ''');
  AssertTrue('IsDynamic=0 for static array', Contains(IR, '.byte 0  # IsDynamic'));
end;

procedure TOPDFTests.TestOPDF_Array_MultiDim_EmitsNestedRecords;
var
  IR: string;
begin
  { A multi-dimensional array is represented as nested single-dimension
    arrays, so the OPDF emitter produces one recArray per dimension: the
    outer array[0..1] whose element is the inner array[0..2], and the inner
    array itself.  The debugger follows the element chain to reconstruct the
    full multi-dimensional structure. }
  IR := GenOPDF(
    '''
        program P;
        var A: array[0..1, 0..2] of Int32;
        begin end.
        ''');
  AssertTrue('outer recArray emitted',
    Contains(IR, '# recArray (static): array[0..1] of array[0..2] of Int32'));
  AssertTrue('inner recArray emitted',
    Contains(IR, '# recArray (static): array[0..2] of Int32'));
end;

procedure TOPDFTests.TestOPDF_Array_OpenArray_ArrayKind;
var
  IR: string;
begin
  { An open-array parameter is neither static nor dynamic: it is a (ptr, high)
    pair with no heap header.  Its recArray must carry ArrayKind=2, NOT
    IsDynamic=1 (which would make the debugger read length from data-4). }
  IR := GenOPDF(
    '''
        program P;
        procedure Bar(a: array of Int32);
        begin end;
        begin end.
        ''');
  AssertTrue('ArrayKind=2 for open array', Contains(IR, '.byte 2  # ArrayKind'));
  AssertTrue('open array is not flagged dynamic',
    not Contains(IR, 'array of Int32' + #10 + '    .byte 1  # ArrayKind'));
end;

procedure TOPDFTests.TestOPDF_OpenArray_CompanionLocation;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  E:  TOPDFEmitter;
  Facts: TDbgFacts;
  O: string;
begin
  L  := TLexer.Create('program P; begin end.');
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  Facts := BuildSampleFacts();
  try
    A.Analyse(Pr);
    E := TOPDFEmitter.Create(Pr, 'test.pas');
    try
      E.SetFacts(Facts);
      O := E.GetOutput();
    finally
      E.Free();
    end;
    { The open-array local 'Oa' must use LocationExpr=5 (open-array) and carry
      both its data-slot offset (-32) and the companion _high offset (-40). }
    AssertTrue('open-array LocationExpr=5',
      Pos('.byte 5  # LocationExpr (open-array)', O) > 0);
    AssertTrue('open-array data offset -32',
      Pos('.4byte -32  # LocationData', O) > 0);
    AssertTrue('open-array companion _high offset -40',
      Pos('.4byte -40  # CompanionData (_high RBP offset)', O) > 0);
  finally
    Facts.Free();
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

procedure TOPDFTests.TestOPDF_Set_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        type
          TDays = (Mon, Tue, Wed);
          TDaySet = set of TDays;
        var S: TDaySet;
        begin end.
        ''');
  AssertTrue('recSet comment', Contains(IR, '# recSet: TDaySet'));
end;

procedure TOPDFTests.TestOPDF_Set_SizeInBytes;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        type
          TDays = (Mon, Tue, Wed);
          TDaySet = set of TDays;
        var S: TDaySet;
        begin end.
        ''');
  AssertTrue('SizeInBytes=4 for small set', Contains(IR, '.byte 4  # SizeInBytes'));
end;

procedure TOPDFTests.TestOPDF_Property_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        type TFoo = class
          FVal: Int;
          property Val: Int read FVal write FVal;
        end;
        begin end.
        ''');
  AssertTrue('recProperty comment', Contains(IR, '# recProperty: Val'));
end;

procedure TOPDFTests.TestOPDF_Property_OverStaticVar_HasNoFieldAccess;
var
  IR, Rec: string;
begin
  { the static variable is not in the instance: an accessor given as a field
    would make a debugger read the instance's header }
  IR := GenOPDF('''
    program P;
    type
      T = class
        FOwn: Int;
        static var FCount: Int;
        property Count: Int read FCount write FCount;
        property Own: Int read FOwn write FOwn;
      end;
    var
      O: T;
    begin
      O := T.Create();
    end.
    ''');
  Rec := Copy(IR, Pos('# recProperty: Count', IR), 400);
  AssertTrue('Count, read: ' + Rec, Contains(Rec, '.byte 2  # ReadType'));
  AssertTrue('Count, written', Contains(Rec, '.byte 2  # WriteType'));
  Rec := Copy(IR, Pos('# recProperty: Own', IR), 400);
  AssertTrue('Own, read', Contains(Rec, '.byte 0  # ReadType'));
  AssertTrue('Own, written', Contains(Rec, '.byte 0  # WriteType'));
end;

procedure TOPDFTests.TestOPDF_Property_MethodBacked_LayoutIntact;
{ Regression for the recProperty corruption (bugs.txt, opdebugger #10/#13 era):
  a method-backed property must emit a COMPLETE, correctly-sized recProperty so
  the reader (which reads SizeOf(TDefProperty)=32 fixed bytes then the three
  length-prefixed strings) does not overshoot into the next record.  The fixed
  payload is 32 bytes (4 ClassTypeID + 4 PropTypeID + 1 ReadType + 1 WriteType +
  8 ReadAddr + 8 WriteAddr + 2+2+2 length words); RecSize = 32 + len(getterSym) +
  len(setterSym) + len(name).  For TGadget.Val read GetVal write SetVal:
  getterSym = "TGadget_GetVal" (14), setterSym = "TGadget_SetVal" (14),
  name = "Val" (3) -> RecSize = 32 + 14 + 14 + 3 = 63. }
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        type TGadget = class
          FVal: Int;
          function GetVal: Int;
          procedure SetVal(AValue: Int);
          property Val: Int read GetVal write SetVal;
        end;
        function TGadget.GetVal: Int;
        begin Result := FVal; end;
        procedure TGadget.SetVal(AValue: Int);
        begin FVal := AValue; end;
        begin end.
        ''');
  AssertTrue('recProperty comment', Contains(IR, '# recProperty: Val'));
  { RecSize must match the fixed payload (32) + the three string lengths. }
  AssertTrue('recProperty RecSize is 63', Contains(IR, '.4byte 63  # RecSize'));
  { The getter/setter symbol names and the property name must be present as the
    three trailing strings (the fields the corruption garbled). }
  AssertTrue('getter method symbol string', Contains(IR, '.ascii "TGadget_GetVal"'));
  AssertTrue('setter method symbol string', Contains(IR, '.ascii "TGadget_SetVal"'));
  { The length words must match the actual symbol lengths. }
  AssertTrue('ReadMethodNameLen = 14', Contains(IR, '.2byte 14  # ReadMethodNameLen'));
  AssertTrue('WriteMethodNameLen = 14', Contains(IR, '.2byte 14  # WriteMethodNameLen'));
  AssertTrue('NameLen = 3', Contains(IR, '.2byte 3  # NameLen'));
end;

procedure TOPDFTests.TestOPDF_Interface_RecType;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        type IGreeter = interface
          procedure Greet;
        end;
        begin end.
        ''');
  AssertTrue('recInterface comment', Contains(IR, '# recInterface: IGreeter'));
end;

procedure TOPDFTests.TestOPDF_Constant_OrdRecord;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        const MaxVal = 100;
        begin end.
        ''');
  AssertTrue('recConstant for integer', Contains(IR, '# recConstant: MaxVal'));
end;

procedure TOPDFTests.TestOPDF_Constant_OrdValue;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        const MaxVal = 100;
        begin end.
        ''');
  AssertTrue('constant value embedded', Contains(IR, '.quad 100  # Value'));
end;

procedure TOPDFTests.TestOPDF_Constant_StrRecord;
var
  IR: string;
begin
  IR := GenOPDF(
    '''
        program P;
        const Greeting = 'Hello';
        begin end.
        ''');
  AssertTrue('recConstant for string', Contains(IR, '# recConstant: Greeting'));
end;

procedure TOPDFTests.TestOPDF_Constant_BooleanTyped;
var
  IR: string;
begin
  { A Boolean const (True/False) must emit as an ordinal (ckOrd) with value 1/0
    and a Boolean TypeID — not as an empty string constant (the pre-fix bug). }
  IR := GenOPDF(
    '''
        program P;
        const Enabled = True;
        begin end.
        ''');
  AssertTrue('recConstant for Boolean', Contains(IR, '# recConstant: Enabled'));
  AssertTrue('Boolean const is ckOrd', Contains(IR, '.byte 0  # ConstKind: ckOrd'));
  AssertTrue('Boolean const value is 1', Contains(IR, '.quad 1  # Value'));
end;

procedure TOPDFTests.TestOPDF_Constant_Real;
var
  IR: string;
begin
  { A real const must emit as ckReal with the IEEE-754 Double via .double —
    not as an all-zero ordinal (the pre-fix bug). }
  IR := GenOPDF(
    '''
        program P;
        const PiApprox = 3.14159;
        begin end.
        ''');
  AssertTrue('recConstant for real', Contains(IR, '# recConstant: PiApprox'));
  AssertTrue('real const is ckReal', Contains(IR, '.byte 2  # ConstKind: ckReal'));
  AssertTrue('real const emits .double', Contains(IR, '.double 3.14159  # Value'));
end;

procedure TOPDFTests.TestOPDF_UnitDir_Present;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('recUnitDirectory present', Contains(IR, '# recUnitDirectory'));
end;

procedure TOPDFTests.TestOPDF_UnitDir_UnitCount;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('unit count is 1', Contains(IR, '.4byte 1  # UnitCount'));
end;

procedure TOPDFTests.TestOPDF_RuntimeHelper_StringRelease;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('recRuntimeHelper comment for _StringRelease',
    Contains(IR, '# recRuntimeHelper: _StringRelease'));
  AssertTrue('_StringRelease address quad (linker-resolved)',
    Contains(IR, '.quad _StringRelease  # Address (linker-resolved)'));
end;

procedure TOPDFTests.TestOPDF_RuntimeHelper_DynArrayRelease;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('recRuntimeHelper comment for _DynArrayRelease',
    Contains(IR, '# recRuntimeHelper: _DynArrayRelease'));
  AssertTrue('_DynArrayRelease address quad (linker-resolved)',
    Contains(IR, '.quad _DynArrayRelease  # Address (linker-resolved)'));
end;

procedure TOPDFTests.TestOPDF_RuntimeHelper_KindOrdinals;
var
  IR: string;
begin
  { Kind ordinals must match opdf_types.TRuntimeHelperKind: string=0, dynarray=1 }
  IR := GenOPDF('program P; begin end.');
  AssertTrue('rhkStringRelease kind byte = 0', Contains(IR, '.byte 0  # Kind'));
  AssertTrue('rhkDynArrayRelease kind byte = 1', Contains(IR, '.byte 1  # Kind'));
end;

procedure TOPDFTests.TestOPDF_RuntimeHelper_Raise;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('recRuntimeHelper comment for _Raise',
    Contains(IR, '# recRuntimeHelper: _Raise'));
  AssertTrue('rhkRaise kind byte = 2', Contains(IR, '.byte 2  # Kind'));
  AssertTrue('_Raise address quad (linker-resolved)',
    Contains(IR, '.quad _Raise  # Address (linker-resolved)'));
end;

procedure TOPDFTests.TestOPDF_RuntimeHelper_RuntimeError;
var
  IR: string;
begin
  IR := GenOPDF('program P; begin end.');
  AssertTrue('recRuntimeHelper comment for _RuntimeError',
    Contains(IR, '# recRuntimeHelper: _RuntimeError'));
  AssertTrue('rhkRuntimeError kind byte = 3', Contains(IR, '.byte 3  # Kind'));
  AssertTrue('_RuntimeError address quad (linker-resolved)',
    Contains(IR, '.quad _RuntimeError  # Address (linker-resolved)'));
end;

procedure TOPDFTests.TestOPDF_MethodScope_Emitted;
var O: string;
begin
  O := GenOPDF('''
      program P;
      type
        TThing = class
          N: Int;
          procedure Bump();
        end;
      procedure TThing.Bump();
      begin
        N := N + 1;
      end;
      var T: TThing;
      begin
        T := TThing.Create();
        T.Bump();
      end.
      ''');
  AssertTrue('method gets a function scope record',
    Pos('recFunctionScope: TThing_Bump', O) > 0);
end;

procedure TOPDFTests.TestOPDF_InstanceOverAProgramType;
const
  Targets: array[0..1] of string = (TargetX86_64, TargetArm64);
var
  T: Int;
begin
  for T := 0 to 1 do
  begin
    UnitOPDFUndefinedSyms('''
      unit prg.sub;
      interface
      type
        TRec = record C: Byte; end;
      implementation
      end.
      ''', '''
      program prg;
      uses prg.sub;
      type
        TRec = record A: Int; end;
        TBox<T> = class
          V: T;
          function Get(): T;
        end;
      function TBox<T>.Get(): T;
      begin
        Result := V;
      end;
      var
        B: TBox<TRec>;
        U: TBox<prg.sub.TRec>;
      begin
        B := TBox<TRec>.Create();
        WriteLn(B.Get().A);
        U := TBox<prg.sub.TRec>.Create();
        WriteLn(U.Get().C);
      end.
      ''', Targets[T], False);
    AssertTrue('over a type of the program, as declared',
      Contains(FOPDF, '.ascii "TBox_TRec_Get"'));
    AssertTrue('over a type of a unit',
      Contains(FOPDF, '.ascii "TBox_prg.sub.TRec_Get"'));
    AssertTrue('the type of a unit has its unit''s name',
      Contains(FOPDF, ': prg.sub.TRec'));
  end;
end;

procedure TOPDFTests.TestOPDF_DestructorScope_Emitted;
var O: string;
begin
  O := GenOPDF('''
      program P;
      type
        TThing = class
          N: Int;
          destructor Destroy();
        end;
      destructor TThing.Destroy();
      begin
        N := 0;
      end;
      var T: TThing;
      begin
        T := TThing.Create();
        T.Free();
      end.
      ''');
  AssertTrue('destructor gets a function scope record',
    Pos('recFunctionScope: TThing_Destroy', O) > 0);
end;

function BuildSampleFacts: TDbgFacts;
var
  F: TDbgFunc;
  LineRec: TDbgLine;
  V: TDbgVar;
begin
  Result := TDbgFacts.Create();
  F := Result.BeginFunc('TThing..Bump');
  F.EndLabel := '.Ldbg_end_7';
  V := F.AddVar('Self', nil, -8);
  V.IsParam := True;
  V := F.AddVar('By', nil, -16);
  V.IsParam := True;
  F.AddVar('Tmp', nil, -24);
  { Open-array parameter: data slot at -32, companion _high slot at -40.
    The OPDF emitter must locate the length via the companion offset. }
  V := F.AddVar('Oa', nil, -32);
  V.IsParam := True;
  V.IsOpenArray := True;
  V.HighRbpOffset := -40;
  LineRec := TDbgLine.Create();
  LineRec.LabelName := '.Ldbg_3';
  LineRec.Line := 10;
  LineRec.Col := 3;
  F.Lines.Add(LineRec);
  LineRec := TDbgLine.Create();
  LineRec.LabelName := '.Ldbg_4';
  LineRec.Line := 11;
  LineRec.Col := 3;
  F.Lines.Add(LineRec);
end;

procedure TOPDFTests.TestOPDF_Facts_ExactScopeAndLocals;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  E:  TOPDFEmitter;
  Facts: TDbgFacts;
  O: string;
begin
  L  := TLexer.Create('program P; begin end.');
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  Facts := BuildSampleFacts();
  try
    A.Analyse(Pr);
    E := TOPDFEmitter.Create(Pr, 'test.pas');
    try
      E.SetFacts(Facts);
      O := E.GetOutput();
    finally
      E.Free();
    end;
    AssertTrue('scope record present', Pos('recFunctionScope: TThing..Bump', O) > 0);
    AssertTrue('exact HighPC end label', Pos('.quad .Ldbg_end_7  # HighPC', O) > 0);
    AssertTrue('param record for By', Pos('recParameter: By', O) > 0);
    AssertTrue('local with real offset', Pos('.4byte -24  # LocationData', O) > 0);
    AssertTrue('param locatable too (Self at -8)', Pos('.4byte -8  # LocationData', O) > 0);
  finally
    Facts.Free();
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

{ The record-size value on the line after the comment naming ARec in AOut. }
function RecSizeAfter(const AOut, ARec: string): string;
var
  At, Hash: Int;
  Tail:     string;
begin
  Result := '';
  At := Pos(ARec, AOut);
  if At < 0 then Exit;
  Tail := Copy(AOut, At, 200);
  Hash := Pos('  # RecSize', Tail);
  if Hash < 0 then Exit;
  Result := Copy(Tail, 0, Hash);
  Result := Copy(Result, Pos('.4byte ', Result) + 7, MaxInt);
end;

{ A frame slot more than 32 KiB below the frame pointer: the offset and an
  open array's companion offset are 4-byte fields.  As 2-byte fields they were
  silently truncated (-50008 was recorded as 15528). }
procedure TOPDFTests.TestOPDF_LocationData_BeyondSixteenBits;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  E:  TOPDFEmitter;
  Facts: TDbgFacts;
  F:  TDbgFunc;
  V:  TDbgVar;
  O:  string;
begin
  L  := TLexer.Create('program P; begin end.');
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  Facts := TDbgFacts.Create();
  F := Facts.BeginFunc('Big');
  F.EndLabel := '.Ldbg_end_1';
  F.AddVar('Far', nil, -50008);
  V := F.AddVar('Oa', nil, -60000);
  V.IsParam := True;
  V.IsOpenArray := True;
  V.HighRbpOffset := -70000;
  try
    A.Analyse(Pr);
    E := TOPDFEmitter.Create(Pr, 'test.pas');
    try
      E.SetFacts(Facts);
      O := E.GetOutput();
    finally
      E.Free();
    end;
    AssertTrue('far local offset', Pos('.4byte -50008  # LocationData', O) > 0);
    AssertTrue('open-array data offset', Pos('.4byte -60000  # LocationData', O) > 0);
    AssertTrue('open-array companion offset',
      Pos('.4byte -70000  # CompanionData (_high RBP offset)', O) > 0);
    { 13 fixed bytes + 4 LocationData + the name }
    AssertEquals('local RecSize', '20', RecSizeAfter(O, '# recLocalVar: Far'));
  finally
    Facts.Free();
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

{ A string constant longer than 64 KiB (an EMBEDSTR asset, say): ValueLen is
  a 4-byte field.  As a 2-byte field 70000 was recorded as 4464 and the
  reader took the value's bytes as the constant's name. }
procedure TOPDFTests.TestOPDF_StringConst_ValueLen_BeyondSixteenBits;
var
  Body: string;
  I:    Int;
  IR:   string;
begin
  Body := '';
  for I := 1 to 70000 do
    Body := Body + 'a';
  IR := GenOPDF('program P; const Big = ''' + Body + '''; begin end.');
  AssertTrue('ValueLen is 4 bytes', Contains(IR, '.4byte 70000  # ValueLen'));
  { 11 fixed bytes + the value + the name }
  AssertEquals('constant RecSize', '70014', RecSizeAfter(IR, '# recConstant: Big'));
end;

procedure TOPDFTests.TestOPDF_Facts_ParentScopeID;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  E:  TOPDFEmitter;
  Facts: TDbgFacts;
  F: TDbgFunc;
  O: string;

  { the text of the recFunctionScope record for ASym }
  function ScopeRec(const ASym: string): string;
  var
    S: Int;
  begin
    S := Pos('# recFunctionScope: ' + ASym + #10, O);
    AssertTrue('scope record for ' + ASym, S > 0);
    Result := Copy(O, S, 400);
    if Pos('# rec', Copy(Result, 2, 400)) > 0 then
      Result := Copy(Result, 0, Pos('# rec', Copy(Result, 2, 400)));
  end;

begin
  L  := TLexer.Create('program P; begin end.');
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  Facts := TDbgFacts.Create();
  try
    F := Facts.BeginFunc('Outer..Inner');
    F.ParentSymbol := 'Outer';
    Facts.BeginFunc('Outer');
    Facts.BeginFunc('Other');
    A.Analyse(Pr);
    E := TOPDFEmitter.Create(Pr, 'test.pas');
    try
      E.SetFacts(Facts);
      O := E.GetOutput();
    finally
      E.Free();
    end;
    AssertTrue('Inner links Outer (scope 2)',
      Pos('.4byte 2  # ParentScopeID', ScopeRec('Outer..Inner')) > 0);
    AssertTrue('Outer is top-level',
      Pos('.4byte 0  # ParentScopeID', ScopeRec('Outer')) > 0);
    AssertTrue('Other is top-level',
      Pos('.4byte 0  # ParentScopeID', ScopeRec('Other')) > 0);
    { 4 ScopeID + 8 LowPC + 8 HighPC + 2 DeclIndex + 2 NameLen + name +
      4 ParentScopeID, with an 11-byte name }
    AssertTrue('record size counts ParentScopeID',
      Pos('.4byte 39  # RecSize', ScopeRec('Outer..Inner')) > 0);
  finally
    Facts.Free();
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

procedure TOPDFTests.TestOPDF_Facts_PerStatementLines;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  E:  TOPDFEmitter;
  Facts: TDbgFacts;
  O: string;
begin
  L  := TLexer.Create('program P; begin end.');
  P  := TParser.Create(L);
  Pr := P.Parse();
  A  := TSemanticAnalyser.Create();
  Facts := BuildSampleFacts();
  try
    A.Analyse(Pr);
    E := TOPDFEmitter.Create(Pr, 'test.pas');
    try
      E.SetFacts(Facts);
      O := E.GetOutput();
    finally
      E.Free();
    end;
    AssertTrue('line 10 record uses statement label',
      Pos('.quad .Ldbg_3  # Address (statement label)', O) > 0);
    AssertTrue('line 11 record uses statement label',
      Pos('.quad .Ldbg_4  # Address (statement label)', O) > 0);
  finally
    Facts.Free();
    A.Free();
    Pr.Free();
    P.Free();
    L.Free();
  end;
end;

function TOPDFTests.UnitOPDFUndefinedSyms(const AUnitSrc, AProgSrc,
  ATarget: string; AUnitMode: Boolean): string;
var
  U: TUnit;
  Pr: TProgram;
  A: TSemanticAnalyser;
  CG: TCodeGenNative;
  E: TOPDFEmitter;
  Tgt: TTargetDesc;
  AsmText, Line, Sym: string;
  Lines: TStringList;
  I, Sp: Int;
  Lx: TLexer;
  Ps: TParser;
begin
  Result := '';
  if not ParseTargetName(ATarget, Tgt) then
    raise Exception.Create('unknown target ' + ATarget);
  Lx := TLexer.Create(AUnitSrc);
  Ps := TParser.Create(Lx);
  try
    U := Ps.ParseUnit();
  finally
    Ps.Free();
    Lx.Free();
  end;
  Lx := TLexer.Create(AProgSrc);
  Ps := TParser.Create(Lx);
  try
    Pr := Ps.Parse();
  finally
    Ps.Free();
    Lx.Free();
  end;
  Lines := TStringList.Create();
  A := TSemanticAnalyser.Create();
  try
    A.AnalyseUnitForExport(U);
    A.Analyse(Pr);
    CG := TCodeGenNative.Create();
    try
      CG.SetTarget(Tgt);
      CG.SetSymbolTable(Pr.SymbolTable);
      CG.SetOpdfMode(True);
      CG.AppendUnit(U);
      CG.AppendProgram(Pr);
      AsmText := CG.GetOutput();
      if AUnitMode then
        E := TOPDFEmitter.CreateForUnit(U, Pr.SymbolTable, 'u.pas')
      else
        E := TOPDFEmitter.Create(Pr, 'p.pas');
      try
        if Tgt.CPU = cpuArm64 then
          E.TargetArch := 4;
        E.DarwinSymbols := Tgt.OS = osMacOS;
        E.SetFacts(CG.GetDebugFacts());
        Lines.Text := E.GetOutput();
        { '//' starts a trailing comment on macOS }
        FOPDF := ReplaceAll(Lines.Text, '  // ', '  # ');
      finally
        E.Free();
      end;
    finally
      CG.Free();
    end;
    for I := 0 to Lines.Count - 1 do
    begin
      Line := Trim(Lines[I]);
      if Copy(Line, 0, 6) <> '.quad ' then Continue;
      Sym := Trim(Copy(Line, 6, Length(Line) - 6));
      Sp := Pos(' ', Sym);
      if Sp >= 0 then
        Sym := Copy(Sym, 0, Sp);
      { numeric payloads and assembler-local labels are not linker symbols;
        the recRuntimeHelper routines live in the RTL's own objects }
      if (Sym = '') or ((StrAt(Sym, 0) >= 48) and (StrAt(Sym, 0) <= 57)) or
         (Copy(Sym, 0, 2) = '.L') or
         (Pos('_StringRelease', Sym) >= 0) or
         (Pos('_DynArrayRelease', Sym) >= 0) or
         (Sym = '_Raise') or (Sym = '__Raise') or
         (Sym = '_RuntimeError') or (Sym = '__RuntimeError') then
        Continue;
      if Pos(LineEnding + Sym + ':', AsmText) < 0 then
        Result := Result + Sym + LineEnding;
    end;
  finally
    A.Free();
    Lines.Free();
    Pr.Free();
    U.Free();
  end;
end;

const
  GenericInstUnitSrc =
    '''
    unit BoxUnit;
    interface
    type
      TBox<T> = class
      private
        FItem: T;
        function GetItem: T;
        procedure SetItem(AValue: T);
      public
        property Item: T read GetItem write SetItem;
      end;
    var
      GBox: TBox<Int32>;
    implementation
    function TBox<T>.GetItem: T;
    begin
      Result := FItem;
    end;
    procedure TBox<T>.SetItem(AValue: T);
    begin
      FItem := AValue;
    end;
    end.
    ''';

  DottedUnitSrc =
    '''
    unit My.Dotted;
    interface
    type
      TPlain = class
      private
        FX: Int32;
        function GetX: Int32;
      public
        property X: Int32 read GetX;
      end;
    var
      GPlain: TPlain;
    implementation
    function TPlain.GetX: Int32;
    begin
      Result := FX;
    end;
    end.
    ''';

  ModuleVarsUnitSrc =
    '''
    unit My.Vars;
    interface
    var
      GCount: Int32;
      GRef: IInterface;
    function Bump(): Int32;
    implementation
    var
      GHidden: Int32;
    function Bump(): Int32;
    begin
      GHidden := GHidden + 1;
      GCount := GHidden;
      Result := GCount;
    end;
    end.
    ''';

  ModuleVarsProgSrc =
    '''
    program P;
    uses My.Vars;
    begin
      WriteLn(Bump());
    end.
    ''';

  GenericInstProgSrc =
    '''
    program P;
    uses BoxUnit;
    var
      B: TBox<Int32>;
    begin
      B := TBox<Int32>.Create();
      B.Item := 3;
    end.
    ''';

  DottedProgSrc =
    '''
    program P;
    uses My.Dotted;
    var
      Q: TPlain;
    begin
      Q := TPlain.Create();
    end.
    ''';

procedure TOPDFTests.TestOPDF_Unit_GenericInstance_SymbolsDefined_X86_64;
begin
  AssertEquals('OPDF references only defined symbols', '',
    UnitOPDFUndefinedSyms(GenericInstUnitSrc, GenericInstProgSrc, TargetX86_64));
end;

procedure TOPDFTests.TestOPDF_Unit_GenericInstance_SymbolsDefined_Arm64;
begin
  AssertEquals('OPDF references only defined symbols', '',
    UnitOPDFUndefinedSyms(GenericInstUnitSrc, GenericInstProgSrc, TargetArm64));
end;

procedure TOPDFTests.TestOPDF_Unit_DottedUnitClass_SymbolsDefined_X86_64;
begin
  AssertEquals('OPDF references only defined symbols', '',
    UnitOPDFUndefinedSyms(DottedUnitSrc, DottedProgSrc, TargetX86_64));
end;

procedure TOPDFTests.TestOPDF_Unit_DottedUnitClass_SymbolsDefined_Arm64;
begin
  AssertEquals('OPDF references only defined symbols', '',
    UnitOPDFUndefinedSyms(DottedUnitSrc, DottedProgSrc, TargetArm64));
end;

procedure TOPDFTests.TestOPDF_UnitMode_ModuleVars_SymbolsDefined_X86_64;
begin
  AssertEquals('unit OPDF references only defined symbols', '',
    UnitOPDFUndefinedSyms(ModuleVarsUnitSrc, ModuleVarsProgSrc, TargetX86_64,
      True));
end;

procedure TOPDFTests.TestOPDF_UnitMode_ModuleVars_SymbolsDefined_Arm64;
begin
  AssertEquals('unit OPDF references only defined symbols', '',
    UnitOPDFUndefinedSyms(ModuleVarsUnitSrc, ModuleVarsProgSrc, TargetArm64,
      True));
end;

procedure TOPDFTests.TestOPDF_SameNamedLocalTypes_EachDescribed;
var
  IR: string;
  Pr: TProgram;
  A:  TSemanticAnalyser;
  E:  TOPDFEmitter;
  Facts: TDbgFacts;
  Routine: TMethodDecl;
  V: TVarDecl;
  I, J: Int;
begin
  A := TSemanticAnalyser.Create();
  Pr := ParseProgram('''
    program P;
    procedure A();
    type TRec = record AField: Int32; end; TEn = (a1, a2);
    var R: TRec; D: array of TRec; E: TEn; S: set of TEn;
    begin R.AField := 1; D := nil; E := a1; S := [] end;
    procedure B();
    type TRec = record BField: Int64; end; TEn = (b1, b2);
    var R: TRec; D: array of TRec; E: TEn; S: set of TEn;
    begin R.BField := 1; D := nil; E := b1; S := [] end;
    begin A(); B() end.
    ''');
  Facts := TDbgFacts.Create();
  try
    A.Analyse(Pr);
    { a local variable's type is described from the codegen's facts }
    for I := 0 to Pr.Block.ProcDecls.Count - 1 do
    begin
      Routine := TMethodDecl(Pr.Block.ProcDecls.Items[I]);
      for J := 0 to Routine.Body.Decls.Count - 1 do
      begin
        V := TVarDecl(Routine.Body.Decls.Items[J]);
        Facts.BeginFunc(Routine.Name).AddVar(V.Names.Strings[0],
          V.ResolvedType, -8);
      end;
    end;
    E := TOPDFEmitter.Create(Pr, 'test.pas');
    try
      E.SetFacts(Facts);
      IR := E.GetOutput();
    finally
      E.Free();
    end;
  finally
    Facts.Free();
    A.Free();
    Pr.Free();
  end;
  AssertTrue('the first record', Contains(IR, '# field: AField'));
  AssertTrue('the second record', Contains(IR, '# field: BField'));
  AssertTrue('the first enum', Contains(IR, '# member: a2'));
  AssertTrue('the second enum', Contains(IR, '# member: b2'));
  AssertTrue('the name as written', Contains(IR, '.ascii "TRec"'));
  AssertTrue('a derived name as written',
    Contains(IR, '.ascii "array of TRec"') and
    Contains(IR, '.ascii "set of TEn"'));
  AssertFalse('no key in a name', Contains(IR, '.ascii "TRec$') or
    Contains(IR, '.ascii "array of TRec$') or
    Contains(IR, '.ascii "set of TEn$'));
end;

const
  SameNameUnitSrc = '''
    unit My.Same;
    interface
    type
      TEn = (uea, ueb);
      TIdx = 0..1000;
      TRec = record RX: Int; end;
      IFace = interface procedure UM(); end;
      TA = class
        X: Int;
        function GetX(): Int;
        procedure V(); virtual;
        property PX: Int read GetX;
      end;
      TB = class(TA) UB: TRec; end;
    const
      CEn: TEn = ueb;
    var
      UV: TA;
    implementation
    function TA.GetX(): Int;
    begin Result := X end;
    procedure TA.V();
    begin end;
    end.
    ''';
  SameNameProgSrc = '''
    program P;
    uses My.Same;
    type
      TEn = (pa, pb, pc);
      TIdx = 0..10;
      TRec = record RY, RZ: Int; end;
      IFace = interface procedure PM(); end;
      TA = class
        Y, W: Int;
        function GetY(): Int;
        procedure V(); virtual;
        property PY: Int read GetY;
      end;
      TB = class(TA) PB: TRec; end;
    function TA.GetY(): Int;
    begin Result := Y end;
    procedure TA.V();
    begin end;
    var
      A: TA;
      U: My.Same.TA;
      B: TB;
      C: My.Same.TB;
      E: TEn;
      F: My.Same.TEn;
      I: TIdx;
      J: My.Same.TIdx;
    begin
      A := nil; U := nil; B := nil; C := nil; E := pa; F := uea; I := 1; J := 1
    end.
    ''';

function TOPDFTests.RecordText(const AHeader: string): string;
var
  Head: string;
  Start, Len: Int;
begin
  Head := '    # ' + AHeader + LineEnding;
  Start := Pos(Head, FOPDF);
  if Start < 0 then
    Exit('');
  Result := Copy(FOPDF, Start, Length(FOPDF) - Start);
  Len := Pos(LineEnding + LineEnding, Result);
  if Len >= 0 then
    Result := Copy(Result, 0, Len + Length(LineEnding));
end;

function TOPDFTests.TypeIDOf(const AHeader: string): string;
var
  Lines: TStringList;
  I: Int;
begin
  Result := '';
  Lines := TStringList.Create();
  Lines.Text := RecordText(AHeader);
  for I := 0 to Lines.Count - 1 do
    if (Result = '') and (Pos('# TypeID', Lines.Strings[I]) >= 0) then
      Result := Trim(Lines.Strings[I]);
end;

procedure TOPDFTests.CheckSameNamedTypes(const ATarget: string);
const
  Pairs: array[0..7] of array[0..1] of string = (
    ('recGlobalVar: A', 'recClass: TA'),
    ('recGlobalVar: U', 'recClass: My.Same.TA'),
    ('recGlobalVar: B', 'recClass: TB'),
    ('recGlobalVar: C', 'recClass: My.Same.TB'),
    ('recGlobalVar: E', 'recEnum: TEn'),
    ('recGlobalVar: F', 'recEnum: My.Same.TEn'),
    ('recGlobalVar: I', 'recPrimitive: TIdx'),
    ('recGlobalVar: J', 'recPrimitive: My.Same.TIdx'));
var
  I: Int;
  UnitClass: string;
begin
  AssertEquals('unit section: every symbol is defined', '',
    UnitOPDFUndefinedSyms(SameNameUnitSrc, SameNameProgSrc, ATarget, True));
  UnitClass := TypeIDOf('recClass: My.Same.TA');
  AssertTrue('the unit''s class', UnitClass <> '');
  AssertTrue('the unit''s field',
    Contains(RecordText('recClass: My.Same.TA'), '# field: X'));
  AssertTrue('its descendant',
    Contains(RecordText('recClass: My.Same.TB'), '# field: UB'));
  AssertTrue('its record',
    Contains(RecordText('recRecord: My.Same.TRec'), '# field: RX'));
  AssertTrue('its enum',
    Contains(RecordText('recEnum: My.Same.TEn'), '# member: uea'));
  AssertTrue('its interface',
    Contains(RecordText('recInterface: My.Same.IFace'), '# method: UM'));
  AssertEquals('the unit''s variable', UnitClass, TypeIDOf('recGlobalVar: UV'));
  AssertEquals('a constant''s type', TypeIDOf('recEnum: My.Same.TEn'),
    TypeIDOf('recConstant: CEn'));

  AssertEquals('program section: every symbol is defined', '',
    UnitOPDFUndefinedSyms(SameNameUnitSrc, SameNameProgSrc, ATarget));
  AssertEquals('one TypeID in both sections', UnitClass,
    TypeIDOf('recClass: My.Same.TA'));
  for I := 0 to High(Pairs) do
  begin
    AssertTrue(Pairs[I][1], TypeIDOf(Pairs[I][1]) <> '');
    AssertEquals(Pairs[I][0], TypeIDOf(Pairs[I][1]), TypeIDOf(Pairs[I][0]));
  end;
  AssertTrue('the program''s field',
    Contains(RecordText('recClass: TA'), '# field: Y'));
  AssertTrue('distinct classes', TypeIDOf('recClass: TA') <> UnitClass);
  AssertFalse('the name as written', Contains(FOPDF, '.ascii "My.Same.T'));
end;

procedure TOPDFTests.TestOPDF_SameNamedUnitTypes_EachDescribed_X86_64;
begin
  CheckSameNamedTypes(TargetX86_64);
end;

procedure TOPDFTests.TestOPDF_SameNamedUnitTypes_EachDescribed_Arm64;
begin
  CheckSameNamedTypes(TargetArm64);
end;

function TOPDFTests.TypeIDAt(const APrefix, AField: string): string;
var
  Lines: TStringList;
  I: Int;
  InRec, InField: Boolean;
  Ln: string;
begin
  Result := '';
  Lines := TStringList.Create();
  try
    Lines.Text := FOPDF;
    InRec := False;
    InField := AField = '';
    for I := 0 to Lines.Count - 1 do
    begin
      Ln := Trim(Lines.Strings[I]);
      if not InRec then
      begin
        InRec := Pos('# ' + APrefix, Ln) = 0;
        Continue;
      end;
      if Ln = '' then
        Exit;
      if not InField then
      begin
        InField := Ln = '# field: ' + AField;
        Continue;
      end;
      if (AField = '') and (Pos('# TypeID', Ln) >= 0) then
        Exit(Copy(Ln, 0, Pos('  #', Ln)));
      if (AField <> '') and (Pos('# FieldTypeID', Ln) >= 0) then
        Exit(Copy(Ln, 0, Pos('  #', Ln)));
    end;
  finally
    Lines.Free();
  end;
end;

const
  WeakUnitSrc =
    '''
    unit WeakU;
    interface
    implementation
    end.
    ''';
  WeakProgSrc =
    '''
    program P;
    type
      IGreeter = interface
        function Greet(): string;
      end;
      TNode = class
      public
        Child: TNode;
        [Weak] Parent: TNode;
        [Weak] Greeter: IGreeter;
      end;
      TLink = record
        [Weak] Target: TNode;
      end;
    var
      Root: TNode;
      [Weak] GWeak: TNode;
      GLink: TLink;
    procedure Probe;
    var
      [Weak] LWeak: TNode;
      Strong: TNode;
    begin
      Strong := Root;
      LWeak := Root;
      WriteLn(LWeak = Strong)
    end;
    begin
      Root := TNode.Create();
      GWeak := Root;
      GLink.Target := Root;
      Probe()
    end.
    ''';

procedure TOPDFTests.CheckWeakRefs(const ATarget: string);
var
  ClassID, IntfID, WeakID, WeakIntfID, Rec: string;
begin
  AssertEquals('every symbol is defined', '',
    UnitOPDFUndefinedSyms(WeakUnitSrc, WeakProgSrc, ATarget));
  ClassID := TypeIDAt('recClass: TNode', '');
  IntfID := TypeIDAt('recInterface: IGreeter', '');
  WeakID := TypeIDAt('recWeakRef: TNode', '');
  WeakIntfID := TypeIDAt('recWeakRef: IGreeter', '');
  AssertTrue('the class', ClassID <> '');
  AssertTrue('the interface', IntfID <> '');
  AssertTrue('a recWeakRef for the class', WeakID <> '');
  AssertTrue('a recWeakRef for the interface', WeakIntfID <> '');
  AssertTrue('a type of its own', WeakID <> ClassID);

  Rec := RecordText('recWeakRef: TNode');
  AssertTrue('record type 26', Contains(Rec, '.byte 26  # RecType'));
  AssertTrue('it names the class',
    Contains(Rec, Copy(ClassID, 7, MaxInt) + '  # TargetTypeID'));
  AssertTrue('the interface one names the interface',
    Contains(RecordText('recWeakRef: IGreeter'),
      Copy(IntfID, 7, MaxInt) + '  # TargetTypeID'));

  AssertEquals('a strong field keeps the class', ClassID,
    TypeIDAt('recClass: TNode', 'Child'));
  AssertEquals('a weak class field', WeakID,
    TypeIDAt('recClass: TNode', 'Parent'));
  AssertEquals('a weak interface field', WeakIntfID,
    TypeIDAt('recClass: TNode', 'Greeter'));
  AssertEquals('a weak record field', WeakID,
    TypeIDAt('recRecord: TLink', 'Target'));
  AssertEquals('a strong global', ClassID, TypeIDAt('recGlobalVar: Root', ''));
  AssertEquals('a weak global', WeakID, TypeIDAt('recGlobalVar: GWeak', ''));
  AssertEquals('a strong local', ClassID, TypeIDAt('recLocalVar: Strong', ''));
  AssertEquals('a weak local', WeakID, TypeIDAt('recLocalVar: LWeak', ''));
end;

procedure TOPDFTests.TestOPDF_WeakLocal_WithoutFacts;
var
  WeakID: string;
begin
  FOPDF := GenOPDF(WeakProgSrc);
  WeakID := TypeIDAt('recWeakRef: TNode', '');
  AssertTrue('a recWeakRef for the class', WeakID <> '');
  AssertEquals('a weak local', WeakID, TypeIDAt('recLocalVar: LWeak', ''));
  AssertEquals('a strong local keeps the class',
    TypeIDAt('recClass: TNode', ''), TypeIDAt('recLocalVar: Strong', ''));
end;

procedure TOPDFTests.TestOPDF_WeakSlots_TypedByWeakRef_X86_64;
begin
  CheckWeakRefs(TargetX86_64);
end;

procedure TOPDFTests.TestOPDF_WeakSlots_TypedByWeakRef_Arm64;
begin
  CheckWeakRefs(TargetArm64);
end;

initialization
  RegisterTest(TOPDFTests);

end.
