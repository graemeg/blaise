{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.units;

{ Tests for unit interface/implementation: parsing, semantic analysis,
  and code generation. Cross-unit 'uses' loading is out of scope here. }

interface

uses
  Classes, SysUtils, StrUtils, uStrCompat, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, uUnitLoader, cp.test.harness, Contnrs;

type
  TUnitTests = class(TTestCase)
  private
    function  ParseUnit(const ASrc: string): TUnit;
    function  AnalyseUnit(const ASrc: string): TUnit;
    procedure AnalyseUnitExpectError(const ASrc: string);
  published
    { ------------------------------------------------------------------ }
    { Lexer                                                                }
    { ------------------------------------------------------------------ }
    procedure TestLexer_Unit_Keyword;
    procedure TestLexer_Interface_Keyword;
    procedure TestLexer_Implementation_Keyword;

    { ------------------------------------------------------------------ }
    { Parser — structure                                                   }
    { ------------------------------------------------------------------ }
    procedure TestParse_Unit_IsNotProgram;
    { A variable declared twice in a unit's interface is reported, not a
      crash: the duplicate's symbol was freed before the message read its
      name (nil dereference in DefineGlobalLastWins) }
    procedure TestSemantic_DuplicateInterfaceVar_Reported;
    { A unit's interface tables name the unit's OWN interface, not a
      same-named interface of the program using it: x86-64 looked the name
      up in the flat table and emitted itab/typeinfo references to the
      program's type (typeinfo.KP_IGr), which no object defined }
    procedure TestCodegen_UnitIntfTables_IgnoreProgramNamesake;
    procedure TestCodegen_IsAs_QualifiedType_BindsUnitsNamesake;
    { AnalyseUnitForExport -- the path of a unit compiled with the program
      that uses it -- folds variable initialisers: it never analysed them,
      so 'A: Int32 = 2 + 3' or '= K' kept the parser's 0 }
    procedure TestSemantic_ExportPathFoldsVarInitialisers;
    procedure TestParse_Unit_Name;
    procedure TestParse_Unit_IntfHasForwardDecls;
    procedure TestParse_Unit_ForwardDeclHasNilBody;
    procedure TestParse_Unit_ImplHasFullBodies;
    procedure TestParse_Unit_ImplBodyIsNotNil;
    { Nested procedure as the FIRST item in an impl routine's body must not be
      mistaken for a second top-level decl (impl-section parser).  Andrew's
      fix 82e770ac. }
    procedure TestParse_Unit_ImplNestedProcFirst_SingleDecl;
    procedure TestParse_Unit_ImplNestedProcFirst_HasBody;
    procedure TestParse_Unit_IntfTypeDecl;
    procedure TestParse_Unit_ForwardDeclParamCount;
    procedure TestParse_Unit_MultipleForwardDecls;
    { Issue #172: the legacy Turbo Pascal unit-initialization form
      `implementation ... begin ... end.` is deliberately unsupported.
      Blaise requires an explicit `initialization` section.  A bare
      `begin` block at unit-body position must give a clear, actionable
      error, not the raw `Expected 'end' but got 'begin'`. }
    procedure TestParse_Unit_LegacyBeginBody_Rejected;

    { ------------------------------------------------------------------ }
    { Semantic                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Unit_OK;
    procedure TestSemantic_Unit_WithType_OK;
    { Qualified type name 'System.Int32' resolves to the builtin. }
    procedure TestSemantic_Unit_QualifiedType_OK;
    procedure TestSemantic_Unit_ImplBodyUsesIntfType;
    procedure TestSemantic_Unit_SignatureMismatch_ParamCount_RaisesError;
    procedure TestSemantic_Unit_MissingImpl_RaisesError;
    procedure TestSemantic_Unit_ImplOnlyDecl_OK;
    { Module names are reserved identifiers (issue #84): a unit's own
      name cannot be redeclared by interface or implementation decls;
      routine-local scopes may still shadow it. }
    procedure TestSemantic_UnitName_RedeclaredAsIntfVar_RaisesError;
    procedure TestSemantic_UnitName_RedeclaredAsImplVar_RaisesError;
    procedure TestSemantic_UnitName_LocalShadow_OK;

    { Interface-section global variable is registered and visible to
      implementation-section function bodies. }
    procedure TestSemantic_Unit_IntfVarVisibleInImpl;
    { Implementation-section type declarations are processed (e.g.
      enum types declared after the 'implementation' keyword can be
      used to type subsequent var declarations). }
    procedure TestSemantic_Unit_ImplTypeDecl;
    { Forward decl with 'overload' directive parses and analyses. }
    procedure TestSemantic_Unit_ForwardOverload_OK;

    { ------------------------------------------------------------------ }
    { Codegen                                                              }
    { ------------------------------------------------------------------ }
    procedure TestCodegen_Unit_NoMainFunction;
    procedure TestCodegen_Unit_ExportsInterfaceRoutinesOnly;
    { GH #269: an implementation spelt in a different case from its interface
      declaration is still the interface routine, so it is still exported }
    procedure TestCodegen_Unit_ImplCaseDiffers_StillExported;
    { GNU as makes an undefined symbol of a `.type` whose label is missing }
    procedure TestCodegen_Unit_TypeDirectivesNameLabels;

    { ------------------------------------------------------------------ }
    { Unit loader                                                          }
    { ------------------------------------------------------------------ }
    { Missing unit with no search paths must raise EUnitNotFound, not
      silently succeed (regression for issue #31). }
    procedure TestUnitLoader_MissingUnit_NoSearchPaths_RaisesError;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TUnitTests.ParseUnit(const ASrc: string): TUnit;
var L: TLexer; P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.ParseUnit();
  finally
    P.Free(); L.Free();
  end;
end;

function TUnitTests.AnalyseUnit(const ASrc: string): TUnit;
var A: TSemanticAnalyser;
begin
  Result := ParseUnit(ASrc);
  A := TSemanticAnalyser.Create();
  try
    A.AnalyseUnit(Result);
  finally
    A.Free();
  end;
end;

procedure TUnitTests.AnalyseUnitExpectError(const ASrc: string);
var U: TUnit;
begin
  try
    U := AnalyseUnit(ASrc);
    U.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do ;
  end;
end;

{ ------------------------------------------------------------------ }
{ Shared source snippets                                               }
{ ------------------------------------------------------------------ }

const
  SrcUnitFuncs =
    '''
        unit MathUtils;
        interface
        function Add(A, B: Int): Int;
        function Mul(A, B: Int): Int;
        implementation
        function Add(A, B: Int): Int;
        begin
          Result := A + B
        end;
        function Mul(A, B: Int): Int;
        begin
          Result := A * B
        end;
        end.
        ''';

  SrcUnitWithType =
    '''
        unit Shapes;
        interface
        type
          TBox = record
            W: Int;
            H: Int;
          end;
        function Area(W, H: Int): Int;
        implementation
        function Area(W, H: Int): Int;
        begin
          Result := W * H
        end;
        end.
        ''';

  SrcUnitImplOnly =
    '''
        unit Internals;
        interface
        function Pub(X: Int): Int;
        implementation
        function Helper(X: Int): Int;
        begin
          Result := X + 1
        end;
        function Pub(X: Int): Int;
        begin
          Result := Helper(X)
        end;
        end.
        ''';

  { Implementation-section routine whose body leads with a nested procedure
    declaration (no preceding var/const/type).  The outer routine must parse
    as a single decl WITH a body, not split into two bodyless decls. }
  SrcUnitNestedProcFirst =
    '''
        unit Nested;
        interface
        function Outer(N: Int): Int;
        implementation
        function Outer(N: Int): Int;
          function Inner(X: Int): Int;
          begin
            Result := X + 1
          end;
        var
          T: Int;
        begin
          T := Inner(N);
          Result := T
        end;
        end.
        ''';

  { Qualified type names resolve by their final dotted component through the
    uses chain.  'System.Int32' needs no cross-unit load — System is
    implicit and Integer is builtin — so it self-containedly exercises the
    qualifier-stripping type resolver. }
  SrcUnitQualifiedType =
    '''
        unit QualT;
        interface
        function Twice(N: System.Int): System.Int;
        implementation
        function Twice(N: System.Int): System.Int;
        begin
          Result := N * 2
        end;
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Lexer tests                                                          }
{ ------------------------------------------------------------------ }

procedure TUnitTests.TestLexer_Unit_Keyword;
var L: TLexer; T: TToken;
begin
  L := TLexer.Create('unit');
  try
    T := L.Next();
    AssertEquals('unit token', Ord(tkUnit), Ord(T.Kind));
  finally L.Free(); end;
end;

procedure TUnitTests.TestLexer_Interface_Keyword;
var L: TLexer; T: TToken;
begin
  L := TLexer.Create('interface');
  try
    T := L.Next();
    AssertEquals('interface token', Ord(tkIntf), Ord(T.Kind));
  finally L.Free(); end;
end;

procedure TUnitTests.TestLexer_Implementation_Keyword;
var L: TLexer; T: TToken;
begin
  L := TLexer.Create('implementation');
  try
    T := L.Next();
    AssertEquals('implementation token', Ord(tkImplementation), Ord(T.Kind));
  finally L.Free(); end;
end;

{ ------------------------------------------------------------------ }
{ Parser tests                                                         }
{ ------------------------------------------------------------------ }

procedure TUnitTests.TestParse_Unit_IsNotProgram;
var U: TUnit;
begin
  U := ParseUnit(SrcUnitFuncs);
  try
    AssertNotNull('TUnit returned', U);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_Name;
var U: TUnit;
begin
  U := ParseUnit(SrcUnitFuncs);
  try
    AssertEquals('unit name is MathUtils', 'MathUtils', U.Name);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_IntfHasForwardDecls;
var U: TUnit;
begin
  U := ParseUnit(SrcUnitFuncs);
  try
    AssertEquals('intf has 2 forward decls', 2, U.IntfBlock.ProcDecls.Count);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_ForwardDeclHasNilBody;
var U: TUnit; MD: TMethodDecl;
begin
  U := ParseUnit(SrcUnitFuncs);
  try
    MD := TMethodDecl(U.IntfBlock.ProcDecls[0]);
    AssertNull('forward decl body is nil', MD.Body);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_ImplHasFullBodies;
var U: TUnit;
begin
  U := ParseUnit(SrcUnitFuncs);
  try
    AssertEquals('impl has 2 full decls', 2, U.ImplBlock.ProcDecls.Count);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_ImplBodyIsNotNil;
var U: TUnit; MD: TMethodDecl;
begin
  U := ParseUnit(SrcUnitFuncs);
  try
    MD := TMethodDecl(U.ImplBlock.ProcDecls[0]);
    AssertNotNull('impl body is not nil', MD.Body);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_ImplNestedProcFirst_SingleDecl;
var U: TUnit;
begin
  U := ParseUnit(SrcUnitNestedProcFirst);
  try
    AssertEquals('impl has 1 decl (outer routine only)',
      1, U.ImplBlock.ProcDecls.Count);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_ImplNestedProcFirst_HasBody;
var U: TUnit; MD: TMethodDecl;
begin
  U := ParseUnit(SrcUnitNestedProcFirst);
  try
    MD := TMethodDecl(U.ImplBlock.ProcDecls[0]);
    AssertNotNull('outer routine has a body', MD.Body);
    AssertEquals('outer body holds the nested proc',
      1, MD.Body.ProcDecls.Count);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_IntfTypeDecl;
var U: TUnit;
begin
  U := ParseUnit(SrcUnitWithType);
  try
    AssertEquals('intf has 1 type decl', 1, U.IntfBlock.TypeDecls.Count);
    AssertEquals('type name is TBox',
      'TBox', TTypeDecl(U.IntfBlock.TypeDecls[0]).Name);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_ForwardDeclParamCount;
var U: TUnit; MD: TMethodDecl;
begin
  U := ParseUnit(SrcUnitFuncs);
  try
    MD := TMethodDecl(U.IntfBlock.ProcDecls[0]);  { Add }
    AssertEquals('Add has 2 params', 2, MD.Params.Count);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_MultipleForwardDecls;
var U: TUnit;
begin
  U := ParseUnit(SrcUnitImplOnly);
  try
    AssertEquals('intf has 1 forward decl', 1, U.IntfBlock.ProcDecls.Count);
    AssertEquals('impl has 2 full decls',   2, U.ImplBlock.ProcDecls.Count);
  finally U.Free(); end;
end;

procedure TUnitTests.TestParse_Unit_LegacyBeginBody_Rejected;
const
  SrcLegacyBegin =
    '''
    unit tunit;
    interface
    var x: Int;
    implementation
    begin
      x := 1;
    end.
    ''';
begin
  { Issue #172: legacy Turbo Pascal unit-init form is rejected with a
    clear message pointing the user at 'initialization'. }
  try
    ParseUnit(SrcLegacyBegin).Free();
    Fail('Expected EParseError for legacy begin-body unit');
  except
    on E: EParseError do
      AssertTrue('mentions initialization',
        Pos('initialization', E.Message) >= 0);
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic tests                                                       }
{ ------------------------------------------------------------------ }

procedure TUnitTests.TestSemantic_Unit_OK;
begin
  AnalyseUnit(SrcUnitFuncs).Free();
end;

procedure TUnitTests.TestSemantic_Unit_WithType_OK;
begin
  AnalyseUnit(SrcUnitWithType).Free();
end;

procedure TUnitTests.TestSemantic_Unit_QualifiedType_OK;
begin
  AnalyseUnit(SrcUnitQualifiedType).Free();
end;

procedure TUnitTests.TestSemantic_Unit_ImplBodyUsesIntfType;
begin
  { TBox is declared in interface; impl body can reference it }
  AnalyseUnit(SrcUnitWithType).Free();
end;

procedure TUnitTests.TestSemantic_Unit_SignatureMismatch_ParamCount_RaisesError;
begin
  AnalyseUnitExpectError(
    'unit Bad;' + #10 +
    'interface' + #10 +
    'function Add(A, B: Int): Int;' + #10 +
    'implementation' + #10 +
    'function Add(A: Int): Int;'         + #10 +  { wrong: 1 param }
    '''
        begin
          Result := A
        end;
        end.
        ''');
end;

procedure TUnitTests.TestSemantic_Unit_MissingImpl_RaisesError;
begin
  AnalyseUnitExpectError(
    '''
        unit Bad;
        interface
        function Add(A, B: Int): Int;
        implementation
        end.
        ''');                                     { no implementation of Add }
end;

procedure TUnitTests.TestSemantic_UnitName_RedeclaredAsIntfVar_RaisesError;
begin
  AnalyseUnitExpectError(
    '''
        unit Clash;
        interface
        var Clash: Int;
        implementation
        end.
        ''');
end;

procedure TUnitTests.TestSemantic_UnitName_RedeclaredAsImplVar_RaisesError;
begin
  AnalyseUnitExpectError(
    '''
        unit Clash;
        interface
        implementation
        var Clash: Int;
        end.
        ''');
end;

procedure TUnitTests.TestSemantic_UnitName_LocalShadow_OK;
begin
  AnalyseUnit(
    '''
        unit Outer;
        interface
        procedure P;
        implementation
        procedure P;
        var Outer: Int;
        begin
          Outer := 1;
        end;
        end.
        ''').Free();
end;

procedure TUnitTests.TestSemantic_Unit_ImplOnlyDecl_OK;
begin
  { Helper is impl-only; Pub calls Helper — both should resolve }
  AnalyseUnit(SrcUnitImplOnly).Free();
end;

{ ------------------------------------------------------------------ }
{ Codegen tests                                                        }
{ ------------------------------------------------------------------ }

procedure TUnitTests.TestCodegen_Unit_NoMainFunction;
begin
  { A unit compiled on its own is a library object: no program entry. }
  AssertTrue('x86-64: no main', Pos(#10 + 'main:', GenUnitAsm(SrcUnitFuncs, TargetX86_64)) < 0);
  AssertTrue('arm64: no main', Pos(#10 + '_main:', GenUnitAsm(SrcUnitFuncs, TargetArm64)) < 0);
end;

procedure TUnitTests.TestCodegen_Unit_ExportsInterfaceRoutinesOnly;
var
  X86, A64: string;
begin
  { Interface routines are defined under their unit-prefixed name and
    exported for the objects that use the unit; an implementation-only
    routine is defined but, on x86-64, stays private to the unit's object.  The symbol
    binding is invisible within one program -- it decides what links. }
  X86 := GenUnitAsm(SrcUnitFuncs, TargetX86_64);
  A64 := GenUnitAsm(SrcUnitFuncs, TargetArm64);
  AssertTrue('x86-64: MathUtils.0.Add defined', Pos(#10 + 'MathUtils.0.Add:', X86) >= 0);
  AssertTrue('x86-64: MathUtils.0.Mul exported', Pos('.globl MathUtils.0.Mul', X86) >= 0);
  AssertTrue('arm64: MathUtils.0.Add defined', Pos(#10 + '_MathUtils.0.Add:', A64) >= 0);
  AssertTrue('arm64: MathUtils.0.Mul exported', Pos('.globl _MathUtils.0.Mul', A64) >= 0);
  X86 := GenUnitAsm(SrcUnitImplOnly, TargetX86_64);
  A64 := GenUnitAsm(SrcUnitImplOnly, TargetArm64);
  AssertTrue('x86-64: Internals.0.Pub exported', Pos('.globl Internals.0.Pub', X86) >= 0);
  AssertTrue('x86-64: Internals.0.Helper defined', Pos(#10 + 'Internals.0.Helper:', X86) >= 0);
  AssertTrue('x86-64: Internals.0.Helper not exported',
    Pos('.globl Internals.0.Helper', X86) < 0);
  AssertTrue('arm64: Internals.0.Pub exported', Pos('.globl _Internals.0.Pub', A64) >= 0);
  { arm64 exports every routine; the unit-prefixed name cannot collide, so
    only its definition is pinned there }
  AssertTrue('arm64: Internals.0.Helper defined', Pos(#10 + '_Internals.0.Helper:', A64) >= 0);
end;

procedure TUnitTests.TestCodegen_Unit_ImplCaseDiffers_StillExported;
const
  USrc = '''
    unit CaseU;
    interface
    procedure Capitalized(A: Int16);
    implementation
    procedure capitalized(A: Int16);
    begin
    end;
    end.
    ''';
var
  X86, A64: string;
begin
  X86 := GenUnitAsm(USrc, TargetX86_64);
  A64 := GenUnitAsm(USrc, TargetArm64);
  AssertTrue('x86-64: CaseU.0.Capitalized exported',
    Pos('.globl CaseU.0.Capitalized', X86) >= 0);
  AssertTrue('arm64: CaseU.0.Capitalized exported',
    Pos('.globl _CaseU.0.Capitalized', A64) >= 0);
end;

procedure TUnitTests.TestCodegen_Unit_TypeDirectivesNameLabels;
const
  USrc = '''
    unit Typed.U;
    interface
    type
      TNode = class
        Name: string;
        function Get: string; virtual;
      end;
    threadvar
      T: string;
    var
      G: TNode;
    implementation
    function TNode.Get: string;
    begin
      Result := T;
    end;
    initialization
      G := TNode.Create();
      T := 'a';
    finalization
      G := nil;
    end.
    ''';
var
  Lines: TStringList;
  AsmT, Name, Bad: string;
  I, Count: Int;
begin
  AsmT := #10 + GenUnitAsm(USrc, TargetX86_64);
  Lines := TStringList.Create();
  Lines.Text := AsmT;
  Bad := '';
  Count := 0;
  for I := 0 to Lines.Count - 1 do
    if StartsStr('.type ', Lines.Strings[I]) then
    begin
      Inc(Count);
      Name := StrCopyTail(Lines.Strings[I], 6);
      Name := Copy(Name, 0, Pos(',', Name));
      if Pos(#10 + Name + ':', AsmT) < 0 then
        Bad := Bad + ' ' + Name;
    end;
  AssertTrue('directives read', Count > 3);
  AssertEquals('no label of the name', '', Bad);
end;

procedure TUnitTests.TestSemantic_Unit_IntfVarVisibleInImpl;
var
  U: TUnit;
begin
  U := AnalyseUnit(
    '''
        unit U;
        interface
        var Counter: Int;
        procedure Bump;
        implementation
        procedure Bump;
        begin Counter := Counter + 1 end;
        end.
        ''');
  U.Free();
end;

procedure TUnitTests.TestSemantic_Unit_ImplTypeDecl;
var
  U: TUnit;
begin
  U := AnalyseUnit(
    '''
        unit U;
        interface
        procedure Bump;
        implementation
        type
          TMode = (mA, mB, mC);
        var CurrentMode: TMode;
        procedure Bump;
        begin CurrentMode := mA end;
        end.
        ''');
  U.Free();
end;

procedure TUnitTests.TestSemantic_Unit_ForwardOverload_OK;
var
  U: TUnit;
begin
  U := AnalyseUnit(
    '''
        unit U;
        interface
        function Add(A, B: Int): Int; overload;
        function Add(A, B: Float64):  Float64;  overload;
        implementation
        function Add(A, B: Int): Int; overload;
        begin Result := A + B end;
        function Add(A, B: Float64): Float64; overload;
        begin Result := A + B end;
        end.
        ''');
  U.Free();
end;

procedure TUnitTests.TestUnitLoader_MissingUnit_NoSearchPaths_RaisesError;
var
  Lexer:      TLexer;
  Parser:     TParser;
  Prog:       TProgram;
  Loader:     TUnitLoader;
  SearchPaths: TStringList;
  Units:      TObjectList;
begin
  Lexer  := TLexer.Create('program nounit; uses zip, zilch, nada; begin end.');
  Parser := TParser.Create(Lexer);
  Prog   := Parser.Parse();
  try
    SearchPaths := TStringList.Create();
    try
      Loader := TUnitLoader.Create(SearchPaths);
      try
        try
          Units := Loader.LoadAll(Prog.UsedUnits);
          Units.Free();
          Fail('Expected EUnitNotFound');
        except
          on E: EUnitNotFound do ;
        end;
      finally
        Loader.Free();
      end;
    finally
      SearchPaths.Free();
    end;
  finally
    Prog.Free();
    Parser.Free();
    Lexer.Free();
  end;
end;

procedure TUnitTests.TestSemantic_DuplicateInterfaceVar_Reported;
var
  Msg: string;
begin
  Msg := '';
  try
    GenAsmWithUnit('''
      unit ua;
      interface
      var
        X: Int;
        X: Int;
      implementation
      end.
      ''', 'program p; uses ua; begin end.', TargetX86_64);
  except
    on E: ESemanticError do
      Msg := E.Message;
  end;
  AssertTrue('duplicate reported: ' + Msg,
    Pos('Duplicate identifier ''X''', Msg) >= 0);
end;

procedure TUnitTests.TestCodegen_UnitIntfTables_IgnoreProgramNamesake;
const
  UnitSrc = '''
    unit KU;
    interface
    type
      IGr = interface function Hi(): Int; end;
      TCls = class(TObject, IGr) public function Hi(): Int; end;
    implementation
    function TCls.Hi(): Int; begin Result := 7 end;
    end.
    ''';
  ProgSrc = '''
    program KP;
    uses KU;
    type
      IGr = interface function Hi(): Int; end;
      TMine = class(TObject, IGr) public function Hi(): Int; end;
    function TMine.Hi(): Int; begin Result := 3 end;
    begin
    end.
    ''';
var
  AsmT: string;
begin
  AsmT := GenAsmWithUnit(UnitSrc, ProgSrc, TargetX86_64);
  AssertTrue('the unit''s itab names the unit''s interface',
    Pos('itab.KU.0.TCls.KU.0.IGr:', AsmT) >= 0);
  AssertTrue('nothing names the program''s interface with a unit prefix',
    Pos('KP_IGr', AsmT) < 0);
end;

{ BUG-20261022-is-as-qualified-type: O is KU.TMine tests for the UNIT's
  class even though the program declares its own TMine. }
procedure TUnitTests.TestCodegen_IsAs_QualifiedType_BindsUnitsNamesake;
const
  UnitSrc = '''
    unit KU;
    interface
    type
      TMine = class end;
    implementation
    end.
    ''';
  ProgSrc = '''
    program KP;
    uses KU;
    type
      TMine = class end;
    var
      O: TObject;
      B: Boolean;
    begin
      B := O is KU.TMine;
      O := O as KU.TMine
    end.
    ''';
var
  AsmX, AsmA: string;
begin
  AsmX := GenAsmWithUnit(UnitSrc, ProgSrc, TargetX86_64);
  AsmA := GenAsmWithUnit(UnitSrc, ProgSrc, TargetArm64);
  AssertTrue('x86-64: is/as load the unit''s typeinfo',
    Pos('leaq typeinfo.KU.0.TMine(%rip)', AsmX) >= 0);
  AssertTrue('x86-64: nothing tests for the program''s TMine',
    Pos('leaq typeinfo.TMine(%rip)', AsmX) < 0);
  AssertTrue('arm64: is/as load the unit''s typeinfo',
    Pos('typeinfo.KU.0.TMine@PAGE', AsmA) >= 0);
  AssertTrue('arm64: nothing tests for the program''s TMine',
    Pos('typeinfo.TMine@PAGE', AsmA) < 0);
end;

procedure TUnitTests.TestSemantic_ExportPathFoldsVarInitialisers;
var
  U: TUnit;
  A: TSemanticAnalyser;

  function InitOf(ABlock: TBlock; const AName: string): TConstDecl;
  var
    I: Int;
  begin
    Result := nil;
    for I := 0 to ABlock.Decls.Count - 1 do
      if TVarDecl(ABlock.Decls.Items[I]).Names.IndexOf(AName) >= 0 then
        Exit(TVarDecl(ABlock.Decls.Items[I]).InitConst);
  end;

begin
  U := ParseUnit('''
    unit ua;
    interface
    const
      K = 40;
    var
      VA: Int32 = 2 + 3;
      VB: Int32 = K;
      VC: Int32 = K * 2 + 1;
    implementation
    var
      VD: Int32 = 1 shl 4;
    end.
    ''');
  try
    A := TSemanticAnalyser.Create();
    try
      A.AnalyseUnitForExport(U);
      AssertEquals('interface 2 + 3', 5, InitOf(U.IntfBlock, 'VA').IntVal);
      AssertEquals('interface K', 40, InitOf(U.IntfBlock, 'VB').IntVal);
      AssertEquals('interface K * 2 + 1', 81, InitOf(U.IntfBlock, 'VC').IntVal);
      AssertEquals('implementation 1 shl 4', 16,
        InitOf(U.ImplBlock, 'VD').IntVal);
    finally
      A.Free();
    end;
  finally
    U.Free();
  end;
end;

initialization
  RegisterTest(TUnitTests);

end.
