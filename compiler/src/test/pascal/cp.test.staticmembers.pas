{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.staticmembers;

{ Tests for `static` (class-level) members: static var, static const,
  static function/procedure, static property, on classes and records.
  Feature 1 of the static-members work.  Covers the PARSER layer
  (TStaticMembersParseTests — the forms parse, the IsStatic / IsClassVar AST
  flags are set, and `static constructor` / `static destructor` are rejected)
  and the SEMANTIC layer (TStaticMembersSemTests — resolution of static vars
  to shared globals, no-Self static methods).  Lowering -- shared global slots,
  qualified reads and writes, static properties, the program-exit release of
  class-typed static vars -- is covered end to end by
  cp.test.e2e.staticmembers.pas. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSemantic, uSymbolTable, blaise.codegen,
  cp.test.harness;

type
  TStaticMembersParseTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function ClassOf(AProg: TProgram; AIndex: Int): TClassTypeDef;
    function RecordOf(AProg: TProgram; AIndex: Int): TRecordTypeDef;
    procedure ParseExpectError(const ASrc: string);
    procedure ParseExpectErrorMsg(const ASrc, AExpectedSubstr: string);
  published
    { static var / static const sections on a class }
    procedure TestParse_StaticVarSection_SetsIsClassVar;
    procedure TestParse_PlainFieldAfterStaticVar_NotClassVar;
    procedure TestParse_PrivateStaticVar_SetsIsClassVar;
    procedure TestParse_StaticConstSection_OnClass;
    procedure TestParse_StaticConstSection_FollowedByMoreMembers;

    { static method prefix and section }
    procedure TestParse_StaticFunctionPrefix_SetsIsStatic;
    procedure TestParse_StaticProcedurePrefix_SetsIsStatic;
    procedure TestParse_StaticSection_AppliesToMethods;
    procedure TestParse_PlainMethodAfterStaticSection_NotStatic;
    { A `static` member prefix on the line after a visibility keyword applies
      to that member only; the section qualifier is `static` on the
      visibility keyword's own line (`public static`). }
    procedure TestParse_StaticPrefixAfterVisibility_OneMemberOnly;
    procedure TestParse_StaticPropertyPrefixAfterVisibility_OneMemberOnly;
    procedure TestParse_StaticPrefixAfterStrictPrivate_OneMemberOnly;
    procedure TestParse_StaticPrefixAfterVisibilityInRecord_OneMemberOnly;
    { BUG-036: a bare `static var` BLOCK ends at the first method/property —
      a method declared right after it must NOT silently become static
      (that made instance fields invisible in its body). }
    procedure TestParse_MethodAfterBareStaticVar_NotStatic;
    procedure TestParse_PropertyAfterBareStaticVar_NotStatic;
    procedure TestParse_BareStaticKeepsCurrentVisibility;

    { static property }
    procedure TestParse_StaticProperty_SetsIsStatic;

    { out-of-line static impl }
    procedure TestParse_StaticImpl_OutOfLine;

    { records }
    procedure TestParse_StaticFunctionInRecord_SetsIsStatic;
    procedure TestParse_StaticVarInRecord_SetsIsClassVar;
    procedure TestParse_StaticConstInRecord;

    { rejections }
    procedure TestParse_StaticConstructor_Rejected;
    procedure TestParse_StaticDestructor_Rejected;
  end;

implementation

function TStaticMembersParseTests.ParseSrc(const ASrc: string): TProgram;
var L: TLexer; P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free(); L.Free();
  end;
end;

function TStaticMembersParseTests.ClassOf(AProg: TProgram; AIndex: Int): TClassTypeDef;
var TD: TTypeDecl;
begin
  TD := TTypeDecl(AProg.Block.TypeDecls.Items[AIndex]);
  Result := TD.Def as TClassTypeDef;
end;

function TStaticMembersParseTests.RecordOf(AProg: TProgram; AIndex: Int): TRecordTypeDef;
var TD: TTypeDecl;
begin
  TD := TTypeDecl(AProg.Block.TypeDecls.Items[AIndex]);
  Result := TD.Def as TRecordTypeDef;
end;

procedure TStaticMembersParseTests.ParseExpectError(const ASrc: string);
var Prog: TProgram;
begin
  try
    Prog := ParseSrc(ASrc);
    Prog.Free();
    Fail('Expected EParseError');
  except
    on E: EParseError do ;
  end;
end;

procedure TStaticMembersParseTests.ParseExpectErrorMsg(const ASrc, AExpectedSubstr: string);
var Prog: TProgram;
begin
  try
    Prog := ParseSrc(ASrc);
    Prog.Free();
    Fail('Expected EParseError');
  except
    on E: EParseError do
      AssertTrue('error message contains "' + AExpectedSubstr + '" (got: ' +
        E.Message + ')', Pos(AExpectedSubstr, E.Message) >= 0);
  end;
end;

{ ------------------------------------------------------------------ }
{  static var / static const                                          }
{ ------------------------------------------------------------------ }

procedure TStaticMembersParseTests.TestParse_StaticVarSection_SetsIsClassVar;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          static var
            FInstance: TFoo;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef; F: TFieldDecl;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertEquals('one field', 1, C.Fields.Count);
    F := TFieldDecl(C.Fields.Items[0]);
    AssertEquals('field name', 'FInstance', F.Names[0]);
    AssertTrue('FInstance is a class var', F.IsClassVar);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_PlainFieldAfterStaticVar_NotClassVar;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          static var
            FShared: Int;
          public
            FInst: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertEquals('two fields', 2, C.Fields.Count);
    AssertTrue('FShared is class var', TFieldDecl(C.Fields.Items[0]).IsClassVar);
    AssertFalse('FInst is NOT class var (section reset by public)',
      TFieldDecl(C.Fields.Items[1]).IsClassVar);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_PrivateStaticVar_SetsIsClassVar;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private static var
            FInstance: TFoo;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertEquals('one field', 1, C.Fields.Count);
    AssertTrue('private static var is class var',
      TFieldDecl(C.Fields.Items[0]).IsClassVar);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_StaticConstSection_OnClass;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          static const
            MaxItems = 256;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertEquals('one const', 1, C.ConstDecls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_StaticConstSection_FollowedByMoreMembers;
const
  { A static const section is not the last section: the const block must stop
    at the following `private` visibility keyword rather than swallowing it. }
  Src =
    '''
        program P;
        type
          TFoo = class
          private static const
            MaxEntries = 256;
          private
            FCount: Int;
          public
            function GetCount: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertEquals('one const', 1, C.ConstDecls.Count);
    AssertEquals('one field', 1, C.Fields.Count);
    AssertEquals('field name', 'FCount', TFieldDecl(C.Fields.Items[0]).Names[0]);
    AssertEquals('one method', 1, C.Methods.Count);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{  static methods                                                      }
{ ------------------------------------------------------------------ }

procedure TStaticMembersParseTests.TestParse_StaticFunctionPrefix_SetsIsStatic;
const
  Src =
    '''
        program P;
        type
          TFoo = class
            static function GetInstance: TFoo;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef; M: TMethodDecl;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertEquals('one method', 1, C.Methods.Count);
    M := TMethodDecl(C.Methods.Items[0]);
    AssertEquals('method name', 'GetInstance', M.Name);
    AssertTrue('GetInstance is static', M.IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_StaticProcedurePrefix_SetsIsStatic;
const
  Src =
    '''
        program P;
        type
          TFoo = class
            static procedure Reset;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertTrue('Reset is static', TMethodDecl(C.Methods.Items[0]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_StaticSection_AppliesToMethods;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          public static
            function A: Int;
            function B: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertEquals('two methods', 2, C.Methods.Count);
    AssertTrue('A is static', TMethodDecl(C.Methods.Items[0]).IsStatic);
    AssertTrue('B is static', TMethodDecl(C.Methods.Items[1]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_PlainMethodAfterStaticSection_NotStatic;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          public static
            function A: Int;
          public
            function B: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertTrue('A is static', TMethodDecl(C.Methods.Items[0]).IsStatic);
    AssertFalse('B is NOT static (section reset by public)',
      TMethodDecl(C.Methods.Items[1]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_StaticPrefixAfterVisibility_OneMemberOnly;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          public
            static function Make: TFoo;
            function Count: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertTrue('Make is static', TMethodDecl(C.Methods.Items[0]).IsStatic);
    AssertFalse('Count is an instance method', TMethodDecl(C.Methods.Items[1]).IsStatic);
  finally
    Prog.Free();
  end;
end;

{ The example in language-rationale.adoc ("static"): Instance is static,
  Items is an ordinary property. }
procedure TStaticMembersParseTests.TestParse_StaticPropertyPrefixAfterVisibility_OneMemberOnly;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private
            function GetItem(I: Int): Int;
            static function GetInstance: TFoo;
          public
            static property Instance: TFoo read GetInstance;
            property Items[I: Int]: Int read GetItem;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertTrue('Instance is static', TPropertyDecl(C.Properties.Items[0]).IsStatic);
    AssertFalse('Items is not', TPropertyDecl(C.Properties.Items[1]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_StaticPrefixAfterStrictPrivate_OneMemberOnly;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          strict private
            static procedure Reset;
            procedure Touch;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertTrue('Reset is static', TMethodDecl(C.Methods.Items[0]).IsStatic);
    AssertFalse('Touch is not', TMethodDecl(C.Methods.Items[1]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_StaticPrefixAfterVisibilityInRecord_OneMemberOnly;
const
  Src =
    '''
        program P;
        type
          TPt = record
          public
            static function Zero: TPt;
            function Len: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; R: TRecordTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    R := RecordOf(Prog, 0);
    AssertTrue('Zero is static', TMethodDecl(R.Methods.Items[0]).IsStatic);
    AssertFalse('Len is not', TMethodDecl(R.Methods.Items[1]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_BareStaticKeepsCurrentVisibility;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private
            FInst: Int;
          static
            function A: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertFalse('FInst not class var', TFieldDecl(C.Fields.Items[0]).IsClassVar);
    AssertTrue('A is static', TMethodDecl(C.Methods.Items[0]).IsStatic);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{  static property                                                     }
{ ------------------------------------------------------------------ }

procedure TStaticMembersParseTests.TestParse_StaticProperty_SetsIsStatic;
const
  Src =
    '''
        program P;
        type
          TFoo = class
            static function GetInstance: TFoo;
            static property Instance: TFoo read GetInstance;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef; Pr: TPropertyDecl;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertEquals('one property', 1, C.Properties.Count);
    Pr := TPropertyDecl(C.Properties.Items[0]);
    AssertEquals('property name', 'Instance', Pr.Name);
    AssertTrue('Instance property is static', Pr.IsStatic);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{  out-of-line static impl                                             }
{ ------------------------------------------------------------------ }

procedure TStaticMembersParseTests.TestParse_StaticImpl_OutOfLine;
const
  Src =
    '''
        program P;
        type
          TFoo = class
            static function GetInstance: TFoo;
          end;
        static function TFoo.GetInstance: TFoo;
        begin
          Result := nil;
        end;
        begin end.
        ''';
var Prog: TProgram; M: TMethodDecl;
begin
  Prog := ParseSrc(Src);
  try
    { The out-of-line impl is a standalone proc decl in the block. }
    AssertEquals('one standalone proc', 1, Prog.Block.ProcDecls.Count);
    M := TMethodDecl(Prog.Block.ProcDecls.Items[0]);
    AssertTrue('out-of-line impl is static', M.IsStatic);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{  records                                                             }
{ ------------------------------------------------------------------ }

procedure TStaticMembersParseTests.TestParse_StaticFunctionInRecord_SetsIsStatic;
const
  Src =
    '''
        program P;
        type
          TInfo = record
            Category: string;
            static function New(const C: string): TInfo;
          end;
        begin end.
        ''';
var Prog: TProgram; R: TRecordTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    R := RecordOf(Prog, 0);
    AssertEquals('one method', 1, R.Methods.Count);
    AssertTrue('New is static', TMethodDecl(R.Methods.Items[0]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_StaticVarInRecord_SetsIsClassVar;
const
  Src =
    '''
        program P;
        type
          TInfo = record
            Category: string;
          static var
            Count: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; R: TRecordTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    R := RecordOf(Prog, 0);
    AssertEquals('two fields', 2, R.Fields.Count);
    AssertFalse('Category not class var', TFieldDecl(R.Fields.Items[0]).IsClassVar);
    AssertTrue('Count is class var', TFieldDecl(R.Fields.Items[1]).IsClassVar);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_StaticConstInRecord;
const
  Src =
    '''
        program P;
        type
          TInfo = record
            X: Int;
          static const
            Tag = 7;
          end;
        begin end.
        ''';
var Prog: TProgram; R: TRecordTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    R := RecordOf(Prog, 0);
    AssertEquals('one const', 1, R.ConstDecls.Count);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{  rejections                                                          }
{ ------------------------------------------------------------------ }

procedure TStaticMembersParseTests.TestParse_StaticConstructor_Rejected;
const
  Src =
    '''
        program P;
        type
          TFoo = class
            static constructor Create;
          end;
        begin end.
        ''';
begin
  ParseExpectErrorMsg(Src, 'static');
end;

procedure TStaticMembersParseTests.TestParse_StaticDestructor_Rejected;
const
  Src =
    '''
        program P;
        type
          TFoo = class
            static destructor Destroy;
          end;
        begin end.
        ''';
begin
  ParseExpectErrorMsg(Src, 'static');
end;

{ ================================================================== }
{  Semantic tests                                                     }
{ ================================================================== }

type
  TStaticMembersSemTests = class(TTestCase)
  private
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectErrorMsg(const ASrc, AExpectedSubstr: string);
    function MethodBody(AProg: TProgram; const AName: string): TBlock;
    procedure AssertStaticCallExpr(ABody: TBlock; const AWhat: string);
    procedure AssertStaticCallStmt(ABody: TBlock; const AWhat: string);
  published
    { TFoo.P(args), P a procedural static var: a call through the value it
      holds, like F := TFoo.P; F(args) -- it was "Type 'TFoo' has no
      method 'P'" (BUG-20261127-static-proc-var-call) }
    procedure TestSemantic_ProcStaticVar_QualifiedCall_LowersToIndirectCall;
    { TFoo.StaticArr[I] reads and writes one element (the index was dropped,
      so the whole array was read and written) }
    procedure TestSem_StaticVar_ElementReadWrite;
    { a BARE element or field write to a static var inside a method of its
      class (Slots[I] := V, Pt.X := V) stores to the shared global, not to a
      symbol under the declared name, which bound to nothing }
    procedure TestCodegen_StaticVar_BareElemAndFieldWrite_SharedGlobal;
    { a method called on a BARE static var inside a method of its class
      (FList.Add(S); and N := FList.Add(S)) loads the receiver from the
      shared global: the receiver kept its declared name, an undefined
      symbol at link time }
    procedure TestCodegen_StaticVar_BareMethodCallReceiver_SharedGlobal;
    { a static method called through an INSTANCE (H.M()) is a static call,
      no Self -- x86-64 passed the instance as a first argument }
    procedure TestSem_StaticMethodThroughInstance_IsStaticCall;
    { a static method called BARE inside a method of its type -- from an
      instance method and from a static method, as an expression and as a
      statement -- is the static call TFoo.M(...), no Self.  Inside an
      instance method it was taken for Self.M(...) and the instance was passed
      as a hidden first argument; inside a static method it was undeclared. }
    procedure TestSem_BareStaticCall_InInstanceMethod_IsStaticCall;
    procedure TestSem_BareStaticCall_InStaticMethod_IsStaticCall;
    procedure TestCodegen_BareStaticCall_NoSelfArgument;
    { a bare INSTANCE method called from a static method is refused by name:
      a static method has no Self to call it on }
    procedure TestSem_BareInstanceCall_InStaticMethod_Rejected;
    { a float static property read compiles on x86-64 (the float arm
      dereferenced the absent FieldInfo: a compiler crash) }
    procedure TestCodegen_StaticFloatPropRead_X86Compiles;
    { a static property read through its getter owns the getter's +1 }
    procedure TestArc_StaticPropGetterRead_Owned;
    { static properties: written through the type name, an instance, and
      bare inside an instance or a static method of the type; backed by a
      static var or by static accessors }
    procedure TestSem_StaticProp_WriteThroughTypeName_SetterCall;
    procedure TestSem_StaticProp_WriteThroughInstance_StaticSetterCall;
    procedure TestSem_StaticProp_BareInStaticMethod_Resolves;
    procedure TestSem_StaticProp_StaticVarBacked_IsFieldAccessor;
    { every static var's mangled label is known to the symbol table, so a
      backend can reference it from another translation unit }
    procedure TestSem_StaticVar_EmitNameRegistered;
    { static var resolves to a shared global, not an instance field }
    procedure TestSem_StaticVar_BareReadResolves;
    procedure TestSem_StaticVar_NotAnInstanceField;
    procedure TestSem_StaticVar_RejectsStringType;
    procedure TestSem_StaticVar_AcceptsClassType;
    procedure TestSem_StaticMethod_NoSelf_CannotTouchInstanceField;
    procedure TestSem_StaticMethod_CanReadStaticVar;
    { TFoo.F without () -- F a static function -- asks for the () as for an
      instance method, directly and as the base of a field read; it read as
      an unknown member (BUG-20261128-static-noparen-diagnostic) }
    procedure TestSem_StaticFunction_NoParens_AsksForThem;
  end;

function TStaticMembersSemTests.AnalyseSrc(const ASrc: string): TProgram;
var L: TLexer; P: TParser; A: TSemanticAnalyser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free(); L.Free();
  end;
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Result);
  finally
    A.Free();
  end;
end;

procedure TStaticMembersSemTests.AnalyseExpectErrorMsg(const ASrc, AExpectedSubstr: string);
var Prog: TProgram;
begin
  try
    Prog := AnalyseSrc(ASrc);
    Prog.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do
      AssertTrue('error message contains "' + AExpectedSubstr + '" (got: ' +
        E.Message + ')', Pos(AExpectedSubstr, E.Message) >= 0);
  end;
end;

procedure TStaticMembersSemTests.TestSem_StaticVar_BareReadResolves;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private static var
            FCount: Int;
            static procedure Bump;
          end;
        static procedure TFoo.Bump;
        begin
          FCount := FCount + 1;
        end;
        begin end.
        ''';
var Prog: TProgram;
begin
  { Just analysing without an "undeclared identifier" error proves the bare
    static-var name resolves inside a static method. }
  Prog := AnalyseSrc(Src);
  Prog.Free();
end;

procedure TStaticMembersSemTests.TestSem_StaticVar_NotAnInstanceField;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private static var
            FShared: Int;
          public
            FInst: Int;
          end;
        var
          F: TFoo;
        begin
          F := TFoo.Create();
          F.FInst := 7;
        end.
        ''';
var Prog: TProgram; RT: TRecordTypeDesc; Sym: TSymbol;
begin
  Prog := AnalyseSrc(Src);
  try
    Sym := Prog.SymbolTable.Lookup('TFoo');
    AssertNotNull('TFoo type present', Sym);
    RT := TRecordTypeDesc(Sym.TypeDesc);
    { The class has exactly ONE instance field (FInst); FShared is a static
      var and must NOT occupy an instance slot. }
    AssertNotNull('FInst is an instance field', RT.FindField('FInst'));
    AssertNull('FShared is NOT an instance field', RT.FindField('FShared'));
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersSemTests.TestSem_StaticVar_RejectsStringType;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private static var
            FName: string;
            FData: array of Int;
          end;
        begin end.
        ''';
var
  Prog: TProgram;
begin
  { String and dynamic-array static vars are now SUPPORTED (BUG-20260720-static-
    var-string-unsupported lifted the restriction — the store/read paths were
    already type-generic; teardown releases by type).  Drive the full analyse ->
    Free cycle and assert it completes without a rejection. }
  Prog := AnalyseSrc(Src);
  Prog.Free();
  AssertTrue('string + dynarray static vars analyse and tear down cleanly', True);
end;

procedure TStaticMembersSemTests.TestSem_StaticVar_AcceptsClassType;
const
  Src =
    '''
        program P;
        type
          TConfig = class
          private static var
            FInstance: TConfig;
          public
            static function Instance: TConfig;
          end;
        static function TConfig.Instance: TConfig;
        begin
          if FInstance = nil then FInstance := TConfig.Create();
          Result := FInstance;
        end;
        begin TConfig.Instance(); end.
        ''';
var
  Prog: TProgram;
begin
  { A class-typed (self-referential) static var is the canonical singleton
    shape.  This used to corrupt the heap during AST/symbol-table teardown
    (a double-free of the shared GlobalEmitName string registered on the two
    static-var symbols).  Drive the full analyse -> Free cycle and assert it
    completes without error — the teardown is the part under test. }
  Prog := AnalyseSrc(Src);
  Prog.Free();
  AssertTrue('class-typed static var analyses and tears down cleanly', True);
end;

procedure TStaticMembersSemTests.TestSem_StaticMethod_NoSelf_CannotTouchInstanceField;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          public
            FInst: Int;
            static procedure Bad;
          end;
        static procedure TFoo.Bad;
        begin
          FInst := 1;
        end;
        begin end.
        ''';
begin
  { A static method has no Self, so an instance field is not in scope. }
  AnalyseExpectErrorMsg(Src, 'FInst');
end;

procedure TStaticMembersSemTests.TestSem_StaticMethod_CanReadStaticVar;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private static var
            FCount: Int;
          public
            static function GetCount: Int;
          end;
        static function TFoo.GetCount: Int;
        begin
          Result := FCount;
        end;
        begin end.
        ''';
var Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);
  Prog.Free();
end;

procedure TStaticMembersParseTests.TestParse_MethodAfterBareStaticVar_NotStatic;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private
            FName: string;
          public
            constructor Create; overload;
            static var Shared: Int;
            procedure Log;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertTrue('Shared is class var',
      TFieldDecl(C.Fields.Items[1]).IsClassVar);
    AssertFalse('FName stays an instance field',
      TFieldDecl(C.Fields.Items[0]).IsClassVar);
    AssertFalse('Log after the static var block is NOT static',
      TMethodDecl(C.Methods.Items[1]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersParseTests.TestParse_PropertyAfterBareStaticVar_NotStatic;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private
            FVal: Int;
          public
            static var Shared: Int;
            property Val: Int read FVal;
          end;
        begin end.
        ''';
var Prog: TProgram; C: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    C := ClassOf(Prog, 0);
    AssertFalse('property after the static var block is NOT static',
      TPropertyDecl(C.Properties.Items[0]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersSemTests.TestCodegen_StaticVar_BareElemAndFieldWrite_SharedGlobal;
const
  Src = '''
    program P;
    type
      TPt = record X, Y: Int; end;
      TC = class
      private static var
        Slots: array[0..3] of Int;
        Pt: TPt;
      public
        static procedure Put(I, V: Int);
      end;
    static procedure TC.Put(I, V: Int);
    begin
      Slots[I] := V;
      Pt.X := V;
    end;
    begin
      TC.Put(1, 2);
    end.
    ''';
var
  X86, A64: string;
begin
  X86 := GenAsm(Src, TargetX86_64);
  A64 := GenAsm(Src, TargetArm64);
  AssertTrue('x86-64: no bare Slots symbol', Pos(' Slots(%rip)', X86) < 0);
  AssertTrue('x86-64: no bare Pt symbol', Pos(' Pt(%rip)', X86) < 0);
  AssertTrue('arm64: no bare Slots symbol', Pos('_g.Slots@', A64) < 0);
  AssertTrue('arm64: no bare Pt symbol', Pos('_g.Pt@', A64) < 0);
  AssertTrue('x86-64: stores through TC..Slots', Pos('TC..Slots(%rip)', X86) >= 0);
  AssertTrue('arm64: stores through TC..Slots', Pos('_g.TC..Slots@', A64) >= 0);
end;

procedure TStaticMembersSemTests.TestCodegen_StaticVar_BareMethodCallReceiver_SharedGlobal;
const
  Src = '''
    program P;
    type
      TBox = class
        N: Int;
        procedure Bump();
        function Next(): Int;
      end;
      TC = class
      private static var
        Box: TBox;
      public
        static procedure Stmt();
        static function Expr(): Int;
      end;
    procedure TBox.Bump();
    begin
      N := N + 1;
    end;
    function TBox.Next(): Int;
    begin
      Result := N + 1;
    end;
    static procedure TC.Stmt();
    begin
      Box.Bump();
    end;
    static function TC.Expr(): Int;
    begin
      Result := Box.Next();
    end;
    begin
      TC.Stmt();
    end.
    ''';
var
  X86, A64: string;
begin
  X86 := GenAsm(Src, TargetX86_64);
  A64 := GenAsm(Src, TargetArm64);
  AssertTrue('x86-64: no bare Box symbol', Pos(' Box(%rip)', X86) < 0);
  AssertTrue('arm64: no bare Box symbol', Pos('_g.Box@', A64) < 0);
  AssertTrue('x86-64: loads TC..Box', Pos('TC..Box(%rip)', X86) >= 0);
  AssertTrue('arm64: loads TC..Box', Pos('_g.TC..Box@', A64) >= 0);
end;


const
  SrcStaticHost = '''
    program P;
    type
      TBox = class
        N: Int;
      end;
      THost = class
      public
        procedure Dummy;
      private static var
        FFI: Int;
        FSD: Float64;
        FSO: TBox;
      public
        static function GetIx(I: Int): Int;
        static procedure SetIx(I: Int; AV: Int);
        static function GetSD: Float64;
        static procedure SetSD(AV: Float64);
        static function GetSO: TBox;
        static procedure SetSO(AV: TBox);
        static procedure Bump;
        static property Ix[I: Int]: Int read GetIx write SetIx;
        static property SD: Float64 read GetSD write SetSD;
        static property SO: TBox read GetSO write SetSO;
        static property FI: Int read FFI write FFI;
      end;
    procedure THost.Dummy; begin end;
    static function THost.GetIx(I: Int): Int; begin Result := I; end;
    static procedure THost.SetIx(I: Int; AV: Int); begin end;
    static function THost.GetSD: Float64; begin Result := FSD; end;
    static procedure THost.SetSD(AV: Float64); begin FSD := AV; end;
    static function THost.GetSO: TBox; begin Result := FSO; end;
    static procedure THost.SetSO(AV: TBox); begin FSO := AV; end;
    static procedure THost.Bump;
    begin
      FI := FI + 1;
      SD := SD + 1.0;
      Ix[0] := Ix[1];
    end;
    ''';

procedure TStaticMembersSemTests.TestSem_StaticMethodThroughInstance_IsStaticCall;
var
  P: TProgram;
  Call: TMethodCallStmt;
begin
  P := AnalyseSrc(SrcStaticHost + '''
    var H: THost;
    begin
      H := THost.Create();
      H.Bump();
    end.
    ''');
  try
    Call := TMethodCallStmt(P.Block.Stmts.Items[P.Block.Stmts.Count - 1]);
    AssertTrue('H.Bump() is a static call', Call.IsStaticCall);
  finally
    P.Free();
  end;
end;

const
  SrcBareStatic = '''
    program P;
    type
      TFoo = class
      public
        static function Echo(const S: string): string;
        static procedure Note(const S: string);
        function Unqualified(): string;
        procedure Stmt();
        static function FromStatic(): string;
        static procedure StmtFromStatic();
      end;
    static function TFoo.Echo(const S: string): string;
    begin
      Result := '[' + S + ']';
    end;
    static procedure TFoo.Note(const S: string);
    begin
      WriteLn(S);
    end;
    function TFoo.Unqualified(): string;
    begin
      Result := Echo('hello');
    end;
    procedure TFoo.Stmt();
    begin
      Note('x');
    end;
    static function TFoo.FromStatic(): string;
    begin
      Result := Echo('s');
    end;
    static procedure TFoo.StmtFromStatic();
    begin
      Note('y');
    end;
    begin
      WriteLn(TFoo.Create().Unqualified());
    end.
    ''';

function TStaticMembersSemTests.MethodBody(AProg: TProgram;
  const AName: string): TBlock;
var
  I, J: Int;
  TD: TTypeDecl;
  M: TMethodDecl;
begin
  Result := nil;
  for I := 0 to AProg.Block.TypeDecls.Count - 1 do
  begin
    TD := TTypeDecl(AProg.Block.TypeDecls.Items[I]);
    if TD.Def is TClassTypeDef then
      for J := 0 to TClassTypeDef(TD.Def).Methods.Count - 1 do
      begin
        M := TMethodDecl(TClassTypeDef(TD.Def).Methods.Items[J]);
        if (M.Name = AName) and (M.Body <> nil) then
          Result := M.Body;
      end;
  end;
  AssertTrue('method ' + AName + ' has a body', Result <> nil);
end;

{ The first statement of ABody: Result := <static call>, or the bare static
  procedure call. }
procedure TStaticMembersSemTests.AssertStaticCallExpr(ABody: TBlock; const AWhat: string);
var
  A: TAssignment;
begin
  AssertTrue(AWhat + ': an assignment', ABody.Stmts.Items[0] is TAssignment);
  A := TAssignment(ABody.Stmts.Items[0]);
  AssertTrue(AWhat + ': the value is a method call (got ' +
    A.Expr.ClassName + ')', A.Expr is TMethodCallExpr);
  AssertTrue(AWhat + ': a static call', TMethodCallExpr(A.Expr).IsStaticCall);
  AssertEquals(AWhat + ': on TFoo', 'TFoo', TMethodCallExpr(A.Expr).ObjectName);
end;

procedure TStaticMembersSemTests.AssertStaticCallStmt(ABody: TBlock; const AWhat: string);
var
  S: TASTStmt;
begin
  S := TASTStmt(ABody.Stmts.Items[0]);
  if (S is TProcCall) and (TProcCall(S).LoweredCall <> nil) then
    S := TProcCall(S).LoweredCall;
  AssertTrue(AWhat + ': a method call statement (got ' + S.ClassName + ')',
    S is TMethodCallStmt);
  AssertTrue(AWhat + ': a static call', TMethodCallStmt(S).IsStaticCall);
  AssertEquals(AWhat + ': on TFoo', 'TFoo', TMethodCallStmt(S).ObjectName);
end;

procedure TStaticMembersSemTests.TestSem_BareStaticCall_InInstanceMethod_IsStaticCall;
var
  P: TProgram;
begin
  P := AnalyseSrc(SrcBareStatic);
  try
    AssertStaticCallExpr(MethodBody(P, 'Unqualified'), 'Echo(..) in an instance method');
    AssertStaticCallStmt(MethodBody(P, 'Stmt'), 'Note(..) in an instance method');
  finally
    P.Free();
  end;
end;

procedure TStaticMembersSemTests.TestSem_BareStaticCall_InStaticMethod_IsStaticCall;
var
  P: TProgram;
begin
  P := AnalyseSrc(SrcBareStatic);
  try
    AssertStaticCallExpr(MethodBody(P, 'FromStatic'), 'Echo(..) in a static method');
    AssertStaticCallStmt(MethodBody(P, 'StmtFromStatic'), 'Note(..) in a static method');
  finally
    P.Free();
  end;
end;

{ The string argument is the FIRST argument register: the instance is not
  passed ahead of it.  Echo('hello') in TFoo.Unqualified loaded Self into the
  first register and the string into the second. }
procedure TStaticMembersSemTests.TestCodegen_BareStaticCall_NoSelfArgument;
const
  Src = '''
    program P;
    type
      TFoo = class
      public
        static function Echo(const S: string): string;
        function Unqualified(): string;
      end;
    static function TFoo.Echo(const S: string): string;
    begin
      Result := S;
    end;
    function TFoo.Unqualified(): string;
    begin
      Result := Echo('hello');
    end;
    begin
    end.
    ''';
var
  X86, Arm: string;
  Body: string;
  I, J: Int;
begin
  { x86-64: the call's argument setup fills rdi only; arm64: x0 only.  The
    function body between its label and the call must not load a SECOND
    argument register. }
  X86 := GenAsm(Src, TargetX86_64);
  I := Pos('TFoo..Unqualified:', X86);
  AssertTrue('x86-64: Unqualified emitted', I >= 0);
  J := PosEx('callq TFoo..Echo', X86, I);
  AssertTrue('x86-64: Echo called', J > I);
  Body := Copy(X86, I, J - I);
  AssertTrue('x86-64: no second argument (rsi) before the call: ' + Body,
    Pos('%rsi', Body) < 0);
  Arm := GenAsm(Src, TargetArm64);
  I := Pos('TFoo..Unqualified:', Arm);
  AssertTrue('arm64: Unqualified emitted', I >= 0);
  J := PosEx('bl TFoo..Echo', Arm, I);
  if J < 0 then
    J := PosEx('bl _TFoo..Echo', Arm, I);
  AssertTrue('arm64: Echo called', J > I);
  Body := Copy(Arm, I, J - I);
  AssertTrue('arm64: no second argument (x1) before the call: ' + Body,
    Pos('x1,', Body) < 0);
end;

procedure TStaticMembersSemTests.TestSem_BareInstanceCall_InStaticMethod_Rejected;
begin
  AnalyseExpectErrorMsg('''
    program P;
    type
      TFoo = class
      public
        function Inst(): Int;
        static function S(): Int;
      end;
    function TFoo.Inst(): Int; begin Result := 1; end;
    static function TFoo.S(): Int;
    begin
      Result := Inst();
    end;
    begin
    end.
    ''', 'static method');
end;

procedure TStaticMembersSemTests.TestCodegen_StaticFloatPropRead_X86Compiles;
var
  Code: string;
begin
  Code := GenAsm('''
    program P;
    type
      THost = class
      public
        procedure Dummy;
        static function GetSD: Float64;
        static property SD: Float64 read GetSD;
      end;
    procedure THost.Dummy; begin end;
    static function THost.GetSD: Float64; begin Result := 2.5; end;
    var D: Float64;
    begin
      D := THost.SD;
      WriteLn(THost.SD:0:1);
    end.
    ''', TargetX86_64);
  AssertTrue('the static getter is called', Pos('callq THost..GetSD', Code) >= 0);
end;

procedure TStaticMembersSemTests.TestArc_StaticPropGetterRead_Owned;
var
  P: TProgram;
  WL: TProcCall;
  FA: TFieldAccessExpr;
begin
  P := AnalyseSrc('''
    program P;
    type
      TBox = class
        N: Int;
      end;
      THost = class
      public
        procedure Dummy;
        static function GetSO: TBox;
        static property SO: TBox read GetSO;
      end;
    procedure THost.Dummy; begin end;
    static function THost.GetSO: TBox; begin Result := nil; end;
    begin
      WriteLn(THost.SO.N);
    end.
    ''');
  try
    WL := TProcCall(P.Block.Stmts.Items[0]);
    FA := TFieldAccessExpr(TASTExpr(WL.Args.Items[0]));
    while (FA.Base is TFieldAccessExpr) do
      FA := TFieldAccessExpr(FA.Base);
    AssertTrue('THost.SO is a static getter read', FA.IsStaticPropGet);
    AssertTrue('the getter''s +1 is owned', ArcExprOwnsRef(FA));
  finally
    P.Free();
  end;
end;

procedure TStaticMembersSemTests.TestSem_StaticProp_WriteThroughTypeName_SetterCall;
var
  P: TProgram;
  FA: TFieldAssignment;
begin
  P := AnalyseSrc(SrcStaticHost + '''
    begin
      THost.SD := 2.5;
      THost.Ix[3] := 4;
      THost.FI := 5;
    end.
    ''');
  try
    FA := TFieldAssignment(P.Block.Stmts.Items[0]);
    AssertTrue('THost.SD := V lowers to a setter call', FA.SetterCall is TMethodCallStmt);
    AssertTrue('a static one', TMethodCallStmt(FA.SetterCall).IsStaticCall);
    FA := TFieldAssignment(P.Block.Stmts.Items[1]);
    AssertEquals('THost.Ix[I] := V passes index and value', 2,
      TMethodCallStmt(FA.SetterCall).Args.Count);
    FA := TFieldAssignment(P.Block.Stmts.Items[2]);
    AssertTrue('a static-var-backed one stores to the static var',
      FA.IsClassVarWrite);
  finally
    P.Free();
  end;
end;

procedure TStaticMembersSemTests.TestSem_StaticProp_WriteThroughInstance_StaticSetterCall;
var
  P: TProgram;
  FA: TFieldAssignment;
begin
  P := AnalyseSrc(SrcStaticHost + '''
    var H: THost;
    begin
      H := THost.Create();
      H.SD := 2.5;
      H.FI := 5;
    end.
    ''');
  try
    FA := TFieldAssignment(P.Block.Stmts.Items[1]);
    AssertTrue('H.SD := V is the static setter call',
      (FA.SetterCall is TMethodCallStmt) and
      TMethodCallStmt(FA.SetterCall).IsStaticCall);
    FA := TFieldAssignment(P.Block.Stmts.Items[2]);
    AssertTrue('H.FI := V stores to the static var', FA.IsClassVarWrite);
  finally
    P.Free();
  end;
end;

procedure TStaticMembersSemTests.TestSem_StaticProp_BareInStaticMethod_Resolves;
var
  P: TProgram;
begin
  { THost.Bump writes and reads FI, SD and Ix bare inside a STATIC method:
    it was "Undeclared variable" / "Undeclared identifier" }
  P := AnalyseSrc(SrcStaticHost + '''
    begin
      THost.Bump();
    end.
    ''');
  P.Free();
end;

procedure TStaticMembersSemTests.TestSem_StaticProp_StaticVarBacked_IsFieldAccessor;
var
  P: TProgram;
  RT: TRecordTypeDesc;
  PI: TPropertyInfo;
begin
  P := AnalyseSrc(SrcStaticHost + 'begin end.');
  try
    RT := TRecordTypeDesc(P.SymbolTable.FindType('THost'));
    PI := RT.FindProperty('FI');
    AssertEquals('read accessor is the static var', 'FFI', PI.ReadField);
    AssertEquals('write accessor is the static var', 'FFI', PI.WriteField);
    AssertEquals('not a method', '', PI.ReadMethod);
  finally
    P.Free();
  end;
end;

procedure TStaticMembersSemTests.TestSem_StaticVar_EmitNameRegistered;
var
  P: TProgram;
begin
  P := AnalyseSrc('''
    program P;
    type
      TC = class
      public
        procedure Dummy;
      public static var
        SV: Int;
      end;
    procedure TC.Dummy; begin end;
    begin end.
    ''');
  try
    AssertTrue('TC..SV is a static var label', P.SymbolTable.IsClassVarEmit('TC..SV'));
    AssertTrue('an unknown name is not', not P.SymbolTable.IsClassVarEmit('TC_NO'));
  finally
    P.Free();
  end;
end;

procedure TStaticMembersSemTests.TestSem_StaticVar_ElementReadWrite;
const
  Src =
    '''
        program P;
        type
          TC = class
            static var V: array of Int;
            static var S: array[0..2] of Int;
          end;
        var X: Int;
        begin
          TC.V[1] := 5;
          TC.S[2] := TC.V[1];
          X := TC.V[1] + TC.S[2];
        end.
        ''';
  SrcBad =
    '''
        program P;
        type
          TC = class
            static var V: array of Int;
          end;
        begin
          TC.V[1] := 'a';
        end.
        ''';
var Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);
  Prog.Free();
  AnalyseExpectErrorMsg(SrcBad, 'element');
end;

procedure TStaticMembersSemTests.TestSemantic_ProcStaticVar_QualifiedCall_LowersToIndirectCall;
var
  Prog: TProgram;
  Call: TProcCall;
  IC: TIndirectFuncCallExpr;
begin
  Prog := Analyse('''
    program P;
    type
      TH = class
      public
        static var P: reference to function(N: Int): Int;
      end;
    begin
      WriteLn(TH.P(3))
    end.
    ''');
  try
    Call := TProcCall(Prog.Block.Stmts.Items[0]);
    { the argument slot holds the lowered call in place of the method call }
    AssertTrue('lowered to an indirect call',
      TObject(Call.Args.Items[0]) is TIndirectFuncCallExpr);
    IC := TIndirectFuncCallExpr(Call.Args.Items[0]);
    AssertEquals('one argument moved', 1, IC.Args.Count);
    AssertTrue('through the static var',
      (IC.CalleeExpr is TFieldAccessExpr) and
      TFieldAccessExpr(IC.CalleeExpr).IsClassVarRead);
  finally
    Prog.Free();
  end;
end;

procedure TStaticMembersSemTests.TestSem_StaticFunction_NoParens_AsksForThem;
const
  Decls = '''
    program P;
    type
      TB = class
        Name: string;
      end;
      TUtils = class
        static function GetPath(): string;
        static function GetBackend(): TB;
      end;
    static function TUtils.GetPath(): string; begin Result := 'x' end;
    static function TUtils.GetBackend(): TB; begin Result := TB.Create() end;
    var S: string;
    ''';
begin
  AnalyseExpectErrorMsg(Decls + 'begin S := TUtils.GetPath; end.',
    'Bare reference to ''GetPath'' requires () for a call');
  AnalyseExpectErrorMsg(Decls + 'begin S := TUtils.GetBackend.Name; end.',
    'Bare reference to ''GetBackend'' requires () for a call');
end;

initialization
  RegisterTest(TStaticMembersParseTests);
  RegisterTest(TStaticMembersSemTests);

end.
