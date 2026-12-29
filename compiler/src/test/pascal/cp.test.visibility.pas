{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.visibility;

{ Tests for member visibility ENFORCEMENT — private / protected / strict.
  Feature 2 of the static/visibility work.  Before this, Blaise parsed the
  visibility keywords but enforced none of them (private was effectively a
  comment) and had no `strict` keyword.

  Coverage:
    * PARSER (TVisibilityParseTests) — the visibility section keywords, the
      `strict` soft keyword before private/protected, and the rejection of
      `strict public` / `strict published` / bare `strict`.  Asserts the
      Visibility flag lands on the field/method/property AST nodes.
    * SEMANTIC (TVisibilitySemTests) — qualified member access is rejected when
      out of scope and accepted when in scope, for fields, methods, and
      properties, across private / protected / strict-private / strict-protected.

  Cross-unit private/protected enforcement (the .bif round-trip) is exercised by
  the self-hosting warm-cache fixpoint and the standalone cross-unit compile
  checks; the in-process harness here covers the within-translation-unit rules
  (different type in the same program = "same unit", so private is visible but
  strict private is not). }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSemantic, uSymbolTable;

type
  TVisibilityParseTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function ClassOf(AProg: TProgram; AIndex: Int): TClassTypeDef;
    procedure ParseExpectErrorMsg(const ASrc, AExpectedSubstr: string);
  published
    procedure TestParse_PrivateField_SetsMvPrivate;
    procedure TestParse_ProtectedField_SetsMvProtected;
    procedure TestParse_PublishedField_SetsMvPublished;
    procedure TestParse_DefaultIsPublic;
    procedure TestParse_StrictPrivateField_SetsMvStrictPrivate;
    procedure TestParse_StrictProtectedField_SetsMvStrictProtected;
    procedure TestParse_StrictComposesWithStatic;
    procedure TestParse_StrictPublic_Rejected;
    procedure TestParse_BareStrict_Rejected;
    procedure TestParse_StrictAsOrdinaryIdentOutsideClass;
  end;

  TVisibilitySemTests = class(TTestCase)
  private
    procedure AnalyseExpectOK(const ASrc: string);
    procedure AnalyseExpectReject(const ASrc, AExpectedSubstr: string);
  published
    { private — unit-scoped }
    procedure TestSem_PrivateField_SameUnitOtherProc_OK;
    procedure TestSem_PrivateField_OwnMethod_OK;
    procedure TestSem_PrivateMethod_SameUnitOtherType_OK;

    { strict private — type-scoped }
    { a nested type obeys its visibility section, as a field does
      (ADR-0132); a strict private or strict protected one was reachable
      from anywhere in the unit (BUG-20261225-nested-type-visibility) }
    procedure TestSem_StrictPrivateNestedType_Outside_Rejected;
    procedure TestSem_StrictPrivateNestedType_OwnBodyAndMethod_OK;
    procedure TestSem_StrictProtectedNestedType_Descendant_OK;
    procedure TestSem_PrivateNestedType_SameUnit_OK;
    { a nested alias does not open what it names, a descendant's nested
      types reach what it inherits, and a hidden constant is no bound }
    procedure TestSem_NestedAliasOfHiddenType_Rejected;
    procedure TestSem_ProtectedNestedType_DescendantsNestedTypes_OK;
    procedure TestSem_StrictPrivateConst_AsBound_Rejected;
    procedure TestSem_StrictPrivateField_CrossType_Rejected;
    procedure TestSem_StrictPrivateField_OwnMethod_OK;
    procedure TestSem_StrictPrivateMethod_CrossType_Rejected;
    { BUG-20261223-expr-receiver-visibility: a receiver that is an
      expression (a field, a chain, a call result) was not checked }
    procedure TestSem_StrictPrivateField_FieldReceiverRead_Rejected;
    procedure TestSem_PublicPropOverStrictPrivateField_FieldReceiver_OK;
    procedure TestSem_StrictPrivateField_FieldReceiverWrite_Rejected;
    procedure TestSem_StrictPrivateProp_FieldReceiverRead_Rejected;
    procedure TestSem_StrictPrivateField_ChainReceiverWrite_Rejected;
    procedure TestSem_StrictPrivateField_CallResultReceiverRead_Rejected;
    procedure TestSem_StrictPrivateMethod_FieldReceiver_Rejected;
    procedure TestSem_StrictPrivateMethod_SelfFieldReceiver_Rejected;
    procedure TestSem_StrictPrivateMethod_ChainReceiver_Rejected;
    procedure TestSem_StrictPrivateMethod_CallResultReceiver_Rejected;
    procedure TestSem_StrictPrivateMethod_FieldReceiverExpr_Rejected;
    procedure TestSem_StrictPrivateMethod_ChainReceiverExpr_Rejected;
    procedure TestSem_StrictPrivateMethod_CallResultReceiverExpr_Rejected;

    { protected — descendant types (and, being unit-scoped, same-unit code) }
    procedure TestSem_ProtectedField_Descendant_OK;
    procedure TestSem_ProtectedField_SameUnitUnrelated_OK;

    { strict protected — declaring type + descendants }
    procedure TestSem_StrictProtectedField_Descendant_OK;
    procedure TestSem_StrictProtectedField_NonDescendant_Rejected;

    { public / published — visible everywhere }
    procedure TestSem_PublicField_CrossType_OK;

    { strict composes with static }
    procedure TestSem_StrictPrivateStaticVar_OwnMethod_OK;
    procedure TestSem_StrictPrivateStaticVar_CrossType_Rejected;
    { bare (unqualified) in another type, and qualified outside any }
    procedure TestSem_StrictPrivateStaticVar_BareFromOtherType_Rejected;
    procedure TestSem_StrictPrivateStaticVar_FromProgramBody_Rejected;
    procedure TestSem_PrivateStaticVar_FromUnitInit_OK;
    procedure TestSem_PublicStaticVar_QualifiedRead_CrossType_OK;

    { property visibility }
    procedure TestSem_PrivateProperty_CrossType_OK;
    procedure TestSem_StrictPrivateProperty_CrossType_Rejected;

    { CONST member visibility — Stage 0 of GH #175.
      Const was the one member kind the original visibility-enforcement pass
      never covered (its rationale entry enumerates "instance and static
      fields, methods, and properties").  A class const was registered into
      the FLAT GLOBAL table under BOTH its bare and qualified names with no
      MemberVisibleTo check, and a record const was never registered at all. }
    procedure TestSem_StrictPrivateConst_CrossType_Rejected;
    procedure TestSem_StrictPrivateConst_OwnMethod_OK;
    procedure TestSem_PublicConst_QualifiedCrossType_OK;
    { The bare member name must NOT leak into global scope. }
    procedure TestSem_ClassConst_BareFromProgramBody_Rejected;
    procedure TestSem_ClassConst_BareFromOtherType_Rejected;
    { REGRESSION GUARD: the legitimate unqualified use.  A const IS reachable
      bare from inside its own declaring type's methods — do not "fix" the
      leak by simply dropping the bare registration. }
    procedure TestSem_ClassConst_BareFromOwnMethod_OK;
    { Inherited consts follow the field precedent: reachable from a
      descendant's own methods, bare and qualified. }
    procedure TestSem_ProtectedConst_BareFromDescendantMethod_OK;
    procedure TestSem_StrictPrivateConst_FromDescendant_Rejected;
    { RECORD consts must resolve at all — they never did. }
    procedure TestSem_RecordConst_QualifiedRead_OK;
    procedure TestSem_RecordConst_BareFromOwnMethod_OK;
    procedure TestSem_RecordConst_BareFromProgramBody_Rejected;
    procedure TestSem_StrictPrivateRecordConst_CrossType_Rejected;
  end;

implementation

{ ================================================================== }
{  Parser tests                                                       }
{ ================================================================== }

function TVisibilityParseTests.ParseSrc(const ASrc: string): TProgram;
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

function TVisibilityParseTests.ClassOf(AProg: TProgram; AIndex: Int): TClassTypeDef;
var TD: TTypeDecl;
begin
  TD := TTypeDecl(AProg.Block.TypeDecls.Items[AIndex]);
  Result := TD.Def as TClassTypeDef;
end;

procedure TVisibilityParseTests.ParseExpectErrorMsg(const ASrc, AExpectedSubstr: string);
var Prog: TProgram;
begin
  try
    Prog := ParseSrc(ASrc);
    Prog.Free();
    Fail('Expected EParseError');
  except
    on E: EParseError do
      AssertTrue('error contains "' + AExpectedSubstr + '" (got: ' + E.Message + ')',
        Pos(AExpectedSubstr, E.Message) >= 0);
  end;
end;

procedure TVisibilityParseTests.TestParse_PrivateField_SetsMvPrivate;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          private
            FX: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; CD: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    CD := ClassOf(Prog, 0);
    AssertTrue('field is mvPrivate',
      TFieldDecl(CD.Fields.Items[0]).Visibility = mvPrivate);
  finally
    Prog.Free();
  end;
end;

procedure TVisibilityParseTests.TestParse_ProtectedField_SetsMvProtected;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          protected
            FX: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; CD: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    CD := ClassOf(Prog, 0);
    AssertTrue('field is mvProtected',
      TFieldDecl(CD.Fields.Items[0]).Visibility = mvProtected);
  finally
    Prog.Free();
  end;
end;

procedure TVisibilityParseTests.TestParse_PublishedField_SetsMvPublished;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          published
            FX: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; CD: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    CD := ClassOf(Prog, 0);
    AssertTrue('field is mvPublished',
      TFieldDecl(CD.Fields.Items[0]).Visibility = mvPublished);
  finally
    Prog.Free();
  end;
end;

procedure TVisibilityParseTests.TestParse_DefaultIsPublic;
const
  Src =
    '''
        program P;
        type
          TFoo = class
            FX: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; CD: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    CD := ClassOf(Prog, 0);
    AssertTrue('default field is mvPublic',
      TFieldDecl(CD.Fields.Items[0]).Visibility = mvPublic);
  finally
    Prog.Free();
  end;
end;

procedure TVisibilityParseTests.TestParse_StrictPrivateField_SetsMvStrictPrivate;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          strict private
            FX: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; CD: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    CD := ClassOf(Prog, 0);
    AssertTrue('field is mvStrictPrivate',
      TFieldDecl(CD.Fields.Items[0]).Visibility = mvStrictPrivate);
  finally
    Prog.Free();
  end;
end;

procedure TVisibilityParseTests.TestParse_StrictProtectedField_SetsMvStrictProtected;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          strict protected
            FX: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; CD: TClassTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    CD := ClassOf(Prog, 0);
    AssertTrue('field is mvStrictProtected',
      TFieldDecl(CD.Fields.Items[0]).Visibility = mvStrictProtected);
  finally
    Prog.Free();
  end;
end;

procedure TVisibilityParseTests.TestParse_StrictComposesWithStatic;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          strict private static var
            FInst: Int;
          end;
        begin end.
        ''';
var Prog: TProgram; CD: TClassTypeDef; F: TFieldDecl;
begin
  Prog := ParseSrc(Src);
  try
    CD := ClassOf(Prog, 0);
    F := TFieldDecl(CD.Fields.Items[0]);
    AssertTrue('strict private', F.Visibility = mvStrictPrivate);
    AssertTrue('also static (class var)', F.IsClassVar);
  finally
    Prog.Free();
  end;
end;

procedure TVisibilityParseTests.TestParse_StrictPublic_Rejected;
const
  Src =
    '''
        program P;
        type
          TFoo = class
          strict public
            FX: Int;
          end;
        begin end.
        ''';
begin
  ParseExpectErrorMsg(Src, 'strict');
end;

procedure TVisibilityParseTests.TestParse_BareStrict_Rejected;
const
  { `strict` not followed by private/protected — followed by `end` here.  The
    parser must not silently swallow it; a bare `strict` in a member section is
    treated as an ordinary field-start identifier, so this parses `strict` as a
    field name and then errors on the missing ':'.  Either way it must NOT parse
    as a valid empty class. }
  Src =
    '''
        program P;
        type
          TFoo = class
          strict public
          end;
        begin end.
        ''';
begin
  ParseExpectErrorMsg(Src, 'strict');
end;

procedure TVisibilityParseTests.TestParse_StrictAsOrdinaryIdentOutsideClass;
const
  { `strict` is a SOFT keyword — outside a class/record body it must remain a
    usable identifier (here a local variable name). }
  Src =
    '''
        program P;
        var
          strict: Int;
        begin
          strict := 1;
        end.
        ''';
var Prog: TProgram;
begin
  Prog := ParseSrc(Src);
  AssertTrue('strict usable as ordinary identifier outside a class', Prog <> nil);
  Prog.Free();
end;

{ ================================================================== }
{  Semantic enforcement tests                                         }
{ ================================================================== }

procedure TVisibilitySemTests.AnalyseExpectOK(const ASrc: string);
var L: TLexer; P: TParser; A: TSemanticAnalyser; Prog: TProgram;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Prog := P.Parse();
  finally
    P.Free(); L.Free();
  end;
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Prog);
  finally
    A.Free();
  end;
  Prog.Free();
end;

procedure TVisibilitySemTests.AnalyseExpectReject(const ASrc, AExpectedSubstr: string);
var L: TLexer; P: TParser; A: TSemanticAnalyser; Prog: TProgram;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Prog := P.Parse();
  finally
    P.Free(); L.Free();
  end;
  A := TSemanticAnalyser.Create();
  try
    try
      A.Analyse(Prog);
      Fail('Expected ESemanticError for out-of-scope access');
    except
      on E: ESemanticError do
        AssertTrue('error contains "' + AExpectedSubstr + '" (got: ' + E.Message + ')',
          Pos(AExpectedSubstr, E.Message) >= 0);
    end;
  finally
    A.Free();
    Prog.Free();
  end;
end;

procedure TVisibilitySemTests.TestSem_PrivateField_SameUnitOtherProc_OK;
const
  Src =
    '''
        program P;
        type
          TB = class
          private
            FSecret: Int;
          end;
        procedure Touch(b: TB);
        begin
          b.FSecret := 1;
        end;
        var b: TB;
        begin
          b := TB.Create();
          Touch(b);
        end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_PrivateField_OwnMethod_OK;
const
  Src =
    '''
        program P;
        type
          TB = class
          private
            FSecret: Int;
          public
            procedure Bump;
          end;
        procedure TB.Bump;
        begin
          Self.FSecret := Self.FSecret + 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_PrivateMethod_SameUnitOtherType_OK;
const
  Src =
    '''
        program P;
        type
          TM = class
          private
            procedure Hidden;
          end;
          TUser = class
          public
            procedure Use(m: TM);
          end;
        procedure TM.Hidden; begin end;
        procedure TUser.Use(m: TM);
        begin
          m.Hidden();
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

const
  NestedTypesDecl =
    '''
    program P;
    type
      TOwn = class
      strict private
        type
          TS = record A: Int; end;
      strict protected
        type
          TP = 1..9;
      private
        type
          TV = record B: Int; end;
      public
        F: TOwn.TS;
        G: TS;
        procedure Run();
      end;
      TKid = class(TOwn)
        procedure Go();
      end;

    ''';

procedure TVisibilitySemTests.TestSem_StrictPrivateNestedType_Outside_Rejected;
const
  Bad: array[0..6] of string = (
    'procedure TKid.Go(); begin end; var V: TOwn.TS; begin end.',
    'procedure TKid.Go(); begin end; function F(): TOwn.TS; begin end; begin end.',
    'procedure TKid.Go(); begin end; type PS = ^TOwn.TS; var Q: PS; begin end.',
    'procedure TKid.Go(); begin end; var V: TOwn.TP; begin end.',
    'procedure TKid.Go(); begin end; procedure Q(A: TOwn.TS); begin end; begin end.',
    'procedure TKid.Go(); begin end; var I: Int; begin I := SizeOf(TOwn.TS) end.',
    'procedure TKid.Go(); var V: TOwn.TS; begin end; begin end.');
  Impls =
    '''
    procedure TOwn.Run(); begin end;

    ''';
var
  I: Int;
begin
  for I := 0 to High(Bad) do
    AnalyseExpectReject(NestedTypesDecl + Impls + Bad[I], 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateNestedType_OwnBodyAndMethod_OK;
begin
  AnalyseExpectOK(NestedTypesDecl +
    '''
    procedure TOwn.Run();
    var
      V: TOwn.TS;
      W: TS;
    begin
      V.A := 1;
      W := V
    end;
    procedure TKid.Go(); begin end;
    begin
    end.
    ''');
end;

procedure TVisibilitySemTests.TestSem_StrictProtectedNestedType_Descendant_OK;
begin
  AnalyseExpectOK(NestedTypesDecl +
    '''
    procedure TOwn.Run(); begin end;
    procedure TKid.Go();
    var
      V: TOwn.TP;
      W: TP;
    begin
      V := 3;
      W := V
    end;
    begin
    end.
    ''');
end;

procedure TVisibilitySemTests.TestSem_NestedAliasOfHiddenType_Rejected;
begin
  AnalyseExpectReject('program P; type TS = class strict private ' +
    'type TN = 1..2; end; TD = class public type X = TS.TN; end; begin end.',
    '''TS.TN'' is not accessible from here');
end;

procedure TVisibilitySemTests.TestSem_ProtectedNestedType_DescendantsNestedTypes_OK;
begin
  AnalyseExpectOK('program P; type TS = class strict protected ' +
    'type TQ = record A: Int; end; end; ' +
    'TD = class(TS) public type TA = array[0..1] of TS.TQ; ' +
    'type TR = record F: TQ; end; end; begin end.');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateConst_AsBound_Rejected;
begin
  AnalyseExpectReject('program P; type TA = class strict private ' +
    'const N = 4; end; TB = array[0..TA.N] of Int; begin end.',
    '''TA.N'' is not accessible from here');
  AnalyseExpectReject('program P; type TA = class strict private ' +
    'const N = 4; end; var V: array[0..TA.N] of Int; begin end.',
    '''TA.N'' is not accessible from here');
end;

procedure TVisibilitySemTests.TestSem_PrivateNestedType_SameUnit_OK;
begin
  AnalyseExpectOK(NestedTypesDecl +
    '''
    procedure TOwn.Run(); begin end;
    procedure TKid.Go(); begin end;
    var
      V: TOwn.TV;
    begin
      V.B := 1
    end.
    ''');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateField_CrossType_Rejected;
const
  Src =
    '''
        program P;
        type
          TC = class
          strict private
            FX: Int;
          end;
          TD = class
          public
            procedure Poke(c: TC);
          end;
        procedure TD.Poke(c: TC);
        begin
          c.FX := 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateField_OwnMethod_OK;
const
  Src =
    '''
        program P;
        type
          TC = class
          strict private
            FX: Int;
          public
            procedure Bump;
          end;
        procedure TC.Bump;
        begin
          Self.FX := Self.FX + 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateProp_FieldReceiverRead_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          private
            FV: Int;
          strict private
            property Secret: Int read FV;
          end;
          TUser = class
          private
            FM: TM;
          public
            procedure Use;
          end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          X := FM.Secret;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateField_FieldReceiverWrite_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            FSecret: Int;
          end;
          TUser = class
          private
            FM: TM;
          public
            procedure Use;
          end;
        procedure TUser.Use;
        begin
          FM.FSecret := 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_PublicPropOverStrictPrivateField_FieldReceiver_OK;
const
  Src =
    '''
        program P;
        type
          TInner = class
          public
            procedure Run;
            function Value(): Int;
          end;
          TM = class
          strict private
            FInner: TInner;
          public
            property Inner: TInner read FInner;
          end;
          TUser = class
          private
            FM: TM;
          public
            procedure Take(A: Int); overload;
            procedure Take(A: TInner); overload;
            function Give(A: Int; B: TInner): Int;
            function Pick(A: Int; var B: Int): Boolean;
            procedure Use;
          end;
        procedure TUser.Take(A: Int); begin end;
        procedure TUser.Take(A: TInner); begin end;
        function TUser.Give(A: Int; B: TInner): Int; begin Result := A; end;
        function TUser.Pick(A: Int; var B: Int): Boolean;
        begin B := A; Result := True; end;
        procedure TInner.Run; begin end;
        function TInner.Value(): Int; begin Result := 1; end;
        procedure TUser.Use;
        var
          X: Int;
          I: TInner;
          Found: Boolean;
        begin
          FM.Inner.Run();
          X := FM.Inner.Value();
          I := FM.Inner;
          { As arguments, analysed again by overload resolution }
          Take(FM.Inner.Value());
          Take(FM.Inner);
          X := Give(FM.Inner.Value(), FM.Inner);
          { A function call with a var argument, in an assignment }
          Found := Self.Pick(FM.Inner.Value(), X);
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateField_FieldReceiverRead_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            FSecret: Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          X := FM.FSecret;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateField_ChainReceiverWrite_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            FSecret: Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          FH.M.FSecret := 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateField_CallResultReceiverRead_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            FSecret: Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          X := GetM().FSecret;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateMethod_FieldReceiver_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            procedure Hidden;
            function Value(): Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        procedure TM.Hidden; begin end;
        function TM.Value(): Int; begin Result := 1; end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          FM.Hidden();
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateMethod_SelfFieldReceiver_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            procedure Hidden;
            function Value(): Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        procedure TM.Hidden; begin end;
        function TM.Value(): Int; begin Result := 1; end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          Self.FM.Hidden();
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateMethod_ChainReceiver_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            procedure Hidden;
            function Value(): Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        procedure TM.Hidden; begin end;
        function TM.Value(): Int; begin Result := 1; end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          FH.M.Hidden();
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateMethod_CallResultReceiver_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            procedure Hidden;
            function Value(): Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        procedure TM.Hidden; begin end;
        function TM.Value(): Int; begin Result := 1; end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          GetM().Hidden();
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateMethod_FieldReceiverExpr_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            procedure Hidden;
            function Value(): Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        procedure TM.Hidden; begin end;
        function TM.Value(): Int; begin Result := 1; end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          X := FM.Value();
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateMethod_ChainReceiverExpr_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            procedure Hidden;
            function Value(): Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        procedure TM.Hidden; begin end;
        function TM.Value(): Int; begin Result := 1; end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          X := FH.M.Value();
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateMethod_CallResultReceiverExpr_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            procedure Hidden;
            function Value(): Int;
          end;
          THolder = class
          public
            M: TM;
          end;
          TUser = class
          private
            FM: TM;
            FH: THolder;
          public
            function GetM(): TM;
            procedure Use;
          end;
        procedure TM.Hidden; begin end;
        function TM.Value(): Int; begin Result := 1; end;
        function TUser.GetM(): TM; begin Result := FM; end;
        procedure TUser.Use;
        var
          X: Int;
        begin
          X := GetM().Value();
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateMethod_CrossType_Rejected;
const
  Src =
    '''
        program P;
        type
          TM = class
          strict private
            procedure Hidden;
          end;
          TUser = class
          public
            procedure Use(m: TM);
          end;
        procedure TM.Hidden; begin end;
        procedure TUser.Use(m: TM);
        begin
          m.Hidden();
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_ProtectedField_Descendant_OK;
const
  Src =
    '''
        program P;
        type
          TBase = class
          protected
            FProt: Int;
          end;
          TDeriv = class(TBase)
          public
            procedure Use;
          end;
        procedure TDeriv.Use;
        begin
          Self.FProt := 9;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_ProtectedField_SameUnitUnrelated_OK;
const
  { protected is private (unit-scoped) PLUS descendants — so an UNRELATED type
    in the SAME unit can still reach it.  The cross-unit unrelated REJECT case
    requires a separate compilation unit and is covered by the standalone
    cross-unit compile checks + the warm-cache fixpoint. }
  Src =
    '''
        program P;
        type
          TBase = class
          protected
            FProt: Int;
          end;
          TOther = class
          public
            procedure Poke(b: TBase);
          end;
        procedure TOther.Poke(b: TBase);
        begin
          b.FProt := 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_StrictProtectedField_Descendant_OK;
const
  Src =
    '''
        program P;
        type
          TE = class
          strict protected
            FY: Int;
          end;
          TSub = class(TE)
          public
            procedure Use;
          end;
        procedure TSub.Use;
        begin
          Self.FY := 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_StrictProtectedField_NonDescendant_Rejected;
const
  Src =
    '''
        program P;
        type
          TE = class
          strict protected
            FY: Int;
          end;
          TOther = class
          public
            procedure Poke(e: TE);
          end;
        procedure TOther.Poke(e: TE);
        begin
          e.FY := 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_PublicField_CrossType_OK;
const
  Src =
    '''
        program P;
        type
          TF = class
          public
            FOpen: Int;
          end;
          TUser = class
          public
            procedure Poke(f: TF);
          end;
        procedure TUser.Poke(f: TF);
        begin
          f.FOpen := 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateStaticVar_OwnMethod_OK;
const
  Src =
    '''
        program P;
        type
          TS = class
          strict private static var
            FInst: Int;
          public
            static procedure Init;
          end;
        static procedure TS.Init;
        begin
          FInst := 0;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateStaticVar_CrossType_Rejected;
const
  Src =
    '''
        program P;
        type
          TS = class
          strict private static var
            FInst: Int;
          end;
          TOther = class
          public
            procedure Poke;
          end;
        procedure TOther.Poke;
        begin
          TS.FInst := 1;
        end;
        begin end.
        ''';
begin
  { A strict-private static var is reachable only from TS's own methods; a
    qualified TS.FInst from another type must be rejected. }
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateStaticVar_BareFromOtherType_Rejected;
const
  { the bare name is in scope in TS's own methods only }
  Src =
    '''
        program P;
        type
          TS = class
          strict private static var
            FInst: Int;
          end;
          TOther = class
          public
            procedure Poke;
          end;
        procedure TOther.Poke;
        begin
          FInst := 1;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'Undeclared variable ''FInst''');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateStaticVar_FromProgramBody_Rejected;
const
  { The program body is not a method of TS, so a strict-private static var is
    out of reach (mirrors the unit initialization-section rule). }
  Src =
    '''
        program P;
        type
          TS = class
          strict private static var
            FInst: Int;
          end;
        begin
          TS.FInst := 1;
        end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_PrivateStaticVar_FromUnitInit_OK;
const
  { A NON-strict private static var is unit-scoped, so the program body (same
    scope as a unit's initialization section) may write it. }
  Src =
    '''
        program P;
        type
          TS = class
          private static var
            FInst: Int;
          end;
        begin
          TS.FInst := 7;
        end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_PublicStaticVar_QualifiedRead_CrossType_OK;
const
  { A public static var is readable through the qualified form from anywhere. }
  Src =
    '''
        program P;
        type
          TS = class
          public static var
            GVal: Int;
          end;
          TUser = class
          public
            function R: Int;
          end;
        function TUser.R: Int;
        begin
          Result := TS.GVal;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_PrivateProperty_CrossType_OK;
const
  { private (unit-scoped) — another type in the SAME program can read it. }
  Src =
    '''
        program P;
        type
          TG = class
          private
            FVal: Int;
          private
            property Val: Int read FVal write FVal;
          end;
          TUser = class
          public
            function Read(g: TG): Int;
          end;
        function TUser.Read(g: TG): Int;
        begin
          Result := g.Val;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateProperty_CrossType_Rejected;
const
  Src =
    '''
        program P;
        type
          TG = class
          strict private
            FVal: Int;
            property Val: Int read FVal write FVal;
          end;
          TUser = class
          public
            function Read(g: TG): Int;
          end;
        function TUser.Read(g: TG): Int;
        begin
          Result := g.Val;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

{ ================================================================== }
{  Const member visibility — Stage 0 of GH #175                       }
{ ================================================================== }

procedure TVisibilitySemTests.TestSem_StrictPrivateConst_CrossType_Rejected;
const
  Src =
    '''
        program Test;
        type
          TOwner = class
          strict private
            const Secret = 42;
          end;
          TOther = class
          public
            function Peek: Int;
          end;
        function TOther.Peek: Int;
        begin
          Result := TOwner.Secret;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateConst_OwnMethod_OK;
const
  Src =
    '''
        program Test;
        type
          TOwner = class
          strict private
            const Secret = 42;
          public
            function Reveal: Int;
          end;
        function TOwner.Reveal: Int;
        begin
          Result := TOwner.Secret;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_PublicConst_QualifiedCrossType_OK;
const
  Src =
    '''
        program Test;
        type
          TOwner = class
          public
            const Limit = 99;
          end;
        var x: Int;
        begin
          x := TOwner.Limit
        end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_ClassConst_BareFromProgramBody_Rejected;
const
  Src =
    '''
        program Test;
        type
          TOwner = class
          public
            const Limit = 99;
          end;
        var x: Int;
        begin
          x := Limit
        end.
        ''';
begin
  { The bare member name must not be visible at program scope, whatever its
    declared visibility — FPC and Delphi both require the type qualifier. }
  AnalyseExpectReject(Src, 'Limit');
end;

procedure TVisibilitySemTests.TestSem_ClassConst_BareFromOtherType_Rejected;
const
  Src =
    '''
        program Test;
        type
          TOwner = class
          public
            const Limit = 99;
          end;
          TOther = class
          public
            function Peek: Int;
          end;
        function TOther.Peek: Int;
        begin
          Result := Limit;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'Limit');
end;

procedure TVisibilitySemTests.TestSem_ClassConst_BareFromOwnMethod_OK;
const
  Src =
    '''
        program Test;
        type
          TThing = class
          private
            const MaxCount = 10;
          public
            function Limit: Int;
          end;
        function TThing.Limit: Int;
        begin
          Result := MaxCount;
        end;
        begin end.
        ''';
begin
  { REGRESSION GUARD.  This is the one legitimate unqualified use of a const
    member and it appears in real code (cp.test.e2e.classes2.pas).  A Stage 0
    fix that merely deletes the bare global registration passes every
    rejection test above and breaks THIS one. }
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_ProtectedConst_BareFromDescendantMethod_OK;
const
  Src =
    '''
        program Test;
        type
          TBase = class
          protected
            const Answer = 42;
          end;
          TKid = class(TBase)
          public
            function Ask: Int;
          end;
        function TKid.Ask: Int;
        begin
          Result := Answer;
        end;
        begin end.
        ''';
begin
  { Inherited consts must follow the inherited-FIELD precedent: a descendant
    method sees them unqualified.  Fields achieve this by being COPIED into
    the child's own table at registration time; consts must do the same. }
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateConst_FromDescendant_Rejected;
const
  Src =
    '''
        program Test;
        type
          TBase = class
          strict private
            const Answer = 42;
          end;
          TKid = class(TBase)
          public
            function Ask: Int;
          end;
        function TKid.Ask: Int;
        begin
          Result := TBase.Answer;
        end;
        begin end.
        ''';
begin
  { strict private stops at the declaring type — a descendant may not see it. }
  AnalyseExpectReject(Src, 'not accessible');
end;

procedure TVisibilitySemTests.TestSem_RecordConst_QualifiedRead_OK;
const
  Src =
    '''
        program Test;
        type
          TRec = record
          public
            const MaxItems = 42;
          end;
        var x: Int;
        begin
          x := TRec.MaxItems
        end.
        ''';
begin
  { Record consts parse, clone and .bif round-trip today but are NEVER
    registered — AnalyseTypeDecls' const arm is gated on TClassTypeDef.
    Currently fails with the misleading "Cannot call constructor on
    non-class type". }
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_RecordConst_BareFromOwnMethod_OK;
const
  Src =
    '''
        program Test;
        type
          TRec = record
          private
            const MaxItems = 42;
          public
            function Cap: Int;
          end;
        function TRec.Cap: Int;
        begin
          Result := MaxItems;
        end;
        begin end.
        ''';
begin
  AnalyseExpectOK(Src);
end;

procedure TVisibilitySemTests.TestSem_RecordConst_BareFromProgramBody_Rejected;
const
  Src =
    '''
        program Test;
        type
          TRec = record
          public
            const MaxItems = 42;
          end;
        var x: Int;
        begin
          x := MaxItems
        end.
        ''';
begin
  AnalyseExpectReject(Src, 'MaxItems');
end;

procedure TVisibilitySemTests.TestSem_StrictPrivateRecordConst_CrossType_Rejected;
const
  Src =
    '''
        program Test;
        type
          TRec = record
          strict private
            const Secret = 7;
          end;
          TOther = class
          public
            function Peek: Int;
          end;
        function TOther.Peek: Int;
        begin
          Result := TRec.Secret;
        end;
        begin end.
        ''';
begin
  AnalyseExpectReject(Src, 'not accessible');
end;

initialization
  RegisterTest(TVisibilityParseTests);
  RegisterTest(TVisibilitySemTests);
end.
