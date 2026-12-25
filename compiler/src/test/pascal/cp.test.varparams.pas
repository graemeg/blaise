{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.varparams;

{ Tests for var parameters: pass-by-reference semantics across
  lexer, parser, semantic analysis, and code generation. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TVarParamTests = class(TTestCase)
  private
    function  ParseSrc(const ASrc: string): TProgram;
    function  AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
  published
    { a var argument into a record temporary (Bump(MkR().X), MkR().SA[1],
      MkSA()[1]) has no storage: an error, as in FPC (it compiled and the
      write was lost).  An element of the temporary's dynamic-array field is
      shared storage and stays a variable }
    procedure TestSemantic_VarArgIntoRecordTemp_IsError;
    { a var or out argument narrower or wider than its parameter is an
      error: the callee writes the parameter's width, so an Int64 lost its
      high half and a Byte had three bytes beyond it overwritten.  Checked on
      every call path (standalone, method, interface, procedural variable,
      inherited, generic class); an alias of the parameter's type is
      accepted }
    procedure TestSemantic_VarArgWidth_MustMatch;
    { a constant, a literal, a typed constant, a call result or a getter
      read passed to a var or out parameter is an error that names the
      parameter and the reason, at the argument: P(False) for an out
      parameter ended in "arm64: internal error: address of 'False'".
      Checked on every call path (standalone, function in an expression,
      method, interface, procedural variable, inherited, generic class) }
    procedure TestSemantic_NonVariableToVarOrOut_NamesParameter;
    { overload resolution does not choose a candidate whose var or out
      formal meets a value: Ov(5) with Ov(var A: Int) and Ov(A: Float64)
      calls the Float64 one, as in Delphi (the var one was chosen and the
      call refused).  When only such candidates fit, the call reports the
      argument as before. }
    procedure TestSemantic_OverloadSkipsVarForValue;
    { x86-64: a var parameter's slot is a pointer, whatever its type: an
      empty record's was 0 bytes and lay on the saved %rbp, an array's was
      the size of the array }
    procedure TestCodegen_VarParamSlot_IsPointerSized;
    { ------------------------------------------------------------------ }
    { Parser                                                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_VarParam_IsVarParam;
    procedure TestParse_VarParam_MultiInGroup;
    procedure TestParse_VarParam_Mixed_VarAndValue;
    procedure TestParse_VarParam_ValueParam_IsNotVar;

    { ------------------------------------------------------------------ }
    { Semantic                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_VarParam_OK;
    procedure TestSemantic_VarParam_NonVariable_RaisesError;
    procedure TestSemantic_VarParam_TypeMismatch_RaisesError;
    { BUG-011: method-call var args were not lvalue-checked in the semantic
      pass, so a non-lvalue passed to a method's var param slipped through and
      crashed codegen ("var/out argument must be a variable or field").  Now a
      clean semantic error, consistent with standalone-proc calls. }
    procedure TestSemantic_MethodVarParam_NonLValueStmt_RaisesError;
    procedure TestSemantic_MethodVarParam_NonLValueExpr_RaisesError;
    procedure TestSemantic_MethodVarParam_Variable_OK;
    { BUG-011 follow-up: further call paths that also skipped the lvalue
      check — metaclass-var constructor dispatch (statement form), inherited
      calls (statement + expression), a standalone function called in
      expression position, and a generic method instance.  Each must raise a
      semantic error for a non-lvalue actual, and still accept a variable. }
    procedure TestSemantic_MetaclassCtorVarParam_NonLValueStmt_RaisesError;
    procedure TestSemantic_InheritedVarParam_NonLValueStmt_RaisesError;
    procedure TestSemantic_InheritedVarParam_NonLValueExpr_RaisesError;
    procedure TestSemantic_StandaloneFuncVarParam_NonLValueExpr_RaisesError;
    procedure TestSemantic_GenericMethodVarParam_NonLValueExpr_RaisesError;
    procedure TestSemantic_IntfVarParam_NonLValueStmt_RaisesError;
    procedure TestSemantic_IntfVarParam_NonLValueExpr_RaisesError;
    procedure TestSemantic_IntfVarParam_Variable_OK;
    procedure TestSemantic_NewPathsVarParam_Variable_OK;

    { L-value var args beyond simple identifiers: a record-field access
      (R.F) and a pointer-deref-then-field (P^.F) must both be accepted
      where the parameter is var-typed. }
    procedure TestSemantic_VarParam_FieldAccess_OK;
    procedure TestSemantic_VarParam_DerefField_OK;

    { Var-param call where the actual argument is a CLASS field
      (C.Field where C is a class reference, not a record).  The address
      must be computed as (loadl C) + offset, not (&C + offset), because
      the variable holding the class reference stores a pointer to the
      heap object — adding the offset to the variable's address points
      at unrelated memory.  See BUG-001 in bugs.txt. }
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TVarParamTests.ParseSrc(const ASrc: string): TProgram;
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

function TVarParamTests.AnalyseSrc(const ASrc: string): TProgram;
var A: TSemanticAnalyser;
begin
  Result := ParseSrc(ASrc);
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Result);
  finally
    A.Free();
  end;
end;

procedure TVarParamTests.AnalyseExpectError(const ASrc: string);
var P: TProgram;
begin
  try
    P := AnalyseSrc(ASrc);
    P.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do ;
  end;
end;

{ ------------------------------------------------------------------ }
{ Shared source snippets                                               }
{ ------------------------------------------------------------------ }

const
  SrcVarSet =
    '''
        program VarTest;
        procedure SetVal(var X: Int);
        begin
          X := 42
        end;
        var V: Int;
        begin
          V := 0;
          SetVal(V)
        end.
        ''';

  SrcVarSwap =
    '''
        program SwapTest;
        procedure Swap(var A, B: Int);
        var T: Int;
        begin
          T := A;
          A := B;
          B := T
        end;
        var X, Y: Int;
        begin
          X := 1;
          Y := 2;
          Swap(X, Y)
        end.
        ''';

  SrcMixed =
    '''
        program MixedTest;
        procedure P(var A: Int; B: Int);
        begin
          A := B
        end;
        var X: Int;
        begin
          P(X, 5)
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Parser tests                                                         }
{ ------------------------------------------------------------------ }

procedure TVarParamTests.TestParse_VarParam_IsVarParam;
var P: TProgram; MD: TMethodDecl; Par: TMethodParam;
begin
  P := ParseSrc(SrcVarSet);
  try
    MD  := TMethodDecl(P.Block.ProcDecls[0]);  { SetVal }
    Par := TMethodParam(MD.Params[0]);         { var X }
    AssertTrue('X is var param', Par.IsVarParam);
  finally P.Free(); end;
end;

procedure TVarParamTests.TestParse_VarParam_MultiInGroup;
var P: TProgram; MD: TMethodDecl;
begin
  P := ParseSrc(SrcVarSwap);
  try
    MD := TMethodDecl(P.Block.ProcDecls[0]);  { Swap }
    AssertTrue('A is var param', TMethodParam(MD.Params[0]).IsVarParam);
    AssertTrue('B is var param', TMethodParam(MD.Params[1]).IsVarParam);
  finally P.Free(); end;
end;

procedure TVarParamTests.TestParse_VarParam_Mixed_VarAndValue;
var P: TProgram; MD: TMethodDecl;
begin
  P := ParseSrc(SrcMixed);
  try
    MD := TMethodDecl(P.Block.ProcDecls[0]);  { P(var A; B) }
    AssertTrue('A is var param',    TMethodParam(MD.Params[0]).IsVarParam);
    AssertFalse('B is value param', TMethodParam(MD.Params[1]).IsVarParam);
  finally P.Free(); end;
end;

procedure TVarParamTests.TestParse_VarParam_ValueParam_IsNotVar;
var P: TProgram; MD: TMethodDecl;
begin
  P := ParseSrc(
    '''
        program T;
        procedure Q(X: Int);
        begin end;
        begin end.
        ''');
  try
    MD := TMethodDecl(P.Block.ProcDecls[0]);
    AssertFalse('X is not var param', TMethodParam(MD.Params[0]).IsVarParam);
  finally P.Free(); end;
end;

{ ------------------------------------------------------------------ }
{ Semantic tests                                                       }
{ ------------------------------------------------------------------ }

procedure TVarParamTests.TestSemantic_VarParam_OK;
begin
  AnalyseSrc(SrcVarSet).Free();
end;

procedure TVarParamTests.TestSemantic_VarParam_NonVariable_RaisesError;
begin
  AnalyseExpectError(
    'program Bad;' + #10 +
    'procedure Inc(var X: Int);' + #10 +
    'begin X := X + 1 end;' + #10 +
    'begin' + #10 +
    '  Inc(42)'                                     + #10 +  { literal, not a variable }
    'end.');
end;

procedure TVarParamTests.TestSemantic_VarParam_TypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    'program Bad;' + #10 +
    'procedure SetI(var X: Int);' + #10 +
    'begin X := 1 end;' + #10 +
    'var B: Boolean;' + #10 +
    'begin' + #10 +
    '  SetI(B)'                                     + #10 +  { wrong type }
    'end.');
end;

const
  SrcMethodVarParamHeader =
    'program Bad;' + #10 +
    'type' + #10 +
    '  TThing = class' + #10 +
    '    procedure MStmt(var X: Int);' + #10 +
    '    function MExpr(var X: Int): Int;' + #10 +
    '  end;' + #10 +
    'procedure TThing.MStmt(var X: Int); begin X := X + 1 end;' + #10 +
    'function TThing.MExpr(var X: Int): Int;' + #10 +
    'begin X := X + 1; Result := X end;' + #10 +
    'function GetVal: Int; begin Result := 5 end;' + #10 +
    'var t: TThing; r: Int;' + #10 +
    'begin' + #10 +
    '  t := TThing.Create();' + #10;

procedure TVarParamTests.TestSemantic_MethodVarParam_NonLValueStmt_RaisesError;
begin
  { A function-call result (non-lvalue) passed to a method's var param, in
    statement position, must raise instead of crashing codegen. }
  AnalyseExpectError(SrcMethodVarParamHeader +
    '  t.MStmt(GetVal())' + #10 +
    'end.');
end;

procedure TVarParamTests.TestSemantic_MethodVarParam_NonLValueExpr_RaisesError;
begin
  { Same, in expression position (method used as the RHS of an assignment). }
  AnalyseExpectError(SrcMethodVarParamHeader +
    '  r := t.MExpr(GetVal())' + #10 +
    'end.');
end;

procedure TVarParamTests.TestSemantic_MethodVarParam_Variable_OK;
var P: TProgram;
begin
  { A real variable passed to a method var param must still analyse cleanly. }
  P := AnalyseSrc(SrcMethodVarParamHeader +
    '  r := 5;' + #10 +
    '  t.MStmt(r);' + #10 +
    '  r := t.MExpr(r)' + #10 +
    'end.');
  AssertTrue('legitimate method var arg analyses', P <> nil);
  P.Free();
end;

const
  { Shared fixture for the BUG-011 follow-up paths: an inheritance pair with
    var-param methods, a var-param constructor + metaclass, a standalone
    var-param function, and a generic var-param method. }
  SrcVarParamPathsHeader =
    'program Bad;' + #10 +
    'type' + #10 +
    '  TBase = class' + #10 +
    '    procedure M(var X: Int); virtual;' + #10 +
    '    function F(var X: Int): Int; virtual;' + #10 +
    '  end;' + #10 +
    '  TChild = class(TBase)' + #10 +
    '    procedure M(var X: Int); override;' + #10 +
    '    function F(var X: Int): Int; override;' + #10 +
    '  end;' + #10 +
    '  TCtor = class' + #10 +
    '    constructor Create(var X: Int);' + #10 +
    '  end;' + #10 +
    '  TCtorClass = class of TCtor;' + #10 +
    '  TBox = class' + #10 +
    '    function Pick<T>(var A: T): T;' + #10 +
    '  end;' + #10 +
    'procedure TBase.M(var X: Int); begin X := X + 1 end;' + #10 +
    'function TBase.F(var X: Int): Int;' + #10 +
    'begin X := X + 1; Result := X end;' + #10 +
    'constructor TCtor.Create(var X: Int); begin X := X + 1 end;' + #10 +
    'function TBox.Pick<T>(var A: T): T; begin Result := A end;' + #10 +
    'function GetVal: Int; begin Result := 5 end;' + #10 +
    'function Bump(var X: Int): Int;' + #10 +
    'begin X := X + 1; Result := X end;' + #10;

procedure TVarParamTests.TestSemantic_MetaclassCtorVarParam_NonLValueStmt_RaisesError;
begin
  AnalyseExpectError(SrcVarParamPathsHeader +
    'procedure TChild.M(var X: Int); begin end;' + #10 +
    'function TChild.F(var X: Int): Int; begin Result := 0 end;' + #10 +
    'var c: TCtorClass;' + #10 +
    'begin' + #10 +
    '  c := TCtor;' + #10 +
    '  c.Create(GetVal())' + #10 +
    'end.');
end;

procedure TVarParamTests.TestSemantic_InheritedVarParam_NonLValueStmt_RaisesError;
begin
  AnalyseExpectError(SrcVarParamPathsHeader +
    'procedure TChild.M(var X: Int);' + #10 +
    'begin inherited M(GetVal()) end;' + #10 +
    'function TChild.F(var X: Int): Int; begin Result := 0 end;' + #10 +
    'begin end.');
end;

procedure TVarParamTests.TestSemantic_InheritedVarParam_NonLValueExpr_RaisesError;
begin
  AnalyseExpectError(SrcVarParamPathsHeader +
    'procedure TChild.M(var X: Int); begin end;' + #10 +
    'function TChild.F(var X: Int): Int;' + #10 +
    'begin Result := inherited F(GetVal()) end;' + #10 +
    'begin end.');
end;

procedure TVarParamTests.TestSemantic_StandaloneFuncVarParam_NonLValueExpr_RaisesError;
begin
  AnalyseExpectError(SrcVarParamPathsHeader +
    'procedure TChild.M(var X: Int); begin end;' + #10 +
    'function TChild.F(var X: Int): Int; begin Result := 0 end;' + #10 +
    'var r: Int;' + #10 +
    'begin' + #10 +
    '  r := Bump(GetVal())' + #10 +
    'end.');
end;

procedure TVarParamTests.TestSemantic_GenericMethodVarParam_NonLValueExpr_RaisesError;
begin
  AnalyseExpectError(SrcVarParamPathsHeader +
    'procedure TChild.M(var X: Int); begin end;' + #10 +
    'function TChild.F(var X: Int): Int; begin Result := 0 end;' + #10 +
    'var b: TBox; r: Int;' + #10 +
    'begin' + #10 +
    '  b := TBox.Create();' + #10 +
    '  r := b.Pick<Int32>(GetVal())' + #10 +
    'end.');
end;

const
  { Interface dispatch records per-param var flags on the descriptor (no
    TMethodDecl at the call site), so the lvalue constraint is enforced from
    those flags.  The second G param exercises flag/arg index alignment. }
  SrcIntfVarParamHeader =
    'program Bad;' + #10 +
    'type' + #10 +
    '  IThing = interface' + #10 +
    '    procedure M(var X: Int);' + #10 +
    '    function G(A: Int; var X: Int): Int;' + #10 +
    '  end;' + #10 +
    '  TThing = class(TObject, IThing)' + #10 +
    '    procedure M(var X: Int);' + #10 +
    '    function G(A: Int; var X: Int): Int;' + #10 +
    '  end;' + #10 +
    'procedure TThing.M(var X: Int); begin X := X + 1 end;' + #10 +
    'function TThing.G(A: Int; var X: Int): Int;' + #10 +
    'begin X := X + A; Result := X end;' + #10 +
    'function GetVal: Int; begin Result := 5 end;' + #10 +
    'var i: IThing; r: Int;' + #10 +
    'begin' + #10 +
    '  i := TThing.Create();' + #10;

procedure TVarParamTests.TestSemantic_IntfVarParam_NonLValueStmt_RaisesError;
begin
  AnalyseExpectError(SrcIntfVarParamHeader +
    '  i.M(GetVal())' + #10 +
    'end.');
end;

procedure TVarParamTests.TestSemantic_IntfVarParam_NonLValueExpr_RaisesError;
begin
  AnalyseExpectError(SrcIntfVarParamHeader +
    '  r := i.G(1, GetVal())' + #10 +
    'end.');
end;

procedure TVarParamTests.TestSemantic_IntfVarParam_Variable_OK;
var P: TProgram;
begin
  P := AnalyseSrc(SrcIntfVarParamHeader +
    '  r := 5;' + #10 +
    '  i.M(r);' + #10 +
    '  r := i.G(GetVal(), r)' + #10 +   { non-var pos 0 stays unconstrained }
    'end.');
  AssertTrue('legitimate interface var args analyse', P <> nil);
  P.Free();
end;

procedure TVarParamTests.TestSemantic_NewPathsVarParam_Variable_OK;
var P: TProgram;
begin
  { A real variable must still be accepted on every newly checked path. }
  P := AnalyseSrc(SrcVarParamPathsHeader +
    'procedure TChild.M(var X: Int);' + #10 +
    'begin inherited M(X) end;' + #10 +
    'function TChild.F(var X: Int): Int;' + #10 +
    'begin Result := inherited F(X) end;' + #10 +
    'var c: TCtorClass; t: TChild; b: TBox; r: Int;' + #10 +
    'begin' + #10 +
    '  r := 5;' + #10 +
    '  c := TCtor;' + #10 +
    '  c.Create(r);' + #10 +
    '  t := TChild.Create();' + #10 +
    '  t.M(r);' + #10 +
    '  r := t.F(r);' + #10 +
    '  r := Bump(r);' + #10 +
    '  b := TBox.Create();' + #10 +
    '  r := b.Pick<Int>(r)' + #10 +
    'end.');
  AssertTrue('legitimate var args analyse on all new paths', P <> nil);
  P.Free();
end;

procedure TVarParamTests.TestSemantic_VarParam_FieldAccess_OK;
var
  Prog: TProgram;
begin
  { Pass R.Count (a field access expression) as a var argument.
    Must analyse without error — field accesses are L-values. }
  Prog := AnalyseSrc(
    '''
        program Prg;
        type
          TRec = record Count: Int; end;
        procedure Bump(var N: Int);
        begin Inc(N) end;
        var R: TRec;
        begin
          R.Count := 0;
          Bump(R.Count)
        end.
        ''');
  Prog.Free();
end;

procedure TVarParamTests.TestSemantic_VarParam_DerefField_OK;
var
  Prog: TProgram;
begin
  { Pass P^.Count (pointer deref + field) as a var argument. }
  Prog := AnalyseSrc(
    '''
        program Prg;
        type
          TRec = record Count: Int; end;
          PRec = ^TRec;
        procedure Bump(var N: Int);
        begin Inc(N) end;
        var P: PRec; R: TRec;
        begin
          P := @R;
          P^.Count := 0;
          Bump(P^.Count)
        end.
        ''');
  Prog.Free();
end;


procedure TVarParamTests.TestSemantic_VarArgIntoRecordTemp_IsError;
const
  Head = '''
    program P;
    type
      TSA = array[0..2] of Int;
      TR = record X: Int; DA: array of Int; SA: TSA; end;
    var GR: TR; GS: TSA;
    procedure Bump(var X: Int); begin X := X + 10 end;
    function MkR(): TR; begin Result := GR end;
    function MkSA(): TSA; begin Result := GS end;
    ''';
begin
  AssertTrue('MkR().X', Pos('must be a variable',
    SemanticError(Head + 'begin Bump(MkR().X); end.')) >= 0);
  AssertTrue('MkR().SA[1]', Pos('must be a variable',
    SemanticError(Head + 'begin Bump(MkR().SA[1]); end.')) >= 0);
  AssertTrue('MkSA()[1]', Pos('must be a variable',
    SemanticError(Head + 'begin Bump(MkSA()[1]); end.')) >= 0);
  AssertEquals('a dynamic-array element through the temporary', '',
    SemanticError(Head + 'begin Bump(MkR().DA[1]); Bump(GR.X); Bump(GS[0]); end.'));
end;

procedure TVarParamTests.TestSemantic_VarArgWidth_MustMatch;
const
  Head = '''
    program P;
    type
      IK = interface procedure Put(var X: Int32); end;
      TK = class(IK)
        procedure Put(var X: Int32);
        procedure Own;
      end;
      TPP = procedure(var X: Int32);
      TB = class procedure Put2(var X: Int32); end;
      TC = class(TB) procedure Call; end;
      TG<T> = class procedure Put3(var X: Int32); end;
    procedure SetI(var X: Int32); begin X := 1 end;
    procedure OutI(out X: Int32); begin X := 2 end;
    procedure SetL(var X: Int64); begin X := 3 end;
    function GetI(var X: Int32): Int32; begin Result := X end;
    procedure TK.Put(var X: Int32); begin X := 4 end;
    procedure TB.Put2(var X: Int32); begin X := 5 end;
    procedure TG<T>.Put3(var X: Int32); begin X := 6 end;
    ''';
  Tail = '''
    var
      L: Int64; B: Byte; I: Int32; I32: Int32; N: Int;
      K: TK; IntfK: IK; PP: TPP; G: TG<Int32>;
    ''';
  OwnOk = 'procedure TK.Own; var X: Int32; begin Put(X) end;';
  CallOk = 'procedure TC.Call; var X: Int32; begin inherited Put2(X) end;';

  procedure Rejects(const ALabel, ABody: string);
  begin
    AssertTrue(ALabel, Pos('must have the parameter''s type',
      SemanticError(Head + OwnOk + CallOk + Tail + 'begin ' + ABody + ' end.')) > 0);
  end;

begin
  Rejects('Int64 into var Integer', 'SetI(L)');
  Rejects('Byte into var Integer', 'SetI(B)');
  Rejects('Integer into var Int64', 'SetL(I)');
  Rejects('Int64 into out Int32', 'OutI(L)');
  Rejects('function in an expression', 'I := GetI(L)');
  Rejects('method', 'K := TK.Create; K.Put(L)');
  Rejects('interface method', 'IntfK := TK.Create; IntfK.Put(L)');
  Rejects('procedural variable', 'PP := @SetI; PP(L)');
  AssertEquals('an alias of the parameter type is accepted', '',
    SemanticError(Head + OwnOk + CallOk + Tail +
      'begin SetI(I32); SetL(N); OutI(I) end.'));
  AssertTrue('unqualified method call inside the class', Pos(
    'must have the parameter''s type', SemanticError(Head +
      'procedure TK.Own; var X: Int64; begin Put(X) end;' + CallOk + Tail +
      'begin end.')) > 0);
  AssertTrue('inherited call', Pos(
    'must have the parameter''s type', SemanticError(Head + OwnOk +
      'procedure TC.Call; var X: Int64; begin inherited Put2(X) end;' +
      Tail + 'begin end.')) > 0);
  Rejects('generic class method', 'G := TG<Int32>.Create(); G.Put3(L)');
end;

procedure TVarParamTests.TestSemantic_NonVariableToVarOrOut_NamesParameter;
const
  Head = '''
    program P;
    type
      IK = interface procedure Put(var X: Boolean); end;
      TK = class(IK)
        FB: Boolean;
        procedure Put(var X: Boolean);
        function GetB(): Boolean;
        property B: Boolean read GetB;
      end;
      TPP = procedure(var X: Boolean);
      TB = class procedure Put2(out X: Boolean); end;
      TC = class(TB) procedure Call; end;
      TG<T> = class procedure Put3(var X: T); end;
    const
      KB = False;
      KT: Boolean = True;
    procedure OutB(out A: Boolean); begin A := True end;
    procedure VarB(var A: Boolean); begin A := True end;
    function GetV(var A: Boolean): Boolean; begin Result := A end;
    function F(): Boolean; begin Result := True end;
    procedure TK.Put(var X: Boolean); begin X := True end;
    function TK.GetB(): Boolean; begin Result := FB end;
    procedure TB.Put2(out X: Boolean); begin X := True end;
    procedure TG<T>.Put3(var X: T); begin end;
    var
      K: TK; IntfK: IK; PP: TPP; G: TG<Boolean>; V: Boolean;
    ''';
  CallOk = 'procedure TC.Call; begin end; ';

  { the message for ABody, which is the last line of the program; the
    argument named AArg (its first occurrence in ABody) is where the error
    must point }
  procedure Expect(const ALabel, ABody, AArg, AWant: string);
  var
    Src, Msg, At: string;
    Line, I: Int;
  begin
    Src := Head + #10 + ABody;
    Line := 2;
    for I := 0 to Length(Head) - 1 do
      if Head[I] = #10 then
        Line := Line + 1;
    At := Format(' at line %d col %d', [Line, Pos(AArg, ABody) + 1]);
    Msg := SemanticError(Src);
    AssertTrue(ALabel + ': ' + Msg, Pos(AWant, Msg) >= 0);
    AssertTrue(ALabel + ' (position' + At + '): ' + Msg, Pos(At, Msg) >= 0);
  end;

begin
  Expect('Boolean constant to out', CallOk + 'begin OutB(False) end.', 'False',
    'argument 1 of ''OutB'' must be a variable for out parameter ''A'': ' +
    '''False'' is a constant');
  Expect('Boolean constant to var', CallOk + 'begin VarB(True) end.', 'True',
    'argument 1 of ''VarB'' must be a variable for var parameter ''A'': ' +
    '''True'' is a constant');
  Expect('named constant', CallOk + 'begin OutB(KB) end.', 'KB',
    'for out parameter ''A'': ''KB'' is a constant');
  Expect('typed constant', CallOk + 'begin VarB(KT) end.', 'KT',
    'for var parameter ''A'': ''KT'' is a constant');
  Expect('call result', CallOk + 'begin VarB(F()) end.', 'F()',
    'for var parameter ''A'': the result of a call is a value');
  Expect('binary expression, at its start', CallOk + 'begin VarB(V and V) end.',
    'V and V', 'for var parameter ''A'': an expression is a value');
  Expect('expression', CallOk + 'begin VarB(not V) end.', 'not V',
    'for var parameter ''A'': an expression is a value');
  Expect('getter', CallOk + 'begin K := TK.Create(); VarB(K.B) end.', 'K.B',
    'for var parameter ''A'': property ''B'' is read through a getter');
  Expect('function in an expression', CallOk + 'begin V := GetV(False) end.',
    'False', 'argument 1 of ''GetV'' must be a variable for var ' +
    'parameter ''A'': ''False'' is a constant');
  Expect('method', CallOk + 'begin K := TK.Create(); K.Put(False) end.', 'False',
    'argument 1 of ''Put'' must be a variable for var parameter ''X''');
  Expect('interface method', CallOk + 'begin IntfK := TK.Create(); IntfK.Put(KB) end.',
    'KB', 'argument 1 of ''Put'' must be a variable for a var or out ' +
    'parameter: ' +
    '''KB'' is a constant');
  Expect('procedural variable', CallOk + 'begin PP := @VarB; PP(True) end.', 'True',
    'must be a variable for var or out parameter ''X'': ''True'' is ' +
    'a constant');
  Expect('inherited call',
    'procedure TC.Call; begin inherited Put2(False) end; begin end.', 'False',
    'argument 1 of ''Put2'' must be a variable for out parameter ''X'': ' +
    '''False'' is a constant');
  Expect('generic class method', CallOk + 'begin G := TG<Boolean>.Create(); G.Put3(False) end.', 'False',
    'argument 1 of ''Put3'' must be a variable for var parameter ''X''');
end;

procedure TVarParamTests.TestSemantic_OverloadSkipsVarForValue;
const
  Head = '''
    program P;
    type
      TC = class
        procedure M(var A: Int); overload;
        procedure M(A: Float64); overload;
        procedure W(var A: Int); overload;
        procedure W(var A: Float64); overload;
      end;
    procedure Ov(var A: Int); overload; begin A := 1 end;
    procedure Ov(A: Float64); overload; begin end;
    procedure Ob(out A: Boolean); overload; begin A := True end;
    procedure Ob(A: string); overload; begin end;
    procedure Both(var A: Int); overload; begin end;
    procedure Both(var A: string); overload; begin end;
    procedure TC.M(var A: Int); begin end;
    procedure TC.M(A: Float64); begin end;
    procedure TC.W(var A: Int); begin end;
    procedure TC.W(var A: Float64); begin end;
    const K = 5;
    var O: TC; I: Int;
    ''';
var
  Prog: TProgram;
begin
  AssertEquals('literal and constant take the value overload', '',
    SemanticError(Head + 'begin Ov(5); Ov(K); Ov(I + 1); end.'));
  AssertEquals('method overloads too', '',
    SemanticError(Head + 'begin O := TC.Create(); O.M(5); O.M(K) end.'));
  AssertEquals('a variable still takes the var overload', '',
    SemanticError(Head + 'begin Ov(I); O := TC.Create(); O.M(I) end.'));
  AssertTrue('only var candidates: the argument is reported',
    Pos('must be a variable for var parameter ''A'': a literal',
      SemanticError(Head + 'begin Both(5) end.')) >= 0);
  AssertTrue('only var method candidates: the argument is reported',
    Pos('must be a variable for var parameter ''A''',
      SemanticError(Head + 'begin O := TC.Create(); O.W(5) end.')) >= 0);
  { the Float64 overload is the one called }
  Prog := AnalyseSrc(Head + 'begin Ov(5) end.');
  Prog.Free();
end;

procedure TVarParamTests.TestCodegen_VarParamSlot_IsPointerSized;
const
  Head = 'program P; type TE = record procedure M; end; ' +
    'TA = array[0..99999] of Int32; procedure TE.M; begin end; ';
var
  AsmT: string;
begin
  AsmT := GenAsm(Head + 'procedure F(var X: TE); begin end; var G: TE; ' +
    'begin F(G) end.', TargetX86_64);
  AssertTrue('the pointer is spilled', Pos('movq %rdi, -8(%rbp)', AsmT) >= 0);
  AssertTrue('never over the saved %rbp', Pos(', -0(%rbp)', AsmT) < 0);
  AsmT := GenAsm(Head + 'procedure F(var X: TA; out Y: TA); begin end; ' +
    'var G: TA; begin F(G, G) end.', TargetX86_64);
  AssertTrue('first array', Pos('movq %rdi, -8(%rbp)', AsmT) >= 0);
  AssertTrue('second array', Pos('movq %rsi, -16(%rbp)', AsmT) >= 0);
end;

initialization
  RegisterTest(TVarParamTests);

end.
