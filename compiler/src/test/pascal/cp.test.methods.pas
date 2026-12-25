{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.methods;

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TMethodTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
  published
    { a method call's receiver is evaluated BEFORE its arguments, as in FPC:
      in MkH().Put(N) the receiver call comes first and N is loaded after it
      (x86-64 pushed the arguments first and loaded the receiver last) }
    procedure TestCodegen_CallReceiverEvaluatedBeforeArgs;
    { a method named Write or WriteLn, called bare inside the class, calls
      the method: the backends took any statement call of that name for the
      built-in and stopped with "Write/WriteLn argument of a type with no
      text form" }
    procedure TestCodegen_MethodNamedWrite_CallsTheMethod;
    { a nested routine calls a method on a class local of its enclosing
      routine, with more arguments than the integer registers hold: the
      receiver is the captured outer slot.  The stack-arguments path of
      x86-64 loaded it by name, as a global symbol that does not exist
      (BUG-20261119-x86-stackargs-captured-receiver) }
    procedure TestCodegen_StackArgsCall_CapturedReceiver_NotGlobal;
    { ------------------------------------------------------------------ }
    { Lexer                                                                }
    { ------------------------------------------------------------------ }
    procedure TestLexer_Procedure_Keyword;

    { ------------------------------------------------------------------ }
    { Parser                                                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_Method_InClass;
    procedure TestParse_Method_Name;
    procedure TestParse_Method_NoParams;
    procedure TestParse_Method_WithParams;
    procedure TestParse_Method_ParamName;
    procedure TestParse_Method_ParamTypeName;
    procedure TestParse_Method_Body_HasStmt;
    procedure TestParse_MethodCall_Stmt;
    procedure TestParse_MethodCall_WithArgs;
    procedure TestParse_MethodCall_NoArgs;

    { ------------------------------------------------------------------ }
    { Semantic                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_MethodCall_Resolves;
    procedure TestSemantic_MethodCall_UnknownMethod_RaisesError;
    procedure TestSemantic_MethodCall_ArgTypeMismatch_RaisesError;
    procedure TestSemantic_MethodCall_WrongArgCount_RaisesError;
    procedure TestSemantic_Method_SelfIsClassType;
    procedure TestSemantic_Method_SelfFieldWrite_OK;
    procedure TestSemantic_Method_ParamResolved;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TMethodTests.ParseSrc(const ASrc: string): TProgram;
var
  L: TLexer;
  P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free();
    L.Free();
  end;
end;

function TMethodTests.AnalyseSrc(const ASrc: string): TProgram;
var
  A: TSemanticAnalyser;
begin
  Result := ParseSrc(ASrc);
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Result);
  finally
    A.Free();
  end;
end;

procedure TMethodTests.AnalyseExpectError(const ASrc: string);
var
  Prog: TProgram;
begin
  try
    Prog := AnalyseSrc(ASrc);
    Prog.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do ;
  end;
end;

{ ------------------------------------------------------------------ }
{ Shared source snippets                                               }
{ ------------------------------------------------------------------ }

const
  SrcCounter =
    '''
        program P;
        type
          TCounter = class
            Value: Int32;
            procedure SetValue(AVal: Int32);
            begin
              Self.Value := AVal
            end;
          end;
        var C: TCounter;
        begin
          C := TCounter.Create();
          C.SetValue(42)
        end.
        ''';

  SrcNoParamMethod =
    '''
        program P;
        type
          TFoo = class
            X: Int;
            procedure Reset;
            begin
              Self.X := 0
            end;
          end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          F.Reset()
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Lexer                                                               }
{ ------------------------------------------------------------------ }

procedure TMethodTests.TestLexer_Procedure_Keyword;
var
  L: TLexer;
  T: TToken;
begin
  L := TLexer.Create('procedure');
  try
    T := L.Next();
    AssertEquals('procedure token', Ord(tkProcedure), Ord(T.Kind));
  finally
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Parser                                                              }
{ ------------------------------------------------------------------ }

procedure TMethodTests.TestParse_Method_InClass;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  Prog := ParseSrc(SrcCounter);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('one method', 1, CD.Methods.Count);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestParse_Method_Name;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcCounter);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    MD := TMethodDecl(CD.Methods[0]);
    AssertEquals('method name', 'SetValue', MD.Name);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestParse_Method_NoParams;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcNoParamMethod);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    MD := TMethodDecl(CD.Methods[0]);
    AssertEquals('zero params', 0, MD.Params.Count);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestParse_Method_WithParams;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcCounter);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    MD := TMethodDecl(CD.Methods[0]);
    AssertEquals('one param', 1, MD.Params.Count);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestParse_Method_ParamName;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  MD:   TMethodDecl;
  Par:  TMethodParam;
begin
  Prog := ParseSrc(SrcCounter);
  try
    CD  := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    MD  := TMethodDecl(CD.Methods[0]);
    Par := TMethodParam(MD.Params[0]);
    AssertEquals('param name', 'AVal', Par.ParamName);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestParse_Method_ParamTypeName;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  MD:   TMethodDecl;
  Par:  TMethodParam;
begin
  Prog := ParseSrc(SrcCounter);
  try
    CD  := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    MD  := TMethodDecl(CD.Methods[0]);
    Par := TMethodParam(MD.Params[0]);
    AssertEquals('param type', 'Int32', Par.TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestParse_Method_Body_HasStmt;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcCounter);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    MD := TMethodDecl(CD.Methods[0]);
    AssertEquals('body has 1 stmt', 1, MD.Body.Stmts.Count);
    AssertTrue('stmt is TFieldAssignment', MD.Body.Stmts[0] is TFieldAssignment);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestParse_MethodCall_Stmt;
var
  Prog: TProgram;
  Stmt: TMethodCallStmt;
begin
  Prog := ParseSrc(SrcCounter);
  try
    { second stmt after C := TCounter.Create }
    AssertTrue('second stmt is TMethodCallStmt',
      Prog.Block.Stmts[1] is TMethodCallStmt);
    Stmt := TMethodCallStmt(Prog.Block.Stmts[1]);
    AssertEquals('object name', 'C', Stmt.ObjectName);
    AssertEquals('method name', 'SetValue', Stmt.Name);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestParse_MethodCall_WithArgs;
var
  Prog: TProgram;
  Stmt: TMethodCallStmt;
begin
  Prog := ParseSrc(SrcCounter);
  try
    Stmt := TMethodCallStmt(Prog.Block.Stmts[1]);
    AssertEquals('one arg', 1, Stmt.Args.Count);
    AssertTrue('arg is TIntLiteral', Stmt.Args[0] is TIntLiteral);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestParse_MethodCall_NoArgs;
var
  Prog: TProgram;
  Stmt: TMethodCallStmt;
begin
  Prog := ParseSrc(SrcNoParamMethod);
  try
    Stmt := TMethodCallStmt(Prog.Block.Stmts[1]);
    AssertEquals('method name', 'Reset', Stmt.Name);
    AssertEquals('zero args', 0, Stmt.Args.Count);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic                                                            }
{ ------------------------------------------------------------------ }

procedure TMethodTests.TestSemantic_MethodCall_Resolves;
begin
  AnalyseSrc(SrcCounter).Free();
end;

procedure TMethodTests.TestSemantic_MethodCall_UnknownMethod_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          F.NoSuchMethod()
        end.
        ''');
end;

procedure TMethodTests.TestSemantic_MethodCall_ArgTypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class
            X: Int;
            procedure SetX(AVal: Int);
            begin
              Self.X := AVal
            end;
          end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          F.SetX('not an int')
        end.
        ''');
end;

procedure TMethodTests.TestSemantic_MethodCall_WrongArgCount_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class
            X: Int;
            procedure SetX(AVal: Int);
            begin
              Self.X := AVal
            end;
          end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          F.SetX(1, 2)
        end.
        ''');
end;

procedure TMethodTests.TestSemantic_Method_SelfIsClassType;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  MD:   TMethodDecl;
  Stmt: TFieldAssignment;
begin
  Prog := AnalyseSrc(SrcCounter);
  try
    CD   := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    MD   := TMethodDecl(CD.Methods[0]);
    Stmt := TFieldAssignment(MD.Body.Stmts[0]);
    AssertTrue('Self.Value is class access', Stmt.IsClassAccess);
  finally
    Prog.Free();
  end;
end;

procedure TMethodTests.TestSemantic_Method_SelfFieldWrite_OK;
begin
  AnalyseSrc(SrcCounter).Free();
end;

procedure TMethodTests.TestSemantic_Method_ParamResolved;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  MD:   TMethodDecl;
  Par:  TMethodParam;
begin
  Prog := AnalyseSrc(SrcCounter);
  try
    CD  := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    MD  := TMethodDecl(CD.Methods[0]);
    Par := TMethodParam(MD.Params[0]);
    AssertNotNull('param type resolved', Par.ResolvedType);
    AssertEquals('param type is Integer',
      Ord(tyInteger), Ord(Par.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;


procedure TMethodTests.TestCodegen_CallReceiverEvaluatedBeforeArgs;
const
  Src = '''
    program P;
    type
      TH = class
      public
        V: Int;
        procedure Put(A: Int);
        function Get(A: Int): Int;
      end;
    var G: TH; N: Int;
    procedure TH.Put(A: Int); begin V := A end;
    function TH.Get(A: Int): Int; begin Result := A end;
    function MkH(): TH; begin Inc(N); Result := G end;
    begin
      MkH().Put(N);
      N := MkH().Get(N);
    end.
    ''';

  function LoadBetween(const AAsm, ACall, AMethod, ALoad: string): Boolean;
  var
    P, Q: Int;
  begin
    P := Pos(ACall, AAsm);
    Q := Pos(AMethod, AAsm);
    Result := (P >= 0) and (Q > P) and
      (Pos(ALoad, Copy(AAsm, P, Q - P)) >= 0);
  end;

var
  X, A: string;
begin
  X := GenAsm(Src, TargetX86_64);
  A := GenAsm(Src, TargetArm64);
  AssertTrue('x86-64 statement: N loaded after the receiver call',
    LoadBetween(X, 'callq MkH', 'callq TH..Put', 'N(%rip)'));
  AssertTrue('x86-64 expression: N loaded after the receiver call',
    LoadBetween(Copy(X, Pos('callq TH..Put', X), Length(X)), 'callq MkH',
      'callq TH..Get', 'N(%rip)'));
  AssertTrue('arm64 statement: N loaded after the receiver call',
    LoadBetween(A, 'bl _MkH', 'bl _TH..Put', '_g.N@PAGEOFF'));
end;

procedure TMethodTests.TestCodegen_StackArgsCall_CapturedReceiver_NotGlobal;
const
  Src = '''
    program P;
    type
      TP = class
        procedure C6(A, B, C, D, E, F: Int);
        function F6(A, B, C, D, E, F: Int): Int;
        procedure V6(A, B, C, D, E, F: Int); virtual;
      end;
    procedure TP.C6(A, B, C, D, E, F: Int); begin end;
    function TP.F6(A, B, C, D, E, F: Int): Int; begin Result := A end;
    procedure TP.V6(A, B, C, D, E, F: Int); begin end;
    procedure Outer();
    var
      Obj: TP;
      N: Int;
      procedure Inner();
      begin
        Obj.C6(1, 2, 3, 4, 5, 6);
        N := Obj.F6(1, 2, 3, 4, 5, 6);
        Obj.V6(1, 2, 3, 4, 5, 6);
      end;
    begin
      Obj := TP.Create();
      Inner();
    end;
    begin
      Outer();
    end.
    ''';
var
  X, A: string;
begin
  X := GenAsm(Src, TargetX86_64);
  A := GenAsm(Src, TargetArm64);
  AssertTrue('x86-64 reads no global Obj', Pos('Obj(%rip)', X) < 0);
  AssertTrue('arm64 reads no global Obj', Pos('_g.Obj', A) < 0);
  AssertTrue('x86-64 calls C6', Pos('callq TP..C6', X) >= 0);
  AssertTrue('x86-64 calls F6', Pos('callq TP..F6', X) >= 0);
end;

procedure TMethodTests.TestCodegen_MethodNamedWrite_CallsTheMethod;
const
  Src = '''
    program P;
    type
      TJ = class
      public
        N: Int;
      end;
      TStore = class
      private
        procedure Write(ARoot: TJ);
        procedure WriteLn(const A: string; B: Int);
      public
        procedure Save();
      end;
    procedure TStore.Write(ARoot: TJ); begin end;
    procedure TStore.WriteLn(const A: string; B: Int); begin end;
    procedure TStore.Save();
    begin
      Write(TJ.Create());
      WriteLn('x', 3)
    end;
    begin
      TStore.Create().Save()
    end.
    ''';
begin
  AssertEquals('Write calls the method', '',
    AsmMissing(Src, 'callq TStore..Write' + #10, 'bl _TStore..Write' + #10));
  AssertEquals('WriteLn calls the method', '',
    AsmMissing(Src, 'callq TStore..WriteLn', 'bl _TStore..WriteLn'));
end;

initialization
  RegisterTest(TMethodTests);

end.
