{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.procs;

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TProcFuncTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
  published
    { a nested routine capturing more variables than the integer
      registers hold: the rest of the capture pointers go on the stack,
      ahead of every other argument (both backends rejected it) }
    procedure TestCodegen_NestedCapture_SpillsPastRegisters;
    { a captured var record param is reached through its '_cap_' slot with
      ONE deref to the caller's record, a captured by-value one with none
      (arm64 had no capture arm -- NotYet -- and its read arm dereferenced a
      by-value record's first word as its address); x86-64 gives the nested
      frame a real slot holding the owner's pointer, so every var-param
      path finds it (they read a slot that frame did not have) }
    procedure TestCodegen_CapturedRecordParams_ReachTheRecord;
    { L[0] := 5 / SetLength(L, 3) on a dyn array captured from the outer
      routine: through '_cap_' (x86-64 wrote through an undefined global of
      that name) }
    procedure TestCodegen_CapturedDynArray_ElementAndSetLength;
    { a var interface parameter's slot holds the address of the caller's
      pair: passing it on reads the pair through it (x86-64 read the slot
      as an inline pair -- a crash); a captured one goes through _cap_ and
      that address (arm64: "load of variable 'V_itab'") }
    procedure TestCodegen_VarAndCapturedInterface_PairThroughPointer;
    { an enclosing routine's variable read from a nested one through a
      member: an interface field of a local object, of a var object and of
      a var record, and a no-argument method of a var object and of a var
      record, reach the variable through its '_cap_' slot (x86-64 loaded
      the object or the var parameter's address from an undefined global
      of the variable's name, which failed to link) }
    procedure TestCodegen_CapturedMemberReceivers_NoGlobal;
    { a nil closure argument of a method call whose arguments overflow the
      registers is the address of a zeroed pair, as on the push path
      (x86-64 stored a bare 0, which the callee dereferenced) }
    procedure TestCodegen_OverflowingMethodCall_NilClosureIsAPair;
    procedure TestCodegen_PointerCastOfCallResult_ReleasedX86;
    procedure TestCodegen_LoopConditionParkedOperand_FlushedX86;
    procedure TestCodegen_LoopConditionFieldOfTransient_FlushedX86;
    { ------------------------------------------------------------------ }
    { Parser                                                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_StandaloneProc_InProcDecls;
    procedure TestParse_StandaloneProc_Name;
    procedure TestParse_StandaloneProc_Params;
    procedure TestParse_StandaloneProc_ParamName;
    procedure TestParse_StandaloneProc_ParamTypeName;
    procedure TestParse_StandaloneProc_Body;
    procedure TestParse_StandaloneFunc_InProcDecls;
    procedure TestParse_StandaloneFunc_Name;
    procedure TestParse_StandaloneFunc_ReturnTypeName;
    procedure TestParse_ProcCall_IsTProcCall;
    procedure TestParse_FuncCall_Expr_IsTFuncCallExpr;
    procedure TestParse_FuncCall_Expr_Name;
    procedure TestParse_FuncCall_Expr_ArgCount;

    { ------------------------------------------------------------------ }
    { Semantic                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_StandaloneProc_Resolves;
    procedure TestSemantic_StandaloneFunc_Resolves;
    procedure TestSemantic_ProcCall_WrongArgCount_RaisesError;
    procedure TestSemantic_ProcCall_ArgTypeMismatch_RaisesError;
    procedure TestSemantic_FuncCall_ReturnsCorrectType;
    procedure TestSemantic_StandaloneFunc_ResultVar_Available;
    procedure TestSemantic_UnknownProc_RaisesError;
    procedure TestSemantic_Proc_CanCallOtherProc;

    { ------------------------------------------------------------------ }
    { Code generation                                                      }
    { ------------------------------------------------------------------ }

    { Regression: float-typed parameter spill must use stored/stores
      (matching the QBE 'd'/'s' parameter type), not storel — QBE
      rejects 'storel %_par_D' for a 'd %_par_D' parameter. }

    { Nested procedures }
    { Same as above but the nested routines are FUNCTIONS called as
      expressions (Helper(X) inside WriteLn), which exercises
      AnalyseFuncCallExpr rather than AnalyseProcCall.  The func-call path
      previously consulted only the global FProcIndex and errored with
      "Cannot find declaration for function 'Helper'". }
    { Two sibling METHOD bodies each declaring a same-named nested function.
      Nested-in-method decls were registered in the global overload index
      (the registration guard only excluded nested-in-standalone-proc decls),
      so they collided as "Ambiguous overload".  They must be scoped to their
      enclosing method body like nested-in-proc decls. }
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TProcFuncTests.ParseSrc(const ASrc: string): TProgram;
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

function TProcFuncTests.AnalyseSrc(const ASrc: string): TProgram;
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

procedure TProcFuncTests.AnalyseExpectError(const ASrc: string);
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
  SrcWithProc =
    '''
        program P;
        var N: Int32;
        procedure PrintIt(X: Int32);
        begin
          WriteLn(X)
        end;
        begin
          N := 7;
          PrintIt(N)
        end.
        ''';

  SrcWithFunc =
    '''
        program P;
        var N: Int32;
        function Add(A, B: Int32): Int32;
        var Tmp: Int32;
        begin
          Tmp := A + B;
          Result := Tmp
        end;
        begin
          N := Add(3, 4)
        end.
        ''';

  SrcTwoProcs =
    '''
        program P;
        var N: Int;
        procedure Inner(X: Int);
        begin
          WriteLn(X)
        end;
        procedure Outer(Y: Int);
        begin
          Inner(Y)
        end;
        begin
          N := 1;
          Outer(N)
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Parser tests                                                        }
{ ------------------------------------------------------------------ }

procedure TProcFuncTests.TestParse_StandaloneProc_InProcDecls;
var
  Prog: TProgram;
begin
  Prog := ParseSrc(SrcWithProc);
  try
    AssertEquals('one proc decl', 1, Prog.Block.ProcDecls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_StandaloneProc_Name;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcWithProc);
  try
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertEquals('proc name', 'PrintIt', MD.Name);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_StandaloneProc_Params;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcWithProc);
  try
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertEquals('one param', 1, MD.Params.Count);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_StandaloneProc_ParamName;
var
  Prog: TProgram;
  MD:   TMethodDecl;
  Par:  TMethodParam;
begin
  Prog := ParseSrc(SrcWithProc);
  try
    MD  := TMethodDecl(Prog.Block.ProcDecls[0]);
    Par := TMethodParam(MD.Params[0]);
    AssertEquals('param name', 'X', Par.ParamName);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_StandaloneProc_ParamTypeName;
var
  Prog: TProgram;
  MD:   TMethodDecl;
  Par:  TMethodParam;
begin
  Prog := ParseSrc(SrcWithProc);
  try
    MD  := TMethodDecl(Prog.Block.ProcDecls[0]);
    Par := TMethodParam(MD.Params[0]);
    AssertEquals('param type', 'Int32', Par.TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_StandaloneProc_Body;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcWithProc);
  try
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertNotNull('body exists', MD.Body);
    AssertEquals('body has 1 stmt', 1, MD.Body.Stmts.Count);
    AssertTrue('stmt is TProcCall', MD.Body.Stmts[0] is TProcCall);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_StandaloneFunc_InProcDecls;
var
  Prog: TProgram;
begin
  Prog := ParseSrc(SrcWithFunc);
  try
    AssertEquals('one proc decl', 1, Prog.Block.ProcDecls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_StandaloneFunc_Name;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcWithFunc);
  try
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertEquals('func name', 'Add', MD.Name);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_StandaloneFunc_ReturnTypeName;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcWithFunc);
  try
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertEquals('return type', 'Int32', MD.ReturnTypeName);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_ProcCall_IsTProcCall;
var
  Prog: TProgram;
  Stmt: TASTStmt;
begin
  Prog := ParseSrc(SrcWithProc);
  try
    { second stmt in main body: PrintIt(N) }
    Stmt := TASTStmt(Prog.Block.Stmts[1]);
    AssertTrue('stmt is TProcCall', Stmt is TProcCall);
    AssertEquals('proc name', 'PrintIt', TProcCall(Stmt).Name);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_FuncCall_Expr_IsTFuncCallExpr;
var
  Prog:   TProgram;
  Assign: TAssignment;
begin
  Prog := ParseSrc(SrcWithFunc);
  try
    { N := Add(3, 4) }
    AssertTrue('stmt is TAssignment', Prog.Block.Stmts[0] is TAssignment);
    Assign := TAssignment(Prog.Block.Stmts[0]);
    AssertTrue('rhs is TFuncCallExpr', Assign.Expr is TFuncCallExpr);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_FuncCall_Expr_Name;
var
  Prog:   TProgram;
  Assign: TAssignment;
  FCall:  TFuncCallExpr;
begin
  Prog := ParseSrc(SrcWithFunc);
  try
    Assign := TAssignment(Prog.Block.Stmts[0]);
    FCall  := TFuncCallExpr(Assign.Expr);
    AssertEquals('func name', 'Add', FCall.Name);
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestParse_FuncCall_Expr_ArgCount;
var
  Prog:   TProgram;
  Assign: TAssignment;
  FCall:  TFuncCallExpr;
begin
  Prog := ParseSrc(SrcWithFunc);
  try
    Assign := TAssignment(Prog.Block.Stmts[0]);
    FCall  := TFuncCallExpr(Assign.Expr);
    AssertEquals('two args', 2, FCall.Args.Count);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic tests                                                      }
{ ------------------------------------------------------------------ }

procedure TProcFuncTests.TestSemantic_StandaloneProc_Resolves;
begin
  AnalyseSrc(SrcWithProc).Free();
end;

procedure TProcFuncTests.TestSemantic_StandaloneFunc_Resolves;
begin
  AnalyseSrc(SrcWithFunc).Free();
end;

procedure TProcFuncTests.TestSemantic_ProcCall_WrongArgCount_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var N: Int;
        procedure Foo(X: Int);
        begin
          WriteLn(X)
        end;
        begin
          Foo(1, 2)
        end.
        ''');
end;

procedure TProcFuncTests.TestSemantic_ProcCall_ArgTypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var N: Int;
        procedure Foo(X: Int);
        begin
          WriteLn(X)
        end;
        begin
          Foo('not an int')
        end.
        ''');
end;

procedure TProcFuncTests.TestSemantic_FuncCall_ReturnsCorrectType;
var
  Prog:   TProgram;
  Assign: TAssignment;
begin
  Prog := AnalyseSrc(SrcWithFunc);
  try
    Assign := TAssignment(Prog.Block.Stmts[0]);
    AssertNotNull('expr has resolved type', Assign.Expr.ResolvedType);
    AssertEquals('return type is Integer',
      Ord(tyInteger), Ord(Assign.Expr.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TProcFuncTests.TestSemantic_StandaloneFunc_ResultVar_Available;
begin
  { Result := A + B inside the function body must not raise an error }
  AnalyseSrc(SrcWithFunc).Free();
end;

procedure TProcFuncTests.TestSemantic_UnknownProc_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        begin
          NoSuchProc(1)
        end.
        ''');
end;

procedure TProcFuncTests.TestSemantic_Proc_CanCallOtherProc;
begin
  AnalyseSrc(SrcTwoProcs).Free();
end;

{ ------------------------------------------------------------------ }
{ Code generation tests                                               }
{ ------------------------------------------------------------------ }

procedure TProcFuncTests.TestCodegen_NestedCapture_SpillsPastRegisters;
const
  Src = '''
    program P;
    procedure Outer;
    var A, B, C, D, E, F, G, H, I, J: Int;
      function Inner(K: Int): Int;
      begin Result := A + B + C + D + E + F + G + H + I + J + K end;
    begin
      A := 1; J := 10;
      WriteLn(Inner(1000))
    end;
    begin
      Outer()
    end.
    ''';
begin
  { the callee reads the seventh (x86-64) / ninth (arm64) capture pointer
    from the caller's outgoing area: x86-64 straight from the incoming slot
    at 16(%rbp), arm64 into its local slot after x7 }
  AssertEquals('captures past the registers come from the stack', '',
    AsmMissing(Src, #9'movq 16(%rbp), %rcx',
      #9'stur x7, [x29, #-64]'#10#9'ldr x9, [x29, #16]'));
end;

procedure TProcFuncTests.TestCodegen_CapturedRecordParams_ReachTheRecord;
const
  Src = '''
    program P;
    type TRec = record N: Int32; end;
    procedure Outer(var R: TRec; V: TRec; I: Int32);
      procedure Inner;
      begin
        WriteLn(R.N, V.N);
      end;
    begin
      Inner();
    end;
    var G: TRec;
    begin
      Outer(G, G, 1);
    end.
    ''';
begin
  AssertEquals('captured var record: _cap_ then one deref', '',
    AsmMissing(Src,
      #9'movq -16(%rbp), %rax' + #10 + #9'movq (%rax), %rax' + #10 +
        #9'movq %rax, -32(%rbp)',
      #9'ldur x9, [x29, #-16]' + #10 + #9'ldr x9, [x9]' + #10 +
        #9'mov x0, x9' + #10 + #9'ldrsw x0, [x0]'));
  AssertEquals('captured by-value record: the _cap_ value is its address', '',
    AsmMissing(Src,
      #9'movq -8(%rbp), %rax' + #10 + #9'movq (%rax), %rax' + #10 +
        #9'movq %rax, -24(%rbp)',
      #9'ldur x9, [x29, #-8]' + #10 + #9'mov x0, x9' + #10 +
        #9'ldrsw x0, [x0]'));
end;

procedure TProcFuncTests.TestCodegen_CapturedDynArray_ElementAndSetLength;
const
  Src = '''
    program P;
    type TDyn = array of Int;
    procedure Outer;
    var L: TDyn;
      procedure Inner;
      begin
        L[0] := 5;
        SetLength(L, 3);
      end;
    begin
      Inner();
    end;
    begin
      Outer();
    end.
    ''';
begin
  AssertEquals('element store through _cap_', '',
    AsmMissing(Src,
      #9'movq -8(%rbp), %rcx' + #10 + #9'movq (%rcx), %rcx' + #10 +
        #9'testq %rcx, %rcx',
      #9'ldur x0, [x29, #-8]' + #10 + #9'ldr x0, [x0]' + #10 +
        #9'ldr x1, [sp], #16'));
  AssertEquals('SetLength through _cap_', '',
    AsmMissing(Src,
      { the address the _cap_ slot holds, not the array }
      #9'movq -8(%rbp), %rdx' + #10 + #9'pushq %rdx' + #10 +
        #9'movl $3, %eax' + #10 + #9'popq %rdi',
      #9'ldur x0, [x29, #-8]' + #10 + #9'str x0, [sp, #-16]!' + #10 +
        #9'ldr x1, [sp, #16]'));
end;

procedure TProcFuncTests.TestCodegen_VarAndCapturedInterface_PairThroughPointer;
const
  Src = '''
    program P;
    type IFoo = interface function Get: Int; end;
    procedure Show(const F: IFoo); begin end;
    procedure Outer(var V: IFoo);
      procedure Inner; begin Show(V) end;
    begin
      Show(V); Inner();
    end;
    var G: IFoo;
    begin
      Outer(G);
    end.
    ''';
begin
  AssertEquals('the pair is read through the pointer', '',
    AsmMissing(Src,
      #9'movq -16(%rbp), %r11' + #10 + #9'movq (%r11), %rax' + #10 +
        #9'movq 8(%r11), %rcx',
      #9'ldur x9, [x29, #-8]' + #10 + #9'ldr x9, [x9]' + #10 +
        #9'ldp x0, x1, [x9]'));
end;

procedure TProcFuncTests.TestCodegen_CapturedMemberReceivers_NoGlobal;
const
  Src = '''
    program P;
    type
      IFoo = interface function Get(): Int; end;
      TKit = class F: IFoo; function Num(): Int; end;
      TRec = record F: IFoo; N: Int; function Num(): Int; end;
    function TKit.Num(): Int; begin Result := 1; end;
    function TRec.Num(): Int; begin Result := N; end;
    procedure Show(const F: IFoo); begin end;
    procedure Outer(var KV: TKit; var RV: TRec);
    var
      KL: TKit;
      procedure Inner();
      var
        L: IFoo;
      begin
        Show(KL.F);
        L := KV.F;
        Show(RV.F);
        WriteLn(KV.Num(), RV.Num());
      end;
    begin
      KL := KV;
      Inner();
    end;
    var
      GK: TKit;
      GR: TRec;
    begin
      GK := TKit.Create();
      Outer(GK, GR);
    end.
    ''';
var
  Code: string;
begin
  Code := GenAsm(Src, TargetX86_64);
  AssertEquals('the local object is not read as a global', -1,
    Pos(#9'movq KL(%rip)', Code));
  AssertEquals('the var object is not read as a global', -1,
    Pos(#9'movq KV(%rip)', Code));
  AssertEquals('the var record is not read as a global', -1,
    Pos(#9'movq RV(%rip)', Code));
end;

procedure TProcFuncTests.TestCodegen_OverflowingMethodCall_NilClosureIsAPair;
const
  Src = '''
    program P;
    type
      TConv = reference to function(A: Int): Int;
      TK = class
        procedure M(A, B, D, E, F: Int; const C: TConv);
      end;
    procedure TK.M(A, B, D, E, F: Int; const C: TConv); begin end;
    var K: TK;
    begin
      K := TK.Create();
      K.M(1, 2, 3, 4, 5, nil);
    end.
    ''';
var
  Code: string;
begin
  Code := GenAsm(Src, TargetX86_64);
  AssertTrue('a zeroed pair is built for nil',
    Pos(#9'movq $0, (%rax)' + #10 + #9'movq $0, 8(%rax)' + #10 +
      #9'movq %rax, 48(%rsp)', Code) >= 0);
end;

{ BUG-20261222-pointer-cast-transient-leak on x86-64 (the e2e test runs the
  native backend of the host only): the reference Get() and MakeObj()
  return is parked for the statement end's release, not dropped. }
{ A loop condition holding a cast or subscript of a call result flushes the
  parked operand before it branches: the fused branch skipped the flush, so
  x86-64 leaked the string once per iteration
  (BUG-20261223-x86-loop-condition-parked-leak). }
procedure TProcFuncTests.TestCodegen_LoopConditionParkedOperand_FlushedX86;
const
  Src = '''
    program P;
    var
      GS: string;
      I: Int;
    function BorrowS(): string;
    begin
      Result := GS;
    end;
    begin
      I := 0;
      while (Pointer(BorrowS()) <> nil) and (I < 50) do
        I := I + 1;
      while (BorrowS()[0] = 'a') and (I < 100) do
        I := I + 1;
    end.
    ''';

  { The text of ACode from the first AFrom after AStart to the AUntil after
    that. }
  function Between(const ACode, AFrom, AUntil: string; AStart: Int): string;
  var
    A, B: Int;
  begin
    A := Pos(AFrom, Copy(ACode, AStart, Length(ACode)));
    AssertTrue(AFrom + ' found', A >= 0);
    A := A + AStart;
    B := Pos(AUntil, Copy(ACode, A, Length(ACode)));
    AssertTrue(AUntil + ' found', B >= 0);
    Result := Copy(ACode, A, B);
  end;

var
  Code, Loop: string;
begin
  Code := GenAsm(Src, TargetX86_64);
  Loop := Between(Code, 'callq BorrowS', 'jne .Lwbody', 0);
  AssertTrue('the Pointer cast is released before the branch: ' + Loop,
    Pos('callq _StringRelease', Loop) >= 0);
  Loop := Between(Code, 'callq BorrowS',  'jne .Lwbody',
    Pos('jne .Lwbody', Code) + 1);
  AssertTrue('the subscripted string is released before the branch: ' + Loop,
    Pos('callq _StringRelease', Loop) >= 0);
end;

{ A loop condition reading a field that is not an object off a call
  result -- Mk().N < I -- releases the object before it branches: the
  fused branch skipped the flush, and x86-64 leaked one object per pass. }
procedure TProcFuncTests.TestCodegen_LoopConditionFieldOfTransient_FlushedX86;
const
  Src = '''
    program P;
    type
      TObj = class
        N: Int8;
      end;
    var
      I: Int;
    function Mk(): TObj;
    begin
      Result := TObj.Create();
    end;
    begin
      I := 0;
      while Mk().N < I do
        I := I - 1;
    end.
    ''';
var
  Code, Loop: string;
  A, B: Int;
begin
  Code := GenAsm(Src, TargetX86_64);
  A := Pos('callq Mk', Code);
  AssertTrue('Mk called', A >= 0);
  B := Pos(' .Lwbody', Copy(Code, A, Length(Code)));
  AssertTrue('the loop branches', B >= 0);
  Loop := Copy(Code, A, B);
  AssertTrue('the object is released before the branch: ' + Loop,
    Pos('callq _ClassRelease', Loop) >= 0);
end;

procedure TProcFuncTests.TestCodegen_PointerCastOfCallResult_ReleasedX86;
const
  Src = '''
    program P;
    type
      TObj = class
      end;
    var
      GLive: string;
    function Get(): string;
    begin
      Result := GLive;
    end;
    function MakeObj(): TObj;
    begin
      Result := TObj.Create();
    end;
    procedure Use(P: Pointer);
    begin
    end;
    begin
      Use(Pointer(Get()));
      Use(PChar(Get()));
      Use(Pointer(MakeObj()));
    end.
    ''';
var
  Code, Rest: string;
  Parked: string;
  N: Int;
begin
  Code := GenAsm(Src, TargetX86_64);
  Parked := #10#9'movq %rax, _pendrel.n0(%rip)';
  AssertTrue('Pointer(Get()) parks the string',
    Pos('callq Get' + Parked + #10'.Lunw_rl', Code) >= 0);
  N := 0;
  Rest := Code;
  while Pos('callq Get' + Parked, Rest) >= 0 do
  begin
    N := N + 1;
    Rest := Copy(Rest, Pos('callq Get' + Parked, Rest) + 9, Length(Rest));
  end;
  AssertEquals('PChar(Get()) parks the string too', 2, N);
  AssertTrue('Pointer(MakeObj()) parks the object',
    Pos('callq MakeObj' + Parked, Code) >= 0);
  AssertTrue('the object is released',
    Pos('callq _ClassRelease', Code) >= 0);
end;

initialization
  RegisterTest(TProcFuncTests);

end.
