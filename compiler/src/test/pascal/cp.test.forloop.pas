{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.forloop;

{ Tests for for-loop: to and downto forms. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TForTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
    { The semantic error ASrc raises, or '' when it raises none. }
    function SemanticErrorOf(const ASrc: string): string;
    procedure AssertCounterWriteRejected(const ASrc: string);
  published
    { ------------------------------------------------------------------ }
    { Lexer                                                                }
    { ------------------------------------------------------------------ }
    procedure TestLexer_For_Keyword;
    { a constant known not to be negative costs a UInt64 comparison nothing }
    procedure TestUInt64Compare_ClampsOnlyWhatMayBeNegative;
    procedure TestLexer_To_Keyword;
    procedure TestLexer_Downto_Keyword;

    { ------------------------------------------------------------------ }
    { Parser                                                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_For_IsTForStmt;
    procedure TestParse_For_VarName;
    procedure TestParse_For_IsUpward;
    procedure TestParse_Downto_IsDownward;
    procedure TestParse_For_StartIsIntLiteral;
    procedure TestParse_For_EndIsIntLiteral;
    procedure TestParse_For_BodyIsAssignment;
    procedure TestParse_For_CompoundBody;

    { ------------------------------------------------------------------ }
    { Semantic                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_For_Upward_OK;
    procedure TestSemantic_For_Downto_OK;
    procedure TestSemantic_For_NonOrdinalVar_RaisesError;
    procedure TestSemantic_For_StartTypeMismatch_RaisesError;
    procedure TestSemantic_For_EndTypeMismatch_RaisesError;
    { D6 (type standardisation): `downto 0` over an unsigned counter from a
      computed unsigned start wraps when N - 1 is taken of 0, and the loop
      then runs High(T) + 1 times; a signed start of -1 makes it empty }
    procedure TestSemantic_ForDownto0_UnsignedVar_Warns;
    procedure TestSemantic_ForDownto0_ConstStart_NoWarning;
    procedure TestSemantic_ForDownto0_SignedStart_NoWarning;
    procedure TestSemantic_ForDownto0_SignedVar_NoWarning;
    procedure TestSemantic_ForTo0_UnsignedVar_NoWarning;
    procedure TestSemantic_ForDownto1_UnsignedVar_NoWarning;
    { The body cannot write the counter (docs/language-rationale.adoc, "The
      Counted for Loop's Counter"): an assignment, Inc/Dec, a var or out
      argument, its address, a nested for or for-in reusing it, or a closure
      made in the body assigning it, is an error. }
    procedure TestSemantic_For_AssignCounterInBody_RaisesError;
    procedure TestSemantic_For_IncCounterInBody_RaisesError;
    procedure TestSemantic_For_CounterAsVarArg_RaisesError;
    procedure TestSemantic_For_CounterAsOutArg_RaisesError;
    procedure TestSemantic_For_AddressOfCounter_RaisesError;
    procedure TestSemantic_For_NestedForReusesCounter_RaisesError;
    procedure TestSemantic_For_NestedForInReusesCounter_RaisesError;
    procedure TestSemantic_For_ClosureInBodyAssignsCounter_RaisesError;
    { Reading the counter, passing it by value, assigning it after the loop
      and a later loop reusing it are all allowed. }
    procedure TestSemantic_For_CounterReadAndReusedAfterLoop_OK;
    { Exit(V) in a loop whose counter is Result assigns V as the routine
      leaves, so the loop never steps again: allowed.  It was rejected as
      an assignment to the counter (blaise-guard's SkipTypeParams). }
    procedure TestSemantic_For_ExitValueWithResultCounter_OK;
    { a plain assignment to a Result counter is still rejected }
    procedure TestSemantic_For_AssignResultCounterInBody_RaisesError;

    { ------------------------------------------------------------------ }
    { Codegen                                                              }
    { ------------------------------------------------------------------ }
    { the loop leaves when the counter EQUALS the end, tested before the
      step, so the loop ends even when the end is High(T) (GH #237) }
    procedure TestCodegen_For_ExitTestBeforeStep;
    { an unsigned counter's entry guard compares unsigned }
    procedure TestCodegen_For_UnsignedCounter_UnsignedGuard;
    { an Int8 global counter is stored at its declared width, not the
      start expression's (a literal start made it a 4-byte store) }
    procedure TestCodegen_For_Int8GlobalCounter_ByteStore;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TForTests.ParseSrc(const ASrc: string): TProgram;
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

function TForTests.AnalyseSrc(const ASrc: string): TProgram;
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

procedure TForTests.AnalyseExpectError(const ASrc: string);
var Prog: TProgram;
begin
  try
    Prog := AnalyseSrc(ASrc);
    Prog.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do ;
  end;
end;

function TForTests.SemanticErrorOf(const ASrc: string): string;
var Prog: TProgram;
begin
  Result := '';
  try
    Prog := AnalyseSrc(ASrc);
    Prog.Free();
  except
    on E: ESemanticError do
      Result := E.Message;
  end;
end;

procedure TForTests.AssertCounterWriteRejected(const ASrc: string);
var
  Msg: string;
begin
  Msg := SemanticErrorOf(ASrc);
  AssertTrue('a write to the counter is rejected: [' + Msg + ']',
    Pos('counter of the enclosing for loop', Msg) >= 0);
end;

{ ------------------------------------------------------------------ }
{ Shared source snippets                                               }
{ ------------------------------------------------------------------ }

const
  SrcForUpward =
    '''
        program P;
        var I: Int;
        var S: Int;
        begin
          S := 0;
          for I := 1 to 5 do
            S := S + I
        end.
        ''';

  SrcForDownto =
    '''
        program P;
        var I: Int;
        var S: Int;
        begin
          S := 0;
          for I := 5 downto 1 do
            S := S + I
        end.
        ''';

  SrcForCompound =
    '''
        program P;
        var I: Int;
        var S: Int;
        begin
          S := 0;
          for I := 1 to 3 do
          begin
            S := S + I;
            S := S + 1
          end
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Lexer tests                                                          }
{ ------------------------------------------------------------------ }

procedure TForTests.TestLexer_For_Keyword;
var L: TLexer; T: TToken;
begin
  L := TLexer.Create('for');
  try
    T := L.Next();
    AssertEquals('for token', Ord(tkFor), Ord(T.Kind));
  finally L.Free(); end;
end;

procedure TForTests.TestLexer_To_Keyword;
var L: TLexer; T: TToken;
begin
  L := TLexer.Create('to');
  try
    T := L.Next();
    AssertEquals('to token', Ord(tkTo), Ord(T.Kind));
  finally L.Free(); end;
end;

procedure TForTests.TestLexer_Downto_Keyword;
var L: TLexer; T: TToken;
begin
  L := TLexer.Create('downto');
  try
    T := L.Next();
    AssertEquals('downto token', Ord(tkDownto), Ord(T.Kind));
  finally L.Free(); end;
end;

{ ------------------------------------------------------------------ }
{ Parser tests                                                         }
{ ------------------------------------------------------------------ }

procedure TForTests.TestParse_For_IsTForStmt;
var Prog: TProgram;
begin
  Prog := ParseSrc(SrcForUpward);
  try
    { second stmt (index 1): for I := 1 to 5 do ... }
    AssertTrue('stmt is TForStmt', Prog.Block.Stmts[1] is TForStmt);
  finally Prog.Free(); end;
end;

procedure TForTests.TestParse_For_VarName;
var Prog: TProgram; FS: TForStmt;
begin
  Prog := ParseSrc(SrcForUpward);
  try
    FS := TForStmt(Prog.Block.Stmts[1]);
    AssertEquals('loop var is I', 'I', FS.VarName);
  finally Prog.Free(); end;
end;

procedure TForTests.TestParse_For_IsUpward;
var Prog: TProgram; FS: TForStmt;
begin
  Prog := ParseSrc(SrcForUpward);
  try
    FS := TForStmt(Prog.Block.Stmts[1]);
    AssertFalse('to loop: IsDownTo is False', FS.IsDownTo);
  finally Prog.Free(); end;
end;

procedure TForTests.TestParse_Downto_IsDownward;
var Prog: TProgram; FS: TForStmt;
begin
  Prog := ParseSrc(SrcForDownto);
  try
    FS := TForStmt(Prog.Block.Stmts[1]);
    AssertTrue('downto loop: IsDownTo is True', FS.IsDownTo);
  finally Prog.Free(); end;
end;

procedure TForTests.TestParse_For_StartIsIntLiteral;
var Prog: TProgram; FS: TForStmt;
begin
  Prog := ParseSrc(SrcForUpward);
  try
    FS := TForStmt(Prog.Block.Stmts[1]);
    AssertTrue('start is TIntLiteral', FS.StartExpr is TIntLiteral);
    AssertEquals('start value = 1', 1, TIntLiteral(FS.StartExpr).Value);
  finally Prog.Free(); end;
end;

procedure TForTests.TestParse_For_EndIsIntLiteral;
var Prog: TProgram; FS: TForStmt;
begin
  Prog := ParseSrc(SrcForUpward);
  try
    FS := TForStmt(Prog.Block.Stmts[1]);
    AssertTrue('end is TIntLiteral', FS.EndExpr is TIntLiteral);
    AssertEquals('end value = 5', 5, TIntLiteral(FS.EndExpr).Value);
  finally Prog.Free(); end;
end;

procedure TForTests.TestParse_For_BodyIsAssignment;
var Prog: TProgram; FS: TForStmt;
begin
  Prog := ParseSrc(SrcForUpward);
  try
    FS := TForStmt(Prog.Block.Stmts[1]);
    AssertTrue('body is TAssignment', FS.Body is TAssignment);
  finally Prog.Free(); end;
end;

procedure TForTests.TestParse_For_CompoundBody;
var Prog: TProgram; FS: TForStmt;
begin
  Prog := ParseSrc(SrcForCompound);
  try
    FS := TForStmt(Prog.Block.Stmts[1]);
    AssertTrue('body is TCompoundStmt', FS.Body is TCompoundStmt);
    AssertEquals('compound body has 2 stmts', 2,
      TCompoundStmt(FS.Body).Stmts.Count);
  finally Prog.Free(); end;
end;

{ ------------------------------------------------------------------ }
{ Semantic tests                                                       }
{ ------------------------------------------------------------------ }

procedure TForTests.TestSemantic_For_Upward_OK;
begin
  AnalyseSrc(SrcForUpward).Free();
end;

procedure TForTests.TestSemantic_For_Downto_OK;
begin
  AnalyseSrc(SrcForDownto).Free();
end;

procedure TForTests.TestSemantic_For_AssignCounterInBody_RaisesError;
begin
  AssertCounterWriteRejected(
    '''
        program P;
        var I: Int;
        begin
          for I := 1 to 5 do
            I := I + 1
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_IncCounterInBody_RaisesError;
begin
  AssertCounterWriteRejected(
    '''
        program P;
        procedure Run();
        var I: Int;
        begin
          for I := 10 downto 1 do
            Dec(I)
        end;
        begin
          Run()
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_CounterAsVarArg_RaisesError;
begin
  AssertCounterWriteRejected(
    '''
        program P;
        procedure Bump(var X: Int);
        begin
          X := X + 1
        end;
        var I: Int;
        begin
          for I := 1 to 5 do
            Bump(I)
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_CounterAsOutArg_RaisesError;
begin
  AssertCounterWriteRejected(
    '''
        program P;
        procedure Zero(out X: Int);
        begin
          X := 0
        end;
        var I: Int;
        begin
          for I := 1 to 5 do
            Zero(I)
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_AddressOfCounter_RaisesError;
begin
  AssertCounterWriteRejected(
    '''
        program P;
        var
          I: Int;
          Q: ^Int;
        begin
          for I := 1 to 5 do
            Q := @I
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_NestedForReusesCounter_RaisesError;
begin
  AssertCounterWriteRejected(
    '''
        program P;
        var I, S: Int;
        begin
          S := 0;
          for I := 1 to 5 do
            for I := 1 to 3 do
              S := S + I
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_NestedForInReusesCounter_RaisesError;
begin
  AssertCounterWriteRejected(
    '''
        program P;
        var
          I, S: Int;
          A: array[0..2] of Int;
        begin
          S := 0;
          for I := 1 to 5 do
            for I in A do
              S := S + I
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_ClosureInBodyAssignsCounter_RaisesError;
begin
  AssertCounterWriteRejected(
    '''
        program P;
        procedure Run();
        var
          I: Int;
          F: reference to procedure;
        begin
          for I := 1 to 5 do
            F := procedure begin I := 9 end
        end;
        begin
          Run()
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_CounterReadAndReusedAfterLoop_OK;
begin
  AssertEquals('no error', '', SemanticErrorOf(
    '''
        program P;
        procedure Show(X: Int);
        begin
          WriteLn(X)
        end;
        var I, S: Int;
        begin
          S := 0;
          for I := 1 to 5 do
          begin
            Inc(S, I);
            Show(I)
          end;
          I := I * 2;
          for I := I to 20 do
            S := S + I;
          WriteLn(S)
        end.
        '''));
end;

procedure TForTests.TestSemantic_For_ExitValueWithResultCounter_OK;
begin
  AssertEquals('no error', '', SemanticErrorOf(
    '''
        program P;
        function FirstAbove(const A: array of Int; ALimit: Int): Int;
        begin
          for Result := 0 to High(A) do
            if A[Result] > ALimit then
              Exit(Result + 100);
          Result := -1
        end;
        begin
          WriteLn(FirstAbove([1, 5, 9], 4))
        end.
        '''));
end;

procedure TForTests.TestSemantic_For_AssignResultCounterInBody_RaisesError;
var
  Msg: string;
begin
  Msg := SemanticErrorOf(
    '''
        program P;
        function Count(N: Int): Int;
        begin
          for Result := 0 to N do
            Result := Result + 1
        end;
        begin
          WriteLn(Count(3))
        end.
        ''');
  AssertTrue('rejected: ' + Msg, Pos('is the counter of the enclosing for loop', Msg) >= 0);
end;

procedure TForTests.TestSemantic_For_NonOrdinalVar_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var S: string;
        begin
          for S := 1 to 5 do
            S := S
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_StartTypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var I: Int;
        var S: string;
        begin
          for I := S to 5 do
            I := I
        end.
        ''');
end;

procedure TForTests.TestSemantic_For_EndTypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var I: Int;
        var S: string;
        begin
          for I := 1 to S do
            I := I
        end.
        ''');
end;

{ ------------------------------------------------------------------ }
{ Codegen tests                                                        }
{ ------------------------------------------------------------------ }

procedure TForTests.TestCodegen_For_ExitTestBeforeStep;
const
  Src = '''
    program P;
    var I: Int8; C: Int;
    begin
      for I := Low(Int8) to High(Int8) do
        C := C + 1;
    end.
    ''';
begin
  AssertEquals('equality exit', '',
    AsmMissing(Src, 'je .Lflast', 'b.eq Lflast'));
end;

procedure TForTests.TestCodegen_For_UnsignedCounter_UnsignedGuard;
const
  Src = '''
    program P;
    var U, Hi: UInt64; C: Int;
    begin
      Hi := 5;
      for U := 1 to Hi do
        C := C + 1;
    end.
    ''';
begin
  AssertEquals('unsigned entry guard', '',
    AsmMissing(Src, 'ja .Lfend', 'b.hi Lfend'));
end;

procedure TForTests.TestCodegen_For_Int8GlobalCounter_ByteStore;
const
  Src = '''
    program P;
    var I: Int8; C: Int;
    begin
      for I := 1 to 3 do
        C := C + 1;
    end.
    ''';
var
  Code: string;
begin
  Code := GenAsm(Src, TargetX86_64);
  AssertTrue('byte store of the counter', Pos('movb %al, I(%rip)', Code) >= 0);
  AssertTrue('no 4-byte store of the counter',
    Pos('movl %eax, I(%rip)', Code) < 0);
end;

const
  DowntoHead = 'program P; var U: UInt32; W: UInt16; N: UInt64; I, C: Int; ' +
    'begin C := 0; ';

procedure TForTests.TestSemantic_ForDownto0_UnsignedVar_Warns;
var
  W: string;
begin
  W := SemanticWarnings(DowntoHead + 'for U := N - 1 downto 0 do I := 1 end.');
  AssertTrue('warns: ' + W, Pos('unsigned', W) >= 0);
  AssertTrue('names the variable: ' + W, Pos(#39 + 'U' + #39, W) >= 0);
  W := SemanticWarnings(DowntoHead + 'for W := N downto 0 do I := 1 end.');
  AssertTrue('UInt16 as well: ' + W, Pos('unsigned', W) >= 0);
end;

procedure TForTests.TestSemantic_ForDownto0_ConstStart_NoWarning;
begin
  AssertEquals('a constant start cannot be negative', '',
    SemanticWarnings(DowntoHead + 'for U := 9 downto 0 do I := 1 end.'));
end;

procedure TForTests.TestSemantic_ForDownto0_SignedVar_NoWarning;
begin
  AssertEquals('', SemanticWarnings(DowntoHead +
    'for I := C - 1 downto 0 do C := 1 end.'));
end;

procedure TForTests.TestSemantic_ForTo0_UnsignedVar_NoWarning;
begin
  AssertEquals('', SemanticWarnings(DowntoHead +
    'for U := N to 0 do I := 1 end.'));
end;

procedure TForTests.TestSemantic_ForDownto1_UnsignedVar_NoWarning;
begin
  AssertEquals('', SemanticWarnings(DowntoHead +
    'for U := N downto 1 do I := 1 end.'));
end;

procedure TForTests.TestUInt64Compare_ClampsOnlyWhatMayBeNegative;

  function Code(const ACond, ATarget: string): string;
  begin
    Result := GenAsm('program P; const Two: Int32 = 2; ' +
      'var U: UInt64; I: Int32; B: Byte; ' +
      'begin if ' + ACond + ' then U := 1; end.', ATarget);
  end;

  procedure Check(const ACond: string; AClamps: Boolean);
  begin
    AssertEquals(ACond + ' on arm64', AClamps,
      Pos('asr x9, ', Code(ACond, TargetArm64)) >= 0);
    AssertEquals(ACond + ' on x86-64', AClamps,
      Pos('sarq $63', Code(ACond, TargetX86_64)) >= 0);
  end;

begin
  Check('U > I', True);
  Check('I = U', True);
  Check('U > 5', False);
  Check('U = Two', False);
  Check('Two < U', False);
  Check('U > B', False);
end;

procedure TForTests.TestSemantic_ForDownto0_SignedStart_NoWarning;
begin
  AssertEquals('a signed start of -1 makes the loop empty', '',
    SemanticWarnings(DowntoHead + 'for U := C - 1 downto 0 do I := 1 end.'));
end;

initialization
  RegisterTest(TForTests);

end.
