{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.charcast;

{ Integer casts of single-character string literals.

  Regression guard for the 2026-07-15 bug: Byte(',') compiled silently
  but reinterpreted the string literal's POINTER, yielding garbage
  (observed 204) instead of the character code 44.  The rule now:

    - Byte('x') / Word('x') / Integer('x') / ... on a SINGLE-character
      string literal folds to the character's code, same as Ord('x').
    - A multi-character (or empty) literal in an integer cast is a
      semantic error — there is no meaningful numeric value.

  Coverage: IR unit tests (fold produces a 'copy <ord>' constant, no
  string global) + semantic error cases + an e2e run on all backends. }

interface

uses
  blaise.testing, cp.test.e2e.base,
  uLexer, uParser, uAST, uSymbolTable, uSemantic;

type
  TCharCastTests = class(TTestCase)
  private
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
  published
    procedure TestSemantic_ByteCastMultiCharLiteral_RaisesError;
    procedure TestSemantic_ByteCastEmptyLiteral_RaisesError;
    { ADR-0148: a one-byte literal as a case label or set element }
    procedure TestSemantic_CaseLabelOnSubscript_CoercesToOrd;
    procedure TestSemantic_CaseRangeLabelOnSubscript_CoercesToOrd;
    procedure TestSemantic_CaseLabelOnByteVar_Accepted;
    procedure TestSemantic_CaseLabelMultiByte_RaisesError;
    procedure TestSemantic_CaseLabelOnEnumSelector_RaisesError;
    procedure TestSemantic_SetElementsOnSubscript_Accepted;
    procedure TestSemantic_SetRangeOnSubscript_Accepted;
    procedure TestSemantic_SetOfByteAssignedCharRange_Accepted;
    procedure TestSemantic_SetElementMultiByte_RaisesError;
    procedure TestSemantic_ByteVarComparedWithLiteral_Accepted;
  end;

  [Threaded]
  TCharCastE2ETests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_IntCastsOfCharLiterals_PrintOrdValues;
    procedure TestRun_CharLiteralCaseLabels_MatchBytes;
    procedure TestRun_CharLiteralSetElements_MatchBytes;
  end;

implementation

const
  LE = #10;

function TCharCastTests.AnalyseSrc(const ASrc: string): TProgram;
var
  L: TLexer;
  P: TParser;
  A: TSemanticAnalyser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free();
    L.Free();
  end;
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Result);
  finally
    A.Free();
  end;
end;

procedure TCharCastTests.AnalyseExpectError(const ASrc: string);
var
  Prog: TProgram;
begin
  try
    Prog := Self.AnalyseSrc(ASrc);
    Prog.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do ; { expected }
  end;
end;

procedure TCharCastTests.TestSemantic_ByteCastMultiCharLiteral_RaisesError;
begin
  Self.AnalyseExpectError(
    '''
        program P;
        var B: Byte;
        begin
          B := Byte('ab')
        end.
        ''');
end;

procedure TCharCastTests.TestSemantic_ByteCastEmptyLiteral_RaisesError;
begin
  Self.AnalyseExpectError(
    '''
        program P;
        var B: Byte;
        begin
          B := Byte('')
        end.
        ''');
end;

{ The first label of the first branch of the program's first case
  statement. }
function FirstCaseLabel(AProg: TProgram): TASTExpr;
var
  I: Int;
  S: TASTStmt;
begin
  Result := nil;
  for I := 0 to AProg.Block.Stmts.Count - 1 do
  begin
    S := TASTStmt(AProg.Block.Stmts.Items[I]);
    if S is TCaseStmt then
      Exit(TASTExpr(TCaseBranch(TCaseStmt(S).Branches.Items[0]).Values.Items[0]));
  end;
end;

procedure TCharCastTests.TestSemantic_CaseLabelOnSubscript_CoercesToOrd;
var
  Prog: TProgram;
  Lbl: TASTExpr;
begin
  Prog := Self.AnalyseSrc(
    '''
        program P;
        var S: string;
        begin
          S := 'C#4';
          case S[1] of
            '#': WriteLn('sharp');
            'b': WriteLn('flat');
          end
        end.
        ''');
  Lbl := FirstCaseLabel(Prog);
  AssertTrue('label is a string literal', Lbl is TStringLiteral);
  AssertTrue('label coerced to its code', TStringLiteral(Lbl).IsCharCoerce);
  AssertEquals('code of #', 35, TStringLiteral(Lbl).CharOrdValue);
end;

procedure TCharCastTests.TestSemantic_CaseRangeLabelOnSubscript_CoercesToOrd;
var
  Prog: TProgram;
  Lbl: TASTExpr;
begin
  Prog := Self.AnalyseSrc(
    '''
        program P;
        var S: string;
        begin
          S := 'abc';
          case S[0] of
            'a'..'z': WriteLn('lower');
          else
            WriteLn('other');
          end
        end.
        ''');
  Lbl := FirstCaseLabel(Prog);
  AssertTrue('label is a range', Lbl is TSetRangeExpr);
  AssertTrue('low bound coerced',
    TStringLiteral(TSetRangeExpr(Lbl).LowExpr).IsCharCoerce);
  AssertEquals('high bound code', 122,
    TStringLiteral(TSetRangeExpr(Lbl).HighExpr).CharOrdValue);
end;

procedure TCharCastTests.TestSemantic_CaseLabelOnByteVar_Accepted;
var
  Prog: TProgram;
begin
  Prog := Self.AnalyseSrc(
    '''
        program P;
        var B: Byte;
        begin
          B := 48;
          case B of
            '0'..'9': WriteLn('digit');
            '-': WriteLn('minus');
          end
        end.
        ''');
  AssertTrue('analysed', Prog <> nil);
end;

procedure TCharCastTests.TestSemantic_CaseLabelMultiByte_RaisesError;
begin
  Self.AnalyseExpectError(
    '''
        program P;
        var S: string;
        begin
          S := 'x';
          case S[0] of
            'ab': WriteLn('two');
          end
        end.
        ''');
end;

procedure TCharCastTests.TestSemantic_CaseLabelOnEnumSelector_RaisesError;
begin
  Self.AnalyseExpectError(
    '''
        program P;
        type TColour = (Red, Green);
        var C: TColour;
        begin
          C := Red;
          case C of
            'a': WriteLn('a');
          end
        end.
        ''');
end;

procedure TCharCastTests.TestSemantic_SetElementsOnSubscript_Accepted;
var
  Prog: TProgram;
begin
  Prog := Self.AnalyseSrc(
    '''
        program P;
        var S: string;
        begin
          S := 'C#4';
          if S[1] in ['#', 'b'] then WriteLn('accidental')
        end.
        ''');
  AssertTrue('analysed', Prog <> nil);
end;

procedure TCharCastTests.TestSemantic_SetRangeOnSubscript_Accepted;
var
  Prog: TProgram;
begin
  Prog := Self.AnalyseSrc(
    '''
        program P;
        var S: string;
        begin
          S := 'a1';
          if S[0] in ['a'..'z', 'A'..'Z', '_'] then WriteLn('ident')
        end.
        ''');
  AssertTrue('analysed', Prog <> nil);
end;

procedure TCharCastTests.TestSemantic_SetOfByteAssignedCharRange_Accepted;
var
  Prog: TProgram;
begin
  Prog := Self.AnalyseSrc(
    '''
        program P;
        var Digits: set of Byte;
        begin
          Digits := ['0'..'9'];
          if 55 in Digits then WriteLn('seven')
        end.
        ''');
  AssertTrue('analysed', Prog <> nil);
end;

procedure TCharCastTests.TestSemantic_SetElementMultiByte_RaisesError;
begin
  Self.AnalyseExpectError(
    '''
        program P;
        var S: string;
        begin
          S := 'x';
          if S[0] in ['xy'] then WriteLn('no')
        end.
        ''');
end;

procedure TCharCastTests.TestSemantic_ByteVarComparedWithLiteral_Accepted;
var
  Prog: TProgram;
begin
  Prog := Self.AnalyseSrc(
    '''
        program P;
        var B: Byte;
        begin
          B := 35;
          if B = '#' then WriteLn('sharp')
        end.
        ''');
  AssertTrue('analysed', Prog <> nil);
end;

{ -------------- e2e -------------- }

procedure TCharCastE2ETests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-charcast');
end;

procedure TCharCastE2ETests.TestRun_IntCastsOfCharLiterals_PrintOrdValues;
const
  Src =
    '''
        program P;
        var B: Byte; W: UInt16; N: Int64; C: UInt32;
        begin
          B := Byte(',');
          W := UInt16('A');
          N := Int64(':');
          C := UInt32('/');
          WriteLn(B);
          WriteLn(W);
          WriteLn(N);
          WriteLn(C)
        end.
        ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '44' + LE + '65' + LE + '58' + LE + '47' + LE, 0);
end;

procedure TCharCastE2ETests.TestRun_CharLiteralCaseLabels_MatchBytes;
const
  Src =
    '''
        program P;

        function Classify(const S: string; I: Int): string;
        begin
          case S[I] of
            '#': Result := 'sharp';
            'b': Result := 'flat';
            '0'..'9': Result := 'digit';
            'A'..'G', 'a', 'c'..'g': Result := 'note';
          else
            Result := 'other';
          end;
        end;

        var
          B: Byte;
        begin
          WriteLn(Classify('C#4', 0));
          WriteLn(Classify('C#4', 1));
          WriteLn(Classify('C#4', 2));
          WriteLn(Classify('Eb', 1));
          WriteLn(Classify('?', 0));
          B := 45;
          case B of
            '-': WriteLn('minus');
          else
            WriteLn('not minus');
          end;
          if B = '-' then WriteLn('byte compares')
        end.
        ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'note' + LE + 'sharp' + LE + 'digit' + LE + 'flat' + LE +
    'other' + LE + 'minus' + LE + 'byte compares' + LE, 0);
end;

procedure TCharCastE2ETests.TestRun_CharLiteralSetElements_MatchBytes;
const
  Src =
    '''
        program P;
        var
          S: string;
          I: Int;
          Digits: set of Byte;
        begin
          S := 'aZ_9 é';
          Digits := ['0'..'9'];
          for I := 0 to Length(S) - 1 do
            if S[I] in ['a'..'z', 'A'..'Z', '_'] then
              Write('w')
            else if S[I] in Digits then
              Write('d')
            else if S[I] in [' ', '-'] then
              Write('s')
            else
              Write('?');
          WriteLn()
        end.
        ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'wwwds??' + LE, 0);
end;

initialization
  RegisterTest(TCharCastTests);
  RegisterTest(TCharCastE2ETests);

end.
