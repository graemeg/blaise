{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for the analyser's machinery: applying edits (order, overlap,
  merging, byte-exact output) and the token helpers the rules share. }

unit Migration.Engine.Tests;

interface

uses
  blaise.testing;

type
  TApplyEditsTests = class(TTestCase)
  published
    procedure TestEdits_AppliedRightToLeft;
    procedure TestOverlappingEdit_Dropped;
    procedure TestIdenticalEdits_AppliedOnce;
    procedure TestInsertBeforeReplaceAtSameOffset;
    procedure TestBytesOutsideEdits_Kept;
  end;

  TSourceTokensTests = class(TTestCase)
  published
    procedure TestCommentsAndStrings_NotCode;
    procedure TestDirectives_KeptApart;
    procedure TestOffsets_ZeroBased;
    procedure TestDeclaredNames;
    procedure TestUsesClauses_Items;
    procedure TestDeleteSpan_TakesSpaceBefore;
    procedure TestDeleteSpan_EmptiedLineGoes;
    procedure TestMatchClose;
  end;

  TReportTests = class(TTestCase)
  published
    procedure TestMarkdownReport_CountsAppliedAndRemaining;
    procedure TestMarkdownReport_GuideColumn_NamesChapterAndSection;
    procedure TestMarkdownReport_GuideUrl_LinksTheSection;
    procedure TestRulesText_NamesChapterAndSection;
  end;

implementation

uses
  SysUtils, Generics.Collections, Migration.Findings, Migration.Tokens,
  Migration.Fixes, Migration.Output;

const
  NL = #10;

function Edits3(A, B, C: TMigrationEdit): TList<TMigrationEdit>;
begin
  Result := TList<TMigrationEdit>.Create();
  if A <> nil then Result.Add(A);
  if B <> nil then Result.Add(B);
  if C <> nil then Result.Add(C);
end;

{ ---- ApplyEdits ---- }

procedure TApplyEditsTests.TestEdits_AppliedRightToLeft;
begin
  AssertEquals('two edits, given left to right', 'Int32 x; Float64 y',
    ApplyEdits('Integer x; Double y',
      Edits3(TMigrationEdit.Create(0, 7, 'Int32'),
        TMigrationEdit.Create(11, 6, 'Float64'), nil)));
end;

procedure TApplyEditsTests.TestOverlappingEdit_Dropped;
begin
  AssertEquals('of two overlapping edits the rightmost is kept', 'aYdef',
    ApplyEdits('abcdef',
      Edits3(TMigrationEdit.Create(0, 2, 'X'),
        TMigrationEdit.Create(1, 2, 'Y'), nil)));
end;

procedure TApplyEditsTests.TestIdenticalEdits_AppliedOnce;
begin
  AssertEquals('two findings adding the same unit add it once',
    'uses A, StrUtils;',
    ApplyEdits('uses A;',
      Edits3(TMigrationEdit.Create(6, 0, ', StrUtils'),
        TMigrationEdit.Create(6, 0, ', StrUtils'), nil)));
end;

procedure TApplyEditsTests.TestInsertBeforeReplaceAtSameOffset;
begin
  AssertEquals('insertion lands before the replaced text', '+NEWdef',
    ApplyEdits('abcdef',
      Edits3(TMigrationEdit.Create(0, 3, 'NEW'),
        TMigrationEdit.Create(0, 0, '+'), nil)));
end;

procedure TApplyEditsTests.TestBytesOutsideEdits_Kept;
begin
  AssertEquals('CR LF and tabs untouched', 'a'#13#10#9'Int32'#13#10,
    ApplyEdits('a'#13#10#9'Integer'#13#10,
      Edits3(TMigrationEdit.Create(4, 7, 'Int32'), nil, nil)));
end;

{ ---- TSourceTokens ---- }

procedure TSourceTokensTests.TestCommentsAndStrings_NotCode;
var
  T: TSourceTokens;
  I: Int;
  Words: string;
begin
  T := TSourceTokens.Create('A { B } // C' + NL + '(* D *) ''E'' F');
  Words := '';
  for I := 0 to T.Count() - 1 do
    if T[I].IsWord() then
      Words := Words + T[I].Upper;
  AssertEquals('only A and F are words', 'AF', Words);
  AssertEquals('the string is a token', 3, T.Count());
end;

procedure TSourceTokensTests.TestDirectives_KeptApart;
var
  T: TSourceTokens;
begin
  T := TSourceTokens.Create('uses {$IFDEF UNIX}cthreads,{$ENDIF} A;');
  AssertEquals('code tokens', 5, T.Count());
  AssertEquals('directives', 2, T.DirectiveCount());
  AssertEquals('directive name', 'IFDEF', T.Directive(0).DirectiveName());
  AssertEquals('directive argument', 'UNIX', T.Directive(0).DirectiveArg());
end;

procedure TSourceTokensTests.TestOffsets_ZeroBased;
var
  T: TSourceTokens;
begin
  T := TSourceTokens.Create('x :=' + NL + '  Integer;');
  AssertEquals('offset', 7, T[2].Offset);
  AssertEquals('line', 2, T[2].Line);
  AssertEquals('column', 3, T[2].Col);
  AssertEquals('text', 'Integer', T[2].Text);
end;

procedure TSourceTokensTests.TestDeclaredNames;
var
  T: TSourceTokens;
begin
  T := TSourceTokens.Create(
    'var Word, Other: string;' + NL +
    'const PathDelim = ''/'';' + NL +
    'procedure Pos(A: Int); begin end;' + NL +
    'procedure TFoo.Copy; begin end;' + NL +
    'begin X := Integer(Y); end.');
  AssertTrue('a variable in a list', T.Declares('WORD'));
  AssertTrue('the last variable', T.Declares('OTHER'));
  AssertTrue('a constant', T.Declares('PATHDELIM'));
  AssertTrue('a routine', T.Declares('POS'));
  AssertTrue('a parameter', T.Declares('A'));
  AssertTrue('a method', T.Declares('COPY'));
  AssertFalse('a type only used', T.Declares('INTEGER'));
  AssertFalse('a variable only used', T.Declares('Y'));
end;

procedure TSourceTokensTests.TestUsesClauses_Items;
var
  T: TSourceTokens;
  U: TUsesClause;
begin
  T := TSourceTokens.Create('unit U; interface uses SysUtils, ' +
    'Generics.Collections, Foo in ''foo.pas''; implementation uses fgl; end.');
  AssertEquals('two clauses', 2, T.UsesClauses.Count);
  U := T.UsesClauses[0];
  AssertEquals('three units', 3, U.Items.Count);
  AssertEquals('dotted name', 'GENERICS.COLLECTIONS', U.Items[1].Upper);
  AssertEquals('in-clause kept with the item', ';',
    T[U.Items[2].LastTok + 1].Text);
  AssertTrue('HasUnit is case-insensitive', T.HasUnit('fgl'));
  AssertFalse('HasUnit', T.HasUnit('StrUtils'));
end;

procedure TSourceTokensTests.TestDeleteSpan_TakesSpaceBefore;
var
  T: TSourceTokens;
  F: TMigrationFinding;
begin
  T := TSourceTokens.Create('procedure P; register; begin end;');
  F := TMigrationFinding.Create();
  T.DeleteSpan(F, 13, 22);
  AssertEquals('one space and the directive go', 'procedure P; begin end;',
    ApplyEdits(T.Source, F.Edits));
end;

procedure TSourceTokensTests.TestDeleteSpan_EmptiedLineGoes;
var
  T: TSourceTokens;
  F: TMigrationFinding;
begin
  T := TSourceTokens.Create('unit U;' + NL + '  {$mode objfpc}' + NL +
    'interface');
  F := TMigrationFinding.Create();
  T.DeleteSpan(F, 10, 24);
  AssertEquals('the whole line goes', 'unit U;' + NL + 'interface',
    ApplyEdits(T.Source, F.Edits));
end;

procedure TSourceTokensTests.TestMatchClose;
var
  T: TSourceTokens;
begin
  T := TSourceTokens.Create('F(A, G(B), [C]) + 1');
  AssertEquals('outer parenthesis', 12, T.MatchClose(1));
  AssertEquals('inner', 7, T.MatchClose(5));
  AssertEquals('not a bracket', -1, T.MatchClose(0));
end;

{ ---- the Markdown report ---- }

procedure TReportTests.TestMarkdownReport_CountsAppliedAndRemaining;
var
  R: TMigrationReport;
  Files: TList<string>;
  Text: string;
begin
  R := TMigrationReport.Create();
  R.Add('a.pas', 3, 5, 'MIG-CHAR', fkReview, 'Char');
  R.Add('a.pas', 9, 1, 'MIG-WITH', fkRedesign, 'with');
  Files := TList<string>.Create();
  Files.Add('a.pas');
  Text := MarkdownReport(R, Files, 7, '');
  AssertTrue('applied', Pos('7 change(s) applied by `--fix`', Text) >= 0);
  AssertTrue('remaining',
    Pos('2 finding(s) to work through: 1 review, 1 redesign.', Text) >= 0);
  AssertTrue('the file', Pos('a.pas', Text) >= 0);
end;

procedure TReportTests.TestMarkdownReport_GuideColumn_NamesChapterAndSection;
var
  R: TMigrationReport;
  Files: TList<string>;
  Text: string;
begin
  R := TMigrationReport.Create();
  R.Add('a.pas', 3, 5, 'MIG-CHAR', fkReview, 'Char');
  Files := TList<string>.Create();
  Files.Add('a.pas');
  Text := MarkdownReport(R, Files, 0, '');
  AssertTrue('chapter and section',
    Pos('| MIG-CHAR | No Char type | 1 | Ch. 3, Strings: No `Char` |',
    Text) >= 0);
end;

procedure TReportTests.TestMarkdownReport_GuideUrl_LinksTheSection;
var
  R: TMigrationReport;
  Files: TList<string>;
  Text: string;
begin
  R := TMigrationReport.Create();
  R.Add('a.pas', 3, 5, 'MIG-CHAR', fkReview, 'Char');
  Files := TList<string>.Create();
  Files.Add('a.pas');
  Text := MarkdownReport(R, Files, 0, 'guide.html');
  AssertTrue('a link to the section',
    Pos('[Ch. 3, Strings: No `Char`](guide.html#strings-no-char)', Text) >= 0);
end;

procedure TReportTests.TestRulesText_NamesChapterAndSection;
begin
  AssertTrue('the rule list gives the section',
    Pos('(porting guide: Ch. 3, Strings: No `Char`)', RulesText()) >= 0);
end;

initialization
  RegisterTest(TApplyEditsTests);
  RegisterTest(TSourceTokensTests);
  RegisterTest(TReportTests);

end.
