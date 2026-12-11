{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Migration.Output;

{ The analyser's output: the summary line, the rule list (--rules) and the
  Markdown report (--report). }

interface

uses
  SysUtils, StrUtils, Generics.Collections, Migration.Findings,
  Migration.Catalogue;

{ "N finding(s) in F of T file(s): a fix, b review, c redesign" }
function SummaryLine(AReport: TMigrationReport; AFilesWithFindings,
  AFiles: Int): string;

{ One line per rule: identifier, kinds, title and the porting guide chapter
  and section. }
function RulesText: string;

{ The Markdown report.  AFixed is the number of 'fix' findings applied by
  --fix (0 without it); applied fixes are counted, not listed.  With
  AGuideUrl, the URL of the porting guide's HTML page, each rule's guide
  reference links to its section. }
function MarkdownReport(AReport: TMigrationReport; AFiles: TList<string>;
  AFixed: Int; const AGuideUrl: string): string;

implementation

function SummaryLine(AReport: TMigrationReport; AFilesWithFindings,
  AFiles: Int): string;
begin
  Result := Format('%d finding(s) in %d of %d file(s): %d fix, %d review, ' +
    '%d redesign', [AReport.Count(), AFilesWithFindings, AFiles,
    AReport.CountOf(fkFix), AReport.CountOf(fkReview),
    AReport.CountOf(fkRedesign)]);
end;

function RulesText: string;
var
  I: Int;
  R: TRuleInfo;
begin
  Result := '';
  for I := 0 to RuleCount() - 1 do
  begin
    R := RuleAt(I);
    Result := Result + Format('%-16s %-16s %s (porting guide: %s)',
      [R.Id, R.Kinds, R.Title, R.GuideRef()]) + LineEnding;
  end;
end;

{ Markdown table cells: a '|' would end the cell. }
function Cell(const S: string): string;
begin
  Result := ReplaceAll(S, '|', '\|');
end;

function MarkdownReport(AReport: TMigrationReport; AFiles: TList<string>;
  AFixed: Int; const AGuideUrl: string): string;
var
  I, J, N, Shown: Int;
  R: TRuleInfo;
  F: TMigrationFinding;
  S: string;
begin
  S := '# Migration report' + LineEnding + LineEnding;
  S := S + Format('%d file(s) analysed.  ', [AFiles.Count]);
  if AFixed > 0 then
    S := S + Format('%d change(s) applied by `--fix`.  ', [AFixed]);
  S := S + Format('%d finding(s) to work through: %d review, %d redesign.',
    [AReport.Count(), AReport.CountOf(fkReview),
     AReport.CountOf(fkRedesign)]) + LineEnding + LineEnding;
  S := S + '* **fix**: the rewrite keeps the meaning; `blaise-migrate --fix` ' +
    'makes it.' + LineEnding +
    '* **review**: the message gives the rewrite to consider; the code ' +
    'decides.' + LineEnding +
    '* **redesign**: the Blaise library has a different model; the message ' +
    'names it.' + LineEnding + LineEnding;

  S := S + '## Rules' + LineEnding + LineEnding;
  S := S + '| Rule | Title | Findings | Porting guide |' + LineEnding;
  S := S + '|------|-------|---------:|---------------|' + LineEnding;
  for I := 0 to RuleCount() - 1 do
  begin
    R := RuleAt(I);
    N := AReport.CountRule(R.Id);
    if N > 0 then
      S := S + Format('| %s | %s | %d | %s |', [R.Id, Cell(R.Title), N,
        Cell(R.GuideLink(AGuideUrl))]) + LineEnding;
  end;
  S := S + LineEnding;

  for I := 0 to AFiles.Count - 1 do
  begin
    Shown := 0;
    for J := 0 to AReport.Count() - 1 do
    begin
      F := AReport[J];
      if (F.FileName <> AFiles[I]) or ((AFixed > 0) and (F.Kind = fkFix) and
         (F.Edits.Count > 0)) then
        Continue;
      if Shown = 0 then
      begin
        S := S + '## ' + AFiles[I] + LineEnding + LineEnding;
        S := S + '| Line | Col | Rule | Kind | Message |' + LineEnding;
        S := S + '|-----:|----:|------|------|---------|' + LineEnding;
      end;
      S := S + Format('| %d | %d | %s | %s | %s |', [F.Line, F.Col, F.RuleId,
        KindName(F.Kind), Cell(F.Message)]) + LineEnding;
      Inc(Shown);
    end;
    if Shown > 0 then
      S := S + LineEnding;
  end;
  Result := S;
end;

end.
