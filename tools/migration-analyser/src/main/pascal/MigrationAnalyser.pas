{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ blaise-migrate: report the FPC and Delphi constructs Blaise rejects or treats
  differently, with the Blaise replacement, and rewrite those whose meaning
  is unchanged (ADR-0146, docs/migration-analyser-design.adoc).

    blaise-migrate [--fix] [--report FILE [--guide-url URL]] [--quiet]
               <file-or-directory>...
    blaise-migrate --rules
    blaise-migrate compile-fix [--compiler PATH] [--unit-path DIR]... [--max N]
               <program.pas>

  A directory is scanned recursively for *.pas, *.pp, *.inc, *.lpr and
  *.dpr files.  Prints one line per finding
  (file:line:col: [RULE] kind: message) and a summary.  --fix applies the
  'fix' findings in place and prints what remains.  --report writes the
  remaining findings as Markdown, each rule with its porting guide chapter
  and section; --guide-url, the URL of the guide's HTML page, makes those
  links.  Exit code: 0 nothing
  left to change, 1 findings remain, 2 usage or I/O error. }

program MigrationAnalyser;

uses
  SysUtils, StrUtils, Classes, Generics.Collections, IO.Files, Migration.Findings,
  Migration.Rules, Migration.Fixes, Migration.Output, Migration.CompileFix;

procedure Usage;
begin
  WriteLn(StdErr, 'usage: blaise-migrate [--fix] [--report FILE ' +
    '[--guide-url URL]] [--quiet] <file-or-directory>...');
  WriteLn(StdErr, '       blaise-migrate --rules');
  WriteLn(StdErr, '       blaise-migrate compile-fix [--compiler PATH] ' +
    '[--unit-path DIR]... [--max N] <program.pas>');
  Halt(2);
end;

function IsPascalSource(const APath: string): Boolean;
var
  Ext: string;
begin
  Ext := LowerCase(ExtractFileExt(APath));
  Result := (Ext = '.pas') or (Ext = '.pp') or (Ext = '.inc') or
    (Ext = '.lpr') or (Ext = '.dpr');
end;

procedure CollectSources(const APath: string; AOut: TStringList);
var
  Found: TList<string>;
  I: Int;
begin
  if DirectoryExists(APath) then
  begin
    Found := FindFiles(APath, '*');
    for I := 0 to Found.Count - 1 do
      if IsPascalSource(Found[I]) then
        AOut.Add(Found[I]);
  end
  else
    AOut.Add(APath);
end;

{ The number of 'fix' findings in AReport that carry edits. }
function EditableFixes(AReport: TMigrationReport): Int;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to AReport.Count() - 1 do
    if (AReport[I].Kind = fkFix) and (AReport[I].Edits.Count > 0) then
      Inc(Result);
end;

{ Analyse one file into AReport; with AFix, rewrite it until no fix with an
  edit is left (overlapping edits take a second pass), then analyse what
  remains.  Returns the number of fixes applied. }
function AnalyseFile(const APath: string; AFix: Boolean;
  AReport: TMigrationReport): Int;
var
  Source, NewSource: string;
  Local: TMigrationReport;
  Pass, Applied, I: Int;
  F: TMigrationFinding;
begin
  Result := 0;
  Source := ReadFile(APath);
  Local := TMigrationReport.Create();
  AnalyseSource(Source, APath, Local);
  if AFix then
  begin
    Pass := 0;
    while (EditableFixes(Local) > 0) and (Pass < 5) do
    begin
      NewSource := FixSource(Source, APath, Local, Applied);
      if NewSource = Source then
        Break;
      Result := Result + Applied;
      Source := NewSource;
      Local := TMigrationReport.Create();
      AnalyseSource(Source, APath, Local);
      Inc(Pass);
    end;
    if Result > 0 then
      WriteFile(APath, Source);
  end;
  for I := 0 to Local.Count() - 1 do
  begin
    F := Local[I];
    AReport.Add(F.FileName, F.Line, F.Col, F.RuleId, F.Kind,
      F.Message).Edits := F.Edits;
  end;
end;

procedure RunAnalysis;
var
  Files: TStringList;
  FileList: TList<string>;
  Report: TMigrationReport;
  I, Before, WithFindings, Fixed: Int;
  DoFix, Quiet: Boolean;
  ReportPath, GuideUrl, Arg: string;
begin
  DoFix := False;
  Quiet := False;
  ReportPath := '';
  GuideUrl := '';
  Files := TStringList.Create();
  I := 1;
  while I <= ParamCount() do
  begin
    Arg := ParamStr(I);
    if Arg = '--fix' then
      DoFix := True
    else if Arg = '--quiet' then
      Quiet := True
    else if Arg = '--report' then
    begin
      Inc(I);
      if I > ParamCount() then
        Usage();
      ReportPath := ParamStr(I);
    end
    else if Arg = '--guide-url' then
    begin
      Inc(I);
      if I > ParamCount() then
        Usage();
      GuideUrl := ParamStr(I);
    end
    else if StartsStr('--', Arg) then
      Usage()
    else
      CollectSources(Arg, Files);
    Inc(I);
  end;
  if (Files.Count = 0) or ((GuideUrl <> '') and (ReportPath = '')) then
    Usage();
  Files.Sort();
  Report := TMigrationReport.Create();
  FileList := TList<string>.Create();
  WithFindings := 0;
  Fixed := 0;
  for I := 0 to Files.Count - 1 do
  begin
    if not FileExists(Files.Strings[I]) then
    begin
      WriteLn(StdErr, 'blaise-migrate: cannot read ', Files.Strings[I]);
      Halt(2);
    end;
    FileList.Add(Files.Strings[I]);
    Before := Report.Count();
    Fixed := Fixed + AnalyseFile(Files.Strings[I], DoFix, Report);
    if Report.Count() > Before then
      Inc(WithFindings);
  end;
  Report.SortByPosition();
  if not Quiet then
    for I := 0 to Report.Count() - 1 do
      WriteLn(Report[I].AsText());
  if DoFix then
    WriteLn(Format('%d fix(es) applied', [Fixed]));
  WriteLn(SummaryLine(Report, WithFindings, Files.Count));
  if ReportPath <> '' then
    WriteFile(ReportPath, MarkdownReport(Report, FileList, Fixed, GuideUrl));
  if Report.Count() > 0 then
    Halt(1);
end;

begin
  if ParamCount() < 1 then
    Usage();
  if ParamStr(1) = '--rules' then
    Write(RulesText())
  else if ParamStr(1) = 'compile-fix' then
    Halt(RunCompileFix())
  else
    RunAnalysis();
end.
