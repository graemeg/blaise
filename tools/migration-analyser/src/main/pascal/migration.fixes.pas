{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Migration.Fixes;

{ Applying the edits of 'fix' findings to a source.  Edits are applied from
  the end of the source towards its start, so each edit's offset still
  refers to the original text.  An edit overlapping one already applied is
  dropped (the next run of the analyser finds it again); identical edits
  from several findings (adding the same unit) are applied once.  Bytes
  outside the edits are kept as they are, line endings included. }

interface

uses
  SysUtils, Generics.Collections, Migration.Findings;

{ ASource with AEdits applied. }
function ApplyEdits(const ASource: string;
  AEdits: TList<TMigrationEdit>): string;

{ ASource with the edits of AReport's 'fix' findings for AFileName applied;
  AApplied is set to the number of findings whose edits were all applied. }
function FixSource(const ASource, AFileName: string; AReport: TMigrationReport;
  out AApplied: Int): string;

implementation

function ApplyEdits(const ASource: string;
  AEdits: TList<TMigrationEdit>): string;
var
  Sorted, Applied: TList<TMigrationEdit>;
  I, J, LastStart: Int;
  E: TMigrationEdit;
  Dup: Boolean;
begin
  Sorted := TList<TMigrationEdit>.Create();
  for I := 0 to AEdits.Count - 1 do
    Sorted.Add(AEdits[I]);
  { right to left; at one offset the longer edit first, so an insertion at
    the same offset lands before the replaced text }
  Sorted.Sort(function(A, B: TMigrationEdit): Int32
    begin
      if A.Offset <> B.Offset then
      begin
        if A.Offset > B.Offset then
          Result := -1
        else
          Result := 1;
      end
      else if A.Len > B.Len then
        Result := -1
      else if A.Len < B.Len then
        Result := 1
      else
        Result := 0;
    end);
  Applied := TList<TMigrationEdit>.Create();
  Result := ASource;
  LastStart := Length(ASource);
  for I := 0 to Sorted.Count - 1 do
  begin
    E := Sorted[I];
    Dup := False;
    for J := 0 to Applied.Count - 1 do
      if Applied[J].SameAs(E) then
        Dup := True;
    if Dup then
      Continue;
    if (E.Offset < 0) or (E.Offset + E.Len > LastStart) then
      Continue;
    Result := Copy(Result, 0, E.Offset) + E.Text +
      Copy(Result, E.Offset + E.Len, Length(Result) - E.Offset - E.Len);
    LastStart := E.Offset;
    Applied.Add(E);
  end;
end;

function FixSource(const ASource, AFileName: string; AReport: TMigrationReport;
  out AApplied: Int): string;
var
  All: TList<TMigrationEdit>;
  I, J: Int;
  F: TMigrationFinding;
begin
  All := TList<TMigrationEdit>.Create();
  AApplied := 0;
  for I := 0 to AReport.Count() - 1 do
  begin
    F := AReport[I];
    if (F.Kind <> fkFix) or (F.FileName <> AFileName) or
       (F.Edits.Count = 0) then
      Continue;
    for J := 0 to F.Edits.Count - 1 do
      All.Add(F.Edits[J]);
    Inc(AApplied);
  end;
  Result := ApplyEdits(ASource, All);
end;

end.
