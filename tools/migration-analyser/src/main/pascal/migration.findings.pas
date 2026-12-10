{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Migration.Findings;

{ What the migration analyser reports: findings, each with a kind and, for a
  'fix' finding, the edits that make the change (ADR-0146). }

interface

uses
  SysUtils, Generics.Collections;

type
  { fkFix: the rewrite keeps the program's meaning and is idempotent, and
    --fix applies it.  fkReview: a person decides (0-based positions, with,
    untyped parameters).  fkRedesign: the Blaise library has a different
    model. }
  TFindingKind = (fkFix, fkReview, fkRedesign);

  { Replace Len bytes at the 0-based Offset of the source with Text. }
  TMigrationEdit = class
  public
    Offset: Int;
    Len: Int;
    Text: string;
    constructor Create(AOffset, ALen: Int; const AText: string);
    function SameAs(AOther: TMigrationEdit): Boolean;
  end;

  { One reported construct. }
  TMigrationFinding = class
  public
    FileName: string;
    Line: Int;
    Col: Int;
    RuleId: string;
    Kind: TFindingKind;
    Message: string;
    Edits: TList<TMigrationEdit>;
    constructor Create;
    procedure AddEdit(AOffset, ALen: Int; const AText: string);
    { file:line:col: [RULE] kind: message }
    function AsText: string;
  end;

  { The findings of one analyser run, in the order they were found. }
  TMigrationReport = class
  private
    FItems: TList<TMigrationFinding>;
    function GetItem(AIndex: Int): TMigrationFinding;
  public
    constructor Create;
    function Add(const AFileName: string; ALine, ACol: Int;
      const ARuleId: string; AKind: TFindingKind;
      const AMessage: string): TMigrationFinding;
    function Count: Int;
    function CountOf(AKind: TFindingKind): Int;
    { The findings of ARuleId, in order. }
    function CountRule(const ARuleId: string): Int;
    { Order the findings by file, line and column. }
    procedure SortByPosition;
    property Items[AIndex: Int]: TMigrationFinding read GetItem; default;
  end;

{ 'fix', 'review' or 'redesign'. }
function KindName(AKind: TFindingKind): string;

implementation

function KindName(AKind: TFindingKind): string;
begin
  case AKind of
    fkFix: Result := 'fix';
    fkReview: Result := 'review';
  else
    Result := 'redesign';
  end;
end;

{ ---- TMigrationEdit ---- }

constructor TMigrationEdit.Create(AOffset, ALen: Int; const AText: string);
begin
  inherited Create();
  Offset := AOffset;
  Len := ALen;
  Text := AText;
end;

function TMigrationEdit.SameAs(AOther: TMigrationEdit): Boolean;
begin
  Result := (Offset = AOther.Offset) and (Len = AOther.Len) and
    (Text = AOther.Text);
end;

{ ---- TMigrationFinding ---- }

constructor TMigrationFinding.Create;
begin
  inherited Create();
  Edits := TList<TMigrationEdit>.Create();
end;

procedure TMigrationFinding.AddEdit(AOffset, ALen: Int; const AText: string);
begin
  Edits.Add(TMigrationEdit.Create(AOffset, ALen, AText));
end;

function TMigrationFinding.AsText: string;
begin
  Result := Format('%s:%d:%d: [%s] %s: %s',
    [FileName, Line, Col, RuleId, KindName(Kind), Message]);
end;

{ ---- TMigrationReport ---- }

constructor TMigrationReport.Create;
begin
  inherited Create();
  FItems := TList<TMigrationFinding>.Create();
end;

function TMigrationReport.GetItem(AIndex: Int): TMigrationFinding;
begin
  Result := FItems[AIndex];
end;

function TMigrationReport.Add(const AFileName: string; ALine, ACol: Int;
  const ARuleId: string; AKind: TFindingKind;
  const AMessage: string): TMigrationFinding;
begin
  Result := TMigrationFinding.Create();
  Result.FileName := AFileName;
  Result.Line := ALine;
  Result.Col := ACol;
  Result.RuleId := ARuleId;
  Result.Kind := AKind;
  Result.Message := AMessage;
  FItems.Add(Result);
end;

function TMigrationReport.Count: Int;
begin
  Result := FItems.Count;
end;

function TMigrationReport.CountOf(AKind: TFindingKind): Int;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to FItems.Count - 1 do
    if FItems[I].Kind = AKind then
      Inc(Result);
end;

function TMigrationReport.CountRule(const ARuleId: string): Int;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to FItems.Count - 1 do
    if FItems[I].RuleId = ARuleId then
      Inc(Result);
end;

procedure TMigrationReport.SortByPosition;
begin
  FItems.Sort(function(A, B: TMigrationFinding): Int32
    begin
      if A.FileName <> B.FileName then
      begin
        if A.FileName < B.FileName then
          Result := -1
        else
          Result := 1;
      end
      else if A.Line <> B.Line then
        Result := A.Line - B.Line
      else
        Result := A.Col - B.Col;
    end);
end;

end.
