{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Migration.Catalogue;

{ The rule catalogue: every rule's identifier, title, the kinds of finding it
  reports, the porting-log rules it came from (M-0xx PasBuild, M-1xx pdr),
  and the section of the porting guide that explains the change.  The table
  is docs/migration-analyser-design.adoc in code. }

interface

uses
  SysUtils, Generics.Collections;

type
  TRuleInfo = class
  public
    Id: string;
    Title: string;
    Kinds: string;
    Origin: string;
    { the porting guide chapter's anchor: strings, types, ... }
    Guide: string;
    { the chapter's title }
    function GuideTitle: string;
  end;

function RuleCount: Int;
function RuleAt(AIndex: Int): TRuleInfo;
{ The rule with identifier AId, or nil. }
function FindRule(const AId: string): TRuleInfo;

implementation

var
  GRules: TList<TRuleInfo>;

function TRuleInfo.GuideTitle: string;
begin
  case Guide of
    'strings': Result := 'Strings';
    'syntax': Result := 'Syntax';
    'memory': Result := 'Memory';
    'types': Result := 'Types';
    'classes': Result := 'Classes';
    'units': Result := 'Units and building';
    'library': Result := 'The library';
    'omitted': Result := 'Constructs Blaise omits';
  else
    Result := Guide;
  end;
end;

procedure Add(const AId, ATitle, AKinds, AOrigin, AGuide: string);
var
  R: TRuleInfo;
begin
  R := TRuleInfo.Create();
  R.Id := AId;
  R.Title := ATitle;
  R.Kinds := AKinds;
  R.Origin := AOrigin;
  R.Guide := AGuide;
  GRules.Add(R);
end;

procedure Build;
begin
  GRules := TList<TRuleInfo>.Create();
  Add('MIG-DIRECTIVE', 'Mode and switch directives', 'fix',
    'M-001, M-101', 'units');
  Add('MIG-CALLCONV', 'Calling-convention directives', 'fix', 'ADR-0018',
    'omitted');
  Add('MIG-GENERICKW', 'specialize and generic', 'fix', 'M-003', 'omitted');
  Add('MIG-STATIC', 'class members are static', 'fix, review', 'M-012',
    'classes');
  Add('MIG-TYPENAME', 'Type names state their width', 'fix, review',
    'M-017, M-105', 'types');
  Add('MIG-STRINGTYPE', 'One string type', 'fix, review', '', 'strings');
  Add('MIG-CHAR', 'No Char type', 'review', 'M-108', 'strings');
  Add('MIG-UNIT', 'Units', 'fix, redesign',
    'M-002, M-016, M-033, M-034, M-112', 'library');
  Add('MIG-OWNS', 'Lists keep their objects alive', 'fix', 'M-004',
    'memory');
  Add('MIG-RENAME', 'Renamed routines, constants and types', 'fix',
    'M-014, M-015, M-019, M-022, M-023, M-024, M-027', 'library');
  Add('MIG-ROUTINE', 'Routines without a one-for-one replacement',
    'fix, review', 'M-025', 'library');
  Add('MIG-FREEANDNIL', 'FreeAndNil', 'fix', 'M-109', 'memory');
  Add('MIG-GUID', 'Interface GUIDs', 'fix', 'ADR-0055', 'omitted');
  Add('MIG-INTFBASE', 'No interfaced base class', 'fix, review', '',
    'omitted');
  Add('MIG-CLASSMOD', 'class abstract and class sealed', 'fix', '',
    'omitted');
  Add('MIG-PARENS', 'Every call has parentheses', 'fix', 'M-010', 'syntax');
  Add('MIG-RESSTRING', 'resourcestring', 'fix', '', 'omitted');
  Add('MIG-POS', 'Pos is 0-based', 'review', 'M-008, M-011', 'strings');
  Add('MIG-STRINDEX', 'String positions are 0-based', 'review',
    'M-013, M-020', 'strings');
  Add('MIG-WITH', 'No with', 'review', '', 'omitted');
  Add('MIG-UNTYPED', 'No untyped parameters', 'review', 'M-103, M-106',
    'omitted');
  Add('MIG-CONDITION', 'Conditions test one symbol', 'review', 'M-102',
    'units');
  Add('MIG-INCLUDE', 'No include files', 'review', 'M-030, M-113', 'units');
  Add('MIG-RESOURCE', 'Embedded files, not resources', 'review', '',
    'units');
  Add('MIG-GOTO', 'No goto', 'review', '', 'omitted');
  Add('MIG-OBJECT', 'No old-style object types', 'review', '', 'omitted');
  Add('MIG-VARIANT', 'No Variant, no variant parts', 'review', '',
    'omitted');
  Add('MIG-ABSOLUTE', 'No absolute', 'review', '', 'omitted');
  Add('MIG-FILLCHAR', 'FillChar', 'review', 'M-109', 'omitted');
  Add('MIG-LIST', 'Typed lists', 'review', 'M-007', 'memory');
  Add('MIG-DESTRUCTOR', 'Destructors that only free', 'review', 'M-005',
    'memory');
  Add('MIG-STREAM', 'Streams', 'redesign', 'M-029, M-104', 'library');
  Add('MIG-TEXTFILE', 'Text files', 'redesign', 'M-032', 'library');
  Add('MIG-FINDFIRST', 'Finding files', 'redesign', '', 'library');
  Add('MIG-STRINGLIST', 'TStringList as a map or a delimited list',
    'redesign', 'PasBuild decision', 'library');
  Add('MIG-DATETIME', 'Dates and times', 'redesign', 'M-021, M-028',
    'types');
end;

function RuleCount: Int;
begin
  Result := GRules.Count;
end;

function RuleAt(AIndex: Int): TRuleInfo;
begin
  Result := GRules[AIndex];
end;

function FindRule(const AId: string): TRuleInfo;
var
  I: Int;
begin
  for I := 0 to GRules.Count - 1 do
    if GRules[I].Id = AId then
      Exit(GRules[I]);
  Result := nil;
end;

initialization
  Build();

end.
