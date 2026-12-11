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
    { the anchor of the section within the chapter, and its heading as the
      guide writes it }
    Section: string;
    SectionTitle: string;
    { the chapter's title }
    function GuideTitle: string;
    { "Ch. 3, Strings: No `Char`": found the same way in HTML, PDF and EPUB }
    function GuideRef: string;
    { GuideRef as a Markdown link to the section of the HTML guide at
      ABaseUrl, or GuideRef itself when ABaseUrl is empty }
    function GuideLink(const ABaseUrl: string): string;
  end;

{ The number of the porting guide chapter with anchor AGuide, or 0. }
function GuideChapterNumber(const AGuide: string): Int;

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

function GuideChapterNumber(const AGuide: string): Int;
begin
  case AGuide of
    'strings': Result := 3;
    'syntax': Result := 4;
    'memory': Result := 5;
    'types': Result := 6;
    'classes': Result := 7;
    'units': Result := 8;
    'library': Result := 9;
    'omitted': Result := 11;
  else
    Result := 0;
  end;
end;

function TRuleInfo.GuideRef: string;
begin
  Result := Format('Ch. %d, %s: %s', [GuideChapterNumber(Guide),
    Self.GuideTitle(), SectionTitle]);
end;

function TRuleInfo.GuideLink(const ABaseUrl: string): string;
begin
  if ABaseUrl = '' then
    Result := Self.GuideRef()
  else
    Result := '[' + Self.GuideRef() + '](' + ABaseUrl + '#' + Section + ')';
end;

procedure Add(const AId, ATitle, AKinds, AOrigin, AGuide, ASection,
  ASectionTitle: string);
var
  R: TRuleInfo;
begin
  R := TRuleInfo.Create();
  R.Id := AId;
  R.Title := ATitle;
  R.Kinds := AKinds;
  R.Origin := AOrigin;
  R.Guide := AGuide;
  R.Section := ASection;
  R.SectionTitle := ASectionTitle;
  GRules.Add(R);
end;

procedure Build;
begin
  GRules := TList<TRuleInfo>.Create();
  Add('MIG-DIRECTIVE', 'Mode and switch directives', 'fix',
    'M-001, M-101', 'units',
    'units-conditionals', 'Conditional compilation');
  Add('MIG-CALLCONV', 'Calling-convention directives', 'fix', 'ADR-0018',
    'omitted', 'omitted-calling-conventions', 'Calling conventions');
  Add('MIG-GENERICKW', 'specialize and generic', 'fix', 'M-003', 'omitted',
    'omitted-specialize', '`specialize` and `generic`');
  Add('MIG-STATIC', 'class members are static', 'fix, review', 'M-012',
    'classes', 'classes-static', '`static`, not `class`');
  Add('MIG-TYPENAME', 'Type names state their width', 'fix, review',
    'M-017, M-105', 'types',
    'types-integer-names', 'Integer names say their width');
  Add('MIG-STRINGTYPE', 'One string type', 'fix, review', '', 'strings',
    'strings-one-type', 'One string type, UTF-8');
  Add('MIG-CHAR', 'No Char type', 'review', 'M-108', 'strings',
    'strings-no-char', 'No `Char`');
  Add('MIG-UNIT', 'Units', 'fix, redesign',
    'M-002, M-016, M-033, M-034, M-112', 'library',
    'library-where', 'Where things are');
  Add('MIG-OWNS', 'Lists keep their objects alive', 'fix', 'M-004',
    'memory', 'memory-collections', 'Collections hold references');
  Add('MIG-RENAME', 'Renamed routines, constants and types', 'fix',
    'M-014, M-015, M-019, M-022, M-023, M-024, M-027', 'library',
    'library-where', 'Where things are');
  Add('MIG-ROUTINE', 'Routines without a one-for-one replacement',
    'fix, review', 'M-025', 'library',
    'library-where', 'Where things are');
  Add('MIG-FREEANDNIL', 'FreeAndNil', 'fix', 'M-109', 'memory',
    'memory-free-optional', '`Free` is optional');
  Add('MIG-GUID', 'Interface GUIDs', 'fix', 'ADR-0055', 'omitted',
    'omitted-guids', 'Interface GUIDs');
  Add('MIG-INTFBASE', 'No interfaced base class', 'fix, review', '',
    'omitted', 'omitted-interfaced-object', '`TInterfacedObject`');
  Add('MIG-CLASSMOD', 'class abstract and class sealed', 'fix', '',
    'omitted', 'omitted-class-abstract', '`class abstract`');
  Add('MIG-PARENS', 'Every call has parentheses', 'fix', 'M-010', 'syntax',
    'syntax-parentheses', 'Every call has parentheses');
  Add('MIG-RESSTRING', 'resourcestring', 'fix', '', 'omitted',
    'not-supported', 'Not supported at present');
  Add('MIG-POS', 'Pos is 0-based', 'review', 'M-008, M-011', 'strings',
    'strings-indexing', 'Indexing from 0, and `S[N]` is a byte');
  Add('MIG-STRINDEX', 'String positions are 0-based', 'review',
    'M-013, M-020', 'strings',
    'strings-indexing', 'Indexing from 0, and `S[N]` is a byte');
  Add('MIG-WITH', 'No with', 'review', '', 'omitted',
    'omitted-with', '`with`');
  Add('MIG-UNTYPED', 'No untyped parameters', 'review', 'M-103, M-106',
    'omitted', 'omitted-untyped', 'Untyped parameters');
  Add('MIG-CONDITION', 'Conditions test one symbol', 'review', 'M-102',
    'units', 'units-conditionals', 'Conditional compilation');
  Add('MIG-INCLUDE', 'No include files', 'review', 'M-030, M-113', 'units',
    'units-include', 'No include files');
  Add('MIG-RESOURCE', 'Embedded files, not resources', 'review', '',
    'units', 'units-embedded', 'Embedded files, not resources');
  Add('MIG-GOTO', 'No goto', 'review', '', 'omitted',
    'omitted-goto', '`goto` and `label`');
  Add('MIG-OBJECT', 'No old-style object types', 'review', '', 'omitted',
    'omitted-object', 'Old-style `object` types');
  Add('MIG-VARIANT', 'No Variant, no variant parts', 'review', '',
    'omitted', 'omitted-variant', '`Variant`');
  Add('MIG-ABSOLUTE', 'No absolute', 'review', '', 'omitted',
    'not-supported', 'Not supported at present');
  Add('MIG-FILLCHAR', 'FillChar', 'review', 'M-109', 'omitted',
    'omitted-fillchar', '`FillChar`');
  Add('MIG-LIST', 'Typed lists', 'review', 'M-007', 'memory',
    'memory-collections', 'Collections hold references');
  Add('MIG-DESTRUCTOR', 'Destructors that only free', 'review', 'M-005',
    'memory', 'memory-free-optional', '`Free` is optional');
  Add('MIG-STREAM', 'Streams', 'redesign', 'M-029, M-104', 'library',
    'library-where', 'Where things are');
  Add('MIG-TEXTFILE', 'Text files', 'redesign', 'M-032', 'library',
    'library-where', 'Where things are');
  Add('MIG-FINDFIRST', 'Finding files', 'redesign', '', 'library',
    'library-finding-files', 'Finding files');
  Add('MIG-STRINGLIST', 'TStringList as a map or a delimited list',
    'redesign', 'PasBuild decision', 'library',
    'library-stringmaps', '`TStringList` as a map or a delimited list');
  Add('MIG-DATETIME', 'Dates and times', 'redesign', 'M-021, M-028',
    'types', 'types-dates', 'Dates and times');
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
