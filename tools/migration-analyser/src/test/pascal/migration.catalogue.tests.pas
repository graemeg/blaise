{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests that the rule catalogue's references into the porting guide
  (docs/manual/porting-guide) name chapters and sections the guide has, so
  the report's references cannot drift from the book. }

unit Migration.Catalogue.Tests;

interface

uses
  blaise.testing;

type
  TGuideReferenceTests = class(TTestCase)
  published
    procedure TestEveryRule_NamesASection;
    procedure TestEveryChapter_MatchesItsFile;
    procedure TestEverySection_IsAnAnchoredHeadingOfItsChapter;
    procedure TestGuideRef_ChapterNumberTitleAndSection;
    procedure TestGuideLink_WithoutUrl_IsTheReference;
    procedure TestGuideLink_WithUrl_LinksTheSection;
  end;

implementation

uses
  SysUtils, StrUtils, Generics.Collections, IO.Files, Migration.Catalogue;

{ docs/manual/porting-guide/chapters, found from the current directory
  upwards, or '' when the tests run outside the repository. }
function ChaptersDir: string;
var
  D, Parent: string;
begin
  D := ExpandFileName(GetCurrentDir());
  while True do
  begin
    if DirectoryExists(D + '/docs/manual/porting-guide/chapters') then
      Exit(D + '/docs/manual/porting-guide/chapters');
    Parent := ExtractFileDir(D);
    if (Parent = '') or (Parent = D) then
      Exit('');
    D := Parent;
  end;
end;

{ The chapter file whose name starts with the two-digit number. }
function ChapterFile(const ADir: string; ANumber: Int): string;
var
  Found: TList<string>;
begin
  Found := FindFiles(ADir, Format('%.2d-*.adoc', [ANumber]));
  if Found.Count = 1 then
    Result := Found[0]
  else
    Result := '';
end;

procedure TGuideReferenceTests.TestEveryRule_NamesASection;
var
  I: Int;
  R: TRuleInfo;
begin
  for I := 0 to RuleCount() - 1 do
  begin
    R := RuleAt(I);
    AssertTrue(R.Id + ' has a chapter', GuideChapterNumber(R.Guide) > 0);
    AssertTrue(R.Id + ' has a section anchor', R.Section <> '');
    AssertTrue(R.Id + ' has a section title', R.SectionTitle <> '');
  end;
end;

procedure TGuideReferenceTests.TestEveryChapter_MatchesItsFile;
var
  Dir, Path: string;
  Lines: TList<string>;
  I: Int;
  R: TRuleInfo;
begin
  Dir := ChaptersDir();
  AssertTrue('the porting guide is found', Dir <> '');
  for I := 0 to RuleCount() - 1 do
  begin
    R := RuleAt(I);
    Path := ChapterFile(Dir, GuideChapterNumber(R.Guide));
    AssertTrue(R.Id + ': chapter file for ' + R.Guide, Path <> '');
    Lines := SplitLines(ReadFile(Path));
    AssertEquals(R.Id + ': chapter anchor', '[#' + R.Guide + ']', Lines[0]);
    AssertEquals(R.Id + ': chapter title', '== ' + R.GuideTitle(),
      Lines[1]);
  end;
end;

procedure TGuideReferenceTests.TestEverySection_IsAnAnchoredHeadingOfItsChapter;
var
  Dir: string;
  Lines: TList<string>;
  I, J: Int;
  R: TRuleInfo;
  Found: Boolean;
begin
  Dir := ChaptersDir();
  AssertTrue('the porting guide is found', Dir <> '');
  for I := 0 to RuleCount() - 1 do
  begin
    R := RuleAt(I);
    Lines := SplitLines(ReadFile(ChapterFile(Dir,
      GuideChapterNumber(R.Guide))));
    Found := False;
    for J := 0 to Lines.Count - 2 do
      if Lines[J] = '[#' + R.Section + ']' then
      begin
        AssertEquals(R.Id + ': heading under [#' + R.Section + ']',
          '=== ' + R.SectionTitle, Lines[J + 1]);
        Found := True;
      end;
    AssertTrue(R.Id + ': [#' + R.Section + '] in ' + R.GuideTitle(), Found);
  end;
end;

procedure TGuideReferenceTests.TestGuideRef_ChapterNumberTitleAndSection;
begin
  AssertEquals('chapter, title and section',
    'Ch. 3, Strings: Indexing from 0, and `S[N]` is a byte',
    FindRule('MIG-POS').GuideRef());
  AssertEquals('chapter 11', 'Ch. 11, Constructs Blaise omits: `with`',
    FindRule('MIG-WITH').GuideRef());
end;

procedure TGuideReferenceTests.TestGuideLink_WithoutUrl_IsTheReference;
begin
  AssertEquals('plain text', FindRule('MIG-POS').GuideRef(),
    FindRule('MIG-POS').GuideLink(''));
end;

procedure TGuideReferenceTests.TestGuideLink_WithUrl_LinksTheSection;
begin
  AssertEquals('a Markdown link to the section',
    '[Ch. 11, Constructs Blaise omits: `with`]' +
    '(https://example.org/porting-guide.html#omitted-with)',
    FindRule('MIG-WITH').GuideLink('https://example.org/porting-guide.html'));
end;

initialization
  RegisterTest(TGuideReferenceTests);

end.
