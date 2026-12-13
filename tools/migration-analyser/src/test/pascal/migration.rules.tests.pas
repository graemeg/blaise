{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for the migration-analyser rules: each construct is reported with
  its kind and message; a 'fix' rule's rewrite is checked, and checked to
  find nothing more on a second run; the same words used as names, in
  comments or strings, after a '.', or declared by the file, are silent. }

unit Migration.Rules.Tests;

interface

uses
  blaise.testing;

type
  TCallingConventionRuleTests = class(TTestCase)
  published
    procedure TestStdcall_OnExternal_SaysCdecl;
    procedure TestSafecall_SaysCdecl;
    procedure TestRegisterAndPascal_SayDelete;
    procedure TestDirectiveAfterExternalClause_Reported;
    procedure TestMethodAndForwardDeclarations_Reported;
    procedure TestProceduralType_Reported;
    procedure TestEveryIfdefBranch_Checked;
    procedure TestPosition_LineAndColumn;
    procedure TestCdeclAndOtherDirectives_Silent;
    procedure TestIdentifierUses_Silent;
    procedure TestCommentsAndStrings_Silent;
    procedure TestAnonymousMethodBody_Silent;
    procedure TestFindingText_Format;
    procedure TestFix_StdcallBecomesCdecl;
    procedure TestFix_RegisterDeleted;
  end;

  TDirectiveRuleTests = class(TTestCase)
  published
    procedure TestModeLine_Deleted;
    procedure TestModeswitchAndCorba_Deleted;
    procedure TestShortStringSwitch_Review;
    procedure TestIfExpression_Review;
    procedure TestIncludeFile_Review;
    procedure TestTargetInclude_NamesPlatformInfo;
    procedure TestResource_Review;
    procedure TestSwitchForms_Silent;
  end;

  TDeclarationRuleTests = class(TTestCase)
  published
    procedure TestSpecialize_Deleted;
    procedure TestGenericKeyword_Deleted;
    procedure TestGenericAsName_Silent;
    procedure TestClassMembers_BecomeStatic;
    procedure TestClassOperatorAndClassOf_Silent;
    procedure TestClassConstructor_Review;
    procedure TestGuid_Deleted;
    procedure TestInterfacedObject_BecomesTObject;
    procedure TestClassAbstractAndSealed_Deleted;
    procedure TestResourcestring_BecomesConst;
  end;

  TTypeRuleTests = class(TTestCase)
  published
    procedure TestClassicNames_KeepWidth;
    procedure TestTypeInExpressionsAndGenerics;
    procedure TestMemberAndDeclaredName_Silent;
    procedure TestCurrency_Review;
    procedure TestStringTypes;
    procedure TestShortStringType_Review;
    procedure TestChar_Review;
  end;

  TUnitRuleTests = class(TTestCase)
  published
    procedure TestRenamedUnit;
    procedure TestDroppedUnit_Last;
    procedure TestDroppedUnit_Guarded;
    procedure TestDroppedUnit_GuardedOnItsOwnLine;
    procedure TestOnlyUnitDropped_ClauseGoes;
    procedure TestRenameOntoPresentUnit_Dropped;
    procedure TestDelphiScopedNames;
    procedure TestTestFrameworkUnits;
    procedure TestRedesignedUnits;
  end;

  TRoutineRuleTests = class(TTestCase)
  published
    procedure TestAnsiNames_Renamed;
    procedure TestRename_AddsItsUnit;
    procedure TestRename_AddsUsesClause;
    procedure TestStringReplace;
    procedure TestFileIsReadOnly;
    procedure TestConstantsAndTStrings;
    procedure TestFreeObjects_Deleted;
    procedure TestFreeAndNil;
    procedure TestUtf8Conversions_Dropped;
    procedure TestDeclaredOrMember_Silent;
    procedure TestNoOneForOneReplacement_Review;
  end;

  TParensRuleTests = class(TTestCase)
  published
    procedure TestInherited;
    procedure TestFreeAndCreate;
    procedure TestHeadersAndCalls_Silent;
  end;

  TStringIndexRuleTests = class(TTestCase)
  published
    procedure TestPosComparisons;
    procedure TestPosElsewhere_Review;
    procedure TestPosAsMemberOrDeclared_Silent;
    procedure TestCopyFromOne;
    procedure TestIndexComparedWithCharacter;
    procedure TestLoopsAndLastIndex;
    procedure TestCaseOnIndexWithCharacterLabels;
    procedure TestCaseOnComputedIndex;
    procedure TestCaseWithoutCharacterLabels_Silent;
    procedure TestSetTestOnIndexWithCharacters;
    procedure TestSetTestWithoutCharacters_Silent;
  end;

  TReviewRuleTests = class(TTestCase)
  published
    procedure TestWith;
    procedure TestUntypedParameter;
    procedure TestGotoAndLabel;
    procedure TestOldObject;
    procedure TestVariantAndVariantPart;
    procedure TestAbsolute;
    procedure TestFillChar;
    procedure TestUntypedLists;
    procedure TestDestructorThatOnlyFrees;
  end;

  TRedesignRuleTests = class(TTestCase)
  published
    procedure TestStreams;
    procedure TestTextFiles;
    procedure TestFindFirst;
    procedure TestStringListNameValue;
    procedure TestDatesAndTimes;
  end;

  TWholeSourceTests = class(TTestCase)
  published
    procedure TestFpcUnit_FixedThenClean;
    procedure TestEveryRule_InCatalogue;
  end;

implementation

uses
  SysUtils, Migration.Findings, Migration.Fixes, Migration.Catalogue,
  Migration.Rules;

const
  NL = #10;

function Scan(const ASource: string): TMigrationReport;
begin
  Result := TMigrationReport.Create();
  AnalyseSource(ASource, 'u.pas', Result);
end;

function CountOf(const ASource: string): Int;
begin
  Result := Scan(ASource).Count();
end;

function CountRule(const ASource, ARule: string): Int;
begin
  Result := Scan(ASource).CountRule(ARule);
end;

{ The first finding of ARule, or nil. }
function FirstOf(const ASource, ARule: string): TMigrationFinding;
var
  R: TMigrationReport;
  I: Int;
begin
  R := Scan(ASource);
  for I := 0 to R.Count() - 1 do
    if R[I].RuleId = ARule then
      Exit(R[I]);
  Result := nil;
end;

function FirstMessage(const ASource: string): string;
var
  R: TMigrationReport;
begin
  R := Scan(ASource);
  if R.Count() = 0 then
    Result := ''
  else
    Result := R[0].Message;
end;

function MessageOf(const ASource, ARule: string): string;
var
  F: TMigrationFinding;
begin
  F := FirstOf(ASource, ARule);
  if F = nil then
    Result := '(no ' + ARule + ' finding)'
  else
    Result := F.Message;
end;

function KindOf(const ASource, ARule: string): string;
var
  F: TMigrationFinding;
begin
  F := FirstOf(ASource, ARule);
  if F = nil then
    Result := '(none)'
  else
    Result := KindName(F.Kind);
end;

function Fixed(const ASource: string): string;
var
  N: Int;
begin
  Result := FixSource(ASource, 'u.pas', Scan(ASource), N);
end;

{ The number of 'fix' findings with an edit left after one --fix. }
function FixesLeft(const ASource: string): Int;
var
  R: TMigrationReport;
  I: Int;
begin
  R := Scan(Fixed(ASource));
  Result := 0;
  for I := 0 to R.Count() - 1 do
    if (R[I].Kind = fkFix) and (R[I].Edits.Count > 0) then
      Inc(Result);
end;

function Has(const AText, ASub: string): Boolean;
begin
  Result := Pos(ASub, AText) >= 0;
end;

{ ---- calling conventions ---- }

procedure TCallingConventionRuleTests.TestStdcall_OnExternal_SaysCdecl;
var
  Msg: string;
begin
  Msg := FirstMessage('function QueryPerformanceCounter(out C: Int64): ' +
    'Boolean; stdcall; external ''kernel32'';');
  AssertTrue('names the directive, got: ' + Msg, Has(Msg, '''stdcall'''));
  AssertTrue('replacement is cdecl, got: ' + Msg,
    Has(Msg, 'replace it with ''cdecl'''));
end;

procedure TCallingConventionRuleTests.TestSafecall_SaysCdecl;
begin
  AssertTrue('safecall -> cdecl',
    Has(FirstMessage('procedure P; safecall; begin end;'),
      'replace it with ''cdecl'''));
end;

procedure TCallingConventionRuleTests.TestRegisterAndPascal_SayDelete;
begin
  AssertTrue('register -> delete',
    Has(FirstMessage('procedure P; register; begin end;'), 'delete it'));
  AssertTrue('pascal -> delete',
    Has(MessageOf('function F: Int; pascal; begin end;', 'MIG-CALLCONV'),
      'delete it'));
  AssertTrue('case-insensitive',
    Has(FirstMessage('procedure P; REGISTER; begin end;'), '''register'''));
end;

procedure TCallingConventionRuleTests.TestDirectiveAfterExternalClause_Reported;
begin
  AssertEquals('stdcall after external ... name ...', 1,
    CountRule('function F(X: Int32): Int32; external ''c'' name ''abs''; ' +
      'stdcall;', 'MIG-CALLCONV'));
  AssertEquals('two directives, one removed', 1,
    CountRule('procedure P; overload; stdcall; begin end;', 'MIG-CALLCONV'));
  AssertEquals('every declaration is checked', 2,
    CountRule('procedure A; stdcall; external ''x'';' + NL +
      'procedure B; stdcall; external ''x'';', 'MIG-CALLCONV'));
end;

procedure TCallingConventionRuleTests.TestMethodAndForwardDeclarations_Reported;
begin
  AssertEquals('class method and its implementation', 2,
    CountRule('type TC = class' + NL +
      '  procedure M(A: Int; B: Int); virtual; stdcall;' + NL +
      'end;' + NL +
      'procedure TC.M(A: Int; B: Int); stdcall;' + NL +
      'begin end;', 'MIG-CALLCONV'));
  AssertEquals('interface forward', 1,
    CountRule('interface' + NL + 'procedure F; stdcall;' + NL +
      'implementation', 'MIG-CALLCONV'));
end;

procedure TCallingConventionRuleTests.TestProceduralType_Reported;
begin
  AssertEquals('procedural type', 1,
    CountRule('type TWndProc = function(H: Pointer; M: UInt32): Int64; stdcall;',
      'MIG-CALLCONV'));
  AssertEquals('method pointer type', 1,
    CountRule('type TCb = procedure(S: TObject) of object; stdcall;',
      'MIG-CALLCONV'));
end;

procedure TCallingConventionRuleTests.TestEveryIfdefBranch_Checked;
begin
  AssertEquals('both branches', 2,
    CountRule('{$IFDEF WINDOWS}' + NL +
      'procedure P; stdcall; external ''k'';' + NL +
      '{$ELSE}' + NL +
      'procedure P; pascal; external ''k'';' + NL +
      '{$ENDIF}', 'MIG-CALLCONV'));
end;

procedure TCallingConventionRuleTests.TestPosition_LineAndColumn;
var
  R: TMigrationReport;
begin
  R := Scan('unit U;' + NL + 'interface' + NL +
    'procedure P;  stdcall;' + NL + 'implementation' + NL + 'end.');
  AssertEquals('one finding', 1, R.Count());
  AssertEquals('line', 3, R[0].Line);
  AssertEquals('column', 15, R[0].Col);
  AssertEquals('rule', RuleCallingConvention, R[0].RuleId);
  AssertEquals('kind', 'fix', KindName(R[0].Kind));
end;

procedure TCallingConventionRuleTests.TestCdeclAndOtherDirectives_Silent;
begin
  AssertEquals('cdecl and friends', 0,
    CountOf('function F(P: PChar): Int32; cdecl; varargs; external ''c'' ' +
      'name ''printf'';' + NL +
      'procedure G; inline; overload; begin end;' + NL +
      'procedure H; deprecated ''use G''; begin end;'));
end;

procedure TCallingConventionRuleTests.TestIdentifierUses_Silent;
begin
  AssertEquals('as names and statements', 0,
    CountRule('procedure Register; begin end;' + NL +
      'function Pascal(Register: Int): Int; begin Result := Register; end;' + NL +
      'var stdcall, safecall: Int;' + NL +
      'begin' + NL + '  Foo();' + NL + '  Register();' + NL +
      '  stdcall := Pascal(1);' + NL + 'end.', 'MIG-CALLCONV'));
end;

procedure TCallingConventionRuleTests.TestCommentsAndStrings_Silent;
begin
  AssertEquals('comments and strings', 0,
    CountOf('procedure P; { stdcall; } // register;' + NL +
      '(* pascal; *) begin WriteLn(''stdcall;''); end;'));
end;

procedure TCallingConventionRuleTests.TestAnonymousMethodBody_Silent;
begin
  AssertEquals('a body, not a directive list', 0,
    CountRule('begin' + NL +
      '  Run(procedure begin Foo(); Register(); end);' + NL +
      'end.', 'MIG-CALLCONV'));
end;

procedure TCallingConventionRuleTests.TestFindingText_Format;
begin
  AssertEquals('file:line:col: [RULE] kind: message',
    'u.pas:1:14: [MIG-CALLCONV] fix: ''stdcall'' is not a Blaise ' +
    'calling-convention directive: replace it with ''cdecl'', the only ' +
    'Blaise calling-convention directive',
    Scan('procedure P; stdcall; begin end;')[0].AsText());
end;

procedure TCallingConventionRuleTests.TestFix_StdcallBecomesCdecl;
begin
  AssertEquals('rewritten', 'procedure P; cdecl; external ''k'';',
    Fixed('procedure P; stdcall; external ''k'';'));
  AssertEquals('idempotent', 0,
    FixesLeft('procedure P; stdcall; external ''k'';'));
end;

procedure TCallingConventionRuleTests.TestFix_RegisterDeleted;
begin
  AssertEquals('with its semicolon', 'procedure P; begin end;',
    Fixed('procedure P; register; begin end;'));
  AssertEquals('at the end of a line', 'procedure P;' + NL + 'begin end;',
    Fixed('procedure P; pascal;' + NL + 'begin end;'));
end;

{ ---- directives ---- }

procedure TDirectiveRuleTests.TestModeLine_Deleted;
const
  Src = 'unit U;' + NL + NL + '{$mode objfpc}{$H+}' + NL + NL + 'interface';
begin
  AssertEquals('two findings', 2, CountRule(Src, 'MIG-DIRECTIVE'));
  AssertEquals('the line goes', 'unit U;' + NL + NL + NL + 'interface',
    Fixed(Src));
  AssertEquals('idempotent', 0, FixesLeft(Src));
end;

procedure TDirectiveRuleTests.TestModeswitchAndCorba_Deleted;
begin
  AssertEquals('both lines go', 'unit U;' + NL + 'interface',
    Fixed('unit U;' + NL + '{$modeswitch advancedrecords}' + NL +
      '  {$interfaces corba}' + NL + 'interface'));
  AssertEquals('long strings on', 'unit U;',
    Fixed('{$longstrings on}' + NL + 'unit U;'));
end;

procedure TDirectiveRuleTests.TestShortStringSwitch_Review;
begin
  AssertEquals('review', 'review', KindOf('{$H-}' + NL + 'unit U;',
    'MIG-STRINGTYPE'));
end;

procedure TDirectiveRuleTests.TestIfExpression_Review;
begin
  AssertEquals('$IF, $ELSEIF and $IFEND', 3,
    CountRule('{$IF DEFINED(A) or DEFINED(B)}' + NL + '{$ELSEIF DEFINED(C)}' +
      NL + '{$IFEND}', 'MIG-CONDITION'));
  AssertTrue('names IFDEF', Has(MessageOf('{$IF FPC_FULLVERSION > 30000}',
    'MIG-CONDITION'), '{$IFDEF'));
  AssertEquals('$IFDEF is Blaise', 0,
    CountOf('{$IFDEF A}{$ELSE}{$ENDIF}{$IFNDEF B}{$ENDIF}'));
end;

procedure TDirectiveRuleTests.TestIncludeFile_Review;
begin
  AssertEquals('$I and $INCLUDE', 2,
    CountRule('{$I version.inc}' + NL + '{$INCLUDE defs.inc}',
      'MIG-INCLUDE'));
  AssertEquals('review', 'review', KindOf('{$I version.inc}', 'MIG-INCLUDE'));
end;

procedure TDirectiveRuleTests.TestTargetInclude_NamesPlatformInfo;
begin
  AssertTrue('Platform.Info', Has(MessageOf(
    'const OS = {$I %FPCTARGETOS%};', 'MIG-INCLUDE'), 'Platform.Info'));
end;

procedure TDirectiveRuleTests.TestResource_Review;
begin
  AssertEquals('resource file', 1, CountRule('{$R *.res}', 'MIG-RESOURCE'));
end;

procedure TDirectiveRuleTests.TestSwitchForms_Silent;
begin
  AssertEquals('{$I-}, {$R+}, {$H+} as a range of switches are not files', 0,
    CountOf('{$I-}{$R+}{$R-}{$I+}'));
end;

{ ---- declarations ---- }

procedure TDeclarationRuleTests.TestSpecialize_Deleted;
const
  Src = 'type TL = specialize TFPGList<Int>;';
begin
  AssertEquals('both changes', 'type TL = TList<Int>;', Fixed(Src));
  AssertEquals('inside parentheses', 'X := (TList<Int>.Create());',
    Fixed('X := (specialize TList<Int>.Create());'));
  AssertEquals('idempotent', 0, FixesLeft(Src));
end;

procedure TDeclarationRuleTests.TestGenericKeyword_Deleted;
begin
  AssertEquals('generic type', 'type TBox<T> = class end;',
    Fixed('type generic TBox<T> = class end;'));
  AssertEquals('generic routine', 'function Max<T>(A, B: T): T;',
    Fixed('generic function Max<T>(A, B: T): T;'));
end;

procedure TDeclarationRuleTests.TestGenericAsName_Silent;
begin
  AssertEquals('a variable named generic', 0,
    CountRule('var generic: Int; begin generic := 1; end.',
      'MIG-GENERICKW'));
end;

procedure TDeclarationRuleTests.TestClassMembers_BecomeStatic;
const
  Src = 'type TA = class' + NL +
    '  class var Count: Int;' + NL +
    '  class function Make: TA;' + NL +
    '  class procedure Reset;' + NL +
    '  class property Total: Int read Count;' + NL +
    'end;' + NL +
    'class function TA.Make: TA; begin end;';
begin
  AssertEquals('five', 5, CountRule(Src, 'MIG-STATIC'));
  AssertTrue('rewritten', Has(Fixed(Src), '  static var Count: Int;' + NL +
    '  static function Make: TA;' + NL + '  static procedure Reset;' + NL +
    '  static property Total'));
  AssertTrue('the implementation too',
    Has(Fixed(Src), 'static function TA.Make'));
  AssertEquals('idempotent', 0, FixesLeft(Src));
end;

procedure TDeclarationRuleTests.TestClassOperatorAndClassOf_Silent;
begin
  AssertEquals('operator, class of, class(...)', 0,
    CountRule('type TR = record class operator Add(A, B: TR): TR; end;' + NL +
      'TK = class of TA; TB = class(TA) end;', 'MIG-STATIC'));
end;

procedure TDeclarationRuleTests.TestClassConstructor_Review;
begin
  AssertEquals('review', 'review',
    KindOf('type TA = class class constructor Init; end;', 'MIG-STATIC'));
  AssertTrue('names initialization', Has(MessageOf(
    'type TA = class class destructor Done; end;', 'MIG-STATIC'),
    'finalization'));
end;

procedure TDeclarationRuleTests.TestGuid_Deleted;
const
  Src = 'type IFoo = interface' + NL +
    '  [''{A1B2C3D4-0000-1111-2222-333344445555}'']' + NL +
    '  procedure P;' + NL + 'end;';
begin
  AssertEquals('found', 1, CountRule(Src, 'MIG-GUID'));
  AssertEquals('the line goes', 'type IFoo = interface' + NL +
    '  procedure P;' + NL + 'end;', Fixed(Src));
  AssertEquals('on the interface line',
    'type IBar = interface(IFoo) procedure P; end;',
    Fixed('type IBar = interface(IFoo) [''{A1B2C3D4-0000-1111-2222-' +
      '333344445555}''] procedure P; end;'));
  AssertEquals('an attribute is not a GUID', 0,
    CountRule('[Weak] FParent: TNode;', 'MIG-GUID'));
end;

procedure TDeclarationRuleTests.TestInterfacedObject_BecomesTObject;
begin
  AssertEquals('base class', 'type TA = class(TObject, IFoo) end;',
    Fixed('type TA = class(TInterfacedObject, IFoo) end;'));
  AssertEquals('TPersistent is review', 'review',
    KindOf('type TA = class(TPersistent) end;', 'MIG-INTFBASE'));
end;

procedure TDeclarationRuleTests.TestClassAbstractAndSealed_Deleted;
begin
  AssertEquals('abstract', 'type TA = class(TBase) end;',
    Fixed('type TA = class abstract(TBase) end;'));
  AssertEquals('sealed', 'type TA = class' + NL + 'end;',
    Fixed('type TA = class sealed' + NL + 'end;'));
  AssertEquals('an abstract method is Blaise', 0,
    CountRule('procedure P; virtual; abstract;', 'MIG-CLASSMOD'));
end;

procedure TDeclarationRuleTests.TestResourcestring_BecomesConst;
begin
  AssertEquals('const', 'const SHello = ''Hello'';',
    Fixed('resourcestring SHello = ''Hello'';'));
end;

{ ---- types ---- }

procedure TTypeRuleTests.TestClassicNames_KeepWidth;
const
  Src = 'var I: Integer; C: Cardinal; L: LongInt; W: Word; S: SmallInt;' + NL +
    '  B: ShortInt; Q: QWord; P: PtrUInt; F: Single; D: Double; E: Extended;';
begin
  AssertEquals('rewritten', 'var I: Int32; C: UInt32; L: Int32; W: UInt16; ' +
    'S: Int16;' + NL + '  B: Int8; Q: UInt64; P: UInt; F: Float32; ' +
    'D: Float64; E: Float64;', Fixed(Src));
  AssertTrue('the message says why', Has(MessageOf(Src, 'MIG-TYPENAME'),
    '''Integer'' is ''Int32'''));
  AssertEquals('idempotent', 0, FixesLeft(Src));
end;

procedure TTypeRuleTests.TestTypeInExpressionsAndGenerics;
begin
  AssertEquals('everywhere a type goes',
    'N := SizeOf(Int32) + High(UInt16); L: TDictionary<string, Int32>; ' +
    'A: array of Float64; X := Int32(Y);',
    Fixed('N := SizeOf(Integer) + High(Word); L: TDictionary<string, ' +
      'Integer>; A: array of Double; X := Integer(Y);'));
end;

procedure TTypeRuleTests.TestMemberAndDeclaredName_Silent;
begin
  AssertEquals('a field reached through a dot', 0,
    CountRule('X.Word := 1;', 'MIG-TYPENAME'));
  AssertEquals('a variable the file declares', 0,
    CountRule('var Word: string; begin Word := ''a''; Inc(Word); end.',
      'MIG-TYPENAME'));
  AssertEquals('in comments and strings', 0,
    CountRule('{ Integer } S := ''Integer'';', 'MIG-TYPENAME'));
end;

procedure TTypeRuleTests.TestCurrency_Review;
begin
  AssertEquals('review', 'review', KindOf('var M: Currency;', 'MIG-TYPENAME'));
  AssertTrue('TDecimal', Has(MessageOf('var M: Currency;', 'MIG-TYPENAME'),
    'TDecimal'));
end;

procedure TTypeRuleTests.TestStringTypes;
begin
  AssertEquals('one string type',
    'var A: string; U: string; R: string; P: PChar;',
    Fixed('var A: AnsiString; U: UTF8String; R: RawByteString; ' +
      'P: PAnsiChar;'));
  AssertEquals('UTF-16 strings are review', 'review',
    KindOf('var W: WideString;', 'MIG-STRINGTYPE'));
  AssertEquals('UnicodeString too', 'review',
    KindOf('var W: UnicodeString;', 'MIG-STRINGTYPE'));
end;

procedure TTypeRuleTests.TestShortStringType_Review;
begin
  AssertEquals('ShortString and string[N]', 2,
    CountRule('var A: ShortString; B: string[20];', 'MIG-STRINGTYPE'));
  AssertEquals('S[1] is not a type', 0,
    CountRule('X := S[1];', 'MIG-STRINGTYPE'));
end;

procedure TTypeRuleTests.TestChar_Review;
begin
  AssertEquals('Char, AnsiChar, WideChar', 3,
    CountRule('var C: Char; A: AnsiChar; W: WideChar;', 'MIG-CHAR'));
  AssertTrue('says Byte', Has(MessageOf('var C: Char;', 'MIG-CHAR'),
    'Byte'));
end;

{ ---- units ---- }

procedure TUnitRuleTests.TestRenamedUnit;
begin
  AssertEquals('fgl', 'uses Generics.Collections, SysUtils;',
    Fixed('uses fgl, SysUtils;'));
end;

procedure TUnitRuleTests.TestDroppedUnit_Last;
const
  Src = 'uses SysUtils, cthreads;';
begin
  AssertEquals('last', 'uses SysUtils;', Fixed(Src));
  AssertEquals('two in a row', 'uses SysUtils;',
    Fixed('uses SysUtils, cthreads, cmem;'));
  AssertEquals('first', 'uses SysUtils;', Fixed('uses cthreads, SysUtils;'));
  AssertEquals('idempotent', 0, FixesLeft(Src));
end;

procedure TUnitRuleTests.TestDroppedUnit_Guarded;
begin
  AssertEquals('its guard goes too', 'uses Classes;',
    Fixed('uses {$IFDEF UNIX}cthreads,{$ENDIF} Classes;'));
  AssertEquals('a guard after the name', 'uses Classes;',
    Fixed('uses Classes{$IFDEF UNIX}, cthreads{$ENDIF};'));
end;

procedure TUnitRuleTests.TestDroppedUnit_GuardedOnItsOwnLine;
begin
  AssertEquals('the line goes', 'uses' + NL + '  Classes, SysUtils;',
    Fixed('uses' + NL + '  {$IFDEF UNIX}cthreads,{$ENDIF}' + NL +
      '  Classes, SysUtils;'));
end;

procedure TUnitRuleTests.TestOnlyUnitDropped_ClauseGoes;
begin
  AssertEquals('the clause goes', 'program P;' + NL + 'begin end.',
    Fixed('program P;' + NL + 'uses cthreads;' + NL + 'begin end.'));
end;

procedure TUnitRuleTests.TestRenameOntoPresentUnit_Dropped;
begin
  AssertEquals('no duplicate', 'uses Generics.Collections;',
    Fixed('uses fgl, Generics.Collections;'));
end;

procedure TUnitRuleTests.TestDelphiScopedNames;
begin
  AssertEquals('scoped', 'uses SysUtils, Classes, Generics.Collections;',
    Fixed('uses System.SysUtils, System.Classes, ' +
      'System.Generics.Collections;'));
end;

procedure TUnitRuleTests.TestTestFrameworkUnits;
begin
  AssertEquals('fpcunit', 'uses blaise.testing;',
    Fixed('uses fpcunit, testregistry;'));
  AssertEquals('console runner', 'uses blaise.testing.runner.text;',
    Fixed('uses consoletestrunner;'));
end;

procedure TUnitRuleTests.TestRedesignedUnits;
const
  Src = 'uses DOM, XMLRead, fpjson, Zipper, fphttpclient, RegExpr, BaseUnix;';
begin
  AssertEquals('seven', 7, CountRule(Src, 'MIG-UNIT'));
  AssertEquals('redesign', 'redesign', KindOf(Src, 'MIG-UNIT'));
  AssertTrue('names Xml.Types', Has(MessageOf(Src, 'MIG-UNIT'), 'Xml.Types'));
  AssertEquals('left alone by --fix', Src, Fixed(Src));
end;

{ ---- routines ---- }

procedure TRoutineRuleTests.TestAnsiNames_Renamed;
begin
  AssertEquals('renamed', 'S := LowerCase(T) + UpperCase(T); ' +
    'if SameText(A, B) then;',
    Fixed('S := AnsiLowerCase(T) + AnsiUpperCase(T); ' +
      'if AnsiSameText(A, B) then;'));
end;

procedure TRoutineRuleTests.TestRename_AddsItsUnit;
const
  Src = 'unit U; interface uses SysUtils; implementation' + NL +
    'procedure P; begin S := StringOfChar(''-'', 3); end; end.';
begin
  AssertEquals('DupeString and StrUtils', 'unit U; interface uses SysUtils, ' +
    'StrUtils; implementation' + NL +
    'procedure P; begin S := DupeString(''-'', 3); end; end.', Fixed(Src));
  AssertEquals('idempotent', 0, FixesLeft(Src));
  AssertEquals('added once for two calls',
    'uses SysUtils, StrUtils; begin S := DupeString(A, 1) + ' +
    'DupeString(B, 2); end.',
    Fixed('uses SysUtils; begin S := StringOfChar(A, 1) + ' +
      'StringOfChar(B, 2); end.'));
end;

procedure TRoutineRuleTests.TestRename_AddsUsesClause;
begin
  AssertEquals('after interface', 'unit U;' + NL + 'interface' + NL + NL +
    'uses' + NL + '  StrUtils;' + NL + 'const S = 1; implementation ' +
    'procedure P; begin X := DupeString(A, 2); end; end.',
    Fixed('unit U;' + NL + 'interface' + NL + 'const S = 1; ' +
      'implementation procedure P; begin X := StringOfChar(A, 2); end; end.'));
end;

procedure TRoutineRuleTests.TestStringReplace;
const
  Src = 'uses StrUtils; begin S := StringReplace(A, ''x'', ''y'', ' +
    '[rfReplaceAll]); T := StringReplace(A, B, C, []); end.';
begin
  AssertEquals('ReplaceAll and Replace', 'uses StrUtils; begin ' +
    'S := ReplaceAll(A, ''x'', ''y''); T := Replace(A, B, C); end.',
    Fixed(Src));
  AssertEquals('ignoring case is review', 'review',
    KindOf('S := StringReplace(A, B, C, [rfReplaceAll, rfIgnoreCase]);',
      'MIG-ROUTINE'));
end;

procedure TRoutineRuleTests.TestFileIsReadOnly;
begin
  AssertEquals('not IsWritable, and IO.Files',
    'uses SysUtils, IO.Files; begin if not IsWritable(P) then; end.',
    Fixed('uses SysUtils; begin if FileIsReadOnly(P) then; end.'));
end;

procedure TRoutineRuleTests.TestConstantsAndTStrings;
begin
  AssertEquals('renamed', 'procedure P(L: TStringList); begin ' +
    'S := A + DirectorySeparator + B + LineEnding; SetCurrentDir(D); end;',
    Fixed('procedure P(L: TStrings); begin ' +
      'S := A + PathDelim + B + sLineBreak; ChDir(D); end;'));
end;

procedure TRoutineRuleTests.TestFreeObjects_Deleted;
begin
  AssertEquals('the statement goes', 'begin' + NL + '  X := 1;' + NL + 'end.',
    Fixed('begin' + NL + '  FList.FreeObjects := True;' + NL +
      '  X := 1;' + NL + 'end.'));
  AssertEquals('the rule', 'MIG-OWNS',
    Scan('Self.FItems.FreeObjects := False;')[0].RuleId);
end;

procedure TRoutineRuleTests.TestFreeAndNil;
begin
  AssertEquals('X := nil', 'begin FList := nil; Self.FMap := nil; end.',
    Fixed('begin FreeAndNil(FList); FreeAndNil(Self.FMap); end.'));
  AssertEquals('as an expression it is left alone', 0,
    CountRule('X := FreeAndNil;', 'MIG-FREEANDNIL'));
end;

procedure TRoutineRuleTests.TestUtf8Conversions_Dropped;
begin
  AssertEquals('the call goes, the parentheses stay',
    'S := (T) + (U);', Fixed('S := UTF8Encode(T) + Utf8ToAnsi(U);'));
end;

procedure TRoutineRuleTests.TestDeclaredOrMember_Silent;
begin
  AssertEquals('the file declares ChDir', 0,
    CountRule('procedure ChDir(const D: string); begin end; ' +
      'begin ChDir(''x''); end.', 'MIG-RENAME'));
  AssertEquals('a method', 0, CountRule('X.ChDir(D); Y.PathDelim := 1;',
    'MIG-RENAME'));
end;

procedure TRoutineRuleTests.TestNoOneForOneReplacement_Review;
const
  Src = 'if SameStr(A, B) then S := QuotedStr(T) + FormatFloat(''0.00'', X) ' +
    '+ GetCurrentDir();';
begin
  AssertEquals('four', 4, CountRule(Src, 'MIG-ROUTINE'));
  AssertEquals('review', 'review', KindOf(Src, 'MIG-ROUTINE'));
  AssertTrue('SameStr is =', Has(MessageOf(Src, 'MIG-ROUTINE'), '='));
end;

{ ---- parentheses ---- }

procedure TParensRuleTests.TestInherited;
begin
  AssertEquals('added', 'begin inherited Create(); X := 1; inherited ' +
    'Destroy(); end;',
    Fixed('begin inherited Create; X := 1; inherited Destroy; end;'));
  AssertEquals('before end', 'begin inherited SetUp() end;',
    Fixed('begin inherited SetUp end;'));
end;

procedure TParensRuleTests.TestFreeAndCreate;
const
  Src = 'begin L := TStringList.Create; try L.Add(''x''); finally ' +
    'L.Free; end; if A then B.Free else C.Destroy; end.';
begin
  AssertEquals('added', 'begin L := TStringList.Create(); try ' +
    'L.Add(''x''); finally L.Free(); end; if A then B.Free() else ' +
    'C.Destroy(); end.', Fixed(Src));
  AssertEquals('idempotent', 0, FixesLeft(Src));
end;

procedure TParensRuleTests.TestHeadersAndCalls_Silent;
begin
  AssertEquals('headers, and calls with ()', 0,
    CountRule('constructor TFoo.Create; begin inherited Create(); end;' + NL +
      'destructor TFoo.Destroy; begin X.Free(); inherited; end;' + NL +
      'begin X := TFoo.Create(1); Y := inherited Items[0]; end.',
      'MIG-PARENS'));
end;

{ ---- string positions ---- }

procedure TStringIndexRuleTests.TestPosComparisons;
begin
  AssertTrue('= 0 is < 0', Has(MessageOf('if Pos('':'', S) = 0 then',
    'MIG-POS'), 'Pos('':'', S) < 0'));
  AssertTrue('> 0 is >= 0', Has(MessageOf('if Pos(A, B) > 0 then',
    'MIG-POS'), 'Pos(A, B) >= 0'));
  AssertTrue('<> 0 is >= 0', Has(MessageOf('if Pos(A, B) <> 0 then',
    'MIG-POS'), 'Pos(A, B) >= 0'));
  AssertTrue('= 1 is = 0', Has(MessageOf('if Pos(A, B) = 1 then',
    'MIG-POS'), 'Pos(A, B) = 0'));
  AssertEquals('review, never fix', 'review',
    KindOf('if Pos(A, B) = 0 then', 'MIG-POS'));
  AssertEquals('no edit', 'if Pos(A, B) = 0 then',
    Fixed('if Pos(A, B) = 0 then'));
end;

procedure TStringIndexRuleTests.TestPosElsewhere_Review;
begin
  AssertTrue('a stored result', Has(MessageOf('I := Pos(A, B);', 'MIG-POS'),
    '-1'));
  AssertEquals('PosEx', 1, CountRule('I := PosEx(A, B, 1);', 'MIG-POS'));
end;

procedure TStringIndexRuleTests.TestPosAsMemberOrDeclared_Silent;
begin
  AssertEquals('member and declared', 0,
    CountRule('X := Stream.Pos(1); function Pos(A: Int): Int; begin end;' +
      ' begin Y := Pos(2); end.', 'MIG-POS'));
end;

procedure TStringIndexRuleTests.TestCopyFromOne;
begin
  AssertTrue('Copy', Has(MessageOf('T := Copy(S, 1, 3);', 'MIG-STRINDEX'),
    'Copy(S, 0, 3)'));
  AssertEquals('Delete and Insert', 2,
    CountRule('Delete(S, 1, 2); Insert(''x'', S, 1);', 'MIG-STRINDEX'));
  AssertEquals('other positions are not flagged', 0,
    CountRule('T := Copy(S, I, 3);', 'MIG-STRINDEX'));
end;

procedure TStringIndexRuleTests.TestIndexComparedWithCharacter;
begin
  AssertTrue('S[1] = ''/''', Has(MessageOf('if S[1] = ''/'' then',
    'MIG-STRINDEX'), '''S[0] = ''/'''''));
  AssertTrue('<>', Has(MessageOf('if Path[3] <> ''x'' then',
    'MIG-STRINDEX'), '''Path[2] <> ''x'''''));
end;

procedure TStringIndexRuleTests.TestCaseOnIndexWithCharacterLabels;
var
  Src, Msg: string;
begin
  Src := 'case NoteName[2] of ''#'': cp := cSharps; ''b'': cp := cFlats; end;';
  Msg := MessageOf(Src, 'MIG-STRINDEX');
  AssertEquals('one finding', 1, CountRule(Src, 'MIG-STRINDEX'));
  AssertTrue('index shifted, got: ' + Msg, Has(Msg, '''case NoteName[1] of'''));
  AssertTrue('labels kept, got: ' + Msg, Has(Msg, 'one-byte literal labels'));
end;

procedure TStringIndexRuleTests.TestCaseOnComputedIndex;
var
  Msg: string;
begin
  Msg := MessageOf('case S[I + 1] of ''a''..''z'': Inc(N); end;',
    'MIG-STRINDEX');
  AssertTrue('names the subscript, got: ' + Msg, Has(Msg, '''S[I + 1]'''));
  AssertTrue('asks for a 0-based index, got: ' + Msg, Has(Msg, '0-based'));
end;

procedure TStringIndexRuleTests.TestCaseWithoutCharacterLabels_Silent;
begin
  AssertEquals('integer labels', 0, CountRule(
    'case Counts[I] of 0: X := 1; 1..9: X := 2; end;', 'MIG-STRINDEX'));
  AssertEquals('plain selector', 0, CountRule(
    'case C of ''a'': X := 1; end;', 'MIG-STRINDEX'));
end;

procedure TStringIndexRuleTests.TestSetTestOnIndexWithCharacters;
var
  Src, Msg: string;
begin
  Src := 'if S[2] in [''0''..''9''] then X := 1;';
  Msg := MessageOf(Src, 'MIG-STRINDEX');
  AssertEquals('one finding', 1, CountRule(Src, 'MIG-STRINDEX'));
  AssertTrue('index shifted, got: ' + Msg, Has(Msg, '''S[1] in'''));
  AssertTrue('elements kept, got: ' + Msg, Has(Msg, 'one-byte literal elements'));
  AssertTrue('computed index, got: ' + MessageOf(
    'while Line[P] in [''a''..''z'', ''_''] do Inc(P);', 'MIG-STRINDEX'),
    Has(MessageOf('while Line[P] in [''a''..''z'', ''_''] do Inc(P);',
      'MIG-STRINDEX'), '''Line[P]'''));
end;

procedure TStringIndexRuleTests.TestSetTestWithoutCharacters_Silent;
begin
  AssertEquals('integer elements', 0, CountRule(
    'if Codes[I] in [1, 2, 3] then X := 1;', 'MIG-STRINDEX'));
  AssertEquals('enum set', 0, CountRule(
    'if Kinds[I] in [tkA, tkB] then X := 1;', 'MIG-STRINDEX'));
end;

procedure TStringIndexRuleTests.TestLoopsAndLastIndex;
begin
  AssertTrue('1 to Length', Has(MessageOf(
    'for I := 1 to Length(S) do', 'MIG-STRINDEX'), '0 to Length(S) - 1'));
  AssertTrue('S[Length(S)]', Has(MessageOf(
    'if S[Length(S)] = A then', 'MIG-STRINDEX'), 'S[Length(S) - 1]'));
end;

{ ---- review ---- }

procedure TReviewRuleTests.TestWith;
begin
  AssertEquals('with', 'review', KindOf('with R do X := 1;', 'MIG-WITH'));
end;

procedure TReviewRuleTests.TestUntypedParameter;
begin
  AssertEquals('var, const and out', 3,
    CountRule('procedure A(var X); procedure B(const Buf; N: Int); ' +
      'procedure C(out D, E);', 'MIG-UNTYPED'));
  AssertEquals('typed', 0,
    CountRule('procedure A(var X: Int; const Y: string); var Z: Int; ' +
      'const K = 1;', 'MIG-UNTYPED'));
end;

procedure TReviewRuleTests.TestGotoAndLabel;
begin
  AssertEquals('label and goto', 2,
    CountRule('label 10; begin goto 10; 10: end.', 'MIG-GOTO'));
end;

procedure TReviewRuleTests.TestOldObject;
begin
  AssertEquals('object types', 2,
    CountRule('type TP = object X: Int; end; TQ = packed object end;',
      'MIG-OBJECT'));
  AssertEquals('of object is a method pointer', 0,
    CountRule('type TE = procedure of object;', 'MIG-OBJECT'));
end;

procedure TReviewRuleTests.TestVariantAndVariantPart;
begin
  AssertEquals('Variant', 1, CountRule('var V: Variant;', 'MIG-VARIANT'));
  AssertEquals('variant part', 1,
    CountRule('type TR = record' + NL + '  case Kind: Int of' + NL +
      '    0: (I: Int);' + NL + '    1: (F: Float64);' + NL + 'end;',
      'MIG-VARIANT'));
  AssertEquals('case in code is not a variant part', 0,
    CountRule('type TR = record X: Int; end;' + NL +
      'begin case X of 1: ; end; end.', 'MIG-VARIANT'));
end;

procedure TReviewRuleTests.TestAbsolute;
begin
  AssertEquals('absolute', 1,
    CountRule('var X: Int; Y: UInt absolute X;', 'MIG-ABSOLUTE'));
end;

procedure TReviewRuleTests.TestFillChar;
begin
  AssertTrue('FillByte', Has(MessageOf('FillChar(R, SizeOf(R), 0);',
    'MIG-FILLCHAR'), 'FillByte'));
end;

procedure TReviewRuleTests.TestUntypedLists;
begin
  AssertEquals('TList and TFPList without type arguments', 2,
    CountRule('var A: TList; B: TFPList; C: TList<Int>;', 'MIG-LIST'));
  AssertTrue('TFPGMap is TDictionary', Has(MessageOf(
    'var M: TFPGMap<string, Int>;', 'MIG-LIST'), 'TDictionary'));
end;

procedure TReviewRuleTests.TestDestructorThatOnlyFrees;
begin
  AssertEquals('only frees', 1,
    CountRule('destructor TA.Destroy;' + NL + 'begin' + NL +
      '  FList.Free;' + NL + '  FreeAndNil(FMap);' + NL +
      '  FName := nil;' + NL + '  inherited Destroy;' + NL + 'end;',
      'MIG-DESTRUCTOR'));
  AssertEquals('does more', 0,
    CountRule('destructor TA.Destroy;' + NL + 'begin' + NL +
      '  FList.Free;' + NL + '  CloseHandle(FHandle);' + NL +
      '  inherited Destroy;' + NL + 'end;', 'MIG-DESTRUCTOR'));
end;

{ ---- redesign ---- }

procedure TRedesignRuleTests.TestStreams;
begin
  AssertEquals('stream types and Position', 3,
    CountRule('var F: TFileStream; M: TMemoryStream; begin ' +
      'M.Position := 0; end.', 'MIG-STREAM'));
  AssertEquals('Position elsewhere is not a stream', 0,
    CountRule('Bar.Position := 3;', 'MIG-STREAM'));
  AssertEquals('redesign', 'redesign',
    KindOf('var S: TStream;', 'MIG-STREAM'));
end;

procedure TRedesignRuleTests.TestTextFiles;
begin
  AssertEquals('TextFile, Text, AssignFile, CloseFile', 4,
    CountRule('var F: TextFile; G: Text; begin AssignFile(F, N); ' +
      'CloseFile(F); end.', 'MIG-TEXTFILE'));
  AssertEquals('Text as a name is silent', 0,
    CountRule('Edit.Text := Text;', 'MIG-TEXTFILE'));
end;

procedure TRedesignRuleTests.TestFindFirst;
begin
  AssertEquals('the loop', 4,
    CountRule('var R: TSearchRec; begin if FindFirst(M, 0, R) = 0 then ' +
      'repeat until FindNext(R) <> 0; FindClose(R); end.', 'MIG-FINDFIRST'));
end;

procedure TRedesignRuleTests.TestStringListNameValue;
begin
  AssertEquals('name-value and delimited members', 4,
    CountRule('S := L.Values[''a'']; I := L.IndexOfName(''a''); ' +
      'L.Delimiter := '',''; L.DelimitedText := T;', 'MIG-STRINGLIST'));
  AssertTrue('TDictionary', Has(MessageOf('S := L.Values[''a''];',
    'MIG-STRINGLIST'), 'TDictionary'));
end;

procedure TRedesignRuleTests.TestDatesAndTimes;
begin
  AssertEquals('Now, FormatDateTime, EncodeDate', 3,
    CountRule('S := FormatDateTime(''yyyy'', Now); D := EncodeDate(Y, M, 1);',
      'MIG-DATETIME'));
end;

{ ---- whole sources ---- }

const
  FpcUnit =
    'unit Things;' + NL +
    NL +
    '{$mode objfpc}{$H+}' + NL +
    NL +
    'interface' + NL +
    NL +
    'uses' + NL +
    '  {$IFDEF UNIX}cthreads,{$ENDIF}' + NL +
    '  Classes, SysUtils, fgl;' + NL +
    NL +
    'type' + NL +
    '  TIntList = specialize TFPGList<Integer>;' + NL +
    NL +
    '  TThing = class(TInterfacedObject)' + NL +
    '  private' + NL +
    '    FItems: TIntList;' + NL +
    '    FName: AnsiString;' + NL +
    '  public' + NL +
    '    constructor Create;' + NL +
    '    destructor Destroy; override;' + NL +
    '    class function Make: TThing;' + NL +
    '    function Describe(Sep: Char): string;' + NL +
    '  end;' + NL +
    NL +
    'implementation' + NL +
    NL +
    'constructor TThing.Create;' + NL +
    'begin' + NL +
    '  inherited Create;' + NL +
    '  FItems := TIntList.Create;' + NL +
    'end;' + NL +
    NL +
    'destructor TThing.Destroy;' + NL +
    'begin' + NL +
    '  FreeAndNil(FItems);' + NL +
    '  inherited Destroy;' + NL +
    'end;' + NL +
    NL +
    'class function TThing.Make: TThing;' + NL +
    'begin' + NL +
    '  Result := TThing.Create;' + NL +
    'end;' + NL +
    NL +
    'function TThing.Describe(Sep: Char): string;' + NL +
    'var' + NL +
    '  I: Integer;' + NL +
    'begin' + NL +
    '  Result := StringOfChar(''-'', 3) + PathDelim;' + NL +
    '  for I := 0 to FItems.Count - 1 do' + NL +
    '    Result := Result + IntToStr(FItems[I]) + sLineBreak;' + NL +
    '  if Pos(Sep, Result) = 0 then' + NL +
    '    Result := AnsiUpperCase(Result);' + NL +
    'end;' + NL +
    NL +
    'end.' + NL;

procedure TWholeSourceTests.TestFpcUnit_FixedThenClean;
var
  Fixed1: string;
begin
  Fixed1 := Fixed(FpcUnit);
  AssertEquals('one run fixes everything it can', 0, FixesLeft(FpcUnit));
  AssertTrue('mode line gone', not Has(Fixed1, '{$mode'));
  AssertTrue('uses', Has(Fixed1, 'uses' + NL +
    '  Classes, SysUtils, Generics.Collections, StrUtils;'));
  AssertTrue('list', Has(Fixed1, 'TIntList = TList<Int32>;'));
  AssertTrue('base', Has(Fixed1, 'TThing = class(TObject)'));
  AssertTrue('string', Has(Fixed1, 'FName: string;'));
  AssertTrue('static', Has(Fixed1, 'static function Make: TThing;'));
  AssertTrue('ctor', Has(Fixed1, 'inherited Create();' + NL +
    '  FItems := TIntList.Create();'));
  AssertTrue('FreeAndNil', Has(Fixed1, 'FItems := nil;'));
  AssertTrue('renames', Has(Fixed1, 'DupeString(''-'', 3) + ' +
    'DirectorySeparator;'));
  AssertTrue('the Pos comparison is left for review',
    Has(Fixed1, 'if Pos(Sep, Result) = 0 then'));
  AssertEquals('Char twice, Pos, and the destructor are review', 4,
    Scan(Fixed1).CountOf(fkReview));
end;

procedure TWholeSourceTests.TestEveryRule_InCatalogue;
var
  R: TMigrationReport;
  I: Int;
begin
  R := Scan(FpcUnit + 'with A do; label 1; {$IF X}{$I a.inc}{$R a}' +
    'var V: Variant; T: TFileStream; F: TextFile; S: TSearchRec; ' +
    'X := L.Values[A] + FormatDateTime(A, B); FillChar(A, 1, 0); ' +
    'procedure Q(var A); type O = object end; Y: Int absolute Z; ' +
    'M: TList; resourcestring Z = ''''; ' +
    'uses DOM; type IA = interface [''{0}''] end; ' +
    'TB = class abstract end; SameStr(A, B); X.FreeObjects := True;');
  for I := 0 to R.Count() - 1 do
    AssertTrue('in the catalogue: ' + R[I].RuleId,
      FindRule(R[I].RuleId) <> nil);
  AssertTrue('many rules seen', R.Count() > 30);
end;

initialization
  RegisterTest(TCallingConventionRuleTests);
  RegisterTest(TDirectiveRuleTests);
  RegisterTest(TDeclarationRuleTests);
  RegisterTest(TTypeRuleTests);
  RegisterTest(TUnitRuleTests);
  RegisterTest(TRoutineRuleTests);
  RegisterTest(TParensRuleTests);
  RegisterTest(TStringIndexRuleTests);
  RegisterTest(TReviewRuleTests);
  RegisterTest(TRedesignRuleTests);
  RegisterTest(TWholeSourceTests);

end.
