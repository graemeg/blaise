{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for blaise-migrate compile-fix: reading the compiler's diagnostics, and
  the edits each one names. }

unit Migration.CompileFix.Tests;

interface

uses
  blaise.testing;

type
  TCompileFixTests = class(TTestCase)
  published
    procedure TestParse_BareReference;
    procedure TestParse_UnknownClassMethodAndStaticMember;
    procedure TestParse_MissingOverload;
    procedure TestParse_UnitNotInUses;
    procedure TestParse_OtherError_None;
    procedure TestParse_UndeclaredStdlibName_NamesItsUnit;
    procedure TestParens_AtColumn;
    procedure TestParens_SkipsLongerNames;
    procedure TestParens_ExpressionFromLineBefore;
    procedure TestParens_AlreadyCalled_Stuck;
    procedure TestOverload_EveryDeclarationInTheClass;
    procedure TestOverload_KeepsExistingDirective;
    procedure TestUses_AddedToFirstClause;
    procedure TestUses_AlreadyThere_Stuck;
  end;

implementation

uses
  SysUtils, Migration.CompileFix;

const
  NL = #10;

procedure TCompileFixTests.TestParse_BareReference;
var
  D: TCompileDiagnostic;
begin
  D := ParseDiagnostic('note: compiling u' + NL +
    'Parse error: Bare reference to ''Foo'' requires () for a call at line ' +
    '3 col 7 in src/q.pas' + NL);
  AssertTrue('parens', D.Kind = cfParens);
  AssertEquals('name', 'Foo', D.Name);
  AssertEquals('line', 3, D.Line);
  AssertEquals('col', 7, D.Col);
  AssertEquals('file', 'src/q.pas', D.FileRef);
end;

procedure TCompileFixTests.TestParse_UnknownClassMethodAndStaticMember;
var
  D: TCompileDiagnostic;
begin
  D := ParseDiagnostic('Semantic error: Unknown class method ''Count'' on ' +
    'type ''TReg'' at line 12 col 9 in Reg.Core');
  AssertTrue('parens', D.Kind = cfParens);
  AssertEquals('name', 'Count', D.Name);
  AssertEquals('unit', 'Reg.Core', D.FileRef);
  D := ParseDiagnostic('Semantic error: Unknown static member ''Instance'' ' +
    'on type ''TApp'' at line 4 col 2 in app');
  AssertTrue('static member', D.Kind = cfParens);
  AssertEquals('static name', 'Instance', D.Name);
end;

procedure TCompileFixTests.TestParse_MissingOverload;
var
  D: TCompileDiagnostic;
begin
  D := ParseDiagnostic('Semantic error: Duplicate method ''TA.Add'' ' +
    '(missing ''overload'' directive?) at line 5 col 15 in things');
  AssertTrue('overload', D.Kind = cfOverload);
  AssertEquals('class', 'TA', D.TypeName);
  AssertEquals('method', 'Add', D.Name);
end;

procedure TCompileFixTests.TestParse_UnitNotInUses;
var
  D: TCompileDiagnostic;
begin
  D := ParseDiagnostic('Semantic error: Undeclared function ''StartsText'' ' +
    '(''StartsText'' is declared in unit ''StrUtils'', which is not in the ' +
    'uses clause) at line 552 col 11 in Migration.Rules');
  AssertTrue('uses', D.Kind = cfUses);
  AssertEquals('unit', 'StrUtils', D.UnitName);
  AssertEquals('file', 'Migration.Rules', D.FileRef);
end;

procedure TCompileFixTests.TestParse_OtherError_None;
begin
  AssertTrue('no fix', ParseDiagnostic('Semantic error: Type mismatch at ' +
    'line 1 col 1 in a').Kind = cfNone);
  AssertTrue('no error', ParseDiagnostic('note: ok').Kind = cfNone);
end;

procedure TCompileFixTests.TestParse_UndeclaredStdlibName_NamesItsUnit;
var
  D: TCompileDiagnostic;
begin
  D := ParseDiagnostic('Semantic error: Undeclared function ''StartsStr'' ' +
    'at line 17 col 6 in main');
  AssertTrue('uses', D.Kind = cfUses);
  AssertEquals('StrUtils', 'StrUtils', D.UnitName);
  D := ParseDiagnostic('Semantic error: Unknown type ''TDictionary'' at ' +
    'line 3 col 9 in main');
  AssertEquals('a type', 'Generics.Collections', D.UnitName);
  AssertTrue('an unknown name has no fix', ParseDiagnostic('Semantic error: ' +
    'Undeclared function ''Frob'' at line 1 col 1 in main').Kind = cfNone);
end;

procedure TCompileFixTests.TestParens_AtColumn;
var
  S: string;
begin
  AssertTrue('applied', ApplyParens('begin' + NL + '  X := Count + Count;' + NL,
    2, 16, 'Count', S));
  AssertEquals('the second one', 'begin' + NL + '  X := Count + Count();' + NL,
    S);
end;

procedure TCompileFixTests.TestParens_SkipsLongerNames;
var
  S: string;
begin
  AssertTrue('applied', ApplyParens('X := Parser.Parse;', 1, 6, 'Parse', S));
  AssertEquals('whole words only', 'X := Parser.Parse();', S);
end;

procedure TCompileFixTests.TestParens_ExpressionFromLineBefore;
var
  S: string;
begin
  AssertTrue('applied', ApplyParens('X := A.Total +' + NL + '  B;', 2, 3,
    'A.Total', S));
  AssertEquals('on the line before', 'X := A.Total() +' + NL + '  B;', S);
end;

procedure TCompileFixTests.TestParens_AlreadyCalled_Stuck;
var
  S: string;
begin
  AssertFalse('nothing to add', ApplyParens('X := Foo();', 1, 6, 'Foo', S));
end;

procedure TCompileFixTests.TestOverload_EveryDeclarationInTheClass;
var
  S: string;
begin
  AssertTrue('applied', ApplyOverload('type TA = class' + NL +
    '  procedure Add(I: Int);' + NL + '  procedure Add(S: string); virtual;' +
    NL + '  procedure Other;' + NL + 'end;' + NL +
    'procedure TA.Add(I: Int); begin end;', 'TA', 'Add', S));
  AssertEquals('both declarations, not the body', 'type TA = class' + NL +
    '  procedure Add(I: Int); overload;' + NL +
    '  procedure Add(S: string); overload; virtual;' + NL +
    '  procedure Other;' + NL + 'end;' + NL +
    'procedure TA.Add(I: Int); begin end;', S);
end;

procedure TCompileFixTests.TestOverload_KeepsExistingDirective;
var
  S: string;
begin
  AssertTrue('applied', ApplyOverload('type TA = class' + NL +
    '  function F(I: Int): Int; overload;' + NL + '  function F: Int;' + NL +
    'end;', 'TA', 'F', S));
  AssertEquals('only the one without', 'type TA = class' + NL +
    '  function F(I: Int): Int; overload;' + NL +
    '  function F: Int; overload;' + NL + 'end;', S);
end;

procedure TCompileFixTests.TestUses_AddedToFirstClause;
var
  S: string;
begin
  AssertTrue('applied', ApplyUses('unit U; interface uses SysUtils; ' +
    'implementation end.', 'StrUtils', S));
  AssertEquals('added', 'unit U; interface uses SysUtils, StrUtils; ' +
    'implementation end.', S);
end;

procedure TCompileFixTests.TestUses_AlreadyThere_Stuck;
var
  S: string;
begin
  AssertFalse('present', ApplyUses('uses StrUtils;', 'StrUtils', S));
end;

initialization
  RegisterTest(TCompileFixTests);

end.
