{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.enumnames;

{ Enumeration names (ADR-0143): TEnum.NameOf, TEnum.FromName and
  TEnum.TryFromName on every enumeration type, and the enum ... end form
  that gives a member a display name.  Front-end rules here; the programs
  that run are in cp.test.e2e.enumnames. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, uStrCompat, StrUtils, cp.test.harness;

type
  TEnumNamesTests = class(TTestCase)
  published
    procedure TestParse_EnumForm_DisplayNames;
    procedure TestParse_EnumForm_MemberWithoutDisplayName;
    procedure TestParse_EnumForm_TrailingSemicolonOptional;
    procedure TestParse_EnumAsIdentifier_StillParses;
    procedure TestSemantic_NameOf_IsString;
    procedure TestSemantic_FromName_IsTheEnumType;
    procedure TestSemantic_TryFromName_IsBoolean;
    procedure TestSemantic_NameOf_WrongArgType_Rejected;
    procedure TestSemantic_NameOf_WrongArgCount_Rejected;
    procedure TestSemantic_TryFromName_NeedsAVariable;
    procedure TestSemantic_FromName_WithoutSysUtils_NamesTheRule;
    procedure TestSemantic_DuplicateDisplayName_Rejected;
    procedure TestSemantic_EmptyDisplayName_Rejected;
    procedure TestSemantic_MemberNamedNameOf_StillAMember;
    procedure TestDebug_GeneratedRoutine_HasNoLines;
  end;

implementation

const
  Dir =
    '''
        program P;
        type
          TDir = (dNorth, dEast, dSouth, dWest);
        var
          D: TDir;
          S: string;
          B: Boolean;
        begin
    ''';

function EnumDefOf(AProg: TProgram): TEnumTypeDef;
begin
  Result := TEnumTypeDef(TTypeDecl(AProg.Block.TypeDecls.Items[0]).Def);
end;

procedure TEnumNamesTests.TestParse_EnumForm_DisplayNames;
var
  Prog: TProgram;
  E: TEnumTypeDef;
begin
  Prog := ParseProgram(
    '''
        program P;
        type
          TStatus = enum
            sOk = ('OK'),
            sNotFound = ('Not Found');
          end;
        begin
        end.
        ''');
  try
    E := EnumDefOf(Prog);
    AssertEquals('members', 2, E.Members.Count);
    AssertEquals('member 1', 'sNotFound', E.Members.Strings[1]);
    AssertEquals('ordinal 1', 1, E.OrdinalAt(1));
    AssertEquals('display 0', 'OK', E.DisplayNameAt(0));
    AssertEquals('display 1', 'Not Found', E.DisplayNameAt(1));
  finally
    Prog.Free();
  end;
end;

procedure TEnumNamesTests.TestParse_EnumForm_MemberWithoutDisplayName;
var
  Prog: TProgram;
  E: TEnumTypeDef;
begin
  Prog := ParseProgram(
    '''
        program P;
        type
          TDir = enum
            dNorth = ('North'),
            dSouth
          end;
        begin
        end.
        ''');
  try
    E := EnumDefOf(Prog);
    AssertEquals('display 0', 'North', E.DisplayNameAt(0));
    AssertEquals('no display 1', '', E.DisplayNameAt(1));
  finally
    Prog.Free();
  end;
end;

procedure TEnumNamesTests.TestParse_EnumForm_TrailingSemicolonOptional;
var
  Prog: TProgram;
begin
  Prog := ParseProgram(
    '''
        program P;
        type
          TA = enum a1 = ('one'), a2 = ('two') end;
          TB = enum b1 = ('one'); end;
        begin
        end.
        ''');
  try
    AssertEquals('two types', 2, Prog.Block.TypeDecls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TEnumNamesTests.TestParse_EnumAsIdentifier_StillParses;
begin
  { a type named Enum aliases as before, and a field may be named enum }
  AssertEquals('enum is a contextual word', '', SemanticError(
    '''
        program P;
        type
          Enum = Int32;
          TAlias = Enum;
          TRec = record
            enum: TAlias;
          end;
        var
          R: TRec;
        begin
          R.enum := 1;
          WriteLn(R.enum)
        end.
        '''));
end;

procedure TEnumNamesTests.TestSemantic_NameOf_IsString;
begin
  AssertEquals('NameOf gives a string', '',
    SemanticError(Dir + 'S := TDir.NameOf(D); S := TDir.NameOf(dWest) end.'));
end;

procedure TEnumNamesTests.TestSemantic_FromName_IsTheEnumType;
begin
  { the in-process harness loads no units: a class of SysUtils' name
    stands in for EConvertError }
  AssertEquals('FromName gives the enumeration', '', SemanticError(
    '''
        program P;
        type
          EConvertError = class
          public
            constructor Create(const AMsg: string);
          end;
          TDir = (dNorth, dEast, dSouth, dWest);
        constructor EConvertError.Create(const AMsg: string);
        begin
        end;
        var
          D: TDir;
        begin
          D := TDir.FromName('dSouth')
        end.
        '''));
end;

procedure TEnumNamesTests.TestSemantic_TryFromName_IsBoolean;
begin
  AssertEquals('TryFromName gives a Boolean', '',
    SemanticError(Dir + 'B := TDir.TryFromName(''dEast'', D); ' +
      'if TDir.TryFromName(S, D) then WriteLn(1) end.'));
end;

procedure TEnumNamesTests.TestSemantic_NameOf_WrongArgType_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError(Dir + 'S := TDir.NameOf(3) end.');
  AssertTrue('names the expected type, got: ' + Msg,
    Pos('TDir.NameOf takes a value of type TDir', Msg) >= 0);
end;

procedure TEnumNamesTests.TestSemantic_NameOf_WrongArgCount_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError(Dir + 'S := TDir.NameOf() end.');
  AssertTrue('names the arguments, got: ' + Msg,
    Pos('TDir.NameOf takes one argument', Msg) >= 0);
  Msg := SemanticError(Dir + 'B := TDir.TryFromName(S) end.');
  AssertTrue('names the arguments, got: ' + Msg,
    Pos('TDir.TryFromName takes two arguments', Msg) >= 0);
end;

procedure TEnumNamesTests.TestSemantic_TryFromName_NeedsAVariable;
var
  Msg: string;
begin
  Msg := SemanticError(Dir + 'B := TDir.TryFromName(S, dNorth) end.');
  AssertTrue('names the variable rule, got: ' + Msg,
    Pos('a variable of type TDir', Msg) >= 0);
end;

procedure TEnumNamesTests.TestSemantic_FromName_WithoutSysUtils_NamesTheRule;
var
  Msg: string;
begin
  Msg := SemanticError(Dir + 'D := TDir.FromName(S) end.');
  AssertTrue('names SysUtils, got: ' + Msg, Pos('SysUtils', Msg) >= 0);
  AssertTrue('names TryFromName, got: ' + Msg,
    Pos('TDir.TryFromName', Msg) >= 0);
end;

procedure TEnumNamesTests.TestSemantic_DuplicateDisplayName_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError(
    '''
        program P;
        type
          TA = enum a1 = ('One'), a2 = ('one') end;
        begin
        end.
        ''');
  AssertTrue('names the duplicate, got: ' + Msg,
    Pos('''one'' names both a1 and a2', Msg) >= 0);
  { a display name may not repeat another member's own name either }
  Msg := SemanticError(
    '''
        program P;
        type
          TA = enum a1 = ('a2'), a2 end;
        begin
        end.
        ''');
  AssertTrue('names the clash, got: ' + Msg,
    Pos('''a2'' names both a1 and a2', Msg) >= 0);
end;

procedure TEnumNamesTests.TestSemantic_EmptyDisplayName_Rejected;
var
  Msg: string;
  Prog: TProgram;
begin
  Msg := '';
  try
    Prog := ParseProgram(
      '''
          program P;
          type
            TA = enum a1 = (''), a2 end;
          begin
          end.
          ''');
    Prog.Free();
  except
    on E: EParseError do
      Msg := E.Message;
  end;
  AssertTrue('names the empty name, got: ' + Msg,
    Pos('a1 has an empty name', Msg) >= 0);
end;

procedure TEnumNamesTests.TestSemantic_MemberNamedNameOf_StillAMember;
begin
  { TK.NameOf without arguments is the member; with one it is the name }
  AssertEquals('member and name both resolve', '', SemanticError(
    '''
        program P;
        type
          TK = (NameOf, Other);
        var
          K: TK;
          S: string;
        begin
          K := TK.NameOf;
          S := TK.NameOf(K)
        end.
        '''));
end;

procedure TEnumNamesTests.TestDebug_GeneratedRoutine_HasNoLines;
const
  Head = 'program P; type TDir = (dNorth, dEast); var S: string; begin ';
var
  Target: string;
  Plain, Named: Int;

  function LineLabels(const AAsm: string): Int;
  var
    I: Int;
  begin
    Result := 0;
    { statement labels .Ldbg_N, not a routine's end label .Ldbg_end_N }
    I := Pos('.Ldbg_', AAsm);
    while I >= 0 do
    begin
      if (I + 6 < Length(AAsm)) and (StrAt(AAsm, I + 6) >= Ord('0')) and
         (StrAt(AAsm, I + 6) <= Ord('9')) then
        Result := Result + 1;
      I := PosEx('.Ldbg_', AAsm, I + 1);
    end;
  end;

begin
  { the routine is generated from text: its statements' lines are the
    text's, which a debugger would show as lines of the user's file
    (stepping into TDir.NameOf stopped at line 1) }
  Target := TargetX86_64;
  while Target <> '' do
  begin
    Plain := LineLabels(GenAsmDebug(Head + 'S := ''dEast''; WriteLn(S) end.', Target));
    Named := LineLabels(GenAsmDebug(Head + 'S := TDir.NameOf(dEast); WriteLn(S) end.', Target));
    AssertEquals(Target + ': no line facts beyond the program''s own', Plain, Named);
    if Target = TargetX86_64 then
      Target := TargetArm64
    else
      Target := '';
  end;
end;

initialization
  RegisterTest(TEnumNamesTests);

end.
