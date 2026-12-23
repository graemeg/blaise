{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.builtinargs;

{ Argument types of the compiler's built-in routines.  A built-in arm
  analysed its arguments but never compared them with the parameter type,
  so Pos('a', N) compiled and segfaulted and FileExists(5) printed False
  (BUG-20261106-builtin-arg-types-unchecked).  An ordinary routine with a
  string parameter rejects the same call; a built-in must too. }

interface

uses
  Classes, SysUtils, blaise.testing, blaise.codegen.target, cp.test.harness;

type
  TBuiltinArgTypeTests = class(TTestCase)
  private
    procedure AssertRejected(const ACall, AWant: string);
    procedure AssertAccepted(const ACall: string);
  published
    procedure TestKeptCastOfCallResult_Rejected;
    procedure TestKeptCastOfVariable_Accepted;
    procedure TestCastToDynArrayOrSet_Rejected;
    procedure TestPos_IntegerArgument_Rejected;
    procedure TestPosEx_IntegerArgument_Rejected;
    procedure TestFileBuiltins_IntegerArgument_Rejected;
    procedure TestStringBuiltins_NonStringArgument_Rejected;
    procedure TestPathBuiltins_NonStringArgument_Rejected;
    procedure TestPChar_ToStringBuiltin_Rejected;
    procedure TestIntegerBuiltins_StringArgument_Rejected;
    procedure TestFloatBuiltin_StringArgument_Rejected;
    procedure TestOrdinalNonNumber_ToIntegerBuiltin_Rejected;
    procedure TestOtherStringBuiltins_NonStringArgument_Rejected;
    procedure TestFileProcedures_NonStringArgument_Rejected;
    procedure TestValidArguments_Accepted;
  end;

implementation

function ProgramFor(const AExpr: string): string;
begin
  Result :=
    'program P;' + #10 +
    'type TE = (eA, eB);' + #10 +
    'var N: Int; S: string; B: Boolean; C: PChar; D: Float64; E: TE;' + #10 +
    '    W: UInt16; U: UInt64; I8: Int8;' + #10 +
    'begin' + #10 +
    '  S := ''x''; C := PChar(S); N := 0; D := 0.0; E := eA;' + #10 +
    '  WriteLn(' + AExpr + ')' + #10 +
    'end.' + #10;
end;

{ A program whose main block is ABody, with a string, an object and the
  functions that make them. }
function KeptCastProgram(const ABody: string; const ARoutine: string = ''): string;
begin
  Result :=
    'program KeptCast;' + #10 +
    'type' + #10 +
    '  TObj = class F: PChar; Name: string; end;' + #10 +
    '  TSub = class(TObj) end;' + #10 +
    '  PPChar = ^PChar;' + #10 +
    '  TRec = record F: Pointer; end;' + #10 +
    '  TNameRec = record Name: string; end;' + #10 +
    '  TColor = (clRed, clBlue);' + #10 +
    'const K = ''konst'';' + #10 +
    'var S: string; O: TObj; R: TRec; P: Pointer; C: PChar; B: PByte;' + #10 +
    '    A: array[0..1] of PChar; D: array of PChar; H: Int64; U: UInt;' + #10 +
    '    Q: PPChar; Bo: Boolean; Col: TColor; By: Byte; I32: Int32;' + #10 +
    '    Objs: array of TObj;' + #10 +
    'function GetS(): string; begin Result := S; end;' + #10 +
    'function MakeObj(): TObj; begin Result := TObj.Create(); end;' + #10 +
    'function Keep(): PChar; begin Result := PChar(S); end;' + #10 +
    'function GetRec(): TNameRec; begin Result.Name := S + S; end;' + #10 +
    'type TStrs = array of string; TObjs = array of TObj;' + #10 +
    'function GetArr(): TStrs; begin SetLength(Result, 1); Result[0] := S + S; end;' + #10 +
    'function GetObjs(): TObjs; begin SetLength(Result, 1); Result[0] := TObj.Create(); end;' + #10 +
    ARoutine + #10 +
    'begin' + #10 +
    '  S := ''x''; O := TObj.Create();' + #10 +
    ABody + #10 +
    'end.' + #10;
end;

{ A pointer cast of a string or class call result is released at the end
  of its statement, so storing it is refused
  (BUG-20261223-kept-cast-of-transient); used within the statement it is
  fine, and so is a cast of anything that outlives the statement. }
procedure TBuiltinArgTypeTests.TestKeptCastOfCallResult_Rejected;
const
  WANT = 'dangles once the statement ends';
var
  Saved: TTargetDesc;

  procedure Rejected(const ABody: string);
  var
    Msg: string;
  begin
    Msg := SemanticError(KeptCastProgram(ABody));
    AssertTrue(ABody + ' rejected, got: ' + Msg, Pos(WANT, Msg) >= 0);
  end;

  procedure Accepted(const ABody: string);
  begin
    AssertEquals(ABody + ' accepted', '', SemanticError(KeptCastProgram(ABody)));
  end;

begin
  Rejected('C := PChar(GetS());');
  Rejected('C := PChar(S + ''y'');');
  Rejected('P := Pointer(GetS());');
  Rejected('P := Pointer(MakeObj());');
  Rejected('B := PByte(GetS());');
  Rejected('B := PByte(PChar(GetS()));');
  Rejected('O.F := PChar(GetS());');
  Rejected('R.F := Pointer(GetS());');
  Rejected('A[0] := PChar(GetS());');
  { 14cfbf87 releases the operand of an integer cast too }
  Rejected('H := Int64(MakeObj());');
  Rejected('U := UInt(GetS());');
  Rejected('P := Pointer(Int64(MakeObj()));');
  { a store through a pointer, an array literal's element }
  Rejected('Q := @C; Q^ := PChar(GetS());');
  Rejected('D := [PChar(GetS())];');
  { a field of an object released at the end of the statement }
  Rejected('C := PChar(MakeObj().Name);');
  { a field of a record, an element of a dynamic array, a call returns }
  Rejected('C := PChar(GetRec().Name);');
  Rejected('C := PChar(GetArr()[0]);');
  Rejected('P := Pointer(GetObjs()[0]);');
  Rejected('C := PChar(TSub(MakeObj()).Name);');
  { array literals in a concatenation, Concat and Insert }
  Rejected('D := D + [PChar(S + S)];');
  Rejected('D := Concat(D, [PChar(GetS())]);');
  Rejected('Insert(PChar(GetS()), D, 0);');
  { an address computed from such a cast }
  Rejected('C := PChar(GetS()) + 1;');
  Rejected('C := PChar(GetS()) - 0;');
  Rejected('C := PChar(Pointer(GetS()) + 0);');
  Rejected('P := Pointer(Int64(MakeObj()) + 8);');
  AssertTrue('Result := PChar(GetS()) + 1 rejected', Pos(WANT, SemanticError(
    KeptCastProgram('', 'function Leak(): PChar; begin Result := PChar(GetS()) + 1; end;'))) >= 0);
  { a 32-bit integer holds the whole address on a 32-bit target }
  Saved := GTarget;
  try
    AssertTrue('linux-i386 parses', ParseTargetName('linux-i386', GTarget));
    Rejected('I32 := Int32(MakeObj());');
  finally
    GTarget := Saved;
  end;
  AssertTrue('Exit(PChar(GetS())) rejected', Pos(WANT, SemanticError(
    KeptCastProgram('', 'function Leak(): PChar; begin Exit(PChar(GetS())); end;'))) >= 0);
  AssertTrue('Result := Pointer(MakeObj()) rejected', Pos(WANT, SemanticError(
    KeptCastProgram('', 'function Leak(): Pointer; begin Result := Pointer(MakeObj()); end;'))) >= 0);
end;

procedure TBuiltinArgTypeTests.TestKeptCastOfVariable_Accepted;
var
  Src: string;
begin
  Src := KeptCastProgram('');
  AssertEquals('Keep', '', SemanticError(Src));
  Src := KeptCastProgram('  C := PChar(S); C := PChar(''lit''); C := PChar(K);' +
    ' P := Pointer(O); P := Pointer(S); B := PByte(PChar(S));' +
    ' WriteLn(string(PChar(GetS())));' +
    { class casts and as of a variable are no temporaries }
    ' P := Pointer(TSub(O)); P := Pointer(O as TSub); H := Int64(O);' +
    ' C := PChar(O.Name); Q := @C; Q^ := PChar(S); D := [PChar(S)];' +
    ' D := D + [PChar(S)]; Insert(PChar(S), D, 0); Objs := GetObjs();' +
    ' P := Pointer(Objs[0]);' +
    { a narrow cast holds no address }
    ' Bo := Boolean(Int64(MakeObj())); Bo := Boolean(MakeObj());' +
    ' Col := TColor(MakeObj()); By := Byte(Int64(MakeObj()));' +
    ' I32 := Int32(MakeObj()); C := PChar(S) + 1; H := Int64(O) + 8;');
  AssertEquals('variables, literals, constants and use within a statement',
    '', SemanticError(Src));
end;

{ A cast to a dynamic array or a set type has no lowering: refused with a
  message, where the backends raised an internal error
  (BUG-20261223-dynarray-set-cast-unlowered); record and static array
  casts stay. }
procedure TBuiltinArgTypeTests.TestCastToDynArrayOrSet_Rejected;
const
  WANT = 'is not supported: assign the value';

  function Prog(const ABody: string): string;
  begin
    Result :=
      'program CastKinds;' + #10 +
      'type TSA = array of string; TSB = array of string;' + #10 +
      '  TC = (cA, cB); TS = set of TC;' + #10 +
      '  TR = record A: Int; end; TR2 = record A: Int; end;' + #10 +
      '  TA = array[0..1] of Int; TB = array[0..1] of Int;' + #10 +
      'var D: TSA; E: TSB; St: TS; S: string; R: TR; R2: TR2; A: TA; B: TB;' + #10 +
      'begin' + #10 + ABody + #10 + 'end.' + #10;
  end;

  procedure Rejected(const ABody: string);
  var
    Msg: string;
  begin
    Msg := SemanticError(Prog(ABody));
    AssertTrue(ABody + ' rejected, got: ' + Msg, Pos(WANT, Msg) >= 0);
  end;

begin
  Rejected('D := TSA([''a'', ''b'']);');
  Rejected('S := TSA([''a''])[0];');
  Rejected('D := TSA(E);');
  Rejected('St := TS([cA]);');
  AssertEquals('record and static array casts', '',
    SemanticError(Prog('R := TR(R2); A := TA(B); D := [''a'']; St := [cA];')));
end;

procedure TBuiltinArgTypeTests.AssertRejected(const ACall, AWant: string);
var
  Msg: string;
begin
  Msg := SemanticError(ProgramFor(ACall));
  AssertTrue(ACall + ' rejected naming ' + AWant + ', got: ' + Msg,
    Pos(AWant, Msg) >= 0);
end;

procedure TBuiltinArgTypeTests.AssertAccepted(const ACall: string);
begin
  AssertEquals(ACall + ' accepted', '', SemanticError(ProgramFor(ACall)));
end;

procedure TBuiltinArgTypeTests.TestPos_IntegerArgument_Rejected;
begin
  AssertRejected('Pos(''a'', N)', 'argument of ''Pos'' must be a string');
  AssertRejected('Pos(N, ''abc'')', 'argument of ''Pos'' must be a string');
  { a string subscript is a byte, not a one-character string }
  AssertRejected('Pos(S[0], ''abc'')', 'argument of ''Pos'' must be a string');
end;

procedure TBuiltinArgTypeTests.TestPosEx_IntegerArgument_Rejected;
begin
  AssertRejected('PosEx(''a'', N, 0)', 'argument of ''PosEx'' must be a string');
end;

procedure TBuiltinArgTypeTests.TestFileBuiltins_IntegerArgument_Rejected;
begin
  AssertRejected('FileExists(5)', 'argument of ''FileExists'' must be a string');
  AssertRejected('DirectoryExists(N)', 'argument of ''DirectoryExists'' must be a string');
  AssertRejected('FileAge(N)', 'argument of ''FileAge'' must be a string');
  AssertRejected('ForceDirectories(B)', 'argument of ''ForceDirectories'' must be a string');
  AssertRejected('ReadFile(N)', 'argument of ''ReadFile'' must be a string');
  AssertRejected('ListDir(N)', 'argument of ''ListDir'' must be a string');
  AssertRejected('RenameFile(S, N)', 'argument of ''RenameFile'' must be a string');
  AssertRejected('SetCurrentDir(N)', 'argument of ''SetCurrentDir'' must be a string');
end;

procedure TBuiltinArgTypeTests.TestStringBuiltins_NonStringArgument_Rejected;
begin
  AssertRejected('UpperCase(N)', 'argument of ''UpperCase'' must be a string');
  AssertRejected('LowerCase(N)', 'argument of ''LowerCase'' must be a string');
  AssertRejected('Trim(B)', 'argument of ''Trim'' must be a string');
  AssertRejected('SameText(N, ''a'')', 'argument of ''SameText'' must be a string');
  AssertRejected('CompareStr(''a'', N)', 'argument of ''CompareStr'' must be a string');
  AssertRejected('CompareText(N, ''a'')', 'argument of ''CompareText'' must be a string');
  AssertRejected('StrToInt(N)', 'argument of ''StrToInt'' must be a string');
  AssertRejected('StrToInt64(N)', 'argument of ''StrToInt64'' must be a string');
  AssertRejected('StrToDouble(N)', 'argument of ''StrToDouble'' must be a string');
  AssertRejected('GetEnvVar(N)', 'argument of ''GetEnvVar'' must be a string');
  AssertRejected('Exec(N)', 'argument of ''Exec'' must be a string');
  AssertRejected('Copy(N, 0, 1)', 'argument of ''Copy'' must be a string');
end;

procedure TBuiltinArgTypeTests.TestPathBuiltins_NonStringArgument_Rejected;
begin
  AssertRejected('ExtractFileName(N)', 'argument of ''ExtractFileName'' must be a string');
  AssertRejected('ExtractFileExt(D)', 'argument of ''ExtractFileExt'' must be a string');
  AssertRejected('ChangeFileExt(S, N)', 'argument of ''ChangeFileExt'' must be a string');
  AssertRejected('IncludeTrailingPathDelimiter(N)',
    'argument of ''IncludeTrailingPathDelimiter'' must be a string');
  AssertRejected('GetTempFileName(S, N)', 'argument of ''GetTempFileName'' must be a string');
end;

procedure TBuiltinArgTypeTests.TestPChar_ToStringBuiltin_Rejected;
begin
  { a PChar has no string header for the built-in to read its length from }
  AssertRejected('Pos(''x'', C)', 'string(');
  AssertRejected('UpperCase(C)', 'string(');
end;

procedure TBuiltinArgTypeTests.TestIntegerBuiltins_StringArgument_Rejected;
begin
  AssertRejected('IntToStr(''a'')', 'argument of ''IntToStr'' must be an integer');
  AssertRejected('Int64ToStr(S)', 'argument of ''Int64ToStr'' must be an integer');
  AssertRejected('UInt64ToStr(B)', 'argument of ''UInt64ToStr'' must be an integer');
  AssertRejected('Chr(S)', 'argument of ''Chr'' must be an integer');
end;

procedure TBuiltinArgTypeTests.TestFloatBuiltin_StringArgument_Rejected;
begin
  AssertRejected('DoubleToStr(S)', 'argument of ''DoubleToStr'' must be a number');
end;

procedure TBuiltinArgTypeTests.TestOrdinalNonNumber_ToIntegerBuiltin_Rejected;
begin
  { an enum or Boolean is an ordinal, not a number: write Ord(E) }
  AssertRejected('IntToStr(E)', 'argument of ''IntToStr'' must be an integer');
  AssertRejected('IntToStr(B)', 'argument of ''IntToStr'' must be an integer');
  AssertRejected('DoubleToStr(E)', 'argument of ''DoubleToStr'' must be a number');
end;

procedure TBuiltinArgTypeTests.TestOtherStringBuiltins_NonStringArgument_Rejected;
begin
  AssertRejected('OrdAt(N, 0)', 'argument of ''OrdAt'' must be a string');
  AssertRejected('OrdAt(S, S)', 'argument of ''OrdAt'' must be an integer');
  AssertRejected('UpCase(B)', 'argument of ''UpCase'' must be a string or a character code');
  AssertRejected('Format(N, [1])', 'argument of ''Format'' must be a string');
end;

{ The procedure built-ins, as statements rather than WriteLn arguments. }
procedure TBuiltinArgTypeTests.TestFileProcedures_NonStringArgument_Rejected;
var
  Msg: string;
  I: Int;
  Calls: array[0..5] of string;
  Wants: array[0..5] of string;
begin
  Calls[0] := 'WriteFile(5, ''x'')';
  Wants[0] := 'argument of ''WriteFile'' must be a string';
  Calls[1] := 'WriteFile(''f'', 5)';
  Wants[1] := 'argument of ''WriteFile'' must be a string';
  Calls[2] := 'AppendFile(''f'', 5)';
  Wants[2] := 'argument of ''AppendFile'' must be a string';
  Calls[3] := 'DeleteFile(5)';
  Wants[3] := 'argument of ''DeleteFile'' must be a string';
  Calls[4] := 'RemoveDir(5)';
  Wants[4] := 'argument of ''RemoveDir'' must be a string';
  Calls[5] := 'ProcessAddArg(ProcessCreate(), 5)';
  Wants[5] := 'argument of ''ProcessAddArg'' must be a string';
  for I := 0 to 5 do
  begin
    Msg := SemanticError('program P;' + #10 + 'begin' + #10 + '  ' +
      Calls[I] + #10 + 'end.' + #10);
    AssertTrue(Calls[I] + ' rejected, got: ' + Msg, Pos(Wants[I], Msg) >= 0);
  end;
  AssertEquals('string arguments accepted', '', SemanticError(
    'program P;' + #10 + 'begin' + #10 +
    '  WriteFile(''f'', ''x''); AppendFile(''f'', ''y''); DeleteFile(''f'')' +
    #10 + 'end.' + #10));
end;

procedure TBuiltinArgTypeTests.TestValidArguments_Accepted;
begin
  AssertAccepted('Pos(''x'', S)');
  AssertAccepted('Pos(Chr(120), S + ''y'')');
  AssertAccepted('PosEx(S, ''abc'', N)');
  AssertAccepted('FileExists(S)');
  AssertAccepted('UpperCase(string(C))');
  AssertAccepted('Copy(S, 0, 1)');
  AssertAccepted('IntToStr(W) + IntToStr(I8) + IntToStr(Ord(E))');
  AssertAccepted('UInt64ToStr(U)');
  AssertAccepted('Int64ToStr(N)');
  AssertAccepted('DoubleToStr(D) + DoubleToStr(N)');
  AssertAccepted('Chr(65)');
  AssertAccepted('StrToInt(''1'') + StrToInt64(S)');
  AssertAccepted('OrdAt(S, 0) + Length(UpCase(S)) + Length(Format(''%d'', [N]))');
  AssertAccepted('UpCase(97) + UpCase(N) + UpCase(Chr(98))');
end;

initialization
  RegisterTest(TBuiltinArgTypeTests);

end.
