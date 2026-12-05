{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.arm64operands;

{ arm64 lowering of integer binary operators: an operand that is a leaf (a
  literal, a constant, a variable in a register or a whole frame slot) is
  loaded straight into its operand register, rather than the left operand
  being parked on the stack while the right one is evaluated. }

interface

uses
  Classes, SysUtils, blaise.testing, uStrCompat, cp.test.harness;

type
  TArm64OperandTests = class(TTestCase)
  private
    { The arm64 assembly of routine ASym (its label line to its ret). }
    function RoutineAsm(const ASrc, ASym: string): string;
  published
    { A * B with both in frame slots: B is loaded into x1, nothing is
      parked on the stack. }
    procedure TestLeafRightOperand_NotParked;
    { A + F(): A is a leaf, the call is not; with A promoted the call is
      evaluated first and A read after it, nothing parked. }
    procedure TestPromotedLeafLeftOperand_NotParked;
    { A + F() with A in a frame slot whose address is taken: F could write
      A, so A is read first and parked across the call. }
    procedure TestSlotLeftOperandBeforeCall_StillParked;
    { I + 1 and I - 3: the literal is an immediate operand. }
    procedure TestAddSubSmallLiteral_Immediate;
    { A literal too large for the immediate field is loaded into x1. }
    procedure TestAddLargeLiteral_LoadedIntoX1;
    { SumBytes's promoted loop parks nothing on the stack. }
    procedure TestPromotedSumLoop_NoStackParks;
  end;

implementation

const
  Park = #9'str x0, [sp, #-16]!';

function TArm64OperandTests.RoutineAsm(const ASrc, ASym: string): string;
var
  Lines: TStringList;
  I: Int;
  Inside: Boolean;
begin
  Result := '';
  Lines := TStringList.Create();
  try
    Lines.Text := GenAsm(ASrc, TargetArm64);
    Inside := False;
    for I := 0 to Lines.Count - 1 do
    begin
      if Lines.Strings[I] = ASym + ':' then
        Inside := True;
      if Inside then
      begin
        Result := Result + Lines.Strings[I] + #10;
        if Trim(Lines.Strings[I]) = 'ret' then
          Exit;
      end;
    end;
  finally
    Lines.Free();
  end;
end;

procedure TArm64OperandTests.TestLeafRightOperand_NotParked;
const
  Src = '''
    program P;
    function F(A, B: Int): Int;
    begin
      Result := A * B;
    end;
    begin
      WriteLn(F(6, 7));
    end.
    ''';
var
  Code: string;
begin
  Code := RoutineAsm(Src, '_F');
  AssertTrue('F found', Code <> '');
  AssertTrue('nothing parked: ' + Code, Pos(Park, Code) < 0);
  AssertTrue('B loaded into x1: ' + Code, Pos(#9'ldur x1, [x29, #-16]', Code) >= 0);
  AssertTrue('multiplied: ' + Code, Pos(#9'mul x0, x0, x1', Code) >= 0);
end;

procedure TArm64OperandTests.TestPromotedLeafLeftOperand_NotParked;
const
  Src = '''
    program P;
    function G(N: Int): Int;
    begin
      Result := N * 2;
    end;
    function F(N: Int): Int;
    var
      I, A: Int;
    begin
      A := 0;
      for I := 1 to N do
        A := A + G(I);
      Result := A;
    end;
    begin
      WriteLn(F(4));
    end.
    ''';
var
  Code, Loop: string;
  L, B: Int;
begin
  Code := RoutineAsm(Src, '_F');
  L := Pos('Lfor', Code);
  B := Pos('b Lfor', Code);
  AssertTrue('loop found: ' + Code, (L >= 0) and (B > L));
  Loop := Copy(Code, L, B - L);
  AssertTrue('nothing parked across the call: ' + Loop, Pos(Park, Loop) < 0);
end;

procedure TArm64OperandTests.TestSlotLeftOperandBeforeCall_StillParked;
const
  Src = '''
    program P;
    var
      Q: ^Int;
    function G(): Int;
    begin
      Q^ := 100;
      Result := 1;
    end;
    function F(): Int;
    var
      A: Int;
    begin
      A := 5;
      Q := @A;
      Result := A + G();
    end;
    begin
      WriteLn(F());
    end.
    ''';
begin
  AssertTrue('A parked before the call',
    Pos(Park, RoutineAsm(Src, '_F')) >= 0);
end;

procedure TArm64OperandTests.TestAddSubSmallLiteral_Immediate;
const
  Src = '''
    program P;
    function F(I: Int): Int;
    begin
      Result := (I + 1) * (I - 3);
    end;
    begin
      WriteLn(F(9));
    end.
    ''';
var
  Code: string;
begin
  Code := RoutineAsm(Src, '_F');
  AssertTrue('add immediate: ' + Code, Pos(#9'add x0, x0, #1', Code) >= 0);
  AssertTrue('sub immediate: ' + Code, Pos(#9'sub x0, x0, #3', Code) >= 0);
end;

procedure TArm64OperandTests.TestAddLargeLiteral_LoadedIntoX1;
const
  Src = '''
    program P;
    function F(I: Int): Int;
    begin
      Result := I + 100000;
    end;
    begin
      WriteLn(F(9));
    end.
    ''';
var
  Code: string;
begin
  Code := RoutineAsm(Src, '_F');
  AssertTrue('nothing parked: ' + Code, Pos(Park, Code) < 0);
  AssertTrue('register add: ' + Code, Pos(#9'add x0, x0, x1', Code) >= 0);
end;

procedure TArm64OperandTests.TestPromotedSumLoop_NoStackParks;
const
  Src = '''
    program P;
    function SumBytes(P: ^UInt8; N: Int): UInt32;
    var
      A, B: UInt32;
      I: Int;
    begin
      A := 1;
      B := 0;
      for I := 1 to N do
      begin
        A := A + P^;
        B := B + A;
        P := P + 1;
      end;
      Result := A xor B;
    end;
    var
      D: array of UInt8;
    begin
      SetLength(D, 4);
      WriteLn(SumBytes(@D[0], 4));
    end.
    ''';
var
  Code, Loop: string;
  L, B: Int;
begin
  Code := RoutineAsm(Src, '_SumBytes');
  L := Pos('Lfor', Code);
  B := Pos('b Lfor', Code);
  AssertTrue('loop found: ' + Code, (L >= 0) and (B > L));
  Loop := Copy(Code, L, B - L);
  AssertTrue('nothing parked: ' + Loop, Pos(Park, Loop) < 0);
end;

initialization
  RegisterTest(TArm64OperandTests);

end.
