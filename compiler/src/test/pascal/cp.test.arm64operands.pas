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
  Classes, SysUtils, blaise.testing, uStrCompat, cp.test.harness,
  blaise.codegen.native.arm64.promo;

type
  TArm64OperandTests = class(TTestCase)
  private
    { The arm64 assembly of routine ASym (its label line to its ret). }
    function RoutineAsm(const ASrc, ASym: string): string;
    { RoutineAsm, and the routine's promotion trace line in ATrace. }
    function RoutineAsmTraced(const ASrc, ASym: string; out ATrace: string): string;
    { The pool register (x form) ATrace gives AName, failing when none. }
    function RegOf(const ATrace, AName: string): string;
    function WReg(const AReg: string): string;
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
    { I + 1 and J - 3 (neither promoted): the literal is an immediate
      operand. }
    procedure TestAddSubSmallLiteral_Immediate;
    { A literal too large for the immediate field is loaded into x1. }
    procedure TestAddLargeLiteral_LoadedIntoX1;
    { SumBytes's promoted loop parks nothing on the stack. }
    procedure TestPromotedSumLoop_NoStackParks;
    { B := B + A, both promoted UInt32: one add into B's register, its 32-bit
      form doing the narrowing. }
    procedure TestPromotedUInt32Sum_OneAddIntoItsRegister;
    { P := P + 1 on a promoted pointer: one add with an immediate. }
    procedure TestPromotedPointerStep_OneAdd;
    { A := A + P^: the byte is loaded through P's register. }
    procedure TestPromotedPointerDeref_LoadsThroughItsRegister;
    { Promoted Int32 and Byte targets are narrowed in their registers. }
    procedure TestPromotedInt32Target_SignExtendedInPlace;
    procedure TestPromotedByteTarget_WrappedInPlace;
    { S := S - G(I) with S promoted: the call's result is the right operand
      of a subtract into S's register. }
    procedure TestPromotedLeftOperandOfCall_SubtractsIntoIt;
    { SumBytes's counter and bound are in registers: the loop touches no
      frame slot, compares the two registers and steps the counter in its
      own. }
    procedure TestForCounterAndBound_InRegisters;
    { The SumBytes loop body: load, two adds, pointer step, compare, branch,
      counter step, branch. }
    procedure TestPromotedSumLoop_EightInstructions;
    { An offset the instruction has no room for is added in x16 first, or in
      the destination of an add; the largest one it has room for is not
      (BUG-20261223-arm64-far-field-offsets). }
    procedure TestFarFieldOffsets_Split;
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

function TArm64OperandTests.RoutineAsmTraced(const ASrc, ASym: string;
  out ATrace: string): string;
var
  I: Int;
begin
  ATrace := '';
  GArm64PromoTrace := TStringList.Create();
  try
    Result := RoutineAsm(ASrc, ASym);
    for I := 0 to GArm64PromoTrace.Count - 1 do
      if Pos(ASym + ':', GArm64PromoTrace.Strings[I]) = 0 then
        ATrace := GArm64PromoTrace.Strings[I];
  finally
    GArm64PromoTrace.Free();
    GArm64PromoTrace := nil;
  end;
end;

function TArm64OperandTests.RegOf(const ATrace, AName: string): string;
var
  P: Int;
begin
  P := Pos(' ' + AName + '=x', ATrace);
  AssertTrue(AName + ' promoted in [' + ATrace + ']', P >= 0);
  Result := Copy(ATrace, P + Length(AName) + 2, 3);
end;

function TArm64OperandTests.WReg(const AReg: string): string;
begin
  Result := 'w' + Copy(AReg, 1, Length(AReg) - 1);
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
    function F(I, J: Int): Int;
    begin
      Result := (I + 1) * (J - 3);
    end;
    begin
      WriteLn(F(9, 8));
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

const
  SumSrc = '''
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

procedure TArm64OperandTests.TestPromotedUInt32Sum_OneAddIntoItsRegister;
var
  Code, T, A, B: string;
begin
  Code := RoutineAsmTraced(SumSrc, '_SumBytes', T);
  A := WReg(RegOf(T, 'A'));
  B := WReg(RegOf(T, 'B'));
  AssertTrue('add into B: ' + Code,
    Pos(Format(#9'add %s, %s, %s'#10, [B, B, A]), Code) >= 0);
end;

procedure TArm64OperandTests.TestPromotedPointerStep_OneAdd;
var
  Code, T, P: string;
begin
  Code := RoutineAsmTraced(SumSrc, '_SumBytes', T);
  P := RegOf(T, 'P');
  AssertTrue('pointer step: ' + Code,
    Pos(Format(#9'add %s, %s, #1'#10, [P, P]), Code) >= 0);
end;

procedure TArm64OperandTests.TestPromotedPointerDeref_LoadsThroughItsRegister;
var
  Code, T, P, A: string;
begin
  Code := RoutineAsmTraced(SumSrc, '_SumBytes', T);
  P := RegOf(T, 'P');
  A := WReg(RegOf(T, 'A'));
  AssertTrue('load through P, add into A: ' + Code,
    Pos(Format(#9'ldrb w0, [%s]'#10#9'add %s, %s, w0'#10, [P, A, A]), Code) >= 0);
end;

procedure TArm64OperandTests.TestPromotedInt32Target_SignExtendedInPlace;
const
  Src = '''
    program P;
    function F(N: Int32): Int32;
    var
      I: Int;
      S, K: Int32;
    begin
      S := 0;
      K := N;
      for I := 1 to 10 do
        S := S + K;
      Result := S;
    end;
    begin
      WriteLn(F(3));
    end.
    ''';
var
  Code, T, S, K: string;
begin
  Code := RoutineAsmTraced(Src, '_F', T);
  S := RegOf(T, 'S');
  K := RegOf(T, 'K');
  AssertTrue('32-bit add, then sign-extended: ' + Code,
    Pos(Format(#9'add %s, %s, %s'#10#9'sxtw %s, %s'#10,
      [WReg(S), WReg(S), WReg(K), S, WReg(S)]), Code) >= 0);
end;

procedure TArm64OperandTests.TestPromotedByteTarget_WrappedInPlace;
const
  Src = '''
    program P;
    function F(N: Int): Int;
    var
      I: Int;
      B: Byte;
    begin
      B := 0;
      for I := 1 to N do
        B := B + 7;
      Result := B;
    end;
    begin
      WriteLn(F(100));
    end.
    ''';
var
  Code, T, B: string;
begin
  Code := RoutineAsmTraced(Src, '_F', T);
  B := RegOf(T, 'B');
  AssertTrue('add, then wrapped to 8 bits: ' + Code,
    Pos(Format(#9'add %s, %s, #7'#10#9'lsl %s, %s, #56'#10#9'lsr %s, %s, #56'#10,
      [WReg(B), WReg(B), B, B, B, B]), Code) >= 0);
end;

procedure TArm64OperandTests.TestPromotedLeftOperandOfCall_SubtractsIntoIt;
const
  Src = '''
    program P;
    function G(N: Int): Int;
    begin
      Result := N * 2;
    end;
    function F(N: Int): Int;
    var
      I, S: Int;
    begin
      S := 1000;
      for I := 1 to N do
        S := S - G(I);
      Result := S;
    end;
    begin
      WriteLn(F(4));
    end.
    ''';
var
  Code, T, S: string;
begin
  Code := RoutineAsmTraced(Src, '_F', T);
  S := RegOf(T, 'S');
  AssertTrue('subtract the call result from S: ' + Code,
    Pos(Format(#9'bl _G'#10#9'sub %s, %s, x0'#10, [S, S]), Code) >= 0);
end;

procedure TArm64OperandTests.TestForCounterAndBound_InRegisters;
var
  Code, Loop, T, I, E: string;
  L, B: Int;
begin
  Code := RoutineAsmTraced(SumSrc, '_SumBytes', T);
  I := RegOf(T, 'I');
  E := RegOf(T, '__for_end.n0');
  L := Pos('Lfor', Code);
  B := Pos('b Lfor', Code);
  AssertTrue('loop found: ' + Code, (L >= 0) and (B > L));
  Loop := Copy(Code, L, B - L);
  AssertTrue('no frame access: ' + Loop, Pos('x29', Loop) < 0);
  AssertTrue('counter compared with bound: ' + Loop,
    Pos(Format(#9'cmp %s, %s'#10, [I, E]), Loop) >= 0);
  AssertTrue('counter stepped in its register: ' + Loop,
    Pos(Format(#9'add %s, %s, #1'#10, [I, I]), Loop) >= 0);
end;

procedure TArm64OperandTests.TestPromotedSumLoop_EightInstructions;
var
  Code, Loop: string;
  L, B, I, N: Int;
  Lines: TStringList;
begin
  Code := RoutineAsm(SumSrc, '_SumBytes');
  L := Pos('Lfor', Code);
  B := Pos('b Lfor', Code);
  AssertTrue('loop found: ' + Code, (L >= 0) and (B > L));
  Loop := Copy(Code, L, B - L);
  { one for the closing b Lfor, which the copy leaves out }
  N := 1;
  Lines := TStringList.Create();
  try
    Lines.Text := Loop;
    for I := 0 to Lines.Count - 1 do
      if (Pos(#9, Lines.Strings[I]) = 0) and (Trim(Lines.Strings[I]) <> '') then
        N := N + 1;
  finally
    Lines.Free();
  end;
  AssertEquals('instructions in the loop: ' + Loop, 8, N);
end;

procedure TArm64OperandTests.TestFarFieldOffsets_Split;
var
  Code: string;
begin
  Code := RoutineAsm('''
    program P;
    type
      TFar = class
        Pad: array[0..4091] of Int;
        Last: Int;
        After: Int;
        Tail: array[0..7] of Byte;
        R: array[0..3] of Int;
      end;
    procedure Fill(F: TFar);
    begin
      F.Last := 1;
      F.After := 2;
      F.Tail[1] := 3
    end;
    var
      F: TFar;
    begin
      F := TFar.Create();
      Fill(F)
    end.
    ''', '_Fill');
  { Pad starts at 8, after the vtable pointer }
  AssertTrue('32744 in one: ' + Code, Pos('#32744]', Code) >= 0);
  AssertTrue('32752 in one: ' + Code, Pos('#32752]', Code) >= 0);
  AssertTrue('no byte store beyond 4095: ' + Code, Pos('#32761', Code) < 0);
end;

initialization
  RegisterTest(TArm64OperandTests);

end.
