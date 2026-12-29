{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.intwidth;

{ E2E tests: integer expression width
  (BUG-20261027-int32-overflow-not-wrapped).

  With I = High(Integer), I + 1 printed -2147483648 on x86-64 and
  2147483648 on arm64, (I + 1) div 2 was 1073741824 on both, and the value
  depended on the consumer.  Arithmetic on operands narrower than 64 bits is
  now promoted to Int64; shifts wrap at 32 bits; not keeps its operand's
  width.  The expected values match FPC on a 64-bit target. }

interface

uses
  blaise.testing, cp.test.e2e.base, cp.test.harness;

type
  [Threaded]
  TE2EIntWidthTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { High(Integer) + 1 has one value, whatever consumes it }
    procedure TestRun_IntegerOverflow_EveryConsumer;
    procedure TestRun_UInt64Constant_InConstantOperation;
    procedure TestRun_UInt64ConstantOperation_StoredWhereItFits;
    procedure TestRun_UInt64Constant_BesideNegativeConstant;
    { the promotion for every narrow kind; storing back truncates }
    procedure TestRun_PromotedArithmetic_EveryKind;
    { shl/shr/sar wrap at 32 bits; narrow operands shift as 32 bits }
    procedure TestRun_Shifts_WrapAt32Bits;
    { BUG-20261224-narrow-constant-shift: constants shift as variables do }
    procedure TestRun_ConstantShifts_AsAtRunTime;
    { not keeps its operand's width }
    procedure TestRun_Not_KeepsWidth;
    { BUG-20261224-uint64-to-float: every place that converts an integer }
    procedure TestRun_UInt64ToFloat_EveryConsumer;
    procedure TestRun_UInt64Constant_KeepsItsSign;
    procedure TestRun_IntegerToFloat_RoundsOnceToNearestEven;
    procedure TestRun_Abs_OfUnsignedValue_IsTheValue;
    { a mixed Int32/UInt32 pair keeps both values }
    procedure TestRun_MixedSign_Bitwise;
    { overload resolution follows the promoted type }
    procedure TestRun_Overload_FollowsPromotedType;
    { a narrow integer compared with an Int64 / UInt64 operand, on either
      side, is extended from its own type first: x86-64 took the compare
      width from the left operand alone, so Integer < Int64 compared 32
      bits of the Int64 }
    procedure TestRun_MixedWidthCompare_ExtendsNarrowSide;
  end;

implementation

const
  LE = #10;

procedure TE2EIntWidthTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-intwidth');
end;

procedure TE2EIntWidthTests.TestRun_IntegerOverflow_EveryConsumer;
const
  Src = '''
    program P;
    uses SysUtils;
    var I, J: Int32;
    begin
      I := High(Int32);
      WriteLn(I + 1);
      WriteLn(IntToStr(I + 1));
      WriteLn(Format('%d', [I + 1]));
      WriteLn((I + 1) div 2);
      WriteLn((I + 1) shr 1);
      if I + 1 > I then WriteLn('gt') else WriteLn('le');
      J := I + 1;
      WriteLn(J);
      WriteLn(I * 2);
      WriteLn(-I - 2);
      I := Low(Int32);
      WriteLn(-I);
      WriteLn(I div -1);
      WriteLn(I - 1)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '2147483648' + LE + '2147483648' + LE + '2147483648' + LE +
    '1073741824' + LE + '1073741824' + LE + 'gt' + LE +
    '-2147483648' + LE + '4294967294' + LE + '-2147483649' + LE +
    '2147483648' + LE + '2147483648' + LE + '-2147483649' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_PromotedArithmetic_EveryKind;
const
  Src = '''
    program P;
    var U: UInt32; S: Int16; W: UInt16; K: Int8; B, C, B2: Byte;
    begin
      U := High(UInt32);
      WriteLn(U + 1);
      WriteLn(U * 2);
      S := High(Int16);
      WriteLn(S + 1);
      S := Low(Int16);
      WriteLn(S - 1);
      W := High(UInt16);
      WriteLn(W + 1);
      K := Low(Int8);
      WriteLn(K - 1);
      WriteLn(-K);
      B := 255;
      C := 1;
      WriteLn(B + C);
      WriteLn(C - B);
      B2 := B + C;
      WriteLn(B2)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '4294967296' + LE + '8589934590' + LE + '32768' + LE + '-32769' + LE +
    '65536' + LE + '-129' + LE + '128' + LE + '256' + LE + '-254' + LE +
    '0' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_Shifts_WrapAt32Bits;
const
  Src = '''
    program P;
    var I, N: Int32; U: UInt32; B: Byte; W: UInt16; K: Int8;
    begin
      N := 1;
      I := -1;
      WriteLn(I shr 1);
      WriteLn(I shr N);
      WriteLn(I sar 1);
      WriteLn(I sar N);
      I := 1;
      WriteLn(I shl 31);
      I := High(Int32);
      WriteLn((I shl 1) div 2);
      WriteLn((I shl N) div 2);
      U := High(UInt32);
      WriteLn(U shl 1);
      WriteLn((U shl 1) div 2);
      WriteLn(U shr 31);
      B := 200;
      WriteLn(B shl 8);
      W := High(UInt16);
      WriteLn(W shl 16);
      K := -1;
      WriteLn(K shr 1)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '2147483647' + LE + '2147483647' + LE + '-1' + LE + '-1' + LE +
    '-2147483648' + LE + '-1' + LE + '-1' + LE +
    '4294967294' + LE + '2147483647' + LE + '1' + LE +
    '51200' + LE + '4294901760' + LE + '2147483647' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_Not_KeepsWidth;
const
  Src = '''
    program P;
    var B: Byte; W: UInt16; S: Int16; U: UInt32; I: Int;
    begin
      B := 200;
      WriteLn(not B);
      WriteLn((not B) + 1);
      W := 0;
      WriteLn(not W);
      S := -1;
      WriteLn(not S);
      U := 0;
      WriteLn(not U);
      WriteLn((not U) div 2);
      I := 0;
      WriteLn(not I);
      WriteLn((not I) + 1)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '55' + LE + '56' + LE + '65535' + LE + '0' + LE + '4294967295' + LE +
    '2147483647' + LE + '-1' + LE + '0' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_MixedSign_Bitwise;
const
  Src = '''
    program P;
    var I: Int; U: UInt32;
    begin
      I := -1;
      U := High(UInt32);
      WriteLn(I and U);
      WriteLn(I + U);
      WriteLn(I or 0)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '4294967295' + LE + '4294967294' + LE + '-1' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_Overload_FollowsPromotedType;
const
  Src = '''
    program P;
    procedure F(X: Int32); overload; begin WriteLn('Int32 ', X) end;
    procedure F(X: Int64); overload; begin WriteLn('Int64 ', X) end;
    var I: Int32;
    begin
      I := High(Int32);
      F(I);
      F(I + 1);
      F(5 - 1);
      F(I - 3)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { F(5 - 1) is a constant expression with no hint, so Int (D4) }
  AssertRunsOnAll(Src,
    'Int32 2147483647' + LE + 'Int64 2147483648' + LE + 'Int64 4' + LE +
    'Int64 2147483644' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_MixedWidthCompare_ExtendsNarrowSide;
const
  Src = '''
    program P;
    var
      I: Int32; L: Int64; U: UInt32; Q: UInt64; S: Int16; W: UInt16;
      B: Byte; E: Int8;
    function Neg(X: Int32): Int32; begin Result := -X end;
    begin
      I := 0; L := Int64(1) shl 32;
      WriteLn(I < L, ' ', I = L, ' ', I <> L, ' ', L > I, ' ', L = I);
      if I < L then WriteLn('branch lt') else WriteLn('branch ge');
      if I = L then WriteLn('branch eq') else WriteLn('branch ne');
      I := Neg(5); L := -5;
      WriteLn(I = L, ' ', I < L + 1, ' ', L = I);
      I := ($FE shl 24) or $ED; L := -33554195;
      WriteLn(I = L, ' ', L = I);
      U := $FFFFFFFF; Q := UInt64(1) shl 32;
      WriteLn(U < Q, ' ', U = Q, ' ', Q > U);
      L := Int64(1) shl 40;
      S := -1; W := $FFFF; B := 255; E := -1;
      WriteLn(S < L, ' ', W < L, ' ', B < L, ' ', E < L);
      L := -1;
      WriteLn(S = L, ' ', W = L, ' ', B = L, ' ', E = L)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True False True True False' + #10 +
    'branch lt' + #10 +
    'branch ne' + #10 +
    'True True True' + #10 +
    'True True' + #10 +
    'True False True' + #10 +
    'True True True True' + #10 +
    'True False False True' + #10, 0);
end;

procedure TE2EIntWidthTests.TestRun_Abs_OfUnsignedValue_IsTheValue;
const
  Src = '''
    program P;
    var
      U: UInt32;
      Q: UInt64;
      I: Int32;
    begin
      U := 4000000000;
      Q := 18446744073709551615;
      I := -7;
      WriteLn(Abs(U));
      WriteLn(Abs(Q));
      WriteLn(Abs(I));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '4000000000' + LE +
    '18446744073709551615' + LE +
    '7' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_UInt64ToFloat_EveryConsumer;
const
  Src = '''
    program P;
    type
      TRec = record
        D: Float64;
        S: Float32;
      end;
      IShow = interface
        procedure Show(D: Float64; S: Float32);
      end;
      TShow = class(TObject, IShow)
        FD: Float64;
        procedure Show(D: Float64; S: Float32);
        property Value: Float64 read FD write FD;
      end;
      TProc = procedure(D: Float64; S: Float32);
    const
      Big = 1.8446744073709551616E19;
    var
      U: UInt64;
      D: Float64;
      S: Float32;
      R: TRec;
      AD: array[0..1] of Float64;
      AS32: array of Float32;
      PD: ^Float64;
      Obj: TShow;
      I: IShow;
      Pr: TProc;

    procedure Check(const AName: string; AOk: Boolean);
    begin
      if AOk then
        WriteLn(AName)
      else
        WriteLn(AName, ' WRONG');
    end;

    procedure TShow.Show(D: Float64; S: Float32);
    begin
      Check('method', (D = Big) and (Float64(S) = Big));
    end;

    procedure Two(D: Float64; S: Float32);
    begin
      Check('call', (D = Big) and (Float64(S) = Big));
    end;

    procedure Open(const A: array of Float64);
    begin
      Check('open array', (A[0] = Big) and (A[1] = Big));
    end;

    procedure Many(A, B, C, D, E, F, G, H, I: Float64; J: Float32);
    begin
      Check('stack', (I = Big) and (Float64(J) = Big));
    end;

    function FD(): Float64;
    begin
      Result := U;
    end;

    function FS(): Float32;
    begin
      Exit(U);
    end;

    begin
      U := 18446744073709551615;
      D := U;
      S := U;
      Check('assignment', (D = Big) and (Float64(S) = Big));
      Check('arithmetic', (U / 2 = Big / 2) and (U + 0.0 = Big) and (1.0 * U = Big));
      Check('single', (Float64(U + S) = Big * 2) and (Float64(S - U) = 0.0));
      Check('comparison', (U > 1.0) and (-1.0 < U) and (U = Big) and not (U < S));
      if U < 0.5 then
        WriteLn('branch WRONG');
      while U < 0.5 do
        Break;
      Check('cast', (Float64(U) = Big) and (Float64(Float32(U)) = Big));
      Two(U, U);
      Pr := @Two;
      Pr(U, U);
      Obj := TShow.Create();
      Obj.Show(U, U);
      I := Obj;
      I.Show(U, U);
      Open([U, U]);
      Many(U, U, U, U, U, U, U, U, U, U);
      Check('result', (FD() = Big) and (Float64(FS()) = Big));
      R.D := U;
      R.S := U;
      Check('record', (R.D = Big) and (Float64(R.S) = Big));
      Obj.Value := U;
      Check('property', Obj.FD = Big);
      AD[1] := U;
      SetLength(AS32, 2);
      AS32[1] := U;
      PD := @D;
      PD^ := U;
      Check('elements', (AD[1] = Big) and (Float64(AS32[1]) = Big) and (D = Big));
      D := 18446744073709551615;
      Check('literal', (D = Big) and (18446744073709551615 / 2 = Big / 2));
      Check('Sqrt', Sqrt(U) = 4294967296.0);
      WriteLn(U:22);
      WriteLn((U / 2):24:1);
      U := 5;
      D := U;
      WriteLn(D, ' ', U / 2);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'assignment' + LE +
    'arithmetic' + LE +
    'single' + LE +
    'comparison' + LE +
    'cast' + LE +
    'call' + LE +
    'call' + LE +
    'method' + LE +
    'method' + LE +
    'open array' + LE +
    'stack' + LE +
    'result' + LE +
    'record' + LE +
    'property' + LE +
    'elements' + LE +
    'literal' + LE +
    'Sqrt' + LE +
    '  18446744073709551615' + LE +
    '   9223372036854775800.0' + LE +
    '5 2.5' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_IntegerToFloat_RoundsOnceToNearestEven;
const
  Src = '''
    program P;
    const
      { 2^53 + 2^29 + 1: through Float64 it would lose the last bit, become a
        tie and round down }
      N = 9007199791611905;
      H = 9223372586610589697;
      C: Float32 = N;
      CH: Float32 = H;
      A: array[0..2] of Float32 = (N, 9007199791611905, -9007199791611905);
    type
      TRec = record
        S: Float32;
      end;
    const
      R: TRec = (S: N);
    var
      V: Float32 = N;
      I: Int64;
      U: UInt64;
      S: Float32;
      D: Float64;

    procedure Show(S: Float32);
    begin
      WriteLn(Float64(S) = 9007200328482816.0);
    end;

    begin
      I := N;
      U := H;
      S := I;
      Show(S);
      Show(I);
      Show(N);
      Show(Float32(I));
      Show(-Float32(-I));
      WriteLn(Float64(Float32(U)) = 9223373136366403584.0);
      U := 9223372586610589696;
      WriteLn(Float64(Float32(U)) = 9223372036854775808.0);
      { Float64: the neighbours of a tie, and the tie to even }
      U := 9223372036854776833;
      D := U;
      WriteLn(D = 9223372036854777856.0);
      U := 9223372036854776832;
      D := U;
      WriteLn(D = 9223372036854775808.0);
      U := 9223372036854778880;
      D := U;
      WriteLn(D = 9223372036854779904.0);
      { constants }
      Show(C);
      Show(V);
      Show(A[0]);
      Show(A[1]);
      Show(-A[2]);
      Show(R.S);
      WriteLn(Float64(CH) = 9223373136366403584.0);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE +
    'True' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_UInt64Constant_KeepsItsSign;
const
  Src = '''
    program P;
    type
      TRec = record
        D: Float64;
        S: Float32;
      end;
      TGen<T> = class
        procedure Show();
      end;
    const
      N = 18446744073709551615;
      D: Float64 = 18446744073709551615;
      S: Float32 = N;
      R: TRec = (D: N; S: N);
      A: array[0..2] of Float64 = (N, $FFFFFFFFFFFFFFFF, -9223372036854775808);
    var
      V: Float64 = 9223372036854775808;
      G: TGen<Int32>;

    procedure TGen<T>.Show();
    begin
      WriteLn(18446744073709551615);
    end;

    procedure Def(U: UInt64 = 18446744073709551615; D: Float64 = 18446744073709551615);
    begin
      WriteLn(U, ' ', D);
    end;

    begin
      WriteLn(D);
      WriteLn(S);
      WriteLn(R.D, ' ', R.S);
      WriteLn(A[0], ' ', A[1], ' ', A[2]);
      WriteLn(V);
      G := TGen<Int32>.Create();
      G.Show();
      Def();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1.84467440737096e+19' + LE +
    '1.844674e+19' + LE +
    '1.84467440737096e+19 1.844674e+19' + LE +
    '1.84467440737096e+19 1.84467440737096e+19 -9.22337203685478e+18' + LE +
    '9.22337203685478e+18' + LE +
    '18446744073709551615' + LE +
    '18446744073709551615 1.84467440737096e+19' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_ConstantShifts_AsAtRunTime;
const
  Src = '''
    program P;
    const
      CI8: Int8 = -1;
      CI: Int32 = -70000;
      CU: UInt32 = 4000000000;
      CW: UInt16 = 30407;
      CL: Int64 = -1;
      K1 = CI8 shr 1;
      K2 = -(CI shr 3);
      K3 = not (CU shr 3);
      K4 = CU shl 1;
      K5 = Int32(-1) shr 1;
      K6 = CI shl 20;
      K7 = CU sar 1;
      K8 = -CI8 shl 40;
      K9 = CL shr 1;
      K10 = not (CW + CW) shr 40;
      K11 = (CI8 shr 28) + CW;
      K12 = CI shl 33;
      C19: Int32 = 19;
      B200: Byte = 200;
      U1: UInt64 = 1;
      K13 = C19 shl 31;
      K14 = not (B200 shl 1);
      K15 = CI sar U1;
      T: Int64 = CI8 shr 1;
      A: array[0..1] of Int64 = (CI8 shr 1, CI shr 3);
    type
      TBits = array[0..CI8 shr 29] of Byte;
    var
      I8: Int8;
      I: Int32;
      U: UInt32;
      W: UInt16;
      L: Int64;
    begin
      I8 := -1;
      I := -70000;
      U := 4000000000;
      W := 30407;
      L := -1;
      WriteLn(K1, ' ', I8 shr 1, ' ', CI8 shr 1);
      WriteLn(K2, ' ', -(I shr 3), ' ', -(CI shr 3));
      WriteLn(K3, ' ', not (U shr 3), ' ', not (CU shr 3));
      WriteLn(K4, ' ', U shl 1, ' ', CU shl 1);
      WriteLn(K5, ' ', Int32(-1) shr 1);
      WriteLn(K6, ' ', I shl 20, ' ', CI shl 20);
      WriteLn(K7 = U sar 1, ' ', K7 = CU sar 1);
      WriteLn(K8, ' ', -I8 shl 40, ' ', -CI8 shl 40);
      WriteLn(K9, ' ', L shr 1, ' ', CL shr 1);
      WriteLn(K10, ' ', not (W + W) shr 40, ' ', not (CW + CW) shr 40);
      WriteLn(K11, ' ', (I8 shr 28) + W, ' ', (CI8 shr 28) + CW);
      WriteLn(K12, ' ', I shl 33, ' ', CI shl 33);
      I := 19;
      W := 200;
      WriteLn(K13, ' ', I shl 31, ' ', K14, ' ', not (Byte(W) shl 1));
      WriteLn(K15);
      WriteLn(T, ' ', A[0], ' ', A[1], ' ', SizeOf(TBits));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '2147483647 2147483647 2147483647' + LE +
    '-536862162 -536862162 -536862162' + LE +
    '3794967295 3794967295 3794967295' + LE +
    '3705032704 3705032704 3705032704' + LE +
    '2147483647 2147483647' + LE +
    '-385875968 -385875968 -385875968' + LE +
    'True True' + LE +
    '1099511627776 1099511627776 1099511627776' + LE +
    '9223372036854775807 9223372036854775807 9223372036854775807' + LE +
    '16777215 16777215 16777215' + LE +
    '30422 30422 30422' + LE +
    '0 0 0' + LE +
    '-2147483648 -2147483648 4294966895 4294966895' + LE +
    '-35000' + LE +
    '2147483647 2147483647 536862162 8' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_UInt64Constant_InConstantOperation;
const
  Src = '''
    program ConstOperands;
    const
      C7: UInt64 = 7;
      T7 = UInt64(7);
      K1 = Int8(4) - C7;
      K2 = (4 shr 1) - T7;
      K3 = C7 div Int8(-1);
      K4 = SizeOf(Int8) - C7;
      K5 = High(Int64) + C7;
      K6 = Int64(4) - UInt64(7);
    var
      I8: Int8;
      U: UInt64;
    begin
      WriteLn(Int8(4) - C7, ' ', K1);
      WriteLn((4 shr 1) - T7, ' ', K2);
      WriteLn(C7 div Int8(-1), ' ', K3);
      WriteLn(SizeOf(Int8) - C7, ' ', K4);
      WriteLn(High(Int64) + C7, ' ', K5);
      WriteLn(Int64(4) - UInt64(7), ' ', K6);
      WriteLn(((Int8(4) - C7) div 2), ' ', (Int8(4) - C7) > 1, ' ', Int8(-1) or T7);
      WriteLn(C7 > Int8(-1), ' ', C7 > Int64(-1), ' ', Int64(-4) + C7);
      { beside a variable a constant takes its type }
      I8 := 4;
      WriteLn(I8 - C7, ' ', T7 - I8);
      { and a cast of a constant is a constant beside a UInt64 }
      U := 7;
      WriteLn(U + Int64(4), ' ', Int64(4) < U)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '18446744073709551613 18446744073709551613' + LE +
    '18446744073709551611 18446744073709551611' + LE +
    '0 0' + LE +
    '18446744073709551610 18446744073709551610' + LE +
    '9223372036854775814 9223372036854775814' + LE +
    '18446744073709551613 18446744073709551613' + LE +
    '9223372036854775806 True 18446744073709551615' + LE +
    'True True 3' + LE +
    '-3 3' + LE +
    '11 True' + LE, 0);
end;

procedure TE2EIntWidthTests.TestRun_UInt64ConstantOperation_StoredWhereItFits;
const
  Src = '''
    program FitsStore;
    const
      C7: UInt64 = 7;
      K = Int8(4) + C7;
    procedure Show(AValue: Int64);
    begin
      WriteLn(AValue)
    end;
    var
      X: Int64;
    begin
      X := Int8(4) + C7;
      WriteLn(X);
      X := 1 + C7;
      WriteLn(X);
      X := C7 - 2;
      WriteLn(X);
      X := K;
      WriteLn(X);
      Show(C7 * 3)
    end.
    ''';
  Head = 'program P; const C7: UInt64 = 7; var X: Int64; begin X := ';
begin
  { an operation on a UInt64 constant whose value fits an Int64 is stored
    there, as the constant itself is }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '11' + LE + '8' + LE + '5' + LE + '11' + LE + '21' + LE, 0);
  { one whose value does not is still refused }
  AssertTrue('above High(Int64)', Pos('Type mismatch',
    SemanticError(Head + 'High(Int64) + C7 end.')) >= 0);
  AssertTrue('below zero', Pos('Type mismatch',
    SemanticError(Head + 'C7 - 8 end.')) >= 0)
end;

procedure TE2EIntWidthTests.TestRun_UInt64Constant_BesideNegativeConstant;
const
  Src = '''
    program BesideNegative;
    const
      C7: UInt64 = 7;
      N4 = -4;
      A8: Int8 = 64;
      Z: UInt64 = 0;
      K1 = -4 + C7;
      K2 = N4 * C7;
      K3 = C7 div N4;
      K4 = N4 - C7;
      K5 = (N4 * 2) + C7;
      K6 = not A8 + Z;
      K7 = Int64(-4) + C7;
      K8 = Int64(-128) + C7;
      K9 = Low(Int64) + C7;
      K10 = Int8(-128) + C7;
    var
      X: Int64;
    begin
      WriteLn(-4 + C7, ' ', K1);
      WriteLn(N4 * C7, ' ', K2);
      WriteLn(C7 div N4, ' ', K3);
      WriteLn(N4 - C7, ' ', K4);
      WriteLn((N4 * 2) + C7, ' ', K5);
      WriteLn(not A8 + Z, ' ', K6);
      WriteLn(Int64(-4) + C7, ' ', K7);
      WriteLn(Int64(-128) + C7, ' ', K8, ' ', Int64(-128) + C7 < 0);
      WriteLn(Low(Int64) + C7, ' ', K9);
      WriteLn(Int8(-128) + C7, ' ', K10);
      X := -4 + C7;
      WriteLn(X)
    end.
    ''';
begin
  { an operation on constants alone has one value, inline or declared }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '3 3' + LE +
    '18446744073709551588 18446744073709551588' + LE +
    '0 0' + LE +
    '18446744073709551605 18446744073709551605' + LE +
    '18446744073709551615 18446744073709551615' + LE +
    '18446744073709551551 18446744073709551551' + LE +
    '3 3' + LE +
    '18446744073709551495 18446744073709551495 False' + LE +
    '9223372036854775815 9223372036854775815' + LE +
    '18446744073709551495 18446744073709551495' + LE +
    '3' + LE, 0)
end;

initialization
  RegisterTest(TE2EIntWidthTests);
end.
