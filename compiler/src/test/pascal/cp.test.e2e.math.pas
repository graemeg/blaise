{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.math;

{ E2E tests for math compiler builtins and the Math RTL unit.

  Compiler builtins (no unit needed):
    Sqrt, Ceil, Floor, Round, Trunc, Ln, Exp, Expm1, Log2, Log10, Power,
    Sin, Cos, Tan, ArcTan, ArcTan2, ArcSin, ArcCos, Sinh, Cosh, Tanh,
    IsNaN, IsInfinite.

  Math RTL unit (requires 'uses Math'):
    Min, Max, Sign, DivMod, InRange, EnsureRange, Frac, DegToRad,
    RadToDeg, Pi.

  The mod operator on float operands (C fmod, GH #266). }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EMathTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_MathGaps_VarParamsIndirectRecordSingleTrig;
    procedure TestRun_MinMaxSign;
    { a float reaches an integer only through Trunc / Round: the compiler
      rejects Integer(D), Ord(D), IntToStr(D) and I xor D, which ran and
      printed the float's bit pattern, and an ordinal cast of a float
      expression, which failed in the backend; ordinal casts of ordinals
      still work }
    procedure TestRun_FloatToOrdinal_OnlyTruncAndRound;
    { IEEE 754 comparisons: every ordered comparison with a NaN is false
      and <> is true, as a value and as a branch, for Double and Single;
      ordinary values still compare normally (x86-64 answered TRUE for
      NaN = X, NaN < X and NaN <= X, and FALSE for NaN <> NaN) }
    procedure TestRun_FloatCompare_NaNAndOrdered;
    { --- Compiler builtins --- }

    { Sqrt }
    procedure TestRun_Sqrt_PositiveDouble;
    procedure TestRun_Sqrt_Zero;

    { Ceil / Floor / Round / Trunc }
    procedure TestRun_Ceil_Positive;
    procedure TestRun_Ceil_Negative;
    procedure TestRun_Floor_Positive;
    procedure TestRun_Floor_Negative;
    procedure TestRun_Round_HalfToEven_Positive;
    procedure TestRun_Round_HalfToEven_Negative;
    { Round is banker's rounding, as in Delphi and FPC: exact halves go to
      the even neighbour, everything else to the nearest; Single and Int64
      range too.  It rounded halves away from zero (2.5 -> 3) }
    procedure TestRun_Round_BankersEveryCase;
    { Round and Trunc return Int64, as in Delphi and FPC: a result past
      the 32-bit range survives WriteLn, IntToStr and arithmetic with no
      Int64 variable in between, and still narrows into an Integer. }
    procedure TestRun_RoundTrunc_Int64Result;
    { Ceil and Floor return Int64 like Round and Trunc: a result past the
      32-bit range survives with no Int64 variable in between. }
    procedure TestRun_CeilFloor_Int64Result;
    procedure TestRun_Trunc_Positive;
    procedure TestRun_Trunc_Negative;

    { Ln / Log2 / Log10 }
    procedure TestRun_Ln_E;
    procedure TestRun_Log2_PowerOfTwo;
    procedure TestRun_Log10_Hundred;

    { Exp — the issue #252 family }
    { basic values and the e^x · e^-x = 1 identity, all printed as
      scaled-and-rounded integers so the assertion is exact yet stable
      across every target's DoubleToStr mantissa }
    procedure TestRun_Exp_One;
    procedure TestRun_Exp_NegOne;
    procedure TestRun_Exp_LnIsInverse;
    { IEEE edge cases: overflow to +Inf, underflow to +0, NaN in NaN out }
    procedure TestRun_Exp_OverflowsToInf;
    procedure TestRun_Exp_UnderflowsToZero;
    procedure TestRun_Exp_NaN_NaN;
    { a Single argument stays Single and is correctly rounded }
    procedure TestRun_Exp_SingleArg;
    { the exact issue #252 repro }
    procedure TestRun_Exp_Issue252_Repro;

    { Expm1 — exp(x) - 1 for small x without the cancellation }
    { Expm1(tiny) keeps the x^2/2 term that Exp(x)-1 rounds away }
    procedure TestRun_Expm1_Zero;
    procedure TestRun_Expm1_LnIsInverse;
    procedure TestRun_Expm1_SmallArgumentNoCancellation;
    procedure TestRun_Expm1_SingleArg;

    { Power }
    procedure TestRun_Power_Square;
    procedure TestRun_Power_Zero_Exp;

    { Sin / Cos / Tan / ArcTan }
    procedure TestRun_Sin_Zero;
    procedure TestRun_Cos_Zero;
    procedure TestRun_Tan_Zero;
    procedure TestRun_ArcTan_Zero;

    { ArcTan2 }
    procedure TestRun_ArcTan2_OneOne;

    { ArcSin / ArcCos / Sinh / Cosh / Tanh }
    procedure TestRun_ArcSin_Zero;
    procedure TestRun_ArcCos_One;
    procedure TestRun_Sinh_Zero;
    procedure TestRun_Cosh_Zero;
    procedure TestRun_Tanh_Zero;

    { IsNaN / IsInfinite }
    procedure TestRun_IsNaN_NaN;
    procedure TestRun_IsNaN_Normal;
    procedure TestRun_IsInfinite_Inf;
    procedure TestRun_IsInfinite_Normal;

    { --- Math RTL unit --- }

    { Min / Max -- Integer }
    procedure TestRun_Min_Integer_Picks_Smaller;
    procedure TestRun_Max_Integer_Picks_Larger;
    procedure TestRun_Min_Integer_Equal;

    { Min / Max -- Double }
    procedure TestRun_Min_Double_Picks_Smaller;
    procedure TestRun_Max_Double_Picks_Larger;

    { Sign }
    procedure TestRun_Sign_Positive;
    procedure TestRun_Sign_Negative;
    procedure TestRun_Sign_Zero;

    { DivMod }
    procedure TestRun_DivMod_Basic;
    procedure TestRun_DivMod_Exact;

    { InRange }
    procedure TestRun_InRange_Inside;
    procedure TestRun_InRange_AtBoundary;
    procedure TestRun_InRange_Outside;

    { EnsureRange }
    procedure TestRun_EnsureRange_Inside;
    procedure TestRun_EnsureRange_ClampLow;
    procedure TestRun_EnsureRange_ClampHigh;

    { Pi constant }
    procedure TestRun_Pi_Approx;

    { Frac / DegToRad / RadToDeg (GH #266) }
    { Frac keeps the sign, is exact, and stays correct past the Int64
      range where X - Trunc(X) would overflow; Frac(Inf) and Frac(NaN)
      are NaN; the Float32 overload stays Float32 }
    procedure TestRun_Frac_Values;
    procedure TestRun_Frac_EdgeCases;
    { DegToRad and RadToDeg are inverses and agree with Pi }
    procedure TestRun_DegToRad_RadToDeg;

    { float mod (GH #266) }
    { float mod is C fmod: the result has the dividend's sign and is
      EXACT, even for a dividend far past the Int64 range; Float32,
      mixed integer/float and a folded constant agree with run time }
    procedure TestRun_FloatMod_Values;
    { IEEE edge cases: zero divisor, infinite dividend and NaN give NaN;
      an infinite divisor returns the dividend; a zero result keeps the
      dividend's sign; subnormal operands are exact }
    procedure TestRun_FloatMod_EdgeCases;

    { Int64 → Double promotion }
    procedure TestRun_Int64MulDouble_LargeValue;

    { DoubleToStr }
    procedure TestRun_DoubleToStr_Pi;
    procedure TestRun_DoubleToStr_Zero;
    procedure TestRun_DoubleToStr_Negative;
    procedure TestRun_DoubleToStr_SmallFractions;
    procedure TestRun_DoubleToStr_ExponentialSmall;
    procedure TestRun_DoubleToStr_ExponentialLarge;
    procedure TestRun_DoubleToStr_WideFraction;
    procedure TestRun_DoubleToStr_LargeInteger;
    procedure TestRun_DoubleToStr_VerySmallPositive;

    { StrToDouble }
    procedure TestRun_StrToDouble_Simple;
    procedure TestRun_StrToDouble_Negative;
    procedure TestRun_StrToDouble_ScientificPos;
    procedure TestRun_StrToDouble_ScientificNeg;
    procedure TestRun_StrToDouble_LargeMantissa;
    procedure TestRun_StrToDouble_Zero;
    procedure TestRun_StrToDouble_RoundTrip;

    { Abs }
    procedure TestRun_AbsInt_Positive;
    procedure TestRun_AbsInt_Negative;

    { Integer → Double/Single implicit assignment }
    procedure TestRun_IntAssignDouble;
    procedure TestRun_IntAssignSingle;
    procedure TestRun_Int64AssignDouble;

    { Mixed Single/Double arithmetic }
    procedure TestRun_SingleMulDouble;
    procedure TestRun_SingleAddSingle;
    procedure TestRun_SingleCompareSingle;

    { Real division `/` with Integer operands yields a float }
    procedure TestRun_RealDiv_IntegerOperands_RoundTrunc;
    procedure TestRun_RealDiv_TenOverFour_Half;

    { WriteLn(Double) / WriteLn(Single) — direct float output without DoubleToStr }
    procedure TestRun_WriteLn_Double_Direct;
    procedure TestRun_WriteLn_Single_Direct;
    procedure TestRun_WriteLn_Single_SevenDigits;
    { Integer arguments to float builtins + float typecasts }
    procedure TestRun_Trig_IntegerArgs;
    procedure TestRun_FloatCast_FromInteger;

    { Float constant expressions (issue #108) }
    procedure TestRun_FloatConstExpr_MulDiv;
    procedure TestRun_FloatConstExpr_MixedIntFloat;
    procedure TestRun_FloatConstExpr_NamedRef;
    procedure TestRun_FloatConstExpr_ExactValue;
    procedure TestRun_FloatConstExpr_SingleValue;
    procedure TestRun_FloatConstExpr_IntSlash;
    procedure TestRun_FloatConstExpr_TypedDoubleIntExpr;
    procedure TestRun_FloatVarInit_TypedDoubleIntExpr;
    procedure TestRun_SingleCast_RoundTripPrecision;
    { runtime.math / no-libm regression guards (GH #199) }
    procedure TestRun_Power_IntArg_Issue199;
    procedure TestRun_Abs_Double;
    procedure TestRun_Abs_Single;
    procedure TestRun_DoubleToStr_BareSingleArg;
    procedure TestRun_DoubleToStr_AbsOfSingleArg;
    procedure TestRun_SingleToStr_BareDoubleArg;
    procedure TestRun_SingleToStr_AbsOfDoubleArg;
    procedure TestRun_Sin_Single_WidensAndNarrows;
    procedure TestRun_Sin_HugeArg_PayneHanek;
    procedure TestRun_ConstDoubleArray_Elements;
    { Float32 arithmetic is evaluated in single precision: each + - * / of
      Float32 operands rounds to Float32, an integer operand converts to
      Float32 first.  arm64 kept the intermediates in double and rounded
      once, so A + (B - A) * T differed from x86-64 in the last bit
      (anti-aliased edge pixels in blaise-canvas-ui). }
    procedure TestRun_Float32_SinglePrecisionEvaluation;
    { A Single math builtin's result used as an operand (Sqrt(D) * A + C):
      arm64 computed Sqrt in double and left it unrounded, and the Single
      multiply took it as an exact Single value, so the result differed
      from x86-64's sqrtss/mulss/addss in the last bit. }
    procedure TestRun_Float32_BuiltinResultIsSinglePrecision;
  end;

implementation

const
  LE = #10;

procedure TE2EMathTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-math');
end;

{ ------------------------------------------------------------------ }
{ Sqrt                                                                 }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Sqrt_PositiveDouble;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var R: Float64;
    begin
      R := Sqrt(4.0);
      WriteLn(DoubleToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('sqrt(4)', '2', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Sqrt_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var R: Float64;
    begin
      R := Sqrt(0.0);
      WriteLn(DoubleToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('sqrt(0)', '0', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ Ceil / Floor / Round / Trunc                                         }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Ceil_Positive;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var R: Int;
    begin
      R := Ceil(2.3);
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('ceil(2.3)', '3', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Ceil_Negative;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var R: Int;
    begin
      R := Ceil(-2.7);
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('ceil(-2.7)', '-2', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Floor_Positive;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var R: Int;
    begin
      R := Floor(2.9);
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('floor(2.9)', '2', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Floor_Negative;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var R: Int;
    begin
      R := Floor(-2.3);
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('floor(-2.3)', '-3', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Round_HalfToEven_Positive;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var R: Int;
    begin
      R := Round(2.5);
      WriteLn(IntToStr(R))
    end.
    ''', '2' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_Round_HalfToEven_Negative;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var R: Int;
    begin
      R := Round(-2.5);
      WriteLn(IntToStr(R))
    end.
    ''', '-2' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_Round_BankersEveryCase;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    const
      V: array[0..12] of Float64 = (0.5, 1.5, 2.5, 3.5, 6.5, -0.5, -1.5,
        -2.5, -3.5, 2.4, 2.6, -2.6, 0.49999999999999994);
    var I: Int; S: Float32; D: Float64; Q: Int64;
    begin
      for I := 0 to 12 do Write(Round(V[I]), ' ');
      WriteLn();
      S := 2.5; Write(Round(S), ' ');
      S := 3.5; Write(Round(S), ' ');
      S := -4.5; WriteLn(Round(S));
      D := 40000000000.5; Q := Round(D); Write(Q, ' ');
      D := 4503599627370495.5; Q := Round(D); WriteLn(Q);
    end.
    ''', '0 2 2 4 6 0 -2 -2 -4 2 3 -3 0 ' + Chr(10) +
         '2 4 -4' + Chr(10) + '40000000000 4503599627370496' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_RoundTrunc_Int64Result;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64; S: Float32; I: Int;
    begin
      D := 40000000000.5;
      WriteLn(Round(D));
      WriteLn(IntToStr(Trunc(D)));
      WriteLn(Round(D) * 2 + Trunc(-D));
      S := 3.0e10;
      WriteLn(Trunc(S));
      I := Round(2.5) + Trunc(7.9);
      WriteLn(I);
    end.
    ''', '40000000000' + Chr(10) + '40000000000' + Chr(10) +
         '40000000000' + Chr(10) + '30000001024' + Chr(10) + '9' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_CeilFloor_Int64Result;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64; S: Float32; I: Int;
    begin
      D := 40000000000.5;
      WriteLn(Ceil(D));
      WriteLn(IntToStr(Floor(D)));
      WriteLn(Ceil(D) * 2 + Floor(-D));
      S := 3.0e10;
      WriteLn(Floor(S));
      WriteLn(Ceil(-2.5), ' ', Floor(-2.5));
      I := Ceil(2.1) + Floor(7.9);
      WriteLn(I);
    end.
    ''', '40000000001' + Chr(10) + '40000000000' + Chr(10) +
         '40000000001' + Chr(10) + '30000001024' + Chr(10) +
         '-2 -3' + Chr(10) + '10' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_Trunc_Positive;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var R: Int;
    begin
      R := Trunc(3.9);
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('trunc(3.9)', '3', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Trunc_Negative;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var R: Int;
    begin
      R := Trunc(-3.9);
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('trunc(-3.9)', '-3', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ Ln / Log2 / Log10                                                    }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Ln_E;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Ln(2.71828182845904523536));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('ln(e) approx 1', '1', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Log2_PowerOfTwo;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Log2(8.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('log2(8)', '3', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Log10_Hundred;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Log10(100.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('log10(100)', '2', Trim(Output));
end;

{ --- Exp (issue #252) --- }

{ e^x is asserted through scaled-and-rounded integers everywhere it could
  vary by an ulp between the port and any reader's reference exp(); the
  scale keeps the mantissa noise (<= a few ulps) far from a rounding tie,
  so one expectation is valid on every target. }

procedure TE2EMathTests.TestRun_Exp_One;
const
  Src = '''
    program P; uses Math;
    begin
      WriteLn(DoubleToStr(Exp(0.0)));
      WriteLn(IntToStr(Round(Exp(1.0) * 1000000000000.0)))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src,
    '1' + LE +
    '2718281828459' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Exp_NegOne;
const
  Src = '''
    program P; uses Math;
    begin
      WriteLn(IntToStr(Round(Exp(-1.0) * 1000000.0)))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, '367879' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Exp_LnIsInverse;
const
  Src = '''
    program P; uses Math;
    begin
      WriteLn(IntToStr(Round(Exp(Ln(2.0)))))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, '2' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Exp_OverflowsToInf;
const
  Src = '''
    program P; uses Math;
    begin
      if IsInfinite(Exp(710.0)) then WriteLn('inf') else WriteLn('not-inf')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, 'inf' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Exp_UnderflowsToZero;
const
  Src = '''
    program P; uses Math;
    begin
      WriteLn(DoubleToStr(Exp(-746.0)))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, '0' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Exp_NaN_NaN;
const
  Src = '''
    program P; uses Math;
    var X: Float64;
    begin
      X := 0.0 / 0.0;
      if IsNaN(Exp(X)) then WriteLn('yes') else WriteLn('no')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, 'yes' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Exp_SingleArg;
const
  Src = '''
    program P; uses Math;
    var S: Float32;
    begin
      S := 1.0;
      WriteLn(IntToStr(Round(Exp(S) * 1000000.0)))
    end.
    ''';
begin
  { Exp(Float32) returns Float32 (rounded through the double kernel), so the
    value is the correctly rounded single 2.71828183... }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, '2718282' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Exp_Issue252_Repro;
const
  { The program shape from issue #252, which reported "Semantic error:
    Undeclared function 'Exp'" for `i := exp(33.3)` while Sqrt worked
    without uses Math.  The value is printed through SingleToStr, whose
    rendering is identical on every target (the shared _SingleToStr).
    Since BUG-20261110 a bare WriteLn(i) prints the same text on every
    target too (TestRun_WriteLn_Single_SevenDigits pins that); the Exp
    wiring is what this test pins. }
  Src = '''
    program P;
    uses math, classicpascaltypes;
    var i: single;
    begin
      i := exp(33.3);
      writeln(SingleToStr(i))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '2.897385e+14' + LE, 0);
end;

{ --- Expm1 --- }

procedure TE2EMathTests.TestRun_Expm1_Zero;
const
  Src = '''
    program P; uses Math;
    begin
      WriteLn(DoubleToStr(Expm1(0.0)));
      WriteLn(IntToStr(Round(Expm1(Ln(3.0)) * 1000000000.0)))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src,
    '0' + LE +
    '2000000000' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Expm1_LnIsInverse;
const
  Src = '''
    program P; uses Math;
    begin
      WriteLn(IntToStr(Round(Expm1(Ln(7.0)) * 1000000.0)))
    end.
    ''';
begin
  { expm1(ln 7) = 6 }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, '6000000' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Expm1_SmallArgumentNoCancellation;
const
  Src = '''
    program P; uses Math;
    var X, D, E: Float64;
    begin
      X := 0.000000000000000000000000000001;
      D := Exp(X) - 1.0;
      E := Expm1(X);
      if (D = 0.0) and (E = X) then WriteLn('accurate')
      else WriteLn('lost')
    end.
    ''';
begin
  { Exp(x) - 1 rounds away the x^2/2 term, and for tiny x the result is
    exactly 1.0 — the naive expression is exactly 0 — while Expm1 keeps
    the whole correction (x back out unchanged).  This is what
    _BlaiseExpm1's small-x path is for. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, 'accurate' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Expm1_SingleArg;
const
  Src = '''
    program P; uses Math;
    var S, R: Float32;
    begin
      S := 0.5;
      R := Expm1(S);
      WriteLn(IntToStr(Round(R * 100000000.0)))
    end.
    ''';
begin
  { Expm1(Float32) returns Float32: the single-precision rendering of
    exp(0.5) - 1 = 0.64872127... }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, '64872128' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ Power                                                                }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Power_Square;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Power(3.0, 2.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('power(3,2)', '9', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Power_Zero_Exp;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Power(5.0, 0.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('power(5,0)', '1', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ Trig                                                                 }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Sin_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Sin(0.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('sin(0)', '0', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Cos_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Cos(0.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('cos(0)', '1', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Tan_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Tan(0.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('tan(0)', '0', Trim(Output));
end;

procedure TE2EMathTests.TestRun_ArcTan_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(ArcTan(0.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('arctan(0)', '0', Trim(Output));
end;

procedure TE2EMathTests.TestRun_ArcTan2_OneOne;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Float64;
    begin
      { ArcTan2(1, 1) = pi/4, roughly 0.785 -- verify positive and < 1 }
      R := ArcTan2(1.0, 1.0);
      if (R > 0.7) and (R < 0.8) then WriteLn('ok') else WriteLn('fail')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('arctan2(1,1)', 'ok', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ ArcSin / ArcCos / Sinh / Cosh / Tanh                                }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_ArcSin_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(ArcSin(0.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('arcsin(0)', '0', Trim(Output));
end;

procedure TE2EMathTests.TestRun_ArcCos_One;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(ArcCos(1.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('arccos(1)', '0', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Sinh_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Sinh(0.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('sinh(0)', '0', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Cosh_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Cosh(0.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('cosh(0)', '1', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Tanh_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      R := Round(Tanh(0.0));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('tanh(0)', '0', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ IsNaN / IsInfinite                                                   }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_IsNaN_NaN;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X: Float64;
    begin
      X := 0.0 / 0.0;
      if IsNaN(X) then WriteLn('yes') else WriteLn('no')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('isnan(0/0)', 'yes', Trim(Output));
end;

procedure TE2EMathTests.TestRun_IsNaN_Normal;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X: Float64;
    begin
      X := 42.0;
      if IsNaN(X) then WriteLn('yes') else WriteLn('no')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('isnan(42)', 'no', Trim(Output));
end;

procedure TE2EMathTests.TestRun_IsInfinite_Inf;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X: Float64;
    begin
      X := 1.0 / 0.0;
      if IsInfinite(X) then WriteLn('yes') else WriteLn('no')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('isinfinite(1/0)', 'yes', Trim(Output));
end;

procedure TE2EMathTests.TestRun_IsInfinite_Normal;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X: Float64;
    begin
      X := 42.0;
      if IsInfinite(X) then WriteLn('yes') else WriteLn('no')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('isinfinite(42)', 'no', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ Min / Max -- Integer                                                  }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Min_Integer_Picks_Smaller;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var A, B: Int;
    begin A := 7; B := 3; WriteLn(IntToStr(Min(A, B))) end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('min(7,3)', '3', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Max_Integer_Picks_Larger;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var A, B: Int;
    begin A := 7; B := 3; WriteLn(IntToStr(Max(A, B))) end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('max(7,3)', '7', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Min_Integer_Equal;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var A, B: Int;
    begin A := 5; B := 5; WriteLn(IntToStr(Min(A, B))) end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('min(5,5)', '5', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ Min / Max -- Double                                                   }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Min_Double_Picks_Smaller;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var A, B, R: Float64;
    begin
      A := 1.5;
      B := 2.5;
      R := Min(A, B);
      if R = 1.5 then WriteLn('ok') else WriteLn('fail')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('min(1.5,2.5)', 'ok', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Max_Double_Picks_Larger;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var A, B, R: Float64;
    begin
      A := 1.5;
      B := 2.5;
      R := Max(A, B);
      if R = 2.5 then WriteLn('ok') else WriteLn('fail')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('max(1.5,2.5)', 'ok', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ Sign                                                                 }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Sign_Positive;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X: Int;
    begin X := 42; WriteLn(IntToStr(Sign(X))) end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('sign(42)', '1', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Sign_Negative;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X: Int;
    begin X := -7; WriteLn(IntToStr(Sign(X))) end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('sign(-7)', '-1', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Sign_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X: Int;
    begin X := 0; WriteLn(IntToStr(Sign(X))) end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('sign(0)', '0', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ DivMod                                                               }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_DivMod_Basic;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var Q, R: Int;
    begin
      DivMod(17, 5, Q, R);
      WriteLn(IntToStr(Q));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('divmod(17,5)', '3' + #10 + '2', Trim(Output));
end;

procedure TE2EMathTests.TestRun_DivMod_Exact;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var Q, R: Int;
    begin
      DivMod(12, 4, Q, R);
      WriteLn(IntToStr(Q));
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('divmod(12,4)', '3' + #10 + '0', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ InRange                                                              }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_InRange_Inside;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var V, Lo, Hi: Int;
    begin
      V := 5; Lo := 1; Hi := 10;
      if InRange(V, Lo, Hi) then WriteLn('yes') else WriteLn('no')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('inrange(5,1,10)', 'yes', Trim(Output));
end;

procedure TE2EMathTests.TestRun_InRange_AtBoundary;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var V, Lo, Hi: Int;
    begin
      V := 1; Lo := 1; Hi := 10;
      if InRange(V, Lo, Hi) then WriteLn('yes') else WriteLn('no')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('inrange(1,1,10)', 'yes', Trim(Output));
end;

procedure TE2EMathTests.TestRun_InRange_Outside;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var V, Lo, Hi: Int;
    begin
      V := 11; Lo := 1; Hi := 10;
      if InRange(V, Lo, Hi) then WriteLn('yes') else WriteLn('no')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('inrange(11,1,10)', 'no', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ EnsureRange                                                          }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_EnsureRange_Inside;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var V, Lo, Hi: Int;
    begin V := 5; Lo := 1; Hi := 10; WriteLn(IntToStr(EnsureRange(V, Lo, Hi))) end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('ensurerange(5,1,10)', '5', Trim(Output));
end;

procedure TE2EMathTests.TestRun_EnsureRange_ClampLow;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var V, Lo, Hi: Int;
    begin V := -3; Lo := 1; Hi := 10; WriteLn(IntToStr(EnsureRange(V, Lo, Hi))) end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('ensurerange(-3,1,10)', '1', Trim(Output));
end;

procedure TE2EMathTests.TestRun_EnsureRange_ClampHigh;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var V, Lo, Hi: Int;
    begin V := 15; Lo := 1; Hi := 10; WriteLn(IntToStr(EnsureRange(V, Lo, Hi))) end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('ensurerange(15,1,10)', '10', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ Pi constant                                                          }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Pi_Approx;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var R: Int;
    begin
      { Pi is approximately 3.14159 -- Round gives 3 }
      R := Round(Pi);
      WriteLn(IntToStr(R))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('round(pi)', '3', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Int64MulDouble_LargeValue;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var M: Int64; D: Float64;
    begin
      M := 123456789012345;
      D := M * 1.0;
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('Int64*Float64', '123456789012345', Trim(Output));
end;

procedure TE2EMathTests.TestRun_DoubleToStr_Pi;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var D: Float64;
    begin
      D := 3.14159;
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('DoubleToStr(3.14159)', '3.14159', Trim(Output));
end;

procedure TE2EMathTests.TestRun_DoubleToStr_Zero;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    begin
      WriteLn(DoubleToStr(0.0))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('DoubleToStr(0.0)', '0', Trim(Output));
end;

procedure TE2EMathTests.TestRun_DoubleToStr_Negative;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var D: Float64;
    begin
      D := -42.5;
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('DoubleToStr(-42.5)', '-42.5', Trim(Output));
end;

procedure TE2EMathTests.TestRun_DoubleToStr_SmallFractions;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    begin
      WriteLn(DoubleToStr(0.1));
      WriteLn(DoubleToStr(0.2));
      WriteLn(DoubleToStr(0.3))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('fractions', '0.1' + LineEnding + '0.2' + LineEnding + '0.3',
    Trim(Output));
end;

procedure TE2EMathTests.TestRun_DoubleToStr_ExponentialSmall;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    begin
      WriteLn(DoubleToStr(1e-10));
      WriteLn(DoubleToStr(1e-100))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('small exp', '1e-10' + LineEnding + '1e-100', Trim(Output));
end;

procedure TE2EMathTests.TestRun_DoubleToStr_ExponentialLarge;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    begin
      WriteLn(DoubleToStr(1e+100));
      WriteLn(DoubleToStr(1e+308))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('large exp', '1e+100' + LineEnding + '1e+308', Trim(Output));
end;

{ Values whose fraction took 61 bits: ten times that overflowed, and digits
  lost 8 }
procedure TE2EMathTests.TestRun_DoubleToStr_WideFraction;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var
      S: Float32;
    begin
      WriteLn(69999.5);
      WriteLn(DoubleToStr(79046.17));
      WriteLn(DoubleToStr(0.00059));
      WriteLn(DoubleToStr(5e-324));
      S := 69999.5;
      WriteLn(SingleToStr(S))
    end.
    ''',
    '69999.5' + LineEnding + '79046.17' + LineEnding + '0.00059' + LineEnding +
    '4.94065645841247e-324' + LineEnding + '69999.5' + LineEnding, 0);
end;

procedure TE2EMathTests.TestRun_DoubleToStr_LargeInteger;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    begin
      WriteLn(DoubleToStr(1000000.0));
      WriteLn(DoubleToStr(99999999999999.0))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('large int', '1000000' + LineEnding + '99999999999999',
    Trim(Output));
end;

procedure TE2EMathTests.TestRun_DoubleToStr_VerySmallPositive;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    begin
      WriteLn(DoubleToStr(0.0001))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('DoubleToStr(0.0001)', '0.0001', Trim(Output));
end;

{ StrToDouble tests run on BOTH backends (AssertRunsOnAll) — they pinned the
  native StrToDouble float-return bug where the result was read from %rax instead
  of %xmm0.  WriteLn(DoubleToStr(D)) emits 'value' + newline. }
procedure TE2EMathTests.TestRun_StrToDouble_Simple;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64; S: String;
    begin
      S := '3.14';
      D := StrToDouble(S);
      WriteLn(DoubleToStr(D))
    end.
    ''', '3.14' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_StrToDouble_Negative;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64; S: String;
    begin
      S := '-1.5';
      D := StrToDouble(S);
      WriteLn(DoubleToStr(D))
    end.
    ''', '-1.5' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_StrToDouble_ScientificPos;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64; S: String;
    begin
      S := '1e10';
      D := StrToDouble(S);
      WriteLn(DoubleToStr(D))
    end.
    ''', '10000000000' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_StrToDouble_ScientificNeg;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64; S: String;
    begin
      S := '1e-10';
      D := StrToDouble(S);
      WriteLn(DoubleToStr(D))
    end.
    ''', '1e-10' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_StrToDouble_LargeMantissa;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64; S: String;
    begin
      S := '1234567890.12345';
      D := StrToDouble(S);
      WriteLn(DoubleToStr(D))
    end.
    ''', '1234567890.12345' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_StrToDouble_Zero;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64; S: String;
    begin
      S := '0';
      D := StrToDouble(S);
      WriteLn(DoubleToStr(D))
    end.
    ''', '0' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_StrToDouble_RoundTrip;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64;
    begin
      D := StrToDouble(DoubleToStr(3.14159265358979));
      WriteLn(DoubleToStr(D))
    end.
    ''', '3.14159265358979' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_AbsInt_Positive;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    begin
      WriteLn(Abs(42))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('Abs(42)', '42', Trim(Output));
end;

procedure TE2EMathTests.TestRun_AbsInt_Negative;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    begin
      WriteLn(Abs(-7))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('Abs(-7)', '7', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ Integer → Double/Single implicit assignment                          }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_IntAssignDouble;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var D: Float64;
    begin
      D := 4345;
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('4345 as Float64', '4345', Trim(Output));
end;

procedure TE2EMathTests.TestRun_IntAssignSingle;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var S: Float32;
        D: Float64;
    begin
      S := 42;
      D := S;
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('42 as Float32→Float64', '42', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Int64AssignDouble;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var N: Int64;
        D: Float64;
    begin
      N := 123456789;
      D := N;
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('123456789 as Float64', '123456789', Trim(Output));
end;

procedure TE2EMathTests.TestRun_SingleMulDouble;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var S: Float32;
        D: Float64;
    begin
      S := 3.5;
      D := S * 2.0;
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('3.5*2.0', '7', Trim(Output));
end;

procedure TE2EMathTests.TestRun_SingleAddSingle;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var A, B, C: Float32;
        D: Float64;
    begin
      A := 1.5;
      B := 2.5;
      C := A + B;
      D := C;
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('1.5+2.5', '4', Trim(Output));
end;

procedure TE2EMathTests.TestRun_SingleCompareSingle;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var A, B: Float32;
    begin
      A := 1.5;
      B := 2.5;
      if A < B then
        WriteLn('less')
      else
        WriteLn('not less')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('1.5<2.5', 'less', Trim(Output));
end;

procedure TE2EMathTests.TestRun_RealDiv_IntegerOperands_RoundTrunc;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var X, Y, Z: Int;
    begin
      X := 3;
      Y := 10;
      Z := Round(Y / X);
      WriteLn(IntToStr(Z));
      Z := Trunc(Y / X);
      WriteLn(IntToStr(Z))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('Round(10/3) and Trunc(10/3)', '3' + LineEnding + '3', Trim(Output));
end;

procedure TE2EMathTests.TestRun_RealDiv_TenOverFour_Half;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var X, Y: Int; D: Float64;
    begin
      X := 4;
      Y := 10;
      D := Y / X;
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('10/4', '2.5', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ WriteLn(Double) / WriteLn(Single) direct float output              }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_WriteLn_Double_Direct;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var D: Float64;
    begin
      D := 3.14;
      WriteLn(D)
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('WriteLn(Float64)', '3.14', Trim(Output));
end;

procedure TE2EMathTests.TestRun_WriteLn_Single_Direct;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var S: Float32;
    begin
      S := 1.5;
      WriteLn(S)
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('WriteLn(Float32)', '1.5', Trim(Output));
end;

procedure TE2EMathTests.TestRun_WriteLn_Single_SevenDigits;
const
  { BUG-20261110: WriteLn of a Single renders with 7 significant digits on
    every target, exactly as SingleToStr does.  arm64 used to widen it to
    double and print the widened value's 15 digits (0.333333343267441,
    289738527342592), while x86-64 printed 0.3333333 and 2.897385e+14. }
  Src = '''
    program P;
    var S, T: Float32; I: Int;
    function Half(X: Float32): Float32;
    begin
      Result := X / 2.0
    end;
    begin
      I := 7;
      S := 1.0 / 3.0;
      T := 289738527342592.0;
      WriteLn(S);
      WriteLn(T);
      WriteLn(SingleToStr(S));
      Write(S, ' ', T);
      WriteLn();
      WriteLn(-S);
      WriteLn(S + S);
      WriteLn(Half(S));
      WriteLn(Float32(I));
      WriteLn('[', S:12, ']')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '0.3333333' + LE + '2.897385e+14' + LE + '0.3333333' + LE +
    '0.3333333 2.897385e+14' + LE + '-0.3333333' + LE + '0.6666667' + LE +
    '0.1666667' + LE + '7' + LE + '[   0.3333333]' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Trig_IntegerArgs;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { tanh(32) ~ 1.0; sin(12 rad) ~ -0.53657; sqrt(16) = 4; 2^10 = 1024 }
  AssertRTLRunsOnAll(
    '''
    program P; uses Math;
    var
      d: Float64;
      s: Float32;
      i: Int;
    begin
      i := 32;
      d := Tanh(i);
      WriteLn(Round(d * 1000));
      s := Sin(12);
      WriteLn(Round(s * 1000));
      d := Sqrt(16);
      WriteLn(Round(d));
      WriteLn(Round(Power(2, 10)));
    end.
    ''', '1000' + LE + '-537' + LE + '4' + LE + '1024' + LE, 0);
end;

procedure TE2EMathTests.TestRun_FloatCast_FromInteger;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(
    '''
    program P; uses Math;
    var
      d: Float64;
      s: Float32;
      i: Int;
    begin
      i := 32;
      d := Float64(i);
      s := Float32(i);
      WriteLn(Round(d));
      WriteLn(Round(s * 2));
      d := Tanh(Float32(i));
      WriteLn(Round(d * 1000));
    end.
    ''', '32' + LE + '64' + LE + '1000' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ Float constant expressions (issue #108)                             }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_FloatConstExpr_MulDiv;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    const
      X = 3.0 * 2.0;
      Y = 10.0 / 4.0;
    begin
      WriteLn(Round(X));
      WriteLn(Y)
    end.
    ''', '6' + LE + '2.5' + LE, 0);
end;

procedure TE2EMathTests.TestRun_FloatConstExpr_MixedIntFloat;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    const X = 2 * 1.5;
    begin
      WriteLn(X)
    end.
    ''', '3' + LE, 0);
end;

procedure TE2EMathTests.TestRun_FloatConstExpr_NamedRef;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    const
      PI = 3.14;
      TAU = PI * 2.0;
    begin
      WriteLn(TAU)
    end.
    ''', '6.28' + LE, 0);
end;

{ A folded constant is the same value as the operation gives at run time, not
  one of 15 digits }
procedure TE2EMathTests.TestRun_FloatConstExpr_ExactValue;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    const
      Third = 1.0 / 3.0;
      Sum = 0.1 + 0.2;
      Wide = 79046.17 * 1.0;
      Minus = -(0.1 + 0.2);
      Big = 1.0e308 * 10.0;
    var
      X, Y: Float64;
    begin
      X := 1.0;
      Y := 3.0;
      WriteLn(Third = X / Y);
      X := 0.1;
      Y := 0.2;
      WriteLn(Sum = X + Y);
      X := 79046.17;
      WriteLn(Wide = X);
      X := 0.1;
      WriteLn(Minus = -(X + Y));
      X := 1.0e308;
      WriteLn(Big = X * 10.0)
    end.
    ''',
    'True' + LineEnding + 'True' + LineEnding + 'True' + LineEnding + 'True' +
    LineEnding + 'True' + LineEnding, 0);
end;

{ A constant made from one of type Float32 has the value which that holds }
procedure TE2EMathTests.TestRun_FloatConstExpr_SingleValue;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TKeeper = class
      const
        Part: Float32 = 0.1;
      end;
    const
      Tenth: Float32 = 0.1;
      Same = Tenth;
      Made = Tenth * 1.0;
      Minus = -Tenth;
      Typed: Float64 = Tenth;
      Wide: Float32 = 16777217.0;
      Cut = Wide + 0.0;
      OfClass = TKeeper.Part * 1.0;
    var
      S: Float32;
      D: Float64;
    begin
      S := 0.1;
      D := S;
      WriteLn(Same = D, ' ', Made = D, ' ', Minus = -D, ' ', Typed = D, ' ',
        OfClass = D);
      WriteLn(Cut = 16777216.0);
      D := Tenth;
      WriteLn(S = Tenth, ' ', D = S)
    end.
    ''',
    'True True True True True' + LineEnding + 'True' + LineEnding +
    'True True' + LineEnding, 0);
end;

procedure TE2EMathTests.TestRun_FloatConstExpr_IntSlash;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    const X = 10 / 4;
    begin
      WriteLn(X)
    end.
    ''', '2.5' + LE, 0);
end;

procedure TE2EMathTests.TestRun_FloatConstExpr_TypedDoubleIntExpr;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    const X: Float64 = 2 * 3;
    begin
      WriteLn(X)
    end.
    ''', '6' + LE, 0);
end;

procedure TE2EMathTests.TestRun_FloatVarInit_TypedDoubleIntExpr;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    var Y: Float64 = 2 * 3;
    begin
      WriteLn(Y)
    end.
    ''', '6' + LE, 0);
end;

procedure TE2EMathTests.TestRun_SingleCast_RoundTripPrecision;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { A Single(X)/Double(X) numeric cast must perform a REAL conversion, not a
    bit copy (leg 30 — the compiler's own blaise.assembler.x86_64.pas:3088
    'FVal := Float32(DVal)').  Double(Single(x)) must lose precision to 32-bit,
    so the printed value is the single-rounded double, not the original. }
  AssertTrue('compile+run', CompileAndRun(
    '''
    program P;
    var D: Float64;
    begin
      D := 3.14159265358979;
      D := Float64(Float32(D));
      WriteLn(DoubleToStr(D))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('single round-trip loses precision to 32-bit',
    '3.14159274101257', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ runtime.math / no-libm regression guards                             }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Power_IntArg_Issue199;
begin
  { GH #199: Power() compiled but the binary died at run time with
    "undefined symbol: pow" -- the native backend emitted a libm call
    that nothing linked.  Power now lowers to the pure-Pascal
    $_BlaisePow in runtime.math, so this program must compile, LINK and
    RUN on both backends with no libm anywhere.  The integer argument
    also pins the int->double widening of builtin args. }
  AssertRTLRunsOnAll(
    '''
    program P; uses Math;
    var
      X: Int;
      R: Float64;
    begin
      X := 5;
      R := Power(3, X);
      WriteLn(DoubleToStr(R))
    end.
    ''', '243' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_Abs_Double;
begin
  { float Abs must lower through the float path (QBE $_BlaiseFabs /
    native bit ops), never the integer cltd/xor arm }
  AssertRunsOnAll(
    '''
    program P;
    var X: Float64;
    begin
      X := -2.5;
      WriteLn(DoubleToStr(Abs(X)));
      X := 2.5;
      WriteLn(DoubleToStr(Abs(X)))
    end.
    ''', '2.5' + Chr(10) + '2.5' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_Abs_Single;
begin
  { GH #200: Abs(Single) returned the argument unchanged on the native
    backend (float Abs had no Single arm; only Double was fixed for
    #199).  Same negative-literal shape as the issue repro.  SingleToStr
    (not DoubleToStr) keeps the result at Single precision -- widening
    for DoubleToStr would print extra mantissa digits that differ by
    backend depending on how each parses the Single literal. }
  AssertRunsOnAll(
    '''
    program P;
    var X: Float32;
    begin
      X := -34.45;
      WriteLn(SingleToStr(Abs(X)));
      X := 34.45;
      WriteLn(SingleToStr(Abs(X)))
    end.
    ''', '34.45' + Chr(10) + '34.45' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_DoubleToStr_BareSingleArg;
begin
  { DoubleToStr(X) where X: Single, no Abs involved -- the simplest shape
    that exposes the bug: a Single value fed to a builtin whose RTL callee
    (_DoubleToStr) expects a Double-width operand.  QBE emitted invalid IR
    ("invalid type for first operand ... in arg"); native skipped the
    Single->Double widen entirely and _DoubleToStr read the 32-bit Single
    bit pattern as if it were a Double (movsd on a movss-sized value),
    printing values like 5.2e-315 for X = 0.5.  Trunc(... * 1e6) keeps the
    comparison stable across backends despite differing widened mantissas. }
  AssertRunsOnAll(
    '''
    program P;
    var X: Float32;
    begin
      X := 34.45;
      WriteLn(IntToStr(Trunc(StrToDouble(DoubleToStr(X)) * 1000000.0)))
    end.
    ''', '34450000' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_DoubleToStr_AbsOfSingleArg;
begin
  { DoubleToStr(Abs(X)) where X: Single -- the argument expression resolves
    to Single, not Double.  QBE's DoubleToStr call site assumed its operand
    was always 'd' and passed the 's' value straight through, producing
    invalid IR ("invalid type for first operand ... in arg"); native had
    the identical gap (see TestRun_DoubleToStr_BareSingleArg).  Found while
    adding Single Abs coverage for GH #200; DoubleToStr must widen.
    Trunc(... * 1e6) is a stable comparison across backends -- the raw
    DoubleToStr string differs by mantissa noise once a Single is widened
    (34.4500007629395 on QBE vs 34.4499895618297 on native), both correct
    roundings of the same Single bit pattern through different widening
    paths, so asserting the literal string would be backend-fragile. }
  AssertRunsOnAll(
    '''
    program P;
    var X: Float32;
    begin
      X := -34.45;
      WriteLn(IntToStr(Trunc(StrToDouble(DoubleToStr(Abs(X))) * 1000000.0)))
    end.
    ''', '34450000' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_SingleToStr_BareDoubleArg;
begin
  { Mirror of TestRun_DoubleToStr_BareSingleArg: SingleToStr(D) where
    D: Double, no Abs involved -- implicit Double->Single narrowing is
    legal at an argument position (matches a plain `S := D;` assignment),
    so this is a reachable call shape, not an ill-typed program. }
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64;
    begin
      D := 34.45;
      WriteLn(SingleToStr(D))
    end.
    ''', '34.45' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_SingleToStr_AbsOfDoubleArg;
begin
  { Mirror of TestRun_DoubleToStr_AbsOfSingleArg: SingleToStr(Abs(D)) where
    D: Double.  Implicit Double->Single narrowing is legal at an argument
    position, so this is a reachable call shape, not an ill-typed program.
    Both backends assumed the operand was already Single-width: QBE emitted
    invalid IR (passed 'd' where 's' was declared), native passed a Double
    bit pattern straight to _SingleToStr's movss-based ABI and printed
    garbage.  Both must narrow before the call. }
  AssertRunsOnAll(
    '''
    program P;
    var D: Float64;
    begin
      D := -34.45;
      WriteLn(SingleToStr(Abs(D)))
    end.
    ''', '34.45' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_Sin_Single_WidensAndNarrows;
begin
  { Single trig: the backends widen to double, call the runtime.math
    kernel, and narrow the result back to Single.  sin(0.5) = 0.479426;
    the value printed is the SINGLE-rounded result. }
  AssertRTLRunsOnAll(
    '''
    program P; uses Math;
    var X, R: Float32;
    begin
      X := 0.5;
      R := Sin(X);
      WriteLn(IntToStr(Trunc(R * 1000000.0)))
    end.
    ''', '479425' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_Sin_HugeArg_PayneHanek;
begin
  { sin(1e300) requires full Payne-Hanek argument reduction (the 2/pi
    bit table): a naive fmod-style reduction returns garbage.  Value
    check to 6 digits keeps a 2-ulp implementation margin. }
  AssertRTLRunsOnAll(
    '''
    program P; uses Math;
    var X: Float64;
    begin
      X := 1.0e300;
      WriteLn(IntToStr(Trunc(Sin(X) * 1000000.0)))
    end.
    ''', '-817881' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_ConstDoubleArray_Elements;
begin
  { const array of Double: the x86-64 backend used to emit the elements
    as '.quad 0.25' (gas silently mis-assembles float text under an
    integer directive -> every element read garbage) and the QBE backend
    emitted 'l 0.25' (invalid IR).  Both must carry float data items. }
  AssertRunsOnAll(
    '''
    program P;
    const
      C: array[0..2] of Float64 = (0.25, 0.5, 1.66666666666666019037e-01);
    var
      X: Float64;
      K: Int;
    begin
      K := 1;
      X := C[0] + C[K] * 2.0;
      WriteLn(DoubleToStr(X));
      if (C[2] > 0.16) and (C[2] < 0.17) then
        WriteLn('sci-ok')
    end.
    ''', '1.25' + Chr(10) + 'sci-ok' + Chr(10), 0);
end;

procedure TE2EMathTests.TestRun_MinMaxSign;
const
  {
    Math's Min, Max and Sign on Integer and Double values.  Replaces the QBE IR
    checks in cp.test.math. }
  Src = '''
    program P;
    uses Math;
    var A, B, Z: Int; X, Y: Float64;
    begin
      A := -3; B := 5; Z := 0;
      WriteLn(Min(A, B), ' ', Max(A, B));
      X := 1.5; Y := -2.25;
      WriteLn(DoubleToStr(Max(X, Y)), ' ', DoubleToStr(Min(X, Y)));
      WriteLn(Sign(A), ' ', Sign(B), ' ', Sign(Z))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '-3 5' + LE +
    '1.5 -2.25' + LE +
    '-1 1 0' + LE, 0);
end;

procedure TE2EMathTests.TestRun_MathGaps_VarParamsIndirectRecordSingleTrig;
const
  {
    Math gaps the existing math tests did not run: a var Double parameter
    read (it used to be a 32-bit integer load of half the value) and an out
    Double written, a record passed by const through a procedural variable
    (the aggregate argument ABI), Single arguments to the hyperbolic and
    inverse trigonometric functions (widened to Double and narrowed back), and
    Integer arguments promoted to Double for Sin / Power / Double() /
    Single() / real division. }
  Src = '''
    program MathGaps; uses Math;
    type
      TR = record A, B: Int; end;
      TH = procedure(const R: TR);
    procedure Q(var V: Float64; out W: Float64);
    var X: Float64;
    begin
      X := V;
      W := X * 2
    end;
    procedure Show(const R: TR);
    begin
      WriteLn(R.A, ' ', R.B)
    end;
    var
      D, E: Float64; S, T: Float32; H: TH; V: TR; I: Int;
    begin
      D := 1.25;
      Q(D, E);
      WriteLn(E:0:2);
      H := @Show;
      V.A := 7; V.B := -3;
      H(V);
      S := 0.5;
      T := Sinh(S); Write(T:0:4, ' ');
      T := Cosh(S); Write(T:0:4, ' ');
      T := Tanh(S); Write(T:0:4, ' ');
      T := ArcTan(S); Write(T:0:4, ' ');
      T := ArcSin(S); Write(T:0:4, ' ');
      T := ArcCos(S); WriteLn(T:0:4);
      I := 3;
      WriteLn(Sin(I):0:4, ' ', Power(2, 10):0:0, ' ', Float64(I):0:1, ' ', Float32(I):0:1, ' ', (I / 2):0:1)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src,
    '2.50' + LE +
    '7 -3' + LE +
    '0.5211 1.1276 0.4621 0.4636 0.5236 1.0472' + LE +
    '0.1411 1024 3.0 3.0 1.5' + LE, 0);
end;

procedure TE2EMathTests.TestRun_FloatToOrdinal_OnlyTruncAndRound;
const
  SrcOk = '''
    program P;
    type TC = (cA, cB, cC);
    var D: Float64; I: Int32; E: TC;
    begin
      D := 3.7; I := 7; E := cC;
      WriteLn(Trunc(D), ' ', Round(D), ' ', Trunc(I / 2), ' ',
        Int32(E), ' ', Byte(I + 250), ' ', Float64(I) / 2:0:1)
    end.
    ''';
  SrcCast = '''
    program P;
    var D: Float64; I: Int32;
    begin
      D := 3.7; I := Int32(D); WriteLn(I)
    end.
    ''';
  SrcOrd = '''
    program P;
    var I: Int32;
    begin
      I := 7; WriteLn(Ord(I / 2))
    end.
    ''';
  SrcIntToStr = '''
    program P;
    uses SysUtils;
    var D: Float64;
    begin
      D := 2.5; WriteLn(IntToStr(D))
    end.
    ''';
  SrcXor = '''
    program P;
    var I: Int32; D: Float64;
    begin
      I := 1; D := 2.5; WriteLn(I xor D)
    end.
    ''';
var
  BinFile, ToolOut: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcOk, '3 4 3 2 1 3.5' + LE, 0);
  AssertTrue('Int32(D) is rejected',
    CompileNativeCLI(SrcCast, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('names the conversion: ' + ToolOut,
    Pos('Illegal type conversion from ''Float64'' to ''Int32''', ToolOut) >= 0);
  AssertTrue('Ord(I / 2) is rejected',
    CompileNativeCLI(SrcOrd, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('names Ord: ' + ToolOut,
    Pos('Ord expects an ordinal value', ToolOut) >= 0);
  AssertTrue('IntToStr(D) is rejected',
    CompileNativeCLI(SrcIntToStr, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('names the argument: ' + ToolOut,
    Pos('argument of ''IntToStr'' must be an integer', ToolOut) >= 0);
  AssertTrue('I xor D is rejected',
    CompileNativeCLI(SrcXor, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('names the operator: ' + ToolOut,
    Pos('''xor'' requires integer or Boolean operands', ToolOut) >= 0);
end;

procedure TE2EMathTests.TestRun_FloatCompare_NaNAndOrdered;
const
  Src = '''
    program P;
    var Z, NaN, A, B: Float64; S, T: Float32;

    procedure Row(const ATag: string; X, Y: Float64);
    begin
      Write(ATag, ' ', X = Y, X <> Y, X < Y, X <= Y, X > Y, X >= Y, ' ');
      if X = Y then Write('E') else Write('e');
      if X <> Y then Write('N') else Write('n');
      if X < Y then Write('L') else Write('l');
      if X <= Y then Write('M') else Write('m');
      if X > Y then Write('G') else Write('g');
      if X >= Y then Write('H') else Write('h');
      WriteLn()
    end;

    begin
      Z := 0.0; NaN := Z / Z; A := 1.0; B := 2.0;
      Row('nan-a', NaN, A);
      Row('a-nan', A, NaN);
      Row('nan-nan', NaN, NaN);
      Row('a-b', A, B);
      Row('b-a', B, A);
      Row('a-a', A, A);
      S := NaN; T := 1.5;
      WriteLn('single ', S = S, S <> S, S < T, S <= T, T = T, T < 2.0)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'nan-a FalseTrueFalseFalseFalseFalse eNlmgh' + LE +
    'a-nan FalseTrueFalseFalseFalseFalse eNlmgh' + LE +
    'nan-nan FalseTrueFalseFalseFalseFalse eNlmgh' + LE +
    'a-b FalseTrueTrueTrueFalseFalse eNLMgh' + LE +
    'b-a FalseTrueFalseFalseTrueTrue eNlmGH' + LE +
    'a-a TrueFalseFalseTrueFalseTrue EnlMgH' + LE +
    'single FalseTrueFalseFalseTrueTrue' + LE, 0);
end;

procedure TE2EMathTests.TestRun_Float32_SinglePrecisionEvaluation;
const
  Src = '''
    program P;
    type
      PU32 = ^UInt32;
    function Lerp(A, B, T: Float32): Float32;
    begin
      Result := A + (B - A) * T;
    end;
    var
      A, B, T, R: Float32;
      N: Int;
    begin
      A := 0.028347477316856384;
      B := 0.8357651233673096;
      T := 0.4327670633792877;
      R := A + (B - A) * T;
      WriteLn(PU32(@R)^);
      R := Lerp(A, B, T);
      WriteLn(PU32(@R)^);
      N := 3;
      R := (A + N) * T;
      WriteLn(PU32(@R)^);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { the IEEE single-precision bit patterns: rounding once from double gives
    1052863291 for the first two }
  AssertRunsOnAll(Src, '1052863292' + LineEnding + '1052863292' + LineEnding +
    '1067958458' + LineEnding, 0);
end;

procedure TE2EMathTests.TestRun_Float32_BuiltinResultIsSinglePrecision;
const
  Src = '''
    program P;
    type
      PU32 = ^UInt32;
      PF32 = ^Float32;
    var
      UA, UC, UD: UInt32;
      A, C, D, R: Float32;
    begin
      UA := 3244033315; UC := 3250306891; UD := 1103577858;
      A := PF32(@UA)^; C := PF32(@UC)^; D := PF32(@UD)^;
      R := Sqrt(D) * A + C;
      WriteLn(PU32(@R)^);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { rounding Sqrt only when R was stored gave 3266851329 }
  AssertRunsOnAll(Src, '3266851328' + LineEnding, 0);
end;


{ ------------------------------------------------------------------ }
{ Frac / DegToRad / RadToDeg (GH #266)                                 }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_Frac_Values;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X: Float64; S: Float32; I: Int;
    begin
      X := 123.456;
      WriteLn(Round(Frac(X) * 1000.0));
      WriteLn(Round(Frac(-X) * 1000.0));
      X := 5.0;
      if Frac(X) = 0.0 then WriteLn('whole') else WriteLn('fail');
      X := 0.25;
      if Frac(X) = 0.25 then WriteLn('below-one') else WriteLn('fail');
      { the largest Float64 with a fraction: 2^52 - 0.5 }
      X := 4503599627370495.5;
      if Frac(X) = 0.5 then WriteLn('exact') else WriteLn('fail');
      S := 2.75;
      S := Frac(S);
      WriteLn(Round(S * 100.0));
      I := 7;
      if Frac(I) = 0.0 then WriteLn('int') else WriteLn('fail')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('frac values',
    '456' + LineEnding + '-456' + LineEnding + 'whole' + LineEnding +
    'below-one' + LineEnding + 'exact' + LineEnding + '75' + LineEnding +
    'int', Trim(Output));
end;

procedure TE2EMathTests.TestRun_Frac_EdgeCases;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X, Z: Float64;
    begin
      Z := 0.0;
      X := 1.0e20;
      if Frac(X) = 0.0 then WriteLn('big') else WriteLn('fail');
      X := -1.0e300;
      if Frac(X) = 0.0 then WriteLn('negbig') else WriteLn('fail');
      X := 1.0 / Z;
      if IsNaN(Frac(X)) then WriteLn('inf') else WriteLn('fail');
      X := -1.0 / Z;
      if IsNaN(Frac(X)) then WriteLn('neginf') else WriteLn('fail');
      X := Z / Z;
      if IsNaN(Frac(X)) then WriteLn('nan') else WriteLn('fail')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('frac edge cases',
    'big' + LineEnding + 'negbig' + LineEnding + 'inf' + LineEnding +
    'neginf' + LineEnding + 'nan', Trim(Output));
end;

procedure TE2EMathTests.TestRun_DegToRad_RadToDeg;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X: Float64; S: Float32;
    begin
      X := 180.0;
      WriteLn(Round(DegToRad(X) * 1000000000.0));
      X := -90.0;
      if Abs(DegToRad(X) + Pi / 2.0) < 1.0e-15 then WriteLn('neg') else WriteLn('fail');
      X := Pi;
      WriteLn(Round(RadToDeg(X) * 1000000.0));
      X := 37.5;
      if Abs(RadToDeg(DegToRad(X)) - X) < 1.0e-12 then WriteLn('roundtrip') else WriteLn('fail');
      S := 180.0;
      S := DegToRad(S);
      WriteLn(Round(S * 1000000.0))
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('deg/rad',
    '3141592654' + LineEnding + 'neg' + LineEnding + '180000000' + LineEnding +
    'roundtrip' + LineEnding + '3141593', Trim(Output));
end;

{ ------------------------------------------------------------------ }
{ Float mod (GH #266)                                                  }
{ ------------------------------------------------------------------ }

procedure TE2EMathTests.TestRun_FloatMod_Values;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P;
    const CPos = 7.5 mod 2.0; CNeg = -7.5 mod 2; CBig = 1.0e20 mod 3.0;
    var X, Y: Float64; S, T: Float32; I, J: Int;
    begin
      X := 7.5; Y := 2.0;
      WriteLn(Round((X mod Y) * 10.0));
      WriteLn(Round((-X mod Y) * 10.0));
      WriteLn(Round((X mod (-Y)) * 10.0));
      WriteLn(Round((-X mod (-Y)) * 10.0));
      X := 1.25; Y := 3.0;
      if (X mod Y) = 1.25 then WriteLn('smaller') else WriteLn('fail');
      { 10^20 is exact in Float64 and 10^20 mod 3 = 1: the naive
        X - Trunc(X / Y) * Y overflows Int64 here }
      X := 1.0e20; Y := 3.0;
      if (X mod Y) = 1.0 then WriteLn('exact') else WriteLn('fail');
      { 1e300 is exact in Float64; its exact remainder mod 7 is 1 }
      X := 1.0e300; Y := 7.0;
      WriteLn(Round((X mod Y)));
      S := 7.5; T := 2.0;
      S := (S mod T);
      WriteLn(Round(S * 10.0));
      { an integer mod stays integer arithmetic }
      I := 17; J := 5;
      WriteLn(I mod J);
      { integer beside a float: Float64 }
      Y := 5.0;
      WriteLn(Round((I mod Y) * 10.0));
      { constants fold exactly as run time computes }
      X := 7.5; Y := 2.0;
      if (CPos = (X mod Y)) and (CNeg = (-X mod Y)) and (CBig = 1.0) then
        WriteLn('const') else WriteLn('fail')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('float mod values',
    '15' + LineEnding + '-15' + LineEnding + '15' + LineEnding + '-15' + LineEnding +
    'smaller' + LineEnding + 'exact' + LineEnding + '1' + LineEnding +
    '15' + LineEnding + '2' + LineEnding + '20' + LineEnding + 'const',
    Trim(Output));
end;

procedure TE2EMathTests.TestRun_FloatMod_EdgeCases;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(
    '''
    program P; uses Math;
    var X, Z, PosInf, QNaN, D, R: Float64; K: Int;
    begin
      Z := 0.0;
      PosInf := 1.0 / Z;
      QNaN := Z / Z;
      X := 5.0;
      if IsNaN((X mod Z)) then WriteLn('zero-divisor') else WriteLn('fail');
      if IsNaN((PosInf mod X)) then WriteLn('inf-dividend') else WriteLn('fail');
      if (X mod PosInf) = 5.0 then WriteLn('inf-divisor') else WriteLn('fail');
      if IsNaN((QNaN mod X)) then WriteLn('nan-dividend') else WriteLn('fail');
      if IsNaN((X mod QNaN)) then WriteLn('nan-divisor') else WriteLn('fail');
      X := 6.0;
      R := (X mod 3.0);
      if (R = 0.0) and (1.0 / R > 0.0) then WriteLn('pos-zero') else WriteLn('fail');
      R := (-X mod 3.0);
      if (R = 0.0) and (1.0 / R < 0.0) then WriteLn('neg-zero') else WriteLn('fail');
      { D = 2^-1074, the smallest subnormal }
      D := 1.0;
      for K := 1 to 1074 do D := D / 2.0;
      if ((7.0 * D) mod (2.0 * D)) = D then WriteLn('subnormal') else WriteLn('fail');
      { 2^1074 mod 3 = 1, so 1.0 mod 3*2^-1074 = 2^-1074 }
      if (1.0 mod (3.0 * D)) = D then WriteLn('wide-exponents') else WriteLn('fail')
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('float mod edge cases',
    'zero-divisor' + LineEnding + 'inf-dividend' + LineEnding +
    'inf-divisor' + LineEnding + 'nan-dividend' + LineEnding +
    'nan-divisor' + LineEnding + 'pos-zero' + LineEnding + 'neg-zero' +
    LineEnding + 'subnormal' + LineEnding + 'wide-exponents', Trim(Output));
end;

initialization
  RegisterTest(TE2EMathTests);

end.
