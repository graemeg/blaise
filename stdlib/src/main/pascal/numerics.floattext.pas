{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Numerics.FloatText;

{ Blaise StdLib - the shortest decimal digits of a binary float.

  SysUtils.FloatToStr and DoubleToStr stop at 15 significant digits, after
  which many values read back as another number.  The digits here always read
  back as the same one: the fewest that do, and of those the nearest to the
  value.  They lie strictly between the points halfway to the neighbouring
  floats, so they hold for a reader that breaks ties in any way; PostgreSQL
  prints floats by the same rule.

  The method is that of Steele and White, and Dragon4: the value and half the
  distance to each neighbour are exact fractions with one denominator, and
  digits are taken from the value until what is left is less than that
  distance.  The whole numbers have up to 1,080 bits or so and stay on the
  stack. }

interface

{ The digits of the finite AValue without a sign, a point or zeros at the
  end; AExponent is the power of ten of the first one: 1230 gives '123' and 3,
  0.05 gives '5' and -2.  Zero gives '0' and 0. }
procedure ShortestDigits(AValue: Float64; out ADigits: string;
  out AExponent: Int);

{ The same for a Float32, which needs fewer digits to be told from its
  neighbours: at most 9, where a Float64 needs up to 17. }
procedure ShortestSingleDigits(AValue: Float32; out ADigits: string;
  out AExponent: Int);

{ AValue in its shortest digits, plain or with an exponent as
  PostgreSQL writes it: 0.1, 100000, 1e+15, 1.5e-05.  NaN, Infinity and
  -Infinity; -0 for the negative zero. }
function FloatToShortestStr(AValue: Float64): string;
function SingleToShortestStr(AValue: Float32): string;

implementation

uses
  SysUtils;

const
  { 34 are needed, for ten times 2^1076 }
  MAX_WORDS = 40;
  BILLION = 1000000000;

type
  { A whole number, the lowest word first }
  TWide = record
    Count: Int;
    Words: array[0..MAX_WORDS - 1] of UInt32;
  end;

procedure SetWide(var AWide: TWide; AValue: UInt64);
begin
  AWide.Count := 0;
  while AValue <> 0 do
  begin
    AWide.Words[AWide.Count] := UInt32(AValue and $FFFFFFFF);
    AWide.Count := AWide.Count + 1;
    AValue := AValue shr 32;
  end;
end;

procedure MultiplyWide(var AWide: TWide; AFactor: UInt32);
var
  I: Int;
  Carry: UInt64;
begin
  Carry := 0;
  for I := 0 to AWide.Count - 1 do
  begin
    Carry := Carry + UInt64(AWide.Words[I]) * UInt64(AFactor);
    AWide.Words[I] := UInt32(Carry and $FFFFFFFF);
    Carry := Carry shr 32;
  end;
  if Carry <> 0 then
  begin
    AWide.Words[AWide.Count] := UInt32(Carry);
    AWide.Count := AWide.Count + 1;
  end;
end;

procedure ShiftWide(var AWide: TWide; ABits: Int);
var
  I, Whole: Int;
begin
  if AWide.Count = 0 then
    Exit;
  Whole := ABits div 32;
  if Whole > 0 then
  begin
    for I := AWide.Count - 1 downto 0 do
      AWide.Words[I + Whole] := AWide.Words[I];
    for I := 0 to Whole - 1 do
      AWide.Words[I] := 0;
    AWide.Count := AWide.Count + Whole;
  end;
  if ABits mod 32 > 0 then
    MultiplyWide(AWide, UInt32(1) shl (ABits mod 32));
end;

procedure ScaleWide(var AWide: TWide; APowerOfTen: Int);
begin
  while APowerOfTen >= 9 do
  begin
    MultiplyWide(AWide, BILLION);
    APowerOfTen := APowerOfTen - 9;
  end;
  while APowerOfTen > 0 do
  begin
    MultiplyWide(AWide, 10);
    APowerOfTen := APowerOfTen - 1;
  end;
end;

function CompareWide(var A, B: TWide): Int;
var
  I: Int;
begin
  if A.Count <> B.Count then
  begin
    if A.Count > B.Count then
      Exit(1);
    Exit(-1);
  end;
  for I := A.Count - 1 downto 0 do
    if A.Words[I] <> B.Words[I] then
    begin
      if A.Words[I] > B.Words[I] then
        Exit(1);
      Exit(-1);
    end;
  Result := 0;
end;

{ A + B against C }
function CompareSum(var A, B, C: TWide): Int;
var
  Sum: TWide;
  I, Count: Int;
  Carry: UInt64;
begin
  Count := A.Count;
  if B.Count > Count then
    Count := B.Count;
  Carry := 0;
  for I := 0 to Count - 1 do
  begin
    if I < A.Count then
      Carry := Carry + A.Words[I];
    if I < B.Count then
      Carry := Carry + B.Words[I];
    Sum.Words[I] := UInt32(Carry and $FFFFFFFF);
    Carry := Carry shr 32;
  end;
  Sum.Count := Count;
  if Carry <> 0 then
  begin
    Sum.Words[Count] := UInt32(Carry);
    Sum.Count := Count + 1;
  end;
  Result := CompareWide(Sum, C);
end;

{ Takes B from A, which is not less }
procedure SubtractWide(var A, B: TWide);
var
  I: Int;
  Part: Int64;
begin
  Part := 0;
  for I := 0 to A.Count - 1 do
  begin
    Part := Part + Int64(A.Words[I]);
    if I < B.Count then
      Part := Part - Int64(B.Words[I]);
    if Part < 0 then
    begin
      A.Words[I] := UInt32(Part + Int64(4294967296));
      Part := -1;
    end
    else
    begin
      A.Words[I] := UInt32(Part);
      Part := 0;
    end;
  end;
  while (A.Count > 0) and (A.Words[A.Count - 1] = 0) do
    A.Count := A.Count - 1;
end;

{ The digits of AMantissa * 2^APower, which is not 0.  AIsUneven: the float
  below is half as far away as the one above. }
procedure MakeDigits(AMantissa: UInt64; APower: Int; AIsUneven: Boolean;
  out ADigits: string; out AExponent: Int);
var
  { The value is Rest / Scale; Below and Above are half the distances to its
    neighbours, over Scale too }
  Rest, Scale, Below, Above: TWide;
  Digits: array[0..19] of Byte;
  Count, Digit, Half, Extra, Top: Int;
  IsLow, IsHigh: Boolean;
begin
  Extra := 1;
  if AIsUneven then
    Extra := 2;
  SetWide(Rest, AMantissa);
  SetWide(Scale, 1);
  SetWide(Below, 1);
  SetWide(Above, 1);
  if APower >= 0 then
  begin
    ShiftWide(Rest, APower + Extra);
    ShiftWide(Scale, Extra);
    ShiftWide(Below, APower);
    ShiftWide(Above, APower);
  end
  else
  begin
    ShiftWide(Rest, Extra);
    ShiftWide(Scale, Extra - APower);
  end;
  if AIsUneven then
    ShiftWide(Above, 1);

  { The least power of ten that is not below 2^Top, the power of two at or
    below the value: at most one too low for the value itself, never too high.
    78913 / 2^18 is log10(2), near enough for these exponents }
  Top := APower - 1;
  while AMantissa <> 0 do
  begin
    Top := Top + 1;
    AMantissa := AMantissa shr 1;
  end;
  if Top > 0 then
    AExponent := Top * 78913 div 262144 + 1
  else
    AExponent := -(-Top * 78913 div 262144);
  if AExponent >= 0 then
    ScaleWide(Scale, AExponent)
  else
  begin
    ScaleWide(Rest, -AExponent);
    ScaleWide(Below, -AExponent);
    ScaleWide(Above, -AExponent);
  end;
  if CompareSum(Rest, Above, Scale) > 0 then
    AExponent := AExponent + 1
  else
  begin
    MultiplyWide(Rest, 10);
    MultiplyWide(Below, 10);
    MultiplyWide(Above, 10);
  end;
  AExponent := AExponent - 1;

  Count := 0;
  repeat
    if Count > 0 then
    begin
      MultiplyWide(Rest, 10);
      MultiplyWide(Below, 10);
      MultiplyWide(Above, 10);
    end;
    Digit := 0;
    while CompareWide(Rest, Scale) >= 0 do
    begin
      SubtractWide(Rest, Scale);
      Digit := Digit + 1;
    end;
    IsLow := CompareWide(Rest, Below) < 0;
    IsHigh := CompareSum(Rest, Above, Scale) > 0;
    if IsLow and IsHigh then
    begin
      Half := CompareSum(Rest, Rest, Scale);
      IsHigh := (Half > 0) or ((Half = 0) and (Digit mod 2 = 1));
    end;
    if IsHigh then
      Digit := Digit + 1;
    Digits[Count] := Byte(Ord('0') + Digit);
    Count := Count + 1;
  until IsLow or IsHigh;

  while (Count > 1) and (Digits[Count - 1] = Ord('0')) do
    Count := Count - 1;
  SetLength(ADigits, Count);
  Move(PByte(@Digits[0])^, PByte(PChar(ADigits))^, Count);
end;

procedure ShortestDigits(AValue: Float64; out ADigits: string;
  out AExponent: Int);
var
  Bits, Fraction: UInt64;
  Power: Int;
begin
  Move(PByte(@AValue)^, PByte(@Bits)^, 8);
  Fraction := Bits and $FFFFFFFFFFFFF;
  Power := Int((Bits shr 52) and $7FF);
  ADigits := '0';
  AExponent := 0;
  if (Power = 0) and (Fraction = 0) then
    Exit;
  if Power = 0 then
    MakeDigits(Fraction, -1074, False, ADigits, AExponent)
  else
    MakeDigits(Fraction or $10000000000000, Power - 1075,
      (Fraction = 0) and (Power > 1), ADigits, AExponent);
end;

procedure ShortestSingleDigits(AValue: Float32; out ADigits: string;
  out AExponent: Int);
var
  Bits, Fraction: UInt32;
  Power: Int;
begin
  Move(PByte(@AValue)^, PByte(@Bits)^, 4);
  Fraction := Bits and $7FFFFF;
  Power := Int((Bits shr 23) and $FF);
  ADigits := '0';
  AExponent := 0;
  if (Power = 0) and (Fraction = 0) then
    Exit;
  if Power = 0 then
    MakeDigits(UInt64(Fraction), -149, False, ADigits, AExponent)
  else
    MakeDigits(UInt64(Fraction or $800000), Power - 150,
      (Fraction = 0) and (Power > 1), ADigits, AExponent);
end;

function Zeros(ACount: Int): string;
var
  I: Int;
begin
  Result := '';
  for I := 1 to ACount do
    Result := Result + '0';
end;

{ ADigits with a point, or with an exponent for more than ALimit digits before
  the point and below 0.0001 }
function Laid(const ADigits: string; AExponent, ALimit: Int): string;
var
  Power: string;
begin
  if (AExponent < -4) or (AExponent >= ALimit) then
  begin
    Result := Copy(ADigits, 0, 1);
    if Length(ADigits) > 1 then
      Result := Result + '.' + Copy(ADigits, 1, Length(ADigits) - 1);
    Power := IntToStr(Abs(AExponent));
    if Length(Power) < 2 then
      Power := '0' + Power;
    if AExponent < 0 then
      Result := Result + 'e-' + Power
    else
      Result := Result + 'e+' + Power;
  end
  else if AExponent < 0 then
    Result := '0.' + Zeros(-AExponent - 1) + ADigits
  else if Length(ADigits) <= AExponent + 1 then
    Result := ADigits + Zeros(AExponent + 1 - Length(ADigits))
  else
    Result := Copy(ADigits, 0, AExponent + 1) + '.' +
      Copy(ADigits, AExponent + 1, Length(ADigits) - AExponent - 1);
end;

function FloatToShortestStr(AValue: Float64): string;
var
  Bits: UInt64;
  Digits: string;
  Exponent: Int;
begin
  if AValue <> AValue then
    Exit('NaN');
  Move(PByte(@AValue)^, PByte(@Bits)^, 8);
  if (Bits and $7FFFFFFFFFFFFFFF) = $7FF0000000000000 then
    Result := 'Infinity'
  else
  begin
    ShortestDigits(AValue, Digits, Exponent);
    Result := Laid(Digits, Exponent, 15);
  end;
  if (Bits shr 63) <> 0 then
    Result := '-' + Result;
end;

function SingleToShortestStr(AValue: Float32): string;
var
  Bits: UInt32;
  Digits: string;
  Exponent: Int;
begin
  if AValue <> AValue then
    Exit('NaN');
  Move(PByte(@AValue)^, PByte(@Bits)^, 4);
  if (Bits and $7FFFFFFF) = $7F800000 then
    Result := 'Infinity'
  else
  begin
    ShortestSingleDigits(AValue, Digits, Exponent);
    Result := Laid(Digits, Exponent, 6);
  end;
  if (Bits shr 31) <> 0 then
    Result := '-' + Result;
end;

end.
