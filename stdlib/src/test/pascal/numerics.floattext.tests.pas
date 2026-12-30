{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Numerics.FloatText.Tests;

{ The expected texts are those of PostgreSQL 17.12, which prints floats by the
  same rule. }

interface

uses
  blaise.testing, Numerics.FloatText;

type
  TFloatTextTests = class(TTestCase)
  private
    procedure Each(const ATexts: string; AIsSingle: Boolean);
  published
    procedure TestDoubles;
    procedure TestSingles;
    procedure TestDigits;
    procedure TestSpecialValues;
  end;

implementation

uses
  SysUtils, Classes;

const
  { The bits in hexadecimal and the text }
  DOUBLES = '''
    3ff0000000000000 1
    3fb999999999999a 0.1
    0000000000000001 5e-324
    44b52d02c7e14af6 9.999999999999999e+22
    42d6bcc41e900000 100000000000000
    430c6bf526340000 1e+15
    3f1a36e2eb1c432d 0.0001
    3ee4f8b588e368f1 1e-05
    4340000000000000 9.007199254740992e+15
    0010000000000000 2.2250738585072014e-308
    436b87acf182a828 6.1992009817473344e+16
    437295bbda54da86 8.369893816334141e+16
    7fe0000000000000 8.98846567431158e+307
    4630000000000000 1.2676506002282294e+30
    7dce5b1417912f92 9.926292280406039e+297
    fcbc258457f9f959 -7.022002546192263e+292
    4511bc18ba997b95 5.36e+24
    4088bb40980b2420 791.40654
    0d4b60cf1af208a6 1.2530193965266724e-244
    3289efc79bef1031 3.078538973521889e-65
    0000000000000af5 1.386e-320
    42c7d3487fe3cb8a 52392443758487.08
    9f0930483952b2a7 -3.583243877945259e-159
    7e6a16e3147cb723 8.735943530915932e+300
    f5a7eec09df48c7b -5.7495871031927795e+258
    0000002314dc738d 7.4442771619e-313
    4282a797ae01a8ee 2563876700213.116
    ca770c2b579b7929 -5.389441937852461e+50
    ff81e47f3ff6d56a -1.5705734513426875e+306
    0000000000b50fac 5.862597e-317
    45533b6106881c95 9.3e+25
    25625df150d20aa3 1.3248576615083413e-128
    75285520aad3a2ff 2.283460953876296e+256
    5e1504a6732feb4b 1.640335639293338e+145
    ''';
  SINGLES = '''
    4064902e 3.5713
    40e3851f 7.11
    441b52d1 621.294
    21e6ee5c 1.5648499e-18
    3d15d4e9 0.03658
    3edbdc8c 0.429417
    98eeefe6 -6.1763794e-24
    d1a593a6 -8.889334e+10
    29c22efa 8.62348e-14
    4c9cfd71 8.2307976e+07
    3be9b38d 0.007132
    4614c79c 9521.902
    429add1e 77.43187
    439e199a 316.2
    60f6c346 1.4224906e+20
    3953cff6 0.000202
    4564619a 3654.1
    42b41567 90.0418
    504457b8 1.3176332e+10
    45de88f5 7121.1196
    ''';

function BitsOf(const AText: string): UInt64;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to Length(AText) - 1 do
    if AText[I] >= Ord('a') then
      Result := Result * 16 + UInt64(AText[I] - Ord('a') + 10)
    else
      Result := Result * 16 + UInt64(AText[I] - Ord('0'));
end;

function DoubleOf(ABits: UInt64): Float64;
begin
  Move(PByte(@ABits)^, PByte(@Result)^, 8);
end;

function SingleOf(ABits: UInt64): Float32;
var
  Low: UInt32;
begin
  Low := UInt32(ABits);
  Move(PByte(@Low)^, PByte(@Result)^, 4);
end;

procedure TFloatTextTests.Each(const ATexts: string; AIsSingle: Boolean);
var
  Lines: TStringList;
  I, At, Count: Int;
  Text, Expected: string;
  Bits: UInt64;
begin
  Lines := TStringList.Create();
  Lines.Text := ATexts;
  Count := 0;
  for I := 0 to Lines.Count - 1 do
  begin
    Text := Trim(Lines[I]);
    if Text = '' then
      Continue;
    At := Pos(' ', Text);
    Bits := BitsOf(Copy(Text, 0, At));
    Expected := Copy(Text, At + 1, Length(Text) - At - 1);
    if AIsSingle then
      AssertEquals(Text, Expected, SingleToShortestStr(SingleOf(Bits)))
    else
      AssertEquals(Text, Expected, FloatToShortestStr(DoubleOf(Bits)));
    Count := Count + 1;
  end;
  AssertTrue('enough lines', Count >= 20);
end;

procedure TFloatTextTests.TestDoubles;
begin
  Self.Each(DOUBLES, False);
end;

procedure TFloatTextTests.TestSingles;
begin
  Self.Each(SINGLES, True);
end;

procedure TFloatTextTests.TestDigits;
var
  Digits: string;
  Exponent: Int;
begin
  ShortestDigits(1230.0, Digits, Exponent);
  AssertEquals('1230', '123', Digits);
  AssertEquals('1230, exponent', 3, Exponent);
  ShortestDigits(-0.05, Digits, Exponent);
  AssertEquals('-0.05', '5', Digits);
  AssertEquals('-0.05, exponent', -2, Exponent);
  ShortestDigits(0.0, Digits, Exponent);
  AssertEquals('0', '0', Digits);
  AssertEquals('0, exponent', 0, Exponent);
end;

procedure TFloatTextTests.TestSpecialValues;
begin
  AssertEquals('NaN', 'NaN', FloatToShortestStr(DoubleOf($7FF8000000000000)));
  AssertEquals('Infinity', 'Infinity',
    FloatToShortestStr(DoubleOf($7FF0000000000000)));
  AssertEquals('-Infinity', '-Infinity',
    SingleToShortestStr(SingleOf($FF800000)));
  AssertEquals('-0', '-0', FloatToShortestStr(DoubleOf(UInt64(1) shl 63)));
  AssertEquals('0', '0', SingleToShortestStr(0.0));
end;

initialization
  RegisterTest(TFloatTextTests);

end.
