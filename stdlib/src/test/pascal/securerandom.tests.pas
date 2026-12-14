{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Random, the operating system's CSPRNG.  Output cannot
  be checked against a vector, so these check its shape: every length is
  filled (around the 256-byte getentropy limit too), two draws differ, and
  a large draw is roughly uniform.  The statistical bounds are set so far
  out (six standard deviations or more) that a working generator fails
  them less than once in a billion runs.  Self-registers via the
  initialization section. }

unit SecureRandom.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Crypto, Security.Random;

type
  TSecureRandomTests = class(TTestCase)
  published
    procedure TestRandomBytes_Lengths;
    procedure TestRandomBytes_TwoDrawsDiffer;
    procedure TestRandomBytes_ByteDistribution;
    procedure TestRandomBytes_BitBalance;
    procedure TestFillRandomBytes_FillsWholeBuffer;
    procedure TestRandomBytes_NegativeCountRaises;
  end;

implementation

{ The number of zero bytes in S. }
function ZeroCount(const S: string): Int;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to Length(S) - 1 do
    if Byte(S[I]) = 0 then
      Result := Result + 1;
end;

procedure TSecureRandomTests.TestRandomBytes_Lengths;
const
  Lengths: array[0..5] of Int = (0, 1, 255, 256, 257, 4096);
var
  I, N: Int;
  S: string;
begin
  for I := 0 to High(Lengths) do
  begin
    N := Lengths[I];
    S := RandomBytes(N);
    AssertEquals(Format('length %d', [N]), N, Length(S));
    { a filled buffer of 255 bytes or more has about one zero byte in 256;
      more than half zeros means bytes were left unwritten }
    if N >= 255 then
      AssertTrue(Format('length %d filled', [N]), ZeroCount(S) < N div 2);
  end;
end;

procedure TSecureRandomTests.TestRandomBytes_TwoDrawsDiffer;
begin
  { equal 32-byte draws have probability 2^-256 }
  AssertFalse('two draws', RandomBytes(32) = RandomBytes(32));
  AssertFalse('one byte past a getentropy chunk',
    Copy(RandomBytes(257), 256, 1) + Copy(RandomBytes(257), 256, 1) +
    Copy(RandomBytes(257), 256, 1) + Copy(RandomBytes(257), 256, 1) =
    Chr(0) + Chr(0) + Chr(0) + Chr(0));
end;

procedure TSecureRandomTests.TestRandomBytes_ByteDistribution;
const
  N = 262144;
var
  Counts: array[0..255] of Int;
  S: string;
  I: Int;
  Expected, Chi2, D: Float64;
begin
  FillByte(Counts, SizeOf(Counts), 0);
  S := RandomBytes(N);
  for I := 0 to N - 1 do
    Counts[Byte(S[I])] := Counts[Byte(S[I])] + 1;
  { each value is expected 1024 times, standard deviation about 32 }
  Expected := N / 256;
  Chi2 := 0;
  for I := 0 to 255 do
  begin
    AssertTrue(Format('value %d seen %d times', [I, Counts[I]]),
      (Counts[I] > 768) and (Counts[I] < 1280));
    D := Counts[I] - Expected;
    Chi2 := Chi2 + D * D / Expected;
  end;
  { chi-square with 255 degrees of freedom: mean 255, deviation about 22.6 }
  AssertTrue(Format('chi-square %.1f', [Chi2]), (Chi2 > 110) and (Chi2 < 420));
end;

procedure TSecureRandomTests.TestRandomBytes_BitBalance;
const
  N = 65536;
var
  S: string;
  I, B, Ones: Int;
begin
  S := RandomBytes(N);
  Ones := 0;
  for I := 0 to N - 1 do
  begin
    B := Byte(S[I]);
    while B <> 0 do
    begin
      Ones := Ones + (B and 1);
      B := B shr 1;
    end;
  end;
  { 524288 bits: mean 262144 ones, standard deviation 362 }
  AssertTrue(Format('%d one bits of %d', [Ones, N * 8]),
    (Ones > 262144 - 2900) and (Ones < 262144 + 2900));
end;

procedure TSecureRandomTests.TestFillRandomBytes_FillsWholeBuffer;
var
  Buf: array[0..1023] of Byte;
  I, Zeros, Run, LongestRun: Int;
begin
  FillByte(Buf, SizeOf(Buf), 0);
  FillRandomBytes(@Buf[0], 1000);
  Zeros := 0;
  Run := 0;
  LongestRun := 0;
  for I := 0 to 999 do
    if Buf[I] = 0 then
    begin
      Zeros := Zeros + 1;
      Run := Run + 1;
      if Run > LongestRun then
        LongestRun := Run;
    end
    else
      Run := 0;
  { no 8 zero bytes in a row (probability about 2^-55 anywhere) }
  AssertTrue(Format('longest zero run %d', [LongestRun]), LongestRun < 8);
  AssertTrue(Format('%d zero bytes', [Zeros]), Zeros < 30);
  for I := 1000 to 1023 do
    AssertEquals(Format('byte %d untouched', [I]), 0, Int(Buf[I]));
  FillRandomBytes(@Buf[0], 0);
end;

procedure TSecureRandomTests.TestRandomBytes_NegativeCountRaises;
var
  Raised: Boolean;
begin
  Raised := False;
  try
    RandomBytes(-1);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('negative count', Raised);
end;

initialization
  RegisterTest(TSecureRandomTests);

end.
