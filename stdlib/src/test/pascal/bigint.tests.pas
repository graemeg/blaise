{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.BigInt: Montgomery arithmetic on fixed field elements
  and byte strings, checked against known values and against OpenSSL's BN
  on random operands, and the strict DER INTEGER-pair reader.
  Self-registers via the initialization section. }

unit BigInt.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Crypto, Security.BigInt, CipherTest.Support,
  OpenSSL.Reference, StrUtils;

type
  TBigIntTests = class(TTestCase)
  private
    procedure NeedOpenSsl;
    procedure CheckFieldOps(const ALabel, AModHex: string; APrime: Boolean;
      ARand: TTestBytes);
  published
    { Small hand-checked values modulo the prime 2^32 - 5: products,
      sums, differences, negation and an inverse. }
    procedure TestSmallPrime_KnownValues;
    { Fermat's little theorem for the P-256, P-384, Curve25519 and
      Ed25519-order primes: a^(p-1) = 1 and a * a^-1 = 1. }
    procedure TestCurvePrimes_Fermat;
    { DecodeBE rejects a value equal to or above the modulus and a string
      wider than the modulus; EncodeBE pads to the modulus width. }
    procedure TestDecodeBE_RejectsNonCanonical;
    { An even modulus, zero and one raise ECryptoError, as does a ModPow
      base that is not below the modulus. }
    procedure TestBadModulus_Raises;
    { Mul, Add, Sub, Neg, Inv and ReduceBE on random operands modulo the
      curve primes and orders and random odd moduli of 33 to 384 bits agree
      with OpenSSL's BN_mod_mul, BN_nnmod and BN_mod_inverse. }
    procedure TestFieldOps_MatchOpenSsl;
    { ModPowVartimeBE with random bases and exponents, moduli of 64 to
      4096 bits and the RSA exponent 65537, agrees with BN_mod_exp. }
    procedure TestModPow_MatchesOpenSsl;
    { DerDecodeIntegerPair: accepts minimal DER, rejects BER lengths,
      non-minimal and negative INTEGERs, trailing bytes and wrong tags. }
    procedure TestDerIntegerPair;
    { The constant-time Secret routines (ModPowSecretBE with random bases
      and exponents of up to 512 bytes, ModMulSecretBE, ModAddSecretBE,
      ModSubSecretBE, ReduceSecretBE of values up to twice the modulus'
      limbs) agree with BN_mod_exp, BN_mod_mul and BN_nnmod for moduli of
      64 to 4096 bits, and ModPowSecretBE agrees with ModPowVartimeBE. }
    procedure TestSecretOps_MatchOpenSsl;
    { Zero exponents and zero-padded exponents, a base of zero, wider
      operands raise, and Wipe zeroes the modulus. }
    procedure TestSecretOps_EdgeCases;
  end;

implementation

const
  P256_P = 'ffffffff00000001000000000000000000000000ffffffffffffffffffffffff';
  P256_N = 'ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551';
  P384_P = 'fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe'
    + 'ffffffff0000000000000000ffffffff';
  P384_N = 'ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf'
    + '581a0db248b0a77aecec196accc52973';
  C25519_P = '7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed';
  ED25519_L = '1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed';

{ ACount zero bytes. }
function Zeros(ACount: Int): string;
var
  I: Int;
begin
  SetLength(Result, ACount);
  for I := 0 to ACount - 1 do
    Result[I] := 0;
end;

procedure TBigIntTests.NeedOpenSsl;
begin
  if not OsslPkeyAvailable() then
    Ignore('OpenSSL 3 libcrypto is not available');
end;

function FromHexValue(M: TMontgomeryModulus; const AHex: string): TFieldElement;
var
  Plain: TFieldElement;
begin
  if not M.DecodeBE(UnHex(AHex), Plain) then
    raise Exception.Create('value not below the modulus: ' + AHex);
  M.ToMont(Result, Plain);
end;

function ToHexValue(M: TMontgomeryModulus; const A: TFieldElement): string;
var
  Plain: TFieldElement;
begin
  M.FromMont(Plain, A);
  Result := ToHex(M.EncodeBE(Plain));
end;

procedure TBigIntTests.TestSmallPrime_KnownValues;
var
  M: TMontgomeryModulus;
  A, B, R: TFieldElement;
begin
  M := TMontgomeryModulus.Create(UnHex('fffffffb'));
  AssertEquals('limbs', 1, M.LimbCount);
  AssertEquals('bits', 32, M.BitLength);
  A := FromHexValue(M, '00000003');
  B := FromHexValue(M, '00000005');
  M.Mul(R, A, B);
  AssertEquals('3 * 5', '0000000f', ToHexValue(M, R));
  A := FromHexValue(M, 'fffffffa');   { -1 }
  M.Mul(R, A, A);
  AssertEquals('(-1)^2', '00000001', ToHexValue(M, R));
  B := FromHexValue(M, '00000007');
  M.Add(R, A, B);
  AssertEquals('-1 + 7', '00000006', ToHexValue(M, R));
  M.Sub(R, B, A);
  AssertEquals('7 - (-1)', '00000008', ToHexValue(M, R));
  M.Sub(R, A, A);
  AssertTrue('x - x is zero', M.IsZero(R));
  M.Neg(R, B);
  AssertEquals('-7', 'fffffff4', ToHexValue(M, R));
  { 2^-1 mod p = (p + 1) / 2 }
  A := FromHexValue(M, '00000002');
  M.Inv(R, A);
  AssertEquals('2^-1', '7ffffffe', ToHexValue(M, R));
  M.Free();
end;

procedure TBigIntTests.TestCurvePrimes_Fermat;
const
  Primes: array[0..5] of string = (P256_P, P256_N, P384_P, P384_N, C25519_P, ED25519_L);
var
  I: Int;
  M: TMontgomeryModulus;
  A, R, One: TFieldElement;
  PMinus1: string;
begin
  for I := 0 to High(Primes) do
  begin
    M := TMontgomeryModulus.Create(UnHex(Primes[I]));
    A := FromHexValue(M, '0123456789abcdef0123456789abcdef');
    PMinus1 := UnHex(Primes[I]);
    { every one of these primes ends in an odd byte above 1 }
    PMinus1[Length(PMinus1) - 1] := Byte(Byte(PMinus1[Length(PMinus1) - 1]) - 1);
    M.PowVartime(R, A, PMinus1);
    M.SetOne(One);
    AssertTrue('a^(p-1) = 1 for ' + Primes[I], M.Equal(R, One));
    M.Inv(R, A);
    M.Mul(R, R, A);
    AssertTrue('a * a^-1 = 1 for ' + Primes[I], M.Equal(R, One));
    M.Free();
  end;
end;

procedure TBigIntTests.TestDecodeBE_RejectsNonCanonical;
var
  M: TMontgomeryModulus;
  R: TFieldElement;
begin
  M := TMontgomeryModulus.Create(UnHex(P256_P));
  AssertFalse('p itself', M.DecodeBE(UnHex(P256_P), R));
  AssertFalse('all ones', M.DecodeBE(UnHex(DupeString('f', 64)), R));
  AssertFalse('33 bytes', M.DecodeBE(UnHex('00' + P256_N), R));
  AssertTrue('p - 1', M.DecodeBE(UnHex(
    'ffffffff00000001000000000000000000000000fffffffffffffffffffffffe'), R));
  AssertTrue('short', M.DecodeBE(UnHex('0102'), R));
  AssertEquals('padded', DupeString('0', 60) + '0102', ToHex(M.EncodeBE(R)));
  AssertTrue('empty is zero', M.DecodeBE('', R));
  AssertTrue('zero', M.IsZero(R));
  M.Free();
end;

procedure TBigIntTests.TestBadModulus_Raises;
var
  Raised: Boolean;
  M: TMontgomeryModulus;
begin
  Raised := False;
  try
    TMontgomeryModulus.Create(UnHex('0100'));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('even', Raised);
  Raised := False;
  try
    TMontgomeryModulus.Create(UnHex('0000'));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('zero', Raised);
  Raised := False;
  try
    TMontgomeryModulus.Create(UnHex('0001'));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('one', Raised);
  M := TMontgomeryModulus.Create(UnHex('fffffffb'));
  Raised := False;
  try
    M.ModPowVartimeBE(UnHex('fffffffb'), UnHex('03'));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('base = modulus', Raised);
  M.Free();
end;

{ A random value below the big-endian AMod, as Length(AMod) bytes. }
function RandomBelow(ARand: TTestBytes; const AMod: string): string;
begin
  repeat
    Result := ARand.Bytes(Length(AMod));
    { keep the top byte below the modulus' so most draws succeed }
    if Byte(AMod[0]) > 0 then
      Result[0] := Byte(Int(Byte(Result[0])) mod (Int(Byte(AMod[0])) + 1));
  until CompareBytesVartime(Result, AMod) < 0;
end;

{ A + B, big-endian, one byte wider than the wider operand. }
function AddBytes(const A, B: string): string;
var
  I, N, Carry, S: Int;
  X, Y: string;
begin
  N := Length(A);
  if Length(B) > N then
    N := Length(B);
  X := Zeros(N + 1 - Length(A)) + A;
  Y := Zeros(N + 1 - Length(B)) + B;
  SetLength(Result, N + 1);
  Carry := 0;
  for I := N downto 0 do
  begin
    S := Byte(X[I]) + Byte(Y[I]) + Carry;
    Result[I] := Byte(S and $FF);
    Carry := S shr 8;
  end;
end;

{ A - B, big-endian, A >= B, Length(A) bytes. }
function SubBytes(const A, B: string): string;
var
  I, Borrow, S: Int;
  Y: string;
begin
  Y := Zeros(Length(A) - Length(B)) + B;
  SetLength(Result, Length(A));
  Borrow := 0;
  for I := Length(A) - 1 downto 0 do
  begin
    S := Byte(A[I]) - Byte(Y[I]) - Borrow;
    if S < 0 then
    begin
      S := S + 256;
      Borrow := 1;
    end
    else
      Borrow := 0;
    Result[I] := Byte(S);
  end;
end;

procedure TBigIntTests.CheckFieldOps(const ALabel, AModHex: string; APrime: Boolean;
  ARand: TTestBytes);
var
  M: TMontgomeryModulus;
  Md, A, B, W: string;
  PA, PB, XA, XB, R: TFieldElement;
  K: Int;
begin
  M := TMontgomeryModulus.Create(UnHex(AModHex));
  Md := StripLeadingZeros(UnHex(AModHex));
  for K := 0 to 24 do
  begin
    A := RandomBelow(ARand, Md);
    B := RandomBelow(ARand, Md);
    if K = 0 then
      A := Zeros(Length(Md));
    if K = 1 then
      B := SubBytes(Md, UnHex('01'));
    AssertTrue(ALabel + ' decode a', M.DecodeBE(A, PA));
    AssertTrue(ALabel + ' decode b', M.DecodeBE(B, PB));
    AssertEquals(ALabel + ' round trip', ToHex(A), ToHex(M.EncodeBE(PA)));
    M.ToMont(XA, PA);
    M.ToMont(XB, PB);
    M.Mul(R, XA, XB);
    AssertEquals(ALabel + ' mul', ToHex(OsslModMul(A, B, Md)), ToHexValue(M, R));
    M.Sqr(R, XB);
    AssertEquals(ALabel + ' sqr', ToHex(OsslModMul(B, B, Md)), ToHexValue(M, R));
    M.Add(R, XA, XB);
    AssertEquals(ALabel + ' add', ToHex(OsslMod(AddBytes(A, B), Md)), ToHexValue(M, R));
    M.Sub(R, XA, XB);
    AssertEquals(ALabel + ' sub', ToHex(OsslMod(AddBytes(A, SubBytes(Md, B)), Md)),
      ToHexValue(M, R));
    M.Neg(R, XB);
    AssertEquals(ALabel + ' neg', ToHex(OsslMod(SubBytes(Md, B), Md)), ToHexValue(M, R));
    if APrime and (K > 0) then
    begin
      M.Inv(R, XA);
      AssertEquals(ALabel + ' inv', ToHex(OsslModInverse(A, Md)), ToHexValue(M, R));
    end;
    W := ARand.Bytes(1 + ARand.Below(8 * M.LimbCount));
    M.ReduceBE(W, R);
    AssertEquals(ALabel + ' reduce', ToHex(OsslMod(W, Md)), ToHex(M.EncodeBE(R)));
  end;
  M.Free();
end;

{ A random odd modulus of ABits bits, top bit set, as hex. }
function RandomOddModulus(ARand: TTestBytes; ABits: Int): string;
var
  S: string;
  Len, TopBits: Int;
begin
  Len := (ABits + 7) div 8;
  S := ARand.Bytes(Len);
  TopBits := ABits - 8 * (Len - 1);
  S[0] := Byte((Byte(S[0]) and ((1 shl TopBits) - 1)) or (1 shl (TopBits - 1)));
  S[Len - 1] := Byte(Byte(S[Len - 1]) or 1);
  Result := ToHex(S);
end;

procedure TBigIntTests.TestFieldOps_MatchOpenSsl;
const
  Bits: array[0..7] of Int = (33, 63, 64, 65, 200, 255, 257, 384);
var
  Rand: TTestBytes;
  I: Int;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(20261214);
  CheckFieldOps('P-256 p', P256_P, True, Rand);
  CheckFieldOps('P-256 n', P256_N, True, Rand);
  CheckFieldOps('P-384 p', P384_P, True, Rand);
  CheckFieldOps('P-384 n', P384_N, True, Rand);
  CheckFieldOps('2^255-19', C25519_P, True, Rand);
  CheckFieldOps('Ed25519 L', ED25519_L, True, Rand);
  for I := 0 to High(Bits) do
    CheckFieldOps(IntToStr(Bits[I]) + '-bit', RandomOddModulus(Rand, Bits[I]), False, Rand);
  Rand.Free();
end;

procedure TBigIntTests.TestModPow_MatchesOpenSsl;
const
  Bits: array[0..7] of Int = (64, 255, 384, 1024, 2047, 2048, 3072, 4096);
var
  Rand: TTestBytes;
  I, K: Int;
  M: TMontgomeryModulus;
  Md, Base, Exp: string;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(77);
  for I := 0 to High(Bits) do
  begin
    Md := UnHex(RandomOddModulus(Rand, Bits[I]));
    M := TMontgomeryModulus.Create(Md);
    AssertEquals('bits', Bits[I], M.BitLength);
    for K := 0 to 3 do
    begin
      Base := RandomBelow(Rand, Md);
      if K = 0 then
        Exp := UnHex('010001')
      else if K = 1 then
        Exp := UnHex('03')
      else
        Exp := Rand.Bytes(1 + Rand.Below(16));
      AssertEquals(IntToStr(Bits[I]) + '-bit modpow ' + IntToStr(K),
        ToHex(OsslModExp(Base, Exp, Md)), ToHex(M.ModPowVartimeBE(Base, Exp)));
    end;
    { exponent zero gives 1 }
    AssertEquals('x^0', ToHex(OsslModExp(Base, UnHex('00'), Md)),
      ToHex(M.ModPowVartimeBE(Base, '')));
    M.Free();
  end;
  Rand.Free();
end;

procedure TBigIntTests.TestDerIntegerPair;
var
  A, B: string;
begin
  AssertTrue('minimal', DerDecodeIntegerPair(UnHex('3007020101020200ff'), A, B));
  AssertEquals('a', '01', ToHex(A));
  AssertEquals('b', 'ff', ToHex(B));
  AssertTrue('zero', DerDecodeIntegerPair(UnHex('3006020100020101'), A, B));
  AssertEquals('zero magnitude', '', ToHex(A));
  { a 128-byte INTEGER and a 134-byte body need the long form 81 xx }
  AssertTrue('long form', DerDecodeIntegerPair(UnHex('308186' + '02818001'
    + DupeString('0', 254) + '020101'), A, B));
  AssertEquals('long a length', 128, Length(A));
  AssertFalse('long form for a short length', DerDecodeIntegerPair(UnHex('3081060201010201'
    + '01'), A, B));
  AssertFalse('non-minimal length', DerDecodeIntegerPair(UnHex('308107020101020200'
    + 'ff'), A, B));
  AssertFalse('indefinite length', DerDecodeIntegerPair(UnHex('3080020101020101'
    + '0000'), A, B));
  AssertFalse('leading zero', DerDecodeIntegerPair(UnHex('300802020001020200'
    + 'ff'), A, B));
  AssertFalse('negative', DerDecodeIntegerPair(UnHex('300602010102018f'), A, B));
  AssertFalse('empty integer', DerDecodeIntegerPair(UnHex('30060200020200'
    + 'ff'), A, B));
  AssertFalse('trailing byte', DerDecodeIntegerPair(UnHex('3006020101020101'
    + '00'), A, B));
  AssertFalse('trailing inside', DerDecodeIntegerPair(UnHex('3007020101020101'
    + '00'), A, B));
  AssertFalse('three integers', DerDecodeIntegerPair(UnHex('3009020101020101'
    + '020101'), A, B));
  AssertFalse('wrong tag', DerDecodeIntegerPair(UnHex('3106020101020101'), A, B));
  AssertFalse('integer tag', DerDecodeIntegerPair(UnHex('3006030101020101'), A, B));
  AssertFalse('short', DerDecodeIntegerPair(UnHex('3006020101'), A, B));
  AssertFalse('empty', DerDecodeIntegerPair('', A, B));
end;

procedure TBigIntTests.TestSecretOps_MatchOpenSsl;
const
  Bits: array[0..7] of Int = (64, 255, 384, 512, 1024, 2047, 2048, 4096);
var
  Rand: TTestBytes;
  I, K: Int;
  M: TMontgomeryModulus;
  Md, A, B, Exp, Wide: string;
  L: string;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(8017);
  for I := 0 to High(Bits) do
  begin
    Md := UnHex(RandomOddModulus(Rand, Bits[I]));
    M := TMontgomeryModulus.Create(Md);
    L := IntToStr(Bits[I]) + '-bit ';
    for K := 0 to 3 do
    begin
      A := RandomBelow(Rand, Md);
      B := RandomBelow(Rand, Md);
      if K = 0 then
        Exp := UnHex('010001')
      else if K = 1 then
        Exp := Rand.Bytes(Length(Md))
      else
        Exp := Rand.Bytes(1 + Rand.Below(64));
      AssertEquals(L + 'ModPowSecretBE ' + IntToStr(K), ToHex(OsslModExp(A, Exp, Md)),
        ToHex(M.ModPowSecretBE(A, Exp)));
      AssertEquals(L + 'secret = vartime ' + IntToStr(K), ToHex(M.ModPowVartimeBE(A, Exp)),
        ToHex(M.ModPowSecretBE(A, Exp)));
      AssertEquals(L + 'ModMulSecretBE', ToHex(OsslModMul(A, B, Md)), ToHex(M.ModMulSecretBE(A, B)));
      AssertEquals(L + 'ModAddSecretBE', ToHex(OsslMod(AddBytes(A, B), Md)),
        ToHex(M.ModAddSecretBE(A, B)));
      AssertEquals(L + 'ModSubSecretBE', ToHex(OsslMod(AddBytes(A, SubBytes(Md, B)), Md)),
        ToHex(M.ModSubSecretBE(A, B)));
      Wide := Rand.Bytes(8 * M.LimbCount - Rand.Below(4));
      AssertEquals(L + 'ReduceSecretBE', ToHex(OsslMod(Wide, Md)), ToHex(M.ReduceSecretBE(Wide)));
    end;
    M.Free();
  end;
  Rand.Free();
end;

procedure TBigIntTests.TestSecretOps_EdgeCases;
var
  M: TMontgomeryModulus;
  Md: string;
  Raised: Boolean;
begin
  { the prime 2^127 - 1 }
  Md := UnHex('7fffffffffffffffffffffffffffffff');
  M := TMontgomeryModulus.Create(Md);
  AssertEquals('x^0 = 1', '00000000000000000000000000000001', ToHex(M.ModPowSecretBE(UnHex('05'), '')));
  AssertEquals('x^000000 = 1', '00000000000000000000000000000001',
    ToHex(M.ModPowSecretBE(UnHex('05'), UnHex('000000'))));
  AssertEquals('5^3, padded exponent', '0000000000000000000000000000007d',
    ToHex(M.ModPowSecretBE(UnHex('05'), UnHex('00000003'))));
  AssertEquals('0^3', '00000000000000000000000000000000', ToHex(M.ModPowSecretBE('', UnHex('03'))));
  AssertEquals('5 - 7', '7ffffffffffffffffffffffffffffffd',
    ToHex(M.ModSubSecretBE(UnHex('05'), UnHex('07'))));
  AssertEquals('(m-1) + 2', '00000000000000000000000000000001',
    ToHex(M.ModAddSecretBE(UnHex('7ffffffffffffffffffffffffffffffe'), UnHex('02'))));
  AssertEquals('2^128 mod m', '00000000000000000000000000000002',
    ToHex(M.ReduceSecretBE(UnHex('0100000000000000000000000000000000'))));
  Raised := False;
  try
    M.ModMulSecretBE(UnHex('01' + DupeString('00', 16)), UnHex('01'));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('wider operand raises', Raised);
  Raised := False;
  try
    M.ReduceSecretBE(UnHex(DupeString('11', 33)));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('too wide to reduce raises', Raised);
  M.Wipe();
  M.Free();
end;

initialization
  RegisterTest(TBigIntTests);
end.
