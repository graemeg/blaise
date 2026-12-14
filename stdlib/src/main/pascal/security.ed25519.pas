{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Blaise stdlib - Ed25519 signature verification (RFC 8032 section 5.1.7).

  Ed25519Verify checks the cofactorless equation [S]B = R + [k]A that RFC
  8032 5.1.7 permits, as OpenSSL, BoringSSL, Go and libsodium do: it
  computes [S]B - [k]A and compares its encoding with R byte for byte.  It
  rejects:

  * S >= L (non-canonical S; RFC 8032 5.1.7 step 1), which closes the
    s + L malleability;
  * a public key A whose encoding is not canonical (y >= p) or is not a
    point (RFC 8032 5.1.3), including the x = 0, sign 1 encoding;
  * an R that is not the canonical encoding of the computed point, which
    covers an R that is not a point or not canonical.

  Verification only: no key generation and no signing.  The Edwards point
  arithmetic is the extended-coordinate addition and doubling of RFC 8032
  5.1.4 over the field GF(2^255 - 19) of Security.BigInt, and the double
  scalar multiplication is variable time, which is fine for public values. }

unit Security.Ed25519;

interface

uses
  SysUtils, Security.Crypto, Security.BigInt;

const
  ED25519_PUBLIC_KEY_SIZE = 32;
  ED25519_SIGNATURE_SIZE = 64;

{ True when ASignature (64 bytes, R || S) is a valid Ed25519 signature of
  AMessage under the 32-byte public key APublicKey.  False for anything
  else, including wrong lengths. }
function Ed25519Verify(const APublicKey, AMessage, ASignature: string): Boolean;

implementation

type
  { A point in extended coordinates: x = X/Z, y = Y/Z, x * y = T/Z. }
  TEdPoint = record
    X, Y, Z, T: TFieldElement;
  end;

var
  GField: TMontgomeryModulus;    { p = 2^255 - 19 }
  GOrder: TMontgomeryModulus;    { L = 2^252 + 27742317777372353535851937790883648493 }
  GD: TFieldElement;             { d = -121665 / 121666 }
  GD2: TFieldElement;            { 2 * d }
  GSqrtM1: TFieldElement;        { 2^((p - 1) / 4), a square root of -1 }
  GSqrtExp: string;              { (p - 5) / 8, big-endian }
  GBase: TEdPoint;

function Reverse(const S: string): string;
var
  I: Int;
begin
  SetLength(Result, Length(S));
  for I := 0 to Length(S) - 1 do
    Result[I] := Byte(S[Length(S) - 1 - I]);
end;

function SmallElement(AValue: Int): TFieldElement;
var
  Plain: TFieldElement;
  J: Int;
begin
  for J := 0 to FIELD_MAX_LIMBS - 1 do
    Plain[J] := 0;
  Plain[0] := UInt32(AValue);
  GField.ToMont(Result, Plain);
end;

{ RFC 8032 5.1.3: the point the 32 bytes AEnc encode; False when they do
  not encode one canonically. }
function DecodePoint(const AEnc: string; out P: TEdPoint): Boolean;
var
  YBytes: string;
  Sign: Int;
  YPlain, XPlain, Y, Y2, U, V, V3, V7, X, VX2, NegU, One: TFieldElement;
begin
  Result := False;
  if Length(AEnc) <> 32 then
    Exit;
  YBytes := Copy(AEnc, 0, 32);
  Sign := (Byte(YBytes[31]) shr 7) and 1;
  YBytes[31] := Byte(Byte(YBytes[31]) and $7F);
  if not GField.DecodeBE(Reverse(YBytes), YPlain) then
    Exit;
  GField.ToMont(Y, YPlain);
  GField.SetOne(One);
  GField.Sqr(Y2, Y);
  GField.Sub(U, Y2, One);
  GField.Mul(V, GD, Y2);
  GField.Add(V, V, One);
  { x = u v^3 (u v^7)^((p - 5) / 8) }
  GField.Sqr(V3, V);
  GField.Mul(V3, V3, V);
  GField.Sqr(V7, V3);
  GField.Mul(V7, V7, V);
  GField.Mul(X, U, V7);
  GField.PowVartime(X, X, GSqrtExp);
  GField.Mul(X, X, V3);
  GField.Mul(X, X, U);
  GField.Sqr(VX2, X);
  GField.Mul(VX2, VX2, V);
  GField.Neg(NegU, U);
  if not GField.Equal(VX2, U) then
  begin
    if not GField.Equal(VX2, NegU) then
      Exit;
    GField.Mul(X, X, GSqrtM1);
  end;
  GField.FromMont(XPlain, X);
  if GField.IsZero(XPlain) and (Sign = 1) then
    Exit;
  if Int(XPlain[0] and 1) <> Sign then
    GField.Neg(X, X);
  P.X := X;
  P.Y := Y;
  GField.SetOne(P.Z);
  GField.Mul(P.T, X, Y);
  Result := True;
end;

function EncodePoint(const P: TEdPoint): string;
var
  ZInv, X, Y, XPlain, YPlain: TFieldElement;
begin
  GField.Inv(ZInv, P.Z);
  GField.Mul(X, P.X, ZInv);
  GField.Mul(Y, P.Y, ZInv);
  GField.FromMont(XPlain, X);
  GField.FromMont(YPlain, Y);
  Result := Reverse(GField.EncodeBE(YPlain));
  Result[31] := Byte(Byte(Result[31]) or ((XPlain[0] and 1) shl 7));
end;

{ RFC 8032 5.1.4 addition (a = -1), complete for Edwards25519. }
procedure PointAdd(var R: TEdPoint; const P, Q: TEdPoint);
var
  A, B, C, D, E, F, G, H, T1, T2: TFieldElement;
begin
  GField.Sub(T1, P.Y, P.X);
  GField.Sub(T2, Q.Y, Q.X);
  GField.Mul(A, T1, T2);
  GField.Add(T1, P.Y, P.X);
  GField.Add(T2, Q.Y, Q.X);
  GField.Mul(B, T1, T2);
  GField.Mul(C, P.T, GD2);
  GField.Mul(C, C, Q.T);
  GField.Mul(D, P.Z, Q.Z);
  GField.Add(D, D, D);
  GField.Sub(E, B, A);
  GField.Sub(F, D, C);
  GField.Add(G, D, C);
  GField.Add(H, B, A);
  GField.Mul(R.X, E, F);
  GField.Mul(R.Y, G, H);
  GField.Mul(R.T, E, H);
  GField.Mul(R.Z, F, G);
end;

{ RFC 8032 5.1.4 doubling. }
procedure PointDouble(var R: TEdPoint; const P: TEdPoint);
var
  A, B, C, E, F, G, H, T1: TFieldElement;
begin
  GField.Sqr(A, P.X);
  GField.Sqr(B, P.Y);
  GField.Sqr(C, P.Z);
  GField.Add(C, C, C);
  GField.Add(H, A, B);
  GField.Add(T1, P.X, P.Y);
  GField.Sqr(T1, T1);
  GField.Sub(E, H, T1);
  GField.Sub(G, A, B);
  GField.Add(F, C, G);
  GField.Mul(R.X, E, F);
  GField.Mul(R.Y, G, H);
  GField.Mul(R.T, E, H);
  GField.Mul(R.Z, F, G);
end;

function ScalarBit(const AScalar: TFieldElement; ABit: Int): Int;
begin
  Result := Int((AScalar[ABit div 32] shr (ABit mod 32)) and 1);
end;

{ [A1]P1 + [A2]P2 by Shamir's trick; variable time in the scalars, which
  are public here.  The scalars are plain values below 2^256. }
procedure DoubleScalarMulVartime(var R: TEdPoint; const A1: TFieldElement;
  const P1: TEdPoint; const A2: TFieldElement; const P2: TEdPoint);
var
  Both, Acc: TEdPoint;
  I, Sel: Int;
  Started: Boolean;
begin
  PointAdd(Both, P1, P2);
  { the neutral element (0, 1, 1, 0) }
  Acc.X := SmallElement(0);
  Acc.Y := SmallElement(1);
  Acc.Z := SmallElement(1);
  Acc.T := SmallElement(0);
  Started := False;
  for I := 255 downto 0 do
  begin
    if Started then
      PointDouble(Acc, Acc);
    Sel := ScalarBit(A1, I) + 2 * ScalarBit(A2, I);
    if Sel = 1 then
      PointAdd(Acc, Acc, P1)
    else if Sel = 2 then
      PointAdd(Acc, Acc, P2)
    else if Sel = 3 then
      PointAdd(Acc, Acc, Both);
    if Sel <> 0 then
      Started := True;
  end;
  R := Acc;
end;

function Ed25519Verify(const APublicKey, AMessage, ASignature: string): Boolean;
var
  A, NegA, RCheck: TEdPoint;
  S, K: TFieldElement;
  D: TSha512Digest;
  H: string;
begin
  Result := False;
  if (Length(APublicKey) <> ED25519_PUBLIC_KEY_SIZE) or
     (Length(ASignature) <> ED25519_SIGNATURE_SIZE) then
    Exit;
  { S, little-endian, must be below L }
  if not GOrder.DecodeBE(Reverse(Copy(ASignature, 32, 32)), S) then
    Exit;
  if not DecodePoint(APublicKey, A) then
    Exit;
  { k = SHA-512(R || A || M) mod L }
  D := TSha512Digest.Create();
  try
    D.Update(Copy(ASignature, 0, 32));
    D.Update(APublicKey);
    D.Update(AMessage);
    H := D.Finish();
  finally
    D.Free();
  end;
  GOrder.ReduceBE(Reverse(H), K);
  { [S]B - [k]A must encode to R }
  GField.Neg(NegA.X, A.X);
  NegA.Y := A.Y;
  NegA.Z := A.Z;
  GField.Neg(NegA.T, A.T);
  DoubleScalarMulVartime(RCheck, S, GBase, K, NegA);
  Result := ConstantTimeEqual(EncodePoint(RCheck), Copy(ASignature, 0, 32));
end;

function UnHexBytes(const AHex: string): string;
var
  I: Int;

  function Nibble(C: Int): Int;
  begin
    if C <= Ord('9') then
      Result := C - Ord('0')
    else
      Result := C - Ord('a') + 10;
  end;

begin
  SetLength(Result, Length(AHex) div 2);
  for I := 0 to Length(AHex) div 2 - 1 do
    Result[I] := Byte(Nibble(Byte(AHex[2 * I])) * 16 + Nibble(Byte(AHex[2 * I + 1])));
end;

procedure InitCurve;
var
  T: TFieldElement;
begin
  GField := TMontgomeryModulus.Create(UnHexBytes(
    '7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed'));
  GOrder := TMontgomeryModulus.Create(UnHexBytes(
    '1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed'));
  { d = -121665 / 121666 }
  GField.Inv(T, SmallElement(121666));
  GField.Mul(GD, SmallElement(121665), T);
  GField.Neg(GD, GD);
  GField.Add(GD2, GD, GD);
  { sqrt(-1) = 2^((p - 1) / 4); (p - 1) / 4 = 2^253 - 5 }
  GField.PowVartime(GSqrtM1, SmallElement(2), UnHexBytes(
    '1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb'));
  { (p - 5) / 8 = 2^252 - 3 }
  GSqrtExp := UnHexBytes('0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd');
  { B: y = 4/5, x positive (RFC 8032 5.1) }
  if not DecodePoint(UnHexBytes(
     '5866666666666666666666666666666666666666666666666666666666666666'), GBase) then
    raise ECryptoError.Create('Ed25519 base point does not decode');
end;

initialization
  InitCurve();
end.
