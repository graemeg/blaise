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

  The Edwards point arithmetic is the extended-coordinate addition and
  doubling of RFC 8032 5.1.4 over the field GF(2^255 - 19) of
  Security.BigInt.  Verification's double scalar multiplication is variable
  time, which is fine for public values.

  Signing (RFC 8032 5.1.5 and 5.1.6).  TEd25519PrivateKey holds a 32-byte
  seed's expanded key: the clamped scalar a and the prefix, both halves of
  SHA-512(seed), and the public key [a]B.  Sign computes r = SHA-512(prefix
  || M) mod L, R = [r]B, k = SHA-512(R || A || M) mod L and S = r + k a mod
  L.  The secret scalars a and r only meet constant-time code: the
  fixed-base multiplication is double-and-add-always over all 256 bits
  with a masked point select, the scalar arithmetic modulo L uses the
  constant-time Montgomery operations of Security.BigInt, and no branch or
  memory index depends on a secret.  The expanded key and every
  intermediate are wiped. }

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

const
  ED25519_SEED_SIZE = 32;

type
  { An Ed25519 signing key, from its 32-byte seed (the private key of RFC
    8032, as PKCS#8 and OpenSSL carry it). }
  TEd25519PrivateKey = class
  private
    FScalar: TFieldElement;
    FScalarMont: TFieldElement;
    FPrefix: string;
    FPublicKey: string;
    FWiped: Boolean;
  public
    { The key of the 32-byte ASeed; raises ECryptoError for another
      length. }
    constructor Create(const ASeed: string);
    { Wipes the key. }
    destructor Destroy; override;
    { Zeroes the secret scalar and prefix; Sign then raises. }
    procedure Wipe;
    { The 64-byte signature R || S of AMessage (RFC 8032 5.1.6). }
    function Sign(const AMessage: string): string;
    { The 32-byte public key A. }
    property PublicKey: string read FPublicKey;
  end;

{ The public key of the 32-byte seed ASeed (RFC 8032 5.1.5). }
function Ed25519PublicKeyFromSeed(const ASeed: string): string;

{ The signature of AMessage under the 32-byte seed ASeed. }
function Ed25519Sign(const ASeed, AMessage: string): string;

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

{ ---- signing ------------------------------------------------------------ }

procedure WipeOwned(var S: string);
var
  P: ^Byte;
  I: Int;
begin
  if Length(S) > 0 then
  begin
    P := Pointer(S);
    for I := 0 to Length(S) - 1 do
    begin
      P^ := 0;
      P := P + 1;
    end;
  end;
  S := '';
end;

procedure ZeroElement(var A: TFieldElement);
var
  J: Int;
begin
  for J := 0 to FIELD_MAX_LIMBS - 1 do
    A[J] := 0;
end;

{ R := A where AMask is $FFFFFFFF, R unchanged where it is 0; no branch. }
procedure SelectElement(var R: TFieldElement; const A: TFieldElement; AMask: UInt32);
var
  J: Int;
begin
  for J := 0 to FIELD_MAX_LIMBS - 1 do
    R[J] := UInt32((R[J] xor ((R[J] xor A[J]) and AMask)) and $FFFFFFFF);
end;

procedure SelectPoint(var R: TEdPoint; const A: TEdPoint; AMask: UInt32);
begin
  SelectElement(R.X, A.X, AMask);
  SelectElement(R.Y, A.Y, AMask);
  SelectElement(R.Z, A.Z, AMask);
  SelectElement(R.T, A.T, AMask);
end;

procedure ZeroPoint(var P: TEdPoint);
begin
  ZeroElement(P.X);
  ZeroElement(P.Y);
  ZeroElement(P.Z);
  ZeroElement(P.T);
end;

{ The 32 little-endian bytes AScalar as plain limbs (no reduction). }
procedure ScalarFromLE(const AScalar: string; out R: TFieldElement);
var
  I: Int;
begin
  ZeroElement(R);
  for I := 0 to 31 do
    R[I div 4] := UInt32((R[I div 4] or (UInt32(Byte(AScalar[I])) shl (8 * (I mod 4)))) and $FFFFFFFF);
end;

{ [AScalar]B for a secret scalar below 2^256: double-and-add-always over
  all 256 bits, the sum kept or dropped by a masked select, so the same
  operations run whatever the bits. }
procedure ScalarMulBase(var R: TEdPoint; const AScalar: TFieldElement);
var
  Acc, Sum: TEdPoint;
  I: Int;
  Bit: UInt32;
  Mask: UInt32;
begin
  Acc.X := SmallElement(0);
  Acc.Y := SmallElement(1);
  Acc.Z := SmallElement(1);
  Acc.T := SmallElement(0);
  for I := 255 downto 0 do
  begin
    PointDouble(Acc, Acc);
    PointAdd(Sum, Acc, GBase);
    Bit := UInt32((AScalar[I div 32] shr (I mod 32)) and 1);
    Mask := UInt32((0 - Int64(Bit)) and $FFFFFFFF);
    SelectPoint(Acc, Sum, Mask);
  end;
  R := Acc;
  ZeroPoint(Acc);
  ZeroPoint(Sum);
  Bit := 0;
  Mask := 0;
end;

function Sha512Of(const A, B, C: string): string;
var
  D: TSha512Digest;
begin
  D := TSha512Digest.Create();
  try
    D.Update(A);
    D.Update(B);
    D.Update(C);
    Result := D.Finish();
  finally
    D.Free();
  end;
end;

constructor TEd25519PrivateKey.Create(const ASeed: string);
var
  H, ABytes, ABE: string;
  A: TEdPoint;
  Reduced: TFieldElement;
begin
  inherited Create();
  if Length(ASeed) <> ED25519_SEED_SIZE then
    raise ECryptoError.Create('Ed25519: a private key (seed) is 32 bytes');
  H := Sha512Of(ASeed, '', '');
  { a: the first half, clamped (RFC 8032 5.1.5 step 2) }
  ABytes := Copy(H, 0, 32);
  ABytes[0] := Byte(Byte(ABytes[0]) and 248);
  ABytes[31] := Byte((Byte(ABytes[31]) and 127) or 64);
  FPrefix := Copy(H, 32, 32);
  ScalarFromLE(ABytes, FScalar);
  ScalarMulBase(A, FScalar);
  FPublicKey := EncodePoint(A);
  ABE := Reverse(ABytes);
  GOrder.ReduceBE(ABE, Reduced);
  GOrder.ToMont(FScalarMont, Reduced);
  ZeroElement(Reduced);
  ZeroPoint(A);
  WipeOwned(H);
  WipeOwned(ABytes);
  WipeOwned(ABE);
end;

destructor TEd25519PrivateKey.Destroy;
begin
  Self.Wipe();
  inherited Destroy();
end;

procedure TEd25519PrivateKey.Wipe;
begin
  ZeroElement(FScalar);
  ZeroElement(FScalarMont);
  WipeOwned(FPrefix);
  FWiped := True;
end;

function TEd25519PrivateKey.Sign(const AMessage: string): string;
var
  RHash, KHash, RevR, RevK, REnc, SBE: string;
  RPlain, RMont, KPlain, KMont, T, SMont, SPlain: TFieldElement;
  RPoint: TEdPoint;
begin
  if FWiped then
    raise ECryptoError.Create('Ed25519: the key has been wiped');
  { r = SHA-512(prefix || M) mod L, R = [r]B }
  RHash := Sha512Of(FPrefix, AMessage, '');
  RevR := Reverse(RHash);
  GOrder.ReduceBE(RevR, RPlain);
  ScalarMulBase(RPoint, RPlain);
  REnc := EncodePoint(RPoint);
  { k = SHA-512(R || A || M) mod L; public }
  KHash := Sha512Of(REnc, FPublicKey, AMessage);
  RevK := Reverse(KHash);
  GOrder.ReduceBE(RevK, KPlain);
  { S = r + k a mod L }
  GOrder.ToMont(KMont, KPlain);
  GOrder.Mul(T, KMont, FScalarMont);
  GOrder.ToMont(RMont, RPlain);
  GOrder.Add(SMont, RMont, T);
  GOrder.FromMont(SPlain, SMont);
  SBE := GOrder.EncodeBE(SPlain);
  Result := REnc + Reverse(SBE);
  ZeroElement(RPlain);
  ZeroElement(RMont);
  ZeroElement(T);
  ZeroElement(SMont);
  ZeroElement(SPlain);
  ZeroPoint(RPoint);
  WipeOwned(RHash);
  WipeOwned(RevR);
  WipeOwned(SBE);
end;

function Ed25519PublicKeyFromSeed(const ASeed: string): string;
var
  Key: TEd25519PrivateKey;
begin
  Key := TEd25519PrivateKey.Create(ASeed);
  try
    Result := Key.PublicKey;
  finally
    Key.Free();
  end;
end;

function Ed25519Sign(const ASeed, AMessage: string): string;
var
  Key: TEd25519PrivateKey;
begin
  Key := TEd25519PrivateKey.Create(ASeed);
  try
    Result := Key.Sign(AMessage);
  finally
    Key.Free();
  end;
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
