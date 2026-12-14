{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Blaise stdlib - ECDSA over NIST P-256 and P-384: verification (FIPS
  186-5 section 6.4.2, SEC 1 v2 section 4.1.4) and signing (FIPS 186-5
  section 6.4.1, nonce by RFC 6979).

  TLS servers present ECDSA P-256 keys and many certificate chains carry
  P-384 signatures, so both curves are here.  They are short Weierstrass
  curves with a = -3 and differ only in their constants, so one unit serves
  both: TEcCurve holds a curve's field, group order and generator, and
  EcCurveP256 and EcCurveP384 return the two.

  Public keys are SEC 1 uncompressed points (04 || X || Y), as X.509
  SubjectPublicKeyInfo and TLS carry them; a compressed point is refused.
  The point must have coordinates below p and lie on the curve (which also
  excludes the point at infinity, which has no such encoding); with
  cofactor 1 that makes it a point of order n.  Signatures are the DER
  ECDSA-Sig-Value SEQUENCE of r and s that TLS and X.509 use (strict DER),
  or raw r || s (IEEE P1363, as in JOSE and WebAuthn); 0 < r, s < n is
  checked.  The message is hashed with any THashDigestClass and the digest
  truncated to the bit length of n (FIPS 186-5 6.4.2 step 2), so P-256 with
  SHA-384 works as well as the usual pairs.

  The point arithmetic uses the complete projective formulas of Renes,
  Costello and Batina ("Complete addition formulas for prime order elliptic
  curves", EUROCRYPT 2016, algorithms 4 and 6), so no input needs a special
  case.  The double scalar multiplication u1 G + u2 Q is variable time,
  which is fine for verification, where everything is public; a signing
  path must not reuse it.

  Signing.  TEcdsaPrivateKey signs with a nonce k from the HMAC-DRBG of
  RFC 6979 section 3.2 over the message digest's HMAC, hedged: 32 bytes
  from RandomBytes go in as the additional data of section 3.6, so a
  repeated message or a fault never repeats k, and a broken random source
  degrades to plain RFC 6979 rather than to nonce reuse.
  SignDigestWithExtra takes the additional data explicitly (empty gives
  the RFC 6979 vectors).  [k]G and the public point [d]G use a fixed-length
  double-and-add-always ladder over the complete formulas with a masked
  point select, k^-1 is Inv (Fermat, n prime, constant time) and s = k^-1
  (e + r d) mod n uses the constant-time Montgomery operations; no branch
  or memory index depends on d or k (only the RFC 6979 range check of a
  candidate k, which fails with probability about 2^-32 for P-256 and
  less for P-384, and leaks nothing about the k finally used).  The
  private scalar and every intermediate are wiped. }

unit Security.Ecdsa;

interface

uses
  SysUtils, Security.Crypto, Security.BigInt;

const
  { Random bytes hedging each ECDSA nonce (RFC 6979 3.6). }
  ECDSA_HEDGE_BYTES = 32;

type
  { A projective point (X : Y : Z), Montgomery-form coordinates; the point
    at infinity is (0 : 1 : 0). }
  TEcPoint = record
    X, Y, Z: TFieldElement;
  end;

  { A NIST prime curve y^2 = x^3 - 3x + b over GF(p) with generator G of
    prime order n.  The instances are shared and immutable. }
  TEcCurve = class
  private
    FName: string;
    FField: TMontgomeryModulus;
    FOrder: TMontgomeryModulus;
    FB: TFieldElement;
    FG: TEcPoint;
    procedure PointAdd(var R: TEcPoint; const P, Q: TEcPoint);
    procedure PointDouble(var R: TEcPoint; const P: TEcPoint);
    procedure DoubleMulVartime(var R: TEcPoint; const U1: TFieldElement;
      const P1: TEcPoint; const U2: TFieldElement; const P2: TEcPoint);
    { R := [K]P for a secret plain scalar K below n: constant time. }
    procedure ScalarMulSecret(var R: TEcPoint; const K: TFieldElement; const P: TEcPoint);
    { The affine x (plain) of the finite point P, and its SEC 1 encoding. }
    procedure AffineX(var X: TFieldElement; const P: TEcPoint);
    function EncodePoint(const P: TEcPoint): string;
  public
    constructor Create(const AName, APHex, ANHex, ABHex, AGxHex, AGyHex: string);
    destructor Destroy; override;
    { Decodes the SEC 1 uncompressed point APoint; False unless it is a
      point on this curve. }
    function DecodePoint(const APoint: string; out P: TEcPoint): Boolean;
    { 'P-256' or 'P-384'. }
    property Name: string read FName;
    { Bytes in a field element: 32 for P-256, 48 for P-384. }
    function FieldBytes: Int;
    { Bytes in a scalar: the width of r and s in a raw signature. }
    function OrderBytes: Int;
  end;

  { An ECDSA public key: a point on a curve. }
  TEcdsaPublicKey = class
  private
    [Unretained] FCurve: TEcCurve;
    FQ: TEcPoint;
    FPoint: string;
  public
    { The key APoint (SEC 1 uncompressed, 04 || X || Y) on ACurve.  Raises
      ECryptoError when it is not a point on the curve, or compressed. }
    constructor Create(ACurve: TEcCurve; const APoint: string);
    { True when ASignature, a DER ECDSA-Sig-Value, is a valid signature of
      AMessage hashed with AHash. }
    function Verify(const AMessage, ASignature: string; AHash: THashDigestClass): Boolean;
    { Verify for a message already hashed: ADigest. }
    function VerifyDigest(const ADigest, ASignature: string): Boolean;
    { Verify with a raw r || s signature (2 * OrderBytes bytes). }
    function VerifyRaw(const AMessage, ASignature: string; AHash: THashDigestClass): Boolean;
    { VerifyRaw for a message already hashed: ADigest. }
    function VerifyRawDigest(const ADigest, ASignature: string): Boolean;
    { Verification with r and s as big-endian unsigned integers. }
    function VerifyRS(const ADigest, R, S: string): Boolean;
    property Curve: TEcCurve read FCurve;
    { The key as given. }
    property Point: string read FPoint;
  end;

  { An ECDSA private key: a scalar d in [1, n-1] on a curve. }
  TEcdsaPrivateKey = class
  private
    [Unretained] FCurve: TEcCurve;
    FD: TFieldElement;
    FDBytes: string;
    FPublicPoint: string;
    FWiped: Boolean;
  public
    { The key with the big-endian scalar APrivateKey (at most OrderBytes
      bytes) on ACurve.  Raises ECryptoError unless 0 < d < n, or when
      APublicPoint is given (SEC 1 uncompressed) and is not [d]G. }
    constructor Create(ACurve: TEcCurve; const APrivateKey: string;
      const APublicPoint: string = '');
    { Wipes the key. }
    destructor Destroy; override;
    { Zeroes the scalar; signing afterwards raises. }
    procedure Wipe;
    { The DER ECDSA-Sig-Value signature of AMessage hashed with AHash, the
      nonce hedged with fresh random bytes. }
    function Sign(const AMessage: string; AHash: THashDigestClass): string;
    { Sign for a digest ADigest made with AHash (which also keys the
      RFC 6979 HMAC). }
    function SignDigest(const ADigest: string; AHash: THashDigestClass): string;
    { SignDigest with AExtra as the RFC 6979 3.6 additional data: empty
      gives deterministic RFC 6979 signatures, for known-answer tests. }
    function SignDigestWithExtra(const ADigest: string; AHash: THashDigestClass;
      const AExtra: string): string;
    property Curve: TEcCurve read FCurve;
    { [d]G, SEC 1 uncompressed. }
    property PublicPoint: string read FPublicPoint;
  end;

{ NIST P-256 (secp256r1, FIPS 186-5 / SP 800-186). }
function EcCurveP256: TEcCurve;

{ NIST P-384 (secp384r1). }
function EcCurveP384: TEcCurve;

{ ECDSA verification with a one-off key: APublicKey SEC 1 uncompressed on
  ACurve, ASignature DER.  Raises ECryptoError for an invalid key. }
function EcdsaVerify(ACurve: TEcCurve; const APublicKey, AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;

implementation

uses
  StrUtils, Security.Random;

type
  PByte = ^Byte;

var
  GP256: TEcCurve;
  GP384: TEcCurve;

{ A fresh copy of S that shares no buffer with it, so it can be wiped. }
function CloneBytes(const S: string): string;
var
  I: Int;
begin
  SetLength(Result, Length(S));
  for I := 0 to Length(S) - 1 do
    Result[I] := S[I];
end;

{ A || B in a fresh string, with no intermediate copy left behind. }
function ConcatFresh(const A, B: string): string;
var
  I: Int;
begin
  SetLength(Result, Length(A) + Length(B));
  for I := 0 to Length(A) - 1 do
    Result[I] := A[I];
  for I := 0 to Length(B) - 1 do
    Result[Length(A) + I] := B[I];
end;

{ The DRBG update input V || ASep || x || h1 || extra (RFC 6979 3.2 d
  and f), built in one fresh string so that no copy holding the private
  scalar is left unwiped. }
function DrbgInput(const V: string; ASep: Int; const X, H1, AExtra: string): string;
var
  I, P: Int;
begin
  SetLength(Result, Length(V) + 1 + Length(X) + Length(H1) + Length(AExtra));
  for I := 0 to Length(V) - 1 do
    Result[I] := V[I];
  P := Length(V);
  Result[P] := Byte(ASep);
  P := P + 1;
  for I := 0 to Length(X) - 1 do
    Result[P + I] := X[I];
  P := P + Length(X);
  for I := 0 to Length(H1) - 1 do
    Result[P + I] := H1[I];
  P := P + Length(H1);
  for I := 0 to Length(AExtra) - 1 do
    Result[P + I] := AExtra[I];
end;

{ The leftmost ABits bits of AData as an integer, big-endian in
  (ABits + 7) div 8 bytes (FIPS 186-5 6.4.1 step 3; RFC 6979 bits2int); a
  fresh string. }
function LeftmostBits(const AData: string; ABits: Int): string;
var
  Len, Shift, I, Carry, B: Int;
begin
  if 8 * Length(AData) <= ABits then
    Exit(CloneBytes(AData));
  Len := (ABits + 7) div 8;
  SetLength(Result, Len);
  for I := 0 to Len - 1 do
    Result[I] := AData[I];
  Shift := 8 * Len - ABits;
  if Shift > 0 then
  begin
    Carry := 0;
    for I := 0 to Len - 1 do
    begin
      B := Byte(Result[I]);
      Result[I] := Byte(((Carry shl (8 - Shift)) or (B shr Shift)) and $FF);
      Carry := B and ((1 shl Shift) - 1);
    end;
  end;
end;

{ Zeroes a string this unit allocated and holds the only reference to. }
procedure WipeOwned(var S: string);
var
  P: PByte;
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

{ S := ANew, wiping the bytes S held (its only reference). }
procedure Replace(var S: string; const ANew: string);
var
  Old: string;
begin
  Old := S;
  S := ANew;
  WipeOwned(Old);
end;

procedure ZeroElement(var A: TFieldElement);
var
  J: Int;
begin
  for J := 0 to FIELD_MAX_LIMBS - 1 do
    A[J] := 0;
end;

{ A DER INTEGER of the big-endian unsigned AValue. }
function DerInteger(const AValue: string): string;
var
  V: string;
begin
  V := StripLeadingZeros(AValue);
  if (V = '') or (Byte(V[0]) >= $80) then
    V := Chr(0) + V;
  Result := Chr($02) + Chr(Length(V)) + V;
end;

{ The DER ECDSA-Sig-Value SEQUENCE of r and s (each under 128 bytes). }
function DerSignature(const R, S: string): string;
var
  Body: string;
begin
  Body := DerInteger(R) + DerInteger(S);
  if Length(Body) < 128 then
    Result := Chr($30) + Chr(Length(Body)) + Body
  else
    Result := Chr($30) + Chr($81) + Chr(Length(Body)) + Body;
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

function HashOf(AHash: THashDigestClass; const AData: string): string;
var
  D: THashDigest;
begin
  D := AHash.Create();
  try
    D.Update(AData);
    Result := D.Finish();
  finally
    D.Free();
  end;
end;

{ ---- TEcCurve ----------------------------------------------------------- }

constructor TEcCurve.Create(const AName, APHex, ANHex, ABHex, AGxHex, AGyHex: string);
var
  Plain: TFieldElement;
begin
  inherited Create();
  FName := AName;
  FField := TMontgomeryModulus.Create(UnHexBytes(APHex));
  FOrder := TMontgomeryModulus.Create(UnHexBytes(ANHex));
  if not FField.DecodeBE(UnHexBytes(ABHex), Plain) then
    raise ECryptoError.Create(AName + ': b is not below p');
  FField.ToMont(FB, Plain);
  if not Self.DecodePoint(UnHexBytes('04' + AGxHex + AGyHex), FG) then
    raise ECryptoError.Create(AName + ': the generator is not on the curve');
end;

destructor TEcCurve.Destroy;
begin
  FField.Free();
  FOrder.Free();
  inherited Destroy();
end;

function TEcCurve.FieldBytes: Int;
begin
  Result := FField.ByteLength;
end;

function TEcCurve.OrderBytes: Int;
begin
  Result := FOrder.ByteLength;
end;

function TEcCurve.DecodePoint(const APoint: string; out P: TEcPoint): Boolean;
var
  N: Int;
  XPlain, YPlain, X, Y, Lhs, Rhs, T: TFieldElement;
begin
  Result := False;
  N := FField.ByteLength;
  if (Length(APoint) <> 1 + 2 * N) or (Byte(APoint[0]) <> $04) then
    Exit;
  if not FField.DecodeBE(Copy(APoint, 1, N), XPlain) then
    Exit;
  if not FField.DecodeBE(Copy(APoint, 1 + N, N), YPlain) then
    Exit;
  FField.ToMont(X, XPlain);
  FField.ToMont(Y, YPlain);
  { y^2 = x^3 - 3x + b }
  FField.Sqr(Lhs, Y);
  FField.Sqr(Rhs, X);
  FField.Mul(Rhs, Rhs, X);
  FField.Add(T, X, X);
  FField.Add(T, T, X);
  FField.Sub(Rhs, Rhs, T);
  FField.Add(Rhs, Rhs, FB);
  if not FField.Equal(Lhs, Rhs) then
    Exit;
  P.X := X;
  P.Y := Y;
  FField.SetOne(P.Z);
  Result := True;
end;

{ Renes-Costello-Batina algorithm 4: complete addition for a = -3. }
procedure TEcCurve.PointAdd(var R: TEcPoint; const P, Q: TEcPoint);
var
  T0, T1, T2, T3, T4, X3, Y3, Z3: TFieldElement;
begin
  FField.Mul(T0, P.X, Q.X);
  FField.Mul(T1, P.Y, Q.Y);
  FField.Mul(T2, P.Z, Q.Z);
  FField.Add(T3, P.X, P.Y);
  FField.Add(T4, Q.X, Q.Y);
  FField.Mul(T3, T3, T4);
  FField.Add(T4, T0, T1);
  FField.Sub(T3, T3, T4);
  FField.Add(T4, P.Y, P.Z);
  FField.Add(X3, Q.Y, Q.Z);
  FField.Mul(T4, T4, X3);
  FField.Add(X3, T1, T2);
  FField.Sub(T4, T4, X3);
  FField.Add(X3, P.X, P.Z);
  FField.Add(Y3, Q.X, Q.Z);
  FField.Mul(X3, X3, Y3);
  FField.Add(Y3, T0, T2);
  FField.Sub(Y3, X3, Y3);
  FField.Mul(Z3, FB, T2);
  FField.Sub(X3, Y3, Z3);
  FField.Add(Z3, X3, X3);
  FField.Add(X3, X3, Z3);
  FField.Sub(Z3, T1, X3);
  FField.Add(X3, T1, X3);
  FField.Mul(Y3, FB, Y3);
  FField.Add(T1, T2, T2);
  FField.Add(T2, T1, T2);
  FField.Sub(Y3, Y3, T2);
  FField.Sub(Y3, Y3, T0);
  FField.Add(T1, Y3, Y3);
  FField.Add(Y3, T1, Y3);
  FField.Add(T1, T0, T0);
  FField.Add(T0, T1, T0);
  FField.Sub(T0, T0, T2);
  FField.Mul(T1, T4, Y3);
  FField.Mul(T2, T0, Y3);
  FField.Mul(Y3, X3, Z3);
  FField.Add(Y3, Y3, T2);
  FField.Mul(X3, T3, X3);
  FField.Sub(X3, X3, T1);
  FField.Mul(Z3, T4, Z3);
  FField.Mul(T1, T3, T0);
  FField.Add(Z3, Z3, T1);
  R.X := X3;
  R.Y := Y3;
  R.Z := Z3;
end;

{ Renes-Costello-Batina algorithm 6: doubling for a = -3. }
procedure TEcCurve.PointDouble(var R: TEcPoint; const P: TEcPoint);
var
  T0, T1, T2, T3, X3, Y3, Z3: TFieldElement;
begin
  FField.Sqr(T0, P.X);
  FField.Sqr(T1, P.Y);
  FField.Sqr(T2, P.Z);
  FField.Mul(T3, P.X, P.Y);
  FField.Add(T3, T3, T3);
  FField.Mul(Z3, P.X, P.Z);
  FField.Add(Z3, Z3, Z3);
  FField.Mul(Y3, FB, T2);
  FField.Sub(Y3, Y3, Z3);
  FField.Add(X3, Y3, Y3);
  FField.Add(Y3, X3, Y3);
  FField.Sub(X3, T1, Y3);
  FField.Add(Y3, T1, Y3);
  FField.Mul(Y3, X3, Y3);
  FField.Mul(X3, X3, T3);
  FField.Add(T3, T2, T2);
  FField.Add(T2, T2, T3);
  FField.Mul(Z3, FB, Z3);
  FField.Sub(Z3, Z3, T2);
  FField.Sub(Z3, Z3, T0);
  FField.Add(T3, Z3, Z3);
  FField.Add(Z3, Z3, T3);
  FField.Add(T3, T0, T0);
  FField.Add(T0, T3, T0);
  FField.Sub(T0, T0, T2);
  FField.Mul(T0, T0, Z3);
  FField.Add(Y3, Y3, T0);
  FField.Mul(T0, P.Y, P.Z);
  FField.Add(T0, T0, T0);
  FField.Mul(Z3, T0, Z3);
  FField.Sub(X3, X3, Z3);
  FField.Mul(Z3, T0, T1);
  FField.Add(Z3, Z3, Z3);
  FField.Add(Z3, Z3, Z3);
  R.X := X3;
  R.Y := Y3;
  R.Z := Z3;
end;

function ScalarBit(const AScalar: TFieldElement; ABit: Int): Int;
begin
  Result := Int((AScalar[ABit div 32] shr (ABit mod 32)) and 1);
end;

procedure TEcCurve.DoubleMulVartime(var R: TEcPoint; const U1: TFieldElement;
  const P1: TEcPoint; const U2: TFieldElement; const P2: TEcPoint);
var
  Both, Acc: TEcPoint;
  I, Sel: Int;
  Started: Boolean;
  Zero: TFieldElement;
  J: Int;
begin
  Self.PointAdd(Both, P1, P2);
  for J := 0 to FIELD_MAX_LIMBS - 1 do
    Zero[J] := 0;
  Acc.X := Zero;
  FField.SetOne(Acc.Y);
  Acc.Z := Zero;
  Started := False;
  for I := 32 * FOrder.LimbCount - 1 downto 0 do
  begin
    if Started then
      Self.PointDouble(Acc, Acc);
    Sel := ScalarBit(U1, I) + 2 * ScalarBit(U2, I);
    if Sel = 1 then
      Self.PointAdd(Acc, Acc, P1)
    else if Sel = 2 then
      Self.PointAdd(Acc, Acc, P2)
    else if Sel = 3 then
      Self.PointAdd(Acc, Acc, Both);
    if Sel <> 0 then
      Started := True;
  end;
  R := Acc;
end;

{ Acc := T when ABit is 1, else unchanged; reads and writes every limb. }
procedure SelectPoint(var Acc: TEcPoint; const T: TEcPoint; ABit: Int);
var
  Mask: UInt32;
  J: Int;
begin
  Mask := UInt32((UInt64(0) - UInt64(ABit and 1)) and $FFFFFFFF);
  for J := 0 to FIELD_MAX_LIMBS - 1 do
  begin
    Acc.X[J] := Acc.X[J] xor ((Acc.X[J] xor T.X[J]) and Mask);
    Acc.Y[J] := Acc.Y[J] xor ((Acc.Y[J] xor T.Y[J]) and Mask);
    Acc.Z[J] := Acc.Z[J] xor ((Acc.Z[J] xor T.Z[J]) and Mask);
  end;
end;

procedure TEcCurve.ScalarMulSecret(var R: TEcPoint; const K: TFieldElement; const P: TEcPoint);
var
  Acc, T: TEcPoint;
  I: Int;
begin
  { double-and-add-always from the point at infinity (0 : 1 : 0), over
    every bit of the order's width whatever K's length }
  ZeroElement(Acc.X);
  FField.SetOne(Acc.Y);
  ZeroElement(Acc.Z);
  for I := 8 * FOrder.ByteLength - 1 downto 0 do
  begin
    Self.PointDouble(Acc, Acc);
    Self.PointAdd(T, Acc, P);
    SelectPoint(Acc, T, ScalarBit(K, I));
  end;
  R := Acc;
  ZeroElement(Acc.X);
  ZeroElement(Acc.Y);
  ZeroElement(Acc.Z);
  ZeroElement(T.X);
  ZeroElement(T.Y);
  ZeroElement(T.Z);
end;

procedure TEcCurve.AffineX(var X: TFieldElement; const P: TEcPoint);
var
  ZInv, M: TFieldElement;
begin
  FField.Inv(ZInv, P.Z);
  FField.Mul(M, P.X, ZInv);
  FField.FromMont(X, M);
  ZeroElement(ZInv);
  ZeroElement(M);
end;

function TEcCurve.EncodePoint(const P: TEcPoint): string;
var
  ZInv, M, X, Y: TFieldElement;
begin
  FField.Inv(ZInv, P.Z);
  FField.Mul(M, P.X, ZInv);
  FField.FromMont(X, M);
  FField.Mul(M, P.Y, ZInv);
  FField.FromMont(Y, M);
  Result := Chr($04) + FField.EncodeBE(X) + FField.EncodeBE(Y);
end;

{ ---- TEcdsaPrivateKey --------------------------------------------------- }

constructor TEcdsaPrivateKey.Create(ACurve: TEcCurve; const APrivateKey: string;
  const APublicPoint: string);
var
  Q: TEcPoint;
begin
  inherited Create();
  FCurve := ACurve;
  if not ACurve.FOrder.DecodeBE(APrivateKey, FD) or ACurve.FOrder.IsZero(FD) then
  begin
    ZeroElement(FD);
    raise ECryptoError.Create(ACurve.Name + ': the private key is not in [1, n-1]');
  end;
  FDBytes := ACurve.FOrder.EncodeBE(FD);
  ACurve.ScalarMulSecret(Q, FD, ACurve.FG);
  FPublicPoint := ACurve.EncodePoint(Q);
  if (APublicPoint <> '') and (APublicPoint <> FPublicPoint) then
  begin
    Self.Wipe();
    raise ECryptoError.Create(ACurve.Name + ': the public point does not match the private key');
  end;
end;

destructor TEcdsaPrivateKey.Destroy;
begin
  Self.Wipe();
  inherited Destroy();
end;

procedure TEcdsaPrivateKey.Wipe;
begin
  ZeroElement(FD);
  WipeOwned(FDBytes);
  FWiped := True;
end;

function TEcdsaPrivateKey.Sign(const AMessage: string; AHash: THashDigestClass): string;
begin
  Result := Self.SignDigest(HashOf(AHash, AMessage), AHash);
end;

function TEcdsaPrivateKey.SignDigest(const ADigest: string; AHash: THashDigestClass): string;
var
  Extra: string;
begin
  Extra := RandomBytes(ECDSA_HEDGE_BYTES);
  Result := Self.SignDigestWithExtra(ADigest, AHash, Extra);
  WipeOwned(Extra);
end;

function TEcdsaPrivateKey.SignDigestWithExtra(const ADigest: string; AHash: THashDigestClass;
  const AExtra: string): string;
var
  OrderM: TMontgomeryModulus;
  Bits, RLen, HLen: Int;
  E, KPlain, KM, KInv, RPlain, RM, DM, EM, T, SM, SPlain: TFieldElement;
  H1, V, K, Msg, Tb, KBytes: string;
  P: TEcPoint;
  Done: Boolean;
begin
  if FWiped then
    raise ECryptoError.Create(FCurve.Name + ': the private key has been wiped');
  OrderM := FCurve.FOrder;
  Bits := OrderM.BitLength;
  RLen := OrderM.ByteLength;
  { e = bits2int(H) mod n, and bits2octets(H) for the DRBG (RFC 6979 2.3) }
  OrderM.ReduceBE(LeftmostBits(ADigest, Bits), E);
  H1 := OrderM.EncodeBE(E);
  { RFC 6979 3.2 steps b-g, with the additional data of 3.6 }
  HLen := Length(Hmac(AHash, '', ''));
  V := DupeString(Chr(1), HLen);
  K := DupeString(Chr(0), HLen);
  Msg := DrbgInput(V, 0, FDBytes, H1, AExtra);
  Replace(K, Hmac(AHash, K, Msg));
  WipeOwned(Msg);
  Replace(V, Hmac(AHash, K, V));
  Msg := DrbgInput(V, 1, FDBytes, H1, AExtra);
  Replace(K, Hmac(AHash, K, Msg));
  WipeOwned(Msg);
  Replace(V, Hmac(AHash, K, V));
  Done := False;
  repeat
    { step h }
    Tb := '';
    while Length(Tb) < RLen do
    begin
      Replace(V, Hmac(AHash, K, V));
      Replace(Tb, ConcatFresh(Tb, V));
    end;
    KBytes := LeftmostBits(Tb, Bits);
    WipeOwned(Tb);
    if OrderM.DecodeBE(KBytes, KPlain) and not OrderM.IsZero(KPlain) then
    begin
      { r = x([k]G) mod n }
      FCurve.ScalarMulSecret(P, KPlain, FCurve.FG);
      FCurve.AffineX(T, P);
      OrderM.ReduceBE(FCurve.FField.EncodeBE(T), RPlain);
      { s = k^-1 (e + r d) mod n }
      OrderM.ToMont(KM, KPlain);
      OrderM.Inv(KInv, KM);
      OrderM.ToMont(RM, RPlain);
      OrderM.ToMont(DM, FD);
      OrderM.ToMont(EM, E);
      OrderM.Mul(T, RM, DM);
      OrderM.Add(T, T, EM);
      OrderM.Mul(SM, KInv, T);
      OrderM.FromMont(SPlain, SM);
      Done := not OrderM.IsZero(RPlain) and not OrderM.IsZero(SPlain);
    end;
    WipeOwned(KBytes);
    if not Done then
    begin
      { step h.3: K = HMAC_K(V || 0x00), V = HMAC_K(V) }
      Msg := DrbgInput(V, 0, '', '', '');
      Replace(K, Hmac(AHash, K, Msg));
      WipeOwned(Msg);
      Replace(V, Hmac(AHash, K, V));
    end;
  until Done;
  Result := DerSignature(OrderM.EncodeBE(RPlain), OrderM.EncodeBE(SPlain));
  WipeOwned(K);
  WipeOwned(V);
  ZeroElement(KPlain);
  ZeroElement(KM);
  ZeroElement(KInv);
  ZeroElement(DM);
  ZeroElement(T);
  ZeroElement(SM);
  ZeroElement(P.X);
  ZeroElement(P.Y);
  ZeroElement(P.Z);
end;

{ ---- TEcdsaPublicKey ---------------------------------------------------- }

constructor TEcdsaPublicKey.Create(ACurve: TEcCurve; const APoint: string);
begin
  inherited Create();
  FCurve := ACurve;
  FPoint := APoint;
  if (Length(APoint) > 0) and ((Byte(APoint[0]) = 2) or (Byte(APoint[0]) = 3)) then
    raise ECryptoError.Create(ACurve.Name + ': compressed points are not supported');
  if not ACurve.DecodePoint(APoint, FQ) then
    raise ECryptoError.Create(ACurve.Name + ': the public key is not a point on the curve');
end;

function TEcdsaPublicKey.VerifyRS(const ADigest, R, S: string): Boolean;
var
  OrderM: TMontgomeryModulus;
  Fld: TMontgomeryModulus;
  RPlain, SPlain, E, EM, SM, W, U1, U2, ZInv, X, XPlain, V: TFieldElement;
  Bits, Len, Shift, I, Carry, B: Int;
  H: string;
  P: TEcPoint;
begin
  Result := False;
  OrderM := FCurve.FOrder;
  Fld := FCurve.FField;
  { 1 <= r, s <= n - 1 }
  if not OrderM.DecodeBE(R, RPlain) or OrderM.IsZero(RPlain) then
    Exit;
  if not OrderM.DecodeBE(S, SPlain) or OrderM.IsZero(SPlain) then
    Exit;
  { e: the leftmost bit-length-of-n bits of the digest }
  Bits := OrderM.BitLength;
  H := ADigest;
  if 8 * Length(H) > Bits then
  begin
    Len := (Bits + 7) div 8;
    H := Copy(H, 0, Len);
    Shift := 8 * Len - Bits;
    if Shift > 0 then
    begin
      Carry := 0;
      for I := 0 to Len - 1 do
      begin
        B := Byte(H[I]);
        H[I] := Byte(((Carry shl (8 - Shift)) or (B shr Shift)) and $FF);
        Carry := B and ((1 shl Shift) - 1);
      end;
    end;
  end;
  OrderM.ReduceBE(H, E);
  { w = s^-1, u1 = e w, u2 = r w (mod n) }
  OrderM.ToMont(SM, SPlain);
  OrderM.Inv(W, SM);
  OrderM.ToMont(EM, E);
  OrderM.Mul(U1, EM, W);
  OrderM.FromMont(U1, U1);
  OrderM.ToMont(EM, RPlain);
  OrderM.Mul(U2, EM, W);
  OrderM.FromMont(U2, U2);
  FCurve.DoubleMulVartime(P, U1, FCurve.FG, U2, FQ);
  if Fld.IsZero(P.Z) then
    Exit;
  Fld.Inv(ZInv, P.Z);
  Fld.Mul(X, P.X, ZInv);
  Fld.FromMont(XPlain, X);
  { x mod n = r }
  OrderM.ReduceBE(Fld.EncodeBE(XPlain), V);
  Result := OrderM.Equal(V, RPlain);
end;

function TEcdsaPublicKey.VerifyDigest(const ADigest, ASignature: string): Boolean;
var
  R, S: string;
begin
  Result := False;
  if not DerDecodeIntegerPair(ASignature, R, S) then
    Exit;
  Result := Self.VerifyRS(ADigest, R, S);
end;

function TEcdsaPublicKey.Verify(const AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;
begin
  Result := Self.VerifyDigest(HashOf(AHash, AMessage), ASignature);
end;

function TEcdsaPublicKey.VerifyRawDigest(const ADigest, ASignature: string): Boolean;
var
  N: Int;
begin
  Result := False;
  N := FCurve.OrderBytes();
  if Length(ASignature) <> 2 * N then
    Exit;
  Result := Self.VerifyRS(ADigest, Copy(ASignature, 0, N), Copy(ASignature, N, N));
end;

function TEcdsaPublicKey.VerifyRaw(const AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;
begin
  Result := Self.VerifyRawDigest(HashOf(AHash, AMessage), ASignature);
end;

function EcCurveP256: TEcCurve;
begin
  Result := GP256;
end;

function EcCurveP384: TEcCurve;
begin
  Result := GP384;
end;

function EcdsaVerify(ACurve: TEcCurve; const APublicKey, AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;
var
  Key: TEcdsaPublicKey;
begin
  Key := TEcdsaPublicKey.Create(ACurve, APublicKey);
  try
    Result := Key.Verify(AMessage, ASignature, AHash);
  finally
    Key.Free();
  end;
end;

initialization
  { FIPS 186-5 / SP 800-186 section 3.2.1.3 and 3.2.1.4 }
  GP256 := TEcCurve.Create('P-256',
    'ffffffff00000001000000000000000000000000ffffffffffffffffffffffff',
    'ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551',
    '5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b',
    '6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296',
    '4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5');
  GP384 := TEcCurve.Create('P-384',
    'fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe'
    + 'ffffffff0000000000000000ffffffff',
    'ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf'
    + '581a0db248b0a77aecec196accc52973',
    'b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875a'
    + 'c656398d8a2ed19d2a85c8edd3ec2aef',
    'aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a38'
    + '5502f25dbf55296c3a545e3872760ab7',
    '3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c0'
    + '0a60b1ce1d7e819d7a431d7c90ea0e5f');
end.
