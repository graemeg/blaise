{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Blaise stdlib - ECDSA signature verification over NIST P-256 and P-384
  (FIPS 186-5 section 6.4.2, SEC 1 v2 section 4.1.4).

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
  path must not reuse it. }

unit Security.Ecdsa;

interface

uses
  SysUtils, Security.Crypto, Security.BigInt;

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

{ NIST P-256 (secp256r1, FIPS 186-5 / SP 800-186). }
function EcCurveP256: TEcCurve;

{ NIST P-384 (secp384r1). }
function EcCurveP384: TEcCurve;

{ ECDSA verification with a one-off key: APublicKey SEC 1 uncompressed on
  ACurve, ASignature DER.  Raises ECryptoError for an invalid key. }
function EcdsaVerify(ACurve: TEcCurve; const APublicKey, AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;

implementation

var
  GP256: TEcCurve;
  GP384: TEcCurve;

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
