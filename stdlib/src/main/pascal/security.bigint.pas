{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Blaise stdlib - modular arithmetic on unsigned big integers, for public-key
  cryptography: RSA (Security.Rsa) and the elliptic curves of
  Security.Ed25519 and Security.Ecdsa.

  TMontgomeryModulus holds an odd modulus m and does arithmetic modulo m in
  Montgomery form (x is held as x * R mod m, R = 2^(32 * LimbCount)), with
  CIOS multiplication (Koc, Acar and Kaliski, "Analyzing and Comparing
  Montgomery Multiplication Algorithms", 1996) over 32-bit limbs.  Numbers
  cross the API as big-endian unsigned byte strings, as RSA, SEC1 and X.509
  carry them; inside they are little-endian arrays of 32-bit limbs.

  Two shapes of operand:

  * TFieldElement, a fixed array of 12 limbs (up to 384 bits), for the curve
    fields and scalar groups.  It lives on the stack, so a point operation
    allocates nothing.  Only a modulus of at most 12 limbs may use it.
  * Byte strings, for RSA moduli up to 8192 bits: ModPowVartimeBE.

  Timing.  Mul, Sqr, Add, Sub, Neg, ToMont, FromMont, ReduceBE, IsZero,
  Equal, DecodeBE and Inv take the same time whatever the values (no branch
  and no memory index depends on them), so code that handles secrets may
  use them; Inv's exponent m - 2 is fixed by the modulus, so Inv is
  constant time only for a public modulus.  Routines whose name ends in
  Vartime take time that depends on an operand, named in their comment; use
  them only on public values (a public exponent, a signature being verified).

  Secret operands of any width (RSA signing, Security.Rsa TRsaPrivateKey):
  the routines whose name ends in Secret (ReduceSecretBE, ModMulSecretBE,
  ModAddSecretBE, ModSubSecretBE, ModPowSecretBE) are constant time in
  their operands, the exponent included: ModPowSecretBE uses a fixed 4-bit
  window whose 16-entry table is scanned in full with a mask for every
  window, over all 8 * Length(exponent) bits.  Their working limbs are
  wiped.  A modulus that is itself secret (an RSA prime) is made with the
  ordinary constructor, whose precomputation depends only on the modulus'
  length except for the few-byte borrow chain of m - 2; Wipe zeroes it
  when it is no longer needed.

  NB: shifts and 'not' are not masked to the operand width by the backend;
  every limb result is stored into a UInt32 or masked with $FFFFFFFF. }

unit Security.BigInt;

interface

uses
  SysUtils, Security.Crypto;

const
  { The largest modulus, in 32-bit limbs: 8192 bits. }
  MONT_MAX_LIMBS = 256;
  { The largest modulus a TFieldElement holds, in limbs: 384 bits. }
  FIELD_MAX_LIMBS = 12;

type
  PLimb = ^UInt32;
  TLimbArray = array of UInt32;

  { An integer modulo a modulus of at most 384 bits, as little-endian 32-bit
    limbs; limbs above the modulus' LimbCount are zero. }
  TFieldElement = array[0..11] of UInt32;

  { An odd modulus m > 1 and the Montgomery constants for it. }
  TMontgomeryModulus = class
  private
    FN: Int;              { limbs }
    FBits: Int;           { bit length of m }
    FByteLen: Int;        { byte length of m }
    FM: TLimbArray;       { m }
    FN0: UInt32;          { -m^-1 mod 2^32 }
    FR1: TLimbArray;      { R mod m: Montgomery 1 }
    FR2: TLimbArray;      { R^2 mod m }
    FR3: TLimbArray;      { R^3 mod m }
    FInvExpBE: string;    { m - 2, big-endian }
    procedure MontMulSmall(R, A, B: PLimb);
    procedure MontMulLarge(R, A, B: PLimb);
    procedure MulP(R, A, B: PLimb);
    procedure AddP(R, A, B: PLimb);
    procedure PowP(R, A: PLimb; const AExpBE: string);
    function SecretLimbs(const ABytes: string; const AWhat: string): TLimbArray;
  public
    { The modulus AModulusBE, big-endian unsigned (leading zero bytes
      allowed).  Raises ECryptoError unless it is odd, greater than 1 and at
      most MONT_MAX_LIMBS limbs. }
    constructor Create(const AModulusBE: string);
    { Limbs in the modulus. }
    property LimbCount: Int read FN;
    { Bits in the modulus. }
    property BitLength: Int read FBits;
    { Bytes in the modulus: the width of an encoded element. }
    property ByteLength: Int read FByteLen;

    { --- TFieldElement arithmetic (moduli of at most FIELD_MAX_LIMBS limbs).
      Operands are in Montgomery form unless a comment says otherwise, and
      fully reduced (below m).  R may be the same variable as A or B. }

    { R := A * B. }
    procedure Mul(var R: TFieldElement; const A, B: TFieldElement);
    { R := A * A. }
    procedure Sqr(var R: TFieldElement; const A: TFieldElement);
    { R := A + B. }
    procedure Add(var R: TFieldElement; const A, B: TFieldElement);
    { R := A - B. }
    procedure Sub(var R: TFieldElement; const A, B: TFieldElement);
    { R := -A. }
    procedure Neg(var R: TFieldElement; const A: TFieldElement);
    { R := 1 (Montgomery form). }
    procedure SetOne(var R: TFieldElement);
    { R := the Montgomery form of the plain value A (A < m). }
    procedure ToMont(var R: TFieldElement; const A: TFieldElement);
    { R := the plain value of the Montgomery-form A. }
    procedure FromMont(var R: TFieldElement; const A: TFieldElement);
    { R := A^-1, by Fermat's little theorem: m must be prime.  0 gives 0. }
    procedure Inv(var R: TFieldElement; const A: TFieldElement);
    { R := A^E, E big-endian unsigned.  Variable time in E (its bit length
      and its bits), not in A. }
    procedure PowVartime(var R: TFieldElement; const A: TFieldElement;
      const AExpBE: string);
    { True when A is zero (either form). }
    function IsZero(const A: TFieldElement): Boolean;
    { True when A = B (both in the same form). }
    function Equal(const A, B: TFieldElement): Boolean;
    { Reads the big-endian unsigned ABytes into R as a plain value.  False
      (and R zero) when the value is not below m or ABytes is longer than
      ByteLength; shorter is allowed. }
    function DecodeBE(const ABytes: string; out R: TFieldElement): Boolean;
    { The plain value A as ByteLength big-endian bytes. }
    function EncodeBE(const A: TFieldElement): string;
    { R := the plain value of the big-endian unsigned ABytes mod m, for
      ABytes up to 2 * 4 * LimbCount bytes (a hash wider than m, a wide
      random value).  Raises ECryptoError when ABytes is longer. }
    procedure ReduceBE(const ABytes: string; out R: TFieldElement);

    { --- Byte-string arithmetic, any modulus size. }

    { ABase^AExp mod m as ByteLength big-endian bytes; both big-endian
      unsigned and ABase below m (raises ECryptoError otherwise).  Variable
      time in AExp: for public exponents only, such as RSA verification. }
    function ModPowVartimeBE(const ABaseBE, AExpBE: string): string;

    { --- Constant-time byte-string arithmetic, for secrets.  Values are
      big-endian unsigned; results are ByteLength bytes. }

    { ABytes mod m, for ABytes up to 8 * LimbCount bytes (twice the
      modulus' limbs).  Raises ECryptoError when it is longer. }
    function ReduceSecretBE(const ABytes: string): string;
    { A * B mod m; A and B below m (raises ECryptoError when longer than
      ByteLength; a value of that length not below m gives a wrong
      result). }
    function ModMulSecretBE(const A, B: string): string;
    { A + B mod m and A - B mod m; A and B below m. }
    function ModAddSecretBE(const A, B: string): string;
    function ModSubSecretBE(const A, B: string): string;
    { ABase^AExp mod m, ABase below m.  Constant time in both, the
      exponent's length aside: pad a secret exponent to a public length. }
    function ModPowSecretBE(const ABaseBE, AExpBE: string): string;
    { Zeroes the modulus and its constants, for a secret modulus; the
      object must not be used afterwards. }
    procedure Wipe;
  end;

{ Compares the big-endian unsigned A and B (leading zero bytes allowed):
  -1, 0 or 1.  Variable time. }
function CompareBytesVartime(const A, B: string): Int;

{ ABytes without its leading zero bytes. }
function StripLeadingZeros(const ABytes: string): string;

{ Reads a DER SEQUENCE of exactly two INTEGERs, the shape of RSAPublicKey
  (RFC 8017 A.1.1: modulus, publicExponent) and of ECDSA-Sig-Value (RFC
  5480 / SEC1: r, s).  Strict DER only: definite minimal lengths, minimal
  INTEGER encodings, nothing after the SEQUENCE.  A and B are the integers'
  magnitudes, big-endian without leading zeros.  False for anything else,
  and for a negative or zero-length INTEGER. }
function DerDecodeIntegerPair(const ADer: string; out A, B: string): Boolean;

implementation

const
  M32 = $FFFFFFFF;

type
  PByte = ^Byte;
  TSmallScratch = array[0..FIELD_MAX_LIMBS + 1] of UInt32;
  TLargeScratch = array[0..MONT_MAX_LIMBS + 1] of UInt32;

{ ---- limb helpers (constant time) --------------------------------------- }

{ T holds N + 1 limbs, T < 2m.  R := T - m if T >= m, else T. }
procedure FinalSub(R, T, M: PLimb; N: Int);
var
  J: Int;
  D, Borrow, Top: UInt64;
  Mask: UInt32;
begin
  Borrow := 0;
  for J := 0 to N - 1 do
  begin
    D := UInt64((T + J)^) - UInt64((M + J)^) - Borrow;
    (R + J)^ := UInt32(D and M32);
    Borrow := D shr 63;
  end;
  { keep the difference unless it went negative: T[N] - Borrow < 0 }
  Top := UInt64((T + N)^) - Borrow;
  Mask := UInt32((Top shr 63) and 1);
  Mask := UInt32(0) - Mask;   { all ones: keep T }
  for J := 0 to N - 1 do
    (R + J)^ := (R + J)^ xor (((R + J)^ xor (T + J)^) and Mask);
end;

{ T := (T + A * B + q * M) / 2^32 limb by limb: CIOS.  T has N + 2 limbs,
  zeroed by the caller; on return T[0..N] holds A * B / R mod M, below 2M. }
procedure MontMulCore(T, A, B, M: PLimb; N: Int; N0: UInt32);
var
  I, J: Int;
  S, C, Bi, Q: UInt64;
begin
  for I := 0 to N - 1 do
  begin
    Bi := UInt64((B + I)^);
    C := 0;
    for J := 0 to N - 1 do
    begin
      S := UInt64((T + J)^) + UInt64((A + J)^) * Bi + C;
      (T + J)^ := UInt32(S and M32);
      C := S shr 32;
    end;
    S := UInt64((T + N)^) + C;
    (T + N)^ := UInt32(S and M32);
    (T + N + 1)^ := UInt32(S shr 32);
    Q := (UInt64(T^) * UInt64(N0)) and M32;
    S := UInt64(T^) + Q * UInt64(M^);
    C := S shr 32;
    for J := 1 to N - 1 do
    begin
      S := UInt64((T + J)^) + Q * UInt64((M + J)^) + C;
      (T + J - 1)^ := UInt32(S and M32);
      C := S shr 32;
    end;
    S := UInt64((T + N)^) + C;
    (T + N - 1)^ := UInt32(S and M32);
    (T + N)^ := UInt32(UInt64((T + N + 1)^) + (S shr 32));
  end;
end;

{ Big-endian bytes into N limbs; False when the value needs more limbs. }
function BytesToLimbs(const ABytes: string; R: PLimb; N: Int): Boolean;
var
  I, K, Len: Int;
  B: UInt32;
begin
  for I := 0 to N - 1 do
    (R + I)^ := 0;
  Len := Length(ABytes);
  Result := True;
  for I := 0 to Len - 1 do
  begin
    B := UInt32(Byte(ABytes[I]));
    K := Len - 1 - I;   { byte position from the least significant end }
    if K >= 4 * N then
    begin
      if B <> 0 then
        Result := False;
    end
    else
      (R + K div 4)^ := (R + K div 4)^ or (B shl (8 * (K mod 4)));
  end;
end;

{ N limbs as ALen big-endian bytes (the value must fit). }
function LimbsToBytes(A: PLimb; N, ALen: Int): string;
var
  I, K: Int;
  P: PByte;
begin
  SetLength(Result, ALen);
  P := Pointer(Result);
  for I := 0 to ALen - 1 do
  begin
    K := ALen - 1 - I;
    if K < 4 * N then
      (P + I)^ := Byte(((A + K div 4)^ shr (8 * (K mod 4))) and $FF)
    else
      (P + I)^ := 0;
  end;
end;

function CompareBytesVartime(const A, B: string): Int;
var
  SA, SB: string;
  I: Int;
begin
  SA := StripLeadingZeros(A);
  SB := StripLeadingZeros(B);
  if Length(SA) <> Length(SB) then
  begin
    if Length(SA) < Length(SB) then
      Exit(-1);
    Exit(1);
  end;
  for I := 0 to Length(SA) - 1 do
    if Byte(SA[I]) <> Byte(SB[I]) then
    begin
      if Byte(SA[I]) < Byte(SB[I]) then
        Exit(-1);
      Exit(1);
    end;
  Result := 0;
end;

function StripLeadingZeros(const ABytes: string): string;
var
  I: Int;
begin
  I := 0;
  while (I < Length(ABytes)) and (Byte(ABytes[I]) = 0) do
    I := I + 1;
  Result := Copy(ABytes, I, Length(ABytes) - I);
end;

{ ---- TMontgomeryModulus ------------------------------------------------- }

constructor TMontgomeryModulus.Create(const AModulusBE: string);
var
  M: string;
  I, Top: Int;
  Inv: UInt32;
  Two, Acc: TLimbArray;
  ExpBE: string;
  Borrow: Int;
  B: Int;
begin
  inherited Create();
  M := StripLeadingZeros(AModulusBE);
  if Length(M) = 0 then
    raise ECryptoError.Create('Montgomery modulus is zero');
  if (Byte(M[Length(M) - 1]) and 1) = 0 then
    raise ECryptoError.Create('Montgomery modulus must be odd');
  if (Length(M) = 1) and (Byte(M[0]) = 1) then
    raise ECryptoError.Create('Montgomery modulus must be greater than 1');
  FByteLen := Length(M);
  FN := (FByteLen + 3) div 4;
  if FN > MONT_MAX_LIMBS then
    raise ECryptoError.Create('Montgomery modulus is wider than 8192 bits');
  Top := Byte(M[0]);
  FBits := 8 * (FByteLen - 1);
  while Top > 0 do
  begin
    FBits := FBits + 1;
    Top := Top shr 1;
  end;
  SetLength(FM, FN);
  BytesToLimbs(M, @FM[0], FN);

  { -m^-1 mod 2^32 by Newton's iteration: each step doubles the correct
    low bits, and m0 is its own inverse mod 8 }
  Inv := FM[0];
  for I := 0 to 4 do
    Inv := UInt32((UInt64(Inv) * ((2 - UInt64(FM[0]) * UInt64(Inv)) and M32)) and M32);
  FN0 := UInt32(0) - Inv;

  { R mod m: 2^(bits - 1) is below m, then double up to 2^(32N) }
  SetLength(FR1, FN);
  FR1[(FBits - 1) div 32] := UInt32(1) shl ((FBits - 1) mod 32);
  for I := FBits - 1 to 32 * FN - 1 do
    Self.AddP(@FR1[0], @FR1[0], @FR1[0]);
  { R^2 mod m: the Montgomery form of 2 (2R mod m) raised to 32N, which
    is the Montgomery form of 2^(32N) = R }
  SetLength(Two, FN);
  Self.AddP(@Two[0], @FR1[0], @FR1[0]);
  SetLength(Acc, 1);
  Acc[0] := UInt32(32 * FN);
  ExpBE := LimbsToBytes(@Acc[0], 1, 4);
  SetLength(FR2, FN);
  Self.PowP(@FR2[0], @Two[0], ExpBE);
  SetLength(FR3, FN);
  Self.MulP(@FR3[0], @FR2[0], @FR2[0]);

  { m - 2, the Fermat inverse exponent }
  FInvExpBE := Copy(M, 0, Length(M));
  Borrow := 2;
  I := Length(FInvExpBE) - 1;
  while (Borrow > 0) and (I >= 0) do
  begin
    B := Byte(FInvExpBE[I]) - Borrow;
    if B < 0 then
    begin
      FInvExpBE[I] := Byte(B + 256);
      Borrow := 1;
    end
    else
    begin
      FInvExpBE[I] := Byte(B);
      Borrow := 0;
    end;
    I := I - 1;
  end;
end;

procedure TMontgomeryModulus.MontMulSmall(R, A, B: PLimb);
var
  T: TSmallScratch;
  I: Int;
begin
  for I := 0 to FN + 1 do
    T[I] := 0;
  MontMulCore(@T[0], A, B, @FM[0], FN, FN0);
  FinalSub(R, @T[0], @FM[0], FN);
end;

procedure TMontgomeryModulus.MontMulLarge(R, A, B: PLimb);
var
  T: TLargeScratch;
  I: Int;
begin
  for I := 0 to FN + 1 do
    T[I] := 0;
  MontMulCore(@T[0], A, B, @FM[0], FN, FN0);
  FinalSub(R, @T[0], @FM[0], FN);
end;

procedure TMontgomeryModulus.MulP(R, A, B: PLimb);
begin
  if FN <= FIELD_MAX_LIMBS then
    Self.MontMulSmall(R, A, B)
  else
    Self.MontMulLarge(R, A, B);
end;

{ R := A + B mod m, A and B below m; R may alias either. }
procedure TMontgomeryModulus.AddP(R, A, B: PLimb);
var
  J: Int;
  S, Carry, D, Borrow, Top: UInt64;
  Mask, V: UInt32;
begin
  { R := A + B, then subtract m unless that goes negative }
  Carry := 0;
  for J := 0 to FN - 1 do
  begin
    S := UInt64((A + J)^) + UInt64((B + J)^) + Carry;
    (R + J)^ := UInt32(S and M32);
    Carry := S shr 32;
  end;
  Borrow := 0;
  Mask := 0;
  { first pass: the borrow of R - m }
  for J := 0 to FN - 1 do
  begin
    D := UInt64((R + J)^) - UInt64(FM[J]) - Borrow;
    Borrow := D shr 63;
  end;
  Top := Carry - Borrow;
  Mask := UInt32((Top shr 63) and 1);
  Mask := UInt32(1) - Mask;
  Mask := UInt32(0) - Mask;   { all ones: subtract m }
  Borrow := 0;
  for J := 0 to FN - 1 do
  begin
    D := UInt64((R + J)^) - UInt64(FM[J] and Mask) - Borrow;
    V := UInt32(D and M32);
    (R + J)^ := V;
    Borrow := D shr 63;
  end;
end;

procedure TMontgomeryModulus.PowP(R, A: PLimb; const AExpBE: string);
var
  Acc, Base: TLimbArray;
  I, Bit, J: Int;
  Started: Boolean;
  E: Int;
begin
  SetLength(Acc, FN);
  SetLength(Base, FN);
  for J := 0 to FN - 1 do
  begin
    Acc[J] := FR1[J];
    Base[J] := (A + J)^;
  end;
  Started := False;
  for I := 0 to Length(AExpBE) - 1 do
  begin
    E := Byte(AExpBE[I]);
    for Bit := 7 downto 0 do
    begin
      if Started then
        Self.MulP(@Acc[0], @Acc[0], @Acc[0]);
      if ((E shr Bit) and 1) <> 0 then
      begin
        Self.MulP(@Acc[0], @Acc[0], @Base[0]);
        Started := True;
      end;
    end;
  end;
  for J := 0 to FN - 1 do
    (R + J)^ := Acc[J];
end;

procedure TMontgomeryModulus.Mul(var R: TFieldElement; const A, B: TFieldElement);
begin
  Self.MontMulSmall(@R[0], @A[0], @B[0]);
end;

procedure TMontgomeryModulus.Sqr(var R: TFieldElement; const A: TFieldElement);
begin
  Self.MontMulSmall(@R[0], @A[0], @A[0]);
end;

procedure TMontgomeryModulus.Add(var R: TFieldElement; const A, B: TFieldElement);
begin
  Self.AddP(@R[0], @A[0], @B[0]);
end;

procedure TMontgomeryModulus.Sub(var R: TFieldElement; const A, B: TFieldElement);
var
  J: Int;
  D, Borrow, S, Carry: UInt64;
  Mask: UInt32;
begin
  Borrow := 0;
  for J := 0 to FN - 1 do
  begin
    D := UInt64(A[J]) - UInt64(B[J]) - Borrow;
    R[J] := UInt32(D and M32);
    Borrow := D shr 63;
  end;
  { went negative: add m back }
  Mask := UInt32(0) - UInt32(Borrow);
  Carry := 0;
  for J := 0 to FN - 1 do
  begin
    S := UInt64(R[J]) + UInt64(FM[J] and Mask) + Carry;
    R[J] := UInt32(S and M32);
    Carry := S shr 32;
  end;
end;

procedure TMontgomeryModulus.Neg(var R: TFieldElement; const A: TFieldElement);
var
  Z: TFieldElement;
  J: Int;
begin
  for J := 0 to FIELD_MAX_LIMBS - 1 do
    Z[J] := 0;
  Self.Sub(R, Z, A);
end;

procedure TMontgomeryModulus.SetOne(var R: TFieldElement);
var
  J: Int;
begin
  for J := 0 to FIELD_MAX_LIMBS - 1 do
    R[J] := 0;
  for J := 0 to FN - 1 do
    R[J] := FR1[J];
end;

procedure TMontgomeryModulus.ToMont(var R: TFieldElement; const A: TFieldElement);
begin
  Self.MontMulSmall(@R[0], @A[0], @FR2[0]);
end;

procedure TMontgomeryModulus.FromMont(var R: TFieldElement; const A: TFieldElement);
var
  One: TFieldElement;
  J: Int;
begin
  for J := 1 to FIELD_MAX_LIMBS - 1 do
    One[J] := 0;
  One[0] := 1;
  Self.MontMulSmall(@R[0], @A[0], @One[0]);
end;

procedure TMontgomeryModulus.Inv(var R: TFieldElement; const A: TFieldElement);
begin
  Self.PowVartime(R, A, FInvExpBE);
end;

procedure TMontgomeryModulus.PowVartime(var R: TFieldElement; const A: TFieldElement;
  const AExpBE: string);
var
  Acc, Base: TFieldElement;
  I, Bit, E: Int;
  Started: Boolean;
begin
  Base := A;
  Self.SetOne(Acc);
  Started := False;
  for I := 0 to Length(AExpBE) - 1 do
  begin
    E := Byte(AExpBE[I]);
    for Bit := 7 downto 0 do
    begin
      if Started then
        Self.MontMulSmall(@Acc[0], @Acc[0], @Acc[0]);
      if ((E shr Bit) and 1) <> 0 then
      begin
        Self.MontMulSmall(@Acc[0], @Acc[0], @Base[0]);
        Started := True;
      end;
    end;
  end;
  R := Acc;
end;

function TMontgomeryModulus.IsZero(const A: TFieldElement): Boolean;
var
  J: Int;
  Acc: UInt32;
begin
  Acc := 0;
  for J := 0 to FN - 1 do
    Acc := Acc or A[J];
  Result := Acc = 0;
end;

function TMontgomeryModulus.Equal(const A, B: TFieldElement): Boolean;
var
  J: Int;
  Acc: UInt32;
begin
  Acc := 0;
  for J := 0 to FN - 1 do
    Acc := Acc or (A[J] xor B[J]);
  Result := Acc = 0;
end;

function TMontgomeryModulus.DecodeBE(const ABytes: string; out R: TFieldElement): Boolean;
var
  J: Int;
  D, Borrow: UInt64;
  Fits: Boolean;
begin
  for J := 0 to FIELD_MAX_LIMBS - 1 do
    R[J] := 0;
  if Length(ABytes) > FByteLen then
    Exit(False);
  Fits := BytesToLimbs(ABytes, @R[0], FN);
  { below m exactly when R - m borrows }
  Borrow := 0;
  for J := 0 to FN - 1 do
  begin
    D := UInt64(R[J]) - UInt64(FM[J]) - Borrow;
    Borrow := D shr 63;
  end;
  Result := Fits and (Borrow = 1);
  if not Result then
    for J := 0 to FIELD_MAX_LIMBS - 1 do
      R[J] := 0;
end;

function TMontgomeryModulus.EncodeBE(const A: TFieldElement): string;
begin
  Result := LimbsToBytes(@A[0], FN, FByteLen);
end;

procedure TMontgomeryModulus.ReduceBE(const ABytes: string; out R: TFieldElement);
var
  Wide: array[0..2 * FIELD_MAX_LIMBS - 1] of UInt32;
  Lo, Hi: TFieldElement;
  J: Int;
begin
  if Length(ABytes) > 8 * FN then
    raise ECryptoError.Create('value to reduce is wider than twice the modulus');
  for J := 0 to FIELD_MAX_LIMBS - 1 do
  begin
    R[J] := 0;
    Lo[J] := 0;
    Hi[J] := 0;
  end;
  BytesToLimbs(ABytes, @Wide[0], 2 * FN);
  for J := 0 to FN - 1 do
  begin
    Lo[J] := Wide[J];
    Hi[J] := Wide[FN + J];
  end;
  { Hi * R + Lo: its Montgomery form is Hi * R^3 / R + Lo * R^2 / R }
  Self.MontMulSmall(@Hi[0], @Hi[0], @FR3[0]);
  Self.MontMulSmall(@Lo[0], @Lo[0], @FR2[0]);
  Self.AddP(@Lo[0], @Lo[0], @Hi[0]);
  Self.FromMont(R, Lo);
end;

function TMontgomeryModulus.ModPowVartimeBE(const ABaseBE, AExpBE: string): string;
var
  Base, Acc, One: TLimbArray;
begin
  if CompareBytesVartime(ABaseBE, LimbsToBytes(@FM[0], FN, FByteLen)) >= 0 then
    raise ECryptoError.Create('ModPow base is not below the modulus');
  SetLength(Base, FN);
  SetLength(Acc, FN);
  SetLength(One, FN);
  BytesToLimbs(ABaseBE, @Base[0], FN);
  Self.MulP(@Base[0], @Base[0], @FR2[0]);
  Self.PowP(@Acc[0], @Base[0], AExpBE);
  One[0] := 1;
  Self.MulP(@Acc[0], @Acc[0], @One[0]);
  Result := LimbsToBytes(@Acc[0], FN, FByteLen);
end;

{ ---- constant-time byte-string arithmetic ------------------------------ }

procedure WipeLimbs(var A: TLimbArray);
var
  J: Int;
begin
  for J := 0 to Length(A) - 1 do
    A[J] := 0;
end;

procedure WipeOwnedString(var S: string);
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

{ Big-endian ABytes (at most ByteLength) into a fresh FN-limb array. }
function TMontgomeryModulus.SecretLimbs(const ABytes: string; const AWhat: string): TLimbArray;
begin
  if Length(ABytes) > FByteLen then
    raise ECryptoError.Create(AWhat + ' is wider than the modulus');
  SetLength(Result, FN);
  BytesToLimbs(ABytes, @Result[0], FN);
end;

function TMontgomeryModulus.ReduceSecretBE(const ABytes: string): string;
var
  Wide, Lo, Hi, One: TLimbArray;
  J: Int;
begin
  if Length(ABytes) > 8 * FN then
    raise ECryptoError.Create('value to reduce is wider than twice the modulus');
  SetLength(Wide, 2 * FN);
  SetLength(Lo, FN);
  SetLength(Hi, FN);
  SetLength(One, FN);
  BytesToLimbs(ABytes, @Wide[0], 2 * FN);
  for J := 0 to FN - 1 do
  begin
    Lo[J] := Wide[J];
    Hi[J] := Wide[FN + J];
  end;
  { Hi R + Lo: Montgomery form Hi R^3 / R + Lo R^2 / R; Hi < R, so the
    first product is below 2m before its final subtraction, as CIOS needs
    of operands below R }
  Self.MulP(@Hi[0], @Hi[0], @FR3[0]);
  Self.MulP(@Lo[0], @Lo[0], @FR2[0]);
  Self.AddP(@Lo[0], @Lo[0], @Hi[0]);
  One[0] := 1;
  Self.MulP(@Lo[0], @Lo[0], @One[0]);
  Result := LimbsToBytes(@Lo[0], FN, FByteLen);
  WipeLimbs(Wide);
  WipeLimbs(Lo);
  WipeLimbs(Hi);
end;

function TMontgomeryModulus.ModMulSecretBE(const A, B: string): string;
var
  LA, LB: TLimbArray;
begin
  LA := Self.SecretLimbs(A, 'ModMulSecretBE operand');
  LB := Self.SecretLimbs(B, 'ModMulSecretBE operand');
  { (A R) B / R = A B }
  Self.MulP(@LA[0], @LA[0], @FR2[0]);
  Self.MulP(@LA[0], @LA[0], @LB[0]);
  Result := LimbsToBytes(@LA[0], FN, FByteLen);
  WipeLimbs(LA);
  WipeLimbs(LB);
end;

function TMontgomeryModulus.ModAddSecretBE(const A, B: string): string;
var
  LA, LB: TLimbArray;
begin
  LA := Self.SecretLimbs(A, 'ModAddSecretBE operand');
  LB := Self.SecretLimbs(B, 'ModAddSecretBE operand');
  Self.AddP(@LA[0], @LA[0], @LB[0]);
  Result := LimbsToBytes(@LA[0], FN, FByteLen);
  WipeLimbs(LA);
  WipeLimbs(LB);
end;

function TMontgomeryModulus.ModSubSecretBE(const A, B: string): string;
var
  LA, LB: TLimbArray;
  J: Int;
  D, Borrow, S, Carry: UInt64;
  Mask: UInt32;
begin
  LA := Self.SecretLimbs(A, 'ModSubSecretBE operand');
  LB := Self.SecretLimbs(B, 'ModSubSecretBE operand');
  Borrow := 0;
  for J := 0 to FN - 1 do
  begin
    D := UInt64(LA[J]) - UInt64(LB[J]) - Borrow;
    LA[J] := UInt32(D and M32);
    Borrow := D shr 63;
  end;
  { went negative: add m back }
  Mask := UInt32((UInt64(0) - Borrow) and M32);
  Carry := 0;
  for J := 0 to FN - 1 do
  begin
    S := UInt64(LA[J]) + UInt64(FM[J] and Mask) + Carry;
    LA[J] := UInt32(S and M32);
    Carry := S shr 32;
  end;
  Result := LimbsToBytes(@LA[0], FN, FByteLen);
  WipeLimbs(LA);
  WipeLimbs(LB);
end;

function TMontgomeryModulus.ModPowSecretBE(const ABaseBE, AExpBE: string): string;
var
  Table: array[0..15] of TLimbArray;
  Acc, Sel, One: TLimbArray;
  I, J, K, Nibble, Shift: Int;
  Mask: UInt32;
  E: Int;
begin
  for K := 0 to 15 do
    SetLength(Table[K], FN);
  SetLength(Sel, FN);
  SetLength(One, FN);
  Acc := Self.SecretLimbs(ABaseBE, 'ModPowSecretBE base');
  { Table[k] = base^k in Montgomery form }
  for J := 0 to FN - 1 do
    Table[0][J] := FR1[J];
  Self.MulP(@Table[1][0], @Acc[0], @FR2[0]);
  for K := 2 to 15 do
    Self.MulP(@Table[K][0], @Table[K - 1][0], @Table[1][0]);
  for J := 0 to FN - 1 do
    Acc[J] := FR1[J];
  for I := 0 to 2 * Length(AExpBE) - 1 do
  begin
    for K := 0 to 3 do
      Self.MulP(@Acc[0], @Acc[0], @Acc[0]);
    { the window's nibble, high first; Shift is public, the byte secret }
    E := Byte(AExpBE[I div 2]);
    Shift := 4 * (1 - (I mod 2));
    Nibble := (E shr Shift) and 15;
    { Sel := Table[Nibble], reading every entry }
    for J := 0 to FN - 1 do
      Sel[J] := 0;
    for K := 0 to 15 do
    begin
      { all ones when K = Nibble: (K xor Nibble) - 1 borrows only from 0 }
      Mask := UInt32(((UInt64(K xor Nibble) - 1) shr 63) and 1);
      Mask := UInt32((UInt64(0) - UInt64(Mask)) and M32);
      for J := 0 to FN - 1 do
        Sel[J] := Sel[J] or (Table[K][J] and Mask);
    end;
    Self.MulP(@Acc[0], @Acc[0], @Sel[0]);
  end;
  One[0] := 1;
  Self.MulP(@Acc[0], @Acc[0], @One[0]);
  Result := LimbsToBytes(@Acc[0], FN, FByteLen);
  for K := 0 to 15 do
    WipeLimbs(Table[K]);
  WipeLimbs(Acc);
  WipeLimbs(Sel);
  E := 0;
  Nibble := 0;
end;

procedure TMontgomeryModulus.Wipe;
begin
  WipeLimbs(FM);
  WipeLimbs(FR1);
  WipeLimbs(FR2);
  WipeLimbs(FR3);
  WipeOwnedString(FInvExpBE);
  FN0 := 0;
end;

{ ---- DER ---------------------------------------------------------------- }

{ Reads a DER length at APos; False unless definite and minimal. }
function DerReadLength(const ADer: string; var APos: Int; out ALen: Int): Boolean;
var
  B, Count, I: Int;
begin
  Result := False;
  ALen := 0;
  if APos >= Length(ADer) then
    Exit;
  B := Byte(ADer[APos]);
  APos := APos + 1;
  if B < $80 then
  begin
    ALen := B;
    Exit(True);
  end;
  Count := B and $7F;
  { $80 is the indefinite form; more than 4 length bytes is never needed }
  if (Count = 0) or (Count > 4) or (APos + Count > Length(ADer)) then
    Exit;
  if Byte(ADer[APos]) = 0 then
    Exit;
  for I := 0 to Count - 1 do
    ALen := (ALen shl 8) or Byte(ADer[APos + I]);
  APos := APos + Count;
  { the long form only for 128 and up }
  Result := ALen >= $80;
end;

function DerReadInteger(const ADer: string; var APos: Int; AEnd: Int;
  out AValue: string): Boolean;
var
  Len: Int;
begin
  Result := False;
  AValue := '';
  if (APos >= AEnd) or (Byte(ADer[APos]) <> $02) then
    Exit;
  APos := APos + 1;
  if not DerReadLength(ADer, APos, Len) then
    Exit;
  if (Len = 0) or (APos + Len > AEnd) then
    Exit;
  { negative }
  if (Byte(ADer[APos]) and $80) <> 0 then
    Exit;
  { a leading zero only when the next byte has its top bit set }
  if (Len > 1) and (Byte(ADer[APos]) = 0) and ((Byte(ADer[APos + 1]) and $80) = 0) then
    Exit;
  AValue := StripLeadingZeros(Copy(ADer, APos, Len));
  APos := APos + Len;
  Result := True;
end;

function DerDecodeIntegerPair(const ADer: string; out A, B: string): Boolean;
var
  Pos, Len: Int;
begin
  Result := False;
  A := '';
  B := '';
  if (Length(ADer) < 2) or (Byte(ADer[0]) <> $30) then
    Exit;
  Pos := 1;
  if not DerReadLength(ADer, Pos, Len) then
    Exit;
  if Pos + Len <> Length(ADer) then
    Exit;
  if not DerReadInteger(ADer, Pos, Length(ADer), A) then
    Exit;
  if not DerReadInteger(ADer, Pos, Length(ADer), B) then
  begin
    A := '';
    Exit;
  end;
  if Pos <> Length(ADer) then
  begin
    A := '';
    B := '';
    Exit;
  end;
  Result := True;
end;

end.
