{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X25519 - X25519 Diffie-Hellman (RFC 7748) on Curve25519, the
  key exchange TLS 1.3 uses by default (the x25519 group).

  A private key is 32 random bytes; its public key is X25519(private, 9);
  two parties that exchange public keys compute the same shared secret,
  X25519(own private, peer public):

    K := TX25519KeyPair.Create();                 // random private key
    Send(K.PublicKey);
    if not K.SharedSecret(PeerPublic, Shared) then
      Abort;                                       // all-zero secret

  A peer public key that is a point of small order gives the all-zero
  shared secret whatever the private key; RFC 7748 section 6.1 and RFC 8446
  section 7.4.2 require that result to be rejected, which SharedSecret
  does by returning False.  X25519ScalarMult is the bare function of
  RFC 7748 section 5 and returns the zeros, for the RFC's test vectors.

  Constant time: the scalar multiplication is the Montgomery ladder of RFC
  7748 section 5, which does the same field operations for every scalar
  bit; the two ladder points are exchanged with a masked conditional swap
  (mask := 0 - bit; t := mask and (a xor b); a := a xor t; b := b xor t),
  never a branch.  The field elements of GF(2^255 - 19) are ten limbs of 26
  and 25 bits alternately in 64-bit words, so every limb product is an
  ordinary 64-bit multiply; carries are shifts and masks; the inversion is
  Fermat's a^(p - 2) by a fixed chain of 254 squarings and 11 multiplies;
  and the final reduction to the canonical value subtracts p under a mask
  computed from a carry chain.  No branch or memory index depends on the
  private key, the peer's point or any intermediate; the only branches are
  the loop bounds and the length checks, which are public.

  Private keys and every field element and scalar copy on the stack are
  zeroed after use, and TX25519KeyPair zeroes its private key when freed. }

unit Security.X25519;

interface

uses
  SysUtils, Security.Crypto;

const
  X25519_KEY_SIZE = 32;

{ The X25519 function of RFC 7748 section 5: the scalar AScalar (32 bytes,
  clamped here) times the point with u-coordinate AU (32 bytes, its top
  bit ignored, a value from p to 2^255 - 1 taken modulo p), as 32 bytes.
  The result is all zeros for a point of small order.  Raises ECryptoError
  when either argument is not 32 bytes. }
function X25519ScalarMult(const AScalar, AU: string): string;

{ The public key of the 32-byte private key APrivateKey: X25519(private, 9). }
function X25519PublicKey(const APrivateKey: string): string;

{ The shared secret X25519(APrivateKey, APeerPublicKey) in AShared, and
  True; or, when it is all zeros (the peer sent a point of small order),
  False with AShared empty, as RFC 7748 section 6.1 and RFC 8446 section
  7.4.2 require.  The test is over the whole value, not byte by byte. }
function X25519SharedSecret(const APrivateKey, APeerPublicKey: string;
  out AShared: string): Boolean;

{ A new key pair: 32 bytes from the operating system's CSPRNG
  (Security.Random) as the private key, and its public key. }
procedure X25519GenerateKeyPair(out APrivateKey, APublicKey: string);

type
  { An X25519 key pair whose private key is wiped when the object is
    freed. }
  TX25519KeyPair = class
  private
    FPrivate: string;
    FPublic: string;
  public
    { A new random key pair. }
    constructor Create;
    { The key pair of the 32-byte private key APrivateKey (copied). }
    constructor CreateFromPrivateKey(const APrivateKey: string);
    { Zeroes the private key. }
    destructor Destroy; override;
    { X25519SharedSecret with this private key. }
    function SharedSecret(const APeerPublicKey: string; out AShared: string): Boolean;
    { The 32-byte public key, to send to the peer. }
    property PublicKey: string read FPublic;
  end;

implementation

uses
  Security.Random;

type
  PByte = ^Byte;
  { a field element: limb i holds bits from ceil(25.5 i), 26 bits wide for
    even i and 25 for odd i }
  TFe = array[0..9] of UInt64;

const
  M26 = $3FFFFFF;
  M25 = $1FFFFFF;

procedure Zero(ABuf: Pointer; ACount: Int);
var
  P: PByte;
  I: Int;
begin
  P := ABuf;
  for I := 0 to ACount - 1 do
    (P + I)^ := 0;
end;

{ Carries the limbs of H back below 2^26 / 2^25, the excess of limb 9
  wrapping into limb 0 with a factor 19 (2^255 = 19 mod p).  Afterwards
  limb 1 may exceed 2^25 by a little; every other limb is within its width. }
procedure FeCarry(var H: TFe);
var
  c: UInt64;
begin
  c := H[0] shr 26; H[0] := H[0] and M26; H[1] := H[1] + c;
  c := H[1] shr 25; H[1] := H[1] and M25; H[2] := H[2] + c;
  c := H[2] shr 26; H[2] := H[2] and M26; H[3] := H[3] + c;
  c := H[3] shr 25; H[3] := H[3] and M25; H[4] := H[4] + c;
  c := H[4] shr 26; H[4] := H[4] and M26; H[5] := H[5] + c;
  c := H[5] shr 25; H[5] := H[5] and M25; H[6] := H[6] + c;
  c := H[6] shr 26; H[6] := H[6] and M26; H[7] := H[7] + c;
  c := H[7] shr 25; H[7] := H[7] and M25; H[8] := H[8] + c;
  c := H[8] shr 26; H[8] := H[8] and M26; H[9] := H[9] + c;
  c := H[9] shr 25; H[9] := H[9] and M25; H[0] := H[0] + c * 19;
  c := H[0] shr 26; H[0] := H[0] and M26; H[1] := H[1] + c;
end;

procedure FeAdd(var H: TFe; const F, G: TFe);
var
  I: Int;
begin
  for I := 0 to 9 do
    H[I] := F[I] + G[I];
  FeCarry(H);
end;

{ H := F - G, computed as F + 2p - G so that no limb goes negative: the
  limbs of 2p (2^27 - 38, then 2^26 - 2 and 2^27 - 2 alternately) exceed
  those of any carried G. }
procedure FeSub(var H: TFe; const F, G: TFe);
var
  I: Int;
begin
  H[0] := F[0] + $7FFFFDA - G[0];
  for I := 1 to 9 do
  begin
    if (I and 1) = 1 then
      H[I] := F[I] + $3FFFFFE - G[I]
    else
      H[I] := F[I] + $7FFFFFE - G[I];
  end;
  FeCarry(H);
end;

{ H := F * 121665, the curve constant a24 = (486662 - 2) / 4 of RFC 7748. }
procedure FeMul121665(var H: TFe; const F: TFe);
var
  I: Int;
begin
  for I := 0 to 9 do
    H[I] := F[I] * 121665;
  FeCarry(H);
end;

{ Swaps F and G when ASwap is 1 and leaves them when it is 0, with the same
  instructions either way. }
procedure FeCSwap(var F, G: TFe; ASwap: UInt64);
var
  Mask, T: UInt64;
  I: Int;
begin
  Mask := 0 - ASwap;
  for I := 0 to 9 do
  begin
    T := Mask and (F[I] xor G[I]);
    F[I] := F[I] xor T;
    G[I] := G[I] xor T;
  end;
end;

{ H := F * G mod p.  H may be F or G.  Schoolbook in the 2^25.5 radix:
  a product of two odd limbs (both at odd half-bit offsets) counts twice,
  and a product past 2^255 wraps with a factor 19 (2^255 = 19 mod p).
  The operand limbs are below 2^26 (2^25 for odd limbs, with a small excess
  in limb 1 after a carry), so each term is below 2^57 and each sum of ten
  below 2^61: no 64-bit overflow. }
procedure FeMul(var H: TFe; const F, G: TFe);
var
  f0, f1, f2, f3, f4, f5, f6, f7, f8, f9: UInt64;
  g0, g1, g2, g3, g4, g5, g6, g7, g8, g9: UInt64;
  f1_2, f3_2, f5_2, f7_2, f9_2: UInt64;
  g1_19, g2_19, g3_19, g4_19, g5_19, g6_19, g7_19, g8_19, g9_19: UInt64;
  h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, c: UInt64;
begin
  f0 := F[0];
  f1 := F[1];
  f2 := F[2];
  f3 := F[3];
  f4 := F[4];
  f5 := F[5];
  f6 := F[6];
  f7 := F[7];
  f8 := F[8];
  f9 := F[9];
  g0 := G[0];
  g1 := G[1];
  g2 := G[2];
  g3 := G[3];
  g4 := G[4];
  g5 := G[5];
  g6 := G[6];
  g7 := G[7];
  g8 := G[8];
  g9 := G[9];
  f1_2 := 2 * f1;
  f3_2 := 2 * f3;
  f5_2 := 2 * f5;
  f7_2 := 2 * f7;
  f9_2 := 2 * f9;
  g1_19 := 19 * g1;
  g2_19 := 19 * g2;
  g3_19 := 19 * g3;
  g4_19 := 19 * g4;
  g5_19 := 19 * g5;
  g6_19 := 19 * g6;
  g7_19 := 19 * g7;
  g8_19 := 19 * g8;
  g9_19 := 19 * g9;
  h0 := f0 * g0 + f1_2 * g9_19 + f2 * g8_19 + f3_2 * g7_19 + f4 * g6_19
    + f5_2 * g5_19 + f6 * g4_19 + f7_2 * g3_19 + f8 * g2_19 + f9_2 * g1_19;
  h1 := f0 * g1 + f1 * g0 + f2 * g9_19 + f3 * g8_19 + f4 * g7_19 + f5 * g6_19
    + f6 * g5_19 + f7 * g4_19 + f8 * g3_19 + f9 * g2_19;
  h2 := f0 * g2 + f1_2 * g1 + f2 * g0 + f3_2 * g9_19 + f4 * g8_19
    + f5_2 * g7_19 + f6 * g6_19 + f7_2 * g5_19 + f8 * g4_19 + f9_2 * g3_19;
  h3 := f0 * g3 + f1 * g2 + f2 * g1 + f3 * g0 + f4 * g9_19 + f5 * g8_19
    + f6 * g7_19 + f7 * g6_19 + f8 * g5_19 + f9 * g4_19;
  h4 := f0 * g4 + f1_2 * g3 + f2 * g2 + f3_2 * g1 + f4 * g0 + f5_2 * g9_19
    + f6 * g8_19 + f7_2 * g7_19 + f8 * g6_19 + f9_2 * g5_19;
  h5 := f0 * g5 + f1 * g4 + f2 * g3 + f3 * g2 + f4 * g1 + f5 * g0 + f6 * g9_19
    + f7 * g8_19 + f8 * g7_19 + f9 * g6_19;
  h6 := f0 * g6 + f1_2 * g5 + f2 * g4 + f3_2 * g3 + f4 * g2 + f5_2 * g1
    + f6 * g0 + f7_2 * g9_19 + f8 * g8_19 + f9_2 * g7_19;
  h7 := f0 * g7 + f1 * g6 + f2 * g5 + f3 * g4 + f4 * g3 + f5 * g2 + f6 * g1
    + f7 * g0 + f8 * g9_19 + f9 * g8_19;
  h8 := f0 * g8 + f1_2 * g7 + f2 * g6 + f3_2 * g5 + f4 * g4 + f5_2 * g3
    + f6 * g2 + f7_2 * g1 + f8 * g0 + f9_2 * g9_19;
  h9 := f0 * g9 + f1 * g8 + f2 * g7 + f3 * g6 + f4 * g5 + f5 * g4 + f6 * g3
    + f7 * g2 + f8 * g1 + f9 * g0;
  { carry: limbs back below 2^26 / 2^25, the excess of limb 9 wrapping
    into limb 0 with a factor 19 }
  c := h0 shr 26; h0 := h0 and M26; h1 := h1 + c;
  c := h1 shr 25; h1 := h1 and M25; h2 := h2 + c;
  c := h2 shr 26; h2 := h2 and M26; h3 := h3 + c;
  c := h3 shr 25; h3 := h3 and M25; h4 := h4 + c;
  c := h4 shr 26; h4 := h4 and M26; h5 := h5 + c;
  c := h5 shr 25; h5 := h5 and M25; h6 := h6 + c;
  c := h6 shr 26; h6 := h6 and M26; h7 := h7 + c;
  c := h7 shr 25; h7 := h7 and M25; h8 := h8 + c;
  c := h8 shr 26; h8 := h8 and M26; h9 := h9 + c;
  c := h9 shr 25; h9 := h9 and M25; h0 := h0 + c * 19;
  c := h0 shr 26; h0 := h0 and M26; h1 := h1 + c;
  H[0] := h0; H[1] := h1; H[2] := h2; H[3] := h3; H[4] := h4;
  H[5] := h5; H[6] := h6; H[7] := h7; H[8] := h8; H[9] := h9;
end;

{ H := F * F mod p, the products of FeMul with each cross term taken
  once and doubled. }
procedure FeSq(var H: TFe; const F: TFe);
var
  f0, f1, f2, f3, f4, f5, f6, f7, f8, f9: UInt64;
  f0_2, f1_2, f2_2, f3_2, f4_2, f5_2, f6_2, f7_2, f8_2, f9_2: UInt64;
  f5_19, f6_19, f7_19, f8_19, f9_19: UInt64;
  h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, c: UInt64;
begin
  f0 := F[0];
  f1 := F[1];
  f2 := F[2];
  f3 := F[3];
  f4 := F[4];
  f5 := F[5];
  f6 := F[6];
  f7 := F[7];
  f8 := F[8];
  f9 := F[9];
  f0_2 := 2 * f0;
  f1_2 := 2 * f1;
  f2_2 := 2 * f2;
  f3_2 := 2 * f3;
  f4_2 := 2 * f4;
  f5_2 := 2 * f5;
  f6_2 := 2 * f6;
  f7_2 := 2 * f7;
  f8_2 := 2 * f8;
  f9_2 := 2 * f9;
  f5_19 := 19 * f5;
  f6_19 := 19 * f6;
  f7_19 := 19 * f7;
  f8_19 := 19 * f8;
  f9_19 := 19 * f9;
  h0 := f0 * f0 + f1_2 * f9_19 * 2 + f2_2 * f8_19 + f3_2 * f7_19 * 2
    + f4_2 * f6_19 + f5_2 * f5_19;
  h1 := f0_2 * f1 + f2_2 * f9_19 + f3_2 * f8_19 + f4_2 * f7_19 + f5_2 * f6_19;
  h2 := f0_2 * f2 + f1_2 * f1 + f3_2 * f9_19 * 2 + f4_2 * f8_19
    + f5_2 * f7_19 * 2 + f6 * f6_19;
  h3 := f0_2 * f3 + f1_2 * f2 + f4_2 * f9_19 + f5_2 * f8_19 + f6_2 * f7_19;
  h4 := f0_2 * f4 + f1_2 * f3 * 2 + f2 * f2 + f5_2 * f9_19 * 2 + f6_2 * f8_19
    + f7_2 * f7_19;
  h5 := f0_2 * f5 + f1_2 * f4 + f2_2 * f3 + f6_2 * f9_19 + f7_2 * f8_19;
  h6 := f0_2 * f6 + f1_2 * f5 * 2 + f2_2 * f4 + f3_2 * f3 + f7_2 * f9_19 * 2
    + f8 * f8_19;
  h7 := f0_2 * f7 + f1_2 * f6 + f2_2 * f5 + f3_2 * f4 + f8_2 * f9_19;
  h8 := f0_2 * f8 + f1_2 * f7 * 2 + f2_2 * f6 + f3_2 * f5 * 2 + f4 * f4
    + f9_2 * f9_19;
  h9 := f0_2 * f9 + f1_2 * f8 + f2_2 * f7 + f3_2 * f6 + f4_2 * f5;
  { carry: limbs back below 2^26 / 2^25, the excess of limb 9 wrapping
    into limb 0 with a factor 19 }
  c := h0 shr 26; h0 := h0 and M26; h1 := h1 + c;
  c := h1 shr 25; h1 := h1 and M25; h2 := h2 + c;
  c := h2 shr 26; h2 := h2 and M26; h3 := h3 + c;
  c := h3 shr 25; h3 := h3 and M25; h4 := h4 + c;
  c := h4 shr 26; h4 := h4 and M26; h5 := h5 + c;
  c := h5 shr 25; h5 := h5 and M25; h6 := h6 + c;
  c := h6 shr 26; h6 := h6 and M26; h7 := h7 + c;
  c := h7 shr 25; h7 := h7 and M25; h8 := h8 + c;
  c := h8 shr 26; h8 := h8 and M26; h9 := h9 + c;
  c := h9 shr 25; h9 := h9 and M25; h0 := h0 + c * 19;
  c := h0 shr 26; h0 := h0 and M26; h1 := h1 + c;
  H[0] := h0; H[1] := h1; H[2] := h2; H[3] := h3; H[4] := h4;
  H[5] := h5; H[6] := h6; H[7] := h7; H[8] := h8; H[9] := h9;
end;

{ H := F^(2^N) for N >= 1. }
procedure FeSqN(var H: TFe; const F: TFe; N: Int);
var
  I: Int;
begin
  FeSq(H, F);
  for I := 2 to N do
    FeSq(H, H);
end;

{ H := F^(p - 2) = 1 / F (0 for F = 0): the fixed addition chain of the
  ref10 implementation, 254 squarings and 11 multiplications. }
procedure FeInvert(var H: TFe; const F: TFe);
var
  Z2, Z9, Z11, Z5, Z10, Z20, Z50, Z100, T: TFe;
begin
  FeSq(Z2, F);                  (* 2 *)
  FeSqN(T, Z2, 2);              (* 8 *)
  FeMul(Z9, T, F);              (* 9 *)
  FeMul(Z11, Z9, Z2);           (* 11 *)
  FeSq(T, Z11);                 (* 22 *)
  FeMul(Z5, T, Z9);             (* 2^5 - 1 *)
  FeSqN(T, Z5, 5);
  FeMul(Z10, T, Z5);            (* 2^10 - 1 *)
  FeSqN(T, Z10, 10);
  FeMul(Z20, T, Z10);           (* 2^20 - 1 *)
  FeSqN(T, Z20, 20);
  FeMul(T, T, Z20);             (* 2^40 - 1 *)
  FeSqN(T, T, 10);
  FeMul(Z50, T, Z10);           (* 2^50 - 1 *)
  FeSqN(T, Z50, 50);
  FeMul(Z100, T, Z50);          (* 2^100 - 1 *)
  FeSqN(T, Z100, 100);
  FeMul(T, T, Z100);            (* 2^200 - 1 *)
  FeSqN(T, T, 50);
  FeMul(T, T, Z50);             (* 2^250 - 1 *)
  FeSqN(T, T, 5);               (* 2^255 - 2^5 *)
  FeMul(H, T, Z11);             (* 2^255 - 21 = p - 2 *)
  Zero(@Z2, SizeOf(Z2));
  Zero(@Z9, SizeOf(Z9));
  Zero(@Z11, SizeOf(Z11));
  Zero(@Z5, SizeOf(Z5));
  Zero(@Z10, SizeOf(Z10));
  Zero(@Z20, SizeOf(Z20));
  Zero(@Z50, SizeOf(Z50));
  Zero(@Z100, SizeOf(Z100));
  Zero(@T, SizeOf(T));
end;

{ Bits AOff .. AOff + AWidth - 1 of the little-endian 256-bit number AW. }
function Bits(const AW: array of UInt64; AOff, AWidth: Int): UInt64;
var
  W, S: Int;
begin
  W := AOff div 64;
  S := AOff mod 64;
  Result := AW[W] shr S;
  if (S + AWidth > 64) and (S > 0) then
    Result := Result or (AW[W + 1] shl (64 - S));
  Result := Result and ((UInt64(1) shl AWidth) - 1);
end;

const
  LIMB_OFFSET: array[0..9] of Int = (0, 26, 51, 77, 102, 128, 153, 179, 204, 230);

{ The u-coordinate in the 32 bytes at P, little-endian, with the top bit
  masked off (RFC 7748 section 5).  A value of p or more is kept as it is:
  it is reduced by the arithmetic. }
procedure FeFromBytes(var H: TFe; P: PByte);
var
  W: array[0..3] of UInt64;
  I, J: Int;
begin
  for I := 0 to 3 do
  begin
    W[I] := 0;
    for J := 7 downto 0 do
      W[I] := (W[I] shl 8) or UInt64((P + 8 * I + J)^);
  end;
  W[3] := W[3] and $7FFFFFFFFFFFFFFF;
  for I := 0 to 9 do
  begin
    if (I and 1) = 0 then
      H[I] := Bits(W, LIMB_OFFSET[I], 26)
    else
      H[I] := Bits(W, LIMB_OFFSET[I], 25);
  end;
  Zero(@W, SizeOf(W));
end;

{ The canonical encoding of F (fully reduced modulo p), 32 bytes at P. }
procedure FeToBytes(P: PByte; const F: TFe);
var
  H: TFe;
  W: array[0..3] of UInt64;
  Q, c: UInt64;
  I, Off, Wd, S: Int;
begin
  H := F;
  FeCarry(H);
  (* h is now below 2p.  q := floor((h + 19) / 2^255), which is 1 exactly
     when h >= p, by a carry chain over the limbs. *)
  Q := (H[0] + 19) shr 26;
  Q := (H[1] + Q) shr 25;
  Q := (H[2] + Q) shr 26;
  Q := (H[3] + Q) shr 25;
  Q := (H[4] + Q) shr 26;
  Q := (H[5] + Q) shr 25;
  Q := (H[6] + Q) shr 26;
  Q := (H[7] + Q) shr 25;
  Q := (H[8] + Q) shr 26;
  Q := (H[9] + Q) shr 25;
  { h - q p = h + 19 q - 2^255 q: add 19 q, carry without wrapping, and
    drop bit 255 }
  H[0] := H[0] + 19 * Q;
  c := H[0] shr 26; H[0] := H[0] and M26; H[1] := H[1] + c;
  c := H[1] shr 25; H[1] := H[1] and M25; H[2] := H[2] + c;
  c := H[2] shr 26; H[2] := H[2] and M26; H[3] := H[3] + c;
  c := H[3] shr 25; H[3] := H[3] and M25; H[4] := H[4] + c;
  c := H[4] shr 26; H[4] := H[4] and M26; H[5] := H[5] + c;
  c := H[5] shr 25; H[5] := H[5] and M25; H[6] := H[6] + c;
  c := H[6] shr 26; H[6] := H[6] and M26; H[7] := H[7] + c;
  c := H[7] shr 25; H[7] := H[7] and M25; H[8] := H[8] + c;
  c := H[8] shr 26; H[8] := H[8] and M26; H[9] := H[9] + c;
  H[9] := H[9] and M25;
  for I := 0 to 3 do
    W[I] := 0;
  for I := 0 to 9 do
  begin
    Off := LIMB_OFFSET[I];
    Wd := Off div 64;
    S := Off mod 64;
    W[Wd] := W[Wd] or (H[I] shl S);
    if (S > 0) and (S + 26 > 64) then
      W[Wd + 1] := W[Wd + 1] or (H[I] shr (64 - S));
  end;
  for I := 0 to 3 do
    for S := 0 to 7 do
      (P + 8 * I + S)^ := Byte((W[I] shr (8 * S)) and $FF);
  Q := 0;
  c := 0;
  Zero(@H, SizeOf(H));
  Zero(@W, SizeOf(W));
end;

{ X25519 (RFC 7748 section 5) into AOut (32 bytes) from the 32-byte scalar
  at AScalar and u-coordinate at AU. }
procedure ScalarMult(AOut, AScalar, AU: PByte);
var
  K: array[0..31] of Byte;
  X1, X2, Z2, X3, Z3, A, AA, B, BB, E, C, D, DA, CB, T: TFe;
  Swap, Bit: UInt64;
  I, Pos: Int;
begin
  for I := 0 to 31 do
    K[I] := (AScalar + I)^;
  { clamping: a multiple of the cofactor 8, bit 254 set, bit 255 clear }
  K[0] := K[0] and 248;
  K[31] := (K[31] and 127) or 64;
  FeFromBytes(X1, AU);
  for I := 0 to 9 do
  begin
    X2[I] := 0;
    Z2[I] := 0;
    Z3[I] := 0;
  end;
  X2[0] := 1;
  Z3[0] := 1;
  X3 := X1;
  Swap := 0;
  for Pos := 254 downto 0 do
  begin
    { the scalar bit is read at a public position }
    Bit := (UInt64(K[Pos shr 3]) shr (Pos and 7)) and 1;
    Swap := Swap xor Bit;
    FeCSwap(X2, X3, Swap);
    FeCSwap(Z2, Z3, Swap);
    Swap := Bit;
    FeAdd(A, X2, Z2);
    FeSq(AA, A);
    FeSub(B, X2, Z2);
    FeSq(BB, B);
    FeSub(E, AA, BB);
    FeAdd(C, X3, Z3);
    FeSub(D, X3, Z3);
    FeMul(DA, D, A);
    FeMul(CB, C, B);
    FeAdd(T, DA, CB);
    FeSq(X3, T);
    FeSub(T, DA, CB);
    FeSq(T, T);
    FeMul(Z3, X1, T);
    FeMul(X2, AA, BB);
    FeMul121665(T, E);
    FeAdd(T, AA, T);
    FeMul(Z2, E, T);
  end;
  FeCSwap(X2, X3, Swap);
  FeCSwap(Z2, Z3, Swap);
  FeInvert(T, Z2);
  FeMul(X2, X2, T);
  FeToBytes(AOut, X2);
  Swap := 0;
  Bit := 0;
  Zero(@K, SizeOf(K));
  Zero(@X1, SizeOf(X1)); Zero(@X2, SizeOf(X2)); Zero(@Z2, SizeOf(Z2));
  Zero(@X3, SizeOf(X3)); Zero(@Z3, SizeOf(Z3)); Zero(@A, SizeOf(A));
  Zero(@AA, SizeOf(AA)); Zero(@B, SizeOf(B)); Zero(@BB, SizeOf(BB));
  Zero(@E, SizeOf(E)); Zero(@C, SizeOf(C)); Zero(@D, SizeOf(D));
  Zero(@DA, SizeOf(DA)); Zero(@CB, SizeOf(CB)); Zero(@T, SizeOf(T));
end;

procedure CheckSize(const AWhat, AValue: string);
begin
  if Length(AValue) <> X25519_KEY_SIZE then
    raise ECryptoError.Create(Format('X25519: the %s is 32 bytes, not %d',
      [AWhat, Length(AValue)]));
end;

function X25519ScalarMult(const AScalar, AU: string): string;
begin
  CheckSize('scalar', AScalar);
  CheckSize('u-coordinate', AU);
  SetLength(Result, 32);
  ScalarMult(PByte(Pointer(Result)), PByte(Pointer(AScalar)), PByte(Pointer(AU)));
end;

function X25519PublicKey(const APrivateKey: string): string;
var
  Base: array[0..31] of Byte;
  I: Int;
begin
  CheckSize('private key', APrivateKey);
  for I := 0 to 31 do
    Base[I] := 0;
  Base[0] := 9;
  SetLength(Result, 32);
  ScalarMult(PByte(Pointer(Result)), PByte(Pointer(APrivateKey)), @Base[0]);
end;

function X25519SharedSecret(const APrivateKey, APeerPublicKey: string;
  out AShared: string): Boolean;
var
  Acc: UInt64;
  I: Int;
begin
  AShared := X25519ScalarMult(APrivateKey, APeerPublicKey);
  { OR every byte together: no early exit on the first non-zero byte }
  Acc := 0;
  for I := 0 to 31 do
    Acc := Acc or UInt64(Byte(AShared[I]));
  Result := Acc <> 0;
  if not Result then
    AShared := '';
end;

procedure X25519GenerateKeyPair(out APrivateKey, APublicKey: string);
begin
  APrivateKey := RandomBytes(32);
  APublicKey := X25519PublicKey(APrivateKey);
end;

{ ---- TX25519KeyPair ----------------------------------------------------- }

constructor TX25519KeyPair.Create;
begin
  inherited Create();
  FPrivate := RandomBytes(32);
  FPublic := X25519PublicKey(FPrivate);
end;

constructor TX25519KeyPair.CreateFromPrivateKey(const APrivateKey: string);
begin
  inherited Create();
  CheckSize('private key', APrivateKey);
  { a private copy, so wiping it cannot touch the caller's string }
  SetLength(FPrivate, 32);
  Move(PByte(Pointer(APrivateKey))^, PByte(Pointer(FPrivate))^, 32);
  FPublic := X25519PublicKey(FPrivate);
end;

destructor TX25519KeyPair.Destroy;
begin
  if Length(FPrivate) > 0 then
    Zero(Pointer(FPrivate), Length(FPrivate));
  FPrivate := '';
  inherited Destroy();
end;

function TX25519KeyPair.SharedSecret(const APeerPublicKey: string;
  out AShared: string): Boolean;
begin
  Result := X25519SharedSecret(FPrivate, APeerPublicKey, AShared);
end;

end.
