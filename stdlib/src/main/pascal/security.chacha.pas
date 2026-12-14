{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.ChaCha - ChaCha20, Poly1305 and the ChaCha20-Poly1305 AEAD
  (RFC 8439), as the TLS 1.3 suite TLS_CHACHA20_POLY1305_SHA256 uses them.

  ChaCha20 is a stream cipher: a 256-bit key, a 96-bit nonce and a 32-bit
  block counter give 64-byte blocks of keystream, XORed with the data, so
  encryption and decryption are one operation.  Poly1305 is a one-time
  authenticator: a 32-byte key must never be used for two messages.  The
  AEAD (RFC 8439 section 2.8) derives a fresh Poly1305 key from the first
  ChaCha20 block of each nonce and encrypts from block 1, so one AEAD key
  serves many messages as long as no nonce repeats under it.

    A := TChaCha20Poly1305.Create(Key);          // 32 bytes
    Sealed := A.Seal(Nonce, Header, Plain);       // ciphertext || 16-byte tag
    if A.Open(Nonce, Header, Sealed, Plain) then ...

  Decryption checks the tag, in constant time, before any plaintext is
  produced; on a mismatch the output is zeroed and the result is False.

  Constant time: ChaCha20 is only 32-bit additions, rotations by fixed
  amounts and XORs, with no table lookups and no branch on key, nonce or
  data.  Poly1305 keeps the accumulator in five 26-bit limbs in 64-bit
  words, so every product of the multiply-and-reduce is a plain 64-bit
  multiply, and the final reduction modulo 2^130 - 5 computes h - p
  unconditionally and chooses between h and h - p with an all-ones or
  all-zeros mask taken from the borrow, never with a branch.  The only
  branches are on lengths, which are public.

  Key material is wiped: TChaCha20Poly1305 zeroes its key when freed,
  TPoly1305 zeroes r, s and the accumulator when freed, and every routine
  zeroes the keystream and one-time keys it held on the stack. }

unit Security.ChaCha;

interface

uses
  SysUtils, Security.Crypto;

{ The ChaCha quarter round (RFC 8439 section 2.1) on four state words, in
  place.  Exposed for the RFC's quarter-round test vectors; the block
  function below has the rounds inlined. }
procedure ChaCha20QuarterRound(var A, B, C, D: UInt32);

{ The 64-byte ChaCha20 block (RFC 8439 section 2.3) for the 32-byte key
  AKey, block counter ACounter and 12-byte nonce ANonce.  Raises
  ECryptoError for a key or nonce of another length. }
function ChaCha20Block(const AKey: string; ACounter: UInt32;
  const ANonce: string): string;

{ ChaCha20 encryption (RFC 8439 section 2.4) of ALen bytes from ASrc into
  ADst (the same buffer, or not overlapping), starting at block ACounter;
  decryption is the same call.  Raises ECryptoError for a key other than 32
  bytes, a nonce other than 12, or a message that would run the block
  counter past 2^32 - 1. }
procedure ChaCha20XorBuf(const AKey, ANonce: string; ACounter: UInt32;
  ASrc, ADst: Pointer; ALen: Int);

{ ChaCha20XorBuf over the string AData. }
function ChaCha20Xor(const AKey, ANonce: string; ACounter: UInt32;
  const AData: string): string;

type
  { An incremental Poly1305 (RFC 8439 section 2.5) under one 32-byte
    one-time key.  Finish returns the 16-byte tag; use a new object (a new
    key) for the next message.  Destroy wipes the key and the state. }
  TPoly1305 = class
  private
    FR: array[0..4] of UInt64;     { r, clamped, in 26-bit limbs }
    FS5: array[0..4] of UInt64;    { 5 * r, limbs 1 to 4 used }
    FPad: array[0..3] of UInt64;   { s, four little-endian 32-bit words }
    FH: array[0..4] of UInt64;     { the accumulator, 26-bit limbs }
    FBuf: array[0..15] of Byte;    { a partial block }
    FBufLen: Int;
    procedure Blocks(AData: Pointer; ACount: Int; AHiBit: UInt64);
    procedure Wipe;
  public
    { AKey is the 32-byte one-time key r || s; raises ECryptoError
      otherwise. }
    constructor Create(const AKey: string);
    destructor Destroy; override;
    { Appends AData (raw bytes) to the message. }
    procedure Update(const AData: string);
    { Appends ACount bytes at ABuf to the message. }
    procedure UpdateBuf(ABuf: Pointer; ACount: Int);
    { The 16-byte tag of the message.  The object must not be used again. }
    function Finish: string;
  end;

{ The 16-byte Poly1305 tag of AData under the 32-byte one-time key AKey. }
function Poly1305(const AKey, AData: string): string;

{ The one-time Poly1305 key of the AEAD (RFC 8439 section 2.6): the first
  32 bytes of the ChaCha20 block with counter 0. }
function Poly1305KeyGen(const AKey, ANonce: string): string;

type
  { ChaCha20-Poly1305 (RFC 8439 section 2.8) with one 32-byte key, a
    12-byte nonce per message and a 16-byte tag. }
  TChaCha20Poly1305 = class
  private
    FKey: string;
    procedure ComputeTag(const ANonce, AAad: string; ACipher: Pointer;
      ALen: Int; ATag: Pointer);
  public
    { AKey must be 32 bytes, else ECryptoError. }
    constructor Create(const AKey: string);
    { Wipes the key. }
    destructor Destroy; override;
    { Encrypts ALen bytes from ASrc into ADst (the same buffer, or not
      overlapping) under ANonce and AAad, and writes the 16-byte tag to
      ATag.  ANonce must be 12 bytes, else ECryptoError. }
    procedure EncryptBuf(const ANonce, AAad: string; ASrc, ADst: Pointer;
      ALen: Int; ATag: Pointer);
    { Checks the 16-byte tag at ATag over the ALen ciphertext bytes at ASrc
      and AAad, and only if it matches decrypts them into ADst and returns
      True.  On a mismatch ADst's ALen bytes are zeroed (also when ADst is
      ASrc) and the result is False. }
    function DecryptBuf(const ANonce, AAad: string; ASrc, ADst: Pointer;
      ALen: Int; ATag: Pointer): Boolean;
    { Encrypts APlain; the ciphertext and the tag come back separately. }
    procedure Encrypt(const ANonce, AAad, APlain: string; out ACipher, ATag: string);
    { Decrypts ACipher if ATag is the right 16-byte tag; otherwise returns
      False with APlain empty. }
    function Decrypt(const ANonce, AAad, ACipher, ATag: string;
      out APlain: string): Boolean;
    { The ciphertext followed by the tag, as TLS 1.3 records carry them. }
    function Seal(const ANonce, AAad, APlain: string): string;
    { Opens what Seal made: False, with APlain empty, when ASealed is
      shorter than a tag or the tag does not match. }
    function Open(const ANonce, AAad, ASealed: string; out APlain: string): Boolean;
  end;

const
  CHACHA20_POLY1305_KEY_SIZE = 32;
  CHACHA20_POLY1305_NONCE_SIZE = 12;
  CHACHA20_POLY1305_TAG_SIZE = 16;

implementation

type
  PByte = ^Byte;
  PUInt64 = ^UInt64;

const
  MASK32 = $FFFFFFFF;
  MASK26 = $3FFFFFF;
  { RFC 8439 2.8: at most 2^32 - 1 blocks from counter 1 }
  MAX_AEAD_BYTES = Int64(274877906880);

procedure Zero(ABuf: Pointer; ACount: Int);
var
  P: PByte;
  I: Int;
begin
  P := ABuf;
  for I := 0 to ACount - 1 do
    (P + I)^ := 0;
end;

function LoadLE32(P: PByte): UInt64;
begin
  Result := UInt64(P^) or (UInt64((P + 1)^) shl 8) or (UInt64((P + 2)^) shl 16)
    or (UInt64((P + 3)^) shl 24);
end;

procedure StoreLE32(P: PByte; V: UInt64);
begin
  P^ := Byte(V and $FF);
  (P + 1)^ := Byte((V shr 8) and $FF);
  (P + 2)^ := Byte((V shr 16) and $FF);
  (P + 3)^ := Byte((V shr 24) and $FF);
end;

procedure CheckKeyNonce(const AKey, ANonce: string);
begin
  if Length(AKey) <> 32 then
    raise ECryptoError.Create('a ChaCha20 key is 32 bytes, not ' + IntToStr(Length(AKey)));
  if Length(ANonce) <> 12 then
    raise ECryptoError.Create('a ChaCha20 nonce is 12 bytes, not ' + IntToStr(Length(ANonce)));
end;

{ ---- ChaCha20 ----------------------------------------------------------- }

procedure ChaCha20QuarterRound(var A, B, C, D: UInt32);
var
  Ta, Tb, Tc, Td: UInt32;
begin
  Ta := A;
  Tb := B;
  Tc := C;
  Td := D;
  Ta := (Ta + Tb) and MASK32;
  Td := Td xor Ta;
  Td := ((Td shl 16) or (Td shr 16)) and MASK32;
  Tc := (Tc + Td) and MASK32;
  Tb := Tb xor Tc;
  Tb := ((Tb shl 12) or (Tb shr 20)) and MASK32;
  Ta := (Ta + Tb) and MASK32;
  Td := Td xor Ta;
  Td := ((Td shl 8) or (Td shr 24)) and MASK32;
  Tc := (Tc + Td) and MASK32;
  Tb := Tb xor Tc;
  Tb := ((Tb shl 7) or (Tb shr 25)) and MASK32;
  A := Ta;
  B := Tb;
  C := Tc;
  D := Td;
end;

{ The keystream block for the input state AIn (16 words: constants, key,
  counter, nonce) into AOut as eight 64-bit words, each two little-endian
  32-bit state words, so that on a little-endian CPU AOut's bytes are the
  serialised block.  20 rounds as 10 double rounds, written out with the
  state in UInt32 locals.  Each step is stored straight back into its
  32-bit local, which keeps the low 32 bits: that store is what makes an
  addition wrap modulo 2^32 and drops the bits a left shift moves past bit
  31 in a rotation, so the steps need no 'and $FFFFFFFF' (leaving it out
  makes the block about 1.4 times faster).  Only the final additions,
  which go into 64-bit words, are masked. }
procedure CoreBlock(const AIn: array of UInt32; var AOut: array of UInt64);
var
  x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15: UInt32;
  I: Int;
begin
  x0 := AIn[0]; x1 := AIn[1]; x2 := AIn[2]; x3 := AIn[3];
  x4 := AIn[4]; x5 := AIn[5]; x6 := AIn[6]; x7 := AIn[7];
  x8 := AIn[8]; x9 := AIn[9]; x10 := AIn[10]; x11 := AIn[11];
  x12 := AIn[12]; x13 := AIn[13]; x14 := AIn[14]; x15 := AIn[15];
  for I := 1 to 10 do
  begin
      (* column round *)
      x0 := (x0 + x4);
      x12 := x12 xor x0;
      x12 := ((x12 shl 16) or (x12 shr 16));
      x8 := (x8 + x12);
      x4 := x4 xor x8;
      x4 := ((x4 shl 12) or (x4 shr 20));
      x0 := (x0 + x4);
      x12 := x12 xor x0;
      x12 := ((x12 shl 8) or (x12 shr 24));
      x8 := (x8 + x12);
      x4 := x4 xor x8;
      x4 := ((x4 shl 7) or (x4 shr 25));
      x1 := (x1 + x5);
      x13 := x13 xor x1;
      x13 := ((x13 shl 16) or (x13 shr 16));
      x9 := (x9 + x13);
      x5 := x5 xor x9;
      x5 := ((x5 shl 12) or (x5 shr 20));
      x1 := (x1 + x5);
      x13 := x13 xor x1;
      x13 := ((x13 shl 8) or (x13 shr 24));
      x9 := (x9 + x13);
      x5 := x5 xor x9;
      x5 := ((x5 shl 7) or (x5 shr 25));
      x2 := (x2 + x6);
      x14 := x14 xor x2;
      x14 := ((x14 shl 16) or (x14 shr 16));
      x10 := (x10 + x14);
      x6 := x6 xor x10;
      x6 := ((x6 shl 12) or (x6 shr 20));
      x2 := (x2 + x6);
      x14 := x14 xor x2;
      x14 := ((x14 shl 8) or (x14 shr 24));
      x10 := (x10 + x14);
      x6 := x6 xor x10;
      x6 := ((x6 shl 7) or (x6 shr 25));
      x3 := (x3 + x7);
      x15 := x15 xor x3;
      x15 := ((x15 shl 16) or (x15 shr 16));
      x11 := (x11 + x15);
      x7 := x7 xor x11;
      x7 := ((x7 shl 12) or (x7 shr 20));
      x3 := (x3 + x7);
      x15 := x15 xor x3;
      x15 := ((x15 shl 8) or (x15 shr 24));
      x11 := (x11 + x15);
      x7 := x7 xor x11;
      x7 := ((x7 shl 7) or (x7 shr 25));
      (* diagonal round *)
      x0 := (x0 + x5);
      x15 := x15 xor x0;
      x15 := ((x15 shl 16) or (x15 shr 16));
      x10 := (x10 + x15);
      x5 := x5 xor x10;
      x5 := ((x5 shl 12) or (x5 shr 20));
      x0 := (x0 + x5);
      x15 := x15 xor x0;
      x15 := ((x15 shl 8) or (x15 shr 24));
      x10 := (x10 + x15);
      x5 := x5 xor x10;
      x5 := ((x5 shl 7) or (x5 shr 25));
      x1 := (x1 + x6);
      x12 := x12 xor x1;
      x12 := ((x12 shl 16) or (x12 shr 16));
      x11 := (x11 + x12);
      x6 := x6 xor x11;
      x6 := ((x6 shl 12) or (x6 shr 20));
      x1 := (x1 + x6);
      x12 := x12 xor x1;
      x12 := ((x12 shl 8) or (x12 shr 24));
      x11 := (x11 + x12);
      x6 := x6 xor x11;
      x6 := ((x6 shl 7) or (x6 shr 25));
      x2 := (x2 + x7);
      x13 := x13 xor x2;
      x13 := ((x13 shl 16) or (x13 shr 16));
      x8 := (x8 + x13);
      x7 := x7 xor x8;
      x7 := ((x7 shl 12) or (x7 shr 20));
      x2 := (x2 + x7);
      x13 := x13 xor x2;
      x13 := ((x13 shl 8) or (x13 shr 24));
      x8 := (x8 + x13);
      x7 := x7 xor x8;
      x7 := ((x7 shl 7) or (x7 shr 25));
      x3 := (x3 + x4);
      x14 := x14 xor x3;
      x14 := ((x14 shl 16) or (x14 shr 16));
      x9 := (x9 + x14);
      x4 := x4 xor x9;
      x4 := ((x4 shl 12) or (x4 shr 20));
      x3 := (x3 + x4);
      x14 := x14 xor x3;
      x14 := ((x14 shl 8) or (x14 shr 24));
      x9 := (x9 + x14);
      x4 := x4 xor x9;
      x4 := ((x4 shl 7) or (x4 shr 25));
  end;
  AOut[0] := UInt64((x0 + AIn[0]) and MASK32) or (UInt64((x1 + AIn[1]) and MASK32) shl 32);
  AOut[1] := UInt64((x2 + AIn[2]) and MASK32) or (UInt64((x3 + AIn[3]) and MASK32) shl 32);
  AOut[2] := UInt64((x4 + AIn[4]) and MASK32) or (UInt64((x5 + AIn[5]) and MASK32) shl 32);
  AOut[3] := UInt64((x6 + AIn[6]) and MASK32) or (UInt64((x7 + AIn[7]) and MASK32) shl 32);
  AOut[4] := UInt64((x8 + AIn[8]) and MASK32) or (UInt64((x9 + AIn[9]) and MASK32) shl 32);
  AOut[5] := UInt64((x10 + AIn[10]) and MASK32) or (UInt64((x11 + AIn[11]) and MASK32) shl 32);
  AOut[6] := UInt64((x12 + AIn[12]) and MASK32) or (UInt64((x13 + AIn[13]) and MASK32) shl 32);
  AOut[7] := UInt64((x14 + AIn[14]) and MASK32) or (UInt64((x15 + AIn[15]) and MASK32) shl 32);
  x0 := 0; x1 := 0; x2 := 0; x3 := 0; x4 := 0; x5 := 0; x6 := 0; x7 := 0;
  x8 := 0; x9 := 0; x10 := 0; x11 := 0; x12 := 0; x13 := 0; x14 := 0; x15 := 0;
end;

procedure InitState(var AState: array of UInt32; const AKey: string;
  ACounter: UInt32; const ANonce: string);
var
  I: Int;
begin
  AState[0] := $61707865;
  AState[1] := $3320646e;
  AState[2] := $79622d32;
  AState[3] := $6b206574;
  for I := 0 to 7 do
    AState[4 + I] := UInt32(LoadLE32(PByte(Pointer(AKey)) + 4 * I));
  AState[12] := ACounter;
  for I := 0 to 2 do
    AState[13 + I] := UInt32(LoadLE32(PByte(Pointer(ANonce)) + 4 * I));
end;

{ Serialises the keystream words little-endian into ADst (64 bytes). }
procedure StoreBlock(const AKs: array of UInt64; ADst: PByte);
var
  I, J: Int;
begin
  for I := 0 to 7 do
    for J := 0 to 7 do
      (ADst + 8 * I + J)^ := Byte((AKs[I] shr (8 * J)) and $FF);
end;

function ChaCha20Block(const AKey: string; ACounter: UInt32;
  const ANonce: string): string;
var
  St: array[0..15] of UInt32;
  Ks: array[0..7] of UInt64;
begin
  CheckKeyNonce(AKey, ANonce);
  InitState(St, AKey, ACounter, ANonce);
  CoreBlock(St, Ks);
  SetLength(Result, 64);
  StoreBlock(Ks, PByte(Pointer(Result)));
  Zero(@St, SizeOf(St));
  Zero(@Ks, SizeOf(Ks));
end;

procedure ChaCha20XorBuf(const AKey, ANonce: string; ACounter: UInt32;
  ASrc, ADst: Pointer; ALen: Int);
var
  St: array[0..15] of UInt32;
  Ks: array[0..7] of UInt64;
  Tail: array[0..63] of Byte;
  PS, PD: PByte;
  I: Int;
begin
  CheckKeyNonce(AKey, ANonce);
  if ALen < 0 then
    raise ECryptoError.Create('ChaCha20: negative length');
  { the counter of the last block must not pass 2^32 - 1 }
  if (ALen > 0) and (Int64(ACounter) + (Int64(ALen) - 1) div 64 > Int64($FFFFFFFF)) then
    raise ECryptoError.Create('ChaCha20: the message runs the block counter past 2^32 - 1');
  InitState(St, AKey, ACounter, ANonce);
  PS := ASrc;
  PD := ADst;
  while ALen >= 64 do
  begin
    CoreBlock(St, Ks);
    { unaligned 64-bit loads and stores: both targets are little-endian
      and allow them }
    for I := 0 to 7 do
      PUInt64(PD + 8 * I)^ := PUInt64(PS + 8 * I)^ xor Ks[I];
    St[12] := (St[12] + 1) and MASK32;
    PS := PS + 64;
    PD := PD + 64;
    ALen := ALen - 64;
  end;
  if ALen > 0 then
  begin
    CoreBlock(St, Ks);
    StoreBlock(Ks, @Tail[0]);
    for I := 0 to ALen - 1 do
      (PD + I)^ := (PS + I)^ xor Tail[I];
    Zero(@Tail, SizeOf(Tail));
  end;
  Zero(@St, SizeOf(St));
  Zero(@Ks, SizeOf(Ks));
end;

function ChaCha20Xor(const AKey, ANonce: string; ACounter: UInt32;
  const AData: string): string;
begin
  CheckKeyNonce(AKey, ANonce);
  Result := '';
  SetLength(Result, Length(AData));
  if Length(AData) > 0 then
    ChaCha20XorBuf(AKey, ANonce, ACounter, Pointer(AData), Pointer(Result), Length(AData))
  else
    ChaCha20XorBuf(AKey, ANonce, ACounter, nil, nil, 0);
end;

{ ---- Poly1305 ----------------------------------------------------------- }

(* The accumulator h and the key r are held in five 26-bit limbs (the
   32-bit poly1305-donna layout), each in a 64-bit word.  A limb product is
   below 2^52 and each limb of h * r is a sum of five of them, with the
   limbs that wrap past 2^130 multiplied by 5 (2^130 = 5 mod p): below
   2^52 * 5 * 5 * 2 = 2^57.4, well inside 64 bits.  There are no branches
   or table indexes on h, r, s or the message. *)

constructor TPoly1305.Create(const AKey: string);
var
  K: PByte;
begin
  inherited Create();
  if Length(AKey) <> 32 then
    raise ECryptoError.Create('a Poly1305 key is 32 bytes, not ' + IntToStr(Length(AKey)));
  K := PByte(Pointer(AKey));
  { r with the RFC 8439 2.5 clamping, split into 26-bit limbs }
  FR[0] := LoadLE32(K) and $3FFFFFF;
  FR[1] := (LoadLE32(K + 3) shr 2) and $3FFFF03;
  FR[2] := (LoadLE32(K + 6) shr 4) and $3FFC0FF;
  FR[3] := (LoadLE32(K + 9) shr 6) and $3F03FFF;
  FR[4] := (LoadLE32(K + 12) shr 8) and $00FFFFF;
  FS5[0] := 0;
  FS5[1] := FR[1] * 5;
  FS5[2] := FR[2] * 5;
  FS5[3] := FR[3] * 5;
  FS5[4] := FR[4] * 5;
  FPad[0] := LoadLE32(K + 16);
  FPad[1] := LoadLE32(K + 20);
  FPad[2] := LoadLE32(K + 24);
  FPad[3] := LoadLE32(K + 28);
  FH[0] := 0;
  FH[1] := 0;
  FH[2] := 0;
  FH[3] := 0;
  FH[4] := 0;
  FBufLen := 0;
end;

procedure TPoly1305.Wipe;
begin
  Zero(@FR, SizeOf(FR));
  Zero(@FS5, SizeOf(FS5));
  Zero(@FPad, SizeOf(FPad));
  Zero(@FH, SizeOf(FH));
  Zero(@FBuf, SizeOf(FBuf));
  FBufLen := 0;
end;

destructor TPoly1305.Destroy;
begin
  Self.Wipe();
  inherited Destroy();
end;

{ h := (h + block + AHiBit * 2^128) * r mod p, reduced only partially (the
  limbs end below 2^26 but for a small excess in h1), for ACount 16-byte
  blocks at AData.  AHiBit is 1 shl 24 for a full block (the 2^128 bit
  lands in limb 4 at bit 24) and 0 for the padded last block, which already
  carries its 1 byte. }
procedure TPoly1305.Blocks(AData: Pointer; ACount: Int; AHiBit: UInt64);
var
  P: PByte;
  H0, H1, H2, H3, H4, R0, R1, R2, R3, R4, S1, S2, S3, S4: UInt64;
  D0, D1, D2, D3, D4, C: UInt64;
  N: Int;
begin
  P := AData;
  R0 := FR[0]; R1 := FR[1]; R2 := FR[2]; R3 := FR[3]; R4 := FR[4];
  S1 := FS5[1]; S2 := FS5[2]; S3 := FS5[3]; S4 := FS5[4];
  H0 := FH[0]; H1 := FH[1]; H2 := FH[2]; H3 := FH[3]; H4 := FH[4];
  for N := 1 to ACount do
  begin
    H0 := H0 + (LoadLE32(P) and MASK26);
    H1 := H1 + ((LoadLE32(P + 3) shr 2) and MASK26);
    H2 := H2 + ((LoadLE32(P + 6) shr 4) and MASK26);
    H3 := H3 + ((LoadLE32(P + 9) shr 6) and MASK26);
    H4 := H4 + ((LoadLE32(P + 12) shr 8) or AHiBit);

    D0 := H0 * R0 + H1 * S4 + H2 * S3 + H3 * S2 + H4 * S1;
    D1 := H0 * R1 + H1 * R0 + H2 * S4 + H3 * S3 + H4 * S2;
    D2 := H0 * R2 + H1 * R1 + H2 * R0 + H3 * S4 + H4 * S3;
    D3 := H0 * R3 + H1 * R2 + H2 * R1 + H3 * R0 + H4 * S4;
    D4 := H0 * R4 + H1 * R3 + H2 * R2 + H3 * R1 + H4 * R0;

    C := D0 shr 26; H0 := D0 and MASK26;
    D1 := D1 + C; C := D1 shr 26; H1 := D1 and MASK26;
    D2 := D2 + C; C := D2 shr 26; H2 := D2 and MASK26;
    D3 := D3 + C; C := D3 shr 26; H3 := D3 and MASK26;
    D4 := D4 + C; C := D4 shr 26; H4 := D4 and MASK26;
    H0 := H0 + C * 5; C := H0 shr 26; H0 := H0 and MASK26;
    H1 := H1 + C;
    P := P + 16;
  end;
  FH[0] := H0; FH[1] := H1; FH[2] := H2; FH[3] := H3; FH[4] := H4;
  D0 := 0; D1 := 0; D2 := 0; D3 := 0; D4 := 0;
end;

procedure TPoly1305.Update(const AData: string);
begin
  if Length(AData) > 0 then
    Self.UpdateBuf(Pointer(AData), Length(AData));
end;

procedure TPoly1305.UpdateBuf(ABuf: Pointer; ACount: Int);
var
  P: PByte;
  Take, Full, I: Int;
begin
  if ACount <= 0 then
    Exit;
  P := ABuf;
  if FBufLen > 0 then
  begin
    Take := 16 - FBufLen;
    if Take > ACount then
      Take := ACount;
    for I := 0 to Take - 1 do
      FBuf[FBufLen + I] := (P + I)^;
    FBufLen := FBufLen + Take;
    P := P + Take;
    ACount := ACount - Take;
    if FBufLen < 16 then
      Exit;
    Self.Blocks(@FBuf[0], 1, UInt64(1) shl 24);
    FBufLen := 0;
  end;
  Full := ACount div 16;
  if Full > 0 then
  begin
    Self.Blocks(P, Full, UInt64(1) shl 24);
    P := P + 16 * Full;
    ACount := ACount - 16 * Full;
  end;
  for I := 0 to ACount - 1 do
    FBuf[I] := (P + I)^;
  FBufLen := ACount;
end;

function TPoly1305.Finish: string;
var
  H0, H1, H2, H3, H4, G0, G1, G2, G3, G4, C, Mask, F: UInt64;
  I: Int;
begin
  if FBufLen > 0 then
  begin
    { the last partial block: its bytes, a 1 byte, then zeros }
    FBuf[FBufLen] := 1;
    for I := FBufLen + 1 to 15 do
      FBuf[I] := 0;
    Self.Blocks(@FBuf[0], 1, 0);
    FBufLen := 0;
  end;
  H0 := FH[0]; H1 := FH[1]; H2 := FH[2]; H3 := FH[3]; H4 := FH[4];
  { carry h fully: every limb below 2^26, h below 2^130 + small }
  C := H1 shr 26; H1 := H1 and MASK26;
  H2 := H2 + C; C := H2 shr 26; H2 := H2 and MASK26;
  H3 := H3 + C; C := H3 shr 26; H3 := H3 and MASK26;
  H4 := H4 + C; C := H4 shr 26; H4 := H4 and MASK26;
  H0 := H0 + C * 5; C := H0 shr 26; H0 := H0 and MASK26;
  H1 := H1 + C;
  { g := h + 5 - 2^130, that is h - p; its top bit (as a 64-bit word) is
    the borrow, set exactly when h < p }
  G0 := H0 + 5; C := G0 shr 26; G0 := G0 and MASK26;
  G1 := H1 + C; C := G1 shr 26; G1 := G1 and MASK26;
  G2 := H2 + C; C := G2 shr 26; G2 := G2 and MASK26;
  G3 := H3 + C; C := G3 shr 26; G3 := G3 and MASK26;
  G4 := H4 + C - (UInt64(1) shl 26);
  { Mask is all ones when h >= p (no borrow: take g), else zero (take h) }
  Mask := (G4 shr 63) - 1;
  G0 := G0 and Mask; G1 := G1 and Mask; G2 := G2 and Mask;
  G3 := G3 and Mask; G4 := G4 and Mask;
  Mask := not Mask;
  H0 := (H0 and Mask) or G0;
  H1 := (H1 and Mask) or G1;
  H2 := (H2 and Mask) or G2;
  H3 := (H3 and Mask) or G3;
  H4 := (H4 and Mask) or G4;
  { h mod 2^128 as four 32-bit words, plus s, mod 2^128 }
  H0 := (H0 or (H1 shl 26)) and MASK32;
  H1 := ((H1 shr 6) or (H2 shl 20)) and MASK32;
  H2 := ((H2 shr 12) or (H3 shl 14)) and MASK32;
  H3 := ((H3 shr 18) or (H4 shl 8)) and MASK32;
  SetLength(Result, 16);
  F := H0 + FPad[0];
  StoreLE32(PByte(Pointer(Result)), F);
  F := H1 + FPad[1] + (F shr 32);
  StoreLE32(PByte(Pointer(Result)) + 4, F);
  F := H2 + FPad[2] + (F shr 32);
  StoreLE32(PByte(Pointer(Result)) + 8, F);
  F := H3 + FPad[3] + (F shr 32);
  StoreLE32(PByte(Pointer(Result)) + 12, F);
  G0 := 0; G1 := 0; G2 := 0; G3 := 0; G4 := 0;
  Self.Wipe();
end;

function Poly1305(const AKey, AData: string): string;
var
  M: TPoly1305;
begin
  M := TPoly1305.Create(AKey);
  try
    M.Update(AData);
    Result := M.Finish();
  finally
    M.Free();
  end;
end;

function Poly1305KeyGen(const AKey, ANonce: string): string;
var
  Block: string;
begin
  Block := ChaCha20Block(AKey, 0, ANonce);
  Result := Copy(Block, 0, 32);
  Zero(Pointer(Block), 64);
end;

{ ---- TChaCha20Poly1305 -------------------------------------------------- }

constructor TChaCha20Poly1305.Create(const AKey: string);
begin
  inherited Create();
  if Length(AKey) <> 32 then
    raise ECryptoError.Create('a ChaCha20-Poly1305 key is 32 bytes, not '
      + IntToStr(Length(AKey)));
  { a private copy, so wiping it cannot touch the caller's string }
  SetLength(FKey, 32);
  Move(PByte(Pointer(AKey))^, PByte(Pointer(FKey))^, 32);
end;

destructor TChaCha20Poly1305.Destroy;
begin
  if Length(FKey) > 0 then
    Zero(Pointer(FKey), Length(FKey));
  FKey := '';
  inherited Destroy();
end;

{ The tag (RFC 8439 2.8): Poly1305 under the one-time key over
  AAD || pad16 || ciphertext || pad16 || le64(len AAD) || le64(len C). }
procedure TChaCha20Poly1305.ComputeTag(const ANonce, AAad: string;
  ACipher: Pointer; ALen: Int; ATag: Pointer);
var
  OtkBlock: string;
  Otk: string;
  M: TPoly1305;
  Pad: array[0..15] of Byte;
  Lens: array[0..15] of Byte;
  T: string;
  I: Int;
begin
  OtkBlock := ChaCha20Block(FKey, 0, ANonce);
  SetLength(Otk, 32);
  Move(PByte(Pointer(OtkBlock))^, PByte(Pointer(Otk))^, 32);
  Zero(Pointer(OtkBlock), 64);
  M := TPoly1305.Create(Otk);
  Zero(Pointer(Otk), 32);
  try
    for I := 0 to 15 do
      Pad[I] := 0;
    M.Update(AAad);
    if (Length(AAad) mod 16) <> 0 then
      M.UpdateBuf(@Pad[0], 16 - Length(AAad) mod 16);
    M.UpdateBuf(ACipher, ALen);
    if (ALen mod 16) <> 0 then
      M.UpdateBuf(@Pad[0], 16 - ALen mod 16);
    for I := 0 to 7 do
    begin
      Lens[I] := Byte((UInt64(Length(AAad)) shr (8 * I)) and $FF);
      Lens[8 + I] := Byte((UInt64(ALen) shr (8 * I)) and $FF);
    end;
    M.UpdateBuf(@Lens[0], 16);
    T := M.Finish();
    Move(PByte(Pointer(T))^, PByte(ATag)^, 16);
    Zero(Pointer(T), 16);
  finally
    M.Free();
  end;
end;

procedure CheckAead(const ANonce: string; ALen: Int);
begin
  if Length(ANonce) <> 12 then
    raise ECryptoError.Create('a ChaCha20-Poly1305 nonce is 12 bytes, not '
      + IntToStr(Length(ANonce)));
  if (ALen < 0) or (Int64(ALen) > MAX_AEAD_BYTES) then
    raise ECryptoError.Create('ChaCha20-Poly1305 text length out of range');
end;

procedure TChaCha20Poly1305.EncryptBuf(const ANonce, AAad: string;
  ASrc, ADst: Pointer; ALen: Int; ATag: Pointer);
begin
  CheckAead(ANonce, ALen);
  if ALen > 0 then
    ChaCha20XorBuf(FKey, ANonce, 1, ASrc, ADst, ALen);
  Self.ComputeTag(ANonce, AAad, ADst, ALen, ATag);
end;

function TChaCha20Poly1305.DecryptBuf(const ANonce, AAad: string;
  ASrc, ADst: Pointer; ALen: Int; ATag: Pointer): Boolean;
var
  Expected, Given: string;
begin
  CheckAead(ANonce, ALen);
  SetLength(Expected, 16);
  Self.ComputeTag(ANonce, AAad, ASrc, ALen, Pointer(Expected));
  SetLength(Given, 16);
  Move(PByte(ATag)^, PByte(Pointer(Given))^, 16);
  Result := ConstantTimeEqual(Expected, Given);
  if Result then
  begin
    if ALen > 0 then
      ChaCha20XorBuf(FKey, ANonce, 1, ASrc, ADst, ALen);
  end
  else if ALen > 0 then
    Zero(ADst, ALen);
  Zero(Pointer(Expected), 16);
end;

procedure TChaCha20Poly1305.Encrypt(const ANonce, AAad, APlain: string;
  out ACipher, ATag: string);
begin
  CheckAead(ANonce, Length(APlain));
  ACipher := '';
  SetLength(ACipher, Length(APlain));
  SetLength(ATag, 16);
  Self.EncryptBuf(ANonce, AAad, Pointer(APlain), Pointer(ACipher), Length(APlain),
    Pointer(ATag));
end;

function TChaCha20Poly1305.Decrypt(const ANonce, AAad, ACipher, ATag: string;
  out APlain: string): Boolean;
begin
  CheckAead(ANonce, Length(ACipher));
  APlain := '';
  { the length of a tag is public, so this early exit leaks nothing }
  if Length(ATag) <> 16 then
    Exit(False);
  SetLength(APlain, Length(ACipher));
  Result := Self.DecryptBuf(ANonce, AAad, Pointer(ACipher), Pointer(APlain),
    Length(ACipher), Pointer(ATag));
  if not Result then
    APlain := '';
end;

function TChaCha20Poly1305.Seal(const ANonce, AAad, APlain: string): string;
var
  N: Int;
  P: PByte;
begin
  CheckAead(ANonce, Length(APlain));
  N := Length(APlain);
  SetLength(Result, N + 16);
  P := Pointer(Result);
  Self.EncryptBuf(ANonce, AAad, Pointer(APlain), P, N, P + N);
end;

function TChaCha20Poly1305.Open(const ANonce, AAad, ASealed: string;
  out APlain: string): Boolean;
var
  N: Int;
  P: PByte;
begin
  APlain := '';
  N := Length(ASealed) - 16;
  if N < 0 then
    Exit(False);
  SetLength(APlain, N);
  P := Pointer(ASealed);
  Result := Self.DecryptBuf(ANonce, AAad, P, Pointer(APlain), N, P + N);
  if not Result then
    APlain := '';
end;

end.
