{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Gcm - AES-GCM (NIST SP 800-38D), authenticated encryption with
  associated data, as TLS 1.3 uses it.

  Encryption takes a key, an IV (nonce), the plaintext and additional
  authenticated data (AAD: data that is authenticated but not encrypted,
  such as a record header) and gives the ciphertext, the plaintext's
  length, and a tag.  Decryption checks the tag before it releases any
  plaintext: on a mismatch it returns False and no plaintext (the output
  buffer is zeroed).  The tag is compared in constant time.

  The IV must never repeat under one key: a repeated IV gives away the XOR
  of the two plaintexts and lets an attacker forge tags.  Use the 12-byte
  (96-bit) IV the specification recommends, built from a counter or a
  random source; any other non-empty length is accepted and hashed into
  the initial counter (SP 800-38D 7.1).

  Tags are 16 bytes by default; 15, 14, 13, 12, 8 and 4 are accepted
  (SP 800-38D 5.2.1.2), with the limits that appendix C places on the
  short ones left to the caller.  A t-byte tag is the first t bytes of the
  full one, so the tag length must be fixed for a key by the protocol, not
  taken from a received message: every decrypting routine takes the length
  as a parameter (16 when omitted) and Decrypt rejects a tag of any other
  length.

  GHASH runs on the CPU's carry-less multiply (PCLMULQDQ, or PMULL on
  arm64) where there is one, and otherwise on a constant-time software
  multiply (BearSSL's ghash_ctmul64: integer multiplies with holes, no
  table indexed by the hash key or the data).

    G := TAesGcm.Create(Key);                    // 16, 24 or 32 bytes
    Sealed := G.Seal(Nonce, Header, Plain);       // ciphertext || tag
    if G.Open(Nonce, Header, Sealed, Plain) then ...

  The AES keys and the hash key H are wiped when the object is freed. }

unit Security.Gcm;

interface

uses
  SysUtils, Security.Aes;

type
  { AES-GCM with one key. }
  TAesGcm = class
  private
    FAes: TAes;
    { H = E(K, 0^128) as two big-endian halves: FH1 is bytes 0..7 }
    FH: array[0..1] of UInt64;
    FHwGhash: Boolean;
    procedure Ghash(var AY: array of UInt64; AData: Pointer; ALen: Int);
    procedure DeriveJ0(const AIV: string; AJ0: Pointer);
    procedure Gctr(AICB: Pointer; ASrc, ADst: Pointer; ALen: Int);
    procedure ComputeTag(AJ0: Pointer; const AAad: string; ACipher: Pointer;
      ALen: Int; ATag: Pointer);
  public
    { AKey is an AES key: 16, 24 or 32 bytes (raises EAesError otherwise).
      AImpl picks the AES and GHASH implementations alike. }
    constructor Create(const AKey: string; AImpl: TAesImplementation = aiAuto);
    { Wipes the hash key. }
    destructor Destroy; override;
    { Encrypts ALen bytes from ASrc into ADst (the same buffer, or not
      overlapping) under AIV and AAad, and writes the ATagLen-byte tag to
      ATag. }
    procedure EncryptBuf(const AIV, AAad: string; ASrc, ADst: Pointer;
      ALen: Int; ATag: Pointer; ATagLen: Int = 16);
    { Checks the ATagLen-byte tag at ATag over the ALen ciphertext bytes at
      ASrc and AAad, and only if it matches decrypts them into ADst and
      returns True.  On a mismatch ADst's ALen bytes are zeroed (also when
      ADst is ASrc) and the result is False. }
    function DecryptBuf(const AIV, AAad: string; ASrc, ADst: Pointer;
      ALen: Int; ATag: Pointer; ATagLen: Int = 16): Boolean;
    { Encrypts APlain; the ciphertext and the ATagLen-byte tag come back
      separately. }
    procedure Encrypt(const AIV, AAad, APlain: string; out ACipher, ATag: string;
      ATagLen: Int = 16);
    { Decrypts ACipher if ATag is the right ATagLen-byte tag; otherwise
      returns False with APlain empty.  A tag of any other length is
      rejected: a t-byte GCM tag is a prefix of the full one, so taking the
      length from the tag would let a forger send a short tag. }
    function Decrypt(const AIV, AAad, ACipher, ATag: string;
      out APlain: string; ATagLen: Int = 16): Boolean;
    { The ciphertext followed by the tag, as TLS 1.3 records carry them. }
    function Seal(const AIV, AAad, APlain: string; ATagLen: Int = 16): string;
    { Opens what Seal made: False, with APlain empty, when ASealed is
      shorter than the tag or the tag does not match. }
    function Open(const AIV, AAad, ASealed: string; out APlain: string;
      ATagLen: Int = 16): Boolean;
    { True when AES runs on the CPU's AES instructions. }
    function UsesHardwareAes: Boolean;
    { True when GHASH runs on the CPU's carry-less multiply. }
    function UsesHardwareGhash: Boolean;
  end;

implementation

uses
  Security.Crypto;

type
  PByte = ^Byte;

const
  { counter blocks encrypted in one call }
  CHUNK = 32;
  { SP 800-38D 5.2.1.1: at most 2^39 - 256 bits of plaintext }
  MAX_TEXT_BYTES = (Int64(1) shl 36) - 32;

{ ---- GHASH -------------------------------------------------------------- }

{ The hash state Y and key H are 128-bit field elements held as two 64-bit
  halves, each the big-endian reading of 8 bytes: index 1 is bytes 0..7,
  index 0 bytes 8..15.  In that form a carry-less product of the halves,
  shifted left by one bit and reduced modulo x^128 + x^7 + x^2 + x + 1 in
  the reflected order, is the GCM product -- the same reduction in the
  hardware and the software paths. }

{$IFDEF CPUX86_64}

{ GHASH over ABlocks 16-byte blocks at AData with PCLMULQDQ: for each,
  Y := (Y xor block) * H.  rdi = Y (2 words), rsi = H (2 words), rdx =
  data, rcx = block count.  The four 64x64 products are taken in xmm, the
  shift and reduction in general registers. }
procedure GhashClmul(AY, AH, AData: Pointer; ABlocks: Int); assembler; nostackframe;
asm
    testq %rcx, %rcx
    jz .Lghx_done
    movq (%rdi), %r8
    movq 8(%rdi), %r9
    movq (%rsi), %rax
    movq %rax, %xmm4
    movq 8(%rsi), %rax
    movq %rax, %xmm5
.Lghx_loop:
    movq (%rdx), %rax
    bswapq %rax
    xorq %rax, %r9
    movq 8(%rdx), %rax
    bswapq %rax
    xorq %rax, %r8
    movq %r8, %xmm0
    movq %r9, %xmm1
    movdqa %xmm0, %xmm2
    pclmulqdq $0x00, %xmm4, %xmm2
    movdqa %xmm1, %xmm3
    pclmulqdq $0x00, %xmm5, %xmm3
    movdqa %xmm0, %xmm6
    pclmulqdq $0x00, %xmm5, %xmm6
    pclmulqdq $0x00, %xmm4, %xmm1
    pxor %xmm1, %xmm6
    movq %xmm2, %r8
    pshufd $0x4E, %xmm2, %xmm2
    movq %xmm2, %r9
    movq %xmm3, %r10
    pshufd $0x4E, %xmm3, %xmm3
    movq %xmm3, %r11
    movq %xmm6, %rax
    xorq %rax, %r9
    pshufd $0x4E, %xmm6, %xmm6
    movq %xmm6, %rax
    xorq %rax, %r10
    movq %r10, %rsi
    shrq $63, %rsi
    shlq $1, %r11
    orq %rsi, %r11
    movq %r9, %rsi
    shrq $63, %rsi
    shlq $1, %r10
    orq %rsi, %r10
    movq %r8, %rsi
    shrq $63, %rsi
    shlq $1, %r9
    orq %rsi, %r9
    shlq $1, %r8
    xorq %r8, %r10
    movq %r8, %rax
    shrq $1, %rax
    xorq %rax, %r10
    movq %r8, %rax
    shrq $2, %rax
    xorq %rax, %r10
    movq %r8, %rax
    shrq $7, %rax
    xorq %rax, %r10
    movq %r8, %rax
    shlq $63, %rax
    xorq %rax, %r9
    movq %r8, %rax
    shlq $62, %rax
    xorq %rax, %r9
    movq %r8, %rax
    shlq $57, %rax
    xorq %rax, %r9
    xorq %r9, %r11
    movq %r9, %rax
    shrq $1, %rax
    xorq %rax, %r11
    movq %r9, %rax
    shrq $2, %rax
    xorq %rax, %r11
    movq %r9, %rax
    shrq $7, %rax
    xorq %rax, %r11
    movq %r9, %rax
    shlq $63, %rax
    xorq %rax, %r10
    movq %r9, %rax
    shlq $62, %rax
    xorq %rax, %r10
    movq %r9, %rax
    shlq $57, %rax
    xorq %rax, %r10
    movq %r10, %r8
    movq %r11, %r9
    addq $16, %rdx
    decq %rcx
    jnz .Lghx_loop
    movq %r8, (%rdi)
    movq %r9, 8(%rdi)
    pxor %xmm0, %xmm0
    pxor %xmm1, %xmm1
    pxor %xmm2, %xmm2
    pxor %xmm3, %xmm3
    pxor %xmm4, %xmm4
    pxor %xmm5, %xmm5
    pxor %xmm6, %xmm6
.Lghx_done:
    ret
end;

{$ELSE}

{ GHASH with PMULL, as GhashClmul.  x0 = Y, x1 = H, x2 = data, x3 = block
  count.  H stays in v16/v17 (caller-saved); the shift and reduction run in
  general registers. }
procedure GhashClmul(AY, AH, AData: Pointer; ABlocks: Int); assembler; nostackframe;
asm
    cbz x3, .Lgha_done
    ldp x4, x5, [x0]
    ldr d16, [x1]
    ldr d17, [x1, #8]
.Lgha_loop:
    ldp x6, x7, [x2], #16
    rev x6, x6
    rev x7, x7
    eor x5, x5, x6
    eor x4, x4, x7
    fmov d0, x4
    fmov d1, x5
    pmull v2.1q, v0.1d, v16.1d
    pmull v3.1q, v1.1d, v17.1d
    pmull v4.1q, v0.1d, v17.1d
    pmull v5.1q, v1.1d, v16.1d
    eor v4.16b, v4.16b, v5.16b
    mov x8, v2.d[0]
    mov x9, v2.d[1]
    mov x10, v3.d[0]
    mov x11, v3.d[1]
    mov x12, v4.d[0]
    eor x9, x9, x12
    mov x12, v4.d[1]
    eor x10, x10, x12
    lsr x12, x10, #63
    lsl x11, x11, #1
    orr x11, x11, x12
    lsr x12, x9, #63
    lsl x10, x10, #1
    orr x10, x10, x12
    lsr x12, x8, #63
    lsl x9, x9, #1
    orr x9, x9, x12
    lsl x8, x8, #1
    eor x10, x10, x8
    lsr x12, x8, #1
    eor x10, x10, x12
    lsr x12, x8, #2
    eor x10, x10, x12
    lsr x12, x8, #7
    eor x10, x10, x12
    lsl x12, x8, #63
    eor x9, x9, x12
    lsl x12, x8, #62
    eor x9, x9, x12
    lsl x12, x8, #57
    eor x9, x9, x12
    eor x11, x11, x9
    lsr x12, x9, #1
    eor x11, x11, x12
    lsr x12, x9, #2
    eor x11, x11, x12
    lsr x12, x9, #7
    eor x11, x11, x12
    lsl x12, x9, #63
    eor x10, x10, x12
    lsl x12, x9, #62
    eor x10, x10, x12
    lsl x12, x9, #57
    eor x10, x10, x12
    mov x4, x10
    mov x5, x11
    subs x3, x3, #1
    b.ne .Lgha_loop
    stp x4, x5, [x0]
    eor v0.16b, v0.16b, v0.16b
    eor v1.16b, v1.16b, v1.16b
    eor v2.16b, v2.16b, v2.16b
    eor v3.16b, v3.16b, v3.16b
    eor v4.16b, v4.16b, v4.16b
    eor v5.16b, v5.16b, v5.16b
    eor v16.16b, v16.16b, v16.16b
    eor v17.16b, v17.16b, v17.16b
.Lgha_done:
    ret
end;

{$ENDIF}

{ The carry-less product of X and Y, low 64 bits, from ordinary integer
  multiplies: each operand is split into four with holes of three bits
  between the bits kept, so the carries of a multiply land in the holes
  and are masked off (BearSSL's bmul64).  Integer multiply is constant
  time on the CPUs Blaise targets. }
function BMul64(X, Y: UInt64): UInt64;
var
  x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3: UInt64;
begin
  x0 := X and $1111111111111111;
  x1 := X and $2222222222222222;
  x2 := X and $4444444444444444;
  x3 := X and $8888888888888888;
  y0 := Y and $1111111111111111;
  y1 := Y and $2222222222222222;
  y2 := Y and $4444444444444444;
  y3 := Y and $8888888888888888;
  z0 := (x0 * y0) xor (x1 * y3) xor (x2 * y2) xor (x3 * y1);
  z1 := (x0 * y1) xor (x1 * y0) xor (x2 * y3) xor (x3 * y2);
  z2 := (x0 * y2) xor (x1 * y1) xor (x2 * y0) xor (x3 * y3);
  z3 := (x0 * y3) xor (x1 * y2) xor (x2 * y1) xor (x3 * y0);
  z0 := z0 and $1111111111111111;
  z1 := z1 and $2222222222222222;
  z2 := z2 and $4444444444444444;
  z3 := z3 and $8888888888888888;
  Result := z0 or z1 or z2 or z3;
end;

{ The bit reversal of a 64-bit word. }
function Rev64(X: UInt64): UInt64;
begin
  X := ((X and $5555555555555555) shl 1) or ((X shr 1) and $5555555555555555);
  X := ((X and $3333333333333333) shl 2) or ((X shr 2) and $3333333333333333);
  X := ((X and $0F0F0F0F0F0F0F0F) shl 4) or ((X shr 4) and $0F0F0F0F0F0F0F0F);
  X := ((X and $00FF00FF00FF00FF) shl 8) or ((X shr 8) and $00FF00FF00FF00FF);
  X := ((X and $0000FFFF0000FFFF) shl 16) or ((X shr 16) and $0000FFFF0000FFFF);
  Result := (X shl 32) or (X shr 32);
end;

function LoadBE64(P: PByte): UInt64;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to 7 do
    Result := (Result shl 8) or (P + I)^;
end;

procedure StoreBE64(P: PByte; V: UInt64);
var
  I: Int;
begin
  for I := 7 downto 0 do
  begin
    (P + I)^ := Byte(V and $FF);
    V := V shr 8;
  end;
end;

{ GHASH in software over ABlocks blocks, as BearSSL's br_ghash_ctmul64: the
  high halves of the products come from multiplying the bit-reversed
  operands (Karatsuba: three products for each half). }
procedure GhashSoft(var AY: array of UInt64; const AH: array of UInt64;
  AData: PByte; ABlocks: Int);
var
  y0, y1, h0, h1, h2, h0r, h1r, h2r: UInt64;
  y0r, y1r, y2, y2r: UInt64;
  z0, z1, z2, z0h, z1h, z2h: UInt64;
  v0, v1, v2, v3: UInt64;
begin
  y0 := AY[0];
  y1 := AY[1];
  h0 := AH[0];
  h1 := AH[1];
  h0r := Rev64(h0);
  h1r := Rev64(h1);
  h2 := h0 xor h1;
  h2r := h0r xor h1r;
  while ABlocks > 0 do
  begin
    y1 := y1 xor LoadBE64(AData);
    y0 := y0 xor LoadBE64(AData + 8);
    AData := AData + 16;
    ABlocks := ABlocks - 1;

    y0r := Rev64(y0);
    y1r := Rev64(y1);
    y2 := y0 xor y1;
    y2r := y0r xor y1r;

    z0 := BMul64(y0, h0);
    z1 := BMul64(y1, h1);
    z2 := BMul64(y2, h2);
    z0h := BMul64(y0r, h0r);
    z1h := BMul64(y1r, h1r);
    z2h := BMul64(y2r, h2r);
    z2 := z2 xor z0 xor z1;
    z2h := z2h xor z0h xor z1h;
    z0h := Rev64(z0h) shr 1;
    z1h := Rev64(z1h) shr 1;
    z2h := Rev64(z2h) shr 1;

    v0 := z0;
    v1 := z0h xor z2;
    v2 := z1 xor z2h;
    v3 := z1h;

    v3 := (v3 shl 1) or (v2 shr 63);
    v2 := (v2 shl 1) or (v1 shr 63);
    v1 := (v1 shl 1) or (v0 shr 63);
    v0 := v0 shl 1;

    v2 := v2 xor v0 xor (v0 shr 1) xor (v0 shr 2) xor (v0 shr 7);
    v1 := v1 xor (v0 shl 63) xor (v0 shl 62) xor (v0 shl 57);
    v3 := v3 xor v1 xor (v1 shr 1) xor (v1 shr 2) xor (v1 shr 7);
    v2 := v2 xor (v1 shl 63) xor (v1 shl 62) xor (v1 shl 57);

    y0 := v2;
    y1 := v3;
  end;
  AY[0] := y0;
  AY[1] := y1;
  h0 := 0;
  h1 := 0;
  h2 := 0;
  h0r := 0;
  h1r := 0;
  h2r := 0;
end;

{ ---- TAesGcm ------------------------------------------------------------ }

constructor TAesGcm.Create(const AKey: string; AImpl: TAesImplementation = aiAuto);
var
  Z: array[0..15] of Byte;
  I: Int;
begin
  inherited Create();
  FAes := TAes.Create(AKey, AImpl);
  case AImpl of
    aiSoftware: FHwGhash := False;
    aiHardware:
      begin
        if not ClmulHardwareAvailable() then
          raise EAesError.Create('this CPU has no carry-less multiply');
        FHwGhash := True;
      end;
  else
    FHwGhash := ClmulHardwareAvailable();
  end;
  for I := 0 to 15 do
    Z[I] := 0;
  FAes.EncryptBlocks(@Z[0], @Z[0], 1);
  FH[1] := LoadBE64(@Z[0]);
  FH[0] := LoadBE64(@Z[8]);
  WipeBytes(@Z, SizeOf(Z));
end;

destructor TAesGcm.Destroy;
begin
  WipeBytes(@FH, SizeOf(FH));
  inherited Destroy();
end;

function TAesGcm.UsesHardwareAes: Boolean;
begin
  Result := FAes.UsesHardware;
end;

function TAesGcm.UsesHardwareGhash: Boolean;
begin
  Result := FHwGhash;
end;

{ Y := GHASH_H(Y, data), the data padded with zeros to whole blocks. }
procedure TAesGcm.Ghash(var AY: array of UInt64; AData: Pointer; ALen: Int);
var
  Full: Int;
  Last: array[0..15] of Byte;
  I: Int;
begin
  Full := ALen div 16;
  if Full > 0 then
  begin
    if FHwGhash then
      GhashClmul(@AY[0], @FH[0], AData, Full)
    else
      GhashSoft(AY, FH, AData, Full);
  end;
  if (ALen mod 16) <> 0 then
  begin
    for I := 0 to 15 do
      Last[I] := 0;
    Move((PByte(AData) + 16 * Full)^, Last[0], ALen mod 16);
    if FHwGhash then
      GhashClmul(@AY[0], @FH[0], @Last[0], 1)
    else
      GhashSoft(AY, FH, @Last[0], 1);
    WipeBytes(@Last, SizeOf(Last));
  end;
end;

{ The pre-counter block J0 (SP 800-38D 7.1 step 2): IV || 0^31 || 1 for a
  96-bit IV, otherwise GHASH(IV, zero-padded || 0^64 || [len(IV)]_64). }
procedure TAesGcm.DeriveJ0(const AIV: string; AJ0: Pointer);
var
  Y: array[0..1] of UInt64;
  LenBlk: array[0..15] of Byte;
  P: PByte;
  I: Int;
begin
  if Length(AIV) = 0 then
    raise EAesError.Create('a GCM IV must not be empty');
  P := AJ0;
  if Length(AIV) = 12 then
  begin
    Move(PByte(Pointer(AIV))^, P^, 12);
    (P + 12)^ := 0;
    (P + 13)^ := 0;
    (P + 14)^ := 0;
    (P + 15)^ := 1;
    Exit;
  end;
  Y[0] := 0;
  Y[1] := 0;
  Ghash(Y, Pointer(AIV), Length(AIV));
  for I := 0 to 7 do
    LenBlk[I] := 0;
  StoreBE64(@LenBlk[8], UInt64(Length(AIV)) * 8);
  Ghash(Y, @LenBlk[0], 16);
  StoreBE64(P, Y[1]);
  StoreBE64(P + 8, Y[0]);
  WipeBytes(@Y, SizeOf(Y));
end;

{ GCTR (SP 800-38D 6.5): XORs ALen bytes from ASrc into ADst with the
  encryptions of AICB, inc32(AICB), ...  The counter is the last four
  bytes, big-endian, modulo 2^32. }
procedure TAesGcm.Gctr(AICB: Pointer; ASrc, ADst: Pointer; ALen: Int);
var
  Ctr: array[0..CHUNK * 16 - 1] of Byte;
  CB: array[0..15] of Byte;
  C: UInt64;
  PS, PD: PByte;
  N, Blocks, I, J, Bytes: Int;
begin
  Move(PByte(AICB)^, CB[0], 16);
  C := (UInt64(CB[12]) shl 24) or (UInt64(CB[13]) shl 16)
    or (UInt64(CB[14]) shl 8) or UInt64(CB[15]);
  PS := ASrc;
  PD := ADst;
  while ALen > 0 do
  begin
    Blocks := (ALen + 15) div 16;
    N := Blocks;
    if N > CHUNK then
      N := CHUNK;
    for I := 0 to N - 1 do
    begin
      for J := 0 to 11 do
        Ctr[16 * I + J] := CB[J];
      Ctr[16 * I + 12] := Byte((C shr 24) and $FF);
      Ctr[16 * I + 13] := Byte((C shr 16) and $FF);
      Ctr[16 * I + 14] := Byte((C shr 8) and $FF);
      Ctr[16 * I + 15] := Byte(C and $FF);
      C := (C + 1) and $FFFFFFFF;
    end;
    FAes.EncryptBlocks(@Ctr[0], @Ctr[0], N);
    Bytes := 16 * N;
    if Bytes > ALen then
      Bytes := ALen;
    for I := 0 to Bytes - 1 do
      (PD + I)^ := (PS + I)^ xor Ctr[I];
    PS := PS + Bytes;
    PD := PD + Bytes;
    ALen := ALen - Bytes;
  end;
  C := 0;
  WipeBytes(@Ctr, SizeOf(Ctr));
  WipeBytes(@CB, SizeOf(CB));
end;

{ The full 16-byte tag (SP 800-38D 7.1 steps 5-6):
  GCTR(J0, GHASH(A || C || [len(A)]_64 || [len(C)]_64)). }
procedure TAesGcm.ComputeTag(AJ0: Pointer; const AAad: string; ACipher: Pointer;
  ALen: Int; ATag: Pointer);
var
  Y: array[0..1] of UInt64;
  LenBlk, S: array[0..15] of Byte;
begin
  Y[0] := 0;
  Y[1] := 0;
  if Length(AAad) > 0 then
    Ghash(Y, Pointer(AAad), Length(AAad));
  if ALen > 0 then
    Ghash(Y, ACipher, ALen);
  StoreBE64(@LenBlk[0], UInt64(Length(AAad)) * 8);
  StoreBE64(@LenBlk[8], UInt64(ALen) * 8);
  Ghash(Y, @LenBlk[0], 16);
  StoreBE64(@S[0], Y[1]);
  StoreBE64(@S[8], Y[0]);
  Gctr(AJ0, @S[0], ATag, 16);
  WipeBytes(@Y, SizeOf(Y));
  WipeBytes(@S, SizeOf(S));
end;

procedure CheckLengths(ALen, ATagLen: Int);
begin
  if (ALen < 0) or (Int64(ALen) > MAX_TEXT_BYTES) then
    raise EAesError.Create('GCM text length out of range');
  if not ((ATagLen >= 12) and (ATagLen <= 16)) and (ATagLen <> 8)
     and (ATagLen <> 4) then
    raise EAesError.Create('a GCM tag is 16, 15, 14, 13, 12, 8 or 4 bytes, not '
      + IntToStr(ATagLen));
end;

{ J0 + 1 in the last four bytes, the first counter block for the text. }
procedure Inc32(ASrc, ADst: PByte);
var
  C: UInt64;
  I: Int;
begin
  for I := 0 to 11 do
    (ADst + I)^ := (ASrc + I)^;
  C := (UInt64((ASrc + 12)^) shl 24) or (UInt64((ASrc + 13)^) shl 16)
    or (UInt64((ASrc + 14)^) shl 8) or UInt64((ASrc + 15)^);
  C := (C + 1) and $FFFFFFFF;
  (ADst + 12)^ := Byte((C shr 24) and $FF);
  (ADst + 13)^ := Byte((C shr 16) and $FF);
  (ADst + 14)^ := Byte((C shr 8) and $FF);
  (ADst + 15)^ := Byte(C and $FF);
end;

procedure TAesGcm.EncryptBuf(const AIV, AAad: string; ASrc, ADst: Pointer;
  ALen: Int; ATag: Pointer; ATagLen: Int = 16);
var
  J0, Ctr1, Tag: array[0..15] of Byte;
begin
  CheckLengths(ALen, ATagLen);
  DeriveJ0(AIV, @J0[0]);
  Inc32(@J0[0], @Ctr1[0]);
  if ALen > 0 then
    Gctr(@Ctr1[0], ASrc, ADst, ALen);
  ComputeTag(@J0[0], AAad, ADst, ALen, @Tag[0]);
  Move(Tag[0], PByte(ATag)^, ATagLen);
  WipeBytes(@J0, SizeOf(J0));
  WipeBytes(@Ctr1, SizeOf(Ctr1));
  WipeBytes(@Tag, SizeOf(Tag));
end;

function TAesGcm.DecryptBuf(const AIV, AAad: string; ASrc, ADst: Pointer;
  ALen: Int; ATag: Pointer; ATagLen: Int = 16): Boolean;
var
  J0, Ctr1, Tag: array[0..15] of Byte;
  Expected, Given: string;
begin
  CheckLengths(ALen, ATagLen);
  DeriveJ0(AIV, @J0[0]);
  ComputeTag(@J0[0], AAad, ASrc, ALen, @Tag[0]);
  SetLength(Expected, ATagLen);
  Move(Tag[0], PByte(Pointer(Expected))^, ATagLen);
  SetLength(Given, ATagLen);
  Move(PByte(ATag)^, PByte(Pointer(Given))^, ATagLen);
  Result := ConstantTimeEqual(Expected, Given);
  if Result then
  begin
    Inc32(@J0[0], @Ctr1[0]);
    if ALen > 0 then
      Gctr(@Ctr1[0], ASrc, ADst, ALen);
  end
  else if ALen > 0 then
    WipeBytes(ADst, ALen);
  WipeString(Expected);
  WipeString(Given);
  WipeBytes(@J0, SizeOf(J0));
  WipeBytes(@Ctr1, SizeOf(Ctr1));
  WipeBytes(@Tag, SizeOf(Tag));
end;

procedure TAesGcm.Encrypt(const AIV, AAad, APlain: string; out ACipher, ATag: string;
  ATagLen: Int = 16);
begin
  CheckLengths(Length(APlain), ATagLen);
  ACipher := '';
  SetLength(ACipher, Length(APlain));
  SetLength(ATag, ATagLen);
  EncryptBuf(AIV, AAad, Pointer(APlain), Pointer(ACipher), Length(APlain),
    Pointer(ATag), ATagLen);
end;

function TAesGcm.Decrypt(const AIV, AAad, ACipher, ATag: string;
  out APlain: string; ATagLen: Int = 16): Boolean;
begin
  CheckLengths(Length(ACipher), ATagLen);
  APlain := '';
  { the length of a tag is public, so this early exit leaks nothing }
  if Length(ATag) <> ATagLen then
    Exit(False);
  SetLength(APlain, Length(ACipher));
  Result := DecryptBuf(AIV, AAad, Pointer(ACipher), Pointer(APlain),
    Length(ACipher), Pointer(ATag), Length(ATag));
  if not Result then
    APlain := '';
end;

function TAesGcm.Seal(const AIV, AAad, APlain: string; ATagLen: Int = 16): string;
var
  N: Int;
  P: PByte;
begin
  CheckLengths(Length(APlain), ATagLen);
  N := Length(APlain);
  SetLength(Result, N + ATagLen);
  P := Pointer(Result);
  EncryptBuf(AIV, AAad, Pointer(APlain), P, N, P + N, ATagLen);
end;

function TAesGcm.Open(const AIV, AAad, ASealed: string; out APlain: string;
  ATagLen: Int = 16): Boolean;
var
  N: Int;
  P: PByte;
begin
  APlain := '';
  CheckLengths(0, ATagLen);
  N := Length(ASealed) - ATagLen;
  if N < 0 then
    Exit(False);
  SetLength(APlain, N);
  P := Pointer(ASealed);
  Result := DecryptBuf(AIV, AAad, P, Pointer(APlain), N, P + N, ATagLen);
  if not Result then
    APlain := '';
end;

end.
