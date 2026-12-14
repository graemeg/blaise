{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Aes - the AES block cipher (FIPS-197), AES-128, AES-192 and
  AES-256, encrypt and decrypt.

  TAes is the raw block function: it turns one 16-byte block into another.
  On its own that is ECB, which leaks equal blocks and is almost never what
  an application wants; use a mode built on it instead, such as AES-XTS
  (Security.Xts) for storage or AES-GCM (Security.Gcm) for messages.

  Two implementations sit behind the class, and both are constant-time:
  neither branches on, nor indexes a table with, the key or the data.

    * Hardware: AES-NI on x86-64 (detected with CPUID) and the ARMv8 AES
      instructions on arm64 (FEAT_AES, detected through sysctl on macOS).
    * Software: the 64-bit bitsliced design of BearSSL's aes_ct64 (Thomas
      Pornin), whose S-box is the Boyar-Peralta circuit.  It runs four
      blocks at once on eight 64-bit words and uses no lookup table at all.
      It is the fallback where the CPU has no AES instructions.

  The key schedule always runs in software (on the bitsliced S-box), so the
  two paths share it; only the rounds run on the AES instructions.

  Byte data travels in strings of raw bytes, as elsewhere in the stdlib;
  the Buf forms take a pointer and a block count instead, for work in place
  on a caller's buffer (a database page, say) without a copy.

    A := TAes.Create(Key);                 // 16, 24 or 32 bytes
    C := A.EncryptBlock(P);                // one 16-byte block

  A TAes object wipes its round keys when it is freed. }

unit Security.Aes;

interface

uses
  SysUtils;

type
  { Raised for a key or block of the wrong size, and when the hardware
    implementation is asked for on a CPU without it. }
  EAesError = class(Exception)
  end;

  { Which implementation a cipher object uses.  aiAuto takes the hardware
    one when the CPU has it; aiSoftware always takes the constant-time
    bitsliced one (useful for tests, and to compare the two); aiHardware
    insists on the CPU instructions and raises EAesError without them. }
  TAesImplementation = (aiAuto, aiSoftware, aiHardware);

  { The AES block cipher with one expanded key.  Not safe to share between
    threads while one of them is changing it (it is never changed after
    Create, so concurrent encryption with one object is safe). }
  TAes = class
  private
    FRounds: Int;
    FKeySize: Int;
    FHardware: Boolean;
    { FIPS-197 round keys, 16 bytes a round, for the AES instructions; room
      for 15 rounds so the hardware routines can load all of them }
    FEncKeys: array[0..239] of Byte;
    { the round keys of the equivalent inverse cipher (FIPS-197 5.3.5):
      the encryption keys in reverse order, all but the first and last
      passed through InvMixColumns }
    FDecKeys: array[0..239] of Byte;
    { the bitsliced round keys of the software path, 8 words a round }
    FSKey: array[0..119] of UInt64;
    procedure SoftBlocks(ASrc, ADst: Pointer; ACount: Int; ADecrypt: Boolean);
  public
    { Expands AKey, which must be 16, 24 or 32 bytes (AES-128, AES-192,
      AES-256); raises EAesError otherwise. }
    constructor Create(const AKey: string; AImpl: TAesImplementation = aiAuto);
    { Wipes the round keys. }
    destructor Destroy; override;
    { Encrypts ACount 16-byte blocks from ASrc into ADst (ECB).  ASrc and
      ADst may be the same buffer; otherwise they must not overlap. }
    procedure EncryptBlocks(ASrc, ADst: Pointer; ACount: Int);
    { Decrypts ACount 16-byte blocks from ASrc into ADst, as EncryptBlocks. }
    procedure DecryptBlocks(ASrc, ADst: Pointer; ACount: Int);
    { The encryption of the single 16-byte block ABlock. }
    function EncryptBlock(const ABlock: string): string;
    { The decryption of the single 16-byte block ABlock. }
    function DecryptBlock(const ABlock: string): string;
    { ECB over AData, whose length must be a multiple of 16 (no padding).
      Only for test vectors and building other modes: ECB leaks equal
      blocks. }
    function EncryptEcb(const AData: string): string;
    { The inverse of EncryptEcb. }
    function DecryptEcb(const AData: string): string;
    { 10, 12 or 14. }
    property Rounds: Int read FRounds;
    { The key length in bytes: 16, 24 or 32. }
    property KeySize: Int read FKeySize;
    { True when the rounds run on the CPU's AES instructions. }
    property UsesHardware: Boolean read FHardware;
  end;

{ True when this CPU has AES instructions Blaise uses (AES-NI on x86-64,
  FEAT_AES on arm64). }
function AesHardwareAvailable: Boolean;

{ True when this CPU has a 64x64-bit carry-less multiply Blaise uses for
  GHASH (PCLMULQDQ on x86-64, FEAT_PMULL on arm64). }
function ClmulHardwareAvailable: Boolean;

{ Overwrites ACount bytes at ABuf with zeros: for wiping keys and other
  secrets once they are no longer needed. }
procedure WipeBytes(ABuf: Pointer; ACount: Int);

{ Overwrites every byte of the string S with zero, in place, and empties it.
  S must not share its storage with another string still in use. }
procedure WipeString(var S: string);

implementation

type
  TQ8 = array[0..7] of UInt64;
  TW16 = array[0..15] of UInt64;
  PByte = ^Byte;

const
  M32 = $FFFFFFFF;

var
  GAesHw: Boolean;
  GClmulHw: Boolean;

{ ---- wiping ------------------------------------------------------------- }

procedure WipeBytes(ABuf: Pointer; ACount: Int);
var
  P: PByte;
  I: Int;
begin
  if (ABuf = nil) or (ACount <= 0) then
    Exit;
  P := ABuf;
  for I := 0 to ACount - 1 do
  begin
    P^ := 0;
    P := P + 1;
  end;
end;

procedure WipeString(var S: string);
begin
  if Length(S) > 0 then
    WipeBytes(Pointer(S), Length(S));
  S := '';
end;

{ ---- CPU feature detection --------------------------------------------- }

{$IFDEF CPUX86_64}

{ ECX of CPUID leaf 1: bit 25 is AES-NI, bit 1 PCLMULQDQ.  rbx, which
  cpuid overwrites, is callee-saved. }
function CpuidLeaf1Ecx: UInt32; assembler; nostackframe;
asm
    pushq %rbx
    movl $1, %eax
    xorl %ecx, %ecx
    cpuid
    movl %ecx, %eax
    popq %rbx
    ret
end;

procedure DetectCpu;
var
  Ecx: UInt64;
begin
  Ecx := UInt64(CpuidLeaf1Ecx()) and M32;
  GAesHw := (Ecx and (UInt64(1) shl 25)) <> 0;
  GClmulHw := (Ecx and 2) <> 0;
end;

{$ELSE}
{$IFDEF DARWIN}

function c_sysctlbyname(AName: PChar; AOldP: Pointer; AOldLenP: Pointer;
  ANewP: Pointer; ANewLen: UInt64): Int32; external name 'sysctlbyname';

{ A hw.optional.arm.FEAT_* flag of the kernel: 1 when the CPU has the
  feature, 0 or absent when it has not. }
function HasArmFeature(const AName: string): Boolean;
var
  V: Int32;
  Len: UInt64;
begin
  V := 0;
  Len := 4;
  Result := (c_sysctlbyname(PChar(AName), @V, @Len, nil, 0) = 0) and (V <> 0);
end;

procedure DetectCpu;
begin
  GAesHw := HasArmFeature('hw.optional.arm.FEAT_AES');
  GClmulHw := HasArmFeature('hw.optional.arm.FEAT_PMULL');
end;

{$ELSE}

{ No arm64 target but macOS exists yet; until one does, take the software
  paths rather than guess. }
procedure DetectCpu;
begin
  GAesHw := False;
  GClmulHw := False;
end;

{$ENDIF}
{$ENDIF}

function AesHardwareAvailable: Boolean;
begin
  Result := GAesHw;
end;

function ClmulHardwareAvailable: Boolean;
begin
  Result := GClmulHw;
end;

{ ---- the hardware rounds ----------------------------------------------- }

{$IFDEF CPUX86_64}

{ Encrypts ACount (> 0 or 0) blocks with AES-NI.  ARoundKeys holds 15
  round keys (240 bytes, loaded whole whatever the key size); ARounds is
  10, 12 or 14.  rdi = keys, rsi = rounds, rdx = src, rcx = dst, r8 = count.
  The key registers are cleared before returning. }
procedure AesNiEncrypt(ARoundKeys: Pointer; ARounds: Int; ASrc, ADst: Pointer;
  ACount: Int); assembler; nostackframe;
asm
    testq %r8, %r8
    jz .Laesni_enc_done
    movdqu (%rdi), %xmm1
    movdqu 16(%rdi), %xmm2
    movdqu 32(%rdi), %xmm3
    movdqu 48(%rdi), %xmm4
    movdqu 64(%rdi), %xmm5
    movdqu 80(%rdi), %xmm6
    movdqu 96(%rdi), %xmm7
    movdqu 112(%rdi), %xmm8
    movdqu 128(%rdi), %xmm9
    movdqu 144(%rdi), %xmm10
    movdqu 160(%rdi), %xmm11
    movdqu 176(%rdi), %xmm12
    movdqu 192(%rdi), %xmm13
    movdqu 208(%rdi), %xmm14
    movdqu 224(%rdi), %xmm15
.Laesni_enc_loop:
    movdqu (%rdx), %xmm0
    pxor %xmm1, %xmm0
    aesenc %xmm2, %xmm0
    aesenc %xmm3, %xmm0
    aesenc %xmm4, %xmm0
    aesenc %xmm5, %xmm0
    aesenc %xmm6, %xmm0
    aesenc %xmm7, %xmm0
    aesenc %xmm8, %xmm0
    aesenc %xmm9, %xmm0
    aesenc %xmm10, %xmm0
    cmpq $10, %rsi
    je .Laesni_enc_last10
    aesenc %xmm11, %xmm0
    aesenc %xmm12, %xmm0
    cmpq $12, %rsi
    je .Laesni_enc_last12
    aesenc %xmm13, %xmm0
    aesenc %xmm14, %xmm0
    aesenclast %xmm15, %xmm0
    jmp .Laesni_enc_store
.Laesni_enc_last12:
    aesenclast %xmm13, %xmm0
    jmp .Laesni_enc_store
.Laesni_enc_last10:
    aesenclast %xmm11, %xmm0
.Laesni_enc_store:
    movdqu %xmm0, (%rcx)
    addq $16, %rdx
    addq $16, %rcx
    decq %r8
    jnz .Laesni_enc_loop
    pxor %xmm0, %xmm0
    pxor %xmm1, %xmm1
    pxor %xmm2, %xmm2
    pxor %xmm3, %xmm3
    pxor %xmm4, %xmm4
    pxor %xmm5, %xmm5
    pxor %xmm6, %xmm6
    pxor %xmm7, %xmm7
    pxor %xmm8, %xmm8
    pxor %xmm9, %xmm9
    pxor %xmm10, %xmm10
    pxor %xmm11, %xmm11
    pxor %xmm12, %xmm12
    pxor %xmm13, %xmm13
    pxor %xmm14, %xmm14
    pxor %xmm15, %xmm15
.Laesni_enc_done:
    ret
end;

{ Decrypts with AES-NI and the equivalent inverse cipher's keys; the
  registers as AesNiEncrypt. }
procedure AesNiDecrypt(ARoundKeys: Pointer; ARounds: Int; ASrc, ADst: Pointer;
  ACount: Int); assembler; nostackframe;
asm
    testq %r8, %r8
    jz .Laesni_dec_done
    movdqu (%rdi), %xmm1
    movdqu 16(%rdi), %xmm2
    movdqu 32(%rdi), %xmm3
    movdqu 48(%rdi), %xmm4
    movdqu 64(%rdi), %xmm5
    movdqu 80(%rdi), %xmm6
    movdqu 96(%rdi), %xmm7
    movdqu 112(%rdi), %xmm8
    movdqu 128(%rdi), %xmm9
    movdqu 144(%rdi), %xmm10
    movdqu 160(%rdi), %xmm11
    movdqu 176(%rdi), %xmm12
    movdqu 192(%rdi), %xmm13
    movdqu 208(%rdi), %xmm14
    movdqu 224(%rdi), %xmm15
.Laesni_dec_loop:
    movdqu (%rdx), %xmm0
    pxor %xmm1, %xmm0
    aesdec %xmm2, %xmm0
    aesdec %xmm3, %xmm0
    aesdec %xmm4, %xmm0
    aesdec %xmm5, %xmm0
    aesdec %xmm6, %xmm0
    aesdec %xmm7, %xmm0
    aesdec %xmm8, %xmm0
    aesdec %xmm9, %xmm0
    aesdec %xmm10, %xmm0
    cmpq $10, %rsi
    je .Laesni_dec_last10
    aesdec %xmm11, %xmm0
    aesdec %xmm12, %xmm0
    cmpq $12, %rsi
    je .Laesni_dec_last12
    aesdec %xmm13, %xmm0
    aesdec %xmm14, %xmm0
    aesdeclast %xmm15, %xmm0
    jmp .Laesni_dec_store
.Laesni_dec_last12:
    aesdeclast %xmm13, %xmm0
    jmp .Laesni_dec_store
.Laesni_dec_last10:
    aesdeclast %xmm11, %xmm0
.Laesni_dec_store:
    movdqu %xmm0, (%rcx)
    addq $16, %rdx
    addq $16, %rcx
    decq %r8
    jnz .Laesni_dec_loop
    pxor %xmm0, %xmm0
    pxor %xmm1, %xmm1
    pxor %xmm2, %xmm2
    pxor %xmm3, %xmm3
    pxor %xmm4, %xmm4
    pxor %xmm5, %xmm5
    pxor %xmm6, %xmm6
    pxor %xmm7, %xmm7
    pxor %xmm8, %xmm8
    pxor %xmm9, %xmm9
    pxor %xmm10, %xmm10
    pxor %xmm11, %xmm11
    pxor %xmm12, %xmm12
    pxor %xmm13, %xmm13
    pxor %xmm14, %xmm14
    pxor %xmm15, %xmm15
.Laesni_dec_done:
    ret
end;

procedure HwEncrypt(ARoundKeys: Pointer; ARounds: Int; ASrc, ADst: Pointer;
  ACount: Int);
begin
  AesNiEncrypt(ARoundKeys, ARounds, ASrc, ADst, ACount);
end;

procedure HwDecrypt(ARoundKeys: Pointer; ARounds: Int; ASrc, ADst: Pointer;
  ACount: Int);
begin
  AesNiDecrypt(ARoundKeys, ARounds, ASrc, ADst, ACount);
end;

{$ELSE}

{ Encrypts ACount blocks with the ARMv8 AES instructions: aese is
  AddRoundKey + ShiftRows + SubBytes, aesmc MixColumns, so round key i goes
  into aese for i < Nr and the last is a plain eor.  All 15 round keys are
  loaded into v16..v30 (caller-saved) whatever the key size.
  x0 = keys, x1 = rounds, x2 = src, x3 = dst, x4 = count.  The key
  registers are cleared before returning. }
procedure ArmAesEncrypt(ARoundKeys: Pointer; ARounds: Int; ASrc, ADst: Pointer;
  ACount: Int); assembler; nostackframe;
asm
    cbz x4, .Larmaes_enc_done
    ldr q16, [x0]
    ldr q17, [x0, #16]
    ldr q18, [x0, #32]
    ldr q19, [x0, #48]
    ldr q20, [x0, #64]
    ldr q21, [x0, #80]
    ldr q22, [x0, #96]
    ldr q23, [x0, #112]
    ldr q24, [x0, #128]
    ldr q25, [x0, #144]
    ldr q26, [x0, #160]
    ldr q27, [x0, #176]
    ldr q28, [x0, #192]
    ldr q29, [x0, #208]
    ldr q30, [x0, #224]
.Larmaes_enc_loop:
    ldr q0, [x2], #16
    aese v0.16b, v16.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v17.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v18.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v19.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v20.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v21.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v22.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v23.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v24.16b
    aesmc v0.16b, v0.16b
    cmp x1, #10
    b.eq .Larmaes_enc_last10
    aese v0.16b, v25.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v26.16b
    aesmc v0.16b, v0.16b
    cmp x1, #12
    b.eq .Larmaes_enc_last12
    aese v0.16b, v27.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v28.16b
    aesmc v0.16b, v0.16b
    aese v0.16b, v29.16b
    eor v0.16b, v0.16b, v30.16b
    b .Larmaes_enc_store
.Larmaes_enc_last12:
    aese v0.16b, v27.16b
    eor v0.16b, v0.16b, v28.16b
    b .Larmaes_enc_store
.Larmaes_enc_last10:
    aese v0.16b, v25.16b
    eor v0.16b, v0.16b, v26.16b
.Larmaes_enc_store:
    str q0, [x3], #16
    subs x4, x4, #1
    b.ne .Larmaes_enc_loop
    eor v0.16b, v0.16b, v0.16b
    eor v16.16b, v16.16b, v16.16b
    eor v17.16b, v17.16b, v17.16b
    eor v18.16b, v18.16b, v18.16b
    eor v19.16b, v19.16b, v19.16b
    eor v20.16b, v20.16b, v20.16b
    eor v21.16b, v21.16b, v21.16b
    eor v22.16b, v22.16b, v22.16b
    eor v23.16b, v23.16b, v23.16b
    eor v24.16b, v24.16b, v24.16b
    eor v25.16b, v25.16b, v25.16b
    eor v26.16b, v26.16b, v26.16b
    eor v27.16b, v27.16b, v27.16b
    eor v28.16b, v28.16b, v28.16b
    eor v29.16b, v29.16b, v29.16b
    eor v30.16b, v30.16b, v30.16b
.Larmaes_enc_done:
    ret
end;

{ Decrypts with aesd (AddRoundKey + InvShiftRows + InvSubBytes) and aesimc
  (InvMixColumns), on the equivalent inverse cipher's keys; the registers
  as ArmAesEncrypt. }
procedure ArmAesDecrypt(ARoundKeys: Pointer; ARounds: Int; ASrc, ADst: Pointer;
  ACount: Int); assembler; nostackframe;
asm
    cbz x4, .Larmaes_dec_done
    ldr q16, [x0]
    ldr q17, [x0, #16]
    ldr q18, [x0, #32]
    ldr q19, [x0, #48]
    ldr q20, [x0, #64]
    ldr q21, [x0, #80]
    ldr q22, [x0, #96]
    ldr q23, [x0, #112]
    ldr q24, [x0, #128]
    ldr q25, [x0, #144]
    ldr q26, [x0, #160]
    ldr q27, [x0, #176]
    ldr q28, [x0, #192]
    ldr q29, [x0, #208]
    ldr q30, [x0, #224]
.Larmaes_dec_loop:
    ldr q0, [x2], #16
    aesd v0.16b, v16.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v17.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v18.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v19.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v20.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v21.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v22.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v23.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v24.16b
    aesimc v0.16b, v0.16b
    cmp x1, #10
    b.eq .Larmaes_dec_last10
    aesd v0.16b, v25.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v26.16b
    aesimc v0.16b, v0.16b
    cmp x1, #12
    b.eq .Larmaes_dec_last12
    aesd v0.16b, v27.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v28.16b
    aesimc v0.16b, v0.16b
    aesd v0.16b, v29.16b
    eor v0.16b, v0.16b, v30.16b
    b .Larmaes_dec_store
.Larmaes_dec_last12:
    aesd v0.16b, v27.16b
    eor v0.16b, v0.16b, v28.16b
    b .Larmaes_dec_store
.Larmaes_dec_last10:
    aesd v0.16b, v25.16b
    eor v0.16b, v0.16b, v26.16b
.Larmaes_dec_store:
    str q0, [x3], #16
    subs x4, x4, #1
    b.ne .Larmaes_dec_loop
    eor v0.16b, v0.16b, v0.16b
    eor v16.16b, v16.16b, v16.16b
    eor v17.16b, v17.16b, v17.16b
    eor v18.16b, v18.16b, v18.16b
    eor v19.16b, v19.16b, v19.16b
    eor v20.16b, v20.16b, v20.16b
    eor v21.16b, v21.16b, v21.16b
    eor v22.16b, v22.16b, v22.16b
    eor v23.16b, v23.16b, v23.16b
    eor v24.16b, v24.16b, v24.16b
    eor v25.16b, v25.16b, v25.16b
    eor v26.16b, v26.16b, v26.16b
    eor v27.16b, v27.16b, v27.16b
    eor v28.16b, v28.16b, v28.16b
    eor v29.16b, v29.16b, v29.16b
    eor v30.16b, v30.16b, v30.16b
.Larmaes_dec_done:
    ret
end;

procedure HwEncrypt(ARoundKeys: Pointer; ARounds: Int; ASrc, ADst: Pointer;
  ACount: Int);
begin
  ArmAesEncrypt(ARoundKeys, ARounds, ASrc, ADst, ACount);
end;

procedure HwDecrypt(ARoundKeys: Pointer; ARounds: Int; ASrc, ADst: Pointer;
  ACount: Int);
begin
  ArmAesDecrypt(ARoundKeys, ARounds, ASrc, ADst, ACount);
end;

{$ENDIF}

{ ---- the bitsliced software implementation (BearSSL aes_ct64) ---------- }

{ The AES S-box on eight bit-planes at once: the Boyar-Peralta circuit
  ("A new combinational logic minimization technique with applications to
  cryptology", eprint 2009/191), 113 XOR/XNOR/AND gates, as in BearSSL's
  br_aes_ct64_bitslice_Sbox.  Q[0] is the low bit of every byte, Q[7] the
  high bit; the x and s variables count the other way (x0 is the high
  bit). }
procedure BitsliceSbox(var Q: TQ8);
var
  x0, x1, x2, x3, x4, x5, x6, x7: UInt64;
  y1, y2, y3, y4, y5, y6, y7, y8, y9: UInt64;
  y10, y11, y12, y13, y14, y15, y16, y17, y18, y19: UInt64;
  y20, y21: UInt64;
  z0, z1, z2, z3, z4, z5, z6, z7, z8, z9: UInt64;
  z10, z11, z12, z13, z14, z15, z16, z17: UInt64;
  t0, t1, t2, t3, t4, t5, t6, t7, t8, t9: UInt64;
  t10, t11, t12, t13, t14, t15, t16, t17, t18, t19: UInt64;
  t20, t21, t22, t23, t24, t25, t26, t27, t28, t29: UInt64;
  t30, t31, t32, t33, t34, t35, t36, t37, t38, t39: UInt64;
  t40, t41, t42, t43, t44, t45, t46, t47, t48, t49: UInt64;
  t50, t51, t52, t53, t54, t55, t56, t57, t58, t59: UInt64;
  t60, t61, t62, t63, t64, t65, t66, t67: UInt64;
  s0, s1, s2, s3, s4, s5, s6, s7: UInt64;
begin
  x0 := Q[7];
  x1 := Q[6];
  x2 := Q[5];
  x3 := Q[4];
  x4 := Q[3];
  x5 := Q[2];
  x6 := Q[1];
  x7 := Q[0];

  { top linear transformation }
  y14 := x3 xor x5;
  y13 := x0 xor x6;
  y9 := x0 xor x3;
  y8 := x0 xor x5;
  t0 := x1 xor x2;
  y1 := t0 xor x7;
  y4 := y1 xor x3;
  y12 := y13 xor y14;
  y2 := y1 xor x0;
  y5 := y1 xor x6;
  y3 := y5 xor y8;
  t1 := x4 xor y12;
  y15 := t1 xor x5;
  y20 := t1 xor x1;
  y6 := y15 xor x7;
  y10 := y15 xor t0;
  y11 := y20 xor y9;
  y7 := x7 xor y11;
  y17 := y10 xor y11;
  y19 := y10 xor y8;
  y16 := t0 xor y11;
  y21 := y13 xor y16;
  y18 := x0 xor y16;

  { non-linear section }
  t2 := y12 and y15;
  t3 := y3 and y6;
  t4 := t3 xor t2;
  t5 := y4 and x7;
  t6 := t5 xor t2;
  t7 := y13 and y16;
  t8 := y5 and y1;
  t9 := t8 xor t7;
  t10 := y2 and y7;
  t11 := t10 xor t7;
  t12 := y9 and y11;
  t13 := y14 and y17;
  t14 := t13 xor t12;
  t15 := y8 and y10;
  t16 := t15 xor t12;
  t17 := t4 xor t14;
  t18 := t6 xor t16;
  t19 := t9 xor t14;
  t20 := t11 xor t16;
  t21 := t17 xor y20;
  t22 := t18 xor y19;
  t23 := t19 xor y21;
  t24 := t20 xor y18;

  t25 := t21 xor t22;
  t26 := t21 and t23;
  t27 := t24 xor t26;
  t28 := t25 and t27;
  t29 := t28 xor t22;
  t30 := t23 xor t24;
  t31 := t22 xor t26;
  t32 := t31 and t30;
  t33 := t32 xor t24;
  t34 := t23 xor t33;
  t35 := t27 xor t33;
  t36 := t24 and t35;
  t37 := t36 xor t34;
  t38 := t27 xor t36;
  t39 := t29 and t38;
  t40 := t25 xor t39;

  t41 := t40 xor t37;
  t42 := t29 xor t33;
  t43 := t29 xor t40;
  t44 := t33 xor t37;
  t45 := t42 xor t41;
  z0 := t44 and y15;
  z1 := t37 and y6;
  z2 := t33 and x7;
  z3 := t43 and y16;
  z4 := t40 and y1;
  z5 := t29 and y7;
  z6 := t42 and y11;
  z7 := t45 and y17;
  z8 := t41 and y10;
  z9 := t44 and y12;
  z10 := t37 and y3;
  z11 := t33 and y4;
  z12 := t43 and y13;
  z13 := t40 and y5;
  z14 := t29 and y2;
  z15 := t42 and y9;
  z16 := t45 and y14;
  z17 := t41 and y8;

  { bottom linear transformation }
  t46 := z15 xor z16;
  t47 := z10 xor z11;
  t48 := z5 xor z13;
  t49 := z9 xor z10;
  t50 := z2 xor z12;
  t51 := z2 xor z5;
  t52 := z7 xor z8;
  t53 := z0 xor z3;
  t54 := z6 xor z7;
  t55 := z16 xor z17;
  t56 := z12 xor t48;
  t57 := t50 xor t53;
  t58 := z4 xor t46;
  t59 := z3 xor t54;
  t60 := t46 xor t57;
  t61 := z14 xor t57;
  t62 := t52 xor t58;
  t63 := t49 xor t58;
  t64 := z4 xor t59;
  t65 := t61 xor t62;
  t66 := z1 xor t63;
  s0 := t59 xor t63;
  s6 := t56 xor (not t62);
  s7 := t48 xor (not t60);
  t67 := t64 xor t65;
  s3 := t53 xor t66;
  s4 := t51 xor t66;
  s5 := t47 xor t65;
  s1 := t64 xor (not s3);
  s2 := t55 xor (not t67);

  Q[7] := s0;
  Q[6] := s1;
  Q[5] := s2;
  Q[4] := s3;
  Q[3] := s4;
  Q[2] := s5;
  Q[1] := s6;
  Q[0] := s7;
end;

{ A^-1(x xor $63) on eight bit-planes, the affine map that turns the S-box
  into its inverse: InvSbox = T o Sbox o T (BearSSL's bitslice_invSbox). }
procedure InvAffine(var Q: TQ8);
var
  q0, q1, q2, q3, q4, q5, q6, q7: UInt64;
begin
  q0 := not Q[0];
  q1 := not Q[1];
  q2 := Q[2];
  q3 := Q[3];
  q4 := Q[4];
  q5 := not Q[5];
  q6 := not Q[6];
  q7 := Q[7];
  Q[7] := q1 xor q4 xor q6;
  Q[6] := q0 xor q3 xor q5;
  Q[5] := q7 xor q2 xor q4;
  Q[4] := q6 xor q1 xor q3;
  Q[3] := q5 xor q0 xor q2;
  Q[2] := q4 xor q7 xor q1;
  Q[1] := q3 xor q6 xor q0;
  Q[0] := q2 xor q5 xor q7;
end;

procedure BitsliceInvSbox(var Q: TQ8);
begin
  InvAffine(Q);
  BitsliceSbox(Q);
  InvAffine(Q);
end;

{ One step of the bit-matrix transposition: exchanges the ACh bits of AX
  with the ACl bits of AY, AShift apart. }
procedure SwapN(var AX, AY: UInt64; ACl, ACh: UInt64; AShift: Int);
var
  A, B: UInt64;
begin
  A := AX;
  B := AY;
  AX := (A and ACl) or ((B and ACl) shl AShift);
  AY := ((A and ACh) shr AShift) or (B and ACh);
end;

{ Moves between the "four interleaved blocks" layout and the bitsliced one
  (and back: the transform is its own inverse), as br_aes_ct64_ortho. }
procedure Ortho(var Q: TQ8);
begin
  SwapN(Q[0], Q[1], $5555555555555555, $AAAAAAAAAAAAAAAA, 1);
  SwapN(Q[2], Q[3], $5555555555555555, $AAAAAAAAAAAAAAAA, 1);
  SwapN(Q[4], Q[5], $5555555555555555, $AAAAAAAAAAAAAAAA, 1);
  SwapN(Q[6], Q[7], $5555555555555555, $AAAAAAAAAAAAAAAA, 1);

  SwapN(Q[0], Q[2], $3333333333333333, $CCCCCCCCCCCCCCCC, 2);
  SwapN(Q[1], Q[3], $3333333333333333, $CCCCCCCCCCCCCCCC, 2);
  SwapN(Q[4], Q[6], $3333333333333333, $CCCCCCCCCCCCCCCC, 2);
  SwapN(Q[5], Q[7], $3333333333333333, $CCCCCCCCCCCCCCCC, 2);

  SwapN(Q[0], Q[4], $0F0F0F0F0F0F0F0F, $F0F0F0F0F0F0F0F0, 4);
  SwapN(Q[1], Q[5], $0F0F0F0F0F0F0F0F, $F0F0F0F0F0F0F0F0, 4);
  SwapN(Q[2], Q[6], $0F0F0F0F0F0F0F0F, $F0F0F0F0F0F0F0F0, 4);
  SwapN(Q[3], Q[7], $0F0F0F0F0F0F0F0F, $F0F0F0F0F0F0F0F0, 4);
end;

{ Spreads the four 32-bit words W[AOff..AOff+3] of one block over Q[AIdx]
  and Q[AIdx + 4] (br_aes_ct64_interleave_in). }
procedure InterleaveIn(var Q: TQ8; AIdx: Int; const W: TW16; AOff: Int);
var
  x0, x1, x2, x3: UInt64;
begin
  x0 := W[AOff] and M32;
  x1 := W[AOff + 1] and M32;
  x2 := W[AOff + 2] and M32;
  x3 := W[AOff + 3] and M32;
  x0 := x0 or (x0 shl 16);
  x1 := x1 or (x1 shl 16);
  x2 := x2 or (x2 shl 16);
  x3 := x3 or (x3 shl 16);
  x0 := x0 and $0000FFFF0000FFFF;
  x1 := x1 and $0000FFFF0000FFFF;
  x2 := x2 and $0000FFFF0000FFFF;
  x3 := x3 and $0000FFFF0000FFFF;
  x0 := x0 or (x0 shl 8);
  x1 := x1 or (x1 shl 8);
  x2 := x2 or (x2 shl 8);
  x3 := x3 or (x3 shl 8);
  x0 := x0 and $00FF00FF00FF00FF;
  x1 := x1 and $00FF00FF00FF00FF;
  x2 := x2 and $00FF00FF00FF00FF;
  x3 := x3 and $00FF00FF00FF00FF;
  Q[AIdx] := x0 or (x2 shl 8);
  Q[AIdx + 4] := x1 or (x3 shl 8);
end;

{ The inverse of InterleaveIn (br_aes_ct64_interleave_out). }
procedure InterleaveOut(var W: TW16; AOff: Int; const Q: TQ8; AIdx: Int);
var
  x0, x1, x2, x3: UInt64;
begin
  x0 := Q[AIdx] and $00FF00FF00FF00FF;
  x1 := Q[AIdx + 4] and $00FF00FF00FF00FF;
  x2 := (Q[AIdx] shr 8) and $00FF00FF00FF00FF;
  x3 := (Q[AIdx + 4] shr 8) and $00FF00FF00FF00FF;
  x0 := x0 or (x0 shr 8);
  x1 := x1 or (x1 shr 8);
  x2 := x2 or (x2 shr 8);
  x3 := x3 or (x3 shr 8);
  x0 := x0 and $0000FFFF0000FFFF;
  x1 := x1 and $0000FFFF0000FFFF;
  x2 := x2 and $0000FFFF0000FFFF;
  x3 := x3 and $0000FFFF0000FFFF;
  W[AOff] := (x0 or (x0 shr 16)) and M32;
  W[AOff + 1] := (x1 or (x1 shr 16)) and M32;
  W[AOff + 2] := (x2 or (x2 shr 16)) and M32;
  W[AOff + 3] := (x3 or (x3 shr 16)) and M32;
end;

{ SubWord of the key schedule on the bitsliced S-box (one 32-bit word in
  the low lane), so the schedule is constant-time too. }
function SubWord(X: UInt64): UInt64;
var
  Q: TQ8;
  I: Int;
begin
  for I := 0 to 7 do
    Q[I] := 0;
  Q[0] := X and M32;
  Ortho(Q);
  BitsliceSbox(Q);
  Ortho(Q);
  Result := Q[0] and M32;
  WipeBytes(@Q, SizeOf(Q));
end;

procedure AddRoundKey(var Q: TQ8; const ASKey: array of UInt64; AOff: Int);
var
  I: Int;
begin
  for I := 0 to 7 do
    Q[I] := Q[I] xor ASKey[AOff + I];
end;

procedure ShiftRows(var Q: TQ8);
var
  I: Int;
  X: UInt64;
begin
  for I := 0 to 7 do
  begin
    X := Q[I];
    Q[I] := (X and $000000000000FFFF)
      or ((X and $00000000FFF00000) shr 4)
      or ((X and $00000000000F0000) shl 12)
      or ((X and $0000FF0000000000) shr 8)
      or ((X and $000000FF00000000) shl 8)
      or ((X and $F000000000000000) shr 12)
      or ((X and $0FFF000000000000) shl 4);
  end;
end;

procedure InvShiftRows(var Q: TQ8);
var
  I: Int;
  X: UInt64;
begin
  for I := 0 to 7 do
  begin
    X := Q[I];
    Q[I] := (X and $000000000000FFFF)
      or ((X and $000000000FFF0000) shl 4)
      or ((X and $00000000F0000000) shr 12)
      or ((X and $000000FF00000000) shl 8)
      or ((X and $0000FF0000000000) shr 8)
      or ((X and $000F000000000000) shl 12)
      or ((X and $FFF0000000000000) shr 4);
  end;
end;

function Rotr32(X: UInt64): UInt64;
begin
  Result := (X shl 32) or (X shr 32);
end;

function Rotr16(X: UInt64): UInt64;
begin
  Result := (X shr 16) or (X shl 48);
end;

procedure MixColumns(var Q: TQ8);
var
  q0, q1, q2, q3, q4, q5, q6, q7: UInt64;
  r0, r1, r2, r3, r4, r5, r6, r7: UInt64;
begin
  q0 := Q[0];
  q1 := Q[1];
  q2 := Q[2];
  q3 := Q[3];
  q4 := Q[4];
  q5 := Q[5];
  q6 := Q[6];
  q7 := Q[7];
  r0 := Rotr16(q0);
  r1 := Rotr16(q1);
  r2 := Rotr16(q2);
  r3 := Rotr16(q3);
  r4 := Rotr16(q4);
  r5 := Rotr16(q5);
  r6 := Rotr16(q6);
  r7 := Rotr16(q7);
  Q[0] := q7 xor r7 xor r0 xor Rotr32(q0 xor r0);
  Q[1] := q0 xor r0 xor q7 xor r7 xor r1 xor Rotr32(q1 xor r1);
  Q[2] := q1 xor r1 xor r2 xor Rotr32(q2 xor r2);
  Q[3] := q2 xor r2 xor q7 xor r7 xor r3 xor Rotr32(q3 xor r3);
  Q[4] := q3 xor r3 xor q7 xor r7 xor r4 xor Rotr32(q4 xor r4);
  Q[5] := q4 xor r4 xor r5 xor Rotr32(q5 xor r5);
  Q[6] := q5 xor r5 xor r6 xor Rotr32(q6 xor r6);
  Q[7] := q6 xor r6 xor r7 xor Rotr32(q7 xor r7);
end;

procedure InvMixColumns(var Q: TQ8);
var
  q0, q1, q2, q3, q4, q5, q6, q7: UInt64;
  r0, r1, r2, r3, r4, r5, r6, r7: UInt64;
begin
  q0 := Q[0];
  q1 := Q[1];
  q2 := Q[2];
  q3 := Q[3];
  q4 := Q[4];
  q5 := Q[5];
  q6 := Q[6];
  q7 := Q[7];
  r0 := Rotr16(q0);
  r1 := Rotr16(q1);
  r2 := Rotr16(q2);
  r3 := Rotr16(q3);
  r4 := Rotr16(q4);
  r5 := Rotr16(q5);
  r6 := Rotr16(q6);
  r7 := Rotr16(q7);
  Q[0] := q5 xor q6 xor q7 xor r0 xor r5 xor r7
    xor Rotr32(q0 xor q5 xor q6 xor r0 xor r5);
  Q[1] := q0 xor q5 xor r0 xor r1 xor r5 xor r6 xor r7
    xor Rotr32(q1 xor q5 xor q7 xor r1 xor r5 xor r6);
  Q[2] := q0 xor q1 xor q6 xor r1 xor r2 xor r6 xor r7
    xor Rotr32(q0 xor q2 xor q6 xor r2 xor r6 xor r7);
  Q[3] := q0 xor q1 xor q2 xor q5 xor q6 xor r0 xor r2 xor r3 xor r5
    xor Rotr32(q0 xor q1 xor q3 xor q5 xor q6 xor q7 xor r0 xor r3 xor r5
      xor r7);
  Q[4] := q1 xor q2 xor q3 xor q5 xor r1 xor r3 xor r4 xor r5 xor r6 xor r7
    xor Rotr32(q1 xor q2 xor q4 xor q5 xor q7 xor r1 xor r4 xor r5 xor r6);
  Q[5] := q2 xor q3 xor q4 xor q6 xor r2 xor r4 xor r5 xor r6 xor r7
    xor Rotr32(q2 xor q3 xor q5 xor q6 xor r2 xor r5 xor r6 xor r7);
  Q[6] := q3 xor q4 xor q5 xor q7 xor r3 xor r5 xor r6 xor r7
    xor Rotr32(q3 xor q4 xor q6 xor q7 xor r3 xor r6 xor r7);
  Q[7] := q4 xor q5 xor q6 xor r4 xor r6 xor r7
    xor Rotr32(q4 xor q5 xor q7 xor r4 xor r7);
end;

procedure BitsliceEncrypt(ARounds: Int; const ASKey: array of UInt64;
  var Q: TQ8);
var
  U: Int;
begin
  AddRoundKey(Q, ASKey, 0);
  for U := 1 to ARounds - 1 do
  begin
    BitsliceSbox(Q);
    ShiftRows(Q);
    MixColumns(Q);
    AddRoundKey(Q, ASKey, U * 8);
  end;
  BitsliceSbox(Q);
  ShiftRows(Q);
  AddRoundKey(Q, ASKey, ARounds * 8);
end;

procedure BitsliceDecrypt(ARounds: Int; const ASKey: array of UInt64;
  var Q: TQ8);
var
  U: Int;
begin
  AddRoundKey(Q, ASKey, ARounds * 8);
  for U := ARounds - 1 downto 1 do
  begin
    InvShiftRows(Q);
    BitsliceInvSbox(Q);
    AddRoundKey(Q, ASKey, U * 8);
    InvMixColumns(Q);
  end;
  InvShiftRows(Q);
  BitsliceInvSbox(Q);
  AddRoundKey(Q, ASKey, 0);
end;

{ ---- key schedule helpers ---------------------------------------------- }

{ x * 2 in GF(2^8) without a branch on x. }
function XTime(X: UInt64): UInt64;
begin
  Result := ((X shl 1) xor ($1B and (0 - ((X shr 7) and 1)))) and $FF;
end;

{ InvMixColumns of the 16-byte round key at AKeys[AOff] into AOut[AOff2]:
  each column a0..a3 becomes 0e.a0 + 0b.a1 + 0d.a2 + 09.a3 and its
  rotations.  Arithmetic only, so the key never indexes a table. }
procedure InvMixKey(const AKeys: array of Byte; AOff: Int;
  var AOut: array of Byte; AOff2: Int);
var
  C, R: Int;
  A: array[0..3] of UInt64;
  X2, X4, X8: array[0..3] of UInt64;
  M9, M11, M13, M14: array[0..3] of UInt64;
begin
  for C := 0 to 3 do
  begin
    for R := 0 to 3 do
    begin
      A[R] := AKeys[AOff + 4 * C + R];
      X2[R] := XTime(A[R]);
      X4[R] := XTime(X2[R]);
      X8[R] := XTime(X4[R]);
      M9[R] := X8[R] xor A[R];
      M11[R] := X8[R] xor X2[R] xor A[R];
      M13[R] := X8[R] xor X4[R] xor A[R];
      M14[R] := X8[R] xor X4[R] xor X2[R];
    end;
    for R := 0 to 3 do
      AOut[AOff2 + 4 * C + R] := Byte((M14[R] xor M11[(R + 1) and 3]
        xor M13[(R + 2) and 3] xor M9[(R + 3) and 3]) and $FF);
  end;
  WipeBytes(@A, SizeOf(A));
  WipeBytes(@X2, SizeOf(X2));
  WipeBytes(@X4, SizeOf(X4));
  WipeBytes(@X8, SizeOf(X8));
  WipeBytes(@M9, SizeOf(M9));
  WipeBytes(@M11, SizeOf(M11));
  WipeBytes(@M13, SizeOf(M13));
  WipeBytes(@M14, SizeOf(M14));
end;

{ ---- TAes --------------------------------------------------------------- }

constructor TAes.Create(const AKey: string; AImpl: TAesImplementation = aiAuto);
const
  Rcon: array[0..9] of Byte = ($01, $02, $04, $08, $10, $20, $40, $80, $1B, $36);
var
  SKey: array[0..59] of UInt64;
  Q: TQ8;
  W: TW16;
  Nk, Nkf, I, J, K, R, B: Int;
  Tmp: UInt64;
begin
  inherited Create();
  FKeySize := Length(AKey);
  case FKeySize of
    16: FRounds := 10;
    24: FRounds := 12;
    32: FRounds := 14;
  else
    raise EAesError.Create('AES key must be 16, 24 or 32 bytes, not '
      + IntToStr(FKeySize));
  end;
  case AImpl of
    aiSoftware: FHardware := False;
    aiHardware:
      begin
        if not GAesHw then
          raise EAesError.Create('this CPU has no AES instructions');
        FHardware := True;
      end;
  else
    FHardware := GAesHw;
  end;

  { FIPS-197 KeyExpansion on little-endian words, as BearSSL's
    br_aes_ct64_keysched: word i holds bytes 4i..4i+3 of the schedule, so
    RotWord is a rotation right by 8 and Rcon goes into the low byte }
  Nk := FKeySize div 4;
  Nkf := (FRounds + 1) * 4;
  for I := 0 to Nk - 1 do
    SKey[I] := UInt64(Byte(AKey[4 * I])) or (UInt64(Byte(AKey[4 * I + 1])) shl 8)
      or (UInt64(Byte(AKey[4 * I + 2])) shl 16)
      or (UInt64(Byte(AKey[4 * I + 3])) shl 24);
  Tmp := SKey[Nk - 1];
  J := 0;
  K := 0;
  for I := Nk to Nkf - 1 do
  begin
    if J = 0 then
    begin
      Tmp := ((Tmp shl 24) or (Tmp shr 8)) and M32;
      Tmp := SubWord(Tmp) xor Rcon[K];
    end
    else if (Nk > 6) and (J = 4) then
      Tmp := SubWord(Tmp);
    Tmp := (Tmp xor SKey[I - Nk]) and M32;
    SKey[I] := Tmp;
    J := J + 1;
    if J = Nk then
    begin
      J := 0;
      K := K + 1;
    end;
  end;

  { the byte round keys of the hardware path, and the equivalent inverse
    cipher's }
  for I := 0 to 239 do
  begin
    FEncKeys[I] := 0;
    FDecKeys[I] := 0;
  end;
  for I := 0 to Nkf - 1 do
    for B := 0 to 3 do
      FEncKeys[4 * I + B] := Byte((SKey[I] shr (8 * B)) and $FF);
  for B := 0 to 15 do
  begin
    FDecKeys[B] := FEncKeys[16 * FRounds + B];
    FDecKeys[16 * FRounds + B] := FEncKeys[B];
  end;
  for R := 1 to FRounds - 1 do
    InvMixKey(FEncKeys, 16 * (FRounds - R), FDecKeys, 16 * R);

  { the bitsliced round keys (br_aes_ct64_keysched, then skey_expand: one
    round key replicated over the four block lanes) }
  for I := 0 to 15 do
    W[I] := 0;
  I := 0;
  while I < Nkf do
  begin
    for J := 0 to 3 do
      W[J] := SKey[I + J];
    InterleaveIn(Q, 0, W, 0);
    Q[1] := Q[0];
    Q[2] := Q[0];
    Q[3] := Q[0];
    Q[5] := Q[4];
    Q[6] := Q[4];
    Q[7] := Q[4];
    Ortho(Q);
    for J := 0 to 1 do
    begin
      Tmp := (Q[4 * J] and $1111111111111111)
        or (Q[4 * J + 1] and $2222222222222222)
        or (Q[4 * J + 2] and $4444444444444444)
        or (Q[4 * J + 3] and $8888888888888888);
      { expand: each of the four lanes gets the whole key bit }
      FSKey[2 * I + 4 * J] := ((Tmp and $1111111111111111) shl 4)
        - (Tmp and $1111111111111111);
      FSKey[2 * I + 4 * J + 1] := (((Tmp and $2222222222222222) shr 1) shl 4)
        - ((Tmp and $2222222222222222) shr 1);
      FSKey[2 * I + 4 * J + 2] := (((Tmp and $4444444444444444) shr 2) shl 4)
        - ((Tmp and $4444444444444444) shr 2);
      FSKey[2 * I + 4 * J + 3] := (((Tmp and $8888888888888888) shr 3) shl 4)
        - ((Tmp and $8888888888888888) shr 3);
    end;
    I := I + 4;
  end;

  Tmp := 0;
  WipeBytes(@SKey, SizeOf(SKey));
  WipeBytes(@Q, SizeOf(Q));
  WipeBytes(@W, SizeOf(W));
end;

destructor TAes.Destroy;
begin
  WipeBytes(@FEncKeys, SizeOf(FEncKeys));
  WipeBytes(@FDecKeys, SizeOf(FDecKeys));
  WipeBytes(@FSKey, SizeOf(FSKey));
  inherited Destroy();
end;

{ Four blocks at a time through the bitsliced rounds; a short last group is
  padded with zero blocks, whose output is dropped. }
procedure TAes.SoftBlocks(ASrc, ADst: Pointer; ACount: Int; ADecrypt: Boolean);
var
  W: TW16;
  Q: TQ8;
  Buf: array[0..63] of Byte;
  PS, PD: PByte;
  N, I, J: Int;
begin
  PS := ASrc;
  PD := ADst;
  while ACount > 0 do
  begin
    N := ACount;
    if N > 4 then
      N := 4;
    for I := 0 to 63 do
      Buf[I] := 0;
    Move(PS^, Buf[0], N * 16);
    for I := 0 to 15 do
      W[I] := UInt64(Buf[4 * I]) or (UInt64(Buf[4 * I + 1]) shl 8)
        or (UInt64(Buf[4 * I + 2]) shl 16) or (UInt64(Buf[4 * I + 3]) shl 24);
    for I := 0 to 3 do
      InterleaveIn(Q, I, W, 4 * I);
    Ortho(Q);
    if ADecrypt then
      BitsliceDecrypt(FRounds, FSKey, Q)
    else
      BitsliceEncrypt(FRounds, FSKey, Q);
    Ortho(Q);
    for I := 0 to 3 do
      InterleaveOut(W, 4 * I, Q, I);
    for I := 0 to 15 do
      for J := 0 to 3 do
        Buf[4 * I + J] := Byte((W[I] shr (8 * J)) and $FF);
    Move(Buf[0], PD^, N * 16);
    PS := PS + N * 16;
    PD := PD + N * 16;
    ACount := ACount - N;
  end;
  WipeBytes(@W, SizeOf(W));
  WipeBytes(@Q, SizeOf(Q));
  WipeBytes(@Buf, SizeOf(Buf));
end;

procedure TAes.EncryptBlocks(ASrc, ADst: Pointer; ACount: Int);
begin
  if ACount <= 0 then
    Exit;
  if FHardware then
    HwEncrypt(@FEncKeys[0], FRounds, ASrc, ADst, ACount)
  else
    SoftBlocks(ASrc, ADst, ACount, False);
end;

procedure TAes.DecryptBlocks(ASrc, ADst: Pointer; ACount: Int);
begin
  if ACount <= 0 then
    Exit;
  if FHardware then
    HwDecrypt(@FDecKeys[0], FRounds, ASrc, ADst, ACount)
  else
    SoftBlocks(ASrc, ADst, ACount, True);
end;

function TAes.EncryptBlock(const ABlock: string): string;
begin
  if Length(ABlock) <> 16 then
    raise EAesError.Create('an AES block is 16 bytes, not '
      + IntToStr(Length(ABlock)));
  Result := EncryptEcb(ABlock);
end;

function TAes.DecryptBlock(const ABlock: string): string;
begin
  if Length(ABlock) <> 16 then
    raise EAesError.Create('an AES block is 16 bytes, not '
      + IntToStr(Length(ABlock)));
  Result := DecryptEcb(ABlock);
end;

function TAes.EncryptEcb(const AData: string): string;
begin
  if (Length(AData) mod 16) <> 0 then
    raise EAesError.Create('ECB data must be a multiple of 16 bytes');
  Result := '';
  if Length(AData) = 0 then
    Exit;
  SetLength(Result, Length(AData));
  EncryptBlocks(Pointer(AData), Pointer(Result), Length(AData) div 16);
end;

function TAes.DecryptEcb(const AData: string): string;
begin
  if (Length(AData) mod 16) <> 0 then
    raise EAesError.Create('ECB data must be a multiple of 16 bytes');
  Result := '';
  if Length(AData) = 0 then
    Exit;
  SetLength(Result, Length(AData));
  DecryptBlocks(Pointer(AData), Pointer(Result), Length(AData) div 16);
end;

initialization
  DetectCpu();

end.
