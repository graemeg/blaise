{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Compression.Checksums - the CRC-32 and Adler-32 checksums that zip, gzip,
  PNG (CRC-32) and zlib (Adler-32) streams carry, and CRC-32C, which iSCSI
  (RFC 3720), SCTP, ext4, Btrfs and database page formats use, and the
  XXH32 hash that LZ4 frames carry.

  All are error-detection codes, not cryptographic digests: use
  Security.Crypto to authenticate data.

  CRC-32C uses the CPU's CRC-32C instructions where there are any: the
  ARMv8 crc32c* instructions on arm64, and the SSE4.2 crc32 instruction on
  x86-64 when CPUID reports SSE4.2 (checked once, at start-up); otherwise
  it uses tables.

  Every function takes its input as a string of raw bytes.  The Update forms
  continue a running value, so data that arrives in pieces needs no
  concatenation:

    C := Crc32Update(0, Part1);
    C := Crc32Update(C, Part2);      // = Crc32(Part1 + Part2)

  A running CRC-32 or CRC-32C starts at 0 and a running Adler-32 at 1, as
  in zlib. }

unit Compression.Checksums;

interface

{ CRC-32 (ISO-HDLC, reflected polynomial $EDB88320) of AData. }
function Crc32(const AData: string): UInt32;

{ Continues the CRC-32 ACrc (0 to start) over AData. }
function Crc32Update(ACrc: UInt32; const AData: string): UInt32;

{ Continues the CRC-32 ACrc over ACount bytes at ABuf. }
function Crc32UpdateBuf(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32;

{ CRC-32C (Castagnoli, reflected polynomial $82F63B78, as RFC 3720
  appendix B.4 specifies) of AData.  Crc32c('123456789') = $E3069283. }
function Crc32c(const AData: string): UInt32;

{ Continues the CRC-32C ACrc (0 to start) over AData. }
function Crc32cUpdate(ACrc: UInt32; const AData: string): UInt32;

{ Continues the CRC-32C ACrc over ACount bytes at ABuf, with the CPU's
  CRC-32C instructions where it has them. }
function Crc32cUpdateBuf(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32;

{ Crc32cUpdateBuf computed with tables only, never the CPU's instructions:
  the fallback an x86-64 CPU without SSE4.2 runs.  Public so that it can be
  checked on hosts whose CPU never needs it; it gives the same result as
  Crc32cUpdateBuf, more slowly. }
function Crc32cUpdateBufPortable(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32;

{ Adler-32 (RFC 1950) of AData. }
function Adler32(const AData: string): UInt32;

{ Continues the Adler-32 AAdler (1 to start) over AData. }
function Adler32Update(AAdler: UInt32; const AData: string): UInt32;

{ XXH32 (the 32-bit xxHash) of AData with the seed ASeed. }
function XxHash32(const AData: string; ASeed: UInt32 = 0): UInt32;

{ XXH32 of the ACount bytes at ABuf with the seed ASeed. }
function XxHash32Buf(ABuf: Pointer; ACount: Int; ASeed: UInt32 = 0): UInt32;

implementation

const
  ADLER_MOD = 65521;
  { The most bytes whose sums cannot overflow 32 bits before the modulo
    must be taken (zlib's NMAX). }
  ADLER_NMAX = 5552;

{$IFDEF CPUARM64}

{ Continues the raw (uninverted) CRC-32 state ACrc over ACount bytes at ABuf
  with the ARMv8 CRC instructions: eight bytes a crc32x, the rest a crc32b
  each.  Every arm64 target Blaise supports has them (Apple silicon, and
  ARMv8.1 and later, where they are mandatory).
  x0 = ACrc, x1 = ABuf, x2 = ACount (> 0); the state is returned in w0. }
function Crc32Arm64(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32; assembler; nostackframe;
asm
    subs x2, x2, #8
    b.lt .Lcrc32_tail
.Lcrc32_words:
    ldr x3, [x1]
    add x1, x1, #8
    crc32x w0, w0, x3
    subs x2, x2, #8
    b.ge .Lcrc32_words
.Lcrc32_tail:
    adds x2, x2, #8
    b.eq .Lcrc32_done
.Lcrc32_bytes:
    ldrb w3, [x1]
    add x1, x1, #1
    crc32b w0, w0, w3
    subs x2, x2, #1
    b.ne .Lcrc32_bytes
.Lcrc32_done:
    ret
end;

function Crc32UpdateBuf(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32;
begin
  if ACount <= 0 then
    Exit(ACrc);
  Result := Crc32Arm64(ACrc xor $FFFFFFFF, ABuf, ACount) xor $FFFFFFFF;
end;

{$ELSE}

type
  PCrcWord = ^UInt32;

var
  { CrcTable0 is the classic byte-at-a-time table; CrcTable1..3 carry a
    byte's effect through one, two and three more bytes, so four bytes are
    taken in one step ("slicing by four"). }
  CrcTable0, CrcTable1, CrcTable2, CrcTable3: array[0..255] of UInt32;

procedure BuildCrcTable;
var
  N, K: Int;
  C: UInt32;
begin
  for N := 0 to 255 do
  begin
    C := UInt32(N);
    for K := 0 to 7 do
      if (C and 1) <> 0 then
        C := $EDB88320 xor (C shr 1)
      else
        C := C shr 1;
    CrcTable0[N] := C;
  end;
  for N := 0 to 255 do
  begin
    C := CrcTable0[N];
    C := CrcTable0[C and $FF] xor (C shr 8);
    CrcTable1[N] := C;
    C := CrcTable0[C and $FF] xor (C shr 8);
    CrcTable2[N] := C;
    C := CrcTable0[C and $FF] xor (C shr 8);
    CrcTable3[N] := C;
  end;
end;

{ Reads four bytes as one word: the first is its low byte on the
  little-endian targets Blaise has (x86-64), which also allow unaligned
  reads. }
function Crc32UpdateBuf(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32;
var
  P: ^Byte;
  W: PCrcWord;
  C: UInt32;
  N: Int;
begin
  P := ABuf;
  C := ACrc xor $FFFFFFFF;
  N := ACount;
  while N >= 4 do
  begin
    W := Pointer(P);
    C := C xor W^;
    C := CrcTable3[C and $FF] xor CrcTable2[(C shr 8) and $FF]
      xor CrcTable1[(C shr 16) and $FF] xor CrcTable0[C shr 24];
    P := P + 4;
    N := N - 4;
  end;
  while N > 0 do
  begin
    C := CrcTable0[(C xor P^) and $FF] xor (C shr 8);
    P := P + 1;
    N := N - 1;
  end;
  Result := C xor $FFFFFFFF;
end;

{$ENDIF}

{ ------------------------------------------------------------------ }
{ CRC-32C                                                             }
{ ------------------------------------------------------------------ }

type
  PCrc32cWord = ^UInt32;

var
  { Slicing-by-four tables for the reflected Castagnoli polynomial, built
    on every target: Crc32cUpdateBufPortable is always available. }
  Crc32cTable0, Crc32cTable1, Crc32cTable2, Crc32cTable3: array[0..255] of UInt32;

procedure BuildCrc32cTable;
var
  N, K: Int;
  C: UInt32;
begin
  for N := 0 to 255 do
  begin
    C := UInt32(N);
    for K := 0 to 7 do
      if (C and 1) <> 0 then
        C := $82F63B78 xor (C shr 1)
      else
        C := C shr 1;
    Crc32cTable0[N] := C;
  end;
  for N := 0 to 255 do
  begin
    C := Crc32cTable0[N];
    C := Crc32cTable0[C and $FF] xor (C shr 8);
    Crc32cTable1[N] := C;
    C := Crc32cTable0[C and $FF] xor (C shr 8);
    Crc32cTable2[N] := C;
    C := Crc32cTable0[C and $FF] xor (C shr 8);
    Crc32cTable3[N] := C;
  end;
end;

{ Reads four bytes as one word, the first its low byte: every target Blaise
  has is little-endian and allows unaligned reads. }
function Crc32cUpdateBufPortable(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32;
var
  P: ^Byte;
  W: PCrc32cWord;
  C: UInt32;
  N: Int;
begin
  P := ABuf;
  C := ACrc xor $FFFFFFFF;
  N := ACount;
  while N >= 4 do
  begin
    W := Pointer(P);
    C := C xor W^;
    C := Crc32cTable3[C and $FF] xor Crc32cTable2[(C shr 8) and $FF]
      xor Crc32cTable1[(C shr 16) and $FF] xor Crc32cTable0[C shr 24];
    P := P + 4;
    N := N - 4;
  end;
  while N > 0 do
  begin
    C := Crc32cTable0[(C xor P^) and $FF] xor (C shr 8);
    P := P + 1;
    N := N - 1;
  end;
  Result := C xor $FFFFFFFF;
end;

{$IFDEF CPUARM64}

{ Continues the raw (uninverted) CRC-32C state ACrc over ACount bytes at
  ABuf with the ARMv8 CRC instructions, as Crc32Arm64 does for CRC-32.
  x0 = ACrc, x1 = ABuf, x2 = ACount (> 0); the state is returned in w0. }
function Crc32cArm64(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32; assembler; nostackframe;
asm
    subs x2, x2, #8
    b.lt .Lcrc32c_tail
.Lcrc32c_words:
    ldr x3, [x1]
    add x1, x1, #8
    crc32cx w0, w0, x3
    subs x2, x2, #8
    b.ge .Lcrc32c_words
.Lcrc32c_tail:
    adds x2, x2, #8
    b.eq .Lcrc32c_done
.Lcrc32c_bytes:
    ldrb w3, [x1]
    add x1, x1, #1
    crc32cb w0, w0, w3
    subs x2, x2, #1
    b.ne .Lcrc32c_bytes
.Lcrc32c_done:
    ret
end;

function Crc32cUpdateBuf(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32;
begin
  if ACount <= 0 then
    Exit(ACrc);
  Result := Crc32cArm64(ACrc xor $FFFFFFFF, ABuf, ACount) xor $FFFFFFFF;
end;

{$ELSE}

var
  { True when CPUID reports SSE4.2; set once by the initialization section. }
  GHasSse42: Boolean;

{ 1 when CPUID leaf 1 reports SSE4.2 (ECX bit 20), else 0.  CPUID
  overwrites %rbx, which the caller expects preserved. }
function CpuidSse42: Int32; assembler; nostackframe;
asm
    pushq %rbx
    movl $1, %eax
    xorl %ecx, %ecx
    cpuid
    movl %ecx, %eax
    shrl $20, %eax
    andl $1, %eax
    popq %rbx
    ret
end;

{ Continues the raw (uninverted) CRC-32C state ACrc over ACount bytes at
  ABuf with the SSE4.2 crc32 instruction: eight bytes a crc32q, the rest a
  crc32b each.  Blaise routines take their arguments the System V way on
  every x86-64 target, Windows included:
  %edi = ACrc, %rsi = ABuf, %rdx = ACount (> 0); the state is returned in
  %eax. }
function Crc32cSse42(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32; assembler; nostackframe;
asm
    movl %edi, %eax
    subq $8, %rdx
    jl .Lcrc32c_tail
.Lcrc32c_words:
    crc32q (%rsi), %rax
    addq $8, %rsi
    subq $8, %rdx
    jge .Lcrc32c_words
.Lcrc32c_tail:
    addq $8, %rdx
    je .Lcrc32c_done
.Lcrc32c_bytes:
    crc32b (%rsi), %eax
    addq $1, %rsi
    subq $1, %rdx
    jne .Lcrc32c_bytes
.Lcrc32c_done:
    ret
end;

function Crc32cUpdateBuf(ACrc: UInt32; ABuf: Pointer; ACount: Int): UInt32;
begin
  if ACount <= 0 then
    Exit(ACrc);
  if GHasSse42 then
    Result := Crc32cSse42(ACrc xor $FFFFFFFF, ABuf, ACount) xor $FFFFFFFF
  else
    Result := Crc32cUpdateBufPortable(ACrc, ABuf, ACount);
end;

{$ENDIF}

function Crc32cUpdate(ACrc: UInt32; const AData: string): UInt32;
begin
  if Length(AData) = 0 then
    Exit(ACrc);
  Result := Crc32cUpdateBuf(ACrc, Pointer(AData), Length(AData));
end;

function Crc32c(const AData: string): UInt32;
begin
  Result := Crc32cUpdate(0, AData);
end;

function Crc32Update(ACrc: UInt32; const AData: string): UInt32;
begin
  if Length(AData) = 0 then
    Exit(ACrc);
  Result := Crc32UpdateBuf(ACrc, Pointer(AData), Length(AData));
end;

function Crc32(const AData: string): UInt32;
begin
  Result := Crc32Update(0, AData);
end;

function Adler32Update(AAdler: UInt32; const AData: string): UInt32;
var
  A, B: UInt32;
  I, N, Chunk: Int;
begin
  A := AAdler and $FFFF;
  B := (AAdler shr 16) and $FFFF;
  I := 0;
  N := Length(AData);
  while I < N do
  begin
    Chunk := N - I;
    if Chunk > ADLER_NMAX then
      Chunk := ADLER_NMAX;
    while Chunk > 0 do
    begin
      A := A + Byte(AData[I]);
      B := B + A;
      I := I + 1;
      Chunk := Chunk - 1;
    end;
    A := A mod ADLER_MOD;
    B := B mod ADLER_MOD;
  end;
  Result := (B shl 16) or A;
end;

function Adler32(const AData: string): UInt32;
begin
  Result := Adler32Update(1, AData);
end;

{ ------------------------------------------------------------------ }
{ XXH32                                                               }
{ ------------------------------------------------------------------ }

const
  XXH_PRIME1 = UInt32($9E3779B1);
  XXH_PRIME2 = UInt32($85EBCA77);
  XXH_PRIME3 = UInt32($C2B2AE3D);
  XXH_PRIME4 = UInt32($27D4EB2F);
  XXH_PRIME5 = UInt32($165667B1);

type
  PXxhWord = ^UInt32;

function XxHash32(const AData: string; ASeed: UInt32): UInt32;
begin
  Result := XxHash32Buf(Pointer(AData), Length(AData), ASeed);
end;

{ Reads four bytes as one word, the first its low byte: every target Blaise
  has is little-endian and allows unaligned reads. }
function XxHash32Buf(ABuf: Pointer; ACount: Int; ASeed: UInt32): UInt32;
var
  P: ^Byte;
  W: PXxhWord;
  A, B, C, D, H: UInt32;
  N: Int;
begin
  P := ABuf;
  N := ACount;
  if N >= 16 then
  begin
    A := ASeed + XXH_PRIME1 + XXH_PRIME2;
    B := ASeed + XXH_PRIME2;
    C := ASeed;
    D := ASeed - XXH_PRIME1;
    while N >= 16 do
    begin
      W := Pointer(P);
      A := A + W^ * XXH_PRIME2;
      A := ((A shl 13) or (A shr 19)) * XXH_PRIME1;
      W := Pointer(P + 4);
      B := B + W^ * XXH_PRIME2;
      B := ((B shl 13) or (B shr 19)) * XXH_PRIME1;
      W := Pointer(P + 8);
      C := C + W^ * XXH_PRIME2;
      C := ((C shl 13) or (C shr 19)) * XXH_PRIME1;
      W := Pointer(P + 12);
      D := D + W^ * XXH_PRIME2;
      D := ((D shl 13) or (D shr 19)) * XXH_PRIME1;
      P := P + 16;
      N := N - 16;
    end;
    H := ((A shl 1) or (A shr 31)) + ((B shl 7) or (B shr 25)) +
      ((C shl 12) or (C shr 20)) + ((D shl 18) or (D shr 14));
  end
  else
    H := ASeed + XXH_PRIME5;
  H := H + UInt32(ACount);
  while N >= 4 do
  begin
    W := Pointer(P);
    H := H + W^ * XXH_PRIME3;
    H := ((H shl 17) or (H shr 15)) * XXH_PRIME4;
    P := P + 4;
    N := N - 4;
  end;
  while N > 0 do
  begin
    H := H + P^ * XXH_PRIME5;
    H := ((H shl 11) or (H shr 21)) * XXH_PRIME1;
    P := P + 1;
    N := N - 1;
  end;
  H := (H xor (H shr 15)) * XXH_PRIME2;
  H := (H xor (H shr 13)) * XXH_PRIME3;
  Result := H xor (H shr 16);
end;

initialization
  {$IFNDEF CPUARM64}
  BuildCrcTable();
  GHasSse42 := CpuidSse42() <> 0;
  {$ENDIF}
  BuildCrc32cTable();

end.
