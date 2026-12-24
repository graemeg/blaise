{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.asmarm64;

{ Byte-level tests for the AArch64 internal assembler (macos-arm64
  Phase 1b).  Expected encodings are the architectural A64 words
  (cross-checked against the ARM ARM tables; behavioural confirmation
  happens on real Apple Silicon in Phase 6). }

interface

uses
  SysUtils, blaise.testing, uStrCompat, blaise.container.writer,
  blaise.machowriter, blaise.machoreader, blaise.assembler.arm64;

type
  TArm64AsmTests = class(TTestCase)
  private
    { Assemble one .text body and return the __text words. }
    function TextWords(const ABody: string; out AFile: TMachOFile): TMoSection;
    function WordAt(ASec: TMoSection; AIdx: Int): Int;
    procedure AssertWord(const AAsm: string; AExpected: Int);
    procedure AssertAsmRaises(const AAsm: string);
  published
    procedure TestNopRet;
    procedure TestAddSubSpRegisterUsesExtendedForm;
    procedure TestPrologueEpilogue_StpLdp;
    procedure TestAddSubImm;
    procedure TestAddSubCmpReg;
    procedure TestMovFamily;
    procedure TestMulDiv;
    { The CRC-32 and CRC-32C instructions (ARMv8 CRC extension): crc32x
      takes a 64-bit data register and sets sf while its accumulator and
      result stay 32-bit; encodings taken from the system assembler. }
    procedure TestCrc32;
    { A CRC operand of the wrong width is an error, not a wrong instruction. }
    procedure TestCrc32_WrongRegisterWidth_Raises;
    { The AES instructions (FEAT_AES) on vN.16b operands; encodings taken
      from the system assembler (clang -c, objdump). }
    procedure TestAesRounds;
    { pmull/pmull2 (FEAT_PMULL), the 64x64 -> 128 carry-less multiply. }
    procedure TestPmull;
    { Vector eor/and/orr on all 128 bits. }
    procedure TestVectorLogic;
    { The 64-bit element moves umov (mov xD, vN.d[i]) and ins
      (mov vD.d[i], xN). }
    procedure TestVectorElementMoves;
    { ldr/str of a 128-bit q register: scaled, unscaled, pre- and
      post-indexed. }
    procedure TestQRegisterLoadStore;
    { rev, the general-register byte swap. }
    procedure TestRev;
    { A vector operand of the wrong arrangement or kind is an error, not a
      wrong instruction. }
    procedure TestVectorOperands_WrongShape_Raises;
    procedure TestLogicAndShifts;
    { Logical (bitmask) immediates: every element size 2..64, rotated runs,
      both register widths -- encodings taken from the system assembler. }
    procedure TestLogicImmediates;
    { An immediate that is no rotated run of ones (or is 0 / all ones) has
      no bitmask encoding and must be an error, not a wrong instruction. }
    procedure TestLogicImmediate_NotEncodable_Raises;
    procedure TestLoadsStores;
    procedure TestLoadStore_UnscaledAutoDowngrade;
    procedure TestFloatOps;
    procedure TestLocalBranches_ResolveToDeltas;
    { A conditional branch whose target is beyond its reach (b.cond / cbz
      +-1 MiB, tbz +-32 KiB) is relaxed to the inverted branch over a b,
      instead of encoding a wrapped offset. }
    procedure TestFarConditionalBranches_Relaxed;
    { A data directive's value must fit its width, read as signed or
      unsigned; a wider one is an error, not truncated. }
    procedure TestDataDirective_ValueTooWide_Raises;
    procedure TestBlUndefined_EmitsBranch26;
    procedure TestAdrpAddPair_EmitsPageRelocs;
    procedure TestGotAndTlvRelocs;
    { BUG-20260726-arm64-asm-hash-comment — a '#' opening a line is a comment;
      '#' elsewhere is an immediate prefix and must stay one. }
    procedure TestHashLineComment_IgnoredButImmediatesKept;
    procedure TestDataDirectives_QuadSymbolReloc;
    procedure TestAsciiWithSemicolonAndSlashes;
    { a '#' after a string's closing quote, or after a float literal, is a
      trailing comment (the OPDF companion's `.ascii "A"  # Value`); a '#'
      inside the string is data }
    procedure TestAsciiAndDouble_TrailingHashComment;
    procedure TestExplicitWidthDataDirectives;
    procedure TestDataDirective_LabelDifference;
    procedure TestCsetAndConditionals;
    procedure TestLseAtomics;
    { Sync.Atomics: every LSE read-modify-write in each ordering suffix
      (none, A, L, AL), in both widths, and the load-acquire, store-release
      and barrier instructions the memory orders lower to }
    procedure TestLseAtomics_EveryOrderingSuffix;
    procedure TestLoadAcquireStoreRelease;
    procedure TestDmbBarriers;
    procedure TestErrors_HaveLineNumbers;
    { stp/ldp of FP registers (the d0..d3 save around a call, d8..d15) use
      the SIMD&FP pair encoding.  They were encoded as the integer pair:
      `stp d0, d1, [sp, #-16]!` saved x0 and x1. }
    procedure TestFPRegisterPairs;
    { .blaise.imports on Mach-O: __BLAISE,__blaise_imports, which the Mach-O
      linker drops with the rest of the __BLAISE segment. }
    procedure TestImportsSection_BlaiseSegment;
  end;

implementation

function TArm64AsmTests.TextWords(const ABody: string;
  out AFile: TMachOFile): TMoSection;
begin
  AFile := ParseMachO(AssembleArm64ToBytes(ABody), 'arm64probe');
  Result := AFile.FindSection('__TEXT', '__text');
  AssertTrue('__text present', Result <> nil);
end;

function TArm64AsmTests.WordAt(ASec: TMoSection; AIdx: Int): Int;
begin
  Result := StrAt(ASec.Data, AIdx * 4)
    or (StrAt(ASec.Data, AIdx * 4 + 1) shl 8)
    or (StrAt(ASec.Data, AIdx * 4 + 2) shl 16)
    or (StrAt(ASec.Data, AIdx * 4 + 3) shl 24);
end;

procedure TArm64AsmTests.AssertWord(const AAsm: string; AExpected: Int);
var
  F: TMachOFile;
  T: TMoSection;
begin
  T := TextWords(AAsm + LineEnding, F);
  try
    AssertEquals('encoding of "' + AAsm + '"', AExpected, WordAt(T, 0));
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestImportsSection_BlaiseSegment;
var
  F: TMachOFile;
  S: TMoSection;
begin
  F := ParseMachO(AssembleArm64ToBytes(
    '.text' + LineEnding +
    #9'ret' + LineEnding +
    '.section __BLAISE,__blaise_imports' + LineEnding +
    #9'.ascii "_abs"' + LineEnding +
    #9'.byte 0' + LineEnding +
    #9'.ascii "c"' + LineEnding +
    #9'.byte 0' + LineEnding), 'arm64imports');
  try
    S := F.FindSection('__BLAISE', '__blaise_imports');
    AssertTrue('__blaise_imports present', S <> nil);
    AssertEquals('the pair', '_abs'#0'c'#0, S.Data);
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestAddSubSpRegisterUsesExtendedForm;
begin
  { add/sub with a REGISTER third operand has two forms.  The shifted-register
    form (base $0B000000) decodes register 31 as XZR; only the EXTENDED form
    (base $0B200000, option UXTX) decodes it as SP.

    The assembler used the shifted form unconditionally, so the prologue's
    `sub sp, sp, x16` — the way a frame LARGER than the 4095-byte immediate
    limit is reserved — assembled as `sub xzr, xzr, x16`: a no-op.  Every
    function with a frame over 4095 bytes therefore never reserved its stack,
    leaving its locals below sp to be overwritten by the next callee's
    prologue push (macOS arm64, 2026-07-23).  Small frames use the immediate
    form, which encodes 31 as sp correctly, which is why only large-frame
    functions were affected.

    0xCB3063FF = sub sp, sp, x16, uxtx #0   (correct)
    0xCB1003FF = sub xzr, xzr, x16          (the no-op it used to emit) }
  AssertWord('sub sp, sp, x16', Int32($CB3063FF));
  AssertWord('add sp, sp, x16', Int32($8B3063FF));
  { a non-sp register operand keeps the shifted form }
  AssertWord('sub x0, x1, x2', Int32($CB020020));
end;

procedure TArm64AsmTests.TestNopRet;
begin
  AssertWord('nop', Int32($D503201F));
  AssertWord('ret', Int32($D65F03C0));
  AssertWord('brk #0', Int32($D4200000));
end;

procedure TArm64AsmTests.TestPrologueEpilogue_StpLdp;
begin
  { the canonical frame save/restore pair }
  AssertWord('stp x29, x30, [sp, #-16]!', Int32($A9BF7BFD));
  AssertWord('ldp x29, x30, [sp], #16', Int32($A8C17BFD));
  AssertWord('stp x19, x20, [sp, #16]', Int32($A90153F3));
  AssertWord('mov x29, sp', Int32($910003FD));
end;

procedure TArm64AsmTests.TestAddSubImm;
begin
  AssertWord('add x0, x1, #4', Int32($91001020));
  AssertWord('sub sp, sp, #32', Int32($D10083FF));
  AssertWord('subs w0, w1, #1', Int32($71000420));
  AssertWord('cmp w0, #0', Int32($7100001F));
end;

procedure TArm64AsmTests.TestAddSubCmpReg;
begin
  AssertWord('add x0, x1, x2', Int32($8B020020));
  AssertWord('sub w3, w4, w5', Int32($4B050083));
  AssertWord('cmp x1, x2', Int32($EB02003F));
  AssertWord('neg x0, x1', Int32($CB0103E0));
end;

procedure TArm64AsmTests.TestMovFamily;
begin
  AssertWord('movz w0, #5', Int32($528000A0));
  AssertWord('movk x0, #1, lsl #16', Int32($F2A00020));
  AssertWord('mov x1, x2', Int32($AA0203E1));
  AssertWord('mov w0, #7', Int32($528000E0));
  AssertWord('mov x0, #-1', Int32($92800000));
end;

procedure TArm64AsmTests.TestMulDiv;
begin
  AssertWord('mul x0, x1, x2', Int32($9B027C20));
  AssertWord('sdiv x0, x1, x2', Int32($9AC20C20));
  AssertWord('udiv w0, w1, w2', Int32($1AC20820));
  AssertWord('msub x0, x1, x2, x3', Int32($9B028C20));
end;

procedure TArm64AsmTests.TestCrc32;
begin
  AssertWord('crc32b w0, w1, w2', Int32($1AC24020));
  AssertWord('crc32h w3, w4, w5', Int32($1AC54483));
  AssertWord('crc32w w6, w7, w8', Int32($1AC848E6));
  AssertWord('crc32x w9, w10, x11', Int32($9ACB4D49));
  AssertWord('crc32cb w0, w1, w2', Int32($1AC25020));
  AssertWord('crc32cx w9, w10, x11', Int32($9ACB5D49));
  AssertWord('crc32x w0, w0, x30', Int32($9ADE4C00));
end;

procedure TArm64AsmTests.TestCrc32_WrongRegisterWidth_Raises;
begin
  AssertAsmRaises('crc32x w0, w1, w2');
  AssertAsmRaises('crc32b w0, w1, x2');
  AssertAsmRaises('crc32w x0, w1, w2');
  AssertAsmRaises('crc32x w0, x1, x2');
end;

procedure TArm64AsmTests.TestAesRounds;
begin
  AssertWord('aese v0.16b, v16.16b', Int32($4E284A00));
  AssertWord('aesd v1.16b, v31.16b', Int32($4E285BE1));
  AssertWord('aesmc v0.16b, v0.16b', Int32($4E286800));
  AssertWord('aesimc v2.16b, v3.16b', Int32($4E287862));
end;

procedure TArm64AsmTests.TestPmull;
begin
  AssertWord('pmull v2.1q, v0.1d, v16.1d', Int32($0EF0E002));
  AssertWord('pmull2 v3.1q, v1.2d, v17.2d', Int32($4EF1E023));
end;

procedure TArm64AsmTests.TestVectorLogic;
begin
  AssertWord('eor v0.16b, v0.16b, v30.16b', Int32($6E3E1C00));
  AssertWord('eor v31.16b, v1.16b, v2.16b', Int32($6E221C3F));
  AssertWord('and v1.16b, v2.16b, v3.16b', Int32($4E231C41));
  AssertWord('orr v1.16b, v2.16b, v3.16b', Int32($4EA31C41));
  { the scalar forms are unchanged }
  AssertWord('eor x0, x1, x2', Int32($CA020020));
end;

procedure TArm64AsmTests.TestVectorElementMoves;
begin
  AssertWord('mov x8, v2.d[0]', Int32($4E083C48));
  AssertWord('mov x9, v2.d[1]', Int32($4E183C49));
  AssertWord('umov x10, v31.d[1]', Int32($4E183FEA));
  AssertWord('mov v4.d[1], x5', Int32($4E181CA4));
  AssertWord('ins v4.d[0], x30', Int32($4E081FC4));
end;

procedure TArm64AsmTests.TestQRegisterLoadStore;
begin
  AssertWord('ldr q16, [x0]', Int32($3DC00010));
  AssertWord('ldr q30, [x0, #224]', Int32($3DC0381E));
  AssertWord('str q1, [x3, #16]', Int32($3D800461));
  AssertWord('ldr q0, [x2], #16', Int32($3CC10440));
  AssertWord('str q0, [x3], #16', Int32($3C810460));
  AssertWord('ldr q5, [x1, #-16]!', Int32($3CDF0C25));
  { a negative offset takes the unscaled ldur form }
  AssertWord('ldr q5, [x1, #-16]', Int32($3CDF0025));
end;

procedure TArm64AsmTests.TestRev;
begin
  AssertWord('rev x6, x6', Int32($DAC00CC6));
  AssertWord('rev x7, x30', Int32($DAC00FC7));
  AssertWord('rev w1, w2', Int32($5AC00841));
end;

procedure TArm64AsmTests.TestVectorOperands_WrongShape_Raises;
begin
  AssertAsmRaises('aese v0.2d, v1.16b');
  AssertAsmRaises('aesmc v0.16b, x1');
  AssertAsmRaises('pmull v2.1q, v0.2d, v1.2d');
  AssertAsmRaises('pmull2 v2.1q, v0.1d, v1.1d');
  AssertAsmRaises('eor v0.16b, v1.16b, x2');
  AssertAsmRaises('mov x0, v1.d[2]');
  AssertAsmRaises('mov w0, v1.d[0]');
  AssertAsmRaises('rev x0, w1');
  AssertAsmRaises('ldrb q0, [x1]');
end;

procedure TArm64AsmTests.TestLogicAndShifts;
begin
  AssertWord('and x0, x1, x2', Int32($8A020020));
  AssertWord('orr x0, x1, x2', Int32($AA020020));
  AssertWord('eor w0, w1, w2', Int32($4A020020));
  AssertWord('lsl x0, x1, x2', Int32($9AC22020));
  AssertWord('lsr x0, x1, #3', Int32($D343FC20));
  AssertWord('lsl x0, x1, #4', Int32($D37CEC20));
  AssertWord('asr w0, w1, #1', Int32($13017C20));
  AssertWord('sxtw x0, w0', Int32($93407C00));
end;

procedure TArm64AsmTests.TestLogicImmediates;
begin
  AssertWord('and x0, x0, #0xff', Int32($92401C00));
  AssertWord('and w0, w0, #0xff', Int32($12001C00));
  AssertWord('orr x0, x1, #0x5555555555555555', Int32($B200F020));
  AssertWord('eor x2, x3, #0xff00ff00ff00ff00', Int32($D2089C62));
  AssertWord('ands w0, w1, #0x80000000', Int32($72010020));
  AssertWord('and x0, x1, #0xfffffffffffffffe', Int32($927FF820));
  AssertWord('and w0, w1, #0xfffffffe', Int32($121F7820));
  AssertWord('and x0, x1, #0x8000000000000001', Int32($92410420));
  AssertWord('ands x9, x10, #0xf0', Int32($F27C0D49));
  AssertWord('orr w3, w4, #0x3c3c3c3c', Int32($3206CC83));
end;

procedure TArm64AsmTests.AssertAsmRaises(const AAsm: string);
var
  Raised: Boolean;
begin
  Raised := False;
  try
    AssembleArm64ToBytes(AAsm + LineEnding);
  except
    on E: EArm64Assembler do
      Raised := True;
  end;
  AssertTrue(AAsm + ' raises', Raised);
end;

procedure TArm64AsmTests.TestLogicImmediate_NotEncodable_Raises;
begin
  AssertAsmRaises('and x0, x1, #0');
  AssertAsmRaises('and x0, x1, #0x1234');
  AssertAsmRaises('and x0, x1, #0xffffffffffffffff');
  AssertAsmRaises('and w0, w1, #0xffffffff');
end;

procedure TArm64AsmTests.TestLoadsStores;
begin
  AssertWord('ldr x0, [x1, #8]', Int32($F9400420));
  AssertWord('str x0, [sp]', Int32($F90003E0));
  AssertWord('ldr w2, [x3, #4]', Int32($B9400462));
  AssertWord('ldrb w0, [x1]', Int32($39400020));
  AssertWord('strb w0, [x1, #1]', Int32($39000420));
  AssertWord('ldrh w0, [x1]', Int32($79400020));
  AssertWord('ldrsw x0, [x1]', Int32($B9800020));
  AssertWord('ldur x0, [x1, #-8]', Int32($F85F8020));
  { single-register pre/post-index — the backend's stack brackets }
  AssertWord('str x0, [sp, #-16]!', Int32($F81F0FE0));
  AssertWord('ldr x9, [sp], #16', Int32($F84107E9));
  AssertWord('ldr d0, [x1, #8]', Int32($FD400420));
  AssertWord('str d0, [sp]', Int32($FD0003E0));
end;

procedure TArm64AsmTests.TestLoadStore_UnscaledAutoDowngrade;
var
  F: TMachOFile;
  T: TMoSection;
  UrWord: Int;
begin
  { A plain ldr/str whose offset is not a multiple of the access size, or is
    negative, cannot use the scaled 12-bit form but IS a valid unscaled
    ldur/stur in [-256..255].  GNU as auto-selects ldur/stur there; the internal
    assembler now does too — so `ldr x0, [x1, #20]` assembles identically to
    `ldur x0, [x1, #20]` instead of raising.  (Exposed by the arm64 self-compile
    of the whole compiler, which emits such loads.) }
  T := TextWords('ldur x0, [x1, #20]' + LineEnding, F);
  try UrWord := WordAt(T, 0); finally F.Free(); end;
  AssertWord('ldr x0, [x1, #20]', UrWord);

  T := TextWords('stur x0, [x1, #-4]' + LineEnding, F);
  try UrWord := WordAt(T, 0); finally F.Free(); end;
  AssertWord('str x0, [x1, #-4]', UrWord);

  T := TextWords('ldur w2, [x3, #3]' + LineEnding, F);
  try UrWord := WordAt(T, 0); finally F.Free(); end;
  AssertWord('ldr w2, [x3, #3]', UrWord);

  { the FP registers too: `stur s0, [x29, #-24]` (a Single stored to a frame
    slot) raised "unscaled/negative load-store offset" -- the FP branch
    always took the scaled form.  Words from Apple's `as`. }
  AssertWord('stur s0, [x29, #-24]', Int32($BC1E83A0));
  AssertWord('ldur d0, [x29, #-8]', Int32($FC5F83A0));
  AssertWord('str s1, [x29, #-4]', Int32($BC1FC3A1));
  AssertWord('ldr d2, [x9, #3]', Int32($FC403122));
end;

procedure TArm64AsmTests.TestFloatOps;
begin
  AssertWord('fadd d0, d1, d2', Int32($1E622820));
  AssertWord('fsub d0, d1, d2', Int32($1E623820));
  AssertWord('fmul d0, d1, d2', Int32($1E620820));
  AssertWord('fdiv d0, d1, d2', Int32($1E621820));
  AssertWord('fcmp d0, d1', Int32($1E612000));
  AssertWord('fcmp d0, #0.0', Int32($1E602008));
  AssertWord('scvtf d0, x1', Int32($9E620020));
  AssertWord('scvtf s0, x1', Int32($9E220020));
  { the unsigned conversion (clang-verified) }
  AssertWord('ucvtf d0, x1', Int32($9E630020));
  AssertWord('ucvtf s3, x7', Int32($9E2300E3));
  AssertWord('fcvtzs x0, d1', Int32($9E780020));
  { round to nearest, ties to even -- the Round builtin (clang-verified) }
  AssertWord('fcvtns x0, d1', Int32($9E600020));
  AssertWord('fcvtns x3, d7', Int32($9E6000E3));
  AssertWord('fmov d0, x1', Int32($9E670020));
  AssertWord('fmov x0, d1', Int32($9E660020));
  AssertWord('fmov d0, d1', Int32($1E604020));
  { unary minus on a float flips the sign bit (Apple `as`) }
  AssertWord('fneg d0, d1', Int32($1E614020));
  AssertWord('fneg s2, s3', Int32($1E214062));
  { precision conversions + 32-bit fp load/store (Single support) }
  AssertWord('fcvt d0, s1', Int32($1E22C020));
  AssertWord('fcvt s2, d3', Int32($1E624062));
  AssertWord('ldr s0, [x9, #8]', Int32($BD400920));
  AssertWord('str s1, [x9, #4]', Int32($BD000521));
  { fp pre/post-index — the backend's float stack brackets }
  AssertWord('str d0, [sp, #-16]!', Int32($FC1F0FE0));
  AssertWord('ldr d0, [sp], #16', Int32($FC4107E0));
end;

procedure TArm64AsmTests.TestLocalBranches_ResolveToDeltas;
var
  F: TMachOFile;
  T: TMoSection;
begin
  T := TextWords(
    'top:' + LineEnding +
    'nop' + LineEnding +
    'b top' + LineEnding +          { delta -4 -> imm26 = -1 }
    'cbz x0, top' + LineEnding +    { delta -8 -> imm19 = -2 }
    'b.eq top' + LineEnding, F);
  try
    AssertEquals('b back by one word',
      Int32($17FFFFFF), WordAt(T, 1));
    AssertEquals('cbz back by two words',
      Int32($B4FFFFC0), WordAt(T, 2));
    AssertEquals('b.eq back by three words',
      Int32($54FFFFA0), WordAt(T, 3));
    AssertEquals('no relocations for local branches', 0, T.Relocs.Count);
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestFarConditionalBranches_Relaxed;
var
  F: TMachOFile;
  T: TMoSection;
begin
  { mid is 40,024 bytes in (beyond tbz's reach), far 1,140,028 (beyond
    b.cond's and cbz's); the last branch reaches back past 1 MiB. }
  T := TextWords(
    'b.eq far' + LineEnding +
    'cbz x1, far' + LineEnding +
    'tbnz w2, #3, mid' + LineEnding +
    '.zero 40000' + LineEnding +
    'mid:' + LineEnding +
    'nop' + LineEnding +
    '.zero 1100000' + LineEnding +
    'far:' + LineEnding +
    'ret' + LineEnding +
    'cbnz x3, mid' + LineEnding, F);
  try
    AssertEquals('b.eq far -> b.ne +8', Int32($54000041), WordAt(T, 0));
    AssertEquals('  then b far', Int32($1404594E), WordAt(T, 1));
    AssertEquals('cbz x1 far -> cbnz x1 +8', Int32($B5000041), WordAt(T, 2));
    AssertEquals('  then b far', Int32($1404594C), WordAt(T, 3));
    AssertEquals('tbnz w2 #3 mid -> tbz w2 #3 +8', Int32($36180042), WordAt(T, 4));
    AssertEquals('  then b mid', Int32($14002711), WordAt(T, 5));
    AssertEquals('backward cbnz x3 mid -> cbz x3 +8', Int32($B4000043),
      WordAt(T, 285008));
    AssertEquals('  then b mid', Int32($17FBCDC5), WordAt(T, 285009));
    AssertEquals('no relocations for local branches', 0, T.Relocs.Count);
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestDataDirective_ValueTooWide_Raises;
begin
  AssembleArm64ToBytes('.data' + LineEnding + '.byte 255, -128' + LineEnding +
    '.hword 65535, -1' + LineEnding + '.word 4294967295, -1' + LineEnding);
  AssertAsmRaises('.data' + LineEnding + '.byte 256');
  AssertAsmRaises('.data' + LineEnding + '.hword 65536');
  AssertAsmRaises('.data' + LineEnding + '.word 4294967296');
  AssertAsmRaises('.data' + LineEnding + '.word -2147483649');
end;

procedure TArm64AsmTests.TestBlUndefined_EmitsBranch26;
var
  F: TMachOFile;
  T: TMoSection;
begin
  T := TextWords('bl _puts' + LineEnding, F);
  try
    AssertEquals(Int32($94000000), WordAt(T, 0));
    AssertEquals(1, T.Relocs.Count);
    AssertEquals(ARM64_RELOC_BRANCH26, T.Relocs.Get(0).RType);
    AssertTrue(T.Relocs.Get(0).PcRel);
    AssertEquals('_puts',
      F.Symbols.Get(T.Relocs.Get(0).SymbolNum).Name);
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestAdrpAddPair_EmitsPageRelocs;
var
  F: TMachOFile;
  T: TMoSection;
begin
  T := TextWords(
    'adrp x0, _gvar@PAGE' + LineEnding +
    'add x0, x0, _gvar@PAGEOFF' + LineEnding +
    'ldr x1, [x0, _gvar@PAGEOFF]' + LineEnding +
    '.data' + LineEnding +
    '_gvar:' + LineEnding +
    '.quad 42' + LineEnding, F);
  try
    AssertEquals(3, T.Relocs.Count);
    AssertEquals(ARM64_RELOC_PAGE21, T.Relocs.Get(0).RType);
    AssertTrue('page21 pc-relative', T.Relocs.Get(0).PcRel);
    AssertEquals(ARM64_RELOC_PAGEOFF12, T.Relocs.Get(1).RType);
    AssertEquals(ARM64_RELOC_PAGEOFF12, T.Relocs.Get(2).RType);
    { the target is the DEFINED local _gvar, not a minted extern }
    AssertTrue('_gvar defined in __data',
      not F.Symbols.Get(T.Relocs.Get(0).SymbolNum).IsUndef());
    AssertEquals('adrp word', Int32($90000000), WordAt(T, 0));
    AssertEquals('add-pageoff word', Int32($91000000), WordAt(T, 1));
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestHashLineComment_IgnoredButImmediatesKept;
var
  F: TMachOFile;
  T: TMoSection;
begin
  { GNU as treats a '#' that OPENS a line as a comment, and cpp line markers
    ('# 12 "file.pas"') look the same.  The arm64 assembler had no such rule, so
    any '#' line came back as 'unknown instruction: #'.
    The rule can only apply at the START of a line: on AArch64 '#' introduces an
    immediate, so a blanket comment character would eat every immediate operand.
    Both halves are asserted here — the comment lines vanish, and the two
    instructions around them still encode with their immediates intact. }
  T := TextWords(
    '# OPDF debug companion file — generated by Blaise compiler' + LineEnding +
    '# 12 "prog.pas"' + LineEnding +
    'mov x0, #5' + LineEnding +
    '   # an indented comment is still a comment' + LineEnding +
    'add x1, x0, #7' + LineEnding, F);
  try
    { two instructions, four words would mean a comment leaked through }
    AssertEquals('only the two instructions were encoded', 8, Int32(T.Size));
    { mov x0, #5  -> MOVZ x0, #5   = 0xD2800000 or (5 shl 5) }
    AssertEquals('mov immediate survived',
      Int32($D2800000) or (5 shl 5), WordAt(T, 0));
    { add x1, x0, #7 -> 0x91000000 or (7 shl 10) or (0 shl 5) or 1 }
    AssertEquals('add immediate survived',
      Int32($91000000) or (7 shl 10) or 1, WordAt(T, 1));
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestGotAndTlvRelocs;
var
  F: TMachOFile;
  T: TMoSection;
begin
  T := TextWords(
    'adrp x0, _ext@GOTPAGE' + LineEnding +
    'ldr x0, [x0, _ext@GOTPAGEOFF]' + LineEnding +
    'adrp x1, _tv@TLVPPAGE' + LineEnding +
    'ldr x1, [x1, _tv@TLVPPAGEOFF]' + LineEnding, F);
  try
    AssertEquals(4, T.Relocs.Count);
    AssertEquals(ARM64_RELOC_GOT_LOAD_PAGE21, T.Relocs.Get(0).RType);
    AssertEquals(ARM64_RELOC_GOT_LOAD_PAGEOFF12, T.Relocs.Get(1).RType);
    AssertEquals(ARM64_RELOC_TLVP_LOAD_PAGE21, T.Relocs.Get(2).RType);
    AssertEquals(ARM64_RELOC_TLVP_LOAD_PAGEOFF12, T.Relocs.Get(3).RType);
    { Both _LOAD_PAGEOFF12 kinds must sit on a real LDR word, scaled-immediate
      form with imm12 = 0 — Apple's ld rejects either relocation on anything
      else ("relocation on non-LDR instruction"), which is what made every
      object we emitted unlinkable by cc
      (BUG-20260726-arm64-tlv-nonldr-reloc).  ldr x0, [x0, #0] = 0xF9400000;
      ldr x1, [x1, #0] adds Rn=1 (bits 9:5) and Rd=1 (bits 4:0). }
    AssertEquals('got pageoff is an LDR word',
      Int32($F9400000), WordAt(T, 1));
    AssertEquals('tlv pageoff is an LDR word',
      Int32($F9400021), WordAt(T, 3));
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestDataDirectives_QuadSymbolReloc;
var
  F: TMachOFile;
  D: TMoSection;
begin
  TextWords(
    'nop' + LineEnding +
    '.data' + LineEnding +
    '.balign 8' + LineEnding +
    'ptr:' + LineEnding +
    '.quad _target' + LineEnding +
    '.word 7' + LineEnding +
    '.byte 1, 2' + LineEnding +
    '.asciz "hi"' + LineEnding, F);
  try
    D := F.FindSection('__DATA', '__data');
    AssertTrue(D <> nil);
    AssertEquals('quad slot + word + 2 bytes + "hi\0"',
      8 + 4 + 2 + 3, Int32(D.Size));
    AssertEquals(1, D.Relocs.Count);
    AssertEquals(ARM64_RELOC_UNSIGNED, D.Relocs.Get(0).RType);
    AssertEquals('8-byte width', 3, D.Relocs.Get(0).Length_);
    AssertEquals(7, StrAt(D.Data, 8));
    AssertEquals(Ord('h'), StrAt(D.Data, 14));
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestAsciiWithSemicolonAndSlashes;
var
  F: TMachOFile;
  D: TMoSection;
begin
  { The line comment-stripper must NOT treat ';' or '//' as a comment when they
    sit INSIDE a quoted string — else `.ascii ";"` loses its byte and becomes an
    unterminated `.ascii "`.  (Exposed by the arm64 self-compile, whose emitted
    string constants include semicolons and '//'.) }
  TextWords(
    'nop' + LineEnding +
    '.data' + LineEnding +
    'lbl:' + LineEnding +
    '.ascii ";"' + LineEnding +
    '.ascii "a//b"' + LineEnding, F);
  try
    D := F.FindSection('__DATA', '__data');
    AssertTrue(D <> nil);
    { one ';' byte + four bytes 'a//b' }
    AssertEquals('";" + "a//b"', 1 + 4, Int32(D.Size));
    AssertEquals('semicolon preserved', Ord(';'), StrAt(D.Data, 0));
    AssertEquals('a', Ord('a'), StrAt(D.Data, 1));
    AssertEquals('first slash preserved', Ord('/'), StrAt(D.Data, 2));
    AssertEquals('second slash preserved', Ord('/'), StrAt(D.Data, 3));
    AssertEquals('b', Ord('b'), StrAt(D.Data, 4));
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestAsciiAndDouble_TrailingHashComment;
var
  F: TMachOFile;
  D: TMoSection;
begin
  TextWords(
    'nop' + LineEnding +
    '.data' + LineEnding +
    'lbl:' + LineEnding +
    '.ascii "A"  # Value' + LineEnding +
    '.ascii "#x"  # Name' + LineEnding +
    '.double 1.5  # Value' + LineEnding, F);
  try
    D := F.FindSection('__DATA', '__data');
    AssertTrue(D <> nil);
    AssertEquals('"A" + "#x" + one double', 1 + 2 + 8, Int32(D.Size));
    AssertEquals('A', Ord('A'), StrAt(D.Data, 0));
    AssertEquals('in-string # kept', Ord('#'), StrAt(D.Data, 1));
    AssertEquals('x', Ord('x'), StrAt(D.Data, 2));
    { 1.5 = $3FF8000000000000: top byte $3F, next $F8 }
    AssertEquals('double high byte', $3F, StrAt(D.Data, 10));
    AssertEquals('double next byte', $F8, StrAt(D.Data, 9));
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestExplicitWidthDataDirectives;
var
  F: TMachOFile;
  D: TMoSection;
begin
  { .2byte/.4byte/.8byte are explicit-width (target-neutral, unlike .word,
    which is 4 bytes here and 2 on x86-64); .int/.long are 4 bytes on AArch64;
    and a '#' in a data directive's operands starts a trailing comment, as
    the OPDF companion writes it (`.int 12  # RecSize`). }
  TextWords(
    'nop' + LineEnding +
    '.data' + LineEnding +
    'lbl:' + LineEnding +
    '.2byte 513' + LineEnding +
    '.4byte 7  # a comment' + LineEnding +
    '.8byte 9' + LineEnding +
    '.int 3' + LineEnding +
    '.long 4' + LineEnding, F);
  try
    D := F.FindSection('__DATA', '__data');
    AssertTrue(D <> nil);
    AssertEquals('2 + 4 + 8 + 4 + 4 bytes', 22, Int32(D.Size));
    AssertEquals('.2byte low', 1, StrAt(D.Data, 0));
    AssertEquals('.2byte high', 2, StrAt(D.Data, 1));
    AssertEquals('.4byte value, comment ignored', 7, StrAt(D.Data, 2));
    AssertEquals('.8byte value', 9, StrAt(D.Data, 6));
    AssertEquals('.int value', 3, StrAt(D.Data, 14));
    AssertEquals('.long value', 4, StrAt(D.Data, 18));
  finally
    F.Free();
  end;
end;

procedure TArm64AsmTests.TestDataDirective_LabelDifference;
var
  F: TMachOFile;
  D: TMoSection;
  Raised: Boolean;
begin
  { `.4byte A - B` with both labels in one section is an assemble-time
    constant -- the OPDF companion writes its RecordOffset this way.  It
    used to reach ParseImmediate, whose lenient StrToInt64 turned it into 0
    without a word; with a validating StrToInt it is an EConvertError. }
  TextWords(
    'nop' + LineEnding +
    '.data' + LineEnding +
    'lstart:' + LineEnding +
    '.4byte lmid - lstart  # forward, comment ignored' + LineEnding +
    '.8byte 0' + LineEnding +
    'lmid:' + LineEnding +
    '.2byte lstart - lmid' + LineEnding +
    '.8byte lend - lstart' + LineEnding +
    'lend:' + LineEnding, F);
  try
    D := F.FindSection('__DATA', '__data');
    AssertTrue(D <> nil);
    AssertEquals('lmid - lstart = 12', 12, StrAt(D.Data, 0));
    AssertEquals('lstart - lmid = -12 (low byte)', 244, StrAt(D.Data, 12));
    AssertEquals('lstart - lmid = -12 (high byte)', 255, StrAt(D.Data, 13));
    AssertEquals('lend - lstart = 22', 22, StrAt(D.Data, 14));
  finally
    F.Free();
  end;
  { across sections the difference is not a constant: an error, never 0 }
  Raised := False;
  try
    AssembleArm64ToBytes(
      'ltext:' + LineEnding + 'nop' + LineEnding +
      '.data' + LineEnding + 'ldata:' + LineEnding +
      '.4byte ldata - ltext' + LineEnding);
  except
    on E: Exception do Raised := True;
  end;
  AssertTrue('cross-section difference is rejected', Raised);
end;

procedure TArm64AsmTests.TestCsetAndConditionals;
begin
  { cset w0, eq  ->  csinc w0, wzr, wzr, ne }
  AssertWord('cset w0, eq', Int32($1A9F17E0));
  AssertWord('cset x0, lt', Int32($9A9FA7E0));
end;

procedure TArm64AsmTests.TestLseAtomics;
begin
  { LSE atomics for runtime.atomic.arm64 (acquire+release variants only —
    that is what ARC and the allocator's remote-free queue need).
    Reference encodings cross-checked against GNU as. }
  AssertWord('ldaddal w1, w2, [x0]', Int32($B8E10002));
  AssertWord('ldaddal x1, x9, [x0]', Int32($F8E10009));
  AssertWord('swpal x1, x9, [x0]', Int32($F8E18009));
  AssertWord('swpal w1, w2, [x0]', Int32($B8E18002));
  AssertWord('casal x1, x2, [x0]', Int32($C8E1FC02));
  AssertWord('casal w1, w2, [x0]', Int32($88E1FC02));
end;

procedure TArm64AsmTests.TestLseAtomics_EveryOrderingSuffix;
begin
  { LDADD/LDCLR/LDEOR/LDSET/SWP/CAS with no suffix (relaxed), A (acquire),
    L (release) and AL (acq_rel, seq_cst): bit 23 is A, bit 22 is R (L) for
    the memory operations; CAS has L at bit 22 and o0 (release) at bit 15.
    Reference encodings from clang -c -arch arm64 and objdump. }
  AssertWord('ldadd w1, w9, [x0]', Int32($B8210009));
  AssertWord('ldadda w1, w9, [x0]', Int32($B8A10009));
  AssertWord('ldaddl w1, w9, [x0]', Int32($B8610009));
  AssertWord('ldaddal w1, w9, [x0]', Int32($B8E10009));
  AssertWord('ldclr w1, w9, [x0]', Int32($B8211009));
  AssertWord('ldclra w1, w9, [x0]', Int32($B8A11009));
  AssertWord('ldclrl w1, w9, [x0]', Int32($B8611009));
  AssertWord('ldclral w1, w9, [x0]', Int32($B8E11009));
  AssertWord('ldeor w1, w9, [x0]', Int32($B8212009));
  AssertWord('ldeora w1, w9, [x0]', Int32($B8A12009));
  AssertWord('ldeorl w1, w9, [x0]', Int32($B8612009));
  AssertWord('ldeoral w1, w9, [x0]', Int32($B8E12009));
  AssertWord('ldset w1, w9, [x0]', Int32($B8213009));
  AssertWord('ldseta w1, w9, [x0]', Int32($B8A13009));
  AssertWord('ldsetl w1, w9, [x0]', Int32($B8613009));
  AssertWord('ldsetal w1, w9, [x0]', Int32($B8E13009));
  AssertWord('swp w1, w9, [x0]', Int32($B8218009));
  AssertWord('swpa w1, w9, [x0]', Int32($B8A18009));
  AssertWord('swpl w1, w9, [x0]', Int32($B8618009));
  AssertWord('swpal w1, w9, [x0]', Int32($B8E18009));
  AssertWord('cas w10, w2, [x0]', Int32($88AA7C02));
  AssertWord('casa w10, w2, [x0]', Int32($88EA7C02));
  AssertWord('casl w10, w2, [x0]', Int32($88AAFC02));
  AssertWord('casal w10, w2, [x0]', Int32($88EAFC02));
  AssertWord('ldadd x1, x9, [x0]', Int32($F8210009));
  AssertWord('ldadda x1, x9, [x0]', Int32($F8A10009));
  AssertWord('ldaddl x1, x9, [x0]', Int32($F8610009));
  AssertWord('ldaddal x1, x9, [x0]', Int32($F8E10009));
  AssertWord('ldclr x1, x9, [x0]', Int32($F8211009));
  AssertWord('ldclra x1, x9, [x0]', Int32($F8A11009));
  AssertWord('ldclrl x1, x9, [x0]', Int32($F8611009));
  AssertWord('ldclral x1, x9, [x0]', Int32($F8E11009));
  AssertWord('ldeor x1, x9, [x0]', Int32($F8212009));
  AssertWord('ldeora x1, x9, [x0]', Int32($F8A12009));
  AssertWord('ldeorl x1, x9, [x0]', Int32($F8612009));
  AssertWord('ldeoral x1, x9, [x0]', Int32($F8E12009));
  AssertWord('ldset x1, x9, [x0]', Int32($F8213009));
  AssertWord('ldseta x1, x9, [x0]', Int32($F8A13009));
  AssertWord('ldsetl x1, x9, [x0]', Int32($F8613009));
  AssertWord('ldsetal x1, x9, [x0]', Int32($F8E13009));
  AssertWord('swp x1, x9, [x0]', Int32($F8218009));
  AssertWord('swpa x1, x9, [x0]', Int32($F8A18009));
  AssertWord('swpl x1, x9, [x0]', Int32($F8618009));
  AssertWord('swpal x1, x9, [x0]', Int32($F8E18009));
  AssertWord('cas x10, x2, [x0]', Int32($C8AA7C02));
  AssertWord('casa x10, x2, [x0]', Int32($C8EA7C02));
  AssertWord('casl x10, x2, [x0]', Int32($C8AAFC02));
  AssertWord('casal x10, x2, [x0]', Int32($C8EAFC02));
  AssertWord('ldaddal x27, x28, [x29]', Int32($F8FB03BC));
end;

procedure TArm64AsmTests.TestLoadAcquireStoreRelease;
begin
  { LDAR and STLR, both widths, with a high base register and sp.
    Reference encodings from clang -c -arch arm64 and objdump. }
  AssertWord('ldar w0, [x0]', Int32($88DFFC00));
  AssertWord('stlr w1, [x0]', Int32($889FFC01));
  AssertWord('ldar x0, [x0]', Int32($C8DFFC00));
  AssertWord('stlr x1, [x0]', Int32($C89FFC01));
  AssertWord('ldar x3, [x17]', Int32($C8DFFE23));
  AssertWord('stlr w5, [sp]', Int32($889FFFE5));
end;

procedure TArm64AsmTests.TestDmbBarriers;
begin
  { DMB with the inner-shareable options the fences use (ISH, ISHLD) and the
    others GNU as accepts (ISHST, SY): CRm is the option.
    Reference encodings from clang -c -arch arm64 and objdump. }
  AssertWord('dmb ish', Int32($D5033BBF));
  AssertWord('dmb ishld', Int32($D50339BF));
  AssertWord('dmb ishst', Int32($D5033ABF));
  AssertWord('dmb sy', Int32($D5033FBF));
end;

procedure TArm64AsmTests.TestErrors_HaveLineNumbers;
var
  Raised: Boolean;
  Msg: string;
begin
  Raised := False;
  Msg := '';
  try
    AssembleArm64ToBytes('nop' + LineEnding + 'frobnicate x0' + LineEnding);
  except
    on E: EArm64Assembler do
    begin
      Raised := True;
      Msg := E.Message;
    end;
  end;
  AssertTrue('unknown mnemonic raises', Raised);
  AssertTrue('message names line 2', Pos('line 2', Msg) >= 0);
end;

procedure TArm64AsmTests.TestFPRegisterPairs;
begin
  { reference words from the system assembler }
  AssertWord('stp d0, d1, [sp, #-16]!', Int32($6DBF07E0));
  AssertWord('ldp d0, d1, [sp], #16', Int32($6CC107E0));
  AssertWord('stp s2, s3, [sp, #8]', Int32($2D010FE2));
  AssertWord('stp d8, d9, [x29, #-32]', Int32($6D3E27A8));
end;

initialization
  RegisterTest(TArm64AsmTests);

end.
