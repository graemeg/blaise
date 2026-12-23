{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Compression.Lz4 (the LZ4 block and frame formats) and the XXH32
  hash its frames use.  The read side is checked against data made by the
  reference implementation (see make-lz4-vectors.sh in
  stdlib/src/test/resources/compression); the write side by round trips, by
  the format's end-of-block rules and, where it is installed, by lz4(1). }

unit Lz4.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Security.Crypto,
  Compression.Checksums, Compression.Deflate, Compression.Lz4;

type
  TXxHash32Tests = class(TTestCase)
  published
    procedure TestKnownVectors;
    procedure TestSeed;
    procedure TestBufferAtEveryAlignment;
  end;

  TLz4BlockTests = class(TTestCase)
  private
    { Compresses AData, checks the format's rules on the block, and checks
      that it decompresses to AData, also into a buffer of its exact size. }
    procedure CheckRoundTrip(const AWhat, AData: string);
  published
    procedure TestDecompress_FromReference;
    procedure TestDecompress_ByHand;
    procedure TestDecompress_OverlappingMatches;
    procedure TestDecompress_MalformedRaises;
    procedure TestDecompress_EveryTruncationRaises;
    procedure TestDecompress_DamageNeverWritesPastTheBuffer;
    procedure TestDecompress_WrongLengthRaises;
    procedure TestDecompress_ImpossibleLengthRefusedAtOnce;
    procedure TestRoundTrip_ShortLengths;
    procedure TestRoundTrip_LengthBytes;
    procedure TestRoundTrip_Kinds;
    procedure TestRoundTrip_FarMatches;
    procedure TestRoundTrip_Accelerations;
    procedure TestCompress_CompressesText;
    procedure TestCompress_StaysWithinBound;
    procedure TestCompress_CapacityIsRespected;
  end;

  TLz4FrameTests = class(TTestCase)
  published
    procedure TestDecompress_FromTool;
    procedure TestDecompress_LinkedBlocks;
    procedure TestDecompress_IndependentBlocks;
    procedure TestDecompress_ConcatenatedAndSkippable;
    procedure TestDecompress_BadHeadersRaise;
    procedure TestDecompress_DamageRaises;
    procedure TestDecompress_EveryTruncationRaises;
    procedure TestDecompress_FalseContentSizeRaises;
    procedure TestDecompress_ContentSizeZeroIsUnknown;
    procedure TestDecompress_MatchesStayInTheirBlocks;
    procedure TestDecompress_BlockOverTheFrameMaximumRaises;
    procedure TestCompress_RoundTrip;
    procedure TestCompress_IncompressibleIsStored;
    procedure TestIsLz4;
    procedure TestCompress_ReadByLz4Tool;
  end;

implementation

const
  LOREM = {$EMBEDSTR '../resources/compression/lorem.txt'};
  LOREM_BLOCK = {$EMBEDSTR '../resources/compression/lorem.lz4-block'};
  LOREM_LZ4 = {$EMBEDSTR '../resources/compression/lorem.lz4'};
  WORDS_LINKED = {$EMBEDSTR '../resources/compression/words-linked.lz4'};
  WORDS_INDEPENDENT = {$EMBEDSTR '../resources/compression/words-independent.lz4'};
  WORDS_LENGTH = 200000;
  WORDS_SHA256 = '02da72ceec9364c99e5ea6246dc3f0de0893d810630467586b69f79d44c68dc9';

type
  PTestByte = ^Byte;

function Bytes(const AValues: array of Int): string;
var
  SB: TStringBuilder;
  I: Int;
begin
  SB := TStringBuilder.Create();
  for I := 0 to High(AValues) do
    SB.AppendByte(AValues[I]);
  Result := SB.ToString();
end;

function WithByte(const S: string; AIndex, AValue: Int): string;
begin
  Result := Copy(S, 0, AIndex) + Bytes([AValue]) +
    Copy(S, AIndex + 1, Length(S) - AIndex - 1);
end;

{ ACount bytes, each below ALimit, from a linear congruential generator. }
function Noise(ACount, ALimit: Int; ASeed: UInt32 = 12345): string;
var
  SB: TStringBuilder;
  I: Int;
  X: UInt32;
begin
  SB := TStringBuilder.Create();
  X := ASeed;
  for I := 1 to ACount do
  begin
    X := X * 1103515245 + 12345;
    SB.AppendByte(Int((X shr 16) and $7FFF) mod ALimit);
  end;
  Result := SB.ToString();
end;

{ ------------------------------------------------------------------ }
{ TXxHash32Tests                                                      }
{ ------------------------------------------------------------------ }

procedure TXxHash32Tests.TestKnownVectors;
begin
  { Values computed with the reference implementation. }
  AssertEquals('empty', Int64($02CC5D05), Int64(XxHash32('')));
  AssertEquals('a', Int64($550D7456), Int64(XxHash32('a')));
  AssertEquals('abc', Int64($32D153FF), Int64(XxHash32('abc')));
  AssertEquals('123456789', Int64($937BAD67), Int64(XxHash32('123456789')));
  AssertEquals('16 bytes', Int64($C2C45B69), Int64(XxHash32('0123456789abcdef')));
  AssertEquals('39 bytes', Int64($E2293B2F),
    Int64(XxHash32('Nobody inspects the spammish repetition')));
end;

procedure TXxHash32Tests.TestSeed;
var
  SB: TStringBuilder;
  I: Int;
  S: string;
begin
  SB := TStringBuilder.Create();
  for I := 0 to 255 do
    SB.AppendByte(I);
  S := SB.ToString();
  AssertEquals('empty, seed 1', Int64($0B2CB792), Int64(XxHash32('', 1)));
  AssertEquals('256, seed 0', Int64($59441253), Int64(XxHash32(S)));
  AssertEquals('256, seeded', Int64($2F6EFC73), Int64(XxHash32(S, $9E3779B1)));
end;

procedure TXxHash32Tests.TestBufferAtEveryAlignment;
var
  Data, Part: string;
  P: PTestByte;
  Start, Count: Int;
begin
  Data := Noise(64, 256);
  P := Pointer(Data);
  for Start := 0 to 7 do
    for Count := 0 to 40 do
    begin
      Part := Copy(Data, Start, Count);
      AssertEquals(Format('%d bytes at %d', [Count, Start]),
        Int64(XxHash32(Part, 7)), Int64(XxHash32Buf(P + Start, Count, 7)));
    end;
end;

{ ------------------------------------------------------------------ }
{ TLz4BlockTests                                                      }
{ ------------------------------------------------------------------ }

{ Walks the sequences of ABlock.  Returns '' when it ends as the format
  demands of an encoder of ARawLength bytes (the last five bytes are
  literals, and the last match starts at least twelve bytes before the end),
  or what is wrong. }
function BlockRuleBroken(const ABlock: string; ARawLength: Int): string;
var
  I, O, Token, Count, B, LastMatch, LastEnd: Int;
begin
  I := 0;
  O := 0;
  LastMatch := -1;
  LastEnd := 0;
  while True do
  begin
    Token := Byte(ABlock[I]);
    I := I + 1;
    Count := Token shr 4;
    if Count = 15 then
      repeat
        B := Byte(ABlock[I]);
        I := I + 1;
        Count := Count + B;
      until B <> 255;
    I := I + Count;
    O := O + Count;
    if I >= Length(ABlock) then
      Break;
    LastMatch := O;
    B := Byte(ABlock[I]) + Byte(ABlock[I + 1]) * 256;
    if (B = 0) or (B > O) then
      Exit('offset ' + IntToStr(B) + ' at ' + IntToStr(O));
    I := I + 2;
    Count := Token and 15;
    if Count = 15 then
      repeat
        B := Byte(ABlock[I]);
        I := I + 1;
        Count := Count + B;
      until B <> 255;
    O := O + Count + 4;
    LastEnd := O;
  end;
  if (I <> Length(ABlock)) or (O <> ARawLength) then
    Exit('lengths do not add up');
  if (LastMatch >= 0) and (LastMatch > ARawLength - 12) then
    Exit('a match starts in the last 12 bytes');
  if (LastMatch >= 0) and (LastEnd > ARawLength - 5) then
    Exit('a match covers the last 5 bytes');
  Result := '';
end;

procedure TLz4BlockTests.CheckRoundTrip(const AWhat, AData: string);
var
  Comp: string;
begin
  Comp := Lz4CompressBlock(AData);
  AssertTrue(AWhat + ': within the bound',
    Length(Comp) <= Lz4CompressBound(Length(AData)));
  AssertEquals(AWhat + ': rules', '', BlockRuleBroken(Comp, Length(AData)));
  AssertTrue(AWhat + ': round trip',
    AData = Lz4DecompressBlock(Comp, Length(AData)));
end;

procedure TLz4BlockTests.TestDecompress_FromReference;
begin
  AssertEquals(LOREM, Lz4DecompressBlock(LOREM_BLOCK, Length(LOREM)));
end;

procedure TLz4BlockTests.TestDecompress_ByHand;
begin
  AssertEquals('empty', '', Lz4DecompressBlock(Bytes([0]), 0));
  AssertEquals('literals', 'abc', Lz4DecompressBlock(Bytes([$30, 97, 98, 99]), 3));
  { "abcd", a match of 4 at distance 4, then "xyz". }
  AssertEquals('match', 'abcdabcdxyz', Lz4DecompressBlock(
    Bytes([$40, 97, 98, 99, 100, 4, 0, $30, 120, 121, 122]), 11));
  { No literals before a second match. }
  AssertEquals('two matches', 'abcdabcdcdcdz', Lz4DecompressBlock(
    Bytes([$40, 97, 98, 99, 100, 4, 0, $00, 2, 0, $10, 122]), 13));
end;

procedure TLz4BlockTests.TestDecompress_OverlappingMatches;
var
  Seed, Want, Got: string;
  Distance, Count, I: Int;
  SB: TStringBuilder;
begin
  { Every distance around the copy's word size, and lengths past it. }
  Seed := 'ABCDEFGHIJKLMNOPQRST';
  for Distance := 1 to 20 do
    for Count := 4 to 60 do
    begin
      SB := TStringBuilder.Create();
      SB.Append(Seed);
      for I := 0 to Count - 1 do
        SB.AppendByte(Byte(Seed[20 - Distance + I mod Distance]));
      SB.Append('!');
      Want := SB.ToString();
      if Count < 19 then
        Got := Bytes([$F0 or (Count - 4), 5]) + Seed + Bytes([Distance, 0])
      else
        Got := Bytes([$FF, 5]) + Seed + Bytes([Distance, 0, Count - 19]);
      Got := Lz4DecompressBlock(Got + Bytes([$10, 33]), Length(Want));
      AssertEquals(Format('distance %d, length %d', [Distance, Count]), Want, Got);
    end;
end;

procedure TLz4BlockTests.TestDecompress_MalformedRaises;

  procedure Refused(const AWhat, ABlock: string; ARawLength: Int);
  begin
    AssertRaises(AWhat, 'ECompressionError',
      procedure
      begin
        Lz4DecompressBlock(ABlock, ARawLength);
      end);
  end;

begin
  Refused('no bytes', '', 0);
  Refused('missing literals', Bytes([$30, 97, 98]), 3);
  Refused('missing length byte', Bytes([$F0]), 15);
  Refused('unended length', Bytes([$F0, 255, 255]), 600);
  Refused('half an offset', Bytes([$10, 97, 1]), 9);
  Refused('offset 0', Bytes([$10, 97, 0, 0, $10, 98]), 6);
  Refused('offset before the start', Bytes([$10, 97, 2, 0, $10, 98]), 6);
  Refused('ends with a match', Bytes([$10, 97, 1, 0]), 5);
  Refused('missing match length byte', Bytes([$1F, 97, 1, 0]), 30);
  Refused('negative length', Bytes([0]), -1);
end;

procedure TLz4BlockTests.TestDecompress_EveryTruncationRaises;

  procedure CutAt(ACut: Int);
  begin
    AssertRaises('cut at ' + IntToStr(ACut), 'ECompressionError',
      procedure
      begin
        Lz4DecompressBlock(Copy(LOREM_BLOCK, 0, ACut), Length(LOREM));
      end);
  end;

var
  I: Int;
begin
  for I := 0 to Length(LOREM_BLOCK) - 1 do
    CutAt(I);
end;

procedure TLz4BlockTests.TestDecompress_DamageNeverWritesPastTheBuffer;
const
  GUARD = 32;
var
  Bad, Buffer: string;
  P: PTestByte;
  I, K, Value, Got, Refusals: Int;
begin
  { Each byte of a good block set to values that change lengths and offsets:
    the block is decoded or refused, and the bytes around the buffer stay. }
  Refusals := 0;
  for I := 0 to Length(LOREM_BLOCK) - 1 do
    for K := 0 to 4 do
    begin
      case K of
        0: Value := 0;
        1: Value := 255;
        2: Value := $F0;
        3: Value := $0F;
      else
        Value := Byte(LOREM_BLOCK[I]) xor 1;
      end;
      Bad := WithByte(LOREM_BLOCK, I, Value);
      Buffer := DupeString('#', Length(LOREM) + 2 * GUARD);
      P := Pointer(Buffer);
      try
        Got := Lz4DecompressBuf(Pointer(Bad), Length(Bad), P + GUARD,
          Length(LOREM));
        AssertTrue('length', (Got >= 0) and (Got <= Length(LOREM)));
      except
        on E: ECompressionError do
          Refusals := Refusals + 1;
      end;
      AssertEquals('before, byte ' + IntToStr(I), DupeString('#', GUARD),
        Copy(Buffer, 0, GUARD));
      AssertEquals('after, byte ' + IntToStr(I), DupeString('#', GUARD),
        Copy(Buffer, GUARD + Length(LOREM), GUARD));
    end;
  AssertTrue('some were refused', Refusals > 0);
end;

procedure TLz4BlockTests.TestDecompress_WrongLengthRaises;
begin
  AssertRaises('too small', 'ECompressionError',
    procedure
    begin
      Lz4DecompressBlock(LOREM_BLOCK, Length(LOREM) - 1);
    end);
  AssertRaises('too large', 'ECompressionError',
    procedure
    begin
      Lz4DecompressBlock(LOREM_BLOCK, Length(LOREM) + 1);
    end);
end;

procedure TLz4BlockTests.TestDecompress_ImpossibleLengthRefusedAtOnce;
begin
  { A damaged length must not be allocated first: no block of N bytes makes
    255 * N or more. }
  AssertRaises('ECompressionError',
    procedure
    begin
      Lz4DecompressBlock(Bytes([0]), Int(1) shl 40);
    end);
end;

procedure TLz4BlockTests.TestRoundTrip_ShortLengths;
var
  I: Int;
begin
  for I := 0 to 80 do
  begin
    CheckRoundTrip('run of ' + IntToStr(I), DupeString('a', I));
    CheckRoundTrip('noise of ' + IntToStr(I), Noise(I, 256));
    CheckRoundTrip('bits of ' + IntToStr(I), Noise(I, 2));
  end;
end;

procedure TLz4BlockTests.TestRoundTrip_LengthBytes;
var
  I: Int;
begin
  { Literal and match lengths around the points where a length byte is
    added: 15 and 19, then every 255. }
  for I := 0 to 600 do
    CheckRoundTrip('lengths ' + IntToStr(I),
      Noise(I, 256) + DupeString('z', I) + 'the end of it');
end;

procedure TLz4BlockTests.TestRoundTrip_Kinds;
begin
  CheckRoundTrip('text', LOREM);
  CheckRoundTrip('long text', DupeString(LOREM, 1000));
  CheckRoundTrip('long run', DupeString(#0, 1000000));
  CheckRoundTrip('noise', Noise(300000, 256));
  CheckRoundTrip('two symbols', Noise(300000, 2));
  CheckRoundTrip('ten symbols', Noise(300000, 10));
end;

procedure TLz4BlockTests.TestRoundTrip_FarMatches;
var
  Head: string;
  Gap: Int;
begin
  { A match just within, at and beyond the largest distance, 65,535. }
  Head := Noise(40, 256, 99);
  for Gap := 65535 - 40 - 2 to 65535 - 40 + 3 do
    CheckRoundTrip('gap ' + IntToStr(Gap), Head + Noise(Gap, 256) + Head +
      'tail of the data');
end;

procedure TLz4BlockTests.TestRoundTrip_Accelerations;
var
  Data, Comp: string;
  Level, Count: Int;
begin
  Data := DupeString(LOREM, 40) + Noise(20000, 256) + Noise(20000, 4);
  for Level := -1 to 70 do
  begin
    SetLength(Comp, Lz4CompressBound(Length(Data)));
    Count := Lz4CompressBuf(Pointer(Data), Length(Data), Pointer(Comp),
      Length(Comp), Level);
    AssertTrue('compressed', Count > 0);
    SetLength(Comp, Count);
    AssertTrue('round trip ' + IntToStr(Level),
      Data = Lz4DecompressBlock(Comp, Length(Data)));
  end;
end;

procedure TLz4BlockTests.TestCompress_CompressesText;
begin
  { The reference encoder needs 142 bytes for this text. }
  AssertTrue('text', Length(Lz4CompressBlock(LOREM)) <= 150);
  AssertTrue('run', Length(Lz4CompressBlock(DupeString('a', 100000))) < 420);
end;

procedure TLz4BlockTests.TestCompress_StaysWithinBound;
var
  Data: string;
begin
  AssertEquals('bound of nothing', 16, Lz4CompressBound(0));
  AssertEquals('bound', 1000 + 3 + 16, Lz4CompressBound(1000));
  Data := Noise(100000, 256);
  AssertTrue('noise grows little',
    Length(Lz4CompressBlock(Data)) <= 100000 + 100000 div 255 + 16);
  AssertRaises('negative', 'ECompressionError',
    procedure
    begin
      Lz4CompressBound(-1);
    end);
  AssertRaises('too long', 'ECompressionError',
    procedure
    begin
      Lz4CompressBound(LZ4_MAX_INPUT + 1);
    end);
end;

procedure TLz4BlockTests.TestCompress_CapacityIsRespected;
const
  GUARD = 16;
var
  Data, Full, Buffer: string;
  P: PTestByte;
  Capacity, Count: Int;
begin
  { A capacity below the block's length gives 0; one at or above it gives
    the same block; neither writes past the capacity. }
  Data := LOREM + Noise(300, 256) + LOREM;
  Full := Lz4CompressBlock(Data);
  for Capacity := 0 to Length(Full) + 20 do
  begin
    Buffer := DupeString('#', Capacity + GUARD);
    P := Pointer(Buffer);
    Count := Lz4CompressBuf(Pointer(Data), Length(Data), P, Capacity);
    if Capacity < Length(Full) then
      AssertEquals('does not fit ' + IntToStr(Capacity), 0, Count)
    else
      AssertTrue('fits ' + IntToStr(Capacity), Full = Copy(Buffer, 0, Count));
    AssertEquals('guard ' + IntToStr(Capacity), DupeString('#', GUARD),
      Copy(Buffer, Capacity, GUARD));
  end;
end;

{ ------------------------------------------------------------------ }
{ TLz4FrameTests                                                      }
{ ------------------------------------------------------------------ }

procedure TLz4FrameTests.TestDecompress_FromTool;
begin
  AssertEquals(LOREM, Lz4Decompress(LOREM_LZ4));
end;

procedure TLz4FrameTests.TestDecompress_LinkedBlocks;
var
  Data: string;
begin
  Data := Lz4Decompress(WORDS_LINKED);
  AssertEquals('length', WORDS_LENGTH, Length(Data));
  AssertEquals('digest', WORDS_SHA256, Sha256Hex(Data));
end;

procedure TLz4FrameTests.TestDecompress_IndependentBlocks;
var
  Data: string;
begin
  Data := Lz4Decompress(WORDS_INDEPENDENT);
  AssertEquals('length', WORDS_LENGTH, Length(Data));
  AssertEquals('digest', WORDS_SHA256, Sha256Hex(Data));
end;

procedure TLz4FrameTests.TestDecompress_ConcatenatedAndSkippable;
var
  Skippable: string;
begin
  Skippable := Bytes([$5A, $2A, $4D, $18, 3, 0, 0, 0, 1, 2, 3]);
  AssertEquals('two frames', LOREM + LOREM, Lz4Decompress(LOREM_LZ4 + LOREM_LZ4));
  AssertEquals('skipped', LOREM + 'x',
    Lz4Decompress(Skippable + LOREM_LZ4 + Skippable + Lz4Compress('x')));
  AssertRaises('skippable frame cut short', 'ECompressionError',
    procedure
    begin
      Lz4Decompress(LOREM_LZ4 + Copy(Skippable, 0, 10));
    end);
end;

{ A frame header of the descriptor ADescriptor with its right check byte. }
function Header(const ADescriptor: string): string;
begin
  Result := Bytes([$04, $22, $4D, $18]) + ADescriptor +
    Bytes([Int((XxHash32(ADescriptor) shr 8) and $FF)]);
end;

procedure TLz4FrameTests.TestDecompress_BadHeadersRaise;

  procedure Refused(const AWhat, AData: string);
  begin
    AssertRaises(AWhat, 'ECompressionError',
      procedure
      begin
        Lz4Decompress(AData);
      end);
  end;

var
  EndMark: string;
begin
  EndMark := Bytes([0, 0, 0, 0]);
  AssertEquals('a good one', '', Lz4Decompress(Header(Bytes([$60, $40])) + EndMark));
  Refused('empty', '');
  Refused('not lz4', 'plain text, not a frame');
  Refused('trailing bytes', LOREM_LZ4 + 'more');
  Refused('version 2', Header(Bytes([$A0, $40])) + EndMark);
  Refused('reserved flag', Header(Bytes([$62, $40])) + EndMark);
  Refused('reserved bits', Header(Bytes([$60, $41])) + EndMark);
  Refused('block size 3', Header(Bytes([$60, $30])) + EndMark);
  Refused('dictionary', Header(Bytes([$61, $40, 1, 0, 0, 0])) + EndMark);
  Refused('header check', Bytes([$04, $22, $4D, $18, $60, $40, 0]) + EndMark);
  Refused('legacy', Bytes([$02, $21, $4C, $18]) + EndMark);
end;

procedure TLz4FrameTests.TestDecompress_DamageRaises;

  procedure Damaged(const AFrame: string; AAt: Int);
  begin
    AssertRaises('byte ' + IntToStr(AAt), 'ECompressionError',
      procedure
      begin
        Lz4Decompress(WithByte(AFrame, AAt, Byte(AFrame[AAt]) xor $10));
      end);
  end;

var
  At: Int;
begin
  { The linked frame has block checksums, so any damage to a block, its size
    or a checksum is found; the header has its own check byte, and the end
    of a frame its end mark and content checksum. }
  for At := 0 to 40 do
    Damaged(WORDS_LINKED, At);
  for At := Length(LOREM_LZ4) - 8 to Length(LOREM_LZ4) - 1 do
    Damaged(LOREM_LZ4, At);
  { The checksum of the first block, after its 15-byte header, its size and
    its bytes. }
  At := 19 + (Byte(WORDS_LINKED[15]) or (Byte(WORDS_LINKED[16]) shl 8) or
    (Byte(WORDS_LINKED[17]) shl 16));
  Damaged(WORDS_LINKED, At);
  Damaged(WORDS_LINKED, At + 3);
end;

procedure TLz4FrameTests.TestDecompress_EveryTruncationRaises;

  procedure CutAt(ACut: Int);
  begin
    AssertRaises('cut at ' + IntToStr(ACut), 'ECompressionError',
      procedure
      begin
        Lz4Decompress(Copy(LOREM_LZ4, 0, ACut));
      end);
  end;

var
  I: Int;
begin
  for I := 0 to Length(LOREM_LZ4) - 1 do
    CutAt(I);
end;

procedure TLz4FrameTests.TestDecompress_FalseContentSizeRaises;
var
  Stored: string;
begin
  { One stored block "abc" under a content size of 3, then of 4, and of
    2^62, which must be refused without allocating it. }
  Stored := Bytes([3, 0, 0, $80]) + 'abc' + Bytes([0, 0, 0, 0]);
  AssertEquals('right', 'abc', Lz4Decompress(
    Header(Bytes([$68, $40, 3, 0, 0, 0, 0, 0, 0, 0])) + Stored));
  AssertRaises('one more', 'ECompressionError',
    procedure
    begin
      Lz4Decompress(Header(Bytes([$68, $40, 4, 0, 0, 0, 0, 0, 0, 0])) + Stored);
    end);
  AssertRaises('one less', 'ECompressionError',
    procedure
    begin
      Lz4Decompress(Header(Bytes([$68, $40, 2, 0, 0, 0, 0, 0, 0, 0])) + Stored);
    end);
  AssertRaises('absurd', 'ECompressionError',
    procedure
    begin
      Lz4Decompress(Header(Bytes([$68, $40, 0, 0, 0, 0, 0, 0, 0, $40])) + Stored);
    end);
end;

procedure TLz4FrameTests.TestCompress_RoundTrip;

  procedure Check(const AWhat, AData: string);
  begin
    AssertTrue(AWhat, AData = Lz4Decompress(Lz4Compress(AData)));
  end;

begin
  Check('empty', '');
  Check('one byte', 'x');
  Check('text', LOREM);
  Check('64 KiB', Noise(65536, 20));
  Check('64 KiB and one', Noise(65537, 20));
  { More than one block of the largest size, 4 MiB. }
  Check('9 MB', DupeString(LOREM, 9000000 div Length(LOREM)));
end;

procedure TLz4FrameTests.TestCompress_IncompressibleIsStored;
var
  Data: string;
begin
  Data := Noise(100000, 256);
  { Header 15 bytes, block size 4, end mark 4, content checksum 4. }
  AssertEquals('length', Length(Data) + 27, Length(Lz4Compress(Data)));
  AssertTrue('round trip', Data = Lz4Decompress(Lz4Compress(Data)));
end;

procedure TLz4FrameTests.TestIsLz4;
begin
  AssertTrue('frame', IsLz4(LOREM_LZ4));
  AssertTrue('own frame', IsLz4(Lz4Compress('')));
  AssertFalse('text', IsLz4(LOREM));
  AssertFalse('short', IsLz4(Copy(LOREM_LZ4, 0, 3)));
end;

procedure TLz4FrameTests.TestCompress_ReadByLz4Tool;
var
  Tool, Base, Data: string;
begin
  { Interoperability: lz4(1) must accept what Lz4Compress writes.  Skipped
    where it is not installed. }
  Tool := '/usr/bin/lz4';
  if not FileExists(Tool) then
    Tool := '/opt/homebrew/bin/lz4';
  if not FileExists(Tool) then
    Exit;
  Data := DupeString(LOREM, 10000) + Noise(100000, 256) + Noise(100000, 8);
  Base := ExcludeTrailingPathDelimiter(GetTempDir()) + '/blaise-lz4-' +
    IntToStr(GetProcessID());
  WriteFile(Base + '.lz4', Lz4Compress(Data));
  try
    AssertEquals('lz4 -t', 0, Exec(Tool + ' -q -t ''' + Base + '.lz4'''));
    AssertEquals('lz4 -d', 0,
      Exec(Tool + ' -q -d -c ''' + Base + '.lz4'' > ''' + Base + '.txt'''));
    AssertTrue('content', Data = ReadFile(Base + '.txt'));
  finally
    DeleteFile(Base + '.lz4');
    DeleteFile(Base + '.txt');
  end;
end;

{ The bytes written as hexadecimal digits in AHex. }
function FromHex(const AHex: string): string;
const
  DIGITS = '0123456789abcdef';
var
  SB: TStringBuilder;
  I: Int;
begin
  SB := TStringBuilder.Create();
  I := 0;
  while I < Length(AHex) do
  begin
    SB.AppendByte(Pos(Chr(AHex[I]), DIGITS) * 16 + Pos(Chr(AHex[I + 1]), DIGITS));
    I := I + 2;
  end;
  Result := SB.ToString();
end;

procedure TLz4FrameTests.TestDecompress_MatchesStayInTheirBlocks;
begin
  { "abcdefghijklmnop" stored, then a block whose match reaches 16 bytes
    back.  Linked blocks may; an independent block may not, and a frame
    may never reach into the frame before it. }
  AssertEquals('linked', 'abcdefghijklmnopabcdZZZZZZZZ', Lz4Decompress(FromHex(
    '04224d184040c0100000806162636465666768696a6b6c6d6e6f700c000000001000805a5a5a5a5a5a5a5a00000000')));
  AssertRaises('independent', 'ECompressionError',
    procedure
    begin
      Lz4Decompress(FromHex(
        '04224d18604082100000806162636465666768696a6b6c6d6e6f700c000000001000805a5a5a5a5a5a5a5a00000000'));
    end);
  AssertRaises('previous frame', 'ECompressionError',
    procedure
    begin
      Lz4Decompress(FromHex(
        '04224d18604082100000806162636465666768696a6b6c6d6e6f700000000004224d184040c00c000000001000805a5a5a5a5a5a5a5a00000000'));
    end);
end;

{ One block making 70,006 bytes, 'a', a match of 70,000 and 'bbbbb', in a
  frame of independent blocks of at most 64 KiB (size code 4) or 4 MiB
  (code 7). }
function OversizedBlockFrame(ACode: Int): string;
var
  Block: string;
  Rest: Int;
begin
  Block := Bytes([$1F, 97, 1, 0]);
  Rest := 70000 - 19;
  while Rest >= 255 do
  begin
    Block := Block + Bytes([255]);
    Rest := Rest - 255;
  end;
  Block := Block + Bytes([Rest, $50]) + 'bbbbb';
  Result := Header(Bytes([$60, ACode shl 4])) +
    Bytes([Length(Block) and $FF, Length(Block) shr 8, 0, 0]) + Block +
    Bytes([0, 0, 0, 0]);
end;

procedure TLz4FrameTests.TestDecompress_BlockOverTheFrameMaximumRaises;
begin
  AssertEquals('4 MiB blocks', 70006, Length(Lz4Decompress(OversizedBlockFrame(7))));
  AssertRaises('64 KiB blocks', 'ECompressionError',
    procedure
    begin
      Lz4Decompress(OversizedBlockFrame(4));
    end);
end;

procedure TLz4FrameTests.TestDecompress_ContentSizeZeroIsUnknown;
begin
  { The reference library reads a content size of 0 as unknown. }
  AssertEquals('abc', Lz4Decompress(Header(Bytes([$68, $40, 0, 0, 0, 0, 0, 0, 0, 0])) +
    Bytes([3, 0, 0, $80]) + 'abc' + Bytes([0, 0, 0, 0])));
end;

initialization
  RegisterTest(TXxHash32Tests);
  RegisterTest(TLz4BlockTests);
  RegisterTest(TLz4FrameTests);

end.
