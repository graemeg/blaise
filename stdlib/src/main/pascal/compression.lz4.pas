{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Compression.Lz4 - the LZ4 block and frame formats, in pure Pascal.

  LZ4 compresses less than DEFLATE (Compression.Deflate) and is many times
  faster in both directions: use it where time matters more than size.

  Frames are what .lz4 files hold and the lz4 tool reads and writes.  They
  carry their own length and checksums:

    Packed := Lz4Compress(Data);
    Data   := Lz4Decompress(Packed);

  Blocks are the bare compressed data, for programs that keep the original
  length (and a checksum, if they want one) themselves:

    Packed := Lz4CompressBlock(Data);
    Data   := Lz4DecompressBlock(Packed, RawLength);

  The Buf forms do the same between buffers of the caller's and allocate
  nothing; Lz4CompressBuf uses 16 KiB of stack.

  Malformed input raises ECompressionError (of Compression.Deflate): no
  input makes a decoder read or write outside the buffers it was given, or
  return data that is not as long as it says.  A block has no checksum, so
  damage that leaves it well formed goes unnoticed; a frame written by
  Lz4Compress has one over its content.

  Lz4Decompress reads every frame of its input, as the lz4 tool does, and
  returns their contents joined; skippable frames are passed over.  It reads
  linked and independent blocks and verifies every checksum present.  Not
  supported: frames that need a dictionary and the legacy frame of early lz4
  versions (both are refused), the slower high-compression encoders, and
  streaming. }

unit Compression.Lz4;

interface

uses
  Compression.Deflate;

const
  { The longest input one block can hold (the format's limit). }
  LZ4_MAX_INPUT = $7E000000;

{ The most bytes a block of ACount bytes can take.  ECompressionError if
  ACount is negative or above LZ4_MAX_INPUT. }
function Lz4CompressBound(ACount: Int): Int;

{ Compresses the ACount bytes at ASource as one block to the ACapacity bytes
  at ADest, which must not overlap them, and returns the block's length, or
  0 if it does not fit.  It always fits in Lz4CompressBound(ACount) bytes; a
  smaller capacity refuses data that does not compress to that size.
  AAcceleration above 1 trades ratio for speed, a little with each step.
  Bytes of ADest after the block are undefined, up to ACapacity. }
function Lz4CompressBuf(ASource: Pointer; ACount: Int; ADest: Pointer;
  ACapacity: Int; AAcceleration: Int = 1): Int;

{ Decompresses the block of ACount bytes at ASource to the ACapacity bytes at
  ADest, which must not overlap it, and returns the length of the data.
  ECompressionError if the block is malformed or its data does not fit; the
  bytes of ADest are then undefined, as are those after the data. }
function Lz4DecompressBuf(ASource: Pointer; ACount: Int; ADest: Pointer;
  ACapacity: Int): Int;

{ AData compressed as one block. }
function Lz4CompressBlock(const AData: string): string;

{ The data of the block ABlock, which must be ARawLength bytes long. }
function Lz4DecompressBlock(const ABlock: string; ARawLength: Int): string;

{ AData compressed as one frame of independent blocks, with its length and a
  checksum of its content. }
function Lz4Compress(const AData: string): string;

{ The contents of the frames in AData. }
function Lz4Decompress(const AData: string): string;

{ True if AData starts as an LZ4 frame does. }
function IsLz4(const AData: string): Boolean;

implementation

uses
  SysUtils, Compression.Checksums;

type
  PLz4Byte = ^Byte;
  PLz4Word16 = ^UInt16;
  PLz4Word32 = ^UInt32;
  PLz4Word64 = ^UInt64;

const
  MIN_MATCH = 4;
  MAX_DISTANCE = 65535;
  { The last bytes of a block are always literals, and its last match starts
    this far before its end or earlier. }
  LAST_LITERALS = 5;
  MATCH_LIMIT = 12;
  HASH_ENTRIES = 4096;
  { Failed probes before the search starts to skip bytes, as a shift. }
  SKIP_SHIFT = 6;
  MAX_ACCELERATION = 65537;

  FRAME_MAGIC = $184D2204;
  SKIPPABLE_MAGIC = $184D2A50;
  STORED_BLOCK = $80000000;

  { Bits of the frame descriptor's first byte. }
  FLAG_VERSION = $40;
  FLAG_VERSION_MASK = $C0;
  FLAG_INDEPENDENT = $20;
  FLAG_BLOCK_CHECKSUM = $10;
  FLAG_CONTENT_SIZE = $08;
  FLAG_CONTENT_CHECKSUM = $04;
  FLAG_RESERVED = $02;
  FLAG_DICTIONARY = $01;

procedure Fail(const AMsg: string);
begin
  raise ECompressionError.Create('Invalid LZ4 data: ' + AMsg);
end;

{ ------------------------------------------------------------------ }
{ Blocks                                                              }
{ ------------------------------------------------------------------ }

(* A block is a run of sequences: a token (literal count in the high four
   bits, match length less 4 in the low four), more bytes of the literal
   count if it is 15 or more, the literals, a two-byte distance back to the
   match, and more bytes of the match length if it is 19 or more.  The last
   sequence ends after its literals.

   Every target of Blaise is little-endian and allows unaligned reads, so
   the code below reads and writes words at any address. *)

function Lz4CompressBound(ACount: Int): Int;
begin
  if (ACount < 0) or (ACount > LZ4_MAX_INPUT) then
    raise ECompressionError.Create('LZ4 cannot compress ' + IntToStr(ACount) +
      ' bytes as one block');
  Result := ACount + ACount div 255 + 16;
end;

{ The table slot of the five bytes at AAt. }
function HashAt(AAt: PLz4Byte): Int;
var
  W: PLz4Word64;
begin
  W := Pointer(AAt);
  Result := Int(((W^ shl 24) * UInt64(889523592379)) shr 52);
end;

{ How many bytes at A and B are equal, comparing at most ALimit. }
function EqualCount(A, B: PLz4Byte; ALimit: Int): Int;
var
  WA, WB: PLz4Word64;
  Diff: UInt64;
  N: Int;
begin
  N := 0;
  while N + 8 <= ALimit do
  begin
    WA := Pointer(A + N);
    WB := Pointer(B + N);
    Diff := WA^ xor WB^;
    if Diff <> 0 then
    begin
      while (Diff and $FF) = 0 do
      begin
        Diff := Diff shr 8;
        N := N + 1;
      end;
      Exit(N);
    end;
    N := N + 8;
  end;
  while (N < ALimit) and ((A + N)^ = (B + N)^) do
    N := N + 1;
  Result := N;
end;

{ Writes the bytes that follow a token field of 15 for a length that is
  ARest more than 15, and returns the address after them. }
function PutLength(ADest: PLz4Byte; ARest: Int): PLz4Byte;
begin
  while ARest >= 255 do
  begin
    ADest^ := 255;
    ADest := ADest + 1;
    ARest := ARest - 255;
  end;
  ADest^ := Byte(ARest);
  Result := ADest + 1;
end;

{ Bytes a length of ACount adds to a sequence after its token. }
function LengthBytes(ACount: Int): Int;
begin
  if ACount < 15 then
    Result := 0
  else
    Result := (ACount - 15) div 255 + 1;
end;

function Lz4CompressBuf(ASource: Pointer; ACount: Int; ADest: Pointer;
  ACapacity: Int; AAcceleration: Int): Int;
var
  Table: array[0..HASH_ENTRIES - 1] of UInt32;
  Src, D: PLz4Byte;
  W, WC: PLz4Word32;
  Distance: PLz4Word16;
  At, Candidate, Slot, Anchor, LastStart, Literals, Matched: Int;
  Probes, Used, Need, Token: Int;
  Found: Boolean;
begin
  if (ACount < 0) or (ACount > LZ4_MAX_INPUT) then
    Lz4CompressBound(ACount);
  if AAcceleration < 1 then
    AAcceleration := 1;
  if AAcceleration > MAX_ACCELERATION then
    AAcceleration := MAX_ACCELERATION;
  Src := ASource;
  Used := 0;
  Anchor := 0;
  LastStart := ACount - MATCH_LIMIT;
  { An entry of 0 stands for position 0 as well as for none: a candidate is
    compared before it is used, so that is harmless.  Position 0 itself
    cannot match anything before it. }
  if LastStart >= 1 then
    FillByte(Table[0], SizeOf(Table), 0);
  At := 1;
  while At <= LastStart do
  begin
    { Find a match, taking longer steps the longer none is found. }
    Found := False;
    Candidate := 0;
    Probes := AAcceleration shl SKIP_SHIFT;
    while At <= LastStart do
    begin
      Slot := HashAt(Src + At);
      Candidate := Table[Slot];
      Table[Slot] := UInt32(At);
      if At - Candidate <= MAX_DISTANCE then
      begin
        W := Pointer(Src + At);
        WC := Pointer(Src + Candidate);
        if W^ = WC^ then
        begin
          Found := True;
          Break;
        end;
      end;
      At := At + Probes shr SKIP_SHIFT;
      Probes := Probes + 1;
    end;
    if not Found then
      Break;
    { Bytes before both places may match too. }
    while (At > Anchor) and (Candidate > 0) and
      ((Src + At - 1)^ = (Src + Candidate - 1)^) do
    begin
      At := At - 1;
      Candidate := Candidate - 1;
    end;
    Literals := At - Anchor;
    Matched := EqualCount(Src + At + MIN_MATCH, Src + Candidate + MIN_MATCH,
      ACount - LAST_LITERALS - At - MIN_MATCH);
    Need := 1 + LengthBytes(Literals) + Literals + 2 + LengthBytes(Matched);
    if Used + Need > ACapacity then
      Exit(0);

    D := ADest;
    D := D + Used;
    if Literals < 15 then
      Token := Literals shl 4
    else
      Token := $F0;
    if Matched < 15 then
      Token := Token or Matched
    else
      Token := Token or 15;
    D^ := Byte(Token);
    D := D + 1;
    if Literals >= 15 then
      D := PutLength(D, Literals - 15);
    if Literals > 0 then
      Move((Src + Anchor)^, D^, Literals);
    D := D + Literals;
    Distance := Pointer(D);
    Distance^ := UInt16(At - Candidate);
    if Matched >= 15 then
      PutLength(D + 2, Matched - 15);
    Used := Used + Need;

    At := At + MIN_MATCH + Matched;
    Anchor := At;
    if At <= LastStart then
      Table[HashAt(Src + At - 2)] := UInt32(At - 2);
  end;

  Literals := ACount - Anchor;
  Need := 1 + LengthBytes(Literals) + Literals;
  if Used + Need > ACapacity then
    Exit(0);
  D := ADest;
  D := D + Used;
  if Literals < 15 then
    D^ := Byte(Literals shl 4)
  else
    D^ := $F0;
  D := D + 1;
  if Literals >= 15 then
    D := PutLength(D, Literals - 15);
  if Literals > 0 then
    Move((Src + Anchor)^, D^, Literals);
  Result := Used + Need;
end;

{ Decodes the block of ACount bytes at ASource to ABase + AStart, and returns
  the offset from ABase of the end of its data, at most AEnd.  Matches may
  reach back to ABase: the data of the blocks before, if they are linked. }
function DecodeBlock(ASource: PLz4Byte; ACount: Int; ABase: PLz4Byte;
  AStart, AEnd: Int): Int;
var
  S, D, M: PLz4Byte;
  Distance: PLz4Word16;
  From8, To8: PLz4Word64;
  I, O, Token, Count, Extra, Back, Left, Step: Int;
begin
  I := 0;
  O := AStart;
  while True do
  begin
    if I >= ACount then
      Fail('the block is cut short');
    Token := (ASource + I)^;
    I := I + 1;

    Count := Token shr 4;
    if Count = 15 then
      repeat
        if I >= ACount then
          Fail('the block is cut short');
        Extra := (ASource + I)^;
        I := I + 1;
        Count := Count + Extra;
      until Extra <> 255;
    if Count > ACount - I then
      Fail('the block is cut short');
    if Count > AEnd - O then
      Fail('the data is longer than expected');
    if Count > 0 then
    begin
      S := ASource + I;
      D := ABase + O;
      if (Count <= 16) and (ACount - I >= 16) and (AEnd - O >= 16) then
      begin
        { Sixteen bytes whatever the count: cheaper than a call. }
        From8 := Pointer(S);
        To8 := Pointer(D);
        To8^ := From8^;
        From8 := Pointer(S + 8);
        To8 := Pointer(D + 8);
        To8^ := From8^;
      end
      else
        Move(S^, D^, Count);
      I := I + Count;
      O := O + Count;
    end;
    if I = ACount then
      Exit(O);

    if ACount - I < 2 then
      Fail('the block is cut short');
    Distance := Pointer(ASource + I);
    Back := Distance^;
    I := I + 2;
    if (Back = 0) or (Back > O) then
      Fail('a match starts before the data');
    Count := Token and 15;
    if Count = 15 then
      repeat
        if I >= ACount then
          Fail('the block is cut short');
        Extra := (ASource + I)^;
        I := I + 1;
        Count := Count + Extra;
      until Extra <> 255;
    Count := Count + MIN_MATCH;
    if Count > AEnd - O then
      Fail('the data is longer than expected');
    D := ABase + O;
    M := D - Back;
    O := O + Count;
    if (Back >= 8) and (Count <= 64) and (AEnd - O >= 8) then
    begin
      { Whole words, up to seven bytes too many. }
      Left := Count;
      while Left > 0 do
      begin
        From8 := Pointer(M);
        To8 := Pointer(D);
        To8^ := From8^;
        M := M + 8;
        D := D + 8;
        Left := Left - 8;
      end;
    end
    else
    begin
      { The match may overlap what it makes: copy what is there, which
        doubles what is there for the next step. }
      Left := Count;
      Step := Back;
      while Left > Step do
      begin
        Move(M^, D^, Step);
        D := D + Step;
        Left := Left - Step;
        Step := Step * 2;
      end;
      Move(M^, D^, Left);
    end;
  end;
end;

function Lz4DecompressBuf(ASource: Pointer; ACount: Int; ADest: Pointer;
  ACapacity: Int): Int;
begin
  Result := DecodeBlock(ASource, ACount, ADest, 0, ACapacity);
end;

function Lz4CompressBlock(const AData: string): string;
var
  Count: Int;
begin
  Result := '';
  SetLength(Result, Lz4CompressBound(Length(AData)));
  Count := Lz4CompressBuf(Pointer(AData), Length(AData), Pointer(Result),
    Length(Result));
  SetLength(Result, Count);
end;

function Lz4DecompressBlock(const ABlock: string; ARawLength: Int): string;
begin
  if ARawLength < 0 then
    Fail('a negative length');
  { No block of N bytes makes 255 * N bytes: refused before the memory is
    taken, a damaged length in a caller's record raises, rather than
    asking for terabytes. }
  if ARawLength > Int64(Length(ABlock)) * 255 then
    Fail('the data is longer than the block can make');
  Result := '';
  SetLength(Result, ARawLength);
  if Lz4DecompressBuf(Pointer(ABlock), Length(ABlock), Pointer(Result),
    ARawLength) <> ARawLength then
    Fail('the data is shorter than expected');
end;

{ ------------------------------------------------------------------ }
{ Frames                                                              }
{ ------------------------------------------------------------------ }

{ The largest block for the size code ACode (4 to 7): 64 KiB, 256 KiB, 1 MiB
  or 4 MiB. }
function BlockMax(ACode: Int): Int;
begin
  Result := Int(1) shl (8 + 2 * ACode);
end;

{ The check byte of the frame descriptor of ACount bytes at ADescriptor. }
function DescriptorCheck(ADescriptor: Pointer; ACount: Int): Byte;
begin
  Result := Byte((XxHash32Buf(ADescriptor, ACount) shr 8) and $FF);
end;

procedure PutWord32(ADest: PLz4Byte; AValue: UInt32);
var
  W: PLz4Word32;
begin
  W := Pointer(ADest);
  W^ := AValue;
end;

function Lz4Compress(const AData: string): string;
var
  Src, D: PLz4Byte;
  Size: PLz4Word64;
  Code, Max, Total, Blocks, At, Used, Count, Stored: Int;
begin
  Total := Length(AData);
  Code := 4;
  while (Code < 7) and (BlockMax(Code) < Total) do
    Code := Code + 1;
  Max := BlockMax(Code);
  Blocks := (Total + Max - 1) div Max;
  { A block that does not shrink is stored, so none grows. }
  Result := '';
  SetLength(Result, 15 + Total + Blocks * 4 + 8);
  Src := Pointer(AData);
  D := Pointer(Result);
  PutWord32(D, FRAME_MAGIC);
  (D + 4)^ := FLAG_VERSION or FLAG_INDEPENDENT or FLAG_CONTENT_SIZE or
    FLAG_CONTENT_CHECKSUM;
  (D + 5)^ := Byte(Code shl 4);
  Size := Pointer(D + 6);
  Size^ := UInt64(Total);
  (D + 14)^ := DescriptorCheck(D + 4, 10);
  Used := 15;
  At := 0;
  while At < Total do
  begin
    Count := Total - At;
    if Count > Max then
      Count := Max;
    Stored := Lz4CompressBuf(Src + At, Count, D + Used + 4, Count - 1);
    if Stored > 0 then
      PutWord32(D + Used, UInt32(Stored))
    else
    begin
      Stored := Count;
      PutWord32(D + Used, UInt32(Count) or STORED_BLOCK);
      Move((Src + At)^, (D + Used + 4)^, Count);
    end;
    Used := Used + 4 + Stored;
    At := At + Count;
  end;
  PutWord32(D + Used, 0);
  PutWord32(D + Used + 4, XxHash32(AData));
  SetLength(Result, Used + 8);
end;

type
  { Reads the frames of a string. }
  TLz4FrameReader = class
  private
    FData: string;
    FSource: PLz4Byte;
    FPos: Int;
    { The contents so far: the first FUsed bytes of FOut. }
    FOut: string;
    FUsed: Int;
    { Refuses the input unless ACount more bytes are there. }
    procedure Require(ACount: Int);
    function TakeWord32(): UInt32;
    { Makes room for ACount more bytes of contents. }
    procedure Reserve(ACount: Int);
    { Reads a frame after its magic number. }
    procedure ReadFrame();
  public
    constructor Create(const AData: string);
    function ReadAll(): string;
  end;

constructor TLz4FrameReader.Create(const AData: string);
begin
  Self.FData := AData;
  Self.FSource := Pointer(Self.FData);
end;

procedure TLz4FrameReader.Require(ACount: Int);
begin
  if ACount > Length(Self.FData) - Self.FPos then
    Fail('the frame is cut short');
end;

function TLz4FrameReader.TakeWord32(): UInt32;
var
  W: PLz4Word32;
begin
  Self.Require(4);
  W := Pointer(Self.FSource + Self.FPos);
  Self.FPos := Self.FPos + 4;
  Result := W^;
end;

procedure TLz4FrameReader.Reserve(ACount: Int);
var
  Capacity: Int;
begin
  if ACount <= Length(Self.FOut) - Self.FUsed then
    Exit;
  Capacity := Length(Self.FOut) * 2;
  if Capacity < Self.FUsed + ACount then
    Capacity := Self.FUsed + ACount;
  SetLength(Self.FOut, Capacity);
end;

procedure TLz4FrameReader.ReadFrame();
var
  Out8, Base: PLz4Byte;
  Size: PLz4Word64;
  Flags, Sizes, Max, Head, Count, Limit, Start, BlockStart: Int;
  ContentSize: UInt64;
  Word32, Check: UInt32;
  Stored: Boolean;
begin
  Self.Require(3);
  Head := Self.FPos;
  Flags := (Self.FSource + Head)^;
  Sizes := (Self.FSource + Head + 1)^;
  if (Flags and FLAG_VERSION_MASK) <> FLAG_VERSION then
    Fail('unknown frame version');
  if ((Flags and FLAG_RESERVED) <> 0) or ((Sizes and $8F) <> 0) or
    (Sizes < $40) then
    Fail('reserved bits in the frame header');
  Self.FPos := Head + 2;
  ContentSize := 0;
  if (Flags and FLAG_CONTENT_SIZE) <> 0 then
  begin
    Self.Require(8);
    Size := Pointer(Self.FSource + Self.FPos);
    ContentSize := Size^;
    Self.FPos := Self.FPos + 8;
  end;
  if (Flags and FLAG_DICTIONARY) <> 0 then
    Self.TakeWord32();
  Self.Require(1);
  if (Self.FSource + Self.FPos)^ <>
    DescriptorCheck(Self.FSource + Head, Self.FPos - Head) then
    Fail('the frame header does not match its check byte');
  Self.FPos := Self.FPos + 1;
  if (Flags and FLAG_DICTIONARY) <> 0 then
    raise ECompressionError.Create('LZ4 frames that need a dictionary are not supported');

  Max := BlockMax(Sizes shr 4);
  Start := Self.FUsed;
  while True do
  begin
    Word32 := Self.TakeWord32();
    if Word32 = 0 then
      Break;
    Stored := (Word32 and STORED_BLOCK) <> 0;
    Count := Int(Word32 and $7FFFFFFF);
    if Count > Max then
      Fail('a block is larger than the frame allows');
    Self.Require(Count);
    { No block grows more than 255 times, so a small input cannot make
      the reader allocate much. }
    Limit := Count;
    if not Stored then
    begin
      Limit := Count * 255;
      if Limit > Max then
        Limit := Max;
    end;
    Self.Reserve(Limit);
    Out8 := Pointer(Self.FOut);
    BlockStart := Self.FPos;
    if Stored then
    begin
      Move((Self.FSource + BlockStart)^, (Out8 + Self.FUsed)^, Count);
      Self.FUsed := Self.FUsed + Count;
    end
    else if (Flags and FLAG_INDEPENDENT) <> 0 then
      Self.FUsed := Self.FUsed + DecodeBlock(Self.FSource + BlockStart, Count,
        Out8 + Self.FUsed, 0, Limit)
    else
    begin
      { Linked blocks refer to the frame's data before them. }
      Base := Out8 + Start;
      Self.FUsed := Start + DecodeBlock(Self.FSource + BlockStart, Count,
        Base, Self.FUsed - Start, Self.FUsed - Start + Limit);
    end;
    Self.FPos := BlockStart + Count;
    if (Flags and FLAG_BLOCK_CHECKSUM) <> 0 then
    begin
      Check := Self.TakeWord32();
      if Check <> XxHash32Buf(Self.FSource + BlockStart, Count) then
        Fail('a block does not match its checksum');
    end;
    { refused as soon as the content outgrows the length the frame gives,
      not once it has all been made }
    if (ContentSize > 0) and (UInt64(Self.FUsed - Start) > ContentSize) then
      Fail('the content does not have the length the frame gives');
  end;

  { A content size of 0 means "unknown", as the reference library reads
    it. }
  if (ContentSize > 0) and (ContentSize <> UInt64(Self.FUsed - Start)) then
    Fail('the content does not have the length the frame gives');
  if (Flags and FLAG_CONTENT_CHECKSUM) <> 0 then
  begin
    Check := Self.TakeWord32();
    Out8 := Pointer(Self.FOut);
    if Check <> XxHash32Buf(Out8 + Start, Self.FUsed - Start) then
      Fail('the content does not match its checksum');
  end;
end;

function TLz4FrameReader.ReadAll(): string;
var
  Magic: UInt32;
  Count: Int;
begin
  if Length(Self.FData) = 0 then
    Fail('no frame');
  while Self.FPos < Length(Self.FData) do
  begin
    Magic := Self.TakeWord32();
    if Magic = FRAME_MAGIC then
      Self.ReadFrame()
    else if (Magic and $FFFFFFF0) = SKIPPABLE_MAGIC then
    begin
      Count := Int(Self.TakeWord32());
      Self.Require(Count);
      Self.FPos := Self.FPos + Count;
    end
    else
      Fail('not an LZ4 frame');
  end;
  SetLength(Self.FOut, Self.FUsed);
  Result := Self.FOut;
end;

function Lz4Decompress(const AData: string): string;
var
  Reader: TLz4FrameReader;
begin
  Reader := TLz4FrameReader.Create(AData);
  Result := Reader.ReadAll();
end;

function IsLz4(const AData: string): Boolean;
var
  W: PLz4Word32;
begin
  if Length(AData) < 4 then
    Exit(False);
  W := Pointer(AData);
  Result := W^ = FRAME_MAGIC;
end;

end.
