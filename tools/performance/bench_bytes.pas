{
  Runtime codegen benchmark: byte-buffer workloads, as in decoding a PNG.

  Over a deterministic 32 MB buffer, three phases:

    sum      an Adler-32-style loop over the bytes, written plainly in Pascal
             (two running sums, a pointer and a counter: the scalar locals a
             register allocator should keep in registers);
    crc32    the stdlib's Compression.Checksums.Crc32UpdateBuf (the ARMv8 CRC
             instructions on arm64, slicing by four elsewhere);
    inflate  the stdlib's Compression.Deflate.Inflate of the buffer, deflated
             once before timing starts.

  Deterministic output, checked by run-benchmarks.sh:

    sum 3574314541
    crc32 3366715940
    inflate 33554432

  With --times, each phase's best of three runs follows on stderr, in
  milliseconds.  tools/performance/reference/BenchBytes.java does the same
  work in Java, as a reference point (see README.adoc).
}
program BenchBytes;

uses
  SysUtils, Compression.Checksums, Compression.Deflate;

const
  BufSize = 32 * 1024 * 1024;
  Rounds = 3;

type
  TTimeSpec = record
    Sec: Int64;
    NSec: Int64;
  end;

function _clock_gettime(AClockId: Int32; ATs: Pointer): Int32; external name 'clock_gettime';

{ CLOCK_MONOTONIC is 1 on Linux and FreeBSD (4 there), 6 on macOS. }
function NowNs(): Int64;
var
  T: TTimeSpec;
begin
  {$IFDEF DARWIN}
  _clock_gettime(6, @T);
  {$ELSE}
  {$IFDEF FREEBSD}
  _clock_gettime(4, @T);
  {$ELSE}
  _clock_gettime(1, @T);
  {$ENDIF}
  {$ENDIF}
  Result := T.Sec * 1000000000 + T.NSec;
end;

{ Text-like data with runs and repeats, so deflate has matches to find. }
function MakeBuffer(): string;
var
  I: Int;
  Seed: UInt32;
begin
  SetLength(Result, BufSize);
  Seed := 2024;
  for I := 0 to BufSize - 1 do
  begin
    if (I and 1023) = 0 then
      Seed := Seed * 1103515245 + 12345;
    Result[I] := Chr(Ord('a') + ((I shr 3) xor (Seed shr 16)) mod 23);
  end;
end;

{ Adler-32's inner loop without the modulo, so the sums wrap: the work is
  the per-byte loop itself. }
function SumBytes(P: ^UInt8; N: Int): UInt32;
var
  A, B: UInt32;
  I: Int;
begin
  A := 1;
  B := 0;
  for I := 1 to N do
  begin
    A := A + P^;
    B := B + A;
    P := P + 1;
  end;
  Result := A xor B;
end;

var
  Data, Compressed, Unpacked: string;
  ShowTimes: Boolean;
  R: Int;
  T0, T, BestSum, BestCrc, BestInflate: Int64;
  Sum, Crc: UInt32;
begin
  ShowTimes := (ParamCount() >= 1) and (ParamStr(1) = '--times');
  Data := MakeBuffer();
  Compressed := Deflate(Data);
  BestSum := High(Int64);
  BestCrc := High(Int64);
  BestInflate := High(Int64);
  for R := 1 to Rounds do
  begin
    T0 := NowNs();
    Sum := SumBytes(Pointer(Data), Length(Data));
    T := NowNs() - T0;
    if T < BestSum then BestSum := T;

    T0 := NowNs();
    Crc := Crc32UpdateBuf(0, Pointer(Data), Length(Data));
    T := NowNs() - T0;
    if T < BestCrc then BestCrc := T;

    T0 := NowNs();
    Unpacked := Inflate(Compressed);
    T := NowNs() - T0;
    if T < BestInflate then BestInflate := T;
  end;
  if Unpacked <> Data then
  begin
    WriteLn('inflate: output differs from the input');
    Halt(1);
  end;
  WriteLn('sum ', Sum);
  WriteLn('crc32 ', Crc);
  WriteLn('inflate ', Length(Unpacked));
  if ShowTimes then
    WriteLn(StdErr, Format('sum %d ms, crc32 %d ms, inflate %d ms',
      [BestSum div 1000000, BestCrc div 1000000, BestInflate div 1000000]));
end.
