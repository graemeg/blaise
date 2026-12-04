{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit SysUtils.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils;

type
  TSysUtilsTests = class(TTestCase)
  published
    { IsTerminal: no handle that cannot be open is a terminal }
    procedure TestIsTerminal_InvalidHandles;
    { SysErrorMessage: the standard text of an OS error code, the same on
      every POSIX target for the shared numbers, and a fallback naming the
      code for one it does not know }
    procedure TestSysErrorMessage_KnownCodes;
    procedure TestSysErrorMessage_UnknownCode;
    { GetUserDir: the home directory, with a trailing separator }
    procedure TestGetUserDir_IsHomeWithSeparator;
    { IntToHex: upper case, zero-padded to at least Digits; a negative Int64
      in 16 digits of two's complement; a UInt64 above High(Int64) as
      itself (the values are FPC 3.2.2's) }
    procedure TestIntToHex_PadsToDigits;
    procedure TestIntToHex_NegativeAndUnsigned;
    { FloatToStrF: Precision is significant digits (1..15), Digits the
      minimum exponent width (ffGeneral, ffExponent) or the decimal places
      (ffFixed, ffNumber).  Expected values agree with FPC 3.2.2 except
      where a comment says otherwise. }
    procedure TestFloatToStrF_General;
    procedure TestFloatToStrF_Exponent;
    procedure TestFloatToStrF_Fixed;
    procedure TestFloatToStrF_Number;
    procedure TestFloatToStrF_NanAndInfinity;
    procedure TestFloatToStr_IsGeneral15;
    procedure TestTryStrToInt64_FormsAndRange;
    procedure TestTryStrToInt_Range;
    procedure TestTryStrToUInt64_FullRange;
    procedure TestTryStrToFloat;
    procedure TestBoolToStr_OwnWords;
    { WriteFile and AppendFile fail loudly: a file that cannot be written
      raises EInOutError naming it, rather than being skipped in silence }
    procedure TestWriteFile_MissingDirectoryRaises;
    procedure TestAppendFile_MissingDirectoryRaises;
    procedure TestWriteFile_WritesAndReplaces;
    { TFdLineReader (behind ReadLn): one line per call, the LF and a CR
      before it dropped, the last line without a break still read, False
      only at the end; bytes pass through untouched (UTF-8) }
    procedure TestLineReader_LinesAndBreaks;
    procedure TestLineReader_EmptyInput;
    procedure TestLineReader_LongLineAcrossReads;
    { SecureRandomBytes: the operating system's CSPRNG }
    procedure TestSecureRandomBytes_FillsBuffer;
    procedure TestSecureRandomBytes_DiffersPerCall;
    { getentropy hands out at most 256 bytes per call: a larger request
      is filled to its last byte }
    procedure TestSecureRandomBytes_LargerThanOneSyscall;
    procedure TestSecureRandomBytes_ZeroCount;
  end;

implementation

function AllZero(ABuf: Pointer; ACount: Int): Boolean;
var
  P: ^Byte;
  I: Int;
begin
  P := ABuf;
  for I := 0 to ACount - 1 do
  begin
    if P^ <> 0 then
      Exit(False);
    P := P + 1;
  end;
  Result := True;
end;

procedure TSysUtilsTests.TestSecureRandomBytes_FillsBuffer;
var
  Buf: array[0..31] of Byte;
begin
  FillByte(Buf, SizeOf(Buf), 0);
  AssertTrue('succeeds', SecureRandomBytes(@Buf[0], 32));
  { 32 zero bytes from a CSPRNG has probability 2^-256 }
  AssertFalse('not all zero', AllZero(@Buf[0], 32));
end;

procedure TSysUtilsTests.TestSecureRandomBytes_DiffersPerCall;
var
  A, B: array[0..31] of Byte;
  I: Int;
  Same: Boolean;
begin
  AssertTrue('first', SecureRandomBytes(@A[0], 32));
  AssertTrue('second', SecureRandomBytes(@B[0], 32));
  Same := True;
  for I := 0 to 31 do
    if A[I] <> B[I] then
      Same := False;
  AssertFalse('two calls differ', Same);
end;

procedure TSysUtilsTests.TestSecureRandomBytes_LargerThanOneSyscall;
var
  Buf: array[0..1023] of Byte;
begin
  FillByte(Buf, SizeOf(Buf), 0);
  AssertTrue('succeeds', SecureRandomBytes(@Buf[0], 1024));
  { each 32-byte slice past the first 256 bytes was written }
  AssertFalse('bytes 256..287', AllZero(@Buf[256], 32));
  AssertFalse('bytes 992..1023', AllZero(@Buf[992], 32));
end;

procedure TSysUtilsTests.TestSecureRandomBytes_ZeroCount;
var
  Buf: array[0..3] of Byte;
begin
  FillByte(Buf, SizeOf(Buf), 0);
  AssertTrue('zero bytes succeeds', SecureRandomBytes(@Buf[0], 0));
  AssertTrue('nothing written', AllZero(@Buf[0], 4));
end;

procedure TSysUtilsTests.TestIsTerminal_InvalidHandles;
begin
  AssertFalse('negative', IsTerminal(-1));
  AssertFalse('never opened', IsTerminal(100000));
  AssertFalse('beyond Int32', IsTerminal(Int(High(Int32)) + 1));
end;

procedure TSysUtilsTests.TestIntToHex_PadsToDigits;
var
  V: Int64;
begin
  V := 255;
  AssertEquals('00FF', IntToHex(V, 4));
  AssertEquals('FF', IntToHex(V, 1));
  V := $123456789;
  AssertEquals('123456789', IntToHex(V, 0));
  V := 0;
  AssertEquals('0', IntToHex(V, 0));
  AssertEquals('000', IntToHex(V, 3));
  V := $ABCDEF;
  AssertEquals('ABCDEF', IntToHex(V, 2));
end;

procedure TSysUtilsTests.TestFloatToStrF_General;
begin
  AssertEquals('pi 15', '3.14159265358979',
    FloatToStrF(3.14159265358979, ffGeneral, 15, 0));
  AssertEquals('7 digits', '123456.8', FloatToStrF(123456.789, ffGeneral, 7, 0));
  AssertEquals('integer part past Precision', '1.235E5',
    FloatToStrF(123456.789, ffGeneral, 4, 0));
  AssertEquals('1E20', '1E20', FloatToStrF(1e20, ffGeneral, 15, 0));
  AssertEquals('max', '1.79769313486232E308',
    FloatToStrF(1.7976931348623157e308, ffGeneral, 15, 0));
  AssertEquals('1.25E-5 stays fixed', '0.0000125',
    FloatToStrF(1.25e-5, ffGeneral, 15, 0));
  AssertEquals('1.25E-6 is scientific', '1.25E-6',
    FloatToStrF(1.25e-6, ffGeneral, 15, 0));
  AssertEquals('negative, rounded', '-0.0009877',
    FloatToStrF(-0.000987654, ffGeneral, 4, 0));
  AssertEquals('zero', '0', FloatToStrF(0.0, ffGeneral, 15, 0));
  AssertEquals('integral', '-1', FloatToStrF(-1.0, ffGeneral, 15, 0));
  { FPC 3.2.2 gives '3.1': it keeps two digits at Precision 1 }
  AssertEquals('Precision 1', '3', FloatToStrF(3.14159, ffGeneral, 1, 0));
  { Precision is capped at a double's 15 reliable digits }
  AssertEquals('Precision 18', '3.14159265358979',
    FloatToStrF(3.14159265358979, ffGeneral, 18, 0));
  { FPC 3.2.2 ignores Digits here and gives '1.5E-7' }
  AssertEquals('exponent width', '1.5E-007', FloatToStrF(1.5e-7, ffGeneral, 15, 3));
end;

procedure TSysUtilsTests.TestFloatToStrF_Exponent;
begin
  AssertEquals('width 2', '3.142E+00', FloatToStrF(3.14159, ffExponent, 4, 2));
  AssertEquals('width 0', '1.234568E+5', FloatToStrF(123456.789, ffExponent, 7, 0));
  AssertEquals('negative exponent', '-1.500E-07',
    FloatToStrF(-1.5e-7, ffExponent, 4, 2));
  AssertEquals('width 3', '1.23456789000000E+005',
    FloatToStrF(123456.789, ffExponent, 15, 3));
  { FPC 3.2.2 gives '0.0000E+00', one digit more than Precision }
  AssertEquals('zero', '0.000E+00', FloatToStrF(0.0, ffExponent, 4, 2));
  { FPC 3.2.2 drops a zero exponent when Digits is 0 }
  AssertEquals('exponent 0', '3.14159265358979E+0',
    FloatToStrF(3.14159265358979, ffExponent, 15, 0));
end;

procedure TSysUtilsTests.TestFloatToStrF_Fixed;
begin
  AssertEquals('2 places', '123456.79', FloatToStrF(123456.789, ffFixed, 15, 2));
  AssertEquals('4 places', '123456.7890', FloatToStrF(123456.789, ffFixed, 15, 4));
  AssertEquals('half away from zero', '3', FloatToStrF(2.5, ffFixed, 15, 0));
  AssertEquals('0.5', '1', FloatToStrF(0.5, ffFixed, 15, 0));
  AssertEquals('zero', '0.00', FloatToStrF(0.0, ffFixed, 15, 2));
  AssertEquals('-1', '-1.00', FloatToStrF(-1.0, ffFixed, 15, 2));
  AssertEquals('rounds to zero, no sign', '0.00',
    FloatToStrF(-0.000987654, ffFixed, 15, 2));
  { more integer digits than Precision: exponent form (FPC 3.2.2 keeps
    fixed notation up to about 1E308) }
  AssertEquals('past Precision', '1.235E+5', FloatToStrF(123456.789, ffFixed, 4, 0));
end;

procedure TSysUtilsTests.TestFloatToStrF_Number;
begin
  AssertEquals('thousands', '123,456.79', FloatToStrF(123456.789, ffNumber, 15, 2));
  AssertEquals('negative', '-1,234,567.5', FloatToStrF(-1234567.5, ffNumber, 15, 1));
  AssertEquals('carry into a new group', '1,000.00',
    FloatToStrF(999.999, ffNumber, 15, 2));
  AssertEquals('small', '3', FloatToStrF(3.14159, ffNumber, 15, 0));
end;

procedure TSysUtilsTests.TestFloatToStrF_NanAndInfinity;
var
  Zero: Float64;
begin
  Zero := 0.0;
  AssertEquals('nan', 'Nan', FloatToStrF(Zero / Zero, ffGeneral, 15, 0));
  AssertEquals('inf', 'Inf', FloatToStrF(1.0 / Zero, ffFixed, 15, 2));
  AssertEquals('-inf', '-Inf', FloatToStrF(-1.0 / Zero, ffNumber, 15, 2));
end;

procedure TSysUtilsTests.TestFloatToStr_IsGeneral15;
begin
  AssertEquals('pi', '3.14159265358979', FloatToStr(3.14159265358979));
  AssertEquals('0.1', '0.1', FloatToStr(0.1));
  AssertEquals('1E20', '1E20', FloatToStr(1e20));
  AssertEquals('-2.25', '-2.25', FloatToStr(-2.25));
  AssertEquals('0.3 + eps', '0.3', FloatToStr(0.30000000000000004));
end;

procedure TSysUtilsTests.TestTryStrToInt64_FormsAndRange;
var
  V: Int64;
begin
  AssertTrue('decimal', TryStrToInt64('-42', V));
  AssertEquals('decimal value', Int64(-42), V);
  AssertTrue('$ hex', TryStrToInt64('$7f', V));
  AssertEquals('$ hex value', Int64(127), V);
  AssertTrue('0x hex', TryStrToInt64('0X10', V));
  AssertEquals('0x hex value', Int64(16), V);
  AssertTrue('hex fills the width', TryStrToInt64('$FFFFFFFFFFFFFFFF', V));
  AssertEquals('hex fills the width value', Int64(-1), V);
  AssertTrue('Low(Int64)', TryStrToInt64('-9223372036854775808', V));
  AssertEquals('Low(Int64) value', Low(Int64), V);
  AssertFalse('past High(Int64)', TryStrToInt64('9223372036854775808', V));
  AssertEquals('0 on failure', Int64(0), V);
  AssertFalse('hex past 64 bits', TryStrToInt64('$10000000000000000', V));
  AssertFalse('empty', TryStrToInt64('', V));
  AssertFalse('sign only', TryStrToInt64('-', V));
  AssertFalse('prefix only', TryStrToInt64('0x', V));
  AssertFalse('space', TryStrToInt64(' 1', V));
  AssertFalse('junk', TryStrToInt64('12a', V));
end;

procedure TSysUtilsTests.TestTryStrToInt_Range;
var
  V: Int32;
begin
  AssertTrue('High(Int32)', TryStrToInt('2147483647', V));
  AssertEquals('High(Int32) value', High(Int32), V);
  AssertFalse('past High(Int32)', TryStrToInt('2147483648', V));
  AssertTrue('Low(Int32)', TryStrToInt('-2147483648', V));
  AssertEquals('Low(Int32) value', Low(Int32), V);
  AssertTrue('hex sign bit', TryStrToInt('$80000000', V));
  AssertEquals('hex sign bit value', Low(Int32), V);
  AssertFalse('hex past 32 bits', TryStrToInt('$100000000', V));
  AssertEquals('StrToIntDef out of range', 7, StrToIntDef('99999999999', 7));
end;

procedure TSysUtilsTests.TestTryStrToUInt64_FullRange;
var
  V: UInt64;
begin
  AssertTrue('High(UInt64)', TryStrToUInt64('18446744073709551615', V));
  AssertTrue('High(UInt64) value', V = High(UInt64));
  AssertFalse('past High(UInt64)', TryStrToUInt64('18446744073709551616', V));
  AssertTrue('hex', TryStrToUInt64('$FFFF000000000000', V));
  AssertTrue('hex value', V = UInt64($FFFF000000000000));
  AssertFalse('negative', TryStrToUInt64('-1', V));
end;

procedure TSysUtilsTests.TestTryStrToFloat;
var
  V: Float64;
begin
  AssertTrue('plain', TryStrToFloat('3.25', V));
  AssertTrue('plain value', V = 3.25);
  AssertTrue('exponent', TryStrToFloat('-1.5E-3', V));
  AssertTrue('exponent value', V = -0.0015);
  AssertTrue('integer', TryStrToFloat('+42', V));
  AssertTrue('integer value', V = 42.0);
  AssertTrue('leading point', TryStrToFloat('.5', V));
  AssertTrue('leading point value', V = 0.5);
  AssertTrue('trailing point', TryStrToFloat('5.', V));
  AssertTrue('trailing point value', V = 5.0);
  AssertFalse('empty', TryStrToFloat('', V));
  AssertFalse('point only', TryStrToFloat('.', V));
  AssertFalse('bare exponent', TryStrToFloat('1e', V));
  AssertFalse('junk', TryStrToFloat('abc', V));
  AssertFalse('trailing junk', TryStrToFloat('1.5x', V));
  AssertTrue('0 on failure', V = 0.0);
end;

procedure TSysUtilsTests.TestBoolToStr_OwnWords;
begin
  AssertEquals('true', 'active', BoolToStr(True, 'active', 'inactive'));
  AssertEquals('false', 'inactive', BoolToStr(False, 'active', 'inactive'));
end;

procedure TSysUtilsTests.TestIntToHex_NegativeAndUnsigned;
var
  V: Int64;
  U: UInt64;
begin
  V := -1;
  AssertEquals('FFFFFFFFFFFFFFFF', IntToHex(V, 4));
  U := $FFFFFFFFFFFFFFFF;
  AssertEquals('FFFFFFFFFFFFFFFF', IntToHex(U, 2));
  U := $8000000000000000;
  AssertEquals('8000000000000000', IntToHex(U, 1));
  U := $10;
  AssertEquals('00000010', IntToHex(U, 8));
end;

procedure TSysUtilsTests.TestGetUserDir_IsHomeWithSeparator;
var
  Home: string;
begin
  {$IFDEF WINDOWS}
  Home := GetEnvironmentVariable('USERPROFILE');
  {$ELSE}
  Home := GetEnvironmentVariable('HOME');
  {$ENDIF}
  if Home = '' then
    AssertEquals('', GetUserDir())
  else
    AssertEquals(IncludeTrailingPathDelimiter(Home), GetUserDir());
end;

function MissingDirPath(): string;
begin
  Result := IncludeTrailingPathDelimiter(GetTempDir()) +
    'blaise-no-such-dir-' + IntToStr(GetProcessID()) + DirectorySeparator + 'f.txt';
end;

procedure TSysUtilsTests.TestWriteFile_MissingDirectoryRaises;
var
  Path, Msg: string;
  Raised: Boolean;
begin
  Path := MissingDirPath();
  Raised := False;
  try
    WriteFile(Path, 'x');
  except
    on E: EInOutError do
    begin
      Raised := True;
      Msg := E.Message;
    end;
  end;
  AssertTrue('EInOutError raised', Raised);
  AssertTrue('the message names the file: ' + Msg, Pos(Path, Msg) >= 0);
end;

procedure TSysUtilsTests.TestAppendFile_MissingDirectoryRaises;
var
  Raised: Boolean;
begin
  Raised := False;
  try
    AppendFile(MissingDirPath(), 'x');
  except
    on E: EInOutError do
      Raised := True;
  end;
  AssertTrue('EInOutError raised', Raised);
end;

procedure TSysUtilsTests.TestWriteFile_WritesAndReplaces;
var
  Path: string;
begin
  Path := IncludeTrailingPathDelimiter(GetTempDir()) +
    'blaise-writefile-' + IntToStr(GetProcessID()) + '.txt';
  WriteFile(Path, 'first');
  WriteFile(Path, 'second');
  AppendFile(Path, '+more');
  AssertEquals('second+more', ReadFile(Path));
  DeleteFile(Path);
end;

function _FdOpenRead(Path: Pointer): Int32; external name '_FdOpenRead';
procedure _FdClose(Fd: Int32); external name '_FdClose';

{ The lines a TFdLineReader gives for a file holding AContent, joined
  with '|'. }
function ReadAllLines(const AContent: string): string;
var
  Path, Line: string;
  Fd: Int32;
  R: TFdLineReader;
begin
  Path := IncludeTrailingPathDelimiter(GetTempDir()) +
    'blaise-linereader-' + IntToStr(GetProcessID()) + '.txt';
  WriteFile(Path, AContent);
  Fd := _FdOpenRead(Pointer(Path));
  R := TFdLineReader.Create(Fd);
  Result := '';
  while R.ReadLine(Line) do
    Result := Result + Line + '|';
  _FdClose(Fd);
  DeleteFile(Path);
end;

procedure TSysUtilsTests.TestLineReader_LinesAndBreaks;
begin
  AssertEquals('a|b|' + #$C3#$A9 + 't' + #$C3#$A9 + '||last|',
    ReadAllLines('a' + #10 + 'b' + #13#10 + #$C3#$A9 + 't' + #$C3#$A9 + #10 +
      #10 + 'last'));
end;

procedure TSysUtilsTests.TestLineReader_EmptyInput;
begin
  AssertEquals('', ReadAllLines(''));
  AssertEquals('one empty line', '|', ReadAllLines(#10));
end;

procedure TSysUtilsTests.TestLineReader_LongLineAcrossReads;
var
  Long: string;
begin
  { longer than the reader's buffer, so the line spans several reads }
  Long := DupeString('x', 10000);
  AssertEquals(Long + '|y|', ReadAllLines(Long + #10 + 'y' + #10));
end;

procedure TSysUtilsTests.TestSysErrorMessage_KnownCodes;
begin
  {$IFDEF WINDOWS}
  AssertEquals('2', 'The system cannot find the file specified.',
    SysErrorMessage(2));
  AssertEquals('5', 'Access is denied.', SysErrorMessage(5));
  {$ELSE}
  AssertEquals('EPERM', 'Operation not permitted', SysErrorMessage(1));
  AssertEquals('ENOENT', 'No such file or directory', SysErrorMessage(2));
  AssertEquals('ESRCH', 'No such process', SysErrorMessage(3));
  AssertEquals('EACCES', 'Permission denied', SysErrorMessage(13));
  AssertEquals('EPIPE', 'Broken pipe', SysErrorMessage(32));
  {$IFDEF LINUX}
  AssertEquals('EAGAIN', 'Resource temporarily unavailable',
    SysErrorMessage(11));
  AssertEquals('ERANGE', 'Numerical result out of range', SysErrorMessage(34));
  {$ELSE}
  AssertEquals('EDEADLK', 'Resource deadlock avoided', SysErrorMessage(11));
  AssertEquals('ERANGE', 'Result too large', SysErrorMessage(34));
  AssertEquals('EAGAIN', 'Resource temporarily unavailable',
    SysErrorMessage(35));
  {$ENDIF}
  {$ENDIF}
end;

procedure TSysUtilsTests.TestSysErrorMessage_UnknownCode;
begin
  AssertEquals('Unknown error 9999', SysErrorMessage(9999));
  AssertEquals('Unknown error -1', SysErrorMessage(-1));
end;

initialization
  RegisterTest(TSysUtilsTests);

end.
