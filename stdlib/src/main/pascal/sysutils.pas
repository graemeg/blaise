{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit SysUtils;

// Blaise RTL — SysUtils unit.
//
// Provides the Exception base class and the BoolToStr helper.
//
// Platform constants (LineEnding, DirectorySeparator, PathSeparator) belong
// to the implicit System unit — they are platform fundamentals, not SysUtils
// concerns.  Blaise does not carry the Delphi/FPC legacy aliases
// (sLineBreak, PathDelim).
//
// Functions that are already compiler built-ins (FileExists, DeleteFile,
// RenameFile, SetCurrentDir, ExtractFileExt, IntToStr, StrToInt, Format,
// UpperCase, LowerCase, Trim, CompareStr, CompareText, SameText, etc.) are
// deliberately absent from this interface.  Re-declaring them here would
// shadow the built-ins and produce a duplicate-identifier error at compile time.

interface

type
  Exception = class
    FMessage: string;
    constructor Create(AMessage: string);
    property Message: string read FMessage;
  end;

  { A file operation failed.  ErrorCode is the OS error code (errno, or the
    Win32 error on Windows), as FPC's EInOutError carries one; WriteFile
    and AppendFile raise it for a file they cannot write. }
  EInOutError = class(Exception)
  public
    ErrorCode: Int32;
    constructor CreateCode(const AMessage: string; ACode: Int32);
  end;

  EConvertError = class(Exception)
  end;

  { Raised by the collection types for a programming error the container
    cannot paper over: removing or inspecting an element that is not there
    (TStack.Pop/Peek and TQueue.Dequeue/Peek on an empty container,
    TDictionary.GetItem for a key that is absent).  Matches Delphi, where
    EListError lives in System.Classes and covers the same ground.

    Pascal has no checked/unchecked split, so this is "unchecked" in Java's
    sense automatically — nothing is declared and no caller is forced to
    handle it.  Guard with IsEmpty / ContainsKey, or use the Try* variants,
    if you would rather branch than catch. }
  EListError = class(Exception)
  end;

  { Raised when an object is used in a way its present state forbids, such
    as changing a TList from the comparison that sorts it.  Delphi names the
    same thing EInvalidOpException. }
  EInvalidOperation = class(Exception)
  end;

  { Raised by integer `div`/`mod` when the divisor is zero.  The compiler
    emits a divisor==0 guard before each integer division that calls
    _RaiseDivByZero (below) when SysUtils is in scope; without SysUtils the
    division traps in hardware (SIGFPE) as before.  Matches Delphi, where
    EDivByZero lives in System.SysUtils. }
  EDivByZero = class(Exception)
  end;

  { Raised by `Obj as TSomeClass` (and `as` to an interface) when the
    object is not an instance of the target.  The compiler routes a failed
    cast to _RaiseInvalidCast (below) when SysUtils is in scope; without
    SysUtils it is a fatal runtime error as before.  Matches Delphi, where
    EInvalidCast lives in System.SysUtils. }
  EInvalidCast = class(Exception)
  end;

  { Raised when a dynamic-array index lies outside 0..High.  Every element
    access checks its index, in every build; the RTL routes a failed check
    to RaiseRangeError (below) when SysUtils is in scope, and without
    SysUtils it is a fatal runtime error (exit code 201).  Matches Delphi,
    where ERangeError lives in System.SysUtils. }
  ERangeError = class(Exception)
  end;

  { Raised when the system refuses a request for memory.  Every allocation
    (GetMem, ReallocMem, strings, dynamic arrays, objects) reports a refusal
    to the RTL, which raises this unit's single instance, made at start-up
    since there may be no memory to make one then; without SysUtils it is a
    fatal runtime error (exit code 203).  Matches Delphi, where EOutOfMemory
    lives in System.SysUtils. }
  EOutOfMemory = class(Exception)
  end;

{ _RaiseDivByZero — raises EDivByZero('Division by zero').  The RTL's
  division-by-zero hook, installed by this unit's initialization; not
  intended for direct use.  It stays in the interface because code compiled
  by a compiler before the RTL hooks calls SysUtils__RaiseDivByZero
  directly. }
procedure _RaiseDivByZero;

{ _RaiseInvalidCast — raises EInvalidCast('Invalid class typecast').  The
  RTL's failed-`as` hook, installed by this unit's initialization; not
  intended for direct use.  In the interface for the same reason as
  _RaiseDivByZero. }
procedure _RaiseInvalidCast;

{ StrToIntDef — convert a string to Integer; return ADefault on failure. }
function StrToIntDef(const S: string; ADefault: Int): Int;

{ StrToInt64Def — convert a string to Int64; return ADefault on failure. }
function StrToInt64Def(const S: string; ADefault: Int64): Int64;

{ TryStrToInt, TryStrToInt64, TryStrToUInt64 -- S as an integer of the type:
  an optional sign, then decimal digits, or '$' or '0x' and hexadecimal
  digits, and nothing else (no whitespace).  A decimal value must be in the
  type's range; a hexadecimal one may use every bit, so '$FFFFFFFF' is -1 as
  an Int32.  TryStrToUInt64 takes no '-'.  False, with AValue 0, when S is
  not such a number. }
function TryStrToInt(const S: string; out AValue: Int32): Boolean;
function TryStrToInt64(const S: string; out AValue: Int64): Boolean;
function TryStrToUInt64(const S: string; out AValue: UInt64): Boolean;

{ TryStrToFloat -- S as a decimal number: an optional sign, digits with an
  optional '.' and fraction (at least one digit in all), and an optional
  exponent, 'e' or 'E' with an optional sign and digits.  The point is '.'.
  False, with AValue 0, when S is not such a number. }
function TryStrToFloat(const S: string; out AValue: Float64): Boolean;

{ _StrToIntChecked / _StrToInt64Checked — validating variants of the StrToInt /
  StrToInt64 built-ins.  They raise EConvertError('...') when S is empty or
  contains trailing non-digit characters, matching Delphi/FPC semantics.  The
  compiler now calls the RTL's validating _StrToIntChecked, which raises
  through the convert-error hook this unit installs; these two remain for
  code compiled by a compiler before the RTL hooks, which calls them when
  SysUtils is in scope.  Not intended for direct use. }
function _StrToIntChecked(const S: string): Int;
function _StrToInt64Checked(const S: string): Int64;

{ BoolToStr — not a compiler built-in; pure Pascal implementation }
function BoolToStr(B: Boolean; AUseBoolStrs: Boolean = False): string; overload;
{ ATrueS when B, else AFalseS }
function BoolToStr(B: Boolean; const ATrueS, AFalseS: string): string; overload;

{ AValue in upper-case hexadecimal, zero-padded to at least ADigits digits.
  A negative Int64 gives its 64-bit two's complement (16 digits), as in FPC. }
function IntToHex(AValue: Int64; ADigits: Int): string; overload;
function IntToHex(AValue: UInt64; ADigits: Int): string; overload;

type
  { The layouts FloatToStrF knows.  There is no ffCurrency: SysUtils has no
    currency settings to take it from. }
  TFloatFormat = (ffGeneral, ffExponent, ffFixed, ffNumber);

{ AValue as text, in AFormat.  APrecision is the number of significant digits,
  1 to 15 (a double holds 15 reliably; a value outside is clamped).  ADigits
  means, for ffGeneral and ffExponent, the least number of exponent digits
  (0 to 4), and for ffFixed and ffNumber the number of decimal places (0 to
  18).  Rounding is to nearest, ties away from zero.
    ffGeneral   the shorter of fixed and scientific notation, without trailing
                zeros; scientific when the exponent is at least APrecision or
                below -5: 1.25E-6, 1E20
    ffExponent  d.ddd with APrecision digits and a signed exponent: 3.142E+00
    ffFixed     ADigits decimal places, or ffExponent form when the integer
                part has more than APrecision digits
    ffNumber    ffFixed with a ',' between groups of three integer digits
  A NaN is 'Nan', and the infinities 'Inf' and '-Inf'.  The decimal point is
  '.'. }
function FloatToStrF(AValue: Float64; AFormat: TFloatFormat;
  APrecision, ADigits: Int): string;

{ AValue in the shortest general form: FloatToStrF(AValue, ffGeneral, 15, 0) }
function FloatToStr(AValue: Float64): string;

{ ExtractFileDrive — the drive part of APath: 'C:' for 'C:\dir' or 'C:dir',
  '\\server\share' for a UNC path, '' otherwise.  Only where the target's
  DirectorySeparator is '\' (Windows): elsewhere 'C:' is an ordinary file
  name and the result is always ''. }
function ExtractFileDrive(const APath: string): string;

{ ExpandFileName — resolve a relative path to an absolute path.
  If APath is already absolute (starts with a separator, or a drive and a
  separator on Windows) it is returned unchanged after normalising redundant
  separators and '.' components, and with the target's DirectorySeparator
  between components.  Otherwise it is resolved relative to GetCurrentDir().
  Note: '..' segments are removed by simple text processing; symlinks are
  not resolved (unlike POSIX realpath).  This matches Delphi/FPC behaviour
  on paths that do not traverse symlinks. }
function ExpandFileName(const APath: string): string;

{ SameFileName — compare two file names for equality.

  PARTIAL STUB: an exact, case-sensitive string comparison.  This is correct
  only on case-sensitive file systems (Unix); case-insensitive platforms
  (Windows) would need the names folded before comparing.  Blaise has no
  platform-variance facility yet — system.pas hardcodes DirectorySeparator,
  PathSeparator and LineEnding to their Unix values — so there is nothing to
  key the case-folding on.  When a FileNameCaseSensitive constant lands
  alongside the other platform constants, add the case-insensitive branch
  here under that guard. }
function SameFileName(const S1, S2: string): Boolean;

{ The environment the program was started with, one 'NAME=VALUE' string per
  variable: GetEnvironmentString(0) .. GetEnvironmentString(Count - 1), and
  '' for an index out of range.  FPC's names, 0-based as everything in
  Blaise.  GetEnvironmentVariable reads one variable by name.  Blaise has no
  setenv, so the start-up environment is the program's environment; a
  change made through a C binding shows in GetEnvironmentVariable, not
  here. }
function GetEnvironmentVariableCount(): Int;
function GetEnvironmentString(AIndex: Int): string;

{ Fills ACount bytes at ABuf from the operating system's cryptographically
  secure random number generator (getentropy on POSIX, BCryptGenRandom on
  Windows) and returns True, or returns False if the generator failed.
  Use it for keys, tokens, nonces and UUIDs.  For simulations, games and
  procedural content use the Math unit's Random and TRandom instead: they
  are much faster, and TRandom can be seeded to repeat a sequence. }
function SecureRandomBytes(ABuf: Pointer; ACount: Int): Boolean;

{ Whether output written to AHandle reaches a terminal (a console) rather
  than a pipe or a file: 1 for standard output, StdErr for standard error.
  A command-line program uses it to write colours (ANSI escape sequences)
  only where a person reads them; on Windows the console is also set to
  interpret those sequences. }
function IsTerminal(AHandle: Int): Boolean;

{ The standard text of an OS error code (errno, or GetLastError on
  Windows), as the platform's C library words it, for the codes POSIX
  shares and the common Windows ones; 'Unknown error N' for any other.
  A table rather than strerror, which needs libc. }
function SysErrorMessage(AErrorCode: Int32): string;

{ The current user's home directory with a trailing separator: $HOME, or
  %USERPROFILE% on Windows; '' when it is not set. }
function GetUserDir(): string;

type
  { Lines read from a file descriptor through a buffer: what ReadLn reads
    standard input with.  A line ends at LF, and a CR just before it is
    dropped too (a Windows console or file); a last line with no break is
    still a line.  Bytes pass through as they are, so UTF-8 stays intact. }
  TFdLineReader = class
  private
    FFd: Int32;
    FBuf: string;
    FPos: Int;
    FEnded: Boolean;
    function Fill(): Boolean;
  public
    constructor Create(AFd: Int32);
    { The next line in ALine, True; False (ALine '') at the end of input. }
    function ReadLine(out ALine: string): Boolean;
  end;

{ Reads a line from standard input into ALine, without its line break.
  False, with ALine '', at the end of input (a closed pipe, Ctrl+D, or
  Ctrl+Z then Enter on a Windows console), so a filter can loop:
  `while ReadLn(Line) do ...`.  Input is buffered: it is read from
  standard input in blocks, as FPC's ReadLn reads its text buffer. }
function ReadLn(out ALine: string): Boolean; overload;
{ Reads and discards a line (waiting for Enter, say); False at the end of
  input. }
function ReadLn(): Boolean; overload;

implementation

function _EnvVector: Pointer; external name '_EnvVector';
procedure _SetRuntimeErrorHooks(ADivByZero, AInvalidCast: Pointer);
  external name '_SetRuntimeErrorHooks';
procedure _SetConvertErrorHook(AHook: Pointer);
  external name '_SetConvertErrorHook';
function _ParseWholeInt(S: Pointer; ABits: Int32; AUnsigned: Boolean;
  out AValue: UInt64): Boolean; external name '_ParseWholeInt';
procedure _SetRangeErrorHook(AHook: Pointer);
  external name '_SetRangeErrorHook';
procedure _SetOutOfMemoryHook(AHook: Pointer);
  external name '_SetOutOfMemoryHook';
procedure _SetFileErrorHook(AHook: Pointer);
  external name '_SetFileErrorHook';
procedure _SetExceptionMessageHook(AHook: Pointer);
  external name '_SetExceptionMessageHook';
{ the platform port's CSPRNG: 1 on success, 0 on failure }
function _RandomBytes(ABuf: Pointer; ACount: Int): Int32;
  external name '_RandomBytes';

function SecureRandomBytes(ABuf: Pointer; ACount: Int): Boolean;
begin
  Result := _RandomBytes(ABuf, ACount) = 1;
end;

function _IsTerminal(AFd: Int32): Int32; external name '_IsTerminal';

function GetUserDir(): string;
begin
  {$IFDEF WINDOWS}
  Result := GetEnvironmentVariable('USERPROFILE');
  {$ELSE}
  Result := GetEnvironmentVariable('HOME');
  {$ENDIF}
  if Result <> '' then
    Result := IncludeTrailingPathDelimiter(Result);
end;

function _FdRead(AFd: Int32; ABuf: Pointer; ACount: Int): Int;
  external name '_FdRead';

const
  LineReadChunk = 4096;

function EndsWithCR(const S: string): Boolean;
begin
  Result := (Length(S) > 0) and (S[Length(S) - 1] = 13);
end;

constructor TFdLineReader.Create(AFd: Int32);
begin
  inherited Create();
  FFd := AFd;
  FBuf := '';
  FPos := 0;
  FEnded := False;
end;

{ More input after what is unread; False at the end of input. }
function TFdLineReader.Fill(): Boolean;
var
  Chunk: string;
  N: Int;
begin
  if FEnded then
    Exit(False);
  SetLength(Chunk, LineReadChunk);
  N := _FdRead(FFd, Pointer(Chunk), LineReadChunk);
  if N <= 0 then
  begin
    FEnded := True;
    Exit(False);
  end;
  FBuf := Copy(FBuf, FPos, Length(FBuf) - FPos) + Copy(Chunk, 0, N);
  FPos := 0;
  Result := True;
end;

function TFdLineReader.ReadLine(out ALine: string): Boolean;
var
  I, Scanned: Int;
begin
  Scanned := FPos;
  while True do
  begin
    for I := Scanned to Length(FBuf) - 1 do
      if FBuf[I] = 10 then
      begin
        ALine := Copy(FBuf, FPos, I - FPos);
        FPos := I + 1;
        if EndsWithCR(ALine) then
          ALine := Copy(ALine, 0, Length(ALine) - 1);
        Exit(True);
      end;
    { no break yet: read more; the unread part moves to the front, and
      all of it has been scanned }
    Scanned := Length(FBuf) - FPos;
    if not Fill() then
      Break;
  end;
  { the end of input: a last line without a break, or nothing }
  ALine := Copy(FBuf, FPos, Length(FBuf) - FPos);
  FPos := Length(FBuf);
  if EndsWithCR(ALine) then
    ALine := Copy(ALine, 0, Length(ALine) - 1);
  Result := ALine <> '';
end;

var
  GStdinReader: TFdLineReader;

function ReadLn(out ALine: string): Boolean;
begin
  if GStdinReader = nil then
    GStdinReader := TFdLineReader.Create(0);
  Result := GStdinReader.ReadLine(ALine);
end;

function ReadLn(): Boolean;
var
  Discarded: string;
begin
  Result := ReadLn(Discarded);
end;

function IsTerminal(AHandle: Int): Boolean;
begin
  Result := (AHandle >= 0) and (AHandle <= High(Int32)) and (_IsTerminal(Int32(AHandle)) = 1);
end;

{ The RTL's convert-error hook: StrToInt was handed S, which is not a whole
  integer. }
procedure RaiseConvertError(const S: string);
begin
  raise EConvertError.Create('"' + S + '" is not a valid integer value');
end;

{ Slot AIndex of the environment vector, or nil past its end. }
function EnvEntry(AIndex: Int): PChar;
var
  V: Pointer;
  I: Int;
  Slot: ^Pointer;
begin
  Result := nil;
  V := _EnvVector();
  if (V = nil) or (AIndex < 0) then Exit;
  for I := 0 to AIndex do
  begin
    Slot := Pointer(UInt(V) + UInt(I * SizeOf(Pointer)));
    if Slot^ = nil then Exit;
  end;
  Slot := Pointer(UInt(V) + UInt(AIndex * SizeOf(Pointer)));
  Result := PChar(Slot^);
end;

function GetEnvironmentVariableCount(): Int;
begin
  Result := 0;
  while EnvEntry(Result) <> nil do
    Result := Result + 1;
end;

function GetEnvironmentString(AIndex: Int): string;
var
  P: PChar;
begin
  P := EnvEntry(AIndex);
  if P = nil then
    Result := ''
  else
    Result := string(P);
end;

constructor Exception.Create(AMessage: string);
begin
  Self.FMessage := AMessage
end;

procedure _RaiseDivByZero;
begin
  raise EDivByZero.Create('Division by zero')
end;

procedure _RaiseInvalidCast;
begin
  raise EInvalidCast.Create('Invalid class typecast')
end;

{ The RTL's range-error hook, installed by this unit's initialization. }
constructor EInOutError.CreateCode(const AMessage: string; ACode: Int32);
begin
  inherited Create(AMessage);
  ErrorCode := ACode;
end;

function SysErrorMessage(AErrorCode: Int32): string;
begin
  {$IFDEF WINDOWS}
  case AErrorCode of
    0: Result := 'The operation completed successfully.';
    1: Result := 'Incorrect function.';
    2: Result := 'The system cannot find the file specified.';
    3: Result := 'The system cannot find the path specified.';
    4: Result := 'The system cannot open the file.';
    5: Result := 'Access is denied.';
    6: Result := 'The handle is invalid.';
    8: Result := 'Not enough memory resources are available to process this command.';
    32: Result := 'The process cannot access the file because it is being used by another process.';
    80: Result := 'The file exists.';
    87: Result := 'The parameter is incorrect.';
    109: Result := 'The pipe has been ended.';
    112: Result := 'There is not enough space on the disk.';
    183: Result := 'Cannot create a file when that file already exists.';
  else
    Result := '';
  end;
  {$ELSE}
  case AErrorCode of
    1: Result := 'Operation not permitted';
    2: Result := 'No such file or directory';
    3: Result := 'No such process';
    4: Result := 'Interrupted system call';
    5: Result := 'Input/output error';
    7: Result := 'Argument list too long';
    8: Result := 'Exec format error';
    9: Result := 'Bad file descriptor';
    10: Result := 'No child processes';
    12: Result := 'Cannot allocate memory';
    13: Result := 'Permission denied';
    14: Result := 'Bad address';
    15: Result := 'Block device required';
    17: Result := 'File exists';
    20: Result := 'Not a directory';
    21: Result := 'Is a directory';
    22: Result := 'Invalid argument';
    23: Result := 'Too many open files in system';
    24: Result := 'Too many open files';
    25: Result := 'Inappropriate ioctl for device';
    26: Result := 'Text file busy';
    27: Result := 'File too large';
    28: Result := 'No space left on device';
    29: Result := 'Illegal seek';
    30: Result := 'Read-only file system';
    31: Result := 'Too many links';
    32: Result := 'Broken pipe';
    33: Result := 'Numerical argument out of domain';
  else
    Result := '';
  end;
  if Result = '' then
  begin
    {$IFDEF LINUX}
    case AErrorCode of
      6: Result := 'No such device or address';
      11: Result := 'Resource temporarily unavailable';
      16: Result := 'Device or resource busy';
      18: Result := 'Invalid cross-device link';
      19: Result := 'No such device';
      34: Result := 'Numerical result out of range';
    end;
    {$ELSE}
    case AErrorCode of
      6: Result := 'Device not configured';
      11: Result := 'Resource deadlock avoided';
      {$IFDEF DARWIN}
      16: Result := 'Resource busy';
      {$ELSE}
      16: Result := 'Device busy';
      {$ENDIF}
      18: Result := 'Cross-device link';
      19: Result := 'Operation not supported by device';
      34: Result := 'Result too large';
      35: Result := 'Resource temporarily unavailable';
    end;
    {$ENDIF}
  end;
  {$ENDIF}
  if Result = '' then
    Result := 'Unknown error ' + IntToStr(AErrorCode);
end;

{ A few words for the OS errors a file write commonly meets; the number
  alone for the rest (strerror needs libc, which not every profile has). }
function FileErrorText(ACode: Int32): string;
begin
  {$IFDEF WINDOWS}
  case ACode of
    2: Result := 'file not found';
    3: Result := 'path not found';
    5: Result := 'access denied';
    32: Result := 'the file is in use';
    112: Result := 'not enough space on the disk';
  else
    Result := '';
  end;
  {$ELSE}
  case ACode of
    2: Result := 'no such file or directory';
    13: Result := 'permission denied';
    21: Result := 'is a directory';
    28: Result := 'no space left on device';
    30: Result := 'read-only file system';
  else
    Result := '';
  end;
  {$ENDIF}
  if Result = '' then
    Result := 'OS error ' + IntToStr(ACode)
  else
    Result := Result + ' (OS error ' + IntToStr(ACode) + ')';
end;

{ The RTL's file-error hook: WriteFile or AppendFile could not write APath. }
procedure RaiseFileError(const APath: string; ACode: Int32);
begin
  raise EInOutError.CreateCode('Cannot write "' + APath + '": ' +
    FileErrorText(ACode), ACode);
end;

procedure RaiseRangeError;
begin
  raise ERangeError.Create('Range check error')
end;

var
  { The instance RaiseOutOfMemory raises, made by the initialization }
  GOutOfMemory: EOutOfMemory;

{ The RTL's out-of-memory hook.  It raises the instance made in advance:
  making one here could be refused too. }
procedure RaiseOutOfMemory;
begin
  raise GOutOfMemory;
end;

function TryStrToInt(const S: string; out AValue: Int32): Boolean;
var
  V: UInt64;
begin
  Result := _ParseWholeInt(Pointer(S), 32, False, V);
  AValue := Int32(V);
end;

function TryStrToInt64(const S: string; out AValue: Int64): Boolean;
var
  V: UInt64;
begin
  Result := _ParseWholeInt(Pointer(S), 64, False, V);
  AValue := Int64(V);
end;

function TryStrToUInt64(const S: string; out AValue: UInt64): Boolean;
begin
  Result := _ParseWholeInt(Pointer(S), 64, True, AValue);
end;

function TryStrToFloat(const S: string; out AValue: Float64): Boolean;
var
  I, Len, Digits: Int;

  function IsDigitAt(AIdx: Int): Boolean;
  begin
    Result := (AIdx < Len) and (S[AIdx] >= Ord('0')) and (S[AIdx] <= Ord('9'));
  end;

begin
  AValue := 0.0;
  Result := False;
  Len := Length(S);
  I := 0;
  if (I < Len) and ((S[I] = Ord('+')) or (S[I] = Ord('-'))) then
    Inc(I);
  Digits := 0;
  while IsDigitAt(I) do
  begin
    Inc(I);
    Inc(Digits);
  end;
  if (I < Len) and (S[I] = Ord('.')) then
  begin
    Inc(I);
    while IsDigitAt(I) do
    begin
      Inc(I);
      Inc(Digits);
    end;
  end;
  if Digits = 0 then
    Exit;
  if (I < Len) and ((S[I] = Ord('e')) or (S[I] = Ord('E'))) then
  begin
    Inc(I);
    if (I < Len) and ((S[I] = Ord('+')) or (S[I] = Ord('-'))) then
      Inc(I);
    if not IsDigitAt(I) then
      Exit;
    while IsDigitAt(I) do
      Inc(I);
  end;
  if I <> Len then
    Exit;
  AValue := StrToDouble(S);
  Result := True;
end;

function StrToIntDef(const S: string; ADefault: Int): Int;
var
  V: Int32;
begin
  if not TryStrToInt(S, V) then
    Exit(ADefault);
  Result := V;
end;

function StrToInt64Def(const S: string; ADefault: Int64): Int64;
var
  V: Int64;
begin
  if not TryStrToInt64(S, V) then
    Exit(ADefault);
  Result := V;
end;

function _StrToIntChecked(const S: string): Int;
var
  V: Int32;
begin
  if not TryStrToInt(S, V) then
    raise EConvertError.Create('"' + S + '" is not a valid integer value');
  Result := V;
end;

function _StrToInt64Checked(const S: string): Int64;
var
  V: Int64;
begin
  if not TryStrToInt64(S, V) then
    raise EConvertError.Create('"' + S + '" is not a valid integer value');
  Result := V;
end;

function IntToHex(AValue: Int64; ADigits: Int): string;
begin
  Result := IntToHex(UInt64(AValue), ADigits);
end;

{ AValue rounded to APrecision significant digits: the digits, without a
  point, and the decimal exponent of the first one }
procedure FloatSigDigits(AValue: Float64; APrecision: Int; out ADigitStr: string;
  out AExp: Int; out ANegative: Boolean);
var
  S: string;
  EPos, I: Int;
begin
  S := Format('%.' + IntToStr(APrecision - 1) + 'e', [AValue]);
  ANegative := (Length(S) > 0) and (S[0] = Ord('-'));
  if ANegative then
    S := Copy(S, 1, Length(S) - 1);
  EPos := Pos('e', S);
  AExp := StrToInt(Copy(S, EPos + 1, Length(S) - EPos - 1));
  ADigitStr := '';
  for I := 0 to EPos - 1 do
    if S[I] <> Ord('.') then
      ADigitStr := ADigitStr + Copy(S, I, 1);
end;

function PadExponent(AExp, ADigits: Int; AForceSign: Boolean): string;
begin
  Result := IntToStr(Abs(AExp));
  while Length(Result) < ADigits do
    Result := '0' + Result;
  if AExp < 0 then
    Result := '-' + Result
  else if AForceSign then
    Result := '+' + Result;
end;

function FloatExponentForm(AValue: Float64; APrecision, ADigits: Int): string;
var
  D: string;
  E: Int;
  Neg: Boolean;
begin
  FloatSigDigits(AValue, APrecision, D, E, Neg);
  Result := Copy(D, 0, 1);
  if Length(D) > 1 then
    Result := Result + '.' + Copy(D, 1, Length(D) - 1);
  Result := Result + 'E' + PadExponent(E, ADigits, True);
  if Neg then
    Result := '-' + Result;
end;

function FloatGeneralForm(AValue: Float64; APrecision, ADigits: Int): string;
var
  D: string;
  E, I: Int;
  Neg: Boolean;
begin
  if AValue = 0.0 then
    Exit('0');
  FloatSigDigits(AValue, APrecision, D, E, Neg);
  while (Length(D) > 1) and (D[Length(D) - 1] = Ord('0')) do
    D := Copy(D, 0, Length(D) - 1);
  if (E >= APrecision) or (E < -5) then
  begin
    Result := Copy(D, 0, 1);
    if Length(D) > 1 then
      Result := Result + '.' + Copy(D, 1, Length(D) - 1);
    Result := Result + 'E' + PadExponent(E, ADigits, False);
  end
  else if E < 0 then
  begin
    Result := '0.';
    for I := 1 to -E - 1 do
      Result := Result + '0';
    Result := Result + D;
  end
  else
  begin
    while Length(D) <= E do
      D := D + '0';
    Result := Copy(D, 0, E + 1);
    if Length(D) > E + 1 then
      Result := Result + '.' + Copy(D, E + 1, Length(D) - E - 1);
  end;
  if Neg then
    Result := '-' + Result;
end;

{ Insert ',' between groups of three digits in the integer part of S }
function GroupThousands(const S: string): string;
var
  IntEnd, Start, I, N: Int;
begin
  Start := 0;
  if (Length(S) > 0) and (S[0] = Ord('-')) then
    Start := 1;
  IntEnd := Pos('.', S);
  if IntEnd < 0 then
    IntEnd := Length(S);
  Result := Copy(S, IntEnd, Length(S) - IntEnd);
  N := 0;
  for I := IntEnd - 1 downto Start do
  begin
    if (N > 0) and (N mod 3 = 0) then
      Result := ',' + Result;
    Result := Copy(S, I, 1) + Result;
    Inc(N);
  end;
  Result := Copy(S, 0, Start) + Result;
end;

function FloatToStr(AValue: Float64): string;
begin
  Result := FloatToStrF(AValue, ffGeneral, 15, 0);
end;

function FloatToStrF(AValue: Float64; AFormat: TFloatFormat;
  APrecision, ADigits: Int): string;
var
  D: string;
  E, I: Int;
  Neg, AllZero: Boolean;
begin
  if AValue <> AValue then
    Exit('Nan');
  if AValue - AValue <> 0.0 then
  begin
    if AValue < 0.0 then
      Exit('-Inf');
    Exit('Inf');
  end;
  if APrecision < 1 then
    APrecision := 1
  else if APrecision > 15 then
    APrecision := 15;
  if ADigits < 0 then
    ADigits := 0;
  case AFormat of
    ffGeneral, ffExponent:
    begin
      if ADigits > 4 then
        ADigits := 4;
      if AFormat = ffGeneral then
        Result := FloatGeneralForm(AValue, APrecision, ADigits)
      else
        Result := FloatExponentForm(AValue, APrecision, ADigits);
    end;
  else
    begin
      if ADigits > 18 then
        ADigits := 18;
      if AValue <> 0.0 then
      begin
        FloatSigDigits(AValue, APrecision, D, E, Neg);
        if E >= APrecision then
          Exit(FloatExponentForm(AValue, APrecision, 0));
      end;
      Result := Format('%.' + IntToStr(ADigits) + 'f', [AValue]);
      { a value that rounds to zero carries no sign }
      if (Length(Result) > 0) and (Result[0] = Ord('-')) then
      begin
        AllZero := True;
        for I := 1 to Length(Result) - 1 do
          if (Result[I] <> Ord('0')) and (Result[I] <> Ord('.')) then
            AllZero := False;
        if AllZero then
          Result := Copy(Result, 1, Length(Result) - 1);
      end;
      if AFormat = ffNumber then
        Result := GroupThousands(Result);
    end;
  end;
end;

function IntToHex(AValue: UInt64; ADigits: Int): string;
const
  HexDigits = '0123456789ABCDEF';
var
  V: UInt64;
begin
  Result := '';
  V := AValue;
  repeat
    Result := Copy(HexDigits, Int(V and 15), 1) + Result;
    V := V shr 4;
  until V = 0;
  while Length(Result) < ADigits do
    Result := '0' + Result;
end;

function BoolToStr(B: Boolean; const ATrueS, AFalseS: string): string;
begin
  if B then
    Result := ATrueS
  else
    Result := AFalseS;
end;

function BoolToStr(B: Boolean; AUseBoolStrs: Boolean): string;
begin
  if B then
    Result := 'True'
  else
    Result := 'False'
end;

{ Whether byte I of S separates path components: '/' on every target, and
  the target's DirectorySeparator (so '\' too on Windows). }
function IsPathSepAt(const S: string; I: Int): Boolean;
begin
  Result := (I >= 0) and (I < Length(S)) and
    ((Copy(S, I, 1) = '/') or (Copy(S, I, 1) = DirectorySeparator));
end;

function ExtractFileDrive(const APath: string): string;
var
  I, N: Int;
  C: string;
begin
  Result := '';
  if DirectorySeparator <> '\' then
    Exit;
  if (Length(APath) >= 2) and (Copy(APath, 1, 1) = ':') then
  begin
    C := UpperCase(Copy(APath, 0, 1));
    if (C >= 'A') and (C <= 'Z') then
      Exit(Copy(APath, 0, 2));
  end;
  if IsPathSepAt(APath, 0) and IsPathSepAt(APath, 1) then
  begin
    { \\server\share: up to the separator after the share }
    I := 2;
    N := 0;
    while I < Length(APath) do
    begin
      if IsPathSepAt(APath, I) then
      begin
        Inc(N);
        if N = 2 then
          Break;
      end;
      Inc(I);
    end;
    Result := Copy(APath, 0, I);
  end;
end;

{ ExpandFileName — pure Pascal path normaliser.
  Resolves '..' and '.' components without a local string array.  The
  drive (Windows) is split off first; the rest is built as a string treated
  as a stack: appending a separator + segment to push, trimming the last
  segment to pop. }
function ExpandFileName(const APath: string): string;
var
  Base, Drive, Rest, Cwd, Sep: string;
  Len, I, SegStart, LastSep: Int;
  Seg: string;
begin
  if APath = '' then
  begin
    Exit(GetCurrentDir());
  end;
  Sep := DirectorySeparator;

  { Determine the drive and the base: absolute or relative }
  Drive := ExtractFileDrive(APath);
  if Drive <> '' then
  begin
    Rest := Copy(APath, Length(Drive), Length(APath) - Length(Drive));
    if IsPathSepAt(Rest, 0) or IsPathSepAt(Drive, 0) then
      Base := Rest
    else
    begin
      { drive-relative ('C:dir'): against the current directory when it is
        on that drive, else the drive's root }
      Cwd := GetCurrentDir();
      if SameText(ExtractFileDrive(Cwd), Drive) then
        Base := Copy(Cwd, Length(Drive), Length(Cwd) - Length(Drive)) +
          '/' + Rest
      else
        Base := '/' + Rest;
    end;
  end
  else if IsPathSepAt(APath, 0) then
  begin
    Base := APath;
    Drive := ExtractFileDrive(GetCurrentDir());
  end
  else
  begin
    Cwd := GetCurrentDir();
    Drive := ExtractFileDrive(Cwd);
    Base := Copy(Cwd, Length(Drive), Length(Cwd) - Length(Drive)) + '/' + APath;
  end;

  Len    := Length(Base);
  Result := '';
  I      := 0;

  { Skip a leading separator }
  if IsPathSepAt(Base, 0) then
    I := 1;

  while I <= Len do
  begin
    SegStart := I;
    while (I < Len) and not IsPathSepAt(Base, I) do
      I := I + 1;
    if I > SegStart then
      Seg := Copy(Base, SegStart, I - SegStart)
    else
      Seg := '';
    if (Seg <> '') and (Seg <> '.') then
    begin
      if Seg = '..' then
      begin
        { Pop the last segment from Result: find the last separator and
          truncate }
        LastSep := Length(Result) - 1;
        while (LastSep > 0) and (Copy(Result, LastSep, 1) <> Sep) do
          LastSep := LastSep - 1;
        if LastSep >= 0 then
          Result := Copy(Result, 0, LastSep);
      end
      else
        Result := Result + Sep + Seg;
    end;
    I := I + 1;  { skip the separator }
  end;

  if Result = '' then
    Result := Sep;
  Result := Drive + Result;
end;

{ PARTIAL STUB — exact compare only; see the interface note.  Correct on
  case-sensitive (Unix) file systems; needs a case-insensitive branch for
  Windows. }
function SameFileName(const S1, S2: string): Boolean;
begin
  Result := S1 = S2;
end;

{ The RTL's unhandled-exception report asks for the message here: an
  Exception's Message as a borrowed string data pointer, nil for any other
  object or an empty message. }
function ExceptionMessageOf(AObj: Pointer): Pointer;
var
  O: TObject;
begin
  Result := nil;
  O := TObject(AObj);
  if O is Exception then
    Result := Pointer(Exception(O).FMessage);
end;

initialization
  { From here on the RTL raises EDivByZero, EInvalidCast, EConvertError,
    ERangeError and EOutOfMemory for the runtime errors every unit's code
    reports to it, whether or not that unit uses SysUtils
    (docs/language-rationale.adoc, "Integer division by zero"). }
  _SetRuntimeErrorHooks(Pointer(@_RaiseDivByZero), Pointer(@_RaiseInvalidCast));
  _SetConvertErrorHook(Pointer(@RaiseConvertError));
  _SetRangeErrorHook(Pointer(@RaiseRangeError));
  GOutOfMemory := EOutOfMemory.Create('Out of memory');
  _SetOutOfMemoryHook(Pointer(@RaiseOutOfMemory));
  _SetFileErrorHook(Pointer(@RaiseFileError));
  _SetExceptionMessageHook(Pointer(@ExceptionMessageOf));

end.
