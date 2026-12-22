{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}
unit rtl.platform.abi;
// Blaise RTL -- the flat platform ABI.
//
// The compiler emits calls to these underscore functions (_SysWriteStr,
// _FileExists, _TimeNow, ...), and stdlib units bind some of them through
// `external name`.  Each one delegates to the platform object GRtlPlatform, so
// none of them knows which OS it runs on: the same unit serves every target,
// and a new target supplies only its TRtlPlatform subclass.  They lived in
// rtl.platform.posix until the Windows target needed them without the POSIX
// adapter.
//
// The flat functions that are not plain delegations stay with their adapter:
// _SetArgs (it creates the adapter's platform object), _EnvVector and
// _PathStat (POSIX layouts), and _SysWritePChar.

interface

uses
  rtl.platform;

function  _ParamCount: Int32;
function  _ParamStr(Index: Int32): Pointer;

{ File operations }
function  _FileExists(const Path: string): Int32;
procedure _DeleteFile(const Path: string);
function  _RenameFile(const OldPath, NewPath: string): Int32;
function  _ReadFile(const Path: string): Pointer;
{ WriteFile and AppendFile fail loudly: a file that cannot be opened or
  written raises EInOutError through the hook SysUtils installs
  (_SetFileErrorHook), or, in a program without SysUtils, stops it with
  runtime error 101 (FPC's "disk write error").  They never return having
  written nothing in silence. }
procedure _WriteFile(const Path, Content: string);
procedure _AppendFile(const Path, Content: string);
{ AHook: procedure(const APath: string; ACode: Int32), never returning;
  called with the file and the OS error code (errno, or the Win32 error). }
procedure _SetFileErrorHook(AHook: Pointer);
function  _FileAge(const Path: string): Int64;

{ Directory operations }
function  _DirectoryExists(const Path: string): Int32;
{ Not a compiler builtin: stdlib's IO.Files imports it via `external name`. }
function  _PathKind(const Path: string; FollowLinks: Int32): Int32;
function  _ForceDirectories(const Path: string): Int32;
procedure _RemoveDir(const Path: string);
function  _GetCurrentDir: Pointer;
function  _SetCurrentDir(const Path: string): Int32;
function  _ListDir(const Path: string): Pointer;

{ OS utilities }
function  _GetTempDir: Pointer;
function  _GetTempFileName(const Dir, Prefix: string): Pointer;
function  _GetProcessID: Int32;
{ Not compiler builtins: the compiler's own units import them via
  `external name`. }
function  _ReadLink(const Path: string): string;
function  _MakeExecutable(const Path: string): Int32;
function  _RandomBytes(Buf: Pointer; Count: Int): Int32;
function  _GetEnvVar(const Name: string): Pointer;
procedure _Sleep(Ms: Int32);
procedure _Halt(Code: Int32);
function  _Exec(const Cmd: string): Int32;

{ Console I/O }
procedure _SysWriteStr(Fd: Int32; S: Pointer);
procedure _SysWriteInt(Fd: Int32; N: Int32);
procedure _SysWriteInt64(Fd: Int32; N: Int64);
procedure _SysWriteUInt64(Fd: Int32; N: UInt64);
procedure _SysWriteDouble(Fd: Int32; V: Float64);
procedure _SysWriteSingle(Fd: Int32; V: Float32);
procedure _SysWriteBool(Fd: Int32; B: Boolean);
procedure _SysWriteNewline(Fd: Int32);

{ File-descriptor primitives }
function  _FdOpenRead(Path: Pointer): Int32;
function  _FdOpenWrite(Path: Pointer): Int32;
function  _FdOpenAppend(Path: Pointer): Int32;
function  _FdRead(Fd: Int32; Buf: Pointer; Count: Int): Int;
function  _FdWrite(Fd: Int32; Buf: Pointer; Count: Int): Int;
function  _FdSeek(Fd: Int32; Offset: Int64; Origin: Int32): Int64;
function  _FdSize(Fd: Int32): Int64;
procedure _FdClose(Fd: Int32);

{ POSIX-shaped file-system calls (TRtlPlatform.Fs*).  Not compiler builtins:
  stdlib's IO.Files imports them via `external name`. }
function  _FsClose(Fd: Int32): Int32;
function  _FsUnlink(const Path: string): Int32;
function  _FsRmdir(const Path: string): Int32;
function  _FsMkdir(const Path: string; Mode: Int32): Int32;
function  _FsRename(const OldPath, NewPath: string): Int32;
function  _FsChmod(const Path: string; Mode: Int32): Int32;
function  _FsSymlink(const Target, LinkPath: string): Int32;
function  _FsReadlink(const Path: string; Buf: Pointer; Size: Int64): Int64;
function  _FsAccess(const Path: string; Mode: Int32): Int32;
function  _FsSetModified(const Path: string; Sec, NSec: Int64): Int32;
function  _FsIsHidden(const Path: string): Int32;
function  _FsMoveToTrash(const Path: string): Int32;
function  _IsTerminal(Fd: Int32): Int32;

{ Positioned and durable file I/O (TRtlPlatform.FsOpen and the rest).  Not
  compiler builtins: stdlib's IO.Channels imports them via `external name`.
  AWrite and ADataOnly are 0 or 1. }
function  _FsOpen(const Path: string; AWrite, ADisposition: Int32): Int32;
function  _FsPread(Fd: Int32; Buf: Pointer; Count, Offset: Int64): Int64;
function  _FsPwrite(Fd: Int32; Buf: Pointer; Count, Offset: Int64): Int64;
function  _FsFileSize(Fd: Int32): Int64;
function  _FsTruncate(Fd: Int32; Size: Int64): Int32;
function  _FsSync(Fd: Int32; ADataOnly: Int32): Int32;
function  _FsLock(Fd: Int32; AMode: Int32): Int32;
function  _FsSyncDir(const Path: string): Int32;

{ Child processes with three pipes (TRtlPlatform.Proc*).  Not compiler
  builtins: stdlib's IO.Process imports them via `external name`. }
function  _ProcSpawn(const Exe, Args, Env, Cwd: string; UseEnv: Int32;
  Fds, Child: Pointer): Int32;
function  _ProcWait(Child: Int64; Block: Int32; ExitCode: Pointer): Int32;
function  _ProcSignal(Child: Int64; Force: Int32): Int32;
function  _ProcPid(Child: Int64): Int32;
procedure _ProcRelease(Child: Int64);
function  _ProcPollRead(Fds: Pointer; Count, TimeoutMs: Int32;
  Ready: Pointer): Int32;

{ Date/Time }
function  _TimeNow: Int64;
function  _TimeLocalOffsetSecs: Int32;
procedure _TimeSplit(Nanos: Int64;
  out Year, Month, Day, Hour, Min, Sec, NSec: Int32);
function  _TimeJoin(Year, Month, Day, Hour, Min, Sec, NSec: Int32): Int64;
function  _TimeIsLeapYear(Year: Int32): Int32;
function  _TimeDaysInMonth(Year, Month: Int32): Int32;

{ Process management }
function  _ProcessCreate: Pointer;
procedure _ProcessSetExe(Proc: Pointer; ExeStr: Pointer);
procedure _ProcessAddArg(Proc: Pointer; ArgStr: Pointer);
procedure _ProcessExecute(Proc: Pointer);
function  _ProcessRunning(Proc: Pointer): Int32;
function  _ProcessReadOutput(Proc: Pointer): Pointer;
procedure _ProcessWaitOnExit(Proc: Pointer);
function  _ProcessExitCode(Proc: Pointer): Int32;
procedure _ProcessFree(Proc: Pointer);

implementation

{ runtime.arc.  A platform method returns its string owned (count 1), while
  the compiler takes the result of a string built-in as unowned (count 0)
  and retains it: handed on as it was, every ParamStr, ReadFile, GetEnvVar,
  ... result kept a reference nobody released. }
function _StringDisown(Ptr: Pointer): Pointer; external name '_StringDisown';

{ Hands the reference AStr holds to the caller as such an unowned result:
  AStr is emptied without a release, so its own scope exit releases
  nothing.  (A cast of the call result, Pointer(GRtlPlatform.F()), only
  worked while a cast leaked its operand's reference:
  BUG-20261222-pointer-cast-transient-leak.) }
function HandOffStr(var AStr: string): Pointer;
var
  Slot: ^Pointer;
begin
  Slot := Pointer(@AStr);
  Result := _StringDisown(Slot^);
  Slot^ := nil;
end;

function _ParamCount: Int32;
begin
  Result := GRtlPlatform.ParamCount();
end;

function _ParamStr(Index: Int32): Pointer;
var
  S: string;
begin
  S := GRtlPlatform.ParamStr(Index);
  Result := HandOffStr(S);
end;

function _FileExists(const Path: string): Int32;
begin
  if GRtlPlatform.FileExists(Path) then Result := 1 else Result := 0;
end;

procedure _DeleteFile(const Path: string);
begin
  GRtlPlatform.DeleteFile(Path);
end;

function _RenameFile(const OldPath, NewPath: string): Int32;
begin
  if GRtlPlatform.RenameFile(OldPath, NewPath) then Result := 1 else Result := 0;
end;

function _ReadFile(const Path: string): Pointer;
var
  S: string;
begin
  S := GRtlPlatform.ReadFile(Path);
  Result := HandOffStr(S);
end;

type
  TFileErrorHook = procedure(APath: Pointer; ACode: Int32);

{ runtime.exc: a fatal runtime error, reported and exited with ACode }
procedure _RuntimeError(ACode: Int32; const AMsg: string); external name '_RuntimeError';

{ AValue in decimal }
function DecimalStr(AValue: Int64): string;
var
  V: Int64;
begin
  Result := '';
  V := AValue;
  if V < 0 then
    V := -V;
  repeat
    Result := Chr(48 + (V mod 10)) + Result;
    V := V div 10;
  until V = 0;
  if AValue < 0 then
    Result := '-' + Result;
end;

var
  { set once, by SysUtils' initialization; nil without SysUtils }
  GFileErrorHook: Pointer;

procedure _SetFileErrorHook(AHook: Pointer);
begin
  GFileErrorHook := AHook;
end;

{ APath could not be written (ACode the OS error): EInOutError through the
  hook, else runtime error 101.  Never returns. }
procedure FileWriteFailed(const APath: string; ACode: Int32);
var
  Hook: TFileErrorHook;
begin
  if GFileErrorHook <> nil then
  begin
    Hook := TFileErrorHook(GFileErrorHook);
    Hook(Pointer(APath), ACode);
  end;
  _RuntimeError(101, 'cannot write ' + APath + ' (OS error ' +
    DecimalStr(ACode) + ')');
end;

procedure _WriteFile(const Path, Content: string);
var
  Code: Int32;
begin
  Code := GRtlPlatform.WriteFile(Path, Content);
  if Code <> 0 then
    FileWriteFailed(Path, Code);
end;

procedure _AppendFile(const Path, Content: string);
var
  Code: Int32;
begin
  Code := GRtlPlatform.AppendFile(Path, Content);
  if Code <> 0 then
    FileWriteFailed(Path, Code);
end;

function _FileAge(const Path: string): Int64;
begin
  Result := GRtlPlatform.FileAge(Path);
end;

function _DirectoryExists(const Path: string): Int32;
begin
  if GRtlPlatform.DirectoryExists(Path) then Result := 1 else Result := 0;
end;

function _PathKind(const Path: string; FollowLinks: Int32): Int32;
begin
  Result := GRtlPlatform.PathKind(Path, FollowLinks <> 0);
end;

function _ForceDirectories(const Path: string): Int32;
begin
  if GRtlPlatform.ForceDirectories(Path) then Result := 1 else Result := 0;
end;

procedure _RemoveDir(const Path: string);
begin
  GRtlPlatform.RemoveDir(Path);
end;

function _GetCurrentDir: Pointer;
var
  S: string;
begin
  S := GRtlPlatform.GetCurrentDir();
  Result := HandOffStr(S);
end;

function _SetCurrentDir(const Path: string): Int32;
begin
  if GRtlPlatform.SetCurrentDir(Path) then Result := 1 else Result := 0;
end;

function _ListDir(const Path: string): Pointer;
var
  S: string;
begin
  S := GRtlPlatform.ListDir(Path);
  Result := HandOffStr(S);
end;

function _GetTempDir: Pointer;
var
  S: string;
begin
  S := GRtlPlatform.GetTempDir();
  Result := HandOffStr(S);
end;

function _GetTempFileName(const Dir, Prefix: string): Pointer;
var
  S: string;
begin
  S := GRtlPlatform.GetTempFileName(Dir, Prefix);
  Result := HandOffStr(S);
end;

function _GetProcessID: Int32;
begin
  Result := GRtlPlatform.GetProcessID();
end;

function _ReadLink(const Path: string): string;
begin
  Result := GRtlPlatform.ReadLink(Path);
end;

function _MakeExecutable(const Path: string): Int32;
begin
  if GRtlPlatform.MakeExecutable(Path) then Result := 1 else Result := 0;
end;

function _RandomBytes(Buf: Pointer; Count: Int): Int32;
begin
  if GRtlPlatform.RandomBytes(Buf, Count) then Result := 1 else Result := 0;
end;

function _GetEnvVar(const Name: string): Pointer;
var
  S: string;
begin
  S := GRtlPlatform.GetEnvVar(Name);
  Result := HandOffStr(S);
end;

procedure _Sleep(Ms: Int32);
begin
  GRtlPlatform.Sleep(Ms);
end;

procedure _Halt(Code: Int32);
begin
  GRtlPlatform.Halt(Code);
end;

function _Exec(const Cmd: string): Int32;
begin
  Result := GRtlPlatform.Exec(Cmd);
end;

procedure _SysWriteStr(Fd: Int32; S: Pointer);
begin
  GRtlPlatform.SysWriteStr(Fd, S);
end;

{ Write/WriteLn of a PChar: the bytes up to its NUL.  A PChar need not point
  into a Blaise string, so there is no length header in front of it to read
  (that is _SysWriteStr's contract). }
procedure _SysWriteInt(Fd: Int32; N: Int32);
begin
  GRtlPlatform.SysWriteInt(Fd, N);
end;

procedure _SysWriteInt64(Fd: Int32; N: Int64);
begin
  GRtlPlatform.SysWriteInt64(Fd, N);
end;

procedure _SysWriteUInt64(Fd: Int32; N: UInt64);
begin
  GRtlPlatform.SysWriteUInt64(Fd, N);
end;

procedure _SysWriteDouble(Fd: Int32; V: Float64);
begin
  GRtlPlatform.SysWriteDouble(Fd, V);
end;

procedure _SysWriteSingle(Fd: Int32; V: Float32);
begin
  GRtlPlatform.SysWriteSingle(Fd, V);
end;

procedure _SysWriteBool(Fd: Int32; B: Boolean);
begin
  GRtlPlatform.SysWriteBool(Fd, B);
end;

procedure _SysWriteNewline(Fd: Int32);
begin
  GRtlPlatform.SysWriteNewline(Fd);
end;

function _FdOpenRead(Path: Pointer): Int32;
begin
  Result := GRtlPlatform.FdOpenRead(Path);
end;

function _FdOpenWrite(Path: Pointer): Int32;
begin
  Result := GRtlPlatform.FdOpenWrite(Path);
end;

function _FdOpenAppend(Path: Pointer): Int32;
begin
  Result := GRtlPlatform.FdOpenAppend(Path);
end;

function _FdRead(Fd: Int32; Buf: Pointer; Count: Int): Int;
begin
  Result := GRtlPlatform.FdRead(Fd, Buf, Count);
end;

function _FdWrite(Fd: Int32; Buf: Pointer; Count: Int): Int;
begin
  Result := GRtlPlatform.FdWrite(Fd, Buf, Count);
end;

function _FdSeek(Fd: Int32; Offset: Int64; Origin: Int32): Int64;
begin
  Result := GRtlPlatform.FdSeek(Fd, Offset, Origin);
end;

function _FdSize(Fd: Int32): Int64;
begin
  Result := GRtlPlatform.FdSize(Fd);
end;

procedure _FdClose(Fd: Int32);
begin
  GRtlPlatform.FdClose(Fd);
end;

function _FsClose(Fd: Int32): Int32;
begin
  Result := GRtlPlatform.FsClose(Fd);
end;

function _FsUnlink(const Path: string): Int32;
begin
  Result := GRtlPlatform.FsUnlink(Path);
end;

function _FsRmdir(const Path: string): Int32;
begin
  Result := GRtlPlatform.FsRmdir(Path);
end;

function _FsMkdir(const Path: string; Mode: Int32): Int32;
begin
  Result := GRtlPlatform.FsMkdir(Path, Mode);
end;

function _FsRename(const OldPath, NewPath: string): Int32;
begin
  Result := GRtlPlatform.FsRename(OldPath, NewPath);
end;

function _FsChmod(const Path: string; Mode: Int32): Int32;
begin
  Result := GRtlPlatform.FsChmod(Path, Mode);
end;

function _FsSymlink(const Target, LinkPath: string): Int32;
begin
  Result := GRtlPlatform.FsSymlink(Target, LinkPath);
end;

function _FsReadlink(const Path: string; Buf: Pointer; Size: Int64): Int64;
begin
  Result := GRtlPlatform.FsReadlink(Path, Buf, Size);
end;

function _FsAccess(const Path: string; Mode: Int32): Int32;
begin
  Result := GRtlPlatform.FsAccess(Path, Mode);
end;

function _FsSetModified(const Path: string; Sec, NSec: Int64): Int32;
begin
  Result := GRtlPlatform.FsSetModified(Path, Sec, NSec);
end;

function _FsIsHidden(const Path: string): Int32;
begin
  if GRtlPlatform.FsIsHidden(Path) then Result := 1 else Result := 0;
end;

function _FsMoveToTrash(const Path: string): Int32;
begin
  Result := GRtlPlatform.FsMoveToTrash(Path);
end;

function _IsTerminal(Fd: Int32): Int32;
begin
  if GRtlPlatform.IsTerminal(Fd) then Result := 1 else Result := 0;
end;

function _FsOpen(const Path: string; AWrite, ADisposition: Int32): Int32;
begin
  Result := GRtlPlatform.FsOpen(Path, AWrite <> 0, ADisposition);
end;

function _FsPread(Fd: Int32; Buf: Pointer; Count, Offset: Int64): Int64;
begin
  Result := GRtlPlatform.FsPread(Fd, Buf, Count, Offset);
end;

function _FsPwrite(Fd: Int32; Buf: Pointer; Count, Offset: Int64): Int64;
begin
  Result := GRtlPlatform.FsPwrite(Fd, Buf, Count, Offset);
end;

function _FsFileSize(Fd: Int32): Int64;
begin
  Result := GRtlPlatform.FsFileSize(Fd);
end;

function _FsTruncate(Fd: Int32; Size: Int64): Int32;
begin
  Result := GRtlPlatform.FsTruncate(Fd, Size);
end;

function _FsSync(Fd: Int32; ADataOnly: Int32): Int32;
begin
  Result := GRtlPlatform.FsSync(Fd, ADataOnly <> 0);
end;

function _FsLock(Fd: Int32; AMode: Int32): Int32;
begin
  Result := GRtlPlatform.FsLock(Fd, AMode);
end;

function _FsSyncDir(const Path: string): Int32;
begin
  Result := GRtlPlatform.FsSyncDir(Path);
end;

function _ProcSpawn(const Exe, Args, Env, Cwd: string; UseEnv: Int32;
  Fds, Child: Pointer): Int32;
begin
  Result := GRtlPlatform.ProcSpawn(Exe, Args, Env, Cwd, UseEnv, Fds, Child);
end;

function _ProcWait(Child: Int64; Block: Int32; ExitCode: Pointer): Int32;
begin
  Result := GRtlPlatform.ProcWait(Child, Block, ExitCode);
end;

function _ProcSignal(Child: Int64; Force: Int32): Int32;
begin
  Result := GRtlPlatform.ProcSignal(Child, Force);
end;

function _ProcPid(Child: Int64): Int32;
begin
  Result := GRtlPlatform.ProcPid(Child);
end;

procedure _ProcRelease(Child: Int64);
begin
  GRtlPlatform.ProcRelease(Child);
end;

function _ProcPollRead(Fds: Pointer; Count, TimeoutMs: Int32;
  Ready: Pointer): Int32;
begin
  Result := GRtlPlatform.ProcPollRead(Fds, Count, TimeoutMs, Ready);
end;

function _TimeNow: Int64;
begin
  Result := GRtlPlatform.TimeNow();
end;

function _TimeLocalOffsetSecs: Int32;
begin
  Result := GRtlPlatform.TimeLocalOffsetSecs();
end;

procedure _TimeSplit(Nanos: Int64;
  out Year, Month, Day, Hour, Min, Sec, NSec: Int32);
begin
  GRtlPlatform.TimeSplit(Nanos, Year, Month, Day, Hour, Min, Sec, NSec);
end;

function _TimeJoin(Year, Month, Day, Hour, Min, Sec, NSec: Int32): Int64;
begin
  Result := GRtlPlatform.TimeJoin(Year, Month, Day, Hour, Min, Sec, NSec);
end;

function _TimeIsLeapYear(Year: Int32): Int32;
begin
  Result := GRtlPlatform.TimeIsLeapYear(Year);
end;

function _TimeDaysInMonth(Year, Month: Int32): Int32;
begin
  Result := GRtlPlatform.TimeDaysInMonth(Year, Month);
end;

function _ProcessCreate: Pointer;
begin
  Result := GRtlPlatform.ProcessCreate();
end;

procedure _ProcessSetExe(Proc: Pointer; ExeStr: Pointer);
begin
  GRtlPlatform.ProcessSetExe(Proc, ExeStr);
end;

procedure _ProcessAddArg(Proc: Pointer; ArgStr: Pointer);
begin
  GRtlPlatform.ProcessAddArg(Proc, ArgStr);
end;

procedure _ProcessExecute(Proc: Pointer);
begin
  GRtlPlatform.ProcessExecute(Proc);
end;

function _ProcessRunning(Proc: Pointer): Int32;
begin
  Result := GRtlPlatform.ProcessRunning(Proc);
end;

function _ProcessReadOutput(Proc: Pointer): Pointer;
begin
  Result := GRtlPlatform.ProcessReadOutput(Proc);
end;

procedure _ProcessWaitOnExit(Proc: Pointer);
begin
  GRtlPlatform.ProcessWaitOnExit(Proc);
end;

function _ProcessExitCode(Proc: Pointer): Int32;
begin
  Result := GRtlPlatform.ProcessExitCode(Proc);
end;

procedure _ProcessFree(Proc: Pointer);
begin
  GRtlPlatform.ProcessFree(Proc);
end;

end.
