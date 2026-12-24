{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ IO.Channels - positioned and durable file I/O.

  TFileChannel is an open file read and written at explicit offsets, the
  ground Java's FileChannel covers, for programs that manage a file as
  pages or records (a database, an index, a log):

    Ch := TFileChannel.Create('data.db', caReadWrite, cdOpenOrCreate);
    if not Ch.TryLock() then
      raise Exception.Create('data.db is in use');
    Ch.WriteAt(PageNo * PAGE_SIZE, @Page[0], PAGE_SIZE);
    Ch.Sync();

  Behaviour:

    * ReadAt and WriteAt name their offset (pread and pwrite) and share no
      file position, so neither depends on what was read or written before.
      ReadAt reads as much as asked for unless the file ends first;
      ReadFullyAt treats an early end as an error.  WriteAt writes it all or
      raises.  Both retry a short transfer and a call a signal interrupted.
    * Writing past the end extends the file; the bytes between the old end
      and the write read as zeros.
    * Sync is the durable flush: when it returns, what was written survives
      a crash or power loss.  On macOS that is F_FULLFSYNC (plain fsync
      leaves the data in the drive's cache there), with fsync where the
      file system refuses it; fdatasync (ADataOnly) or fsync on Linux and
      FreeBSD; FlushFileBuffers on Windows.  SyncDirectory makes a newly
      created or renamed file's directory entry durable as well.
    * TryLock takes a whole-file advisory lock without waiting.  It
      conflicts with a lock taken through any other channel on the same
      file, in this process or another, and goes when the channel unlocks
      or closes (flock(2) on POSIX, not fcntl record locks, which a process
      loses when it closes ANY descriptor of the file; LockFileEx on
      Windows, on a byte far past the data so reads and writes are never
      blocked).  Advisory: a program that does not ask is not stopped.
    * Failures raise EFileSystemError (IO.Files), carrying the path and
      the OS error code; an early end in ReadFullyAt raises EEndOfFileError.
    * The descriptor is not inherited by child processes. }

unit IO.Channels;

interface

uses
  SysUtils,
  IO.Files;

type
  { What a channel may do with its file. }
  TChannelAccess = (caRead, caReadWrite);

  { What opening does when the file is, or is not, there: cdOpenExisting
    fails on a missing file (ENOENT), cdCreateNew on an existing one
    (EEXIST), and cdOpenOrCreate opens it, creating it empty if missing.
    A created file gets mode 0666 less the umask. }
  TChannelDisposition = (cdOpenExisting, cdCreateNew, cdOpenOrCreate);

  { Raised by ReadFullyAt when the file ends before the range asked for:
    Wanted bytes were asked for at Offset, and only Got were there. }
  EEndOfFileError = class(EInOutError)
  private
    FPath: string;
    FOffset: Int64;
    FWanted: Int;
    FGot: Int;
  public
    constructor Create(const APath: string; AOffset: Int64; AWanted, AGot: Int);
    property Path: string read FPath;
    property Offset: Int64 read FOffset;
    property Wanted: Int read FWanted;
    property Got: Int read FGot;
  end;

  { An open file read and written at explicit offsets.  Not safe to Close
    while another thread uses the channel; concurrent ReadAt and WriteAt
    calls are safe, as pread and pwrite are. }
  TFileChannel = class
  private
    FPath: string;
    FAccess: TChannelAccess;
    FFd: Int32;
    FOpen: Boolean;
    { 0 none, 1 shared, 2 exclusive }
    FLockMode: Int32;
    procedure CheckOpen(const AOperation: string);
    procedure CheckRange(const AOperation: string; AOffset: Int64; ACount: Int);
    { Release the lock and the descriptor; 0, or the failing close's
      result. }
    function Release(): Int;
  public
    { Open APath; raises EFileSystemError when it cannot be opened. }
    constructor Create(const APath: string; AAccess: TChannelAccess = caRead;
      ADisposition: TChannelDisposition = cdOpenExisting);
    { Closes the channel, if still open, ignoring a failing close. }
    destructor Destroy; override;

    { Close the file, releasing any lock.  Does nothing when already
      closed.  Raises EFileSystemError when the close reports a failure (a
      write the system had deferred, on NFS for instance). }
    procedure Close();

    { Read up to ACount bytes at file offset AOffset into ABuf.  Returns
      the count read, which is less than ACount only when the file ends
      first (0 at or past the end). }
    function ReadAt(AOffset: Int64; ABuf: Pointer; ACount: Int): Int;
    { Read exactly ACount bytes at AOffset into ABuf; raises
      EEndOfFileError when the file ends first. }
    procedure ReadFullyAt(AOffset: Int64; ABuf: Pointer; ACount: Int);
    { Write the ACount bytes at ABuf at file offset AOffset, extending the
      file if they reach past its end.  Writes all of them or raises. }
    procedure WriteAt(AOffset: Int64; ABuf: Pointer; ACount: Int);

    { The file's size in bytes. }
    function Size(): Int64;
    { Make the file ANewSize bytes long: cut short, or grown with zeros. }
    procedure SetSize(ANewSize: Int64);
    { Cut the file to ANewSize bytes when it is longer; a file already that
      size or shorter is left alone (Java's FileChannel.truncate). }
    procedure Truncate(ANewSize: Int64);

    { Flush what was written to stable storage: the data, and unless
      ADataOnly the metadata (size, times) too.  Where the platform has no
      data-only flush, ADataOnly flushes both. }
    procedure Sync(ADataOnly: Boolean = False);

    { Take a whole-file advisory lock without waiting: exclusive, or shared
      with other shared holders.  False when another channel holds a lock
      that conflicts.  A channel already holding the kind asked for gets
      True; holding the other kind, it releases that first, so a refused
      conversion leaves no lock held. }
    function TryLock(AExclusive: Boolean = True): Boolean;
    { Release the lock this channel holds; does nothing when it holds
      none. }
    procedure Unlock();

    { Flush the directory APath itself, so a file just created, renamed or
      removed in it stays so after a crash.  Does nothing on Windows, whose
      file system journals directory entries. }
    static procedure SyncDirectory(const APath: string);

    property Path: string read FPath;
    property Access: TChannelAccess read FAccess;
    property IsOpen: Boolean read FOpen;
  end;

implementation

{ ---- OS bindings ------------------------------------------------------------ }

{ The errno behind a failed call's result, in both link profiles
  (runtime.errno.*). }
function OsErrorOf(N: Int64): Int; external name '_OsErrorOf';
function _FsClose(Fd: Int32): Int32; external name '_FsClose';
{ rtl.platform.abi: positioned and durable I/O (TRtlPlatform.FsOpen and the
  rest).  A negative result is a failure; _FsLock answers 1 when another
  descriptor holds a conflicting lock. }
function _FsOpen(const Path: string; AWrite, ADisposition: Int32): Int32;
  external name '_FsOpen';
function _FsPread(Fd: Int32; Buf: Pointer; Count, Offset: Int64): Int64;
  external name '_FsPread';
function _FsPwrite(Fd: Int32; Buf: Pointer; Count, Offset: Int64): Int64;
  external name '_FsPwrite';
function _FsFileSize(Fd: Int32): Int64; external name '_FsFileSize';
function _FsTruncate(Fd: Int32; Size: Int64): Int32; external name '_FsTruncate';
function _FsSync(Fd: Int32; ADataOnly: Int32): Int32; external name '_FsSync';
function _FsLock(Fd: Int32; AMode: Int32): Int32; external name '_FsLock';
function _FsSyncDir(const Path: string): Int32; external name '_FsSyncDir';

const
  EIO = 5;
  EBADF = 9;
  EINVAL = 22;

  LOCK_NONE = 0;
  LOCK_SHARED = 1;
  LOCK_EXCLUSIVE = 2;

{ Raise for a failed call result ARc (the errno is read before anything else
  can disturb it). }
procedure FailRc(const AOperation, APath: string; ARc: Int64);
var
  Code: Int;
begin
  Code := OsErrorOf(ARc);
  if Code = 0 then
    Code := EIO;   { a failure that left no errno }
  raise EFileSystemError.Create(AOperation, APath, Code);
end;

{ ---- EEndOfFileError -------------------------------------------------------- }

constructor EEndOfFileError.Create(const APath: string; AOffset: Int64;
  AWanted, AGot: Int);
begin
  inherited Create('Unexpected end of file "' + APath + '": wanted ' +
    IntToStr(AWanted) + ' bytes at offset ' + IntToStr(AOffset) + ', got ' +
    IntToStr(AGot));
  FPath := APath;
  FOffset := AOffset;
  FWanted := AWanted;
  FGot := AGot;
end;

{ ---- TFileChannel ----------------------------------------------------------- }

constructor TFileChannel.Create(const APath: string;
  AAccess: TChannelAccess = caRead;
  ADisposition: TChannelDisposition = cdOpenExisting);
var
  Fd: Int32;
  Write: Int32;
begin
  inherited Create();
  FPath := APath;
  FAccess := AAccess;
  Write := 0;
  if AAccess = caReadWrite then
    Write := 1;
  Fd := _FsOpen(APath, Write, Ord(ADisposition));
  if Fd < 0 then
    FailRc('Cannot open', APath, Fd);
  FFd := Fd;
  FOpen := True;
end;

destructor TFileChannel.Destroy;
begin
  Release();
  inherited Destroy();
end;

function TFileChannel.Release(): Int;
begin
  Result := 0;
  if not FOpen then
    Exit;
  { Windows may release a closed handle's locks only later: unlock first. }
  if FLockMode <> LOCK_NONE then
    _FsLock(FFd, LOCK_NONE);
  FLockMode := LOCK_NONE;
  FOpen := False;
  Result := _FsClose(FFd);
  FFd := -1;
end;

procedure TFileChannel.Close();
var
  Rc: Int;
begin
  Rc := Release();
  if Rc < 0 then
    FailRc('Cannot close', FPath, Rc);
end;

procedure TFileChannel.CheckOpen(const AOperation: string);
begin
  if not FOpen then
    raise EFileSystemError.Create(AOperation + ' closed channel', FPath, EBADF);
end;

procedure TFileChannel.CheckRange(const AOperation: string; AOffset: Int64;
  ACount: Int);
begin
  CheckOpen(AOperation);
  if (AOffset < 0) or (ACount < 0) then
    raise EFileSystemError.Create(AOperation + ' at offset ' +
      IntToStr(AOffset) + ', count ' + IntToStr(ACount) + ',', FPath, EINVAL);
end;

function TFileChannel.ReadAt(AOffset: Int64; ABuf: Pointer; ACount: Int): Int;
var
  N: Int64;
begin
  CheckRange('Cannot read', AOffset, ACount);
  Result := 0;
  while Result < ACount do
  begin
    N := _FsPread(FFd, Pointer(PChar(ABuf) + Result), ACount - Result,
      AOffset + Result);
    if N < 0 then
      FailRc('Cannot read', FPath, N);
    if N = 0 then
      Break;          { the end of the file }
    Result := Result + N;
  end;
end;

procedure TFileChannel.ReadFullyAt(AOffset: Int64; ABuf: Pointer; ACount: Int);
var
  Got: Int;
begin
  Got := ReadAt(AOffset, ABuf, ACount);
  if Got < ACount then
    raise EEndOfFileError.Create(FPath, AOffset, ACount, Got);
end;

procedure TFileChannel.WriteAt(AOffset: Int64; ABuf: Pointer; ACount: Int);
var
  Done: Int;
  N: Int64;
begin
  CheckRange('Cannot write', AOffset, ACount);
  Done := 0;
  while Done < ACount do
  begin
    N := _FsPwrite(FFd, Pointer(PChar(ABuf) + Done), ACount - Done,
      AOffset + Done);
    if N < 0 then
      FailRc('Cannot write', FPath, N);
    if N = 0 then
      raise EFileSystemError.Create('Cannot write', FPath, EIO);   { no progress }
    Done := Done + N;
  end;
end;

function TFileChannel.Size(): Int64;
begin
  CheckOpen('Cannot size');
  Result := _FsFileSize(FFd);
  if Result < 0 then
    FailRc('Cannot size', FPath, Result);
end;

procedure TFileChannel.SetSize(ANewSize: Int64);
var
  Rc: Int;
begin
  CheckRange('Cannot resize', ANewSize, 0);
  Rc := _FsTruncate(FFd, ANewSize);
  if Rc < 0 then
    FailRc('Cannot resize', FPath, Rc);
end;

procedure TFileChannel.Truncate(ANewSize: Int64);
begin
  if ANewSize < Self.Size() then
    SetSize(ANewSize);
end;

procedure TFileChannel.Sync(ADataOnly: Boolean = False);
var
  Rc: Int;
  DataOnly: Int32;
begin
  CheckOpen('Cannot sync');
  DataOnly := 0;
  if ADataOnly then
    DataOnly := 1;
  Rc := _FsSync(FFd, DataOnly);
  if Rc < 0 then
    FailRc('Cannot sync', FPath, Rc);
end;

function TFileChannel.TryLock(AExclusive: Boolean = True): Boolean;
var
  Want: Int32;
  Rc: Int;
begin
  CheckOpen('Cannot lock');
  Want := LOCK_SHARED;
  if AExclusive then
    Want := LOCK_EXCLUSIVE;
  if FLockMode = Want then
    Exit(True);
  if FLockMode <> LOCK_NONE then
    Unlock();
  Rc := _FsLock(FFd, Want);
  if Rc = 1 then
    Exit(False);
  if Rc < 0 then
    FailRc('Cannot lock', FPath, Rc);
  FLockMode := Want;
  Result := True;
end;

procedure TFileChannel.Unlock();
var
  Rc: Int;
begin
  CheckOpen('Cannot unlock');
  if FLockMode = LOCK_NONE then
    Exit;
  FLockMode := LOCK_NONE;
  Rc := _FsLock(FFd, LOCK_NONE);
  if Rc < 0 then
    FailRc('Cannot unlock', FPath, Rc);
end;

static procedure TFileChannel.SyncDirectory(const APath: string);
var
  Rc: Int;
begin
  Rc := _FsSyncDir(APath);
  if Rc < 0 then
    FailRc('Cannot sync directory', APath, Rc);
end;

end.
