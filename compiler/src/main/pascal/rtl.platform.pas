{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit rtl.platform;

// Blaise RTL — platform abstraction layer.
//
// TRtlPlatform is the abstract base class defining all OS-level operations.
// No {$IFDEF} directives appear in the CLASS APIs of this unit or its concrete
// implementations.  Platform-specific behaviour is expressed by subclassing
// TRtlPlatform and assigning the instance to GRtlPlatform at program start.
// One carve-out: link-level FLAT functions in the concrete layout units
// (pre-init leaves like _MapAnonFlag, imported via `external name`) share one
// global symbol name across every layout unit, so each is guarded by its
// target define — otherwise a host build that imports a foreign layout unit
// for its class API (e.g. cp.test.platformlayout.freebsd) links two
// definitions and the wrong OS's value can win.
//
// Each supported platform provides a single concrete subclass:
//   - TRtlPlatformPosix  (Linux, FreeBSD)
//   - TRtlPlatformDarwin (macOS)  — future
//   - TRtlPlatformWin32  (Windows) — future

interface

type
  TRtlPlatform = class
  public
    { File operations }
    function FileExists(const APath: string): Boolean; virtual; abstract;
    procedure DeleteFile(const APath: string); virtual; abstract;
    function RenameFile(const AOldPath, ANewPath: string): Boolean; virtual; abstract;
    function ReadFile(const APath: string): string; virtual; abstract;
    { Write (replace) or append APath's content.  0 on success, else the OS
      error code (errno, or the Win32 error): _WriteFile and _AppendFile turn
      a failure into EInOutError (rtl.platform.abi). }
    function WriteFile(const APath, AContent: string): Int32; virtual; abstract;
    function AppendFile(const APath, AContent: string): Int32; virtual; abstract;
    function FileAge(const APath: string): Int64; virtual; abstract;

    { Directory operations }
    function DirectoryExists(const APath: string): Boolean; virtual; abstract;
    { What kind of file-system entry APath is: 0 missing (or not stat-able),
      1 regular file, 2 directory, 3 symbolic link, 4 anything else (FIFO,
      socket, device).  With AFollowLinks a link reports its target's kind
      (stat); without it the link itself (lstat), so 3 is only seen then.
      Unlike FileExists it never opens the path -- opening a FIFO blocks. }
    function PathKind(const APath: string; AFollowLinks: Boolean): Int32; virtual; abstract;
    function ForceDirectories(const APath: string): Boolean; virtual; abstract;
    function RemoveDir(const APath: string): Boolean; virtual; abstract;
    function GetCurrentDir: string; virtual; abstract;
    function SetCurrentDir(const APath: string): Boolean; virtual; abstract;
    { The names of the entries in APath, separated by #10 (no trailing
      separator).  '.' and '..' are omitted.  Returns '' for an empty or
      unreadable directory — callers that must distinguish the two should
      check DirectoryExists first.  Names are returned in whatever order the
      filesystem yields; the caller sorts if it needs a stable order.

      A flat delimited string rather than a list type because the RTL sits
      below the collection units. }
    function ListDir(const APath: string): string; virtual; abstract;

    { OS utilities }
    function GetTempDir: string; virtual; abstract;
    function GetTempFileName(const ADir, APrefix: string): string; virtual; abstract;
    function GetProcessID: Int32; virtual; abstract;
    { The target of the symbolic link APath, as stored (it may be relative);
      '' when APath is not a symbolic link. }
    function ReadLink(const APath: string): string; virtual; abstract;
    { Mark APath executable (mode 0755 where files carry one); True on
      success.  Where files have no executable bit it only checks that
      APath exists. }
    function MakeExecutable(const APath: string): Boolean; virtual; abstract;
    { Fill ACount bytes at ABuf from the operating system's CSPRNG; True on
      success.  For keys and identifiers (uuid, the WebSocket mask). }
    function RandomBytes(ABuf: Pointer; ACount: Int): Boolean; virtual; abstract;
    function GetEnvVar(const AName: string): string; virtual; abstract;
    procedure Sleep(AMilliseconds: Int32); virtual; abstract;
    procedure Halt(AExitCode: Int32); virtual; abstract;

    { Process }
    function Exec(const ACmd: string): Int32; virtual; abstract;
    function ParamCount: Int32; virtual; abstract;
    function ParamStr(AIndex: Int32): string; virtual; abstract;

    { Console I/O — used by compiler-emitted WriteLn/Write }
    procedure SysWriteStr(Fd: Int32; S: Pointer); virtual; abstract;
    procedure SysWriteInt(Fd: Int32; N: Int32); virtual; abstract;
    procedure SysWriteInt64(Fd: Int32; N: Int64); virtual; abstract;
    procedure SysWriteUInt64(Fd: Int32; N: UInt64); virtual; abstract;
    procedure SysWriteDouble(Fd: Int32; V: Float64); virtual; abstract;
    procedure SysWriteSingle(Fd: Int32; V: Float32); virtual; abstract;
    procedure SysWriteBool(Fd: Int32; B: Boolean); virtual; abstract;
    procedure SysWriteNewline(Fd: Int32); virtual; abstract;

    { File-descriptor primitives — used by streams }
    function FdOpenRead(Path: Pointer): Int32; virtual; abstract;
    function FdOpenWrite(Path: Pointer): Int32; virtual; abstract;
    function FdOpenAppend(Path: Pointer): Int32; virtual; abstract;
    function FdRead(Fd: Int32; Buf: Pointer; Count: Int): Int; virtual; abstract;
    function FdWrite(Fd: Int32; Buf: Pointer; Count: Int): Int; virtual; abstract;
    function FdSeek(Fd: Int32; Offset: Int64; Origin: Int32): Int64; virtual; abstract;
    function FdSize(Fd: Int32): Int64; virtual; abstract;
    procedure FdClose(Fd: Int32); virtual; abstract;

    { POSIX-shaped file-system calls, for the stdlib's IO.Files.  Each one
      answers as its libc namesake does -- 0 (or a count) on success, a
      negative result on failure -- and the failure's errno is read with
      OsErrorOf (runtime.errno.*), which on Windows maps the Win32 error to
      the POSIX number. }
    function FsClose(Fd: Int32): Int32; virtual; abstract;
    function FsUnlink(const APath: string): Int32; virtual; abstract;
    function FsRmdir(const APath: string): Int32; virtual; abstract;
    function FsMkdir(const APath: string; AMode: Int32): Int32; virtual; abstract;
    function FsRename(const AOldPath, ANewPath: string): Int32; virtual; abstract;
    function FsChmod(const APath: string; AMode: Int32): Int32; virtual; abstract;
    function FsSymlink(const ATarget, ALinkPath: string): Int32; virtual; abstract;
    function FsReadlink(const APath: string; ABuf: Pointer; ASize: Int64): Int64;
      virtual; abstract;
    { AMode is access's R_OK (4), W_OK (2), X_OK (1) or F_OK (0). }
    function FsAccess(const APath: string; AMode: Int32): Int32; virtual; abstract;
    { Set APath's modification time, leaving its access time alone.  APath
      may be a directory; setting the time needs ownership, not write
      permission. }
    function FsSetModified(const APath: string; ASec, ANSec: Int64): Int32;
      virtual; abstract;
    { Whether the file system marks APath hidden by an attribute (Windows'
      FILE_ATTRIBUTE_HIDDEN); False where hiding is only a name starting
      with '.', which IO.Files checks itself. }
    function FsIsHidden(const APath: string): Boolean; virtual; abstract;
    { Move APath to the system's own trash: 1 moved, 0 it could not be (the
      file stays where it is), -1 the platform has none of its own, and
      IO.Files uses the desktop's trash folder (freedesktop, macOS). }
    function FsMoveToTrash(const APath: string): Int32; virtual; abstract;
    { Whether the descriptor AFd (1 standard output, 2 standard error) is a
      terminal.  On Windows a console also has ANSI escape sequences
      (colours) turned on, so a program may write them to any terminal. }
    function IsTerminal(AFd: Int32): Boolean; virtual; abstract;

    { Positioned and durable file I/O, for the stdlib's IO.Channels.  Each
      answers as FsClose and the rest do: a negative result is a failure
      whose errno OsErrorOf reads (on Windows the result is then -1, as
      OsErrorOf needs).  Descriptors close with FsClose. }
    { Open APath read-write (AWrite) or read-only.  ADisposition 0 opens an
      existing file, 1 creates a new one and fails (EEXIST) if it exists, 2
      opens it or creates it.  A created file gets mode 0666 less the
      umask.  The descriptor is not inherited by child processes. }
    function FsOpen(const APath: string; AWrite: Boolean;
      ADisposition: Int32): Int32; virtual; abstract;
    { pread(2) and pwrite(2): up to ACount bytes at file offset AOffset,
      leaving any file position alone.  A call a signal interrupted is
      retried, so the count may be short only at the end of the file (a
      read) or when the device is full (a write).  0 from a read is the end
      of the file. }
    function FsPread(AFd: Int32; ABuf: Pointer; ACount, AOffset: Int64): Int64;
      virtual; abstract;
    function FsPwrite(AFd: Int32; ABuf: Pointer; ACount, AOffset: Int64): Int64;
      virtual; abstract;
    { The size in bytes of the open file AFd (fstat). }
    function FsFileSize(AFd: Int32): Int64; virtual; abstract;
    { ftruncate(2): make the file ASize bytes long, growing it with zeros
      or cutting it short. }
    function FsTruncate(AFd: Int32; ASize: Int64): Int32; virtual; abstract;
    { Flush the file's data, and unless ADataOnly its metadata, to stable
      storage: F_FULLFSYNC on macOS (fsync when the file system refuses
      it, as plain fsync leaves the data in the drive's cache there),
      fdatasync or fsync elsewhere on POSIX, FlushFileBuffers on Windows. }
    function FsSync(AFd: Int32; ADataOnly: Boolean): Int32; virtual; abstract;
    { A whole-file advisory lock that never waits.  AMode 1 takes a shared
      lock, 2 an exclusive one, 0 releases the lock held.  Taking a lock
      expects the descriptor to hold none (Windows locks stack, flock's
      convert), so IO.Channels releases one before taking the other kind.
      0 when done, 1 when another descriptor holds a conflicting lock
      -- in this process or another --, negative on failure.  flock(2) on
      POSIX, whose lock belongs to the open file and so conflicts between
      two descriptors of one process and goes with the last close (record
      locks would vanish on ANY close of the file by the process);
      LockFileEx on one byte far past any data on Windows, so the lock
      never blocks reading or writing. }
    function FsLock(AFd: Int32; AMode: Int32): Int32; virtual; abstract;
    { Flush the directory APath itself, so a file just created, renamed or
      removed in it stays that way after a crash.  Windows has no such
      flush (NTFS journals its directories) and answers 0. }
    function FsSyncDir(const APath: string): Int32; virtual; abstract;

    { Date/Time }
    function TimeNow: Int64; virtual; abstract;
    function TimeLocalOffsetSecs: Int32; virtual; abstract;
    procedure TimeSplit(Nanos: Int64;
      out Year, Month, Day, Hour, Min, Sec, NSec: Int32); virtual; abstract;
    function TimeJoin(Year, Month, Day,
      Hour, Min, Sec, NSec: Int32): Int64; virtual; abstract;
    function TimeIsLeapYear(Year: Int32): Int32; virtual; abstract;
    function TimeDaysInMonth(Year, Month: Int32): Int32; virtual; abstract;

    { Process management — fork/exec/pipe }
    function ProcessCreate: Pointer; virtual; abstract;
    procedure ProcessSetExe(Proc: Pointer; ExeStr: Pointer); virtual; abstract;
    procedure ProcessAddArg(Proc: Pointer; ArgStr: Pointer); virtual; abstract;
    procedure ProcessExecute(Proc: Pointer); virtual; abstract;
    function ProcessRunning(Proc: Pointer): Int32; virtual; abstract;
    function ProcessReadOutput(Proc: Pointer): Pointer; virtual; abstract;
    procedure ProcessWaitOnExit(Proc: Pointer); virtual; abstract;
    function ProcessExitCode(Proc: Pointer): Int32; virtual; abstract;
    procedure ProcessFree(Proc: Pointer); virtual; abstract;

    { Child processes with their own stdin, stdout and stderr pipes, for the
      stdlib's IO.Process.  AArgs holds the arguments after the program
      name, each one ended by #0.  AEnv, used only when AUseEnv <> 0, is the
      child's whole environment as NAME=VALUE entries, each ended by #0, and
      a program named without a directory is then looked up on that
      environment's PATH.  ACwd '' keeps the current directory.  On success
      ProcSpawn returns 0, puts the parent's ends of the pipes in the three
      Int32s at AFds (stdin to write, then stdout and stderr to read) and the
      child in the Int64 at AChild.  Otherwise it returns the POSIX errno of
      the failure -- ENOENT for a missing program or working directory --
      and leaves nothing open. }
    function ProcSpawn(const AExe, AArgs, AEnv, ACwd: string; AUseEnv: Int32;
      AFds, AChild: Pointer): Int32; virtual; abstract;
    { 1 once AChild has ended, with its exit code in the Int32 at AExitCode
      (128 + the signal for a child a signal ended, as a shell reports it);
      0 while it runs, which only ABlock = 0 can return; -1 on failure. }
    function ProcWait(AChild: Int64; ABlock: Int32; AExitCode: Pointer): Int32;
      virtual; abstract;
    { Ask AChild to end (SIGTERM), or with AForce <> 0 end it at once
      (SIGKILL).  A Windows child ended this way exits with 143 or 137, the
      codes a POSIX one reports.  0, or -1 on failure. }
    function ProcSignal(AChild: Int64; AForce: Int32): Int32; virtual; abstract;
    function ProcPid(AChild: Int64): Int32; virtual; abstract;
    { Let go of AChild once it is no longer needed (its handle, on Windows);
      a child still running is left running. }
    procedure ProcRelease(AChild: Int64); virtual; abstract;
    { Wait up to ATimeoutMs (-1: no limit) until one of the ACount pipe
      descriptors in the Int32 array at AFds can be read without blocking --
      data, or the end of the data.  The Int32 array at AReady gets 1 for
      each such descriptor and 0 for the others.  Returns how many are
      ready, 0 when the time ran out, or -1 on failure (an interrupted wait
      included: the caller waits again). }
    function ProcPollRead(AFds: Pointer; ACount, ATimeoutMs: Int32;
      AReady: Pointer): Int32; virtual; abstract;
  end;

  { Per-target struct layouts and OS constant values.
    (docs/native-target-architecture.adoc)

    Two things diverge across POSIX targets and both live here so the platform
    methods stay layout-agnostic:

    * OS integer constants — the open()/lseek() flag bits, clock id, and
      waitpid option whose numeric values differ between Linux and FreeBSD.

    * struct stat — its field OFFSETS differ (FreeBSD's stat is a different
      shape and size than Linux's).  Rather than a shared TStatBuf record that
      bakes in one layout, the buffer is an opaque byte block sized by
      StatBufSize, and the three fields the RTL reads are pulled out by
      StatSize / StatMtime / StatMode at the target's offsets.

    struct tm is intentionally NOT abstracted: the fields the RTL uses
    (tm_year/mon/mday/hour/min/sec/gmtoff) share an identical layout on Linux
    and FreeBSD amd64, so TRtlPlatformPosix keeps a shared TTm record.

    The concrete layout is selected at startup alongside GRtlPlatform; nothing
    here uses conditional compilation. }
  TPlatformLayout = class
  public
    { ---- open() / file flags ---- }
    function O_RDONLY: Int32; virtual; abstract;
    function O_WRONLY: Int32; virtual; abstract;
    function O_RDWR:   Int32; virtual; abstract;
    function O_CREAT:  Int32; virtual; abstract;
    function O_TRUNC:  Int32; virtual; abstract;
    function O_APPEND: Int32; virtual; abstract;

    { ---- stat mode bits ---- }
    function S_IFMT:  Int32; virtual; abstract;
    function S_IFDIR: Int32; virtual; abstract;
    function S_IFREG: Int32; virtual; abstract;
    function S_IFLNK: Int32; virtual; abstract;

    { ---- lseek whence ---- }
    function SEEK_SET: Int32; virtual; abstract;
    function SEEK_CUR: Int32; virtual; abstract;
    function SEEK_END: Int32; virtual; abstract;

    { ---- clock_gettime / waitpid ---- }
    function CLOCK_REALTIME: Int32; virtual; abstract;
    function WNOHANG:        Int32; virtual; abstract;

    { ---- sysconf(3) names ---- }
    { The online-processor count.  Linux numbers it 84, FreeBSD and Darwin 58 —
      and neither rejects the other's number: FreeBSD's 84 is
      _SC_THREAD_CPUTIME, which answers 200112 (the POSIX option version).  So
      passing the wrong name yields a plausible-looking Int64 rather than -1,
      and GetCPUCount silently reports 200112 CPUs to whoever sizes a thread
      pool from it. }
    function SC_NPROCESSORS_ONLN: Int32; virtual; abstract;

    { ---- struct stat: opaque buffer sized for the target, fields pulled at
      the target's offsets ---- }
    function StatBufSize: Int32; virtual; abstract;
    function StatSize(Buf: Pointer):  Int64; virtual; abstract;
    function StatMtime(Buf: Pointer): Int64; virtual; abstract;
    function StatMode(Buf: Pointer):  Int32; virtual; abstract;

    { ---- struct dirent: variable-length records packed back-to-back in the
      getdents64 buffer.  Ent points at one record; the walker advances by
      DirentRecLen and stops when it has consumed the byte count the syscall
      returned.  Linux's linux_dirent64 and FreeBSD's dirent put d_reclen and
      the NUL-terminated d_name at different offsets, which is exactly the
      kind of per-OS layout this port exists to absorb. ---- }
    { Byte length of the whole record — the stride to the next entry.  A zero
      or negative value means a malformed record; callers must stop rather
      than loop forever. }
    function DirentRecLen(Ent: Pointer): Int32; virtual; abstract;
    { Pointer to the entry's NUL-terminated name. }
    function DirentName(Ent: Pointer): Pointer; virtual; abstract;
  end;

var
  GRtlPlatform: TRtlPlatform;
  GPlatformLayout: TPlatformLayout;

implementation

end.
