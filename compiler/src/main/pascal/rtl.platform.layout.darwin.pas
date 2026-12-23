{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit rtl.platform.layout.darwin;

// Darwin (macOS) arm64 struct layouts and OS constants — the concrete
// TPlatformLayout adapter for the macos-arm64 target.  Sibling of
// rtl.platform.layout.linux / .freebsd; the shared POSIX method bodies live
// in rtl.platform.posix, and only the struct stat layout plus a handful of
// constant values diverge per target.
//
// struct stat on Darwin arm64 is the 64-bit-inode layout (the ONLY layout on
// arm64 — the $INODE64 split was an x86_64 transition artefact): st_mode is a
// 16-bit mode_t at byte 4 (nlink_t occupies bytes 6-7, so a 32-bit read
// would fold nlink into the mode — StatMode reads exactly 16 bits),
// st_mtimespec.tv_sec at byte 48, st_size at byte 96, sizeof = 144.
// Confirmed against the SDK headers (offsetof / sizeof, macOS 27 arm64,
// 2026-10-22); cp.test.platformlayout.darwin pins them and
// TE2ESysUtilsTests.TestRun_StatKnownFile_SizeMtimeMode checks them against
// a kernel-filled struct.
//
// The O_* creation flags share FreeBSD's values (both BSD-derived); the
// CLOCK_* ids and the socket-layer constants have Darwin-specific values.
// Darwin has NO MSG_NOSIGNAL (SIGPIPE suppression is the SO_NOSIGPIPE socket
// option, which _SoNoSigPipe names) and no SOCK_NONBLOCK/accept4 — both
// report 0 so callers fall back to their portable paths (SO_NOSIGPIPE on each
// new socket; fcntl O_NONBLOCK after accept).

interface

uses
  rtl.platform;

type
  TPlatformLayoutDarwinArm64 = class(TPlatformLayout)
  public
    function O_RDONLY: Int32; override;
    function O_WRONLY: Int32; override;
    function O_RDWR:   Int32; override;
    function O_CREAT:  Int32; override;
    function O_TRUNC:  Int32; override;
    function O_APPEND: Int32; override;

    function S_IFMT:  Int32; override;
    function S_IFDIR: Int32; override;
    function S_IFREG: Int32; override;
    function S_IFLNK: Int32; override;

    function SEEK_SET: Int32; override;
    function SEEK_CUR: Int32; override;
    function SEEK_END: Int32; override;

    function CLOCK_REALTIME: Int32; override;
    function WNOHANG:        Int32; override;

    function SC_NPROCESSORS_ONLN: Int32; override;

    function StatBufSize: Int32; override;
    function StatSize(Buf: Pointer):  Int64; override;
    function StatMtime(Buf: Pointer): Int64; override;
    function StatMode(Buf: Pointer):  Int32; override;

    function DirentRecLen(Ent: Pointer): Int32; override;
    function DirentName(Ent: Pointer): Pointer; override;
  end;

{$IFDEF DARWIN}
{ Flat function for runtime.mem: Darwin MAP_ANON = $1000 (same as FreeBSD).
  Target-guarded like every flat function here — see the rationale in
  rtl.platform.layout.linux: a host test build linking this unit for its
  class API must not define colliding flat symbols. }
function _MapAnonFlag: Int32;

{ Flat park/wake primitives for the fiber scheduler: futex semantics (block
  while the 32-bit word at AAddr equals AExpected, for at most the RELATIVE
  timeout ATs; wake up to ACount waiters on AAddr).  Darwin's kernel wait
  primitive (__ulock_wait/__ulock_wake) is PRIVATE API — rejected for the
  same reason raw syscalls are (unstable ABI) — and os_sync_wait_on_address
  needs macOS 14.4.  So the waiter is built from public libSystem pthread
  objects: 64 hashed buckets, each a mutex + condition variable.  _ParkWait
  re-checks the word UNDER the bucket lock before waiting, and _ParkWake
  broadcasts under the same lock, so a wake that lands between the check and
  the wait cannot be lost.  A broadcast may wake waiters on other words that
  share the bucket; park protocols already tolerate spurious wakeups and
  re-check their word. }
procedure _ParkWait(AAddr: Pointer; AExpected: Int32; ATs: Pointer);
procedure _ParkWake(AAddr: Pointer; ACount: Int32);

{ The target's CLOCK_MONOTONIC clockid for clock_gettime: Darwin 6.
  (Linux is 1, FreeBSD 4; Darwin's 4 is CLOCK_MONOTONIC_RAW.) }
function _ClockMonotonicId: Int32;

{ The running thread's stack bounds as the OS records them, and setting
  them, for a fibre switch (async.fibers.context).  Only Windows keeps them
  (its thread environment block); here they are nil and setting them does
  nothing. }
procedure _FiberStackBounds(out ABase, ALimit: Pointer);
procedure _FiberSetStackBounds(ABase, ALimit: Pointer);

{ Socket-layer OS constants (Net.Sockets / async.io).  Darwin values from
  sys/socket.h / sys/fcntl.h.  _MsgNoSignal and _SockNonBlock are 0 —
  Darwin has neither flag; callers detect 0 and use their portable
  fallbacks.  SIGPIPE is suppressed per socket instead: Net.Sockets sets
  _SoNoSigPipe on every socket it creates (the other targets report 0
  there, because MSG_NOSIGNAL already covers each send). }
function _SolSocket: Int32;      { SOL_SOCKET   = $FFFF }
function _SoReuseAddr: Int32;    { SO_REUSEADDR = $0004 }
function _SoReusePort: Int32;    { SO_REUSEPORT = $0200 }
function _SoError: Int32;        { SO_ERROR     = $1007 }
function _MsgNoSignal: Int32;    { no MSG_NOSIGNAL on Darwin — 0 }
function _ONonBlock: Int32;      { O_NONBLOCK   = $0004 }
function _SockNonBlock: Int32;   { no SOCK_NONBLOCK/accept4 on Darwin — 0 }
function _SoNoSigPipe: Int32;    { SO_NOSIGPIPE = $1022 }

{ struct addrinfo (getaddrinfo, netdb.h). The four leading Int32 fields and
  the ai_next pointer sit at the same offsets everywhere; the two middle
  pointers swap places: the BSDs order it ai_addrlen, ai_canonname, ai_addr.
  _AddrInfoAddrOffset is the byte offset of ai_addr; _AiAddrConfig is the
  AI_ADDRCONFIG hint flag. }
function _AddrInfoAddrOffset: Int32;   { 32 }
function _AiAddrConfig: Int32;         { AI_ADDRCONFIG = $0400 }

{ The nanosecond half of st_mtim (the timespec's tv_nsec, the Int64 after
  the seconds StatMtime reads) from a filled struct stat buffer. }
function _StatMtimeNsec(Buf: Pointer): Int64;

{ UTIME_OMIT: the tv_nsec value that tells futimens to leave that time as it
  is (-2 on Darwin). }
function _UtimeOmit: Int64;

{ For IO.Channels' open and sync (rtl.platform.posix FsOpen, FsSync): the
  open(2) flags O_EXCL and O_CLOEXEC, and the fcntl command F_FULLFSYNC, or 0
  where the target has none.  Darwin O_EXCL = $0800, O_CLOEXEC = $01000000, F_FULLFSYNC = 51. }
function _OExcl: Int32;
function _OCloExec: Int32;
function _FFullFsync: Int32;

{ Fill a 16-byte struct sockaddr_in at P for AF_INET.  APortN/AAddrN are
  ALREADY in network byte order.  Darwin layout matches FreeBSD: sin_len
  (u8, = 16), sin_family (u8, = AF_INET), sin_port (u16), sin_addr (u32),
  sin_zero[8]. }
procedure _SockAddrIn4Fill(P: Pointer; APortN: UInt16; AAddrN: UInt32);

{ kqueue, for IO.Watch (rtl.platform.watch.kqueue): the size of struct
  kevent (Darwin's 64-bit one ends at udata), and the open(2) flags of a
  descriptor that only watches a path: O_EVTONLY ($8000), which does not
  hold the volume busy, and O_CLOEXEC ($01000000). }
function _KeventSize: Int32;
function _WatchOpenFlags: Int32;

{ Flat function for runtime.mem: register Fn(Arg) to run when the CALLING
  thread exits, while its threadvars are still readable.  dyld's _tlv_atexit:
  a pthread key destructor is NOT equivalent -- dyld frees the thread's TLV
  block from its own key first, so a key destructor reads fresh storage. }
function _BlaiseThreadAtExit(Fn, Arg: Pointer): Int32;

{ Flat function for runtime.thread's ThreadStackRemaining: the calling
  thread's own stack, from its lowest usable address (above the guard page)
  to its end.  False when the system does not tell. }
function _ThreadStackBounds(out ALow, AHigh: Pointer): Boolean;
{$ENDIF}

implementation

const
  { Darwin arm64 struct stat field offsets (bytes) — 64-bit-inode layout. }
  STAT_OFF_MODE  = 4;    { st_mode  (mode_t, u16; nlink_t at 6) }
  STAT_OFF_MTIME = 48;   { st_mtimespec.tv_sec (Int64) }
  STAT_OFF_SIZE  = 96;   { st_size  (off_t, Int64) }
  STAT_SIZE      = 144;  { sizeof(struct stat) }

  { Darwin struct dirent (64-bit-inode layout, as returned by getdirentries64):
      d_ino (8) d_seekoff (8) d_reclen (u16 @16) d_namlen (u16 @18)
      d_type (u8 @20) d_name (@21).
    Note d_namlen precedes d_type here, unlike Linux and FreeBSD. }
  DIRENT_OFF_RECLEN = 16;
  DIRENT_OFF_NAME   = 21;

function TPlatformLayoutDarwinArm64.O_RDONLY: Int32; begin Result := 0;     end;
function TPlatformLayoutDarwinArm64.O_WRONLY: Int32; begin Result := 1;     end;
function TPlatformLayoutDarwinArm64.O_RDWR:   Int32; begin Result := 2;     end;
function TPlatformLayoutDarwinArm64.O_CREAT:  Int32; begin Result := $0200; end;
function TPlatformLayoutDarwinArm64.O_TRUNC:  Int32; begin Result := $0400; end;
function TPlatformLayoutDarwinArm64.O_APPEND: Int32; begin Result := $0008; end;

function TPlatformLayoutDarwinArm64.S_IFMT:  Int32; begin Result := $F000; end;
function TPlatformLayoutDarwinArm64.S_IFDIR: Int32; begin Result := $4000; end;
function TPlatformLayoutDarwinArm64.S_IFREG: Int32; begin Result := $8000; end;
function TPlatformLayoutDarwinArm64.S_IFLNK: Int32; begin Result := $A000; end;

function TPlatformLayoutDarwinArm64.SEEK_SET: Int32; begin Result := 0; end;
function TPlatformLayoutDarwinArm64.SEEK_CUR: Int32; begin Result := 1; end;
function TPlatformLayoutDarwinArm64.SEEK_END: Int32; begin Result := 2; end;

function TPlatformLayoutDarwinArm64.CLOCK_REALTIME: Int32; begin Result := 0; end;
function TPlatformLayoutDarwinArm64.WNOHANG:        Int32; begin Result := 1; end;

{ Darwin sys/unistd.h — 58, as on FreeBSD, not glibc's 84. }
function TPlatformLayoutDarwinArm64.SC_NPROCESSORS_ONLN: Int32; begin Result := 58; end;

function TPlatformLayoutDarwinArm64.StatBufSize: Int32;
begin
  Result := STAT_SIZE;
end;

function TPlatformLayoutDarwinArm64.StatSize(Buf: Pointer): Int64;
var
  P: ^Int64;
begin
  P := Pointer(PChar(Buf) + STAT_OFF_SIZE);
  Result := P^;
end;

function TPlatformLayoutDarwinArm64.StatMtime(Buf: Pointer): Int64;
var
  P: ^Int64;
begin
  P := Pointer(PChar(Buf) + STAT_OFF_MTIME);
  Result := P^;
end;

function TPlatformLayoutDarwinArm64.StatMode(Buf: Pointer): Int32;
var
  P: ^UInt16;
begin
  { mode_t is 16 bits and nlink_t sits in the adjacent two bytes — a
    32-bit read here would fold the link count into the mode }
  P := Pointer(PChar(Buf) + STAT_OFF_MODE);
  Result := Int32(P^);
end;

function TPlatformLayoutDarwinArm64.DirentRecLen(Ent: Pointer): Int32;
var
  P: ^UInt16;
begin
  P := Pointer(PChar(Ent) + DIRENT_OFF_RECLEN);
  Result := P^;
end;

function TPlatformLayoutDarwinArm64.DirentName(Ent: Pointer): Pointer;
begin
  Result := Pointer(PChar(Ent) + DIRENT_OFF_NAME);
end;

{ Assign GPlatformLayout to the Darwin layout, once.  Called from this
  unit's initialization (for a Darwin --target) and from the weak
  _BlaisePlatformInit trampoline. }
procedure AssignLayoutDarwin;
begin
  if GPlatformLayout = nil then
    GPlatformLayout := TPlatformLayoutDarwinArm64.Create();
end;

{$IFDEF DARWIN}
{ Weak bootstrap-fallback trampoline — see the twin in
  rtl.platform.layout.linux for the full rationale.  Target-guarded like
  the flat functions above.

  BOTH symbols are spelled with their Darwin prefix by hand: an asm block is
  emitted VERBATIM, so the backend's underscore rule (DarwinSym) cannot reach
  inside it.  Every name gets exactly one '_' on Darwin, so the Pascal routine
  AssignLayoutDarwin is _AssignLayoutDarwin, and this routine — whose Pascal
  identifier already starts with an underscore — is __BlaisePlatformInit.  Its
  own .weak must therefore name the DOUBLE-underscored label, or the weak
  binding applies to a symbol nothing defines and the strong RTL copy no longer
  collapses at link.  Hard-coding is safe because the block is already guarded
  by the DARWIN conditional; the linux/freebsd twins keep the bare spellings. }
procedure _BlaisePlatformInit; assembler; nostackframe;
asm
    .weak __BlaisePlatformInit
    b _AssignLayoutDarwin
end;

function _MapAnonFlag: Int32;
begin
  Result := $1000;
end;

function darwin_mutex_init(M: Pointer; Attr: Pointer): Int32;
  external name 'pthread_mutex_init';
function darwin_mutex_lock(M: Pointer): Int32;
  external name 'pthread_mutex_lock';
function darwin_mutex_unlock(M: Pointer): Int32;
  external name 'pthread_mutex_unlock';
function darwin_cond_init(C: Pointer; Attr: Pointer): Int32;
  external name 'pthread_cond_init';
function darwin_cond_wait(C: Pointer; M: Pointer): Int32;
  external name 'pthread_cond_wait';
function darwin_cond_timedwait_rel(C: Pointer; M: Pointer;
  RelTs: Pointer): Int32;
  external name 'pthread_cond_timedwait_relative_np';
function darwin_cond_broadcast(C: Pointer): Int32;
  external name 'pthread_cond_broadcast';

const
  PARK_BUCKETS = 64;
  { one wait bucket: Darwin's pthread_mutex_t (64 bytes) followed by its
    pthread_cond_t (48), padded to 128 }
  PARK_MUTEX_OFF = 0;
  PARK_COND_OFF = 64;
  PARK_BUCKET_SIZE = 128;

var
  GParkBuckets: array[0..PARK_BUCKETS * PARK_BUCKET_SIZE - 1] of Byte;

{ the bucket's base address -- plain arithmetic on the byte block, so the
  RTL stays buildable by the release bootstrap compiler }
function ParkBucketBase(AIndex: Int): Pointer;
begin
  Result := Pointer(Int64(@GParkBuckets) + Int64(AIndex) * PARK_BUCKET_SIZE);
end;

procedure InitParkBuckets;
var
  I: Int;
  P: Pointer;
begin
  for I := 0 to PARK_BUCKETS - 1 do
  begin
    P := ParkBucketBase(I);
    darwin_mutex_init(Pointer(Int64(P) + PARK_MUTEX_OFF), nil);
    darwin_cond_init(Pointer(Int64(P) + PARK_COND_OFF), nil);
  end;
end;

function ParkBucketOf(AAddr: Pointer): Int;
begin
  { words are at least 4-aligned and usually live in distinct records, so
    drop the low bits before folding }
  Result := Int32((Int64(AAddr) shr 4) and (PARK_BUCKETS - 1));
end;

procedure _ParkWait(AAddr: Pointer; AExpected: Int32; ATs: Pointer);
var
  P, M, C: Pointer;
  W: ^Int32;
begin
  P := ParkBucketBase(ParkBucketOf(AAddr));
  M := Pointer(Int64(P) + PARK_MUTEX_OFF);
  C := Pointer(Int64(P) + PARK_COND_OFF);
  W := AAddr;
  darwin_mutex_lock(M);
  if W^ = AExpected then
  begin
    if ATs = nil then
      darwin_cond_wait(C, M)
    else
      darwin_cond_timedwait_rel(C, M, ATs);
  end;
  darwin_mutex_unlock(M);
end;

procedure _ParkWake(AAddr: Pointer; ACount: Int32);
var
  P, M: Pointer;
begin
  { ACount is advisory: a broadcast wakes every waiter in the bucket, and
    each re-checks its own word }
  P := ParkBucketBase(ParkBucketOf(AAddr));
  M := Pointer(Int64(P) + PARK_MUTEX_OFF);
  darwin_mutex_lock(M);
  darwin_cond_broadcast(Pointer(Int64(P) + PARK_COND_OFF));
  darwin_mutex_unlock(M);
end;

function _ClockMonotonicId: Int32;
begin
  Result := 6;
end;

procedure _FiberStackBounds(out ABase, ALimit: Pointer);
begin
  ABase := nil;
  ALimit := nil;
end;

procedure _FiberSetStackBounds(ABase, ALimit: Pointer);
begin
end;

function _SolSocket: Int32;    begin Result := $FFFF; end;
function _SoReuseAddr: Int32;  begin Result := $0004; end;
function _SoReusePort: Int32;  begin Result := $0200; end;
function _SoError: Int32;      begin Result := $1007; end;
function _MsgNoSignal: Int32;  begin Result := 0;     end;
function _ONonBlock: Int32;    begin Result := $0004; end;
function _SockNonBlock: Int32; begin Result := 0;     end;
function _SoNoSigPipe: Int32;  begin Result := $1022; end;
function _AddrInfoAddrOffset: Int32; begin Result := 32; end;
function _AiAddrConfig: Int32;       begin Result := $0400; end;

function _StatMtimeNsec(Buf: Pointer): Int64;
var
  P: ^Int64;
begin
  P := Pointer(PChar(Buf) + STAT_OFF_MTIME + 8);
  Result := P^;
end;

function _UtimeOmit: Int64;
begin
  Result := -2;
end;

function _OExcl: Int32;
begin
  Result := $0800;
end;

function _OCloExec: Int32;
begin
  Result := $01000000;
end;

function _FFullFsync: Int32;
begin
  Result := 51;
end;

procedure _SockAddrIn4Fill(P: Pointer; APortN: UInt16; AAddrN: UInt32);
var
  PB: ^Byte;
  PW: ^UInt16;
  PD: ^UInt32;
  I: Int;
begin
  PB := P;
  PB^ := 16;                               { sin_len = sizeof(sockaddr_in) }
  PB := Pointer(PChar(P) + 1);
  PB^ := 2;                                { sin_family = AF_INET }
  PW := Pointer(PChar(P) + 2);
  PW^ := APortN;                           { sin_port (network order) }
  PD := Pointer(PChar(P) + 4);
  PD^ := AAddrN;                           { sin_addr (network order) }
  for I := 8 to 15 do
  begin
    PB := Pointer(PChar(P) + I);
    PB^ := 0;                              { sin_zero }
  end;
end;

function _KeventSize: Int32;
begin
  Result := 32;
end;

function _WatchOpenFlags: Int32;
begin
  Result := $01008000;
end;

procedure darwin_tlv_atexit(Fn, Arg: Pointer); external name '_tlv_atexit';

function _BlaiseThreadAtExit(Fn, Arg: Pointer): Int32;
begin
  darwin_tlv_atexit(Fn, Arg);
  Result := 0;
end;

function darwin_pthread_self: Int64;
  external name 'pthread_self';
{ The END of the stack (its highest address), and its size without the
  guard page; for the main thread the size is RLIMIT_STACK's. }
function darwin_get_stackaddr(Thread: Int64): Int64;
  external name 'pthread_get_stackaddr_np';
function darwin_get_stacksize(Thread: Int64): Int64;
  external name 'pthread_get_stacksize_np';

function _ThreadStackBounds(out ALow, AHigh: Pointer): Boolean;
var
  Me, Top, Size: Int64;
begin
  Me := darwin_pthread_self();
  Top := darwin_get_stackaddr(Me);
  Size := darwin_get_stacksize(Me);
  AHigh := Pointer(Top);
  ALow := Pointer(Top - Size);
  Result := (Size > 0) and (Size < Top);
end;
{$ENDIF}

initialization
{ Target-guarded: on a host (Linux) build this unit is linked only for its
  class API, and an unguarded assign here would claim GPlatformLayout ahead
  of the host layout — see the incident note in rtl.platform.layout.freebsd. }
{$IFDEF DARWIN}
  AssignLayoutDarwin();
  InitParkBuckets();
{$ENDIF}

end.
