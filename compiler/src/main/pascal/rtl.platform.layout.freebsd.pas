{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit rtl.platform.layout.freebsd;

// FreeBSD x86_64 struct layouts and OS constants — the concrete TPlatformLayout
// adapter for FreeBSD (docs/native-target-architecture.adoc, Step 0b;
// docs/freebsd-x86_64-backend-design.adoc, Step 2).
//
// This is the FreeBSD sibling of rtl.platform.layout.linux.  The POSIX method
// bodies in rtl.platform.posix are shared between Linux and FreeBSD; the only
// per-target divergence is the struct stat layout and a handful of OS constant
// values, both of which live here.  The class API uses no conditional
// compilation: the FreeBSD RTL archive composes this unit in place of the
// Linux one.  Link-level FLAT functions (same global symbol name in every
// layout unit, imported elsewhere via `external name`) are the one exception —
// they are guarded by the target define so a host build that imports this unit
// for its class API (cp.test.platformlayout.freebsd) emits no colliding
// symbols.
//
// Layout pinned to FreeBSD 14.x amd64 (sys/sys/stat.h).  It is identical on
// FreeBSD 13.x: the ino_t/dev_t widening that changed struct stat landed in
// FreeBSD 12 and has been stable since, so 13.x and 14.x share these offsets.
//
// struct stat offsets (FreeBSD amd64): st_mode at byte 24, st_size at byte 112,
// st_mtim.tv_sec at byte 64.  The buffer is sized at 224 bytes
// (sizeof(struct stat)).  These differ from Linux (48/88/144) — reusing the
// Linux offsets here would read garbage file sizes and dates, the single most
// error-prone item in the FreeBSD port.
//
// The O_CREAT / O_TRUNC / O_APPEND flag bits also differ from Linux; the rest
// (S_*, SEEK_*, CLOCK_REALTIME, WNOHANG) happen to share Linux's values.

interface

uses
  rtl.platform;

type
  TPlatformLayoutFreeBSDX86_64 = class(TPlatformLayout)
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

{ Flat function for runtime.mem (imported there via `external name`): returns
  the target's MAP_ANONYMOUS value.  Called before GPlatformLayout is
  initialised, so it cannot be a layout method.  FreeBSD MAP_ANON = $1000.
  Guarded by the target define — see the twin in rtl.platform.layout.linux for
  the full rationale: a host (Linux) test build links this unit for its class
  API (cp.test.platformlayout.freebsd), and an unguarded flat function here
  would collide with — and win over — the archived Linux copy, handing the
  Linux allocator FreeBSD's MAP_ANON. }
{$IFDEF FREEBSD}
function _MapAnonFlag: Int32;

{ Flat park/wake primitives for the fiber scheduler (async.fibers).  The
  FreeBSD futex analogue is _umtx_op(2); issued as a raw syscall so the same
  unit serves both the libc and --static profiles.  _ParkWait blocks while
  the 32-bit word at AAddr equals AExpected, bounded by the RELATIVE timeout
  in ATs (a plain struct timespec — never nil; callers always bound the
  wait).  _ParkWake wakes up to ACount waiters on AAddr. }
procedure _ParkWait(AAddr: Pointer; AExpected: Int32; ATs: Pointer);
procedure _ParkWake(AAddr: Pointer; ACount: Int32);

{ The target's CLOCK_MONOTONIC clockid for clock_gettime: FreeBSD 4.
  (Linux is 1; FreeBSD's 1 is CLOCK_VIRTUAL — using it would give process
  CPU time, silently breaking the fiber timer heap.) }
function _ClockMonotonicId: Int32;

{ The running thread's stack bounds as the OS records them, and setting
  them, for a fibre switch (async.fibers.context).  Only Windows keeps them
  (its thread environment block); here they are nil and setting them does
  nothing. }
procedure _FiberStackBounds(out ABase, ALimit: Pointer);
procedure _FiberSetStackBounds(ABase, ALimit: Pointer);

{ Socket-layer OS constants (Net.Sockets / async.io) — the per-platform layer
  the Net.Sockets PORTING BOUNDARY note calls for.  FreeBSD values from
  sys/socket.h / sys/fcntl.h. }
function _SolSocket: Int32;      { SOL_SOCKET   = $FFFF }
function _SoReuseAddr: Int32;    { SO_REUSEADDR = $0004 }
function _SoReusePort: Int32;    { SO_REUSEPORT = $0200 }
function _SoError: Int32;        { SO_ERROR     = $1007 }
function _MsgNoSignal: Int32;    { MSG_NOSIGNAL = $20000 }
function _ONonBlock: Int32;      { O_NONBLOCK   = $0004 }
function _SockNonBlock: Int32;   { SOCK_NONBLOCK = $20000000 (accept4) }
function _SoNoSigPipe: Int32;    { unused — MSG_NOSIGNAL covers it — 0 }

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
  is (-2 on FreeBSD). }
function _UtimeOmit: Int64;

{ For IO.Channels' open and sync (rtl.platform.posix FsOpen, FsSync): the
  open(2) flags O_EXCL and O_CLOEXEC, and the fcntl command F_FULLFSYNC, or 0
  where the target has none.  FreeBSD O_EXCL = $0800, O_CLOEXEC = $00100000; no F_FULLFSYNC (0). }
function _OExcl: Int32;
function _OCloExec: Int32;
function _FFullFsync: Int32;

{ Fill a 16-byte struct sockaddr_in at P for AF_INET.  APortN/AAddrN are
  ALREADY in network byte order.  FreeBSD layout: sin_len (u8, = 16),
  sin_family (u8, = AF_INET), sin_port (u16), sin_addr (u32), sin_zero[8].
  (Linux has no sin_len; its sin_family is a u16 — hence the seam.) }
procedure _SockAddrIn4Fill(P: Pointer; APortN: UInt16; AAddrN: UInt32);

{ kqueue, for IO.Watch (rtl.platform.watch.kqueue): the size of struct
  kevent (FreeBSD 12's carries ext[4] after udata), and the open(2) flags
  of a descriptor that only watches a path: O_RDONLY (0) and O_CLOEXEC
  ($00100000). }
function _KeventSize: Int32;
function _WatchOpenFlags: Int32;

{ Flat function for runtime.mem: register Fn(Arg) to run when the CALLING
  thread exits, while its threadvars are still readable.  FreeBSD libc's
  __cxa_thread_atexit_impl under a libc link; the --static build supplies
  its own (runtime.thread.static.freebsd), run by the thread trampoline. }
function _BlaiseThreadAtExit(Fn, Arg: Pointer): Int32;

{ Flat function for runtime.thread's ThreadStackRemaining: the calling
  thread's own stack, from its lowest usable address (above the guard page)
  to its end.  False when the system does not tell. }
function _ThreadStackBounds(out ALow, AHigh: Pointer): Boolean;
{$ENDIF}

implementation

const
  { FreeBSD 14.x amd64 struct stat field offsets (bytes). }
  STAT_OFF_MODE  = 24;   { st_mode  (mode_t, u16) }
  STAT_OFF_MTIME = 64;   { st_mtim.tv_sec (Int64) }
  STAT_OFF_SIZE  = 112;  { st_size  (off_t, Int64) }
  STAT_SIZE      = 224;  { sizeof(struct stat) }

  { FreeBSD 14.x amd64 struct dirent (the ino64 layout that SYS 554 returns):
      d_fileno (8) d_off (8) d_reclen (u16 @16) d_type (u8 @18) d_pad0 (u8)
      d_namlen (u16 @20) d_pad1 (u16) d_name (@24).
    Note this differs from Linux in BOTH fields we read — the name sits at 24
    rather than 19 — which is why these offsets live behind the layout port. }
  DIRENT_OFF_RECLEN = 16;
  DIRENT_OFF_NAME   = 24;

function TPlatformLayoutFreeBSDX86_64.O_RDONLY: Int32; begin Result := 0;      end;
function TPlatformLayoutFreeBSDX86_64.O_WRONLY: Int32; begin Result := 1;      end;
function TPlatformLayoutFreeBSDX86_64.O_RDWR:   Int32; begin Result := 2;      end;
function TPlatformLayoutFreeBSDX86_64.O_CREAT:  Int32; begin Result := $0200;  end;
function TPlatformLayoutFreeBSDX86_64.O_TRUNC:  Int32; begin Result := $0400;  end;
function TPlatformLayoutFreeBSDX86_64.O_APPEND: Int32; begin Result := $0008;  end;

function TPlatformLayoutFreeBSDX86_64.S_IFMT:  Int32; begin Result := $F000; end;
function TPlatformLayoutFreeBSDX86_64.S_IFDIR: Int32; begin Result := $4000; end;
function TPlatformLayoutFreeBSDX86_64.S_IFREG: Int32; begin Result := $8000; end;
function TPlatformLayoutFreeBSDX86_64.S_IFLNK: Int32; begin Result := $A000; end;

function TPlatformLayoutFreeBSDX86_64.SEEK_SET: Int32; begin Result := 0; end;
function TPlatformLayoutFreeBSDX86_64.SEEK_CUR: Int32; begin Result := 1; end;
function TPlatformLayoutFreeBSDX86_64.SEEK_END: Int32; begin Result := 2; end;

function TPlatformLayoutFreeBSDX86_64.CLOCK_REALTIME: Int32; begin Result := 0; end;
function TPlatformLayoutFreeBSDX86_64.WNOHANG:        Int32; begin Result := 1; end;

{ FreeBSD sys/unistd.h.  Not glibc's 84 — that number is _SC_THREAD_CPUTIME
  here and answers 200112 rather than failing, so the mistake reads as a CPU
  count instead of an error. }
function TPlatformLayoutFreeBSDX86_64.SC_NPROCESSORS_ONLN: Int32; begin Result := 58; end;

function TPlatformLayoutFreeBSDX86_64.StatBufSize: Int32;
begin
  Result := STAT_SIZE;
end;

function TPlatformLayoutFreeBSDX86_64.StatSize(Buf: Pointer): Int64;
var
  P: ^Int64;
begin
  P := Pointer(PChar(Buf) + STAT_OFF_SIZE);
  Result := P^;
end;

function TPlatformLayoutFreeBSDX86_64.StatMtime(Buf: Pointer): Int64;
var
  P: ^Int64;
begin
  P := Pointer(PChar(Buf) + STAT_OFF_MTIME);
  Result := P^;
end;

function TPlatformLayoutFreeBSDX86_64.StatMode(Buf: Pointer): Int32;
var
  P: ^Int32;
begin
  P := Pointer(PChar(Buf) + STAT_OFF_MODE);
  Result := P^;
end;

function TPlatformLayoutFreeBSDX86_64.DirentRecLen(Ent: Pointer): Int32;
var
  P: ^UInt16;
begin
  P := Pointer(PChar(Ent) + DIRENT_OFF_RECLEN);
  Result := P^;
end;

function TPlatformLayoutFreeBSDX86_64.DirentName(Ent: Pointer): Pointer;
begin
  Result := Pointer(PChar(Ent) + DIRENT_OFF_NAME);
end;

{ Assign GPlatformLayout to the FreeBSD layout, once.  Called from this unit's
  initialization (rtl.platform.layout.freebsd.0init, which main invokes by-name
  for a FreeBSD --target) and from the weak _BlaisePlatformInit trampoline. }
procedure AssignLayoutFreeBSD;
begin
  if GPlatformLayout = nil then
    GPlatformLayout := TPlatformLayoutFreeBSDX86_64.Create();
end;

{$IFDEF FREEBSD}
{ Weak bootstrap-fallback trampoline — see the twin in rtl.platform.layout.linux
  for the full rationale.  Target-guarded like the flat functions above: on a
  host build that links both layout units, only the host unit may provide the
  trampoline (the nil-guard in AssignLayout is no protection — it just hands
  the layout to whichever init runs FIRST, and unit-init order put this unit
  before the host one, breaking every O_CREAT open in the process). }
procedure _BlaisePlatformInit; assembler; nostackframe;
asm
    .weak _BlaisePlatformInit
    jmp AssignLayoutFreeBSD
end;
{$ENDIF}

{$IFDEF FREEBSD}
function _MapAnonFlag: Int32;
begin
  Result := $1000;
end;

const
  UMTX_OP_WAIT_UINT_PRIVATE = 15;
  UMTX_OP_WAKE_PRIVATE      = 16;

{ _umtx_op(obj, op, val, uaddr, uaddr2) — SYS 454; arg4 (%rcx) -> %r10.
  Same shape as the runtime.syscall.freebsd leaf, duplicated here because
  that unit is only linked under --static and these primitives must exist
  on both profiles. }
function _park_umtx_op(Obj: Pointer; Op, Val: Int32;
  Uaddr, Uaddr2: Pointer): Int32; assembler; nostackframe;
asm
    movq %rcx, %r10
    movq $454, %rax          { SYS__umtx_op }
    syscall
    jae  .Lok_parkumtx
    negq %rax
.Lok_parkumtx:
    ret
end;

procedure _ParkWait(AAddr: Pointer; AExpected: Int32; ATs: Pointer);
begin
  { uaddr = sizeof(struct timespec) selects the plain-timespec RELATIVE
    timeout form of _umtx_op's WAIT (uaddr2 points at the timespec). }
  _park_umtx_op(AAddr, UMTX_OP_WAIT_UINT_PRIVATE, AExpected,
    Pointer(16), ATs);
end;

procedure _ParkWake(AAddr: Pointer; ACount: Int32);
begin
  _park_umtx_op(AAddr, UMTX_OP_WAKE_PRIVATE, ACount, nil, nil);
end;

function _ClockMonotonicId: Int32;
begin
  Result := 4;
end;

procedure _FiberStackBounds(out ABase, ALimit: Pointer);
begin
  ABase := nil;
  ALimit := nil;
end;

procedure _FiberSetStackBounds(ABase, ALimit: Pointer);
begin
end;

function _SolSocket: Int32;    begin Result := $FFFF;     end;
function _SoReuseAddr: Int32;  begin Result := $0004;     end;
function _SoReusePort: Int32;  begin Result := $0200;     end;
function _SoError: Int32;      begin Result := $1007;     end;
function _MsgNoSignal: Int32;  begin Result := $20000;    end;
function _ONonBlock: Int32;    begin Result := $0004;     end;
function _SockNonBlock: Int32; begin Result := $20000000; end;
function _SoNoSigPipe: Int32;  begin Result := 0;         end;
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
  Result := $00100000;
end;

function _FFullFsync: Int32;
begin
  Result := 0;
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
  Result := 64;
end;

function _WatchOpenFlags: Int32;
begin
  Result := $00100000;
end;

function cxa_thread_atexit_impl(Fn, Arg, Dso: Pointer): Int32;
  external name '__cxa_thread_atexit_impl';

function _BlaiseThreadAtExit(Fn, Arg: Pointer): Int32;
begin
  { The third argument names the module the callback lives in (C passes
    &__dso_handle, which has no Blaise equivalent); any address inside it
    serves, so pass the callback's own.  It must not be nil: libc keeps a
    one-entry module cache that starts out nil, so a nil argument skipped the
    lookup and the registration dereferenced a nil link map (every dynamic
    program segfaulted on its first allocation). }
  Result := cxa_thread_atexit_impl(Fn, Arg, Fn);
end;

{ In libc's pthread library; the --static build supplies its own
  (runtime.thread.static.freebsd).  Bound through 'pthread' as runtime.thread
  binds pthread_create, so a libc link names that library. }
function layout_pthread_self: Int64;
  external 'pthread' name 'pthread_self';
function layout_getattr(Thread: Int64; Attr: Pointer): Int32;
  external 'pthread' name 'pthread_attr_get_np';
function layout_attr_getstack(Attr, StackAddr, StackSize: Pointer): Int32;
  external 'pthread' name 'pthread_attr_getstack';
function layout_attr_init(Attr: Pointer): Int32;
  external 'pthread' name 'pthread_attr_init';
function layout_attr_destroy(Attr: Pointer): Int32;
  external 'pthread' name 'pthread_attr_destroy';

function _ThreadStackBounds(out ALow, AHigh: Pointer): Boolean;
var
  Attr: array[0..7] of Int64;     { room for a pthread_attr_t }
  Addr, Size: Int64;
begin
  ALow := nil;
  AHigh := nil;
  if layout_attr_init(@Attr[0]) <> 0 then
    Exit(False);
  Addr := 0;
  Size := 0;
  Result := (layout_getattr(layout_pthread_self(), @Attr[0]) = 0)
    and (layout_attr_getstack(@Attr[0], @Addr, @Size) = 0)
    and (Addr > 0) and (Size > 0);
  layout_attr_destroy(@Attr[0]);
  if not Result then
    Exit;
  ALow := Pointer(Addr);
  AHigh := Pointer(Addr + Size);
end;
{$ENDIF}

initialization
{ Target-guarded: on a host (Linux) build this unit is linked only for its
  class API (cp.test.platformlayout.freebsd), and its unit-init runs BEFORE
  the host layout's — an unguarded assign here would claim GPlatformLayout
  first and hand the host process FreeBSD O_* flag values (observed: every
  harness O_CREAT open failed ENOENT because FreeBSD $0200|$0400 decodes as
  Linux O_TRUNC|O_APPEND). }
{$IFDEF FREEBSD}
  AssignLayoutFreeBSD();
{$ENDIF}

end.
