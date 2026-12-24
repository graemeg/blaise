{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit async.io;

// L3 of the fiber runtime (docs/async-networking-design.adoc, [#fiber-io]):
// "blocking that isn't".  Each primitive tries the non-blocking socket op; on a
// would-block result it registers interest with the reactor (token =
// CurrentFiberTask), parks, and retries when the reactor resumes it — but if NO
// scheduler is running (a plain program) it waits in poll(2) instead, so the
// same source works in both worlds -- and a deadline is honoured in both.  EINTR is retried transparently; a
// real error or EOF returns the RAW SIGNED count (0 = peer closed) so the caller
// can disambiguate — unlike RecvString which collapses EOF and error to ''.
//
// Deadlines (optional per call) arm a helper fiber via the L1 timer heap; when
// it fires it resumes the parked I/O fiber and the call returns ETIMEDOUT
// instead of hanging.  The two may run on different workers at the same time,
// so one atomic step decides which of them ended the wait.  Cancellation
// observed on resume raises EFiberCancelled (the L1 contract).
//
// NATIVE BACKEND ONLY (depends on async.fibers).  OS divergences resolve at
// link time: the reactor via async.fibers' adapter seam (epoll/kqueue), errno
// via runtime.errno.*, and the socket/fcntl constants below via the
// rtl.platform.layout.<os> seam.

interface

uses
  Net.Sockets;

const
  { Negative sentinels the primitives return in addition to the raw kernel
    error (which is also negative in the static profile).  ETIMEDOUT is the
    deadline result; the raw signed count is returned otherwise. }
  IO_ETIMEDOUT = -2;

{ Receive up to ALen bytes from AFd into ABuf.  Returns the byte count (>0),
  0 on peer close (EOF), a negative kernel error, or IO_ETIMEDOUT.  Parks the
  fiber on readability while the socket would block. }
function FiberRecv(AFd: Int; ABuf: Pointer; ALen: Int64): Int64;
function FiberRecvT(AFd: Int; ABuf: Pointer; ALen: Int64; ADeadlineMs: Int64): Int64;

{ Send up to ALen bytes from ABuf to AFd.  Returns the byte count written (>0),
  a negative kernel error, or IO_ETIMEDOUT.  Parks on writability for a short
  write. }
function FiberSend(AFd: Int; ABuf: Pointer; ALen: Int64): Int64;
function FiberSendT(AFd: Int; ABuf: Pointer; ALen: Int64; ADeadlineMs: Int64): Int64;

{ Accept the next connection on a listening socket.  Returns the connected fd
  (>=0, set non-blocking), a negative kernel error, or IO_ETIMEDOUT.  Parks on
  readability. }
function FiberAccept(AListenFd: Int): Int;
function FiberAcceptT(AListenFd: Int; ADeadlineMs: Int64): Int;

{ Connect AFd (must be non-blocking) to AAddr (a struct sockaddr pointer --
  sockaddr_in or sockaddr_in6 -- AAddrLen bytes).  Returns 0 on success, a
  negative kernel error, or IO_ETIMEDOUT.  Waits for writability (parking the
  fiber, or in poll(2) with no scheduler) then checks SO_ERROR. }
function FiberConnect(AFd: Int; AAddr: Pointer; AAddrLen: Int): Int;
function FiberConnectT(AFd: Int; AAddr: Pointer; AAddrLen: Int; ADeadlineMs: Int64): Int;

{ Flip AFd to non-blocking (the fiber I/O primitives require it). }
procedure SetNonBlocking(AFd: Int);

type
  TResolveFunc = function(const AHost: string; APort: UInt16): TResolvedAddrs;

var
  { The lookup ResolveHostFiber runs.  Defaults to Net.Sockets.ResolveHost
    (getaddrinfo).  A replacement must be thread-safe, because under a
    scheduler it runs on a helper thread.  This is the seam for a pure-Pascal
    resolver (the planned Net.Dns) and for tests. }
  GResolveFunc: TResolveFunc;

{ Resolve AHost like Net.Sockets.ResolveHost, without stalling the scheduler.

  Under a fiber scheduler the lookup runs on a short-lived helper thread (one
  per call) while the calling fiber parks, so the worker keeps running every
  other fiber for as long as DNS takes.  With no scheduler it is a plain
  call to GResolveFunc on the calling thread.

  A lookup cannot be interrupted: getaddrinfo has no cancellation.  If the
  fiber is cancelled during one, the call waits (blocking its worker) for
  the lookup to finish before raising, so the helper never outlives its
  request.  Connect timeouts do not cover the lookup itself. }
function ResolveHostFiber(const AHost: string; APort: UInt16): TResolvedAddrs;

implementation

uses
  SysUtils, async.fibers, async.reactor, async.sync, Sync.Atomics;

{ WouldBlock/Interrupted/FdExhausted are the P3 errno abstraction
  (runtime.errno.*), swapped per build profile at link time. }
function WouldBlock(N: Int64): Boolean; external name '_WouldBlock';
function Interrupted(N: Int64): Boolean; external name '_Interrupted';
{ True when the call failed with EMFILE/ENFILE (out of file descriptors).
  Such a call cannot succeed until an fd is freed, so retrying it in a tight
  loop just burns a core — the accept path backs off instead (GH #189). }
function FdExhausted(N: Int64): Boolean; external name '_FdExhausted';
{ True when a non-blocking connect returned "still completing" (EINPROGRESS or
  EINTR) rather than a real failure. }
function ConnectPending(N: Int64): Boolean; external name '_ConnectPending';

const
  { Back-off between accept retries when the process is out of file descriptors.
    Long enough that a spin can't peg a core, short enough that the listener
    resumes accepting promptly once in-flight connections close and free fds. }
  FD_EXHAUSTED_BACKOFF_MS = 10;

{ fcntl is C-VARIADIC: on Apple arm64 a variadic argument travels on the
  stack, so a fixed three-int declaration put the flag in a register fcntl
  never reads -- F_SETFL silently did not set O_NONBLOCK on macOS.  The
  third argument is passed through `varargs`. }
function c_fcntl3(AFd, ACmd: Int32): Int32; cdecl; varargs; external name 'fcntl';
{$IFNDEF DARWIN}
function c_accept4(AFd: Int32; AAddr, AAddrLen: Pointer; AFlags: Int32): Int32;
  external name 'accept4';
{$ELSE}
function c_accept(AFd: Int32; AAddr, AAddrLen: Pointer): Int32;
  external name 'accept';
{$ENDIF}
function c_getsockopt(AFd, ALevel, AOptName: Int32; AOptVal, AOptLen: Pointer): Int32;
  external name 'getsockopt';
function c_getpeername(AFd: Int32; AAddr, AAddrLen: Pointer): Int32;
  external name 'getpeername';

function c_poll(AFds: Pointer; ANFds: Int64; ATimeout: Int32): Int32;
  external name 'poll';

const
  F_GETFL     = 3;
  F_SETFL     = 4;
  POLLOUT     = $0004;

{ OS-divergent socket/fcntl constants from the per-target
  rtl.platform.layout.<os> seam (Linux/FreeBSD values differ for all four). }
function O_NONBLOCK: Int32;    external name '_ONonBlock';
function SOCK_NONBLOCK: Int32; external name '_SockNonBlock';  { accept4 flag }

{$IFDEF DARWIN}
{ macOS has no accept4(2): accept, then make the new connection non-blocking
  -- unconditionally, because that is the only thing this unit ever asks
  accept4 for, and Darwin's SOCK_NONBLOCK seam value is 0 (there is no such
  flag), so AFlags cannot carry the request.  Not atomic the way accept4 is,
  but the fd is not yet visible to any other code.  The connection also gets
  SO_NOSIGPIPE, Darwin's stand-in for the MSG_NOSIGNAL its sends cannot use. }
function c_accept4(AFd: Int32; AAddr, AAddrLen: Pointer; AFlags: Int32): Int32;
begin
  Result := c_accept(AFd, AAddr, AAddrLen);
  if Result >= 0 then
  begin
    c_fcntl3(Result, F_SETFL, c_fcntl3(Result, F_GETFL, 0) or O_NONBLOCK());
    SuppressSigPipe(Result);
  end;
end;
{$ENDIF}
function SOL_SOCKET_: Int32;   external name '_SolSocket';
function SO_ERROR_: Int32;     external name '_SoError';

type
  PInteger = ^Int32;
  PInt32 = ^Int32;
  PInt16 = ^Int16;

procedure SetNonBlocking(AFd: Int);
var
  Fl: Int;
begin
  if AFd < 0 then
    Exit;
  Fl := c_fcntl3(AFd, F_GETFL, 0);
  if Fl < 0 then
    Fl := 0;
  c_fcntl3(AFd, F_SETFL, Fl or O_NONBLOCK());
end;

{ ---------------------------------------------------------------------------
  Deadline helper
  --------------------------------------------------------------------------- }

const
  { TDeadlineCtx.Outcome }
  DL_PENDING = 0;
  DL_IO_DONE = 1;          { the wait ended before its deadline }
  DL_FIRED = 2;            { the deadline passed first }

{ Shared between an I/O fiber and its deadline helper, which may outlive the
  wait: on several workers the helper can still be about to run, or halfway
  through firing, when the I/O fiber has gone on.  So each side holds its own
  reference, and exactly one of them decides the outcome. }
type
  TDeadlineCtx = class
  public
    IoTask: TFiberTask;      { the fiber doing the I/O; resumed on timeout }
    Millis: Int64;
    Outcome: TAtomicInt32;   { DL_*, settled once by a compare-exchange }
    function Settle(AOutcome: Int32): Boolean;
    procedure RunHelper;
  end;

{ Settle the wait as AOutcome; False when the other side was first. }
function TDeadlineCtx.Settle(AOutcome: Int32): Boolean;
var
  Expected: Int32;
begin
  Expected := DL_PENDING;
  Result := Self.Outcome.CompareExchange(Expected, AOutcome);
end;

{ The helper fiber: sleep the deadline, then resume the I/O fiber unless its
  wait has ended.  Cancelled (the wait ended first), it just exits. }
procedure TDeadlineCtx.RunHelper;
begin
  try
    FiberSleep(Self.Millis);
  except
    on E: EFiberCancelled do
      Exit;
  end;
  if Self.Settle(DL_FIRED) then
    FiberResume(Self.IoTask);
end;

{ Spawn ACtx's helper.  The closure holds a reference to ACtx for as long as
  the helper runs; a raw Pointer argument held none, and the helper of a wait
  that ended quickly ran on a freed context (GH #280). }
function SpawnDeadlineHelper(ACtx: TDeadlineCtx): TFiberTask;
var
  Body: TFiberClosure;
begin
  Body := procedure
    begin
      ACtx.RunHelper();
    end;
  Result := SpawnFiber(Body);
end;

{ Park the current fiber waiting for AInterest on AFd, honouring an optional
  deadline.  Returns False if the deadline fired (the caller then returns
  IO_ETIMEDOUT), else True: the fd is probably ready.  A fiber can be resumed
  without cause (see FiberParkCurrent), so the caller must retry its
  operation and wait again when it still would block.  ADeadlineMs <= 0 means
  no deadline.  Assumes CurrentFiberTask <> nil (a scheduler is running).
  However the wait ends, EFiberCancelled included, the fd is unregistered and
  the helper retired. }
function ParkForIo(AFd: Int; AInterest: TIoInterests; ADeadlineMs: Int64): Boolean;
var
  R: TReactor;
  Ctx: TDeadlineCtx;
  Helper: TFiberTask;
  Me: TFiberTask;
begin
  Result := True;
  R := GetReactor();
  Me := CurrentFiberTask();
  Ctx := nil;
  Helper := nil;
  if ADeadlineMs > 0 then
  begin
    Ctx := TDeadlineCtx.Create();
    Ctx.IoTask := Me;
    Ctx.Millis := ADeadlineMs;
    Helper := SpawnDeadlineHelper(Ctx);
  end;
  try
    R.Add(AFd, AInterest, Pointer(Me));
    try
      FiberParkCurrent();        { resumed by reactor readiness or the helper }
    finally
      R.Remove(AFd);
    end;
  finally
    if Ctx <> nil then
    begin
      if Ctx.Settle(DL_IO_DONE) then
        FiberCancel(Helper)
      else
        Result := False;
    end;
  end;
end;

{ Wait for AInterest on AFd, honouring an optional deadline: park the fiber
  under a running scheduler, otherwise block the thread in poll(2).  Returns
  True when the fd is ready, False when the deadline passed.  ADeadlineMs <= 0
  means no deadline.  The fd stays non-blocking either way, so the same socket
  can later be used under a scheduler. }
function WaitForIo(AFd: Int; AInterest: TIoInterests; ADeadlineMs: Int64): Boolean;
begin
  if CurrentFiberTask() <> nil then
    Exit(ParkForIo(AFd, AInterest, ADeadlineMs));
  Result := WaitFd(AFd, ioWrite in AInterest, ADeadlineMs) <> 0;
end;

{ ---------------------------------------------------------------------------
  Primitives
  --------------------------------------------------------------------------- }

function FiberRecvT(AFd: Int; ABuf: Pointer; ALen: Int64; ADeadlineMs: Int64): Int64;
var
  N: Int64;
  RdOnly: TIoInterests;
begin
  RdOnly := [ioRead];
  while True do
  begin
    N := Recv(AFd, ABuf, ALen, 0);
    if N >= 0 then
      Exit(N);                       { data (>0) or peer close (0) }
    if Interrupted(N) then
      Continue;                      { EINTR: retry }
    if WouldBlock(N) then
    begin
      if not WaitForIo(AFd, RdOnly, ADeadlineMs) then
        Exit(IO_ETIMEDOUT);
      Continue;                      { ready: retry the recv }
    end;
    Exit(N);                         { real error }
  end;
end;

function FiberRecv(AFd: Int; ABuf: Pointer; ALen: Int64): Int64;
begin
  Result := FiberRecvT(AFd, ABuf, ALen, 0);
end;

function FiberSendT(AFd: Int; ABuf: Pointer; ALen: Int64; ADeadlineMs: Int64): Int64;
var
  N: Int64;
  WrOnly: TIoInterests;
begin
  WrOnly := [ioWrite];
  while True do
  begin
    N := Send(AFd, ABuf, ALen, MSG_NOSIGNAL());
    if N >= 0 then
      Exit(N);
    if Interrupted(N) then
      Continue;
    if WouldBlock(N) then
    begin
      if not WaitForIo(AFd, WrOnly, ADeadlineMs) then
        Exit(IO_ETIMEDOUT);
      Continue;
    end;
    Exit(N);
  end;
end;

function FiberSend(AFd: Int; ABuf: Pointer; ALen: Int64): Int64;
begin
  Result := FiberSendT(AFd, ABuf, ALen, 0);
end;

function FiberAcceptT(AListenFd: Int; ADeadlineMs: Int64): Int;
var
  Fd: Int;
  RdOnly: TIoInterests;
begin
  RdOnly := [ioRead];
  while True do
  begin
    Fd := c_accept4(AListenFd, nil, nil, SOCK_NONBLOCK());
    if Fd >= 0 then
      Exit(Fd);
    if Interrupted(Int64(Fd)) then
      Continue;
    if WouldBlock(Int64(Fd)) then
    begin
      if not WaitForIo(AListenFd, RdOnly, ADeadlineMs) then
        Exit(IO_ETIMEDOUT);
      Continue;
    end;
    if FdExhausted(Int64(Fd)) then
    begin
      { Out of file descriptors (EMFILE/ENFILE).  The pending SYN keeps the
        listener readable, so retrying immediately spins a core to no end — the
        accept cannot succeed until an in-flight connection closes and frees an
        fd.  Back off by parking on the timer heap so other fibers run and
        release their fds; then retry.  Off-scheduler (no fiber) there is no one
        to yield to, so surface the error to the blocking caller.  (GH #189) }
      if CurrentFiberTask() <> nil then
      begin
        FiberSleep(FD_EXHAUSTED_BACKOFF_MS);
        Continue;
      end;
      Exit(Fd);
    end;
    Exit(Fd);
  end;
end;

function FiberAccept(AListenFd: Int): Int;
begin
  Result := FiberAcceptT(AListenFd, 0);
end;

{ True when AFd is writable (or failed) at this moment. }
function FdWritable(AFd: Int): Boolean;
var
  Pfd: array[0..7] of Byte;      { struct pollfd: fd, events, revents }
begin
  PInt32(@Pfd[0])^ := Int32(AFd);
  PInt16(@Pfd[4])^ := POLLOUT;
  PInt16(@Pfd[6])^ := 0;
  Result := c_poll(@Pfd[0], 1, 0) <> 0;
end;

function FiberConnectT(AFd: Int; AAddr: Pointer; AAddrLen: Int; ADeadlineMs: Int64): Int;
var
  Rc, SoErr, OptLen: Int;
  Deadline, Left: Int64;
  WrOnly: TIoInterests;
  Peer: array[0..127] of Byte;
  PeerLen: Int32;
begin
  Rc := Connect(AFd, AAddr, AAddrLen);
  if Rc = 0 then
    Exit(0);                         { connected immediately (often loopback) }
  { Only a connect that is still completing is worth waiting for.  A real
    failure (ECONNREFUSED, ENETUNREACH, ...) is final: waiting on its socket
    could report it writable with SO_ERROR already cleared, and the dial would
    pass for a success. }
  if not ConnectPending(Int64(Rc)) then
    Exit(Rc);
  { Writable means the handshake finished, one way or the other.  Off a
    scheduler this waits in poll(2) -- before, a plain program gave up here on
    EINPROGRESS (BUG-20261106-http-client-plain-connect). }
  WrOnly := [ioWrite];
  Left := ADeadlineMs;
  Deadline := MonotonicNowNs() + ADeadlineMs * Int64(1000000);
  { There is no operation to retry here, so ask whether the socket really is
    writable: a wait may end without cause, and reading the outcome of a
    connect still in progress took it for a failure. }
  repeat
    if not WaitForIo(AFd, WrOnly, Left) then
      Exit(IO_ETIMEDOUT);
    if ADeadlineMs > 0 then
    begin
      Left := (Deadline - MonotonicNowNs()) div Int64(1000000);
      if Left <= 0 then
        Left := 1;
    end;
  until FdWritable(AFd);
  SoErr := 0;
  OptLen := 4;
  if c_getsockopt(AFd, SOL_SOCKET_(), SO_ERROR_(), @SoErr, @OptLen) <> 0 then
    Exit(-1);
  if SoErr <> 0 then
    Exit(-SoErr);
  { SO_ERROR is 0 for a socket that connected, but also once a failure has
    been collected.  Having a peer address is the proof of a connection. }
  PeerLen := SizeOf(Peer);
  if c_getpeername(AFd, @Peer, @PeerLen) <> 0 then
    Exit(-1);
  Result := 0;
end;

function FiberConnect(AFd: Int; AAddr: Pointer; AAddrLen: Int): Int;
begin
  Result := FiberConnectT(AFd, AAddr, AAddrLen, 0);
end;

{ ---- name resolution off the worker thread ---------------------------------- }

function pthread_create(Thread: Pointer; Attr: Pointer;
  StartRoutine: Pointer; Arg: Pointer): Int32;
  external 'pthread' name 'pthread_create';
function pthread_detach(Thread: Int64): Int32;
  external 'pthread' name 'pthread_detach';
function c_pipe(AFds: Pointer): Int32; external name 'pipe';
function c_write(AFd: Int32; ABuf: Pointer; ALen: Int64): Int64;
  external name 'write';
function c_read(AFd: Int32; ABuf: Pointer; ALen: Int64): Int64;
  external name 'read';

type
  { One lookup in flight.  Shared by the parked fiber and the helper thread;
    ARC keeps it alive until both have let go.  The helper reports completion
    by writing a byte to a pipe the fiber is parked on: the same reactor path
    every other fiber wait uses, so it works under the single-worker
    scheduler (which has no cross-thread wake) as well as the multicore one. }
  TResolveJob = class
  public
    Host: string;
    Port: UInt16;
    Addrs: TResolvedAddrs;
    WriteFd: Int;
    Done: TAtomicInt32;           { set once the helper is finished }
    constructor Create(const AHost: string; APort: UInt16; AWriteFd: Int);
  end;

constructor TResolveJob.Create(const AHost: string; APort: UInt16; AWriteFd: Int);
begin
  Host := AHost;
  Port := APort;
  WriteFd := AWriteFd;
  Done.Store(0);
end;

procedure ResolveThreadEntry(Arg: Pointer);
var
  Job: TResolveJob;
  B: Byte;
begin
  Job := TResolveJob(Arg);
  Job.Addrs := GResolveFunc(Job.Host, Job.Port);
  B := 1;
  c_write(Job.WriteFd, @B, 1);    { wakes the parked fiber; Addrs is final }
  CloseSocket(Job.WriteFd);
  Job.Done.Store(1, moRelease);
end;

function ResolveHostFiber(const AHost: string; APort: UInt16): TResolvedAddrs;
var
  Job: TResolveJob;
  Fds: array[0..1] of Int32;
  Tid: Int64;
  Cancelled: Boolean;
  B: Byte;
begin
  if CurrentFiberTask() = nil then
    Exit(GResolveFunc(AHost, APort));
  if c_pipe(@Fds[0]) <> 0 then
    Exit(GResolveFunc(AHost, APort));      { no pipe: block rather than fail }
  SetNonBlocking(Fds[0]);
  Job := TResolveJob.Create(AHost, APort, Fds[1]);
  Tid := 0;
  if pthread_create(@Tid, nil, Pointer(@ResolveThreadEntry), Pointer(Job)) <> 0 then
  begin
    CloseSocket(Fds[0]);
    CloseSocket(Fds[1]);
    Exit(GResolveFunc(AHost, APort));      { no thread: block rather than fail }
  end;
  pthread_detach(Tid);
  Cancelled := False;
  try
    { until the helper's byte is there: a wait may end without cause }
    while WouldBlock(c_read(Fds[0], @B, 1)) do
      ParkForIo(Fds[0], [ioRead], 0);
  except
    Cancelled := True;
  end;
  { The helper has written (or is about to) and then closes its end; only then
    is it safe to drop ours, or its write would hit a closed pipe. }
  if Cancelled then
    while Job.Done.Load(moAcquire) = 0 do
      WaitFd(-1, False, 5);
  CloseSocket(Fds[0]);
  if Cancelled then
    raise EFiberCancelled.Create('fiber cancelled');
  Result := Job.Addrs;
end;

initialization
  GResolveFunc := @ResolveHost;

end.
