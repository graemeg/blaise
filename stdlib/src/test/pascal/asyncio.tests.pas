{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for L3 fiber I/O (docs/async-networking-design.adoc, [#fiber-io]):
  FiberRecv/FiberSend over a socketpair (two fibers, bytes round-trip);
  FiberAccept + FiberConnect over a real loopback TCP listener; a deadline that
  expires returns IO_ETIMEDOUT; and the blocking-fallback path with NO scheduler
  running.

  NATIVE BACKEND ONLY (async.io depends on async.fibers).  Self-registers via
  the initialization section. }

unit AsyncIo.Tests;

interface

uses
  blaise.testing, SysUtils, Sync.Atomics, async.io, async.fibers, async.reactor,
  Net.Sockets;

type
  TAsyncIoTests = class(TTestCase)
  published
    procedure TestSocketPair_SendRecvRoundTrip;
    procedure TestLoopback_AcceptConnect;
    procedure TestDeadline_Expires_ReturnsTimedOut;
    procedure TestBlockingFallback_NoScheduler;
    { GH #280: a wait that ends at once, before its deadline helper has
      started on another worker, freed the context the helper then read }
    procedure TestDeadline_IoWinsUnderMulticore;
    { a fiber cancelled while it waits for I/O leaves no registration behind }
    procedure TestCancelDuringIo_UnregistersFd;
  end;

implementation

const
  AF_UNIX = 1;
  SOCK_STREAM_ = 1;

function c_socketpair(ADomain, AType, AProtocol: Int32; ASv: Pointer): Int32;
  external name 'socketpair';
function c_close_fd(AFd: Int32): Int32; external name 'close';
function c_write_fd(AFd: Int32; ABuf: Pointer; ACount: Int64): Int64;
  external name 'write';

function MakePair(out AFd0, AFd1: Int): Boolean;
var
  Sv: array[0..1] of Int32;
begin
  Sv[0] := -1;
  Sv[1] := -1;
  if c_socketpair(AF_UNIX, SOCK_STREAM_, 0, @Sv[0]) <> 0 then
    Exit(False);
  AFd0 := Sv[0];
  AFd1 := Sv[1];
  Result := True;
end;

function BufToStr(const ABuf: array of Byte; ALen: Int): string;
var
  I: Int;
begin
  Result := '';
  for I := 0 to ALen - 1 do
    Result := Result + Chr(ABuf[I]);
end;

{ --- socketpair send/recv round-trip --------------------------------------- }

var
  GPairA, GPairB: Int;
  GIoLog: string;

procedure PairSender(AArg: Pointer);
var
  Msg: string;
  N: Int64;
begin
  Msg := 'ping';
  N := FiberSend(GPairB, PChar(Msg), 4);
  GIoLog := GIoLog + 'sent' + IntToStr(Int32(N)) + ' ';
end;

procedure PairReceiver(AArg: Pointer);
var
  Buf: array[0..15] of Byte;
  N: Int64;
begin
  N := FiberRecv(GPairA, @Buf[0], 16);
  GIoLog := GIoLog + 'recv:' + BufToStr(Buf, Int32(N)) + ' ';
end;

procedure TAsyncIoTests.TestSocketPair_SendRecvRoundTrip;
begin
  AssertTrue('socketpair', MakePair(GPairA, GPairB));
  SetNonBlocking(GPairA);
  SetNonBlocking(GPairB);
  GIoLog := '';
  { Receiver spawned first: it parks on the empty socket, the sender writes,
    the reactor resumes it. }
  SpawnFiber(@PairReceiver, nil);
  SpawnFiber(@PairSender, nil);
  RunScheduler();
  AssertEquals('bytes round-trip through the reactor',
    'sent4 recv:ping ', GIoLog);
  ResetScheduler();
  c_close_fd(GPairA);
  c_close_fd(GPairB);
end;

{ --- loopback TCP accept / connect ----------------------------------------- }

const
  TEST_PORT = 29355;

var
  GListenFd: Int;

procedure LoopbackServer(AArg: Pointer);
var
  Conn: Int;
  Buf: array[0..15] of Byte;
  N: Int64;
begin
  Conn := FiberAccept(GListenFd);
  if Conn < 0 then
  begin
    GIoLog := GIoLog + 'accfail ';
    Exit;
  end;
  GIoLog := GIoLog + 'accepted ';
  N := FiberRecv(Conn, @Buf[0], 16);
  GIoLog := GIoLog + 'srv:' + BufToStr(Buf, Int32(N)) + ' ';
  FiberSend(Conn, PChar('pong'), 4);
  c_close_fd(Conn);
end;

procedure LoopbackClient(AArg: Pointer);
var
  Fd, Rc: Int;
  SA: TSockAddrIn;
  Buf: array[0..15] of Byte;
  N: Int64;
begin
  FiberSleep(3);                 { let the server accept-park first }
  Fd := Socket(AF_INET, SOCK_STREAM, 0);
  SetNonBlocking(Fd);
  FillSockAddr(SA, INADDR_LOOPBACK, TEST_PORT);
  Rc := FiberConnect(Fd, @SA, 16);
  if Rc <> 0 then
  begin
    GIoLog := GIoLog + 'connfail ';
    Exit;
  end;
  GIoLog := GIoLog + 'connected ';
  FiberSend(Fd, PChar('ping'), 4);
  N := FiberRecv(Fd, @Buf[0], 16);
  GIoLog := GIoLog + 'cli:' + BufToStr(Buf, Int32(N)) + ' ';
  c_close_fd(Fd);
end;

procedure TAsyncIoTests.TestLoopback_AcceptConnect;
begin
  GListenFd := TcpListenLocal(TEST_PORT, 8);
  AssertTrue('listen', GListenFd >= 0);
  SetNonBlocking(GListenFd);
  GIoLog := '';
  SpawnFiber(@LoopbackServer, nil);
  SpawnFiber(@LoopbackClient, nil);
  RunScheduler();
  c_close_fd(GListenFd);
  { The accept/connect pair may log in either order, and both orders are
    correct.  Both ends park: a non-blocking loopback connect(2) reports
    EINPROGRESS on FreeBSD exactly as it does on Linux — measured with a probe,
    not assumed.  Which of the two the reactor then reports ready first is
    simply the order the kernel hands readiness back, and the two kernels do
    not agree: kqueue surfaces the client's writable event ahead of the
    listener's readable one, epoll the reverse.  Neither ordering is something
    the reactor promises.  What IS contractual is that both ends complete and
    the payloads cross intact, so the two handshake tokens are matched as a set
    and the send/recv half stays exact. }
  AssertTrue('both ends handshake, then ping/pong crosses intact',
    (GIoLog = 'accepted connected srv:ping cli:pong ') or
    (GIoLog = 'connected accepted srv:ping cli:pong '));
  ResetScheduler();
end;

{ --- deadline expiry -------------------------------------------------------- }

procedure DeadlineReader(AArg: Pointer);
var
  Buf: array[0..15] of Byte;
  N: Int64;
begin
  { Nobody ever writes to GPairA: the 30 ms deadline must fire. }
  N := FiberRecvT(GPairA, @Buf[0], 16, 30);
  if N = IO_ETIMEDOUT then
    GIoLog := GIoLog + 'timedout '
  else
    GIoLog := GIoLog + 'notimeout' + IntToStr(Int32(N)) + ' ';
end;

procedure TAsyncIoTests.TestDeadline_Expires_ReturnsTimedOut;
var
  Started, Elapsed: Int64;
begin
  AssertTrue('socketpair', MakePair(GPairA, GPairB));
  SetNonBlocking(GPairA);
  SetNonBlocking(GPairB);
  GIoLog := '';
  Started := MonotonicNowNs();
  SpawnFiber(@DeadlineReader, nil);
  RunScheduler();
  Elapsed := MonotonicNowNs() - Started;
  AssertEquals('recv times out rather than hanging', 'timedout ', GIoLog);
  AssertTrue('returned near the deadline, not instantly and not forever',
    (Elapsed >= Int64(20000000)) and (Elapsed < Int64(2000000000)));
  ResetScheduler();
  c_close_fd(GPairA);
  c_close_fd(GPairB);
end;

{ --- blocking fallback (no scheduler) --------------------------------------- }

procedure TAsyncIoTests.TestBlockingFallback_NoScheduler;
var
  A, B: Int;
  Buf: array[0..3] of Byte;
  Byte1: Byte;
  N: Int64;
begin
  { No RunScheduler on the stack: CurrentFiberTask is nil, so FiberRecv takes
    the true blocking path.  Write first so the ready data returns immediately
    (proving the plain-call path works and returns the raw count). }
  AssertTrue('socketpair', MakePair(A, B));
  Byte1 := 90;
  c_write_fd(B, @Byte1, 1);
  N := FiberRecv(A, @Buf[0], 4);
  AssertEquals('blocking-fallback recv returns the raw count', Int64(1), N);
  AssertEquals('byte value round-trips', 90, Int32(Buf[0]));
  c_close_fd(A);
  c_close_fd(B);
end;

{ --- deadlines that do not fire, on several workers ------------------------ }

const
  ST_PAIRS = 8;
  ST_BYTES = 40000;

var
  GStreamFds: array[0..ST_PAIRS * 2 - 1] of Int;
  GStreamOk: TAtomicInt32;

{ Writes one byte at a time, so the reader often finds nothing and then has
  its byte a moment after it registers: the wait is over before its deadline
  helper has run. }
procedure StreamWriter(AArg: Pointer);
var
  I: Int;
  B: Byte;
begin
  B := 1;
  for I := 1 to ST_BYTES do
    if FiberSend(GStreamFds[Int(AArg) * 2], @B, 1) <> 1 then
      Exit;
  GStreamOk.FetchAdd(1);
end;

{ Keeps a few strings alive about the size of a deadline context, so memory
  a late helper still used would belong to one of them. }
procedure StreamReader(AArg: Pointer);
var
  Got, Turn, I: Int;
  N: Int64;
  Buf: array[0..63] of Byte;
  Keep: array[0..7] of string;
begin
  Got := 0;
  Turn := 0;
  while Got < ST_BYTES do
  begin
    { a resume that arrives early ends the next wait as soon as it starts }
    FiberResume(CurrentFiberTask());
    N := FiberRecvT(GStreamFds[Int(AArg) * 2 + 1], @Buf[0], 64, 20000);
    if N <= 0 then
      Exit;
    Got := Got + Int(N);
    I := Turn mod 8;
    if (Keep[I] <> '') and (Keep[I] <> 'kept string ' + IntToStr(Turn - 8)) then
      Exit;
    Keep[I] := 'kept string ' + IntToStr(Turn);
    Turn := Turn + 1;
  end;
  GStreamOk.FetchAdd(1);
end;

procedure TAsyncIoTests.TestDeadline_IoWinsUnderMulticore;
var
  I: Int;
begin
  for I := 0 to ST_PAIRS - 1 do
    AssertTrue('socketpair', MakePair(GStreamFds[I * 2], GStreamFds[I * 2 + 1]));
  for I := 0 to ST_PAIRS * 2 - 1 do
    SetNonBlocking(GStreamFds[I]);
  GStreamOk.Store(0);
  for I := 0 to ST_PAIRS - 1 do
  begin
    SpawnFiber(@StreamReader, Pointer(I));
    SpawnFiber(@StreamWriter, Pointer(I));
  end;
  RunSchedulerMC(8);
  for I := 0 to ST_PAIRS * 2 - 1 do
    c_close_fd(GStreamFds[I]);
  AssertEquals('every stream arrived, no wait timed out', ST_PAIRS * 2,
    GStreamOk.Load());
end;

{ --- cancellation while waiting -------------------------------------------- }

var
  GIoVictim: TFiberTask;

procedure CancelledReader(AArg: Pointer);
var
  B: Byte;
begin
  try
    FiberRecvT(GPairA, @B, 1, 20000);
  except
    on E: EFiberCancelled do
      GIoLog := GIoLog + 'cancelled ';
  end;
  GIoLog := GIoLog + 'fds' + IntToStr(ReactorFdCount()) + ' ';
end;

procedure IoCanceller(AArg: Pointer);
begin
  FiberSleep(5);
  FiberCancel(GIoVictim);
end;

procedure TAsyncIoTests.TestCancelDuringIo_UnregistersFd;
var
  Started: Int64;
begin
  AssertTrue('socketpair', MakePair(GPairA, GPairB));
  SetNonBlocking(GPairA);
  GIoLog := '';
  Started := MonotonicNowNs();
  GIoVictim := SpawnFiber(@CancelledReader, nil);
  SpawnFiber(@IoCanceller, nil);
  RunScheduler();
  ResetScheduler();
  GIoVictim := nil;
  c_close_fd(GPairA);
  c_close_fd(GPairB);
  AssertEquals('the registration went with the wait', 'cancelled fds0 ',
    GIoLog);
  AssertTrue('the deadline helper was retired too',
    MonotonicNowNs() - Started < Int64(5000000000));
end;

initialization
  RegisterTest(TAsyncIoTests);

end.
