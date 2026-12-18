{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for the L2 readiness reactor (docs/async-networking-design.adoc,
  [#reactor]): a real reactor round-trip (epoll on Linux, kqueue on FreeBSD)
  over a socketpair — Add read interest,
  write to the peer, assert Wait delivers the token with ioRead; Modify to
  write interest; Remove; Wake interrupts a blocked Wait; the eventfd drain
  never spuriously delivers.

  NATIVE BACKEND ONLY (async.reactor is part of the fiber runtime; the runner
  is native).  Self-registers via the initialization section. }

unit Reactor.Tests;

interface

uses
  blaise.testing, SysUtils, async.reactor,
  { the per-OS readiness reactor: kqueue on FreeBSD and macOS, epoll on
    Linux, poll (WSAPoll) on Windows.  All expose the same surface, so the
    tests are written against a TOsReactor alias and exercise whichever
    adapter the target actually uses (GH #204 fallout: the hard epoll
    dependency could not compile on FreeBSD).
    NOTE: TAlias.Create() through such an alias used to silently SKIP the
    constructor body -- fixed alongside this port; see the alias-constructor
    tests in cp.test.classes. }
  {$IFDEF WINDOWS}
  async.reactor.poll,
  {$ELSE}
  {$IFDEF FREEBSD}
  async.reactor.kqueue,
  {$ELSE}
  {$IFDEF DARWIN}
  async.reactor.kqueue,
  {$ELSE}
  async.reactor.epoll,
  {$ENDIF}
  {$ENDIF}
  {$ENDIF}
  async.fibers;

type
  {$IFDEF WINDOWS}
  TOsReactor = TPollReactor;
  {$ELSE}
  {$IFDEF FREEBSD}
  TOsReactor = TKqueueReactor;
  {$ELSE}
  {$IFDEF DARWIN}
  TOsReactor = TKqueueReactor;
  {$ELSE}
  TOsReactor = TEpollReactor;
  {$ENDIF}
  {$ENDIF}
  {$ENDIF}

  TReactorTests = class(TTestCase)
  published
    procedure TestPoll_EmptyBeforeWrite;
    procedure TestWait_DeliversTokenWithRead;
    procedure TestModify_ToWritable;
    procedure TestRemove_DropsInterest;
    procedure TestWake_InterruptsBlockedWait;
    procedure TestWake_DrainNoSpuriousDelivery;
    { GH #280: workers register and remove fds at the same time, so the
      count must be atomic: it drifted, and at 0 with fds registered no
      worker waited on them any more }
    procedure TestFdCount_ConcurrentAddRemove;
  end;

  { Increment 2: scheduler <-> reactor integration.  A fiber registers read
    interest on a socketpair fd with the GLOBAL reactor (token =
    CurrentFiberTask), parks via FiberParkCurrent, and the single-worker
    scheduler's idle-park blocks in the reactor.  When the peer end is written,
    the reactor resumes the parked fiber. }
  TReactorSchedulerTests = class(TTestCase)
  published
    procedure TestFiberParksOnFdThenResumes;
    { the reactor was asked only when nothing was ready to run, so a fiber
      waiting for I/O was shut out by any that kept yielding }
    procedure TestBusyFibersDoNotShutOutIo;
  end;

implementation

const
  AF_UNIX = 1;
  SOCK_STREAM = 1;

function c_socketpair(ADomain, AType, AProtocol: Int32; ASv: Pointer): Int32;
  external name 'socketpair';
function c_close_fd(AFd: Int32): Int32; external name 'close';
function c_write_fd(AFd: Int32; ABuf: Pointer; ACount: Int64): Int64;
  external name 'write';
function c_read_fd(AFd: Int32; ABuf: Pointer; ACount: Int64): Int64;
  external name 'read';

{ Make a connected AF_UNIX stream socketpair; returns True on success. }
function MakePair(out AFd0, AFd1: Int): Boolean;
var
  Sv: array[0..1] of Int32;
begin
  Sv[0] := -1;
  Sv[1] := -1;
  if c_socketpair(AF_UNIX, SOCK_STREAM, 0, @Sv[0]) <> 0 then
    Exit(False);
  AFd0 := Sv[0];
  AFd1 := Sv[1];
  Result := True;
end;

{ A fresh reactor per test keeps them independent (the global GReactor is a
  process-wide singleton; the tests here exercise a private instance). }
function NewReactor: TOsReactor;
begin
  Result := TOsReactor.Create();
end;

procedure TReactorTests.TestPoll_EmptyBeforeWrite;
var
  R: TOsReactor;
  A, B: Int;
  Ready: TReadyList;
  RdOnly: TIoInterests;
  N: Int;
begin
  AssertTrue('socketpair', MakePair(A, B));
  R := NewReactor();
  RdOnly := [ioRead];
  R.Add(A, RdOnly, Pointer(UInt(1)));
  AssertEquals('one fd registered', 1, R.FdCount());
  N := R.Wait(0, Ready);          { poll: nothing written yet }
  AssertEquals('empty poll before any write', 0, N);
  R.Free();
  c_close_fd(A);
  c_close_fd(B);
end;

procedure TReactorTests.TestWait_DeliversTokenWithRead;
var
  R: TOsReactor;
  A, B: Int;
  Ready: TReadyList;
  RdOnly, Evs: TIoInterests;
  Tok: Pointer;
  N: Int;
  Byte1: Byte;
begin
  AssertTrue('socketpair', MakePair(A, B));
  R := NewReactor();
  RdOnly := [ioRead];
  Tok := Pointer(UInt($ABCD));
  R.Add(A, RdOnly, Tok);
  Byte1 := 88;
  AssertEquals('wrote one byte', Int64(1), c_write_fd(B, @Byte1, 1));
  N := R.Wait(200, Ready);
  AssertEquals('one fd ready', 1, N);
  AssertTrue('token round-trips', Ready[0].Token = Tok);
  Evs := Ready[0].Events;
  AssertTrue('read readiness reported', ioRead in Evs);
  R.Free();
  c_close_fd(A);
  c_close_fd(B);
end;

procedure TReactorTests.TestModify_ToWritable;
var
  R: TOsReactor;
  A, B: Int;
  Ready: TReadyList;
  RdOnly, WrOnly, Evs: TIoInterests;
  N: Int;
begin
  AssertTrue('socketpair', MakePair(A, B));
  R := NewReactor();
  RdOnly := [ioRead];
  WrOnly := [ioWrite];
  R.Add(A, RdOnly, Pointer(UInt(7)));
  { With no data pending, a read-interest poll is empty. }
  AssertEquals('read-interest poll empty', 0, R.Wait(0, Ready));
  { A fresh socketpair endpoint is immediately writable. }
  R.Modify(A, WrOnly, Pointer(UInt(7)));
  N := R.Wait(200, Ready);
  AssertEquals('writable after modify', 1, N);
  Evs := Ready[0].Events;
  AssertTrue('write readiness reported', ioWrite in Evs);
  R.Free();
  c_close_fd(A);
  c_close_fd(B);
end;

procedure TReactorTests.TestRemove_DropsInterest;
var
  R: TOsReactor;
  A, B: Int;
  Ready: TReadyList;
  RdOnly: TIoInterests;
  Byte1: Byte;
begin
  AssertTrue('socketpair', MakePair(A, B));
  R := NewReactor();
  RdOnly := [ioRead];
  R.Add(A, RdOnly, Pointer(UInt(3)));
  AssertEquals('registered', 1, R.FdCount());
  R.Remove(A);
  AssertEquals('count back to zero', 0, R.FdCount());
  { Even with data pending, a removed fd is not delivered. }
  Byte1 := 1;
  c_write_fd(B, @Byte1, 1);
  AssertEquals('removed fd never delivered', 0, R.Wait(50, Ready));
  R.Free();
  c_close_fd(A);
  c_close_fd(B);
end;

procedure TReactorTests.TestWake_InterruptsBlockedWait;
var
  R: TOsReactor;
  Ready: TReadyList;
  N: Int;
begin
  { No fds registered.  Arm a wake, then Wait with a generous timeout: the
    eventfd makes Wait return promptly with nothing delivered (rather than
    blocking the full timeout). }
  R := NewReactor();
  R.Wake();
  N := R.Wait(2000, Ready);
  AssertEquals('wake delivers no tokens', 0, N);
  { A second Wait must NOT see the (already drained) wake — a short poll. }
  N := R.Wait(0, Ready);
  AssertEquals('wake was one-shot', 0, N);
  R.Free();
end;

procedure TReactorTests.TestWake_DrainNoSpuriousDelivery;
var
  R: TOsReactor;
  A, B: Int;
  Ready: TReadyList;
  RdOnly, Evs: TIoInterests;
  Byte1: Byte;
  N: Int;
begin
  { A real fd AND a wake pending together: Wait must deliver ONLY the real
    fd's token, never the internal wake fd (token nil). }
  AssertTrue('socketpair', MakePair(A, B));
  R := NewReactor();
  RdOnly := [ioRead];
  R.Add(A, RdOnly, Pointer(UInt($55)));
  Byte1 := 7;
  c_write_fd(B, @Byte1, 1);
  R.Wake();
  N := R.Wait(200, Ready);
  AssertEquals('exactly one token (wake not surfaced)', 1, N);
  AssertTrue('the real token', Ready[0].Token = Pointer(UInt($55)));
  Evs := Ready[0].Events;
  AssertTrue('read ready', ioRead in Evs);
  R.Free();
  c_close_fd(A);
  c_close_fd(B);
end;

{ --- Increment 2: scheduler <-> reactor integration -------------------------- }

var
  GIntLog: string;
  GRxA, GRxB: Int;      { socketpair for the integration test }

{ Fiber: register read interest on GRxA, park; on resume, read the byte. }
procedure ReaderFiber(AArg: Pointer);
var
  R: TReactor;
  RdOnly: TIoInterests;
  B: Byte;
begin
  GIntLog := GIntLog + 'R1 ';
  R := GetReactor();
  RdOnly := [ioRead];
  R.Add(GRxA, RdOnly, Pointer(CurrentFiberTask()));
  FiberParkCurrent();             { scheduler idle-parks in the reactor }
  GIntLog := GIntLog + 'R2 ';
  R.Remove(GRxA);
  B := 0;
  if c_read_fd(GRxA, @B, 1) = 1 then
    GIntLog := GIntLog + 'got' + IntToStr(Int32(B)) + ' ';
end;

{ Fiber: sleep briefly (so the reader parks first), then write the byte that
  makes GRxA readable, waking the reader through the reactor. }
procedure WriterFiber(AArg: Pointer);
var
  B: Byte;
begin
  FiberSleep(5);
  B := 42;
  c_write_fd(GRxB, @B, 1);
  GIntLog := GIntLog + 'W ';
end;

procedure TReactorSchedulerTests.TestFiberParksOnFdThenResumes;
var
  TR, TW: TFiberTask;
begin
  AssertTrue('socketpair', MakePair(GRxA, GRxB));
  GIntLog := '';
  TR := SpawnFiber(@ReaderFiber, nil);
  TW := SpawnFiber(@WriterFiber, nil);
  RunScheduler();
  { Reader started, parked; writer wrote; reader resumed via the reactor and
    read the byte. }
  AssertEquals('reader parked on fd and resumed on readiness',
    'R1 W R2 got42 ', GIntLog);
  AssertTrue('reader fiber done', TR.State = fsDone);
  AssertTrue('writer fiber done', TW.State = fsDone);
  ResetScheduler();
  c_close_fd(GRxA);
  c_close_fd(GRxB);
end;

var
  GCountReactor: TOsReactor;
  GCountFds: array[0..7] of Int;

procedure AddRemoveFiber(AArg: Pointer);
var
  I, Fd: Int;
begin
  Fd := GCountFds[Int(AArg)];
  for I := 1 to 5000 do
  begin
    GCountReactor.Add(Fd, [ioRead], Pointer(UInt(1)));
    GCountReactor.Remove(Fd);
  end;
end;

procedure TReactorTests.TestFdCount_ConcurrentAddRemove;
var
  I: Int;
begin
  for I := 0 to 3 do
    AssertTrue('socketpair', MakePair(GCountFds[I * 2], GCountFds[I * 2 + 1]));
  GCountReactor := NewReactor();
  for I := 0 to 7 do
    SpawnFiber(@AddRemoveFiber, Pointer(I));
  RunSchedulerMC(4);
  AssertEquals('every Add was matched by a Remove', 0, GCountReactor.FdCount());
  GCountReactor := nil;
  for I := 0 to 7 do
    c_close_fd(GCountFds[I]);
end;

procedure BusyUntilReadFiber(AArg: Pointer);
var
  Started: Int64;
  B: Byte;
begin
  FiberYield();                  { the reader parks }
  B := 42;
  c_write_fd(GRxB, @B, 1);
  Started := MonotonicNowNs();
  while (Pos('got42', GIntLog) < 0) and
        (MonotonicNowNs() - Started < Int64(2000000000)) do
    FiberYield();
  if Pos('got42', GIntLog) < 0 then
    GIntLog := GIntLog + 'starved ';
end;

procedure TReactorSchedulerTests.TestBusyFibersDoNotShutOutIo;
begin
  AssertTrue('socketpair', MakePair(GRxA, GRxB));
  GIntLog := '';
  SpawnFiber(@ReaderFiber, nil);
  SpawnFiber(@BusyUntilReadFiber, nil);
  RunScheduler();
  ResetScheduler();
  AssertEquals('single worker', 'R1 R2 got42 ', GIntLog);
  GIntLog := '';
  SpawnFiber(@ReaderFiber, nil);
  SpawnFiber(@BusyUntilReadFiber, nil);
  RunSchedulerMC(1);
  AssertEquals('multicore, one worker', 'R1 R2 got42 ', GIntLog);
  c_close_fd(GRxA);
  c_close_fd(GRxB);
end;

initialization
  RegisterTest(TReactorTests);
  RegisterTest(TReactorSchedulerTests);

end.
