{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for driving fibers from a host event loop (a GUI toolkit's), rather
  than from RunScheduler: FiberRunReady runs what is ready and returns
  without blocking, FiberNextDeadline says when a sleeper is next due, the
  ready hook says when a fiber became ready outside a run, and
  TReactor.WaitPending lets a helper thread wait for I/O readiness without
  taking it.

  NATIVE BACKEND ONLY (the fiber runtime).  Self-registers via the
  initialization section. }

unit FiberHost.Tests;

interface

uses
  blaise.testing, SysUtils, async.reactor, async.fibers, async.sync, async.io;

type
  TFiberHostTests = class(TTestCase)
  protected
    procedure TearDown; override;
  published
    { every ready fiber runs to its next suspension, and the call returns }
    procedure TestRunReady_RunsSpawnedFibers;
    { a fiber that yields runs again on the next call, not in this one }
    procedure TestRunReady_YieldingFiberRunsOnTheNextCall;
    { a sleeping fiber is left for later; it runs once its deadline passes }
    procedure TestRunReady_SleepingFiberRunsOnceDue;
    { with only a far-off sleeper, the call returns at once }
    procedure TestRunReady_NeverBlocks;
    procedure TestNextDeadline_NoneWithoutSleepers;
    procedure TestNextDeadline_TheNearestSleeper;
    { a fiber spawned outside a run calls the ready hook }
    procedure TestReadyHook_SpawnOutsideARun;
    { a parked fiber resumed outside a run calls the ready hook }
    procedure TestReadyHook_ResumeOutsideARun;
    { a fiber spawned by a fiber, inside a run, does not }
    procedure TestReadyHook_NotCalledInsideARun;
    { a fiber parked on a socket resumes once the socket is readable }
    procedure TestRunReady_ResumesAFiberWhoseSocketIsReady;
    { a wake left in the reactor is taken, so a helper thread waiting on
      WaitPending is not told of it again and again }
    procedure TestRunReady_TakesAPendingWake;
    { a closure runs as a fiber }
    procedure TestSpawnFiber_Closure;
    { a fiber that raised is failed, and the run carries on }
    procedure TestRunReady_FailedFiber;
    { the failed hook hears of it, on the run's thread, off the fiber }
    procedure TestFailedHook_CalledOffTheFiber;
    { a cancelled fiber has not failed }
    procedure TestFailedHook_NotForACancelledFiber;
    { what the hook raises leaves the run; the fibers not yet run stay ready }
    procedure TestFailedHook_ARaiseLeavesTheRestReady;
  end;

  TReactorWaitPendingTests = class(TTestCase)
  published
    procedure TestWaitPending_FalseBeforeAnyWrite;
    { readiness is reported, and left for Wait to take }
    procedure TestWaitPending_TrueAfterAWriteAndLeavesIt;
    { once Wait took it, nothing is pending }
    procedure TestWaitPending_FalseOnceTaken;
    procedure TestWaitPending_WakeInterrupts;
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

procedure WriteByte(AFd: Int; AValue: Byte);
var
  B: Byte;
begin
  B := AValue;
  c_write_fd(AFd, @B, 1);
end;

var
  GLog: string;
  GHookCalls: Int;

procedure LogA(AArg: Pointer);
begin
  GLog := GLog + 'a';
end;

procedure LogB(AArg: Pointer);
begin
  GLog := GLog + 'b';
end;

procedure YieldOnce(AArg: Pointer);
begin
  GLog := GLog + 'y1';
  FiberYield();
  GLog := GLog + 'y2';
end;

procedure SleepThenLog(AArg: Pointer);
begin
  GLog := GLog + 's1';
  FiberSleep(Int64(UInt(AArg)));
  GLog := GLog + 's2';
end;

procedure SpawnsAnother(AArg: Pointer);
begin
  SpawnFiber(@LogA, nil);
end;

procedure RaisesError(AArg: Pointer);
begin
  raise Exception.Create('boom');
end;

var
  GEvent: TFiberEvent;

procedure WaitsForEvent(AArg: Pointer);
begin
  GLog := GLog + 'w1';
  GEvent.Wait();
  GLog := GLog + 'w2';
end;

var
  GRecvFd: Int;
  GRecvGot: Int;

procedure ReceivesAByte(AArg: Pointer);
var
  B: Byte;
begin
  B := 0;
  if FiberRecv(GRecvFd, @B, 1) = 1 then
    GRecvGot := B;
end;

{ Run until nothing is ready, as a host loop does over its iterations. }
procedure RunAllReady();
var
  Guard: Int;
begin
  Guard := 0;
  FiberRunReady();
  while (FiberReadyCount() > 0) and (Guard < 100) do
  begin
    FiberRunReady();
    Guard := Guard + 1;
  end;
end;

procedure TFiberHostTests.TearDown;
begin
  SetFiberReadyHook(nil);
  SetFiberFailedHook(nil);
end;

procedure TFiberHostTests.TestRunReady_RunsSpawnedFibers;
var
  A, B: TFiberTask;
begin
  GLog := '';
  A := SpawnFiber(@LogA, nil);
  B := SpawnFiber(@LogB, nil);
  AssertEquals('both ran', 2, FiberRunReady());
  AssertEquals('ab', GLog);
  AssertTrue('a done', A.State = fsDone);
  AssertTrue('b done', B.State = fsDone);
  AssertEquals('none live', 0, SchedulerLiveCount());
  AssertEquals('none ready', 0, FiberReadyCount());
end;

procedure TFiberHostTests.TestRunReady_YieldingFiberRunsOnTheNextCall;
var
  T: TFiberTask;
begin
  GLog := '';
  T := SpawnFiber(@YieldOnce, nil);
  FiberRunReady();
  AssertEquals('ran to the yield', 'y1', GLog);
  AssertEquals('ready again', 1, FiberReadyCount());
  FiberRunReady();
  AssertEquals('y1y2', GLog);
  AssertTrue(T.State = fsDone);
end;

procedure TFiberHostTests.TestRunReady_SleepingFiberRunsOnceDue;
var
  T: TFiberTask;
  Guard: Int;
begin
  GLog := '';
  T := SpawnFiber(@SleepThenLog, Pointer(UInt(20)));
  FiberRunReady();
  AssertEquals('asleep', 's1', GLog);
  AssertEquals('still live', 1, SchedulerLiveCount());
  Guard := 0;
  while (T.State <> fsDone) and (Guard < 200) do
  begin
    Sleep(5);
    FiberRunReady();
    Guard := Guard + 1;
  end;
  AssertEquals('woke', 's1s2', GLog);
  AssertTrue(T.State = fsDone);
end;

procedure TFiberHostTests.TestRunReady_NeverBlocks;
var
  T: TFiberTask;
  Started: Int64;
begin
  GLog := '';
  T := SpawnFiber(@SleepThenLog, Pointer(UInt(10000)));
  Started := MonotonicNowNs();
  FiberRunReady();
  FiberRunReady();
  AssertTrue('returned at once', MonotonicNowNs() - Started < Int64(1000000000));
  FiberCancel(T);
  RunAllReady();
  AssertTrue('cancelled', T.State = fsCancelled);
  AssertEquals('none live', 0, SchedulerLiveCount());
end;

procedure TFiberHostTests.TestNextDeadline_NoneWithoutSleepers;
begin
  AssertEquals(Int64(-1), FiberNextDeadline());
end;

procedure TFiberHostTests.TestNextDeadline_TheNearestSleeper;
var
  Far, Near: TFiberTask;
  Before, Deadline: Int64;
begin
  GLog := '';
  Before := MonotonicNowNs();
  Far := SpawnFiber(@SleepThenLog, Pointer(UInt(10000)));
  Near := SpawnFiber(@SleepThenLog, Pointer(UInt(5000)));
  FiberRunReady();
  Deadline := FiberNextDeadline();
  AssertTrue('after 5 s', Deadline >= Before + Int64(5000) * 1000000);
  AssertTrue('before 10 s', Deadline < Before + Int64(10000) * 1000000);
  FiberCancel(Far);
  FiberCancel(Near);
  RunAllReady();
  AssertEquals('none left', Int64(-1), FiberNextDeadline());
end;

procedure TFiberHostTests.TestReadyHook_SpawnOutsideARun;
begin
  GHookCalls := 0;
  SetFiberReadyHook(procedure begin GHookCalls := GHookCalls + 1; end);
  GLog := '';
  SpawnFiber(@LogA, nil);
  AssertEquals('hook called', 1, GHookCalls);
  RunAllReady();
  AssertEquals('a', GLog);
end;

procedure TFiberHostTests.TestReadyHook_ResumeOutsideARun;
var
  T: TFiberTask;
begin
  GEvent := TFiberEvent.Create(False);
  GLog := '';
  T := SpawnFiber(@WaitsForEvent, nil);
  RunAllReady();
  AssertEquals('parked', 'w1', GLog);
  GHookCalls := 0;
  SetFiberReadyHook(procedure begin GHookCalls := GHookCalls + 1; end);
  GEvent.Signal();
  AssertEquals('hook called', 1, GHookCalls);
  RunAllReady();
  AssertEquals('w1w2', GLog);
  AssertTrue(T.State = fsDone);
  GEvent := nil;
end;

procedure TFiberHostTests.TestReadyHook_NotCalledInsideARun;
begin
  GLog := '';
  SpawnFiber(@SpawnsAnother, nil);
  GHookCalls := 0;
  SetFiberReadyHook(procedure begin GHookCalls := GHookCalls + 1; end);
  RunAllReady();
  AssertEquals('the child ran', 'a', GLog);
  AssertEquals('no hook inside a run', 0, GHookCalls);
end;

procedure TFiberHostTests.TestRunReady_ResumesAFiberWhoseSocketIsReady;
var
  A, B: Int;
  T: TFiberTask;
begin
  AssertTrue('socketpair', MakePair(A, B));
  SetNonBlocking(A);
  GRecvFd := A;
  GRecvGot := -1;
  T := SpawnFiber(@ReceivesAByte, nil);
  RunAllReady();
  AssertTrue('parked on the socket', T.State = fsBlocked);
  AssertFalse('nothing pending yet', GetReactor().WaitPending(0));
  WriteByte(B, 42);
  AssertTrue('readable', GetReactor().WaitPending(1000));
  RunAllReady();
  AssertEquals('received', 42, GRecvGot);
  AssertTrue(T.State = fsDone);
  c_close_fd(A);
  c_close_fd(B);
end;

procedure TFiberHostTests.TestRunReady_TakesAPendingWake;
begin
  GetReactor().Wake();
  AssertTrue('pending', GetReactor().WaitPending(0));
  FiberRunReady();
  AssertFalse('taken', GetReactor().WaitPending(0));
end;

procedure TFiberHostTests.TestSpawnFiber_Closure;
var
  X: Int;
  T: TFiberTask;
begin
  X := 0;
  T := SpawnFiber(procedure begin X := 5; end);
  RunAllReady();
  AssertEquals(5, X);
  AssertTrue(T.State = fsDone);
end;

procedure TFiberHostTests.TestRunReady_FailedFiber;
var
  T: TFiberTask;
begin
  GLog := '';
  T := SpawnFiber(@RaisesError, nil);
  SpawnFiber(@LogA, nil);
  RunAllReady();
  AssertTrue('failed', T.State = fsFailed);
  AssertEquals('boom', T.FailMessage);
  AssertEquals('the next one ran', 'a', GLog);
end;

procedure TFiberHostTests.TestFailedHook_CalledOffTheFiber;
var
  Heard: string;
  InFiber: Boolean;
  T: TFiberTask;
begin
  Heard := '';
  InFiber := True;
  SetFiberFailedHook(procedure(ATask: TFiberTask)
    begin
      Heard := ATask.FailMessage;
      InFiber := CurrentFiberTask() <> nil;
    end);
  T := SpawnFiber(@RaisesError, nil);
  RunAllReady();
  AssertEquals('boom', Heard);
  AssertFalse('off the fiber', InFiber);
  AssertTrue(T.State = fsFailed);
end;

procedure TFiberHostTests.TestFailedHook_NotForACancelledFiber;
var
  Calls: Int;
  T: TFiberTask;
begin
  Calls := 0;
  SetFiberFailedHook(procedure(ATask: TFiberTask) begin Calls := Calls + 1; end);
  T := SpawnFiber(@SleepThenLog, Pointer(UInt(10000)));
  RunAllReady();
  FiberCancel(T);
  RunAllReady();
  AssertTrue(T.State = fsCancelled);
  AssertEquals(0, Calls);
end;

procedure TFiberHostTests.TestFailedHook_ARaiseLeavesTheRestReady;
var
  Raised: Boolean;
begin
  GLog := '';
  SetFiberFailedHook(procedure(ATask: TFiberTask)
    begin
      raise Exception.Create('failed: ' + ATask.FailMessage);
    end);
  SpawnFiber(@RaisesError, nil);
  SpawnFiber(@LogA, nil);
  Raised := False;
  try
    FiberRunReady();
  except
    on E: Exception do
      Raised := E.Message = 'failed: boom';
  end;
  AssertTrue('raised from the run', Raised);
  AssertEquals('not run yet', '', GLog);
  AssertEquals('still ready', 1, FiberReadyCount());
  SetFiberFailedHook(nil);
  RunAllReady();
  AssertEquals('ran', 'a', GLog);
end;

{ TReactorWaitPendingTests }

procedure TReactorWaitPendingTests.TestWaitPending_FalseBeforeAnyWrite;
var
  R: TReactor;
  A, B: Int;
begin
  AssertTrue('socketpair', MakePair(A, B));
  R := GReactorFactory();
  R.Add(A, [ioRead], Pointer(UInt(1)));
  AssertFalse(R.WaitPending(0));
  R.Remove(A);
  R.Free();
  c_close_fd(A);
  c_close_fd(B);
end;

procedure TReactorWaitPendingTests.TestWaitPending_TrueAfterAWriteAndLeavesIt;
var
  R: TReactor;
  A, B: Int;
  Ready: TReadyList;
begin
  AssertTrue('socketpair', MakePair(A, B));
  R := GReactorFactory();
  R.Add(A, [ioRead], Pointer(UInt(7)));
  WriteByte(B, 1);
  AssertTrue('pending', R.WaitPending(1000));
  AssertTrue('still pending', R.WaitPending(0));
  AssertEquals('Wait takes it', 1, R.Wait(0, Ready));
  AssertTrue('the token', Ready[0].Token = Pointer(UInt(7)));
  R.Remove(A);
  R.Free();
  c_close_fd(A);
  c_close_fd(B);
end;

procedure TReactorWaitPendingTests.TestWaitPending_FalseOnceTaken;
var
  R: TReactor;
  A, B: Int;
  Ready: TReadyList;
begin
  AssertTrue('socketpair', MakePair(A, B));
  R := GReactorFactory();
  R.Add(A, [ioRead], Pointer(UInt(7)));
  WriteByte(B, 1);
  AssertEquals('Wait takes it', 1, R.Wait(1000, Ready));
  AssertFalse('nothing left', R.WaitPending(0));
  R.Remove(A);
  R.Free();
  c_close_fd(A);
  c_close_fd(B);
end;

procedure TReactorWaitPendingTests.TestWaitPending_WakeInterrupts;
var
  R: TReactor;
  Started: Int64;
begin
  R := GReactorFactory();
  R.Wake();
  Started := MonotonicNowNs();
  AssertTrue('woken', R.WaitPending(5000));
  AssertTrue('at once', MonotonicNowNs() - Started < Int64(1000000000));
  R.Free();
end;

initialization
  RegisterTest(TFiberHostTests);
  RegisterTest(TReactorWaitPendingTests);

end.
