{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for the N-worker (multicore) fiber scheduler (async.fibers
  RunSchedulerMC; docs/async-networking-design.adoc, [#scheduler]).

  Covers: every spawned fiber runs to completion across N workers; work is
  spread when one worker is handed everything and the others steal it; timers
  fire under multicore; and cancellation/failure are observed correctly with
  N workers.

  Correctness is asserted on ATOMIC counters (not stdout ordering), because
  interleaving across workers is non-deterministic by design.

  NATIVE BACKEND ONLY (spawns pthreads; pulls in the inline-asm context leaf).
  Self-registers via the initialization section. }

unit SchedulerMc.Tests;

interface

uses
  blaise.testing, SysUtils, async.fibers;

type
  TSchedulerMcTests = class(TTestCase)
  published
    procedure TestMc_AllFibersRunToCompletion;
    procedure TestMc_WorkStealingUnderImbalance;
    procedure TestMc_TimersFireUnderMulticore;
    procedure TestMc_CancellationUnderMulticore;
    procedure TestMc_FailureContainedPerFiber;
    { GH #280: on one worker a fiber that yielded ran again at once, so the
      fibers it waited for never ran }
    procedure TestMc_YieldLetsOthersRun;
    { GH #280: the scheduler held every task until the whole run ended, so a
      server grew with each connection }
    procedure TestFinishedTask_IsReleasedDuringTheRun;
    procedure TestFinishedTask_KeptHandleStaysValid;
    { an idle worker waits for work in _ParkWait; on macOS it returned at
      once, so every idle worker kept a CPU core busy }
    procedure TestPark_WaitsForItsTimeout;
  end;

implementation

uses
  runtime.atomic;

var
  GMcCounter: Int;      { atomic tally of completed fibers }
  GMcSum: Int;          { atomic sum of arguments, to prove identity }
  GMcCancelObserved: Int;
  GMcFinallyRan: Int;

{ --- all fibers complete --------------------------------------------------- }

procedure TallyWorker(Arg: Pointer);
begin
  { A little cooperative yielding to force interleaving/migration. }
  FiberYield();
  _AtomicAddInt32(@GMcCounter, 1);
  _AtomicAddInt32(@GMcSum, Int32(Arg));
end;

procedure TSchedulerMcTests.TestMc_AllFibersRunToCompletion;
const
  N = 500;
var
  I, ExpectedSum: Int;
begin
  GMcCounter := 0;
  GMcSum := 0;
  ExpectedSum := 0;
  for I := 1 to N do
  begin
    SpawnFiber(@TallyWorker, Pointer(I));
    ExpectedSum := ExpectedSum + I;
  end;
  RunSchedulerMC(4);
  AssertEquals('every fiber ran exactly once', N, GMcCounter);
  AssertEquals('argument identity preserved (no loss/dup)',
    ExpectedSum, GMcSum);
  AssertEquals('nothing live after the run', 0, SchedulerLiveCount());
end;

{ --- work stealing under imbalance ----------------------------------------- }

{ A fiber that spawns many children, all from ONE worker's context, so the
  other workers must steal them.  Each child just tallies. }
procedure BurstSpawnerWorker(Arg: Pointer);
var
  I: Int;
begin
  for I := 0 to 999 do
    SpawnFiber(@TallyWorker, Pointer(1));
end;

procedure TSchedulerMcTests.TestMc_WorkStealingUnderImbalance;
begin
  GMcCounter := 0;
  GMcSum := 0;
  { One seed fiber that dumps 1000 children onto its own deque; the peers
    must steal to make progress. }
  SpawnFiber(@BurstSpawnerWorker, nil);
  RunSchedulerMC(4);
  AssertEquals('all 1000 stolen/ran children completed', 1000, GMcCounter);
  AssertEquals('all children carried arg 1', 1000, GMcSum);
end;

{ --- timers under multicore ------------------------------------------------ }

procedure SleepTallyWorker(Arg: Pointer);
begin
  FiberSleep(Int32(Arg));      { ms }
  _AtomicAddInt32(@GMcCounter, 1);
end;

procedure TSchedulerMcTests.TestMc_TimersFireUnderMulticore;
var
  I: Int;
  Started, Elapsed: Int64;
begin
  GMcCounter := 0;
  Started := MonotonicNowNs();
  for I := 0 to 19 do
    SpawnFiber(@SleepTallyWorker, Pointer(5));   { 5 ms each }
  RunSchedulerMC(4);
  Elapsed := MonotonicNowNs() - Started;
  AssertEquals('every sleeping fiber woke and completed', 20, GMcCounter);
  { They all slept ~5 ms in parallel, so total wall time is well under 1 s. }
  AssertTrue('timers fired promptly (parallel, not serialised)',
    Elapsed < Int64(1000000000));
end;

{ --- cancellation under multicore ------------------------------------------ }

var
  GMcVictim: TFiberTask;

procedure CancellableWorker(Arg: Pointer);
begin
  try
    FiberSleep(100000);          { 100 s — must be cut short by cancel }
  except
    on E: EFiberCancelled do
      _AtomicAddInt32(@GMcCancelObserved, 1);
  end;
end;

procedure CancelKickWorker(Arg: Pointer);
var
  I: Int;
begin
  { Give the victim time to park in its worker's timer heap. }
  FiberSleep(20);
  FiberCancel(GMcVictim);
end;

procedure TSchedulerMcTests.TestMc_CancellationUnderMulticore;
var
  Started, Elapsed: Int64;
begin
  GMcCancelObserved := 0;
  Started := MonotonicNowNs();
  GMcVictim := SpawnFiber(@CancellableWorker, nil);
  SpawnFiber(@CancelKickWorker, nil);
  RunSchedulerMC(4);
  Elapsed := MonotonicNowNs() - Started;
  AssertEquals('cancellation raised at the suspension point',
    1, GMcCancelObserved);
  AssertTrue('victim did not wait out its 100 s sleep',
    Elapsed < Int64(5000000000));
  AssertTrue('victim ended via its handler', GMcVictim.State = fsDone);
  GMcVictim := nil;
end;

{ --- per-fiber failure containment ----------------------------------------- }

procedure BoomMcWorker(Arg: Pointer);
begin
  raise Exception.Create('mc-boom');
end;

procedure FinallyMcWorker(Arg: Pointer);
begin
  try
    FiberYield();
  finally
    _AtomicAddInt32(@GMcFinallyRan, 1);
  end;
end;

procedure TSchedulerMcTests.TestMc_FailureContainedPerFiber;
var
  I: Int;
  Boomer, Survivor: TFiberTask;
begin
  GMcFinallyRan := 0;
  Boomer := SpawnFiber(@BoomMcWorker, nil);
  Survivor := nil;
  for I := 0 to 99 do
    Survivor := SpawnFiber(@FinallyMcWorker, nil);
  RunSchedulerMC(4);
  AssertTrue('the raising fiber is marked failed',
    Boomer.State = fsFailed);
  AssertEquals('its message was recorded', 'mc-boom', Boomer.FailMessage);
  AssertEquals('all survivors ran their finally blocks',
    100, GMcFinallyRan);
end;

{ --- yielding to others ----------------------------------------------------- }

var
  GYieldRan: Int;
  GYieldSeen: Int;

procedure YieldChild(Arg: Pointer);
begin
  _AtomicAddInt32(@GYieldRan, 1);
end;

procedure YieldParent(Arg: Pointer);
var
  I: Int;
begin
  for I := 1 to 10 do
    SpawnFiber(@YieldChild, nil);
  for I := 1 to 10000 do
  begin
    if GYieldRan = 10 then
      Break;
    FiberYield();
  end;
  GYieldSeen := GYieldRan;
end;

procedure TSchedulerMcTests.TestMc_YieldLetsOthersRun;
begin
  GYieldRan := 0;
  GYieldSeen := 0;
  SpawnFiber(@YieldParent, nil);
  RunSchedulerMC(1);
  AssertEquals('the children ran while the parent yielded', 10, GYieldSeen);
end;

{ --- finished tasks -------------------------------------------------------- }

type
  TTaskProbe = class
  public
    [Weak] Task: TFiberTask;
  end;

var
  GProbe: TTaskProbe;
  GProbeGone: Boolean;

procedure ProbeParent(Arg: Pointer);
begin
  GProbe.Task := SpawnFiber(@YieldChild, nil);
  FiberSleep(5);
  GProbeGone := GProbe.Task = nil;
end;

procedure TSchedulerMcTests.TestFinishedTask_IsReleasedDuringTheRun;
begin
  GProbe := TTaskProbe.Create();
  GProbeGone := False;
  SpawnFiber(@ProbeParent, nil);
  RunSchedulerMC(1);
  AssertTrue('multicore', GProbeGone);
  GProbeGone := False;
  SpawnFiber(@ProbeParent, nil);
  RunScheduler();
  ResetScheduler();
  AssertTrue('single worker', GProbeGone);
  GProbe := nil;
end;

procedure FailingFiber(Arg: Pointer);
begin
  raise Exception.Create('kept message');
end;

procedure TSchedulerMcTests.TestFinishedTask_KeptHandleStaysValid;
var
  T: TFiberTask;
begin
  T := SpawnFiber(@FailingFiber, nil);
  RunSchedulerMC(2);
  AssertTrue('state', T.State = fsFailed);
  AssertEquals('message', 'kept message', T.FailMessage);
end;

{ --- an idle worker sleeps --------------------------------------------------- }

procedure _ParkWait(AAddr: Pointer; AExpected: Int32; ATs: Pointer);
  external name '_ParkWait';

{ Nothing wakes the word, so the waits last for their timeout.  Only a quarter
  of it is asked for: a wait may wake early now and then. }
procedure TSchedulerMcTests.TestPark_WaitsForItsTimeout;
const
  WAITS = 10;
  WAIT_NS = 20000000;
var
  ParkWord: Int32;
  Timeout: array[0..1] of Int64;    { a timespec: seconds, nanoseconds }
  I: Int;
  StartNs, WaitedMs: Int64;
begin
  ParkWord := 0;
  Timeout[0] := 0;
  Timeout[1] := WAIT_NS;
  StartNs := MonotonicNowNs();
  for I := 1 to WAITS do
    _ParkWait(@ParkWord, 0, @Timeout[0]);
  WaitedMs := (MonotonicNowNs() - StartNs) div 1000000;
  AssertTrue('ten waits of 20 ms took only ' + IntToStr(WaitedMs) + ' ms',
    WaitedMs >= 50);
end;

initialization
  RegisterTest(TSchedulerMcTests);

end.
