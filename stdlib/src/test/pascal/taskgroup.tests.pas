{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for the TTaskGroup nursery (async.sync,
  docs/async-networking-design.adoc, [#scheduler-cancellation]): structured
  concurrency where child lifetimes are tied to the group's scope — Wait joins
  all children, the first failure cancels the siblings, a deadline cancels
  stragglers, and Free leaks nothing.

  NATIVE BACKEND ONLY.  Self-registers via the initialization section. }

unit TaskGroup.Tests;

interface

uses
  blaise.testing, SysUtils, async.fibers, async.sync;

type
  TTaskGroupTests = class(TTestCase)
  published
    procedure TestGroup_AllChildrenRunAndJoin;
    procedure TestGroup_FirstFailureCancelsSiblings;
    procedure TestGroup_DeadlineCancelsStragglers;
    { Free returned while cancelled children still ran, on a group and on
      locals that had gone }
    procedure TestGroup_FreeWaitsForStragglers;
    procedure TestGroup_SpawnAfterCancelIsCancelled;
    { A group released by an exception's unwinding: its Destroy parks the
      fiber in the middle of the walk, and other fibers of that thread raise
      meanwhile (the thread kept a pointer to the parked fiber's walk). }
    procedure TestGroup_ReleasedWhileUnwinding;
    { The last reference to a group went in one of its children, which then
      waited for itself }
    procedure TestGroup_LastReferenceInAChild;
    { What a child's body captured raised when it was released: the child was
      never counted out, and Wait did not return }
    procedure TestGroup_RaisingCapture;
    { GH #280: the last child and the deadline watchdog used the group after
      the fiber waiting for it had freed it }
    procedure TestGroup_ManyShortGroupsWithDeadline;
  end;

implementation

uses
  runtime.atomic;

var
  GTgRan: Int;          { children that completed their work }
  GTgCancelled: Int;    { children that observed cancellation }
  GTgResult: Int;       { 1 if Wait returned success, 0 failure, -1 unset }

{ --- all children run and join -------------------------------------------- }

procedure TgChildWorker(Arg: Pointer);
begin
  FiberSleep((Int32(Arg) mod 4) + 1);
  _AtomicAddInt32(@GTgRan, 1);
end;

procedure TgAllRunnerWorker(Arg: Pointer);
var
  G: TTaskGroup;
  I: Int;
begin
  G := TTaskGroup.Create(0);          { no deadline }
  try
    for I := 0 to 49 do
      G.Spawn(@TgChildWorker, Pointer(I));
    if G.Wait() then
      GTgResult := 1
    else
      GTgResult := 0;
  finally
    G.Free();
  end;
end;

procedure TTaskGroupTests.TestGroup_AllChildrenRunAndJoin;
begin
  GTgRan := 0;
  GTgResult := -1;
  SpawnFiber(@TgAllRunnerWorker, nil);
  RunSchedulerMC(4);
  AssertEquals('every child ran to completion', 50, GTgRan);
  AssertEquals('Wait reported success', 1, GTgResult);
end;

{ --- first failure cancels siblings --------------------------------------- }

procedure TgFailingChild(Arg: Pointer);
begin
  FiberSleep(2);
  raise Exception.Create('child blew up');
end;

procedure TgLongChild(Arg: Pointer);
begin
  try
    FiberSleep(10000);              { would run for 10 s if not cancelled }
    _AtomicAddInt32(@GTgRan, 1);
  except
    on E: EFiberCancelled do
      _AtomicAddInt32(@GTgCancelled, 1);
  end;
end;

procedure TgFailRunnerWorker(Arg: Pointer);
var
  G: TTaskGroup;
  I: Int;
begin
  G := TTaskGroup.Create(0);
  try
    for I := 0 to 7 do
      G.Spawn(@TgLongChild, nil);
    G.Spawn(@TgFailingChild, nil);
    if G.Wait() then
      GTgResult := 1
    else
      GTgResult := 0;
  finally
    G.Free();
  end;
end;

procedure TTaskGroupTests.TestGroup_FirstFailureCancelsSiblings;
var
  Started, Elapsed: Int64;
begin
  GTgRan := 0;
  GTgCancelled := 0;
  GTgResult := -1;
  Started := MonotonicNowNs();
  SpawnFiber(@TgFailRunnerWorker, nil);
  RunSchedulerMC(4);
  Elapsed := MonotonicNowNs() - Started;
  AssertEquals('Wait reported failure', 0, GTgResult);
  AssertEquals('no long child ran to completion', 0, GTgRan);
  AssertEquals('all eight siblings were cancelled', 8, GTgCancelled);
  AssertTrue('siblings did not wait out their 10 s sleep',
    Elapsed < Int64(5000000000));
end;

{ --- deadline cancels stragglers ------------------------------------------ }

procedure TgSlowChild(Arg: Pointer);
begin
  try
    FiberSleep(10000);              { far longer than the group deadline }
    _AtomicAddInt32(@GTgRan, 1);
  except
    on E: EFiberCancelled do
      _AtomicAddInt32(@GTgCancelled, 1);
  end;
end;

procedure TgDeadlineRunnerWorker(Arg: Pointer);
var
  G: TTaskGroup;
  I: Int;
begin
  G := TTaskGroup.Create(20);         { 20 ms deadline }
  try
    for I := 0 to 5 do
      G.Spawn(@TgSlowChild, nil);
    if G.Wait() then
      GTgResult := 1
    else
      GTgResult := 0;
  finally
    G.Free();
  end;
end;

procedure TTaskGroupTests.TestGroup_DeadlineCancelsStragglers;
var
  Started, Elapsed: Int64;
begin
  GTgRan := 0;
  GTgCancelled := 0;
  GTgResult := -1;
  Started := MonotonicNowNs();
  SpawnFiber(@TgDeadlineRunnerWorker, nil);
  RunSchedulerMC(4);
  Elapsed := MonotonicNowNs() - Started;
  AssertEquals('Wait reported deadline failure', 0, GTgResult);
  AssertEquals('no slow child completed', 0, GTgRan);
  AssertEquals('all stragglers cancelled at the deadline', 6, GTgCancelled);
  AssertTrue('the deadline fired well before the 10 s sleeps',
    Elapsed < Int64(5000000000));
end;

{ --- Free joins ------------------------------------------------------------ }

var
  GTgLog: string;

{ Cancelled, it still takes a while to clean up. }
procedure TgTidyChild(Arg: Pointer);
begin
  try
    FiberSleep(10000);
  except
    on E: EFiberCancelled do
    begin
      FiberYield();
      FiberYield();
      GTgLog := GTgLog + 'tidied ';
    end;
  end;
end;

procedure TgFreeRunner(Arg: Pointer);
var
  G: TTaskGroup;
begin
  G := TTaskGroup.Create(0);
  G.Spawn(@TgTidyChild, nil);
  FiberYield();
  G.Free();
  GTgLog := GTgLog + 'freed ';
end;

procedure TTaskGroupTests.TestGroup_FreeWaitsForStragglers;
begin
  GTgLog := '';
  SpawnFiber(@TgFreeRunner, nil);
  RunScheduler();
  ResetScheduler();
  AssertEquals('Free returned after the child had ended', 'tidied freed ',
    GTgLog);
end;

procedure TgLateSpawnRunner(Arg: Pointer);
var
  G: TTaskGroup;
begin
  G := TTaskGroup.Create(0);
  G.Spawn(@TgFailingChild, nil);
  G.Wait();
  G.Spawn(@TgLongChild, nil);
  G.Wait();
  G.Free();
end;

procedure TTaskGroupTests.TestGroup_SpawnAfterCancelIsCancelled;
var
  Started: Int64;
begin
  GTgRan := 0;
  GTgCancelled := 0;
  Started := MonotonicNowNs();
  SpawnFiber(@TgLateSpawnRunner, nil);
  RunScheduler();
  ResetScheduler();
  AssertEquals('the late child was cancelled', 1, GTgCancelled);
  AssertTrue('it did not sleep its 10 s out',
    MonotonicNowNs() - Started < Int64(5000000000));
end;

procedure TgTinyChild(Arg: Pointer);
begin
  _AtomicAddInt32(@GTgRan, 1);
end;

procedure TgOneShortGroup(AStep: Int);
var
  G: TTaskGroup;
  I: Int;
begin
  G := TTaskGroup.Create(20000);
  try
    for I := 0 to 3 do
      G.Spawn(@TgTinyChild, nil);
    G.Spawn(procedure
      begin
        _AtomicAddInt32(@GTgRan, AStep);
      end);
    if not G.Wait() then
      _AtomicAddInt32(@GTgCancelled, 1);
  finally
    G.Free();
  end;
end;

procedure TgManyRunner(Arg: Pointer);
var
  I: Int;
begin
  for I := 1 to 500 do
    TgOneShortGroup(1);
end;

procedure TgNap;
begin
  FiberSleep(20);
end;

procedure TgRaiseWithGroup;
var
  G: TTaskGroup;
begin
  G := TTaskGroup.Create(0);
  G.Spawn(procedure begin
    try
      TgNap();
    except
      on E: EFiberCancelled do
        FiberYield();
    end;
  end);
  FiberYield();
  raise Exception.Create('with a group');
end;

procedure TgUnwindRunner(Arg: Pointer);
var
  I: Int;
begin
  for I := 1 to 200 do
    try
      TgRaiseWithGroup();
    except
      on E: Exception do
        if E.Message = 'with a group' then
          _AtomicAddInt32(@GTgRan, 1);
    end;
end;

procedure TTaskGroupTests.TestGroup_ReleasedWhileUnwinding;
var
  I: Int;
begin
  GTgRan := 0;
  for I := 1 to 16 do
    SpawnFiber(@TgUnwindRunner, nil);
  RunSchedulerMC(4);
  AssertEquals('every exception arrived', 16 * 200, GTgRan);
end;

procedure TgOwnedByChild;
var
  G: TTaskGroup;
begin
  { its watchdog must go with it, too }
  G := TTaskGroup.Create(5000);
  G.Spawn(procedure
    begin
      G.Spawn(procedure begin FiberSleep(5000); end);
      FiberSleep(1);
      _AtomicAddInt32(@GTgRan, 1);
    end);
end;

procedure TgOwnedByChildRunner(Arg: Pointer);
begin
  TgOwnedByChild();
  _AtomicAddInt32(@GTgRan, 1);
end;

procedure TTaskGroupTests.TestGroup_LastReferenceInAChild;
var
  Started: Int64;
begin
  GTgRan := 0;
  Started := MonotonicNowNs();
  SpawnFiber(@TgOwnedByChildRunner, nil);
  RunScheduler();
  AssertEquals('the child and its spawner ended', 2, GTgRan);
  AssertTrue('the other child was cancelled',
    MonotonicNowNs() - Started < Int64(4000000000));
end;

type
  TTgRaising = class
    destructor Destroy; override;
  end;

destructor TTgRaising.Destroy;
begin
  raise Exception.Create('capture');
end;

procedure TgSpawnCapture(G: TTaskGroup);
var
  C: TTgRaising;
begin
  C := TTgRaising.Create();
  G.Spawn(procedure begin if C <> nil then _AtomicAddInt32(@GTgRan, 1); end);
end;

procedure TgRaisingCaptureRunner(Arg: Pointer);
var
  G: TTaskGroup;
begin
  G := TTaskGroup.Create(0);
  TgSpawnCapture(G);
  if not G.Wait() and (G.FailMessage = 'capture') then
    GTgResult := 1;
end;

procedure TTaskGroupTests.TestGroup_RaisingCapture;
begin
  GTgRan := 0;
  GTgResult := -1;
  SpawnFiber(@TgRaisingCaptureRunner, nil);
  RunScheduler();
  AssertEquals('the body ran', 1, GTgRan);
  AssertEquals('the group failed with the exception', 1, GTgResult);
end;

procedure TTaskGroupTests.TestGroup_ManyShortGroupsWithDeadline;
var
  I: Int;
  Started: Int64;
begin
  GTgRan := 0;
  GTgCancelled := 0;
  Started := MonotonicNowNs();
  for I := 1 to 8 do
    SpawnFiber(@TgManyRunner, nil);
  RunSchedulerMC(4);
  AssertEquals('every child ran', 8 * 500 * 5, GTgRan);
  AssertEquals('no group failed', 0, GTgCancelled);
  AssertTrue('no watchdog held the run back',
    MonotonicNowNs() - Started < Int64(15000000000));
end;

initialization
  RegisterTest(TTaskGroupTests);

end.
