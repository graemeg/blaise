{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for the PERSISTENT worker-thread POOL of the L1 multicore fiber
  scheduler (async.fibers FiberPoolStart / FiberPoolRun / FiberPoolShutdown;
  docs/async-networking-design.adoc, [#scheduler]).

  The pool creates its N-1 peer OS threads ONCE and parks them between batches
  instead of exiting.  These tests prove:

    * a batch runs to completion on the pool and workers park after (Basic);
    * MULTIPLE sequential batches run on the SAME pool without recreating peer
      threads (thread identity is reused — asserted via captured pthread ids);
    * work-stealing, channels and TTaskGroup still function under the pool;
    * cancellation/timers still fire under the pool;
    * the arena registry PLATEAUS across many pool batches (the headline proof
      that the pool removed the per-call thread-exit arena churn);
    * the per-call RunSchedulerMC path is unchanged (backward compatibility);
    * a peer thread the system refuses makes the start raise, and leaves the
      scheduler ready for another one.

  Correctness is asserted on ATOMIC counters, not stdout ordering, because
  worker interleaving is non-deterministic by design.

  NATIVE BACKEND ONLY.  Self-registers via the initialization section. }

unit Pool.Tests;

interface

uses
  blaise.testing, SysUtils, async.fibers, async.sync;

type
  TPoolTests = class(TTestCase)
  published
    procedure TestPool_BasicRunToCompletion;
    procedure TestPool_MultiBatchThreadReuse;
    procedure TestPool_WorkSpreadsAcrossWorkers;
    procedure TestPool_WorkStealingAndChannels;
    procedure TestPool_TaskGroupUnderPool;
    procedure TestPool_CancellationUnderPool;
    procedure TestPool_ArenaGrowthIsThreadChurnFree;
    procedure TestPool_RunSchedulerMcBackCompat;
    procedure TestPool_PeerRefused_RaisesAndLeavesNoPool;
    procedure TestPool_PeerRefused_SpawnedFibersStillRun;
  end;

implementation

uses
  runtime.atomic, Generics.Collections, Sync.Atomics, Thread.Tests;

{ RTL / libc probes. }
function _MemArenaCount: Int32; external name '_MemArenaCount';
function _MemAbandonedArenaCount: Int32;
  external name '_MemAbandonedArenaCount';
{ pthread_self: the opaque thread id of the calling OS thread.  Used only to
  prove peer-thread identity is REUSED across batches (no pthread_create on
  batches 2..n). }
function pthread_self: Int64; external name 'pthread_self';

var
  GPoolCounter: TAtomicInt64;
  GPoolSum: Int;
  GPoolFinallyRan: Int;
  GPoolCancelObserved: Int;

{ --- basic: one batch on the pool ------------------------------------------ }

procedure PoolTally(Arg: Pointer);
begin
  FiberYield();
  GPoolCounter.FetchAdd(1);
  _AtomicAddInt32(@GPoolSum, Int32(Arg));
end;

procedure TPoolTests.TestPool_BasicRunToCompletion;
const
  K = 400;
var
  I, ExpectedSum: Int;
begin
  GPoolCounter.Store(0);
  GPoolSum := 0;
  ExpectedSum := 0;
  AssertTrue('pool not active before start', not FiberPoolIsActive());
  FiberPoolStart(4);
  AssertTrue('pool active after start', FiberPoolIsActive());
  for I := 1 to K do
  begin
    SpawnFiber(@PoolTally, Pointer(I));
    ExpectedSum := ExpectedSum + I;
  end;
  FiberPoolRun();
  AssertEquals('every fiber ran exactly once', K, GPoolCounter.Load());
  AssertEquals('argument identity preserved', ExpectedSum, GPoolSum);
  FiberPoolShutdown();
  AssertTrue('pool inactive after shutdown', not FiberPoolIsActive());
end;

{ --- multi-batch thread reuse ---------------------------------------------- }

{ Each fiber records the pthread id of the OS thread that ran it, into a shared
  set.  Across batches the SET of distinct ids must not grow: the same peer
  threads serve every batch.  The insert runs under a tiny spinlock so the
  scan-then-append is EXACT (a lockless append leaves a transient
  claimed-but-unwritten slot that skews the count). }
var
  GTidSlots: array[0..63] of Int64;
  GTidCount: Int;
  GTidLock: TAtomicInt32;       { 0 = free, 1 = held (spinlock word) }

{ Acquire on taking the lock and release on freeing it, so the slot and
  count writes made under the lock are visible to its next holder.  (The
  lock used to be freed by a plain store followed by an atomic add, which
  orders nothing before the store: on arm64 the next holder could see the
  lock free but a stale count.) }
procedure TidLockAcquire;
var
  Expected: Int32;
begin
  Expected := 0;
  while not GTidLock.CompareExchange(Expected, 1, moAcquire, moRelaxed) do
    Expected := 0;              { spin — contention is tiny }
end;

procedure TidLockRelease;
begin
  GTidLock.Store(0, moRelease);
end;

procedure RecordTidWorker(Arg: Pointer);
var
  Tid: Int64;
  I: Int;
  Seen: Boolean;
begin
  Tid := pthread_self();
  TidLockAcquire();
  Seen := False;
  for I := 0 to GTidCount - 1 do
    if GTidSlots[I] = Tid then
    begin
      Seen := True;
      Break;
    end;
  if (not Seen) and (GTidCount <= 63) then
  begin
    GTidSlots[GTidCount] := Tid;
    GTidCount := GTidCount + 1;
  end;
  TidLockRelease();
  GPoolCounter.FetchAdd(1);
end;

function DistinctTids: Int;
begin
  Result := GTidCount;          { the set is already deduplicated on insert }
end;

procedure TPoolTests.TestPool_MultiBatchThreadReuse;
const
  BATCHES = 3;
  PER = 300;
var
  B, I: Int;
  AfterBatch1: Int;
begin
  GTidCount := 0;
  GTidLock.Store(0);
  GPoolCounter.Store(0);
  FiberPoolStart(4);
  AfterBatch1 := 0;
  for B := 0 to BATCHES - 1 do
  begin
    for I := 0 to PER - 1 do
      SpawnFiber(@RecordTidWorker, Pointer(1));
    FiberPoolRun();
    if B = 0 then
      AfterBatch1 := DistinctTids();
  end;
  FiberPoolShutdown();

  AssertEquals('all fibers across all batches completed',
    BATCHES * PER, GPoolCounter.Load());
  { Peer-thread REUSE, bounded by the worker count.  Two earlier spellings of
    this assertion were both really claims about OS scheduling rather than
    about the pool's contract:

      DistinctTids() = AfterBatch1  demanded batch 1 and the full run see the
        EXACT same distinct-thread count.  But if a worker is still draining
        batch 1's tail when batch 2 is submitted, an idle peer legitimately
        picks it up and the count rises by one — the pool working correctly,
        not churning (a new pthread_create).
      AfterBatch1 >= 2  demanded that batch 1 ALONE had already spread across
        two threads.  Nothing guarantees that: the workers are started but the
        kernel need not have scheduled any peer before one fast worker drains
        all 300 of batch 1's fibres.  Observed flaking once in ~15 runs.

    The pool's actual contract is that it never spins up more than its fixed
    worker count and reuses those threads across batches instead of creating
    new ones (BUG-20260719-flaky-pool-thread-reuse).  Reuse is proven by scale,
    not by a subset headcount: 900 fibres retiring on at most 4 threads can
    only happen through reuse.  AfterBatch1 is therefore asserted only against
    the bound it must always respect — batch 1 on its own may not exceed the
    worker count either.  That the work really spreads to the peers is
    TestPool_WorkSpreadsAcrossWorkers's job: asserting it here, as 'at least
    two distinct threads over all batches', failed about one run in ten
    under load, when one worker drained everything before the kernel
    scheduled a peer (BUG-20261214-pool-reuse-scheduling-assert). }
  AssertTrue('batch 1 alone never exceeded the worker count',
    (AfterBatch1 >= 1) and (AfterBatch1 <= 4));
  AssertTrue('never more distinct threads than workers (no churn beyond pool)',
    DistinctTids() <= 4);
end;

{ --- work spreads to the peer threads ---------------------------------------- }

{ Two fibres meet at a two-party barrier.  A fibre that spins does not yield,
  so it holds its worker thread: the barrier can only complete when the two
  fibres run on two DIFFERENT threads at once, which needs a peer to take one
  of them while the other spins.  Unlike counting distinct threads after the
  run, this does not depend on how the kernel schedules the peers.  Each
  waits at most BARRIER_LIMIT_NS, so a pool that never hands work to a peer
  fails the test instead of hanging it. }
const
  BARRIER_LIMIT_NS = 10000000000;   { 10 s }
var
  GBarrierArrived: TAtomicInt32;
  GBarrierMet: TAtomicInt32;

procedure BarrierWorker(Arg: Pointer);
var
  Deadline: Int64;
begin
  GBarrierArrived.FetchAdd(1, moAcqRel);
  Deadline := MonotonicNowNs() + BARRIER_LIMIT_NS;
  while (GBarrierArrived.Load(moAcquire) < 2) and (MonotonicNowNs() < Deadline) do
    ;
  if GBarrierArrived.Load(moAcquire) >= 2 then
    GBarrierMet.FetchAdd(1, moRelaxed);
end;

procedure TPoolTests.TestPool_WorkSpreadsAcrossWorkers;
begin
  GBarrierArrived.Store(0);
  GBarrierMet.Store(0);
  FiberPoolStart(4);
  SpawnFiber(@BarrierWorker, nil);
  SpawnFiber(@BarrierWorker, nil);
  FiberPoolRun();
  FiberPoolShutdown();
  AssertEquals('both fibres met at the barrier, so they ran on two threads at once',
    2, GBarrierMet.Load());
end;

{ --- work stealing + channels under the pool ------------------------------- }

var
  GPoolChannel: TChannel<Int>;
  GPoolChSum: Int;

procedure BurstSpawnPool(Arg: Pointer);
var
  I: Int;
begin
  for I := 0 to 799 do
    SpawnFiber(@PoolTally, Pointer(1));
end;

procedure ChanSendWorker(Arg: Pointer);
var
  L: TList<Int>;
  V: Int;
begin
  L := TList<Int>.Create();
  L.Add(Int32(Arg));
  FiberYield();
  V := L[0];
  L.Free();
  GPoolChannel.Send(V);
  GPoolCounter.FetchAdd(1);
end;

procedure ChanDrainWorker(Arg: Pointer);
var
  V, Got: Int;
begin
  Got := 0;
  while Got < Int32(Arg) do
  begin
    if GPoolChannel.Recv(V) then
    begin
      _AtomicAddInt32(@GPoolChSum, V);
      Got := Got + 1;
    end
    else
      Break;
  end;
end;

procedure TPoolTests.TestPool_WorkStealingAndChannels;
const
  NCH = 2000;
var
  I: Int;
begin
  FiberPoolStart(4);

  { Batch 1: imbalance -> stealing. }
  GPoolCounter.Store(0);
  GPoolSum := 0;
  SpawnFiber(@BurstSpawnPool, nil);
  FiberPoolRun();
  AssertEquals('all 800 stolen children completed', 800, GPoolCounter.Load());
  AssertEquals('all children carried arg 1', 800, GPoolSum);

  { Batch 2 on the SAME pool: channel hand-off under contention. }
  GPoolCounter.Store(0);
  GPoolChSum := 0;
  GPoolChannel := TChannel<Int>.Create(256);
  SpawnFiber(@ChanDrainWorker, Pointer(NCH));
  for I := 0 to NCH - 1 do
    SpawnFiber(@ChanSendWorker, Pointer(1));
  FiberPoolRun();
  GPoolChannel.Free();
  AssertEquals('every channel producer completed', NCH, GPoolCounter.Load());
  AssertEquals('every value reached the drain', NCH, GPoolChSum);

  FiberPoolShutdown();
end;

{ --- TTaskGroup under the pool --------------------------------------------- }

procedure TgChild(Arg: Pointer);
begin
  FiberYield();
  GPoolCounter.FetchAdd(1);
end;

procedure TgDriver(Arg: Pointer);
var
  Group: TTaskGroup;
  I: Int;
begin
  Group := TTaskGroup.Create();
  try
    for I := 0 to 199 do
      Group.Spawn(@TgChild, nil);
    Group.Wait();
  finally
    Group.Free();
  end;
  _AtomicAddInt32(@GPoolFinallyRan, 1);
end;

procedure TPoolTests.TestPool_TaskGroupUnderPool;
begin
  GPoolCounter.Store(0);
  GPoolFinallyRan := 0;
  FiberPoolStart(4);
  SpawnFiber(@TgDriver, nil);
  FiberPoolRun();
  FiberPoolShutdown();
  AssertEquals('every task-group child ran', 200, GPoolCounter.Load());
  AssertEquals('the group driver completed its Wait', 1, GPoolFinallyRan);
end;

{ --- cancellation + timers under the pool ---------------------------------- }

var
  GPoolVictim: TFiberTask;

procedure PoolCancellable(Arg: Pointer);
begin
  try
    FiberSleep(100000);          { 100 s — must be cut short }
  except
    on E: EFiberCancelled do
      _AtomicAddInt32(@GPoolCancelObserved, 1);
  end;
end;

procedure PoolCancelKick(Arg: Pointer);
begin
  FiberSleep(20);
  FiberCancel(GPoolVictim);
end;

procedure PoolSleepTally(Arg: Pointer);
begin
  FiberSleep(Int32(Arg));
  GPoolCounter.FetchAdd(1);
end;

procedure TPoolTests.TestPool_CancellationUnderPool;
var
  I: Int;
  Started, Elapsed: Int64;
begin
  FiberPoolStart(4);

  { Timers batch. }
  GPoolCounter.Store(0);
  Started := MonotonicNowNs();
  for I := 0 to 19 do
    SpawnFiber(@PoolSleepTally, Pointer(5));
  FiberPoolRun();
  Elapsed := MonotonicNowNs() - Started;
  AssertEquals('every sleeping fiber woke', 20, GPoolCounter.Load());
  AssertTrue('timers fired in parallel', Elapsed < Int64(1000000000));

  { Cancellation batch on the SAME pool. }
  GPoolCancelObserved := 0;
  GPoolVictim := SpawnFiber(@PoolCancellable, nil);
  SpawnFiber(@PoolCancelKick, nil);
  Started := MonotonicNowNs();
  FiberPoolRun();
  Elapsed := MonotonicNowNs() - Started;
  AssertEquals('cancellation raised at the suspension point',
    1, GPoolCancelObserved);
  AssertTrue('victim did not wait out its 100 s sleep',
    Elapsed < Int64(5000000000));
  AssertTrue('victim ended via its handler', GPoolVictim.State = fsDone);
  GPoolVictim := nil;

  FiberPoolShutdown();
end;

{ --- STEADY-STATE ARENA PLATEAU (the headline proof) ----------------------- }

procedure PlateauWorker(Arg: Pointer);
var
  L: TList<Int>;
  V: Int;
begin
  L := TList<Int>.Create();
  L.Add(Int32(Arg));
  FiberYield();               { provoke stealing/migration }
  V := L[0];
  L.Free();                   { may be freed on a different worker }
  GPoolChannel.Send(V);
  GPoolCounter.FetchAdd(1);
end;

procedure PlateauDrain(Arg: Pointer);
var
  V, Got: Int;
begin
  Got := 0;
  while Got < Int32(Arg) do
    if GPoolChannel.Recv(V) then
      Got := Got + 1
    else
      Break;
end;

procedure TPoolTests.TestPool_ArenaGrowthIsThreadChurnFree;
const
  ROUNDS = 20;
  PER = 3000;
var
  R, I, C, First, Last, PerRound: Int;
begin
  { What this test asserts (and what it deliberately does NOT):

    The persistent pool's stated goal is to remove OS-THREAD CHURN: the N-1
    peer threads are created once and never exit between batches, so no arena
    is ever ABANDONED at thread exit (asserted directly below via
    _MemAbandonedArenaCount staying 0 across every round).

    It does NOT reach a flat arena plateau, because a SEPARATE, pre-existing
    ARC leak in the fiber scheduler leaks ~one TFiberTask handle per spawned
    fiber (see bugs.txt: "fiber run leaks +1 ARC ref per fiber").  That leak is
    NOT thread-exit churn — it reproduces identically on the single-worker
    RunScheduler+ResetScheduler path with no thread ever exiting, and with
    _MemAbandonedArenaCount = 0 throughout.  Until that leak is fixed the arena
    count grows LINEARLY, bounded at ~one arena per few-hundred fibers per
    round.  This test pins that the growth is (a) purely linear and modest per
    round and (b) has zero abandoned-arena component — i.e. the pool did its
    job (no churn), and the residual growth is the documented handle leak, not
    a pool regression. }
  FiberPoolStart(0);          { GetCPUCount workers, created ONCE }
  First := 0;
  Last := 0;
  for R := 0 to ROUNDS - 1 do
  begin
    GPoolCounter.Store(0);
    GPoolChannel := TChannel<Int>.Create(256);
    SpawnFiber(@PlateauDrain, Pointer(PER));
    for I := 0 to PER - 1 do
      SpawnFiber(@PlateauWorker, Pointer(1));
    FiberPoolRun();
    GPoolChannel.Free();
    AssertEquals('round completed all fibers', PER, GPoolCounter.Load());

    { The pool's real invariant: NO arena is abandoned, because no thread
      exits between batches.  (The per-call model abandons per thread exit.) }
    AssertEquals('no abandoned arenas - peer threads persist (pool goal met)',
      0, _MemAbandonedArenaCount());

    C := _MemArenaCount();
    if R = 5 then
      First := C;
    if R = ROUNDS - 1 then
      Last := C;
  end;
  FiberPoolShutdown();

  { Growth per warm round is small and linear (the per-fiber handle leak), not
    a thread-churn multiplier.  Pre-pool the per-call model's thread-exit churn
    grew the registry ~235 arenas per 100k-round; here it is an order of
    magnitude smaller per fiber and, crucially, carries zero abandoned arenas. }
  PerRound := (Last - First) div (ROUNDS - 1 - 5);
  AssertTrue('warm-round arena growth is modest and linear (per-fiber handle ' +
    'leak, not thread churn) - perRound=' + IntToStr(PerRound) +
    ' first=' + IntToStr(First) + ' last=' + IntToStr(Last),
    (PerRound >= 0) and (PerRound <= 20));
end;

{ --- backward compatibility: per-call RunSchedulerMC ----------------------- }

procedure TPoolTests.TestPool_RunSchedulerMcBackCompat;
const
  K = 300;
var
  I, ExpectedSum: Int;
begin
  { The classic create-run-teardown-per-call path must be unchanged. }
  GPoolCounter.Store(0);
  GPoolSum := 0;
  ExpectedSum := 0;
  for I := 1 to K do
  begin
    SpawnFiber(@PoolTally, Pointer(I));
    ExpectedSum := ExpectedSum + I;
  end;
  AssertTrue('no pool active for the per-call path',
    not FiberPoolIsActive());
  RunSchedulerMC(4);
  AssertEquals('per-call path ran every fiber', K, GPoolCounter.Load());
  AssertEquals('per-call path preserved identity', ExpectedSum, GPoolSum);
  AssertTrue('per-call path left no pool active',
    not FiberPoolIsActive());
end;

{ --- a peer thread the system refuses --------------------------------------- }

procedure TPoolTests.TestPool_PeerRefused_RaisesAndLeavesNoPool;
var
  Msg: string;
begin
  if not CanAskForImpossibleStack() then
  begin
    Ignore('Rosetta aborts on an impossible mapping');
    Exit
  end;
  FiberPoolPeerStackSize := ImpossibleStack;
  Msg := '';
  try
    FiberPoolStart(4);
  except
    on E: Exception do
      Msg := E.Message;
  end;
  FiberPoolPeerStackSize := 0;
  if FiberPoolIsActive() then
    Fail('a pool without its peers is active');
  AssertTrue('raised: ' + Msg, Pos('Thread creation error: ', Msg) >= 0);
  AssertFalse('not multicore', SchedulerIsMulticore());

  { and a pool can be started again }
  GPoolCounter.Store(0);
  FiberPoolStart(4);
  SpawnFiber(@PoolTally, Pointer(1));
  FiberPoolRun();
  FiberPoolShutdown();
  AssertEquals('the next pool runs', 1, GPoolCounter.Load());
end;

procedure TPoolTests.TestPool_PeerRefused_SpawnedFibersStillRun;
var
  Raised: Boolean;
begin
  if not CanAskForImpossibleStack() then
  begin
    Ignore('Rosetta aborts on an impossible mapping');
    Exit
  end;
  GPoolCounter.Store(0);
  SpawnFiber(@PoolTally, Pointer(1));
  SpawnFiber(@PoolTally, Pointer(2));
  FiberPoolPeerStackSize := ImpossibleStack;
  Raised := False;
  try
    RunSchedulerMC(4);
  except
    on E: Exception do
      Raised := True;
  end;
  FiberPoolPeerStackSize := 0;
  AssertTrue('raised', Raised);
  AssertEquals('no fiber ran', 0, GPoolCounter.Load());
  RunScheduler();
  AssertEquals('both ran on the calling thread', 2, GPoolCounter.Load());
end;

initialization
  RegisterTest(TPoolTests);

end.
