{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit async.sync;

// L1 of the fiber runtime (docs/async-networking-design.adoc, [#scheduler],
// "Fiber-aware synchronisation"): primitives that PARK the fiber, not the OS
// thread.  A raw pthread_mutex held across a fiber suspension would block the
// whole worker (and every other fiber on it) — a deadlock-class bug.  These
// objects instead suspend the fiber via the scheduler's park/resume seam
// (async.fibers FiberParkCurrent / FiberResume) and never hold an OS lock
// across a suspension.
//
//   * TFiberMutex      — mutual exclusion between fibers.
//   * TFiberEvent      — a one-to-many signal (manual- or auto-reset).
//   * TFiberWaitGroup  — join on a dynamic set of fibers (Add/Done/Wait).
//   * TChannel<T>      — a Go-style bounded/unbounded hand-off channel.
//
// Each object uses a BRIEF, non-suspending pthread_mutex to protect its own
// state + waiter list; the design explicitly permits that ("brief,
// non-suspending critical sections may still use a raw pthread mutex").
//
// A wait ends only when it is GRANTED: the waiting fiber queues a TFiberWaiter
// under the lock and parks until a waker has taken that entry off the list and
// marked it.  Being resumed is not enough, since a fiber may be resumed
// without cause (see FiberParkCurrent).  A cancelled fiber takes its own entry
// off the list before it raises, and until it has run to do so a waker passes
// it over, so nothing is ever granted to a fiber that has gone or is about to
// go.  One that was granted first keeps what it got, and observes the
// cancellation at its next suspension point.
//
// NATIVE BACKEND ONLY (async.fibers pulls in the inline-asm context leaf).

interface

uses
  SysUtils, generics.collections, async.fibers, async.fibers.context;

type
  { One fiber's wait.  Owned by the waiting fiber, which stays in
    TWaitList.Park until the entry is off the list. }
  TFiberWaiter = class
  public
    Task: TFiberTask;
    Granted: Boolean;             { a waker ended the wait }
    Shielded: Boolean;            { cancellation does not end the wait }
    [Unretained] Prev: TFiberWaiter;
    [Unretained] Next: TFiberWaiter;
  end;

  { The fibers waiting on one object, first come first served.  Every call is
    made with the owning object's lock held. }
  TWaitList = class
  private
    [Unretained] FHead: TFiberWaiter;
    [Unretained] FTail: TFiberWaiter;
    procedure Unlink(AWaiter: TFiberWaiter);
  public
    { Queue AWaiter for the current fiber and park until it is granted.  AMtx
      is the owner's lock: held on entry, released on return.  A fiber
      cancelled before its grant leaves the list and raises EFiberCancelled,
      unless AShielded: then it waits on.  Must be called from a fiber. }
    procedure Park(AMtx: Pointer; AWaiter: TFiberWaiter;
      AShielded: Boolean = False);
    { Grant the first waiter that is not cancelled and take it off the list;
      nil when there is none.  The caller resumes its Task once it has
      released the lock, and must read Task before that: afterwards the entry
      may be gone. }
    function Grant: TFiberWaiter;
    { Grant every waiter that is not cancelled, adding the fibers to resume
      to ATasks. }
    procedure GrantAll(ATasks: TList<TFiberTask>);
  end;

  { Fiber-aware mutual exclusion.  Lock parks the fiber when the mutex is held;
    Unlock resumes the next waiter.  NOT recursive. }
  TFiberMutex = class
  private
    FMtx: array[0..7] of Int64;   { pthread_mutex_t buffer (state guard) }
    FHeld: Boolean;
    FWaiters: TWaitList;
  public
    constructor Create;
    destructor Destroy; override;
    procedure Lock;
    procedure Unlock;
  end;

  { Fiber-aware event.  Wait parks until Signal.  With auto-reset, Signal wakes
    exactly one waiter and the event stays unset; otherwise Signal wakes all
    current waiters and latches set (Wait then returns immediately until
    Reset). }
  TFiberEvent = class
  private
    FMtx: array[0..7] of Int64;
    FSet: Boolean;
    FAutoReset: Boolean;
    FWaiters: TWaitList;
  public
    constructor Create(AAutoReset: Boolean = False);
    destructor Destroy; override;
    procedure Wait;
    procedure Signal;
    procedure Reset;
  end;

  { Fiber-aware wait group (Go sync.WaitGroup / a latch).  Add raises the
    counter, Done lowers it, Wait parks until it reaches zero. }
  TFiberWaitGroup = class
  private
    FMtx: array[0..7] of Int64;
    FCount: Int;
    FWaiters: TWaitList;
  public
    constructor Create;
    destructor Destroy; override;
    procedure Add(ADelta: Int);
    procedure Done;
    procedure Wait;
  end;

  { Structured-concurrency nursery (design [#scheduler-cancellation]).  Owns a
    dynamic set of child fibers; Wait joins them all, cancelling every child on
    the first failure or when the optional deadline elapses; Free cancels any
    stragglers and waits for them, so no child outlives the group or what its
    body borrowed from the fiber that spawned it.

    Spawn takes a closure, or a plain procedure + an untyped Pointer argument
    like SpawnFiber.  Intended use (30 s deadline, 0 = none):

      Group := TTaskGroup.Create(30000);
      try
        for I := 0 to N - 1 do
          Group.Spawn(AtFireOne, IntPtr I);
        Group.Wait;
      finally
        Group.Free;
      end;

    Must be driven from inside a fiber (it parks the caller in Wait). }
  { Closure-typed child entry for the anonymous-method Spawn overload
    (docs/anonymous-methods-design.adoc, Phase 7).  The closure's environment
    lives on the heap, so a loop that spawns with a BLOCK-SCOPED var captures
    a distinct per-iteration value; capturing the routine-level loop variable
    shares one env and every child observes its final value (the documented
    trap). }
  TSpawnProc = reference to procedure;

  TGroupState = class;   { forward: TGroupChild refers to it }

  { One child of a group: its body, and its place in the group's list.  The
    child's fiber owns it (the fiber's closure holds it), so it goes when the
    child is done. }
  TGroupChild = class
  public
    State: TGroupState;
    Task: TFiberTask;
    Body: TSpawnProc;                { the closure child, or }
    Proc: TFiberProc;                { the plain-procedure child }
    Arg: Pointer;
    [Unretained] Prev: TGroupChild;
    [Unretained] Next: TGroupChild;
    procedure Run;
  end;

  { What a group shares with its children and its watchdog, which run on
    other threads.  Each owns a reference: a fiber that has just woken the
    group's Destroy is still inside a method of this object, which must
    therefore not go with the group. }
  TGroupState = class
  private
    FMtx: array[0..7] of Int64;
    [Unretained] FFirstChild: TGroupChild;   { the children not yet finished }
    FRemaining: Int;              { how many }
    FWaiters: TWaitList;          { fibers waiting for the children }
    FDeadlineMs: Int64;           { 0 = no deadline }
    FDeadlineTask: TFiberTask;    { the deadline watchdog fiber, or nil }
    FWatching: Boolean;           { the watchdog has not ended yet }
    FWatchWaiters: TWaitList;     { Destroy, waiting for the watchdog }
    FFailed: Boolean;
    FFailMessage: string;
    FCancelling: Boolean;
    function SpawnChild(AChild: TGroupChild): TFiberTask;
    procedure ChildFinished(AChild: TGroupChild);
    procedure Fail(const AMsg: string);
    procedure CancelAll;
    procedure SpawnWatchdog;
    procedure WatchDeadline;
    procedure StopWatchdog;
    function Wait: Boolean;
    function InChild: Boolean;
    { Cancel whatever still runs and wait for it. }
    procedure Finish;
  public
    constructor Create(ADeadlineMs: Int64);
    destructor Destroy; override;
  end;

  TTaskGroup = class
  private
    FState: TGroupState;
    function GetFailed: Boolean;
    function GetFailMessage: string;
  public
    constructor Create(ADeadlineMs: Int64 = 0);
    destructor Destroy; override;
    { Spawn a child fiber running AProc(AArg) under this group.  A child
      spawned after the group was cancelled is cancelled at once. }
    function Spawn(AProc: TFiberProc; AArg: Pointer): TFiberTask; overload;
    { Spawn a child fiber running the closure AProc under this group.  The
      closure (and its captured environment) is kept alive until the child
      has finished. }
    function Spawn(AProc: TSpawnProc): TFiberTask; overload;
    { Park until every child has finished, or cancel all children on the first
      failure or when the deadline elapses, then return.  Returns True if all
      children completed successfully, False if any failed or the deadline
      fired. }
    function Wait: Boolean;
    { True once a child failed (message in FailMessage) or the deadline fired. }
    property Failed: Boolean read GetFailed;
    property FailMessage: string read GetFailMessage;
  end;

  { A fiber waiting in a channel.  A sender's entry carries the value it
    sends; a receiver's entry is given the value it gets. }
  TChannelWaiter<T> = class(TFiberWaiter)
  public
    Value: T;
    Ok: Boolean;                  { False when the channel was closed instead }
  end;

  { Go-style channel of T.  Send parks when ACapacity values are buffered
    (bounded backpressure), Recv parks when there is nothing to take.  With
    capacity 0 nothing is buffered: Send parks until a receiver takes the
    value.  A capacity of -1 means unbounded (Send never parks).  A value goes
    straight to the fiber that waits for it, so waiting fibers are served in
    the order they came.  Fiber-to-fiber hand-off. }
  TChannel<T> = class
  private
    FMtx: array[0..7] of Int64;
    FBuf: TQueue<T>;
    FCap: Int;                { >= 0 bounded, < 0 unbounded }
    FClosed: Boolean;
    FSenders: TWaitList;          { parked because full }
    FReceivers: TWaitList;        { parked because empty }
  public
    constructor Create(ACapacity: Int = 0);
    destructor Destroy; override;
    { Send AValue, parking while the channel is full.  Returns False if the
      channel is closed, also when that happens while it waits. }
    function Send(const AValue: T): Boolean;
    { Receive into AValue, parking while empty.  Returns False if the channel
      is closed AND drained. }
    function Recv(out AValue: T): Boolean;
    { Close the channel: wakes all parked senders/receivers.  Further Sends
      fail; Recv drains the buffer then fails. }
    procedure Close;
    { The number of values buffered. }
    function Count: Int;
  end;

implementation

uses
  runtime.thread;

{ --- TWaitList ------------------------------------------------------------ }

procedure TWaitList.Unlink(AWaiter: TFiberWaiter);
begin
  if AWaiter.Prev = nil then
    Self.FHead := AWaiter.Next
  else
    AWaiter.Prev.Next := AWaiter.Next;
  if AWaiter.Next = nil then
    Self.FTail := AWaiter.Prev
  else
    AWaiter.Next.Prev := AWaiter.Prev;
  AWaiter.Prev := nil;
  AWaiter.Next := nil;
end;

procedure TWaitList.Park(AMtx: Pointer; AWaiter: TFiberWaiter;
  AShielded: Boolean);
begin
  AWaiter.Task := CurrentFiberTask();
  AWaiter.Shielded := AShielded;
  AWaiter.Prev := Self.FTail;
  if Self.FTail = nil then
    Self.FHead := AWaiter
  else
    Self.FTail.Next := AWaiter;
  Self.FTail := AWaiter;
  while not AWaiter.Granted do
  begin
    if AWaiter.Task.Cancelled and not AShielded then
    begin
      Self.Unlink(AWaiter);
      pthread_mutex_unlock(AMtx);
      raise EFiberCancelled.Create('fiber cancelled');
    end;
    pthread_mutex_unlock(AMtx);
    FiberParkShielded();
    pthread_mutex_lock(AMtx);
  end;
  pthread_mutex_unlock(AMtx);
end;

function TWaitList.Grant: TFiberWaiter;
begin
  { A cancelled waiter has a resume under way: it takes itself off the list
    and raises.  A grant would be lost on it. }
  Result := Self.FHead;
  while (Result <> nil) and Result.Task.Cancelled and not Result.Shielded do
    Result := Result.Next;
  if Result = nil then
    Exit;
  Self.Unlink(Result);
  Result.Granted := True;
end;

procedure TWaitList.GrantAll(ATasks: TList<TFiberTask>);
var
  Waiter: TFiberWaiter;
begin
  Waiter := Self.Grant();
  while Waiter <> nil do
  begin
    ATasks.Add(Waiter.Task);
    Waiter := Self.Grant();
  end;
end;

procedure ResumeAll(ATasks: TList<TFiberTask>);
var
  I: Int;
begin
  for I := 0 to ATasks.Count - 1 do
    FiberResume(ATasks[I]);
end;

{ --- TFiberMutex ---------------------------------------------------------- }

constructor TFiberMutex.Create;
begin
  pthread_mutex_init(@Self.FMtx[0], nil);
  Self.FHeld := False;
  Self.FWaiters := TWaitList.Create();
end;

destructor TFiberMutex.Destroy;
begin
  pthread_mutex_destroy(@Self.FMtx[0]);
  Self.FWaiters.Free();
  inherited Destroy();
end;

procedure TFiberMutex.Lock;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  { Off-scheduler there is nothing to park: treat it as an uncontended
    acquire (single-threaded caller).  This path is not the intended use --
    mutexes are for fiber code. }
  if (not Self.FHeld) or (CurrentFiberTask() = nil) then
  begin
    Self.FHeld := True;
    pthread_mutex_unlock(@Self.FMtx[0]);
    Exit;
  end;
  { Held: Unlock grants the mutex to us (FHeld stays True). }
  Self.FWaiters.Park(@Self.FMtx[0], TFiberWaiter.Create());
end;

procedure TFiberMutex.Unlock;
var
  Waiter: TFiberWaiter;
  Next: TFiberTask;
begin
  Next := nil;
  pthread_mutex_lock(@Self.FMtx[0]);
  { Hand ownership directly to the next waiter, if any. }
  Waiter := Self.FWaiters.Grant();
  if Waiter = nil then
    Self.FHeld := False
  else
    Next := Waiter.Task;
  pthread_mutex_unlock(@Self.FMtx[0]);
  FiberResume(Next);
end;

{ --- TFiberEvent ---------------------------------------------------------- }

constructor TFiberEvent.Create(AAutoReset: Boolean);
begin
  pthread_mutex_init(@Self.FMtx[0], nil);
  Self.FSet := False;
  Self.FAutoReset := AAutoReset;
  Self.FWaiters := TWaitList.Create();
end;

destructor TFiberEvent.Destroy;
begin
  pthread_mutex_destroy(@Self.FMtx[0]);
  Self.FWaiters.Free();
  inherited Destroy();
end;

procedure TFiberEvent.Wait;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  if Self.FSet or (CurrentFiberTask() = nil) then
  begin
    { Auto-reset consumes the signal; manual-reset stays latched. }
    if Self.FAutoReset then
      Self.FSet := False;
    pthread_mutex_unlock(@Self.FMtx[0]);
    Exit;                     { off-scheduler there is nothing to park }
  end;
  Self.FWaiters.Park(@Self.FMtx[0], TFiberWaiter.Create());
end;

procedure TFiberEvent.Signal;
var
  Waiter: TFiberWaiter;
  Woken: TList<TFiberTask>;
begin
  Woken := TList<TFiberTask>.Create();
  pthread_mutex_lock(@Self.FMtx[0]);
  if Self.FAutoReset then
  begin
    { Wake exactly one; if none waiting, latch the signal for the next Wait. }
    Waiter := Self.FWaiters.Grant();
    if Waiter = nil then
      Self.FSet := True
    else
      Woken.Add(Waiter.Task);
  end
  else
  begin
    { Manual-reset: latch set and wake every current waiter. }
    Self.FSet := True;
    Self.FWaiters.GrantAll(Woken);
  end;
  pthread_mutex_unlock(@Self.FMtx[0]);
  ResumeAll(Woken);
end;

procedure TFiberEvent.Reset;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  Self.FSet := False;
  pthread_mutex_unlock(@Self.FMtx[0]);
end;

{ --- TFiberWaitGroup ------------------------------------------------------ }

constructor TFiberWaitGroup.Create;
begin
  pthread_mutex_init(@Self.FMtx[0], nil);
  Self.FCount := 0;
  Self.FWaiters := TWaitList.Create();
end;

destructor TFiberWaitGroup.Destroy;
begin
  pthread_mutex_destroy(@Self.FMtx[0]);
  Self.FWaiters.Free();
  inherited Destroy();
end;

procedure TFiberWaitGroup.Add(ADelta: Int);
var
  Woken: TList<TFiberTask>;
begin
  Woken := TList<TFiberTask>.Create();
  pthread_mutex_lock(@Self.FMtx[0]);
  Self.FCount := Self.FCount + ADelta;
  if Self.FCount <= 0 then
    Self.FWaiters.GrantAll(Woken);
  pthread_mutex_unlock(@Self.FMtx[0]);
  { A woken fiber may free the group: do not touch Self from here on. }
  ResumeAll(Woken);
end;

procedure TFiberWaitGroup.Done;
begin
  Self.Add(-1);
end;

procedure TFiberWaitGroup.Wait;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  if (Self.FCount <= 0) or (CurrentFiberTask() = nil) then
  begin
    pthread_mutex_unlock(@Self.FMtx[0]);
    Exit;
  end;
  Self.FWaiters.Park(@Self.FMtx[0], TFiberWaiter.Create());
end;

{ --- TTaskGroup ----------------------------------------------------------- }

{ The fiber body every child runs: the user's code under a root frame, which
  reports a failure to the group.  A child cancelled via CancelAll unwinds
  through EFiberCancelled here, a (benign) completion, not a failure. }
procedure TGroupChild.Run;
begin
  { blaise-guard: ignore BL-2005 - a cancelled fiber ends here by design. }
  try
    if Self.Body <> nil then
      Self.Body()
    else
      Self.Proc(Self.Arg);
  except
    on E: EFiberCancelled do
      ;   { cancellation is a normal, non-failing end for a child }
    on E: Exception do
      Self.State.Fail(E.Message);
    on E: TObject do      { any object can be raised }
      Self.State.Fail(E.ClassName);
  end;
  { What the closure captured goes before the group is told: the fiber that
    waits may then free what the captures refer to.  A destructor that raises
    here fails the group, as the body would. }
  try
    Self.Body := nil;
  except
    on E: EFiberCancelled do
      ;
    on E: Exception do
      Self.State.Fail(E.Message);
    on E: TObject do
      Self.State.Fail(E.ClassName);
  end;
  Self.State.ChildFinished(Self);
end;

constructor TGroupState.Create(ADeadlineMs: Int64);
begin
  pthread_mutex_init(@Self.FMtx[0], nil);
  Self.FWaiters := TWaitList.Create();
  Self.FWatchWaiters := TWaitList.Create();
  Self.FDeadlineMs := ADeadlineMs;
end;

destructor TGroupState.Destroy;
begin
  pthread_mutex_destroy(@Self.FMtx[0]);
  inherited Destroy();
end;

{ True in the fiber of one of the children, whose body may hold the last
  reference to the group. }
function TGroupState.InChild: Boolean;
var
  Child: TGroupChild;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  Child := Self.FFirstChild;
  while (Child <> nil) and (Child.Task <> CurrentFiberTask()) do
    Child := Child.Next;
  pthread_mutex_unlock(@Self.FMtx[0]);
  Result := Child <> nil;
end;

procedure TGroupState.Finish;
begin
  Self.CancelAll();
  { a child cannot wait for itself: when it lets the group go, the others are
    cancelled and end on their own }
  if (CurrentFiberTask() <> nil) and not Self.InChild() then
  begin
    pthread_mutex_lock(@Self.FMtx[0]);
    if Self.FRemaining > 0 then
      Self.FWaiters.Park(@Self.FMtx[0], TFiberWaiter.Create(), True)
    else
      pthread_mutex_unlock(@Self.FMtx[0]);
    Self.StopWatchdog();
    pthread_mutex_lock(@Self.FMtx[0]);
    if Self.FWatching then
      Self.FWatchWaiters.Park(@Self.FMtx[0], TFiberWaiter.Create(), True)
    else
      pthread_mutex_unlock(@Self.FMtx[0]);
  end
  else
    { it would sleep out the deadline and hold up the scheduler }
    Self.StopWatchdog();
  { A watchdog that never ran would keep this object through its closure. }
  pthread_mutex_lock(@Self.FMtx[0]);
  Self.FDeadlineTask := nil;
  pthread_mutex_unlock(@Self.FMtx[0]);
end;

function TGroupState.SpawnChild(AChild: TGroupChild): TFiberTask;
var
  Entry: TFiberClosure;
  Cancelled: Boolean;
begin
  AChild.State := Self;
  Entry := procedure
    begin
      AChild.Run();
    end;
  { Under the lock, so the child cannot finish before it is on the list. }
  pthread_mutex_lock(@Self.FMtx[0]);
  try
    Result := SpawnFiber(Entry);
    AChild.Task := Result;
    AChild.Next := Self.FFirstChild;
    if Self.FFirstChild <> nil then
      Self.FFirstChild.Prev := AChild;
    Self.FFirstChild := AChild;
    Self.FRemaining := Self.FRemaining + 1;
    Cancelled := Self.FCancelling;
  finally
    pthread_mutex_unlock(@Self.FMtx[0]);
  end;
  if Cancelled then
    FiberCancel(Result);
end;

procedure TGroupState.CancelAll;
var
  I: Int;
  Child: TGroupChild;
  Victims: TList<TFiberTask>;
begin
  Victims := TList<TFiberTask>.Create();
  pthread_mutex_lock(@Self.FMtx[0]);
  if not Self.FCancelling then
  begin
    Self.FCancelling := True;
    Child := Self.FFirstChild;
    while Child <> nil do
    begin
      Victims.Add(Child.Task);
      Child := Child.Next;
    end;
  end;
  pthread_mutex_unlock(@Self.FMtx[0]);
  for I := 0 to Victims.Count - 1 do
    FiberCancel(Victims[I]);
end;

{ Record the group's first failure and cancel its children.  Called by a
  child still on the list or by the watchdog. }
procedure TGroupState.Fail(const AMsg: string);
var
  First: Boolean;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  First := not Self.FFailed and (Self.FRemaining > 0);
  if First then
  begin
    Self.FFailed := True;
    Self.FFailMessage := AMsg;
  end;
  pthread_mutex_unlock(@Self.FMtx[0]);
  if First then
    Self.CancelAll();
end;

{ Take AChild off the list; after the last one, wake whoever waits and retire
  the watchdog so it does not keep the run alive. }
procedure TGroupState.ChildFinished(AChild: TGroupChild);
var
  Watchdog: TFiberTask;
  Woken: TList<TFiberTask>;
begin
  Watchdog := nil;
  Woken := TList<TFiberTask>.Create();
  pthread_mutex_lock(@Self.FMtx[0]);
  if AChild.Prev = nil then
    Self.FFirstChild := AChild.Next
  else
    AChild.Prev.Next := AChild.Next;
  if AChild.Next <> nil then
    AChild.Next.Prev := AChild.Prev;
  Self.FRemaining := Self.FRemaining - 1;
  if Self.FRemaining = 0 then
  begin
    Self.FWaiters.GrantAll(Woken);
    Watchdog := Self.FDeadlineTask;
  end;
  pthread_mutex_unlock(@Self.FMtx[0]);
  FiberCancel(Watchdog);
  ResumeAll(Woken);
end;

{ The deadline watchdog, a fiber but not a counted child: sleep the deadline,
  then fail the group if children are left.  Cancelled (the children finished
  first) it just ends.  Destroy waits for it. }
procedure TGroupState.WatchDeadline;
var
  Woken: TList<TFiberTask>;
begin
  { blaise-guard: ignore BL-2005 - a cancelled fiber ends here by design. }
  try
    FiberSleep(Self.FDeadlineMs);
    Self.Fail('task group deadline elapsed');
  except
    on E: EFiberCancelled do
      ;   { the group finished first and cancelled us }
  end;
  Woken := TList<TFiberTask>.Create();
  pthread_mutex_lock(@Self.FMtx[0]);
  Self.FWatching := False;
  Self.FDeadlineTask := nil;
  Self.FWatchWaiters.GrantAll(Woken);
  pthread_mutex_unlock(@Self.FMtx[0]);
  ResumeAll(Woken);
end;

procedure TGroupState.StopWatchdog;
var
  Watchdog: TFiberTask;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  Watchdog := Self.FDeadlineTask;
  pthread_mutex_unlock(@Self.FMtx[0]);
  FiberCancel(Watchdog);
end;

{ The closure's reference to this object and FDeadlineTask's to the fiber
  form a cycle, which WatchDeadline or Finish ends. }
procedure TGroupState.SpawnWatchdog;
var
  Entry: TFiberClosure;
begin
  Entry := procedure
    begin
      Self.WatchDeadline();
    end;
  Self.FDeadlineTask := SpawnFiber(Entry);
end;

function TGroupState.Wait: Boolean;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  { Off-scheduler there is nothing to park. }
  if (Self.FRemaining = 0) or (CurrentFiberTask() = nil) then
  begin
    Result := not Self.FFailed;
    pthread_mutex_unlock(@Self.FMtx[0]);
    Exit;
  end;
  if (Self.FDeadlineMs > 0) and not Self.FWatching then
  begin
    Self.SpawnWatchdog();
    Self.FWatching := True;
  end;
  Self.FWaiters.Park(@Self.FMtx[0], TFiberWaiter.Create());
  Result := not Self.FFailed;
end;

constructor TTaskGroup.Create(ADeadlineMs: Int64);
begin
  Self.FState := TGroupState.Create(ADeadlineMs);
end;

destructor TTaskGroup.Destroy;
begin
  { A child's body refers to what its spawner owns: cancel whatever still
    runs and wait for it, also in a fiber that was itself cancelled.
    Off-scheduler nothing can be waited for (and nothing runs), nor in a
    child of this group. }
  Self.FState.Finish();
  inherited Destroy();
end;

function TTaskGroup.Spawn(AProc: TFiberProc; AArg: Pointer): TFiberTask;
var
  Child: TGroupChild;
begin
  Child := TGroupChild.Create();
  Child.Proc := AProc;
  Child.Arg := AArg;
  Result := Self.FState.SpawnChild(Child);
end;

function TTaskGroup.Spawn(AProc: TSpawnProc): TFiberTask;
var
  Child: TGroupChild;
begin
  Child := TGroupChild.Create();
  Child.Body := AProc;
  Result := Self.FState.SpawnChild(Child);
end;

function TTaskGroup.Wait: Boolean;
begin
  Result := Self.FState.Wait();
end;

function TTaskGroup.GetFailed: Boolean;
begin
  Result := Self.FState.FFailed;
end;

function TTaskGroup.GetFailMessage: string;
begin
  Result := Self.FState.FFailMessage;
end;

{ --- TChannel<T> ---------------------------------------------------------- }

constructor TChannel<T>.Create(ACapacity: Int);
begin
  pthread_mutex_init(@Self.FMtx[0], nil);
  Self.FBuf := TQueue<T>.Create();
  Self.FCap := ACapacity;
  Self.FClosed := False;
  Self.FSenders := TWaitList.Create();
  Self.FReceivers := TWaitList.Create();
end;

destructor TChannel<T>.Destroy;
begin
  pthread_mutex_destroy(@Self.FMtx[0]);
  Self.FBuf.Free();
  Self.FSenders.Free();
  Self.FReceivers.Free();
  inherited Destroy();
end;

function TChannel<T>.Send(const AValue: T): Boolean;
var
  Waiter: TChannelWaiter<T>;
  Receiver: TFiberTask;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  if Self.FClosed then
  begin
    pthread_mutex_unlock(@Self.FMtx[0]);
    Exit(False);
  end;
  Waiter := TChannelWaiter<T>(Self.FReceivers.Grant());
  if Waiter <> nil then
  begin
    { A receiver waits, so the buffer is empty: hand it the value. }
    Waiter.Value := AValue;
    Waiter.Ok := True;
    Receiver := Waiter.Task;
    pthread_mutex_unlock(@Self.FMtx[0]);
    FiberResume(Receiver);
    Exit(True);
  end;
  { Room to buffer?  Off-scheduler the sender cannot park: buffer anyway
    (degrade to unbounded) so a non-fiber producer does not deadlock. }
  if (Self.FCap < 0) or (Self.FBuf.Count < Self.FCap) or
     (CurrentFiberTask() = nil) then
  begin
    Self.FBuf.Enqueue(AValue);
    pthread_mutex_unlock(@Self.FMtx[0]);
    Exit(True);
  end;
  Waiter := TChannelWaiter<T>.Create();
  Waiter.Value := AValue;
  Self.FSenders.Park(@Self.FMtx[0], Waiter);
  Result := Waiter.Ok;
end;

function TChannel<T>.Recv(out AValue: T): Boolean;
var
  Waiter: TChannelWaiter<T>;
  Sender: TFiberTask;
  HasValue: Boolean;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  HasValue := Self.FBuf.Count > 0;
  if HasValue then
    AValue := Self.FBuf.Dequeue();
  Waiter := TChannelWaiter<T>(Self.FSenders.Grant());
  if Waiter <> nil then
  begin
    { The longest-waiting sender's value moves into the room that made, or,
      when nothing was buffered (capacity 0), straight to us. }
    Waiter.Ok := True;
    Sender := Waiter.Task;
    if HasValue then
      Self.FBuf.Enqueue(Waiter.Value)
    else
      AValue := Waiter.Value;
    pthread_mutex_unlock(@Self.FMtx[0]);
    FiberResume(Sender);
    Exit(True);
  end;
  { Off-scheduler there is nothing to wait on. }
  if HasValue or Self.FClosed or (CurrentFiberTask() = nil) then
  begin
    pthread_mutex_unlock(@Self.FMtx[0]);
    Exit(HasValue);
  end;
  Waiter := TChannelWaiter<T>.Create();
  Self.FReceivers.Park(@Self.FMtx[0], Waiter);
  if Waiter.Ok then
    AValue := Waiter.Value;
  Result := Waiter.Ok;
end;

procedure TChannel<T>.Close;
var
  Woken: TList<TFiberTask>;
  I: Int;
begin
  Woken := TList<TFiberTask>.Create();
  pthread_mutex_lock(@Self.FMtx[0]);
  Self.FClosed := True;
  { Their Ok stays False: nothing was sent or received. }
  Self.FSenders.GrantAll(Woken);
  Self.FReceivers.GrantAll(Woken);
  pthread_mutex_unlock(@Self.FMtx[0]);
  for I := 0 to Woken.Count - 1 do
    FiberResume(Woken[I]);
end;

function TChannel<T>.Count: Int;
begin
  pthread_mutex_lock(@Self.FMtx[0]);
  Result := Self.FBuf.Count;
  pthread_mutex_unlock(@Self.FMtx[0]);
end;

end.
