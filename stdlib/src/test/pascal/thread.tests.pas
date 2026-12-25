{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Classes.TThread and Classes.TEvent.  TThread: its lifetime rule (releasing the last reference
  terminates and joins a running thread; FreeOnTerminate opts into the
  thread holding its own reference) and the misuse it reports.  The
  end-to-end runs, including the destroy-on-the-worker path, are in the
  compiler's cp.test.e2e.threading.  Self-registers via the initialization
  section.  TEvent: auto and manual reset, timeouts, and a wait woken from
  another thread.  Start's failure to create the thread, StackSize, and
  runtime.thread's ThreadStackRemaining.  TCriticalSection: TryEnter on a free lock and on one
  another thread holds. }

unit Thread.Tests;

interface

uses
  blaise.testing, Classes, SysUtils, runtime.thread, async.fibers,
  Sync.Atomics;

type
  TThreadTests = class(TTestCase)
  published
    procedure TestFreeOnTerminate_DefaultsToFalse;
    procedure TestFreeOnTerminate_SetBeforeStart_Accepted;
    procedure TestFreeOnTerminate_SetAfterStart_Raises;
    procedure TestFreeOnTerminate_SetInSubclassConstructor_Accepted;
    procedure TestWaitFor_FromTheThreadItself_Raises;
    procedure TestRelease_AfterExecuteBegan_TerminatesAndJoins;
  end;

  { Start when the system refuses the thread: a stack larger than the
    address space (ImpossibleStack) makes it refuse every time. }
  TThreadStartFailureTests = class(TTestCase)
  published
    procedure TestStart_Refused_RaisesWithTheSystemError;
    procedure TestStart_Refused_LeavesTheThreadUnstarted;
    procedure TestStart_Refused_CanStartAgain;
    procedure TestStart_Refused_DestroyedOnce;
    procedure TestStart_Refused_FreeOnTerminate_KeepsNoReference;
    procedure TestCreateRunning_Refused_RaisesAndDestroysOnce;
    procedure TestCreateRunning_Refused_FreeOnTerminate_DestroysOnce;
  end;

  TThreadStackTests = class(TTestCase)
  private
    { Runs a thread with AStackSize that recurses through ABytes of stack;
      True when it came back with the right answer. }
    function Recurses(AStackSize, ABytes: Int64): Boolean;
  published
    procedure TestStackSize_DefaultsToZero;
    procedure TestStackSize_ReadsBackAsSet;
    procedure TestStackSize_SetAfterStart_Raises;
    procedure TestStackSize_Negative_Raises;
    procedure TestStackSize_LargerThanTheDefault_HoldsADeepRecursion;
    procedure TestStackSize_Default_IsEightMegabytesEverywhere;
    procedure TestStackSize_SetInSubclassConstructor_Applies;
    procedure TestStackSize_Tiny_RaisedToTheMinimum;
    procedure TestRemaining_NearlyTheWholeStackAtTheStart;
    procedure TestRemaining_FollowsTheRecursion;
    procedure TestRemaining_StopsARecursionInTime;
    procedure TestRemaining_DefaultStack_Known;
    procedure TestRemaining_MainThread_StopsARecursionInTime;
    procedure TestRemaining_OnAFiber_Unknown;
  end;

  TEventTests = class(TTestCase)
  published
    procedure TestAutoReset_InitiallySet_SignalsOnce;
    procedure TestManualReset_StaysSet_UntilReset;
    procedure TestWaitFor_NeverSet_TimesOut;
    procedure TestSetEvent_FromAnotherThread_WakesAnInfiniteWait;
    procedure TestManualReset_SetEvent_WakesEveryWaiter;
    procedure TestAutoReset_SetTwiceBeforeAWait_SignalsOnce;
  end;

  TCriticalSectionTests = class(TTestCase)
  published
    procedure TestTryEnter_Free_Acquires;
    procedure TestTryEnter_HeldByAnotherThread_Fails;
  end;

  TSleepTests = class(TTestCase)
  published
    { Sleep(0) lets another ready thread run (BUG-20261223-sleep0-no-yield):
      with more threads than processors, each waiting for its turn in a loop
      of Sleep(0), the turn goes round after some hundred calls.  On macOS
      it returned at once, and about 90,000 calls were made while the
      thread whose turn it was waited for a processor.  Calls are counted,
      not time, as other work on the machine takes time only. }
    procedure TestSleepZero_LetsOtherThreadsRun;
  end;

  { Passes a turn on, round after round, to the thread with the next number. }
  TTurnThread = class(TThread)
  public
    Number: Int;
    Calls: Int64;
  protected
    procedure Execute(); override;
  end;

const
  TURN_THREADS = 64;
  TURN_ROUNDS = 10;
  { a Sleep(0) that returned at once made 1.6 to 6 million calls for a turn;
    one that yields makes up to 33,000 on a machine with a load of 50 }
  MOST_CALLS_PER_TURN = 300000;
  TURN_LIMIT_NS = Int64(30000000000);

  { A stack size no system grants: more than any address space holds. }
  ImpossibleStack = Int64(1) shl 62;

{ False where asking for ImpossibleStack ends the process: Rosetta, which
  runs x86-64 programs in a Linux VM on a Mac, aborts on a mapping of that
  size instead of passing the kernel's refusal on. }
function CanAskForImpossibleStack: Boolean;

implementation

type
  TIdleThread = class(TThread)
  protected
    procedure Execute; override;
  end;

  { Calls WaitFor on itself and records whether it raised. }
  TSelfWaitThread = class(TThread)
  protected
    procedure Execute; override;
  public
    Raised: Boolean;
  end;

  { Loops until Terminated; reports through globals, since the instance is
    gone by the time the test looks. }
  TLoopThread = class(TThread)
  protected
    procedure Execute; override;
  end;

  { The Delphi idiom: FreeOnTerminate set in the constructor, after
    inherited Create(False) -- the thread has not started yet then. }
  TSelfFreeingThread = class(TThread)
  protected
    procedure Execute; override;
  public
    Accepted: Boolean;
    constructor Create;
  end;

  { Sleeps, records that it ran, then sets GEvent. }
  TSetterThread = class(TThread)
  protected
    procedure Execute; override;
  end;

  { Waits on GEvent without a timeout and records the result. }
  TWaiterThread = class(TThread)
  protected
    procedure Execute; override;
  public
    Outcome: TWaitResult;
  end;

  { Asks for AStackSize in its constructor, after inherited Create(False),
    and counts its destructions and runs. }
  TSizedThread = class(TThread)
  protected
    procedure Execute; override;
  public
    constructor Create(ASuspended: Boolean; AStackSize: Int64;
      AFreeOnTerminate: Boolean);
    destructor Destroy; override;
  end;

  { Recurses through Bytes of stack. }
  TDeepThread = class(TThread)
  protected
    procedure Execute; override;
  public
    Bytes: Int64;
    Correct: Boolean;
  end;

  { Records ThreadStackRemaining at its start, after 64 KiB of recursion,
    and from a recursion that goes on until little is left. }
  TMeasureThread = class(TThread)
  protected
    procedure Execute; override;
  public
    AtStart: Int64;
    Deeper: Int64;
    Depth: Int;
  end;

  { Enters GLock, sets GHeld, then waits for GRelease before it leaves. }
  THolderThread = class(TThread)
  protected
    procedure Execute; override;
  end;

var
  GEvent: TEvent;
  GLock: TCriticalSection;
  GHeld: TEvent;
  GRelease: TEvent;
  SetterRan: Boolean;
  SelfFreeingDone: Boolean;
  LoopStarted: Boolean;
  LoopSawTerminated: Boolean;
  SizedDestroyed: Int;
  SizedRan: Int;
  FiberRemaining: Int64;

const
  { what one level of Descend takes at the least }
  FrameBytes = 1024;
  { where RunDown turns back; its answer needs room for one frame more }
  StopAt = 64 * 1024;

function CanAskForImpossibleStack: Boolean;
const
  CpuInfo = '/proc/cpuinfo';
var
  Lines: TStringList;
begin
  Result := True;
  if FileExists(CpuInfo) then
  begin
    Lines := TStringList.Create();
    Lines.LoadFromFile(CpuInfo);
    Result := Pos('VirtualApple', Lines.Text) < 0
  end
end;

{ ADepth levels, each with a frame of at least FrameBytes that is written
  and read back; the sum of the levels' numbers. }
function Descend(ADepth: Int): Int;
var
  Frame: array[0..FrameBytes - 1] of Byte;
begin
  Frame[0] := Byte(ADepth and 127);
  Frame[FrameBytes - 1] := Frame[0];
  if ADepth = 0 then
    Exit(0);
  Result := Descend(ADepth - 1) + ADepth;
  if Frame[0] <> Frame[FrameBytes - 1] then
    Result := -1
end;

{ ThreadStackRemaining ADepth levels down. }
function RemainingAt(ADepth: Int): Int64;
var
  Frame: array[0..FrameBytes - 1] of Byte;
begin
  Frame[0] := Byte(ADepth and 127);
  Frame[FrameBytes - 1] := Frame[0];
  if ADepth = 0 then
    Exit(ThreadStackRemaining());
  Result := RemainingAt(ADepth - 1);
  if Frame[0] <> Frame[FrameBytes - 1] then
    Result := -2
end;

{ Recurses until less than StopAt is left: the number of levels, or a
  negative number when the room is not known. }
function RunDown(ALevel: Int): Int;
var
  Frame: array[0..FrameBytes - 1] of Byte;
  Left: Int64;
begin
  Frame[0] := Byte(ALevel and 127);
  Frame[FrameBytes - 1] := Frame[0];
  Left := ThreadStackRemaining();
  if Left < 0 then
    Exit(-1);
  if Left < StopAt then
    Exit(ALevel);
  Result := RunDown(ALevel + 1);
  if Frame[0] <> Frame[FrameBytes - 1] then
    Result := -2
end;

constructor TSizedThread.Create(ASuspended: Boolean; AStackSize: Int64;
  AFreeOnTerminate: Boolean);
begin
  inherited Create(ASuspended);
  Self.StackSize := AStackSize;
  Self.FreeOnTerminate := AFreeOnTerminate
end;

destructor TSizedThread.Destroy;
begin
  SizedDestroyed := SizedDestroyed + 1;
  inherited Destroy()
end;

procedure TSizedThread.Execute;
begin
  SizedRan := SizedRan + 1
end;

procedure TDeepThread.Execute;
var
  N: Int;
begin
  N := Self.Bytes div FrameBytes;
  Self.Correct := Descend(N) = (N * (N + 1)) div 2
end;

procedure TMeasureThread.Execute;
begin
  Self.AtStart := ThreadStackRemaining();
  Self.Deeper := RemainingAt(64);
  Self.Depth := RunDown(0)
end;

procedure TIdleThread.Execute;
begin
end;

procedure TSelfWaitThread.Execute;
begin
  try
    Self.WaitFor();
  except
    on E: Exception do
      Self.Raised := True
  end
end;

constructor TSelfFreeingThread.Create;
begin
  inherited Create(False);
  try
    Self.FreeOnTerminate := True;
    Self.Accepted := True
  except
    on E: Exception do
      Self.Accepted := False
  end
end;

procedure TSelfFreeingThread.Execute;
begin
  SelfFreeingDone := Self.Accepted
end;

procedure TLoopThread.Execute;
var
  I: Int;
begin
  LoopStarted := True;
  I := 0;
  while not Self.Terminated do
  begin
    I := I + 1;
    if I > 2000000000 then
      break
  end;
  LoopSawTerminated := Self.Terminated
end;

procedure THolderThread.Execute;
begin
  GLock.Enter();
  GHeld.SetEvent();
  GRelease.WaitFor(INFINITE);
  GLock.Leave()
end;

procedure TSetterThread.Execute;
begin
  Sleep(50);
  SetterRan := True;
  GEvent.SetEvent()
end;

procedure TWaiterThread.Execute;
begin
  Self.Outcome := GEvent.WaitFor(INFINITE)
end;

procedure TThreadTests.TestFreeOnTerminate_DefaultsToFalse;
var
  T: TIdleThread;
begin
  T := TIdleThread.Create(True);
  AssertFalse('default', T.FreeOnTerminate)
end;

procedure TThreadTests.TestFreeOnTerminate_SetBeforeStart_Accepted;
var
  T: TIdleThread;
begin
  T := TIdleThread.Create(True);
  T.FreeOnTerminate := True;
  AssertTrue('set', T.FreeOnTerminate);
  T.FreeOnTerminate := False;
  AssertFalse('cleared', T.FreeOnTerminate)
end;

procedure TThreadTests.TestFreeOnTerminate_SetAfterStart_Raises;
var
  T: TIdleThread;
  Raised: Boolean;
begin
  T := TIdleThread.Create(False);
  Raised := False;
  try
    T.FreeOnTerminate := True
  except
    on E: Exception do
      Raised := True
  end;
  AssertTrue('raised', Raised);
  AssertFalse('unchanged', T.FreeOnTerminate)
end;

procedure TThreadTests.TestFreeOnTerminate_SetInSubclassConstructor_Accepted;
var
  T: TSelfFreeingThread;
  I: Int;
begin
  SelfFreeingDone := False;
  T := TSelfFreeingThread.Create();
  T := nil;
  { the thread frees itself; wait for it to report, up to two seconds }
  I := 0;
  while (not SelfFreeingDone) and (I < 200) do
  begin
    Sleep(10);
    I := I + 1
  end;
  AssertTrue('accepted in the constructor', SelfFreeingDone)
end;

procedure TThreadTests.TestWaitFor_FromTheThreadItself_Raises;
var
  T: TSelfWaitThread;
begin
  T := TSelfWaitThread.Create(False);
  T.WaitFor();
  AssertTrue('raised', T.Raised)
end;

procedure TThreadTests.TestRelease_AfterExecuteBegan_TerminatesAndJoins;
var
  T: TLoopThread;
begin
  LoopStarted := False;
  LoopSawTerminated := False;
  T := TLoopThread.Create(False);
  while not LoopStarted do ;
  { the last reference: Destroy terminates the loop and joins the thread,
    so its result is visible once the assignment returns }
  T := nil;
  AssertTrue('terminated and joined', LoopSawTerminated)
end;

procedure TThreadStartFailureTests.TestStart_Refused_RaisesWithTheSystemError;
var
  T: TSizedThread;
  Msg: string;
begin
  if not CanAskForImpossibleStack() then
  begin
    Ignore('Rosetta aborts on an impossible mapping');
    Exit
  end;
  T := TSizedThread.Create(True, ImpossibleStack, False);
  Msg := '';
  try
    T.Start()
  except
    on E: EThread do
      Msg := E.Message
  end;
  AssertTrue('Delphi''s message: ' + Msg,
    Pos('Thread creation error: ', Msg) = 0);
  AssertTrue('the system''s reason: ' + Msg,
    Length(Msg) > Length('Thread creation error: '));
  AssertTrue('a known reason: ' + Msg, Pos('Unknown error', Msg) < 0)
end;

procedure TThreadStartFailureTests.TestStart_Refused_LeavesTheThreadUnstarted;
var
  T: TSizedThread;
begin
  if not CanAskForImpossibleStack() then
  begin
    Ignore('Rosetta aborts on an impossible mapping');
    Exit
  end;
  SizedRan := 0;
  T := TSizedThread.Create(True, ImpossibleStack, False);
  try
    T.Start()
  except
    on E: EThread do ;
  end;
  AssertFalse('not finished', T.Finished);
  AssertFalse('not terminated', T.Terminated);
  { nothing to wait for }
  T.WaitFor();
  AssertEquals('never ran', 0, SizedRan);
  { not started, so both may still be set }
  T.FreeOnTerminate := True;
  T.FreeOnTerminate := False;
  T.StackSize := 0
end;

procedure TThreadStartFailureTests.TestStart_Refused_CanStartAgain;
var
  T: TSizedThread;
  Refused: Boolean;
begin
  if not CanAskForImpossibleStack() then
  begin
    Ignore('Rosetta aborts on an impossible mapping');
    Exit
  end;
  SizedRan := 0;
  T := TSizedThread.Create(True, ImpossibleStack, False);
  Refused := False;
  try
    T.Start()
  except
    on E: EThread do
      Refused := True
  end;
  AssertTrue('refused', Refused);
  T.StackSize := 0;
  T.Start();
  T.WaitFor();
  AssertEquals('ran once', 1, SizedRan);
  AssertTrue('finished', T.Finished)
end;

procedure TThreadStartFailureTests.TestStart_Refused_DestroyedOnce;
var
  T: TSizedThread;
  Refused: Boolean;
begin
  if not CanAskForImpossibleStack() then
  begin
    Ignore('Rosetta aborts on an impossible mapping');
    Exit
  end;
  SizedDestroyed := 0;
  T := TSizedThread.Create(True, ImpossibleStack, False);
  Refused := False;
  try
    T.Start()
  except
    on E: EThread do
      Refused := True
  end;
  AssertTrue('refused', Refused);
  AssertEquals('alive', 0, SizedDestroyed);
  T := nil;
  AssertEquals('destroyed', 1, SizedDestroyed)
end;

procedure TThreadStartFailureTests.TestStart_Refused_FreeOnTerminate_KeepsNoReference;
var
  T: TSizedThread;
  Refused: Boolean;
begin
  if not CanAskForImpossibleStack() then
  begin
    Ignore('Rosetta aborts on an impossible mapping');
    Exit
  end;
  SizedDestroyed := 0;
  T := TSizedThread.Create(True, ImpossibleStack, True);
  Refused := False;
  try
    T.Start()
  except
    on E: EThread do
      Refused := True
  end;
  AssertTrue('refused', Refused);
  AssertEquals('the owner keeps it alive', 0, SizedDestroyed);
  T := nil;
  AssertEquals('the owner''s was the last reference', 1, SizedDestroyed)
end;

procedure TThreadStartFailureTests.TestCreateRunning_Refused_RaisesAndDestroysOnce;
var
  T: TSizedThread;
  Refused: Boolean;
begin
  if not CanAskForImpossibleStack() then
  begin
    Ignore('Rosetta aborts on an impossible mapping');
    Exit
  end;
  SizedDestroyed := 0;
  SizedRan := 0;
  T := nil;
  Refused := False;
  try
    T := TSizedThread.Create(False, ImpossibleStack, False)
  except
    on E: EThread do
      Refused := True
  end;
  AssertTrue('the constructor call raised', Refused);
  AssertTrue('nothing assigned', T = nil);
  AssertEquals('destroyed once', 1, SizedDestroyed);
  AssertEquals('never ran', 0, SizedRan)
end;

procedure TThreadStartFailureTests.TestCreateRunning_Refused_FreeOnTerminate_DestroysOnce;
var
  T: TSizedThread;
  Refused: Boolean;
begin
  if not CanAskForImpossibleStack() then
  begin
    Ignore('Rosetta aborts on an impossible mapping');
    Exit
  end;
  SizedDestroyed := 0;
  T := nil;
  Refused := False;
  try
    T := TSizedThread.Create(False, ImpossibleStack, True)
  except
    on E: EThread do
      Refused := True
  end;
  AssertTrue('the constructor call raised', Refused);
  AssertTrue('nothing assigned', T = nil);
  AssertEquals('destroyed once', 1, SizedDestroyed)
end;

function TThreadStackTests.Recurses(AStackSize, ABytes: Int64): Boolean;
var
  T: TDeepThread;
begin
  T := TDeepThread.Create(True);
  T.StackSize := AStackSize;
  T.Bytes := ABytes;
  T.Start();
  T.WaitFor();
  Result := T.Correct
end;

procedure TThreadStackTests.TestStackSize_DefaultsToZero;
var
  T: TIdleThread;
begin
  T := TIdleThread.Create(True);
  AssertTrue('0, the default', T.StackSize = 0)
end;

procedure TThreadStackTests.TestStackSize_ReadsBackAsSet;
var
  T: TIdleThread;
begin
  T := TIdleThread.Create(True);
  T.StackSize := 100001;
  AssertTrue('as set, not as rounded', T.StackSize = 100001);
  T.StackSize := 0;
  AssertTrue('back to the default', T.StackSize = 0)
end;

procedure TThreadStackTests.TestStackSize_SetAfterStart_Raises;
var
  T: TIdleThread;
  Raised: Boolean;
begin
  T := TIdleThread.Create(False);
  Raised := False;
  try
    T.StackSize := 1024 * 1024
  except
    on E: EThread do
      Raised := True
  end;
  AssertTrue('raised', Raised);
  AssertTrue('unchanged', T.StackSize = 0)
end;

procedure TThreadStackTests.TestStackSize_Negative_Raises;
var
  T: TIdleThread;
  Raised: Boolean;
begin
  T := TIdleThread.Create(True);
  Raised := False;
  try
    T.StackSize := -1
  except
    on E: EThread do
      Raised := True
  end;
  AssertTrue('raised', Raised);
  AssertTrue('unchanged', T.StackSize = 0)
end;

{ The default is 8 MiB. }
procedure TThreadStackTests.TestStackSize_LargerThanTheDefault_HoldsADeepRecursion;
begin
  AssertTrue('24 MiB of frames on a 64 MiB stack',
    Self.Recurses(64 * 1024 * 1024, 24 * 1024 * 1024))
end;

procedure TThreadStackTests.TestStackSize_Default_IsEightMegabytesEverywhere;
var
  T: TMeasureThread;
begin
  T := TMeasureThread.Create(False);
  T.WaitFor();
  AssertTrue('all but a little: ' + IntToStr(T.AtStart),
    T.AtStart >= 8 * 1024 * 1024 - 128 * 1024);
  { a frame takes a little over FrameBytes }
  AssertTrue('5 MiB of frames', Self.Recurses(0, 5 * 1024 * 1024))
end;

procedure TThreadStackTests.TestStackSize_SetInSubclassConstructor_Applies;
var
  T: TSizedThread;
begin
  SizedRan := 0;
  T := TSizedThread.Create(False, 2 * 1024 * 1024, False);
  T.WaitFor();
  AssertEquals('ran', 1, SizedRan);
  AssertTrue('kept', T.StackSize = 2 * 1024 * 1024)
end;

procedure TThreadStackTests.TestStackSize_Tiny_RaisedToTheMinimum;
begin
  AssertTrue('1 byte', Self.Recurses(1, 8 * 1024));
  AssertTrue('one more than a page', Self.Recurses(4097, 8 * 1024));
  AssertTrue('not a multiple of any page size', Self.Recurses(1000001, 256 * 1024))
end;

procedure TThreadStackTests.TestRemaining_NearlyTheWholeStackAtTheStart;
var
  T: TMeasureThread;
begin
  T := TMeasureThread.Create(True);
  T.StackSize := 4 * 1024 * 1024;
  T.Start();
  T.WaitFor();
  { a system may round the size up by some pages, as macOS does, or hand on
    the stack of a thread that has ended, which glibc does when that is at
    most four times as large }
  AssertTrue('at most a reused stack: ' + IntToStr(T.AtStart),
    T.AtStart <= 4 * (4 * 1024 * 1024 + 64 * 1024));
  AssertTrue('all but a little: ' + IntToStr(T.AtStart),
    T.AtStart >= 4 * 1024 * 1024 - 128 * 1024)
end;

procedure TThreadStackTests.TestRemaining_FollowsTheRecursion;
var
  T: TMeasureThread;
begin
  T := TMeasureThread.Create(True);
  T.StackSize := 4 * 1024 * 1024;
  T.Start();
  T.WaitFor();
  AssertTrue('64 frames down: ' + IntToStr(T.AtStart) + ' to '
    + IntToStr(T.Deeper), T.AtStart - T.Deeper >= 64 * FrameBytes);
  AssertTrue('and not much more: ' + IntToStr(T.AtStart) + ' to '
    + IntToStr(T.Deeper), T.AtStart - T.Deeper <= 128 * FrameBytes)
end;

procedure TThreadStackTests.TestRemaining_StopsARecursionInTime;
var
  T: TMeasureThread;
begin
  T := TMeasureThread.Create(True);
  T.StackSize := 4 * 1024 * 1024;
  T.Start();
  T.WaitFor();
  AssertTrue('used most of the stack: ' + IntToStr(T.Depth), T.Depth > 1500);
  AssertTrue('and no more than there is: ' + IntToStr(T.Depth),
    T.Depth < T.AtStart div FrameBytes)
end;

procedure TThreadStackTests.TestRemaining_DefaultStack_Known;
var
  T: TMeasureThread;
begin
  T := TMeasureThread.Create(False);
  T.WaitFor();
  AssertTrue('some hundred KiB at least: ' + IntToStr(T.AtStart),
    T.AtStart >= 256 * 1024);
  AssertTrue('recursed: ' + IntToStr(T.Depth), T.Depth > 100)
end;

{ -1 where the main thread's stack has no limit (ulimit -s unlimited). }
procedure TThreadStackTests.TestRemaining_MainThread_StopsARecursionInTime;
var
  Left: Int64;
begin
  Left := ThreadStackRemaining();
  if Left = -1 then
  begin
    Ignore('the main thread''s stack limit is not known here');
    Exit
  end;
  AssertTrue('some room: ' + IntToStr(Left), Left > StopAt);
  AssertTrue('ran down to the end and came back', RunDown(0) > 0)
end;

procedure MeasureOnFiber(AArg: Pointer);
begin
  FiberRemaining := ThreadStackRemaining()
end;

{ A fiber runs on a stack of its own, not its thread's. }
procedure TThreadStackTests.TestRemaining_OnAFiber_Unknown;
begin
  FiberRemaining := 0;
  SpawnFiber(@MeasureOnFiber, nil);
  RunScheduler();
  AssertTrue('not known: ' + IntToStr(FiberRemaining), FiberRemaining = -1);
  AssertTrue('known again on the thread', ThreadStackRemaining() <> 0)
end;

procedure TEventTests.TestAutoReset_InitiallySet_SignalsOnce;
var
  E: TEvent;
begin
  E := TEvent.Create(False, True);
  AssertTrue('first wait signalled', E.WaitFor(0) = wrSignaled);
  AssertTrue('the wait reset it', E.WaitFor(0) = wrTimeout)
end;

procedure TEventTests.TestManualReset_StaysSet_UntilReset;
var
  E: TEvent;
begin
  E := TEvent.Create(True, False);
  AssertTrue('starts clear', E.WaitFor(0) = wrTimeout);
  E.SetEvent();
  AssertTrue('set', E.WaitFor(0) = wrSignaled);
  AssertTrue('still set', E.WaitFor(0) = wrSignaled);
  E.ResetEvent();
  AssertTrue('reset', E.WaitFor(0) = wrTimeout)
end;

procedure TEventTests.TestWaitFor_NeverSet_TimesOut;
var
  E: TEvent;
begin
  E := TEvent.Create(False, False);
  AssertTrue('timed out', E.WaitFor(30) = wrTimeout)
end;

procedure TEventTests.TestSetEvent_FromAnotherThread_WakesAnInfiniteWait;
var
  T: TSetterThread;
  R: TWaitResult;
begin
  GEvent := TEvent.Create(False, False);
  SetterRan := False;
  T := TSetterThread.Create(False);
  R := GEvent.WaitFor(INFINITE);
  AssertTrue('signalled', R = wrSignaled);
  AssertTrue('only after the setter ran', SetterRan);
  T := nil;
  GEvent := nil
end;

procedure TEventTests.TestManualReset_SetEvent_WakesEveryWaiter;
var
  A, B: TWaiterThread;
begin
  GEvent := TEvent.Create(True, False);
  A := TWaiterThread.Create(False);
  B := TWaiterThread.Create(False);
  Sleep(30);
  GEvent.SetEvent();
  A.WaitFor();
  B.WaitFor();
  AssertTrue('first waiter', A.Outcome = wrSignaled);
  AssertTrue('second waiter', B.Outcome = wrSignaled);
  GEvent := nil
end;

procedure TEventTests.TestAutoReset_SetTwiceBeforeAWait_SignalsOnce;
var
  E: TEvent;
begin
  E := TEvent.Create(False, False);
  E.SetEvent();
  E.SetEvent();
  AssertTrue('signalled', E.WaitFor(0) = wrSignaled);
  AssertTrue('once', E.WaitFor(0) = wrTimeout)
end;

procedure TCriticalSectionTests.TestTryEnter_Free_Acquires;
var
  L: TCriticalSection;
begin
  L := TCriticalSection.Create();
  AssertTrue('acquired', L.TryEnter());
  L.Leave();
  AssertTrue('acquired again', L.TryEnter());
  L.Leave()
end;

procedure TCriticalSectionTests.TestTryEnter_HeldByAnotherThread_Fails;
var
  T: THolderThread;
begin
  GLock := TCriticalSection.Create();
  GHeld := TEvent.Create(True, False);
  GRelease := TEvent.Create(True, False);
  T := THolderThread.Create(False);
  AssertTrue('the holder entered', GHeld.WaitFor(5000) = wrSignaled);
  AssertFalse('held elsewhere: refused at once', GLock.TryEnter());
  GRelease.SetEvent();
  T.WaitFor();
  AssertTrue('free again', GLock.TryEnter());
  GLock.Leave();
  T := nil;
  GLock := nil;
  GHeld := nil;
  GRelease := nil
end;

var
  GTurn: TAtomicInt64;
  GTurnEnd: Int64;

procedure TTurnThread.Execute();
var
  Round, Mine: Int;
begin
  for Round := 0 to TURN_ROUNDS - 1 do
  begin
    Mine := Round * TURN_THREADS + Self.Number;
    while GTurn.Load() <> Mine do
    begin
      if MonotonicNowNs() > GTurnEnd then
        Exit;
      Sleep(0);
      Inc(Self.Calls);
    end;
    GTurn.Store(Mine + 1);
  end;
end;

procedure TSleepTests.TestSleepZero_LetsOtherThreadsRun;
var
  Threads: array[0..TURN_THREADS - 1] of TTurnThread;
  I: Int;
  Calls: Int64;
begin
  Calls := 0;
  GTurn.Store(0);
  GTurnEnd := MonotonicNowNs() + TURN_LIMIT_NS;
  for I := 0 to TURN_THREADS - 1 do
  begin
    Threads[I] := TTurnThread.Create(True);
    Threads[I].Number := I;
  end;
  for I := 0 to TURN_THREADS - 1 do
    Threads[I].Start();
  for I := 0 to TURN_THREADS - 1 do
  begin
    Threads[I].WaitFor();
    Calls := Calls + Threads[I].Calls;
  end;
  { a slow machine may run out of time, but the turns never stop before }
  AssertTrue(IntToStr(GTurn.Load()) + ' turns taken',
    (GTurn.Load() = TURN_THREADS * TURN_ROUNDS) or
    (MonotonicNowNs() > GTurnEnd));
  AssertTrue('some turns were taken', GTurn.Load() > 0);
  Calls := Calls div GTurn.Load();
  AssertTrue(IntToStr(Calls) + ' calls for each turn',
    Calls <= MOST_CALLS_PER_TURN);
end;

initialization
  RegisterTest(TThreadTests);
  RegisterTest(TThreadStartFailureTests);
  RegisterTest(TThreadStackTests);
  RegisterTest(TEventTests);
  RegisterTest(TCriticalSectionTests);
  RegisterTest(TSleepTests);

end.
