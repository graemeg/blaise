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
  another thread.  TCriticalSection: TryEnter on a free lock and on one
  another thread holds. }

unit Thread.Tests;

interface

uses
  blaise.testing, Classes, SysUtils;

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

initialization
  RegisterTest(TThreadTests);
  RegisterTest(TEventTests);
  RegisterTest(TCriticalSectionTests);

end.
