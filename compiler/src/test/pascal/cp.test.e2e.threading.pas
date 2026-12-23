{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.threading;

{ E2E tests for TThread and TCriticalSection from the RTL Classes unit.
  Covers: basic thread creation, WaitFor, Terminate flag,
  mutex-based synchronisation via TCriticalSection. }

interface

uses
  classes, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EThreadingTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_ClassThreadVar_PerThreadAndBalanced;
    procedure TestRun_LeakTracker_ThreadsAllocating_NoFalseReport;
    procedure TestRun_Thread_FinishesInsideConstructor_ObjectSurvives;
    procedure TestRun_Thread_BasicExecute;
    procedure TestRun_Thread_WaitForBlocksUntilDone;
    procedure TestRun_Thread_Terminate_Flag;
    procedure TestRun_Thread_FinishedAfterExecute;
    procedure TestRun_Thread_MultipleThreads;
    procedure TestRun_CriticalSection_MutexProtectsCounter;
    procedure TestRun_Thread_InheritedDestroy_CleanExit;
    procedure TestRun_Thread_ReleaseTerminatesRunningThread;
    procedure TestRun_Thread_ReleaseAfterExecuteBegan_Terminates;
    procedure TestRun_Thread_FreeOnTerminate_DestroyedOnWorker;
    { a thread destroyed on itself, by a reference Execute held when its
      owner let go, is not touched once destroyed }
    procedure TestRun_Thread_DestroyedOnItself_NotTouchedAfter;
    procedure TestRun_Thread_FreeOnTerminate_OwnerOutlives;
    procedure TestRun_Thread_FreeOnTerminate_AfterStart_Rejected;
    { a thread the system refuses: Start and Create(False) raise EThread,
      and neither the instance nor the thread's own reference leaks }
    procedure TestRun_Thread_CreationRefused_RaisesAndLeaksNothing;
    procedure TestRun_Thread_SubclassFieldsSetBeforeExecute;
    { a closure holding the thread past Execute: warned unless FreeOnTerminate }
    procedure TestRun_ThreadClosure_WarnedUnlessFreeOnTerminate;
    procedure TestRun_ThreadVar_MainThread_ReadWrite;
    procedure TestRun_ThreadVar_MixedWithGlobalVar;
    procedure TestRun_ThreadVar_RecordField_PerThreadIsolation;
    procedure TestRun_ThreadVar_RecordMethod_PerThreadIsolation;
    procedure TestRun_ThreadVar_AddressOf_PerThreadIsolation;
    procedure TestRun_StringThreadVar_PerThreadAndBalanced;
    procedure TestRun_PerThreadAllocator_IndependentAllocs;
    procedure TestRun_AtomicARC_SharedObject_NoCorruption;
    procedure TestRun_ClassRelease_UnretainedPairWhileDying_DestroysOnce;
    { _WeakLoad reads a weak slot and retains the target as one step }
    procedure TestRun_WeakLoad_LiveDeadAndDying;
    procedure TestRun_WeakLoad_AgainstLastRelease_NeverSeesDestroyed;
    { BUG-20261219-weak-read-race: a weak read in Pascal source -- into a
      strong variable, as a receiver, of an interface, or of Self in a
      [Weak Self] closure -- never yields an object being destroyed }
    procedure TestRun_WeakReads_AgainstLastRelease_NeverSeeDestroyed;
    procedure TestRun_WeakSelfClosure_AgainstLastRelease_NeverSeesDestroyed;
    { a [Weak] field of a record follows the record through every copy and
      move -- assignment (also to itself), parameters, results, fields,
      static and dynamic arrays, SetLength, Copy, Insert, Delete, lists,
      dictionaries, captured variables, exceptions -- and reads nil in each
      once the target dies }
    procedure TestRun_WeakRecordFields_FollowTheRecord;
    { and every copy that goes drops exactly the reference it took }
    procedure TestRun_WeakRecordFields_ReferencesBalance;
    { a weak interface assigned on one thread and read on another: the
      object and the interface table read always belong together }
    procedure TestRun_WeakInterfacePair_NeverMixed;
    { six threads create, release, weakly assign and read targets through
      one set of slots: every read is alive, and at the end every slot is
      nil and every target destroyed }
    procedure TestRun_WeakSlotsSharedByThreads_Consistent;
  end;

implementation

procedure TE2EThreadingTests.TestRun_ClassThreadVar_PerThreadAndBalanced;
const
  { A CLASS-typed threadvar (the scheduler's GTLWorker shape): each thread
    sees its own instance, and the ARC stores into the TLS slot balance --
    arm64 rejected the declaration ("threadvar of this type"). }
  Src = '''
    program tv;
    uses SysUtils, Classes;
    type
      TTag = class Name: string; constructor Create(const N: string); end;
      TW = class(TThread) procedure Execute; override; end;
    constructor TTag.Create(const N: string); begin Name := N; end;
    threadvar
      GTag: TTag;
    var Seen: string;
    procedure TW.Execute;
    begin
      GTag := TTag.Create('worker');
      Seen := GTag.Name;
      GTag := nil;
    end;
    var T: TW;
    begin
      GTag := TTag.Create('main');
      T := TW.Create(False); T.WaitFor();
      WriteLn(GTag.Name, ' ', Seen);
      GTag := nil;
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, 'main worker' + LineEnding, 0);
  AssertLeakFreeOnAll(Src, 'main worker');
end;

{ The --debug leak tracker under threads that allocate and free at once
  (BUG-20261222-leak-tracker-unsynchronised): its table and count had no
  lock, so lost updates left a count with no entries behind it -- 'N
  leak(s) not released:' followed by nothing -- or a negative one, whose
  report raised ERangeError writing the count. }
procedure TE2EThreadingTests.TestRun_LeakTracker_ThreadsAllocating_NoFalseReport;
const
  Src = '''
    program ltthreads;
    uses SysUtils, Classes;
    type
      TBox = class
        V: Int;
      end;
      TW = class(TThread)
        procedure Execute; override;
      end;
    procedure TW.Execute;
    var
      I: Int;
      B: TBox;
      S: string;
    begin
      for I := 1 to 20000 do
      begin
        B := TBox.Create();
        B.V := I;
        S := IntToStr(B.V) + 'x';
        B := nil;
        S := '';
      end;
    end;
    var
      T: array[0..3] of TW;
      I: Int;
    begin
      for I := 0 to 3 do
        T[I] := TW.Create(False);
      for I := 0 to 3 do
        T[I].WaitFor();
      for I := 0 to 3 do
        T[I] := nil;
      WriteLn('done');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertLeakFreeOnAll(Src, 'done');
end;

procedure TE2EThreadingTests.TestRun_StringThreadVar_PerThreadAndBalanced;
const
  { A STRING threadvar: each thread reads and writes its own copy, and the
    ARC stores into the TLS slot balance -- arm64 rejected the declaration
    ("threadvar of this type"). }
  Src = '''
    program tvs;
    uses SysUtils, Classes;
    type
      TW = class(TThread) procedure Execute; override; end;
    threadvar
      GName: string;
    var Seen: string;
    procedure TW.Execute;
    begin
      GName := 'work' + 'er';
      Seen := GName + '/' + IntToStr(Length(GName));
      GName := '';
    end;
    var T: TW;
    begin
      GName := 'ma' + 'in';
      T := TW.Create(False); T.WaitFor();
      WriteLn(GName, ' ', Seen);
      GName := '';
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, 'main worker/6' + LineEnding, 0);
  AssertLeakFreeOnAll(Src, 'main worker/6');
end;

procedure TE2EThreadingTests.TestRun_Thread_FinishesInsideConstructor_ObjectSurvives;
const
  { A constructor that starts the worker itself (Create(True), then Start)
    and waits for it: the worker runs and finishes inside the constructor.
    It must not take (and drop) an ARC reference to the instance: a
    0 -> 1 -> 0 round trip destroyed the object under the constructor, and
    the creator's reference dangled -- releasing it crashed.  WaitFor inside
    the constructor makes the worker finish first every time, so the old
    trampoline failed deterministically.  (Create(False) no longer starts the
    thread inside the constructor at all: AfterConstruction does.) }
  Src = '''
    program tc;
    uses SysUtils, Classes;
    type
      TW = class(TThread)
        constructor Create;
        procedure Execute; override;
      end;
    var Seen: string;
    constructor TW.Create;
    begin
      inherited Create(True);
      Start();
      WaitFor();
    end;
    procedure TW.Execute;
    begin
      Seen := 'worker';
    end;
    var T: TW;
    begin
      T := TW.Create;
      WriteLn('main ', Seen);
      T := nil;
      WriteLn('done');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, 'main worker' + LineEnding + 'done' + LineEnding, 0);
end;

procedure TE2EThreadingTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-threading');
end;

const
  LE = #10;

  SrcBasicExecute =
    '''
    program P;
    uses Classes;
    type
      TMyThread = class(TThread)
      protected
        procedure Execute; override;
      end;
    procedure TMyThread.Execute;
    begin
      WriteLn('worker')
    end;
    var T: TMyThread;
    begin
      T := TMyThread.Create(True);
      T.Start();
      T.WaitFor();
      WriteLn('main')
    end.
    ''';

  SrcWaitForBlocks =
    '''
    program P;
    uses Classes;
    type
      TSlowThread = class(TThread)
      protected
        procedure Execute; override;
      end;
    procedure TSlowThread.Execute;
    var I, Sum: Int;
    begin
      Sum := 0;
      for I := 0 to 999999 do
        Sum := Sum + 1;
      WriteLn('slow-done')
    end;
    var T: TSlowThread;
    begin
      T := TSlowThread.Create(True);
      T.Start();
      T.WaitFor();
      WriteLn('after-wait')
    end.
    ''';

  SrcTerminateFlag =
    '''
    program P;
    uses Classes;
    type
      TLoopThread = class(TThread)
      protected
        procedure Execute; override;
      end;
    procedure TLoopThread.Execute;
    var I: Int;
    begin
      { Spin until terminated.  The loop must exit *only* via the terminate
        flag so Terminated is guaranteed True when read — an early-break
        escape would let the worker finish before the main thread's Terminate
        landed, making the printed flag race between 0 and 1.  The large cap is
        only a safety net so a missed Terminate cannot hang the test forever.
        Read the public Terminated property — the backing FTerminated field is
        private to TThread and not visible to subclasses. }
      I := 0;
      while not Self.Terminated do
      begin
        I := I + 1;
        if I > 2000000000 then
          break
      end;
      WriteLn(Self.Terminated)
    end;
    var T: TLoopThread;
    begin
      T := TLoopThread.Create(True);
      T.Start();
      T.Terminate();
      T.WaitFor();
      WriteLn('ok')
    end.
    ''';

  SrcFinishedFlag =
    '''
    program P;
    uses Classes;
    type
      TQuickThread = class(TThread)
      protected
        procedure Execute; override;
      end;
    procedure TQuickThread.Execute;
    begin
    end;
    var T: TQuickThread;
    begin
      { Read the public Finished property — the backing FFinished field is
        private to TThread and not visible outside the class. }
      T := TQuickThread.Create(True);
      WriteLn(T.Finished);
      T.Start();
      T.WaitFor();
      WriteLn(T.Finished)
    end.
    ''';

  SrcMultipleThreads =
    '''
    program P;
    uses Classes;
    type
      TNumThread = class(TThread)
      private
        FNum: Int;
      protected
        procedure Execute; override;
      end;
    procedure TNumThread.Execute;
    begin
    end;
    var
      A, B, C: TNumThread;
    begin
      A := TNumThread.Create(True);
      B := TNumThread.Create(True);
      C := TNumThread.Create(True);
      A.FNum := 1;
      B.FNum := 2;
      C.FNum := 3;
      A.Start();
      B.Start();
      C.Start();
      A.WaitFor();
      B.WaitFor();
      C.WaitFor();
      WriteLn(A.FNum + B.FNum + C.FNum)
    end.
    ''';

  SrcCriticalSection =
    '''
    program P;
    uses Classes;
    type
      TShared = class
        CS: TCriticalSection;
        Counter: Int;
      end;
      TIncThread = class(TThread)
        Shared: TShared;
      protected
        procedure Execute; override;
      end;
    procedure TIncThread.Execute;
    var I: Int;
    begin
      for I := 0 to 999 do
      begin
        Self.Shared.CS.Enter();
        Self.Shared.Counter := Self.Shared.Counter + 1;
        Self.Shared.CS.Leave()
      end
    end;
    var
      S: TShared;
      A, B: TIncThread;
    begin
      S := TShared.Create();
      S.Counter := 0;
      S.CS := TCriticalSection.Create();
      A := TIncThread.Create(True);
      B := TIncThread.Create(True);
      A.Shared := S;
      B.Shared := S;
      A.Start();
      B.Start();
      A.WaitFor();
      B.WaitFor();
      WriteLn(S.Counter)
    end.
    ''';

  SrcDestroyCleanExit =
    '''
    program P;
    uses Classes;
    type
      TMyThread = class(TThread)
      protected
        procedure Execute; override;
      end;
    procedure TMyThread.Execute;
    begin
      WriteLn('ran')
    end;
    var T: TMyThread;
    begin
      T := TMyThread.Create(True);
      T.Start();
      T.WaitFor();
      WriteLn('clean')
    end.
    ''';

  SrcReleaseTerminates =
    '''
    program P;
    uses Classes;
    type
      TLoopThread = class(TThread)
      protected
        procedure Execute; override;
      end;
    procedure TLoopThread.Execute;
    var I: Int;
    begin
      { Runs until asked to stop; the cap only keeps a missing Terminate
        from hanging the test (it then prints False). }
      I := 0;
      while not Self.Terminated do
      begin
        I := I + 1;
        if I > 2000000000 then
          break
      end;
      WriteLn(Self.Terminated)
    end;
    var T: TLoopThread;
    begin
      T := TLoopThread.Create(False);
      { Releasing the last reference destroys the thread, which must ask it
        to terminate before waiting for it (as Delphi's TThread does). }
      T := nil;
      WriteLn('released')
    end.
    ''';

  { The same release, but only once the worker is inside Execute -- the
    order SrcReleaseTerminates reaches only under load
    (BUG-20261113-thread-trampoline-pins-receiver: the worker held the
    instance for the whole of Execute, so the release never destroyed it).
    Execute also calls a method of Self and reads a field of Self in its
    loop: neither may take a reference the owner's release then misses. }
  SrcReleaseAfterExecuteBegan =
    '''
    program P;
    uses Classes;
    type
      TLoopThread = class(TThread)
      protected
        FTicks: Int;
        procedure Tick;
        procedure Execute; override;
      end;
    var
      Started: Boolean;
    procedure TLoopThread.Tick;
    begin
      Self.FTicks := Self.FTicks + 1
    end;
    procedure TLoopThread.Execute;
    begin
      Started := True;
      while not Self.Terminated do
      begin
        Self.Tick();
        if Self.FTicks > 2000000000 then
          break
      end;
      WriteLn(Self.Terminated)
    end;
    var T: TLoopThread;
    begin
      T := TLoopThread.Create(False);
      while not Started do ;
      T := nil;
      WriteLn('released')
    end.
    ''';

  { FreeOnTerminate: the worker holds a reference while Execute runs, so the
    owner may drop its own at once; the worker's release at the end of
    Execute is the last one and runs Destroy on the worker thread, which
    must not join itself. }
  SrcFreeOnTerminate =
    '''
    program P;
    uses Classes;
    type
      TWorker = class(TThread)
      protected
        procedure Execute; override;
      public
        destructor Destroy; override;
      end;
    var
      Go: Boolean;
      Destroyed: Boolean;
    procedure TWorker.Execute;
    begin
      while not Go do ;
      WriteLn('executed')
    end;
    destructor TWorker.Destroy;
    begin
      WriteLn('destroyed');
      inherited Destroy();
      Destroyed := True
    end;
    var T: TWorker;
    begin
      T := TWorker.Create(True);
      T.FreeOnTerminate := True;
      T.Start();
      T := nil;
      WriteLn('released');
      Go := True;
      while not Destroyed do ;
      WriteLn('done')
    end.
    ''';

  { FreeOnTerminate where the owner keeps its reference past the end of
    Execute: the owner's release is then the last one, and Destroy joins. }
  SrcFreeOnTerminateOwnerOutlives =
    '''
    program P;
    uses Classes;
    type
      TWorker = class(TThread)
      protected
        procedure Execute; override;
      public
        destructor Destroy; override;
      end;
    procedure TWorker.Execute;
    begin
      WriteLn('executed')
    end;
    destructor TWorker.Destroy;
    begin
      WriteLn('destroyed');
      inherited Destroy()
    end;
    var T: TWorker;
    begin
      T := TWorker.Create(True);
      T.FreeOnTerminate := True;
      T.Start();
      T.WaitFor();
      WriteLn(T.Finished);
      T := nil;
      WriteLn('done')
    end.
    ''';

  { FreeOnTerminate is read when the thread starts; setting it later is a
    mistake the class reports rather than ignores. }
  SrcFreeOnTerminateAfterStart =
    '''
    program P;
    uses SysUtils, Classes;
    type
      TWorker = class(TThread)
      protected
        procedure Execute; override;
      end;
    procedure TWorker.Execute;
    begin
    end;
    var T: TWorker;
    begin
      T := TWorker.Create(False);
      try
        T.FreeOnTerminate := True;
        WriteLn('accepted')
      except
        on E: Exception do
          WriteLn('rejected')
      end;
      WriteLn(T.FreeOnTerminate);
      T := nil
    end.
    ''';

  { The usual TThread subclass: inherited Create(False) first, fields after.
    The constructor gives a thread started inside it every chance to run
    first (it waits for Execute, up to a second); Execute must still see the
    field the constructor set. }
  SrcThreadFields =
    '''
    program P;
    uses Classes;
    type
      TWorker = class(TThread)
      protected
        FValue: Int;
        procedure Execute; override;
      public
        constructor Create;
      end;
    var
      Started: Boolean;
    constructor TWorker.Create;
    var
      I: Int;
    begin
      inherited Create(False);
      I := 0;
      while (not Started) and (I < 100) do
      begin
        Sleep(10);
        I := I + 1
      end;
      Self.FValue := 42
    end;
    procedure TWorker.Execute;
    begin
      Started := True;
      WriteLn(Self.FValue)
    end;
    var T: TWorker;
    begin
      T := TWorker.Create();
      T.WaitFor();
      WriteLn('done')
    end.
    ''';

{ ------------------------------------------------------------------ }
{ Tests                                                                }
{ ------------------------------------------------------------------ }

procedure TE2EThreadingTests.TestRun_Thread_BasicExecute;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcBasicExecute, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'worker' + LE + 'main' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_WaitForBlocksUntilDone;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcWaitForBlocks, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'slow-done' + LE + 'after-wait' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_Terminate_Flag;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcTerminateFlag, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'True' + LE + 'ok' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_FinishedAfterExecute;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcFinishedFlag, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'False' + LE + 'True' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_MultipleThreads;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcMultipleThreads, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', '6' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_CriticalSection_MutexProtectsCounter;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcCriticalSection, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', '2000' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_ReleaseTerminatesRunningThread;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcReleaseTerminates, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'True' + LE + 'released' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_ReleaseAfterExecuteBegan_Terminates;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcReleaseAfterExecuteBegan, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'True' + LE + 'released' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_FreeOnTerminate_DestroyedOnWorker;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcFreeOnTerminate, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'released' + LE + 'executed' + LE + 'destroyed' + LE +
    'done' + LE, Output)
end;

const
  { Execute holds a reference to its thread while the owner lets go, so the
    release at Execute's end destroys the instance on the thread itself.
    The bytes of the freed instance must keep the allocator's poison: Run
    wrote Finished into them after Execute returned. }
  SrcDestroyedOnItself =
    '''
    program P;
    uses SysUtils, Classes, Sync.Atomics;
    type
      THolder = class(TThread)
      protected
        procedure Execute; override;
      end;
      TNothing = class(TThread)
      protected
        procedure Execute; override;
      end;
    var
      Go, Held: TAtomicInt32;
      Addr: ^Byte;
      T: THolder;
      N: TNothing;
      I, Touched: Int;

    procedure THolder.Execute;
    var
      Keep: THolder;
    begin
      Keep := Self;
      Held.Store(1, moRelease);
      while Go.Load(moAcquire) = 0 do
        Sleep(1);
    end;

    procedure TNothing.Execute;
    begin
    end;

    begin
      T := THolder.Create(False);
      Addr := Pointer(T);
      while Held.Load(moAcquire) = 0 do
        Sleep(1);
      T := nil;
      Go.Store(1, moRelease);
      Sleep(100);
      { Start joins the thread that was destroyed on itself }
      N := TNothing.Create(False);
      N.WaitFor();
      Touched := 0;
      { past the class pointer and the reference count: the fields }
      for I := 16 to 19 do
        if (Addr + I)^ <> $AA then
          Touched := Touched + 1;
      WriteLn('touched ', Touched);
    end.
    ''';

procedure TE2EThreadingTests.TestRun_Thread_DestroyedOnItself_NotTouchedAfter;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  {$IFDEF WINDOWS}
  Ignore('needs a POSIX shell to build the poisoned RTL'); Exit;
  {$ENDIF}
  AssertTrue('compile+run: ' + Output, CompileAndRunWithRtlSymbol(SrcDestroyedOnItself, 'BLAISE_MEMPOISON', False, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'touched 0' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_FreeOnTerminate_OwnerOutlives;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcFreeOnTerminateOwnerOutlives, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'executed' + LE + 'True' + LE + 'destroyed' + LE +
    'done' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_FreeOnTerminate_AfterStart_Rejected;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcFreeOnTerminateAfterStart, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'rejected' + LE + 'False' + LE, Output)
end;

{ BUG-20261223-tthread-start-failure-silent: Start returned as if nothing
  had happened, and the thread never ran. }
procedure TE2EThreadingTests.TestRun_Thread_CreationRefused_RaisesAndLeaksNothing;
const
  Src = '''
    program refused;
    uses SysUtils, Classes;
    type
      TW = class(TThread)
        Name: string;
        constructor Create(ASuspended: Boolean);
        destructor Destroy; override;
        procedure Execute; override;
      end;
    constructor TW.Create(ASuspended: Boolean);
    begin
      inherited Create(ASuspended);
      Name := 'thread ' + IntToStr(1);
      FreeOnTerminate := True;
      StackSize := Int64(1) shl 62;
    end;
    destructor TW.Destroy;
    begin
      WriteLn('destroyed ', Name);
      inherited Destroy();
    end;
    procedure TW.Execute;
    begin
      WriteLn('ran');
    end;
    var T: TW;
    begin
      T := TW.Create(True);
      try
        T.Start();
      except
        on E: EThread do WriteLn('Start raised');
      end;
      T := nil;
      try
        T := TW.Create(False);
      except
        on E: EThread do WriteLn('Create raised');
      end;
      WriteLn(T = nil);
    end.
    ''';
var
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  if FileExists('/proc/cpuinfo') then
  begin
    Lines := TStringList.Create();
    Lines.LoadFromFile('/proc/cpuinfo');
    if Pos('VirtualApple', Lines.Text) >= 0 then
    begin
      Ignore('Rosetta aborts on an impossible mapping');
      Exit
    end
  end;
  AssertRTLRunsOnAll(Src, 'Start raised' + LE + 'destroyed thread 1' + LE +
    'destroyed thread 1' + LE + 'Create raised' + LE + 'True' + LE, 0);
  AssertLeakFreeOnAll(Src, 'Create raised');
end;

{ Create(False) starts the thread in AfterConstruction, once the subclass
  constructor -- inherited Create(False) first, fields after -- has
  returned (as Delphi and FPC do); it used to start inside TThread.Create,
  and Execute read the field before it was set. }
procedure TE2EThreadingTests.TestRun_Thread_SubclassFieldsSetBeforeExecute;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcThreadFields, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', '42' + LE + 'done' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_Thread_InheritedDestroy_CleanExit;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcDestroyCleanExit, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'ran' + LE + 'clean' + LE, Output)
end;

const
  { A job whose owner lets it go while Execute runs, and whose Execute hands
    the job to a closure that outlives the call (as a UI's posted callback
    names its job).  CTOR is replaced by the constructor's extra statement. }
  SrcThreadClosure =
    '''
    program P;
    uses SysUtils, Classes;
    type
      TProc = reference to procedure;
      TJob = class(TThread)
      protected
        procedure Execute; override;
      public
        constructor Create();
      end;
    var
      Posted: TProc;
      Lock: TCriticalSection;
    constructor TJob.Create();
    begin
      inherited Create(False);
      CTOR
    end;
    procedure TJob.Execute;
    var
      Job: TJob;
    begin
      Sleep(100);
      Job := Self;
      Lock.Enter();
      try
        Posted := procedure begin if Job <> nil then WriteLn('delivered'); end;
      finally
        Lock.Leave();
      end;
    end;
    var
      J: TJob;
      Done: Boolean;
    begin
      Lock := TCriticalSection.Create();
      J := TJob.Create();
      J := nil;
      repeat
        Lock.Enter();
        try
          Done := Posted <> nil;
        finally
          Lock.Leave();
        end;
        if not Done then
          Sleep(5);
      until Done;
      Posted();
      Posted := nil;
      WriteLn('done')
    end.
    ''';

function ThreadClosureSrc(const ACtor: string): string;
var
  I: Int;
begin
  I := Pos('CTOR', SrcThreadClosure);
  Result := Copy(SrcThreadClosure, 0, I) + ACtor +
    Copy(SrcThreadClosure, I + 4, Length(SrcThreadClosure));
end;

{ A closure that holds the thread and outlives Execute is warned at compile
  time unless the constructor sets FreeOnTerminate; with it set, the job an
  owner let go of mid-Execute delivers and is destroyed cleanly. }
procedure TE2EThreadingTests.TestRun_ThreadClosure_WarnedUnlessFreeOnTerminate;
var
  BinFile, ToolOut, Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertEquals('compiles', 0, CompileNativeCLI(ThreadClosureSrc(''),
    False, '', BinFile, ToolOut));
  AssertTrue('warned: ' + ToolOut, Pos('holds the thread (through ''Job'')', ToolOut) >= 0);
  AssertEquals('compiles', 0, CompileNativeCLI(ThreadClosureSrc('FreeOnTerminate := True;'), False, '', BinFile, ToolOut));
  AssertFalse('not warned: ' + ToolOut, Pos('holds the thread', ToolOut) >= 0);
  AssertTrue('compile+run', CompileAndRunWithRTL(ThreadClosureSrc('FreeOnTerminate := True;'), Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'delivered' + LE + 'done' + LE, Output)
end;

const
  SrcThreadVarMain =
    '''
    program P;
    threadvar
      Counter: Int;
    begin
      Counter := 42;
      WriteLn(Counter)
    end.
    ''';

procedure TE2EThreadingTests.TestRun_ThreadVar_MainThread_ReadWrite;
var
  Output: string;
  RCode:  Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcThreadVarMain, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', '42' + LE, Output)
end;

const
  SrcThreadVarMixed =
    '''
    program P;
    var
      G: Int;
    threadvar
      T: Int;
    begin
      G := 10;
      T := 20;
      WriteLn(G + T)
    end.
    ''';

procedure TE2EThreadingTests.TestRun_ThreadVar_MixedWithGlobalVar;
var
  Output: string;
  RCode:  Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcThreadVarMixed, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', '30' + LE, Output)
end;

const
  { A RECORD-typed threadvar mutated and read back per-thread.  Each thread
    stamps its own id into the record-field threadvar, then spins re-reading it
    and asserting it never changes.  If the record threadvar is addressed
    statically (leaq Name(%rip)) instead of via TLS (%fs:0 + @tpoff), all
    threads share one slot and clobber each other -> 'CORRUPT'.  Scalar
    threadvars already use TLS; the bug was that record/aggregate threadvar
    field access bypassed it. }
  SrcThreadVarRecordIsolation =
    '''
    program P;
    uses Classes;
    type
      TRec = record
        Tag: Int;
      end;
      TStampThread = class(TThread)
        MyId: Int;
      protected
        procedure Execute; override;
      end;
    threadvar
      TVR: TRec;
    var
      Corrupt: Int;
    procedure TStampThread.Execute;
    var I: Int;
    begin
      TVR.Tag := Self.MyId;
      for I := 0 to 200000 do
        if TVR.Tag <> Self.MyId then
        begin
          Corrupt := 1;
          Exit
        end
    end;
    var
      A, B, C: TStampThread;
    begin
      Corrupt := 0;
      A := TStampThread.Create(True);
      B := TStampThread.Create(True);
      C := TStampThread.Create(True);
      A.MyId := 11;
      B.MyId := 22;
      C.MyId := 33;
      A.Start();
      B.Start();
      C.Start();
      A.WaitFor();
      B.WaitFor();
      C.WaitFor();
      if Corrupt = 0 then
        WriteLn('ok')
      else
        WriteLn('CORRUPT')
    end.
    ''';

procedure TE2EThreadingTests.TestRun_ThreadVar_RecordField_PerThreadIsolation;
var
  Output: string;
  RCode:  Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcThreadVarRecordIsolation, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'ok' + LE, Output)
end;

const
  { Same per-thread isolation guarantee, but the record threadvar is accessed
    through METHOD CALLS (GR.Put / GR.Get) rather than direct field access.  The
    method-call receiver ladder loads the record base too, and used the same
    static `leaq Name(%rip)` for a global receiver — so this exercises the
    receiver-load path specifically. }
  SrcThreadVarRecordMethod =
    '''
    program P;
    uses Classes;
    type
      TRec = record
        N: Int;
        procedure Put(V: Int);
        function Get: Int;
      end;
      TStampThread = class(TThread)
        MyId: Int;
      protected
        procedure Execute; override;
      end;
    procedure TRec.Put(V: Int);
    begin
      N := V
    end;
    function TRec.Get: Int;
    begin
      Result := N
    end;
    threadvar
      GR: TRec;
    var
      Corrupt: Int;
    procedure TStampThread.Execute;
    var I: Int;
    begin
      GR.Put(Self.MyId);
      for I := 0 to 200000 do
        if GR.Get() <> Self.MyId then
        begin
          Corrupt := 1;
          Exit
        end
    end;
    var
      A, B, C: TStampThread;
    begin
      Corrupt := 0;
      A := TStampThread.Create(True);
      B := TStampThread.Create(True);
      C := TStampThread.Create(True);
      A.MyId := 11;
      B.MyId := 22;
      C.MyId := 33;
      A.Start();
      B.Start();
      C.Start();
      A.WaitFor();
      B.WaitFor();
      C.WaitFor();
      if Corrupt = 0 then
        WriteLn('ok')
      else
        WriteLn('CORRUPT')
    end.
    ''';

procedure TE2EThreadingTests.TestRun_ThreadVar_RecordMethod_PerThreadIsolation;
var
  Output: string;
  RCode:  Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcThreadVarRecordMethod, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'ok' + LE, Output)
end;

const
  { @ThreadVar must be the PER-THREAD address.  The native backend used a
    static leaq Name(%rip) for the address-of form (value access was already
    TLS-correct), so every thread's @TV aliased one slot: a write through
    the pointer landed in the shared slot while the TLS read saw the
    thread's own zero-initialised copy -> 'CORRUPT'.  Also asserts the
    addresses observed by concurrent threads are pairwise distinct — the
    property runtime.mem's MyTid identity relies on. }
  SrcThreadVarAddressOf =
    '''
    program P;
    uses Classes, runtime.atomic;
    type
      TAddrThread = class(TThread)
        MyId: Int64;
        Slot: Int;
      protected
        procedure Execute; override;
      end;
    threadvar
      TV: Int64;
    var
      Corrupt, Ready: Int;
      Addrs: array[0..2] of Int64;
    procedure TAddrThread.Execute;
    var
      P: ^Int64;
      I: Int;
    begin
      P := @TV;
      Addrs[Self.Slot] := Int64(UInt(P));
      { stay alive until all three have taken @TV: a thread that has already
        exited may hand its thread-local block to a later one, so distinct
        addresses are only guaranteed among threads alive together }
      _AtomicAddInt32(@Ready, 1);
      while _AtomicAddInt32(@Ready, 0) < 3 do ;
      P^ := Self.MyId;
      for I := 0 to 200000 do
        if TV <> Self.MyId then
        begin
          Corrupt := 1;
          Exit
        end
    end;
    var
      A, B, C: TAddrThread;
    begin
      Corrupt := 0;
      Ready := 0;
      A := TAddrThread.Create(True);
      B := TAddrThread.Create(True);
      C := TAddrThread.Create(True);
      A.MyId := 11; A.Slot := 0;
      B.MyId := 22; B.Slot := 1;
      C.MyId := 33; C.Slot := 2;
      A.Start();
      B.Start();
      C.Start();
      A.WaitFor();
      B.WaitFor();
      C.WaitFor();
      if (Addrs[0] = Addrs[1]) or (Addrs[0] = Addrs[2])
         or (Addrs[1] = Addrs[2]) then
        Corrupt := 2;
      if Corrupt = 0 then
        WriteLn('ok')
      else
        WriteLn('CORRUPT ' + IntToStr(Corrupt))
    end.
    ''';

procedure TE2EThreadingTests.TestRun_ThreadVar_AddressOf_PerThreadIsolation;
var
  Output: string;
  RCode:  Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcThreadVarAddressOf, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'ok' + LE, Output)
end;

const
  SrcPerThreadAlloc =
    '''
    program P;
    uses Classes;
    type
      TAllocThread = class(TThread)
      private
        FOk: Int;
      protected
        procedure Execute; override;
      end;
    procedure TAllocThread.Execute;
    var
      P1, P2: Pointer;
      I1, I2: ^Int;
    begin
      P1 := GetMem(32);
      P2 := GetMem(64);
      I1 := P1;
      I2 := P2;
      I1^ := 111;
      I2^ := 222;
      if (I1^ = 111) and (I2^ = 222) then
        Self.FOk := 1
      else
        Self.FOk := 0;
      FreeMem(P2);
      FreeMem(P1)
    end;
    var
      A, B: TAllocThread;
    begin
      A := TAllocThread.Create(True);
      B := TAllocThread.Create(True);
      A.FOk := 0;
      B.FOk := 0;
      A.Start();
      B.Start();
      A.WaitFor();
      B.WaitFor();
      WriteLn(A.FOk + B.FOk)
    end.
    ''';

procedure TE2EThreadingTests.TestRun_PerThreadAllocator_IndependentAllocs;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcPerThreadAlloc, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', '2' + LE, Output)
end;

const
  SrcAtomicARC =
    '''
    program P;
    uses Classes;
    type
      TSharedData = class
        Value: Int;
      end;
      TArcThread = class(TThread)
        Shared: TSharedData;
      protected
        procedure Execute; override;
      end;
    procedure TArcThread.Execute;
    var
      Local: TSharedData;
      I: Int;
    begin
      for I := 0 to 999 do
      begin
        Local := Self.Shared;
        if Local.Value <> 42 then
        begin
          WriteLn('CORRUPT');
          Exit
        end;
        Local := nil
      end
    end;
    var
      S: TSharedData;
      A, B, C: TArcThread;
    begin
      S := TSharedData.Create();
      S.Value := 42;
      A := TArcThread.Create(True);
      B := TArcThread.Create(True);
      C := TArcThread.Create(True);
      A.Shared := S;
      B.Shared := S;
      C.Shared := S;
      A.Start();
      B.Start();
      C.Start();
      A.WaitFor();
      B.WaitFor();
      C.WaitFor();
      WriteLn('ok')
    end.
    ''';

procedure TE2EThreadingTests.TestRun_AtomicARC_SharedObject_NoCorruption;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcAtomicARC, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'ok' + LE, Output)
end;

procedure TE2EThreadingTests.TestRun_ClassRelease_UnretainedPairWhileDying_DestroysOnce;
const
  { BUG-20261219-classrelease-dying-race: the last release took the count
    to 0 and only then parked it at CLASS_DYING, so another thread retaining
    and releasing the instance through an [Unretained] pointer in between
    took it 0 -> 1 -> 0 and destroyed it a second time.  The window is
    held open deterministically: the release zeroes the instance's weak
    slots before the destructor runs, and 100000 of them take a while.  The
    slot registered last is zeroed first, so the poker sees it go nil while
    the release is still inside the window, and makes its pair then.  The
    destructor keeps the block alive until the poker is done with it. }
  Src = '''
    program cr;
    uses SysUtils, Classes;
    const
      SLOTS = 100000;
      PAIRS = 2000;
    type
      TTarget = class
        destructor Destroy; override;
      end;
      THolder = class
        [Weak] Ref: TTarget;
      end;
      TPoker = class(TThread)
        procedure Execute; override;
      end;
    threadvar
      GOnPoker: Boolean;
    var
      GTarget: TTarget;
      [Unretained] GRaw: TTarget;
      GWatch: THolder;
      GReady, GDone: Boolean;
      GDestroyed: Int32;
      GHolders: array of THolder;
    destructor TTarget.Destroy;
    begin
      Inc(GDestroyed);
      if not GOnPoker then
        while not GDone do ;
      inherited Destroy();
    end;
    procedure TPoker.Execute;
    var
      L: TTarget;
      I: Int;
    begin
      GOnPoker := True;
      GReady := True;
      while GWatch.Ref <> nil do ;
      { a retain and release pair, repeated: the window is open for as long
        as the release zeroes the slots, so a poker scheduled late on a
        loaded machine still lands pairs inside it }
      for I := 1 to PAIRS do
      begin
        L := GRaw;
        L := nil;
      end;
      GDone := True;
    end;
    var
      I: Int;
      P: TPoker;
    begin
      GTarget := TTarget.Create();
      GRaw := GTarget;
      SetLength(GHolders, SLOTS);
      for I := 0 to SLOTS - 1 do
      begin
        GHolders[I] := THolder.Create();
        GHolders[I].Ref := GTarget;
      end;
      GWatch := THolder.Create();
      GWatch.Ref := GTarget;
      P := TPoker.Create(False);
      while not GReady do ;
      GTarget := nil;
      P.WaitFor();
      WriteLn('destroyed=', GDestroyed);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(Src, Output, RCode));
  AssertEquals('stdout', 'destroyed=1' + LE, Output);
  AssertEquals('exit code', 0, RCode)
end;

procedure TE2EThreadingTests.TestRun_WeakLoad_LiveDeadAndDying;
const
  { _WeakLoad returns the target with a reference added, so it outlives its
    last owner until released; nil once destroyed; and a weak slot assigned
    an instance already being destroyed (from its own destructor) is left
    nil, not pointing at the block about to be freed.  The slots are plain
    pointers registered through _WeakAssign, as compiled code registers a
    [Weak] one: the address of a [Weak] field cannot be taken. }
  Src = '''
    program wl;
    type
      TTarget = class
        destructor Destroy; override;
      end;
      THolder = class
        Ref: Pointer;
      end;
    function _WeakLoad(Slot: Pointer): Pointer; external name '_WeakLoad';
    procedure _WeakAssign(Slot, Target: Pointer); external name '_WeakAssign';
    procedure _ClassRelease(P: Pointer); external name '_ClassRelease';
    var
      GHolder, GLate: THolder;
      GDestroyed: Int;
    destructor TTarget.Destroy;
    begin
      Inc(GDestroyed);
      _WeakAssign(@GLate.Ref, Pointer(Self));
      inherited Destroy();
    end;
    var
      T: TTarget;
      P: Pointer;
    begin
      GHolder := THolder.Create();
      GLate := THolder.Create();
      WriteLn('empty ', _WeakLoad(@GHolder.Ref) = nil);
      T := TTarget.Create();
      _WeakAssign(@GHolder.Ref, Pointer(T));
      P := _WeakLoad(@GHolder.Ref);
      WriteLn('live ', P = Pointer(T));
      T := nil;
      WriteLn('held ', GDestroyed);
      _ClassRelease(P);
      WriteLn('released ', GDestroyed);
      WriteLn('gone ', _WeakLoad(@GHolder.Ref) = nil);
      WriteLn('late ', GLate.Ref = nil);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(Src, Output, RCode));
  AssertEquals('stdout',
    'empty True' + LE + 'live True' + LE + 'held 0' + LE + 'released 1' + LE +
    'gone True' + LE + 'late True' + LE, Output);
  AssertEquals('exit code', 0, RCode)
end;

procedure TE2EThreadingTests.TestRun_WeakLoad_AgainstLastRelease_NeverSeesDestroyed;
const
  { One thread drops the last owner of an instance over and over; another
    reads it through _WeakLoad.  A load that returned an instance must find
    it alive for as long as it holds the reference it was given: the
    destructor clears Magic, so a destroyed instance shows as 0. }
  Src = '''
    program wl2;
    uses SysUtils, Classes;
    const
      ROUNDS = 200000;
    type
      TTarget = class
        Magic: Int;
        constructor Create();
        destructor Destroy; override;
      end;
      THolder = class
        Ref: Pointer;
      end;
      TReader = class(TThread)
        procedure Execute; override;
      end;
    function _WeakLoad(Slot: Pointer): Pointer; external name '_WeakLoad';
    procedure _WeakAssign(Slot, Target: Pointer); external name '_WeakAssign';
    procedure _ClassRelease(P: Pointer); external name '_ClassRelease';
    threadvar
      GDestroyed: Int;
    var
      GOwner: TTarget;
      GHolder: THolder;
      GStop: Boolean;
      GSeen, GBad, GReaderDestroyed: Int;
    constructor TTarget.Create();
    begin
      Magic := 4660;
    end;
    destructor TTarget.Destroy;
    begin
      Magic := 0;
      Inc(GDestroyed);
      inherited Destroy();
    end;
    procedure TReader.Execute;
    var
      P: Pointer;
      T: TTarget;
      I: Int;
    begin
      while not GStop do
      begin
        P := _WeakLoad(@GHolder.Ref);
        if P <> nil then
        begin
          T := TTarget(P);
          for I := 1 to 50 do
            if T.Magic <> 4660 then
              Inc(GBad);
          Inc(GSeen);
          T := nil;
          _ClassRelease(P);
        end;
      end;
      GReaderDestroyed := GDestroyed;
    end;
    var
      I: Int;
      R: TReader;
      N: TTarget;
    begin
      GHolder := THolder.Create();
      GOwner := TTarget.Create();
      _WeakAssign(@GHolder.Ref, Pointer(GOwner));
      R := TReader.Create(False);
      for I := 1 to ROUNDS do
      begin
        N := TTarget.Create();
        _WeakAssign(@GHolder.Ref, Pointer(N));
        GOwner := N;
        N := nil;
      end;
      GStop := True;
      R.WaitFor();
      GOwner := nil;
      WriteLn('bad=', GBad);
      { the destructor runs on either thread: each counts its own }
      WriteLn('destroyed=', GDestroyed + GReaderDestroyed, ' of ', ROUNDS + 1);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(Src, Output, RCode));
  AssertEquals('stdout', 'bad=0' + LE + 'destroyed=' + IntToStr(200001) +
    ' of 200001' + LE, Output);
  AssertEquals('exit code', 0, RCode)
end;

procedure TE2EThreadingTests.TestRun_WeakReads_AgainstLastRelease_NeverSeeDestroyed;
const
  { The main thread replaces the only owner of a target a million times;
    a reader thread reads the weak fields that point at it.  Every read
    that yields a target must find it alive while it is used: the
    destructor clears Magic, so Bad() counts reads of a destroyed target.
    Before the fix a weak read was a plain load then a retain, and the
    reader crashed or counted bad reads. }
  Src = '''
    program wr1;
    uses SysUtils, Classes;
    const
      ROUNDS = 1000000;
    type
      IProbe = interface
        function Bad(): Int;
      end;
      TTarget = class(TObject, IProbe)
        Magic: Int;
        constructor Create();
        destructor Destroy; override;
        function Bad(): Int;
      end;
      THolder = class
        [Weak] Ref: TTarget;
        [Weak] RefI: IProbe;
      end;
      TReader = class(TThread)
        procedure Execute; override;
      end;
    threadvar
      GDestroyed: Int;
    var
      GOwner: TTarget;
      GHolder: THolder;
      GStop: Boolean;
      GSeen, GBad, GReaderDestroyed: Int;
    constructor TTarget.Create();
    begin
      Magic := 4660;
    end;
    destructor TTarget.Destroy;
    begin
      Magic := 0;
      Inc(GDestroyed);
      inherited Destroy();
    end;
    function TTarget.Bad(): Int;
    var
      I: Int;
    begin
      Result := 0;
      if Self = nil then
        Exit;
      for I := 1 to 20 do
        if Magic <> 4660 then
          Inc(Result);
    end;
    procedure TReader.Execute;
    var
      T: TTarget;
      I: IProbe;
    begin
      while not GStop do
      begin
        { a weak field read into a strong variable }
        T := GHolder.Ref;
        if T <> nil then
        begin
          Inc(GBad, T.Bad());
          Inc(GSeen);
        end;
        T := nil;
        { a weak field read as a method receiver }
        Inc(GBad, GHolder.Ref.Bad());
        { a weak interface field read }
        I := GHolder.RefI;
        if I <> nil then
          Inc(GBad, I.Bad());
        I := nil;
      end;
      GReaderDestroyed := GDestroyed;
    end;
    var
      I: Int;
      R: TReader;
      N: TTarget;
    begin
      GHolder := THolder.Create();
      GOwner := TTarget.Create();
      GHolder.Ref := GOwner;
      GHolder.RefI := GOwner;
      R := TReader.Create(False);
      for I := 1 to ROUNDS do
      begin
        N := TTarget.Create();
        GHolder.Ref := N;
        GHolder.RefI := N;
        GOwner := N;
        N := nil;
      end;
      GStop := True;
      R.WaitFor();
      GOwner := nil;
      WriteLn('bad=', GBad);
      WriteLn('destroyed=', GDestroyed + GReaderDestroyed, ' of ', ROUNDS + 1);
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(Src, Output, RCode));
  AssertEquals('output',
    'bad=0' + LE + 'destroyed=1000001 of 1000001' + LE, Output);
  AssertEquals('exit code', 0, RCode)
end;

procedure TE2EThreadingTests.TestRun_WeakSelfClosure_AgainstLastRelease_NeverSeesDestroyed;
const
  { A reader thread calls [Weak Self] probes while the main thread drops
    their targets one by one.  The probe holds Self for the call, so it
    sees a live target or none.  Before the fix the thunk read Self from
    its environment without retaining it, and counted bad reads. }
  Src = '''
    program wr2;
    uses SysUtils, Classes;
    const
      COUNT = 20000;
    type
      TProbe = reference to function: Int;
      TTarget = class
        Magic: Int;
        constructor Create();
        destructor Destroy; override;
        function MakeProbe(): TProbe;
      end;
      TReader = class(TThread)
        procedure Execute; override;
      end;
    var
      GProbes: array of TProbe;
      GTargets: array of TTarget;
      GCur: Int;
      GStop: Boolean;
      GBad: Int;
    constructor TTarget.Create();
    begin
      Magic := 4660;
    end;
    destructor TTarget.Destroy;
    begin
      Magic := 0;
      inherited Destroy();
    end;
    function TTarget.MakeProbe(): TProbe;
    begin
      { [Weak Self]: the probe must not keep its target alive, and must see a
        live target or none }
      Result := function [Weak Self]: Int
        var
          I: Int;
        begin
          Result := 0;
          if Self = nil then
            Exit;
          for I := 1 to 20 do
            if Magic <> 4660 then
              Inc(Result);
        end;
    end;
    procedure TReader.Execute;
    var
      P: TProbe;
    begin
      while not GStop do
      begin
        P := GProbes[GCur];
        Inc(GBad, P());
      end;
    end;
    var
      I, J: Int;
      R: TReader;
    begin
      SetLength(GProbes, COUNT);
      SetLength(GTargets, COUNT);
      for I := 0 to COUNT - 1 do
      begin
        GTargets[I] := TTarget.Create();
        GProbes[I] := GTargets[I].MakeProbe();
      end;
      R := TReader.Create(False);
      for I := 0 to COUNT - 1 do
      begin
        GCur := I;
        for J := 1 to 200 do ;
        GTargets[I] := nil;
      end;
      GStop := True;
      R.WaitFor();
      WriteLn('bad=', GBad);
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(Src, Output, RCode));
  AssertEquals('output', 'bad=0' + LE, Output);
  AssertEquals('exit code', 0, RCode)
end;

procedure TE2EThreadingTests.TestRun_WeakRecordFields_FollowTheRecord;
const
  Src = '''
    program wrf;
    uses SysUtils, Generics.Collections;
    type
      INamed = interface
        function Named(): string;
      end;
      TNode = class(TObject, INamed)
        Name: string;
        constructor Create(const S: string);
        destructor Destroy; override;
        function Named(): string;
      end;
      TInner = record
        [Weak] W: TNode;
        [Weak] I: INamed;
        S: string;
      end;
      TRec = record
        N: Int32;
        In1: TInner;
        Arr: array[0..1] of TInner;
      end;
      TGRec<T> = record
        [Weak] G: T;
      end;
      THolder = class
        R: TRec;
        A: array[0..2] of TRec;
      end;
      TFn = reference to function(): string;
    constructor TNode.Create(const S: string); begin Name := S end;
    destructor TNode.Destroy; begin WriteLn('-', Name) end;
    function TNode.Named(): string; begin Result := Name end;
    function Show(const R: TRec): string;
    var
      N: TNode;
      I: INamed;
    begin
      Result := '';
      N := R.In1.W;
      if N <> nil then Result := Result + N.Name else Result := Result + '.';
      I := R.In1.I;
      if I <> nil then Result := Result + I.Named() else Result := Result + '.';
      N := R.Arr[1].W;
      if N <> nil then Result := Result + N.Name else Result := Result + '.';
      if R.Arr[1].I = nil then Result := Result + '.' else Result := Result + '+';
      if R.In1.W = nil then Result := Result + '.' else Result := Result + '+';
    end;
    function Make(N: TNode): TRec;
    begin
      Result.In1.W := N;
      Result.In1.I := N;
      Result.Arr[1].W := N;
      Result.Arr[1].I := N;
      Result.In1.S := N.Name;
    end;
    function Same(const R: TRec): TRec;
    begin
      Result := R;
    end;
    function ByValue(R: TRec): string;
    begin
      R.N := 1;
      Result := Show(R);
    end;
    function Captured(R: TRec): TFn;
    begin
      Result := function(): string begin Result := Show(R) end;
    end;
    procedure Fails(const R: TRec);
    var
      L: TRec;
    begin
      L := R;
      raise Exception.Create(Show(L));
    end;
    procedure Run();
    var
      N: TNode;
      R, R2: TRec;
      H: THolder;
      D, D2: array of TRec;
      L: TList<TRec>;
      M: TDictionary<string, TRec>;
      F: TFn;
      P: ^TRec;
      G, G2: TGRec<TNode>;
      I: Int32;
    begin
      N := TNode.Create('n');
      R := Make(N);
      R := R;
      R2 := Same(R);
      R2 := R2;
      H := THolder.Create();
      H.R := R2;
      H.A[1] := H.R;
      H.A[2] := Make(N);
      SetLength(D, 1);
      D[0] := H.A[1];
      for I := 2 to 300 do
      begin
        SetLength(D, I);
        D[I - 1] := D[I - 2];
      end;
      D2 := Copy(D, 10, 5);
      Insert(D2, D2, 2);
      Delete(D2, 0, 1);
      SetLength(D, 200);
      L := TList<TRec>.Create();
      M := TDictionary<string, TRec>.Create();
      for I := 0 to 99 do
      begin
        L.Add(D[I]);
        M.Add(IntToStr(I), L[I]);
      end;
      L.Delete(0);
      M.Remove('3');
      F := Captured(R);
      New(P);
      P^ := R;
      G.G := N;
      G2 := G;
      try
        Fails(R);
      except
        on E: Exception do WriteLn('raised ', E.Message);
      end;
      WriteLn(Show(R), ' ', Show(R2), ' ', Show(H.R), ' ', Show(H.A[1]), ' ',
        Show(H.A[2]), ' ', Show(D[0]), ' ', Show(D[199]), ' ', Show(D2[8]),
        ' ', Show(L[98]), ' ', Show(M['99']), ' ', F(), ' ', ByValue(R), ' ',
        Show(P^), ' ', G2.G.Name);
      N := nil;
      WriteLn(Show(R), ' ', Show(R2), ' ', Show(H.R), ' ', Show(H.A[1]), ' ',
        Show(H.A[2]), ' ', Show(D[0]), ' ', Show(D[199]), ' ', Show(D2[8]),
        ' ', Show(L[98]), ' ', Show(M['99']), ' ', F(), ' ', ByValue(R), ' ',
        Show(P^), ' ', G2.G = nil);
      { the same slots serve a new target }
      N := TNode.Create('m');
      H.R.In1.W := N;
      R := H.R;
      WriteLn(Show(R), ' ', Show(R2));
      Dispose(P);
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''';
var
  Live, Dead: string;
  I: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Live := '';
  Dead := '';
  for I := 1 to 13 do
  begin
    Live := Live + 'nnn++ ';
    Dead := Dead + '..... ';
  end;
  AssertRTLRunsOnAll(Src, 'raised nnn++' + LE + Live + 'n' + LE + '-n' + LE +
    Dead + 'True' + LE + 'm...+ .....' + LE + '-m' + LE + 'done' + LE, 0);
end;

procedure TE2EThreadingTests.TestRun_WeakRecordFields_ReferencesBalance;
const
  { The word of a weak slot is its box, whose count of slots is the Int32 at
    +24 (runtime.weak).  A copy that took no reference, or a lost one, shows
    in the count once the copies have gone. }
  Src = '''
    program wrb;
    uses SysUtils, Generics.Collections;
    type
      TRec = record
        [Weak] W: TObject;
        S: string;
      end;
      TFn = reference to function(): Int32;
    var
      GRec: TRec;
    function Refs(): Int32;
    var
      Slot: ^Pointer;
      Count: ^Int32;
    begin
      Slot := Pointer(@GRec);
      Count := Slot^ + 24;
      Result := Count^;
    end;
    function Pass(R: TRec): TRec;
    begin
      Result := R;
    end;
    function Keep(R: TRec): TFn;
    begin
      Result := function(): Int32 begin Result := Length(R.S) end;
    end;
    procedure Copies();
    var
      R, R2: TRec;
      SA, SB: array[0..3] of TRec;
      D, D2: array of TRec;
      L: TList<TRec>;
      M: TDictionary<Int32, TRec>;
      F: TFn;
      I: Int32;
    begin
      R := GRec;
      R := R;
      WriteLn('one copy ', Refs());
      R2 := Pass(Pass(R));
      SA[2] := R2;
      SB := SA;
      SB := SB;
      WriteLn('four ', Refs());
      L := TList<TRec>.Create();
      M := TDictionary<Int32, TRec>.Create();
      for I := 0 to 49 do
      begin
        SetLength(D, I + 1);
        D[I] := SB[2];
        L.Add(D[I]);
        M.Add(I, R);
      end;
      WriteLn('and 150 ', Refs());
      D2 := D;
      SetLength(D2, 30);
      WriteLn('and 30 ', Refs());
      Insert(Copy(D2, 0, 3), D2, 1);
      Delete(D2, 5, 10);
      D2 := D2 + D;
      F := Keep(R);
      WriteLn('closure ', F());
      L.Clear();
      M.Clear();
      try
        R2 := Pass(R);
        raise Exception.Create('x');
      except
        on E: Exception do WriteLn('caught');
      end;
    end;
    var
      O: TObject;
    begin
      O := TObject.Create();
      GRec.W := O;
      GRec.S := 'abc';
      WriteLn('start ', Refs());
      Copies();
      WriteLn('end ', Refs());
      Copies();
      WriteLn('end ', Refs());
    end.
    ''';
var
  Round: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Round := 'one copy 2' + LE + 'four 5' + LE + 'and 150 155' + LE +
    'and 30 185' + LE + 'closure 3' + LE + 'caught' + LE + 'end 1' + LE;
  AssertRTLRunsOnAll(Src, 'start 1' + LE + Round + Round, 0);
end;

procedure TE2EThreadingTests.TestRun_WeakInterfacePair_NeverMixed;
const
  { TA and TB answer Right() from their own Kind: the interface table of one
    with the object of the other answers False.  Two separate loads mixed
    most of the pairs read. }
  Src = '''
    program wip;
    uses Classes, Sync.Atomics;
    type
      IKind = interface
        function Right(): Boolean;
      end;
      TA = class(TObject, IKind)
        Kind: Int32;
        function Right(): Boolean;
      end;
      TB = class(TObject, IKind)
        Kind: Int32;
        function Right(): Boolean;
      end;
      THolder = class
        [Weak] W: IKind;
      end;
      TWriter = class(TThread)
        procedure Execute; override;
      end;
    var
      GH: THolder;
      GA: TA;
      GB: TB;
      [Weak] GW: IKind;
      GStop: TAtomicInt32;
    function TA.Right(): Boolean; begin Result := Kind = 1; end;
    function TB.Right(): Boolean; begin Result := Kind = 2; end;
    procedure TWriter.Execute;
    begin
      while GStop.Load(moAcquire) = 0 do
      begin
        GH.W := GA;
        GW := GB;
        GH.W := GB;
        GW := GA;
      end;
    end;
    var
      T: TWriter;
      I, Bad: Int32;
      K: IKind;
    begin
      GA := TA.Create();
      GA.Kind := 1;
      GB := TB.Create();
      GB.Kind := 2;
      GH := THolder.Create();
      T := TWriter.Create(False);
      for I := 1 to 300000 do
      begin
        K := GH.W;
        if (K <> nil) and not K.Right() then
          Bad := Bad + 1;
        K := GW;
        if (K <> nil) and not K.Right() then
          Bad := Bad + 1;
      end;
      GStop.Store(1, moRelease);
      T.WaitFor();
      WriteLn('mixed=', Bad);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(Src, Output, RCode));
  AssertEquals('stdout', 'mixed=0' + LE, Output);
  AssertEquals('exit code', 0, RCode);
end;

procedure TE2EThreadingTests.TestRun_WeakSlotsSharedByThreads_Consistent;
const
  { A load that yields a target must find its Tag: the destructor clears it.
    The slots are shared, so threads race to assign the same one, to move it
    between targets, and to release the targets it names. }
  Src = '''
    program wss;
    uses Classes, Sync.Atomics;
    const
      SLOTS = 64;
    type
      TN = class
        Tag: Int32;
        destructor Destroy; override;
      end;
      THolder = class
        [Weak] W: TN;
      end;
      TWork = class(TThread)
        Seed: Int32;
        procedure Execute; override;
      end;
    var
      GH: array[0..SLOTS - 1] of THolder;
      GBad, GLive: TAtomicInt32;
    destructor TN.Destroy;
    begin
      Tag := 0;
      GLive.FetchSub(1);
    end;
    procedure TWork.Execute;
    var
      I: Int32;
      Mine: array[0..15] of TN;
      R: TN;
      X: UInt32;
    begin
      X := UInt32(Seed);
      for I := 1 to 200000 do
      begin
        X := (X * 1103515245 + 12345) and $7FFFFFFF;
        case (X shr 16) and 3 of
          0:
            begin
              GLive.FetchAdd(1);
              R := TN.Create();
              R.Tag := 7;
              Mine[(X shr 8) and 15] := R;
            end;
          1: GH[(X shr 9) and 63].W := Mine[(X shr 20) and 15];
          2:
            begin
              R := GH[(X shr 9) and 63].W;
              if (R <> nil) and (R.Tag <> 7) then
                GBad.FetchAdd(1);
            end;
          3: Mine[(X shr 8) and 15] := nil;
        end;
        R := nil;
      end;
    end;
    var
      T: array[0..5] of TWork;
      I, Left: Int32;
    begin
      for I := 0 to SLOTS - 1 do
        GH[I] := THolder.Create();
      for I := 0 to 5 do
      begin
        T[I] := TWork.Create(True);
        T[I].Seed := I * 7919 + 1;
        T[I].Start();
      end;
      for I := 0 to 5 do
        T[I].WaitFor();
      for I := 0 to SLOTS - 1 do
        if GH[I].W <> nil then
          Left := Left + 1;
      WriteLn('bad=', GBad.Load(), ' left=', Left, ' live=', GLive.Load());
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(Src, Output, RCode));
  AssertEquals('stdout', 'bad=0 left=0 live=0' + LE, Output);
  AssertEquals('exit code', 0, RCode);
end;

initialization
  RegisterTest(TE2EThreadingTests);

end.
