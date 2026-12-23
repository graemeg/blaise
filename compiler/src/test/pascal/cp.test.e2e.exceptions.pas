{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.exceptions;

{ E2E tests for try/finally, try/except, raise, and typed exception handlers. }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EExceptionTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_Exceptions_Combined;
    procedure TestRun_FailedAs_RaisesEInvalidCast;
    { Regression for the alloc16-32 exception-frame bug:
      a bare try/finally with no locals, virtuals, or RTL use. }
    procedure TestRun_BareTryFinally;
    { an 'on E:' handler in the main program beside a procedure E: x86-64
      kept main's handler variable as a global labelled like the procedure
      ("duplicate label: E") }
    procedure TestRun_MainHandlerVarNamedLikeRoutine;
    { A class declared in a UNIT must reach the one TObject. }
    procedure TestRun_OnTObject_CatchesUnitDeclaredException;

    { Locals live in the stack frame around the exception frame.
      If the exception frame is undersized, setjmp clobbers them. }
    procedure TestRun_TryFinally_PreservesLocals;

    { Exception frame must not corrupt caller state when nested. }
    procedure TestRun_NestedTryFinally;

    { Virtual dispatch in expression position inside try/finally. }
    procedure TestRun_VirtualDispatchInsideTryFinally;

    { Non-local exit (Exit/Break) must run intervening finally bodies. }
    procedure TestRun_ExitThroughFinally;
    procedure TestRun_ExitValueThroughFinally;
    procedure TestRun_ExitThroughNestedFinally;
    procedure TestRun_BreakThroughFinally;

    { Typed except handlers }
    procedure TestRun_TypedExcept_CorrectHandlerMatched;
    procedure TestRun_TypedExcept_SubclassMatchesParentHandler;
    procedure TestRun_TypedExcept_UnmatchedReraises;
    procedure TestRun_TypedExcept_BareRaisePropagatesToOuter;
    procedure TestRun_TypedExcept_ElseBodyRunsWhenNoMatch;

    { String variable mutated in finally must be visible after re-raise. }
    procedure TestRun_FinallyStringMutation_SurvivesReraise;

    { Exit inside the second try block of a function must pop its exc frame;
      a later raise must still dispatch correctly (stale-frame regression). }
    procedure TestRun_ExitInSecondTry_LaterRaiseStillWorks;

    { The div/mod zero guard (emitted when SysUtils is in scope) must not
      disturb normal division.  Catchable-EDivByZero behaviour needs the
      stdlib loaded + linked, which the in-process harness cannot do; that
      is covered by the shell-out test in cp.test.cli.pas. }
    { A for-loop INSIDE a finally body is emitted twice (normal + exception
      path).  Both emissions must reuse the same hidden __for_end slot, and
      the loop must run correctly when reached via the exception path. }
    procedure TestRun_ForLoopInFinally_BothPaths;

    procedure TestRun_DivNonZero_StillWorks;

    { BUG-046: Exception.CreateFmt(fmt, [args]) with no declared CreateFmt
      method must desugar to Create(Format(fmt, [args])) — before the fix
      the args were silently dropped and Message came back empty. }
    procedure TestRun_CreateFmt_FormatsMessage;

    { BUG-20260721-reraise-shared-var-overretain: a bare raise out of a
      handler that binds a variable, caught by an outer handler binding the
      SAME name (the exception was destroyed first -- the outer handler read
      freed memory), a different name (both variables released one
      reference), with no variable, and twice up the chain.  The exception
      is destroyed exactly once, after its last use, and nothing leaks. }
    procedure TestRun_ReraiseFromBoundHandler_OwnsItsReference;
    { for loops in finally bodies that Exit, Break and Continue run inline
      before the finally's own emissions: arm64 numbered those loops past
      the registered hidden end slots, "store to '__for_end_N', which is
      neither a frame slot nor a global"
      (BUG-20261128-arm64-for-in-finally-exit) }
    procedure TestRun_ForLoopInFinally_NonLocalExit;
    { a finally body run inline on a non-local exit is emitted as at its
      own try statement: an Exit in it unwound the same frame again and the
      compiler recursed until it crashed, and a Break or Continue in it
      bound to a loop INSIDE the try body, the one the exit left
      (BUG-20261203-exit-in-inlined-finally-recursion) }
    procedure TestRun_NonLocalExitInsideInlinedFinally;
    { Exit, Break or Continue out of a body that runs with state saved on
      the machine stack drops that state: a finally body on the exception
      path discards the exception (it leaked), and the stack no longer
      grows by one slot per iteration (a million handled exceptions with
      Continue in the handler overflowed the arm64 stack)
      (BUG-20261203-nonlocal-exit-leaves-saved-exception) }
    procedure TestRun_NonLocalExitFromExceptionPath_DropsSavedState;
    { An 'on E:' variable named as a local of another type, a parameter
      or an enclosing handler's variable has a slot of its own: it shared
      the local's slot, so the record's bytes were released as an object
      (a crash), and an inner handler cleared the outer one's exception
      (BUG-20261223-on-var-shares-local-slot) }
    procedure TestRun_HandlerVarShadowingLocal_HasItsOwnSlot;
    { An 'on E:' variable named as a global has a slot of its own too: in
      a routine the handler's slot shadowed the global for the rest of the
      routine, and at program level the handler bound the global's storage
      (BUG-20261223-on-var-shadows-global) }
    procedure TestRun_HandlerVarShadowingGlobal_HasItsOwnSlot;
    { An anonymous method in a handler sees the handler's exception: the
      handler bound it into the frame slot while the closure read its
      environment (a crash), and with a local of the same name the closure
      read the local (BUG-20261223-closure-misses-on-var) }
    procedure TestRun_ClosureInHandler_SeesHandlerVar;
    { An anonymous method in a handler of the program's main block sees
      the handler's exception: it read the global of the same name, or
      failed to compile without one, since the main block's slot is
      global storage that the literal does not capture
      (BUG-20261223-main-closure-misses-on-var) }
    procedure TestRun_MainBlockClosureInHandler_SeesHandlerVar;
  end;

implementation

procedure TE2EExceptionTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-exceptions');
end;

const
  LE = #10;

  SrcBareTryFinally = '''
    program P;
    begin
      try
        WriteLn('in_try')
      finally
        WriteLn('in_finally')
      end
    end.
    ''';

  SrcPreservesLocals = '''
    program P;
    var A, B, C: Int;
    begin
      A := 11;
      B := 22;
      C := 33;
      try
        WriteLn(A);
        WriteLn(B);
        WriteLn(C)
      finally
        WriteLn(A + B + C)
      end
    end.
    ''';

  SrcNestedTryFinally = '''
    program P;
    begin
      try
        try
          WriteLn('inner_try')
        finally
          WriteLn('inner_fin')
        end
      finally
        WriteLn('outer_fin')
      end
    end.
    ''';

  { Exit inside a try/finally must run the finally body before leaving. }
  SrcExitThroughFinally = '''
    program P;
    procedure Run;
    begin
      try
        WriteLn('in_try');
        Exit;
        WriteLn('unreached')
      finally
        WriteLn('in_finally')
      end
    end;
    begin
      Run();
      WriteLn('after')
    end.
    ''';

  { Exit(X) from inside a try/finally must assign the result, run the finally
    body, then return the value to the caller.  Guards the refactor that
    replaces the 'Result := X; Exit;' workaround with 'Exit(X)' in source
    that sits inside try/finally. }
  SrcExitValueThroughFinally = '''
    program P;
    function Pick(b: Boolean): Int;
    begin
      Result := -1;
      try
        if b then Exit(42);
        WriteLn('unreached')
      finally
        WriteLn('in_finally')
      end;
      Result := 7
    end;
    begin
      WriteLn(Pick(True));
      WriteLn(Pick(False))
    end.
    ''';

  { Exit nested two levels deep must run both finally bodies, innermost first. }
  SrcExitThroughNestedFinally = '''
    program P;
    procedure Run;
    begin
      try
        try
          Exit
        finally
          WriteLn('inner_fin')
        end
      finally
        WriteLn('outer_fin')
      end
    end;
    begin
      Run();
      WriteLn('after')
    end.
    ''';

  { Break out of a loop from inside a try/finally must run the finally body. }
  SrcBreakThroughFinally = '''
    program P;
    var I: Int;
    begin
      for I := 0 to 3 do
      begin
        try
          if I = 2 then Break;
          WriteLn('iter')
        finally
          WriteLn('fin')
        end
      end;
      WriteLn('done')
    end.
    ''';

  { A for-loop in a finally body must run on BOTH exit paths.  DoIt(False)
    exits the try normally; DoIt(True) raises, so the finally's loop runs on
    the EXCEPTION path (its second emission).  Both sum 0+1+2 = 3.  With the
    slot-reuse bug the exception-path loop stored to an unregistered hidden
    bound slot (codegen error) — this pins the fix. }
  SrcForLoopInFinally = '''
    program P;
    type Exception = class FMessage: string; end;
    procedure DoIt(Boom: Boolean);
    var Acc, I: Int;
    begin
      Acc := 0;
      try
        if Boom then raise Exception.Create()
      finally
        for I := 0 to 2 do
          Acc := Acc + I;
        WriteLn(Acc)
      end
    end;
    begin
      DoIt(False);
      try
        DoIt(True)
      except
        on E: Exception do WriteLn('caught')
      end
    end.
    ''';

  SrcVirtualDispatchInTry = '''
    program P;
    type
      TNode = class
        function GetTag: Int; virtual;
      end;
      TMarkedNode = class(TNode)
        function GetTag: Int; override;
      end;
    function TNode.GetTag: Int;
    begin Result := 0 end;
    function TMarkedNode.GetTag: Int;
    begin Result := 1 end;
    var N: TNode; T: Int;
    begin
      N := TMarkedNode.Create();
      try
        T := N.GetTag();
        WriteLn(T)
      finally
        N.Free()
      end
    end.
    ''';

  { Non-zero divisor: the SysUtils-gated div/mod zero guard must not disturb
    normal division on either backend. }
  SrcDivNonZeroStillWorks = '''
    program P;
    uses SysUtils;
    var a, b: Int;
    begin
      a := 20; b := 4;
      WriteLn(a div b);
      WriteLn(a mod 7)
    end.
    ''';

  { BUG-046: CreateFmt desugars to Create(Format(...)); the message must
    carry the formatted text, not be dropped.  Exception declares Create
    (string) but NOT CreateFmt — the desugar must synthesize the Format
    call and bind it to Create. }
  SrcCreateFmtFormatsMessage = '''
    program P;
    type
      Exception = class
        FMessage: string;
        constructor Create(AMessage: string);
        property Message: string read FMessage;
      end;
      EFoo = class(Exception) end;
    constructor Exception.Create(AMessage: string);
    begin
      Self.FMessage := AMessage
    end;
    begin
      try
        raise EFoo.CreateFmt('code %d msg %s', [42, 'boom'])
      except
        on E: Exception do WriteLn(E.Message)
      end
    end.
    ''';

  SrcExcBase =
    '''
        program P;
        type
          Exception = class
            FMessage: string;
            property Message: string read FMessage;
          end;
          EFoo = class(Exception) end;
          EBar = class(EFoo) end;
        ''';

  SrcTypedExceptCorrect =
    SrcExcBase +
    '''
        var X: Int;
        begin
          X := 0;
          try
            raise EFoo.Create()
          except
            on E: EFoo do X := 42;
            on E: Exception do X := 1
          end;
          WriteLn(X)
        end.
        ''';

  SrcTypedExceptSubclass =
    SrcExcBase +
    '''
        var X: Int;
        begin
          X := 0;
          try
            raise EBar.Create()
          except
            on E: EFoo do X := 7
          end;
          WriteLn(X)
        end.
        ''';

  SrcTypedExceptElseRun =
    SrcExcBase +
    '''
        var X: Int;
        begin
          X := 0;
          try
            raise EFoo.Create()
          except
            on E: EBar do X := 9
            else X := 5
          end;
          WriteLn(X)
        end.
        ''';

  SrcTypedExceptBareRaise =
    SrcExcBase +
    '''
        var X: Int;
        begin
          X := 0;
          try
            try
              raise EFoo.Create()
            except
              on E: EFoo do
              begin
                X := 1;
                raise
              end
            end
          except
            on E: EFoo do X := 2
          end;
          WriteLn(X)
        end.
        ''';

  SrcTypedExceptUnmatched =
    SrcExcBase +
    '''
        var X: Int;
        begin
          X := 0;
          try
            try
              raise EFoo.Create()
            except
              on E: EBar do X := 9
            end
          except
            on E: EFoo do X := 3
          end;
          WriteLn(X)
        end.
        ''';

  SrcFinallyStringMutationSurvives =
    SrcExcBase +
    '''
        var S: string;
        begin
          S := '';
          try
            try
              S := S + 'A,';
              raise EFoo.Create()
            finally
              S := S + 'F,'
            end
          except
            on E: EFoo do
              S := S + 'H,'
          end;
          WriteLn(S)
        end.
        ''';

procedure TE2EExceptionTests.TestRun_BareTryFinally;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcBareTryFinally, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'in_try' + LE + 'in_finally' + LE, Output);
end;

procedure TE2EExceptionTests.TestRun_MainHandlerVarNamedLikeRoutine;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRun('''
    program HandlerVarClash;
    uses SysUtils;
    procedure E; begin raise Exception.Create('x'); end;
    begin
      try E(); except on E: Exception do WriteLn('caught ', E.Message); end;
      try E(); except on E: Exception do WriteLn('again ', E.Message); end;
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'caught x' + LE + 'again x' + LE, Output);
end;

procedure TE2EExceptionTests.TestRun_TryFinally_PreservesLocals;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcPreservesLocals, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('locals preserved',
    '11' + LE + '22' + LE + '33' + LE + '66' + LE, Output);
end;

procedure TE2EExceptionTests.TestRun_NestedTryFinally;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcNestedTryFinally, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout',
    'inner_try' + LE + 'inner_fin' + LE + 'outer_fin' + LE, Output);
end;

procedure TE2EExceptionTests.TestRun_ExitThroughFinally;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcExitThroughFinally, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  { Exit runs the finally body, then control returns to the caller. }
  AssertEquals('stdout',
    'in_try' + LE + 'in_finally' + LE + 'after' + LE, Output);
end;

procedure TE2EExceptionTests.TestRun_ExitValueThroughFinally;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcExitValueThroughFinally, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  { True: Exit(42) sets Result, runs finally, returns 42.
    False: falls through, runs finally, then Result := 7. }
  AssertEquals('stdout',
    'in_finally' + LE + '42' + LE +
    'unreached' + LE + 'in_finally' + LE + '7' + LE, Output);
end;

procedure TE2EExceptionTests.TestRun_ExitThroughNestedFinally;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcExitThroughNestedFinally, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  { Both finally bodies run, innermost first, before the caller resumes. }
  AssertEquals('stdout',
    'inner_fin' + LE + 'outer_fin' + LE + 'after' + LE, Output);
end;

procedure TE2EExceptionTests.TestRun_BreakThroughFinally;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcBreakThroughFinally, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  { Iterations 0,1 print iter+fin; iteration 2 breaks but still runs fin. }
  AssertEquals('stdout',
    'iter' + LE + 'fin' + LE + 'iter' + LE + 'fin' + LE + 'fin' + LE +
    'done' + LE, Output);
end;

procedure TE2EExceptionTests.TestRun_VirtualDispatchInsideTryFinally;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcVirtualDispatchInTry, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout (virtual -> marked -> 1)', '1' + LE, Output);
end;

procedure TE2EExceptionTests.TestRun_TypedExcept_CorrectHandlerMatched;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcTypedExceptCorrect, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('EFoo handler ran', '42', Trim(Output));
end;

procedure TE2EExceptionTests.TestRun_TypedExcept_SubclassMatchesParentHandler;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcTypedExceptSubclass, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('EBar matches EFoo handler', '7', Trim(Output));
end;

procedure TE2EExceptionTests.TestRun_TypedExcept_UnmatchedReraises;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcTypedExceptUnmatched, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('unmatched inner re-raises to outer', '3', Trim(Output));
end;

procedure TE2EExceptionTests.TestRun_TypedExcept_BareRaisePropagatesToOuter;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcTypedExceptBareRaise, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('bare raise propagated to outer handler', '2', Trim(Output));
end;

procedure TE2EExceptionTests.TestRun_TypedExcept_ElseBodyRunsWhenNoMatch;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcTypedExceptElseRun, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('else body ran when no handler matched', '5', Trim(Output));
end;

procedure TE2EExceptionTests.TestRun_FinallyStringMutation_SurvivesReraise;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcFinallyStringMutationSurvives, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('string mutations in finally survive re-raise', 'A,F,H,', Trim(Output));
end;

const
  SrcExitInSecondTry = '''
    program P;
    type EBoom = class end;

    function F(n: Int): Int;
    begin
      Result := 0;
      try
        if n = 0 then
        begin
          Exit(100);
        end;
      except
      end;
      try
        repeat
          if n > 2 then
          begin
            Exit(n * 10);
          end;
          n := n + 1;
        until False;
      except
      end;
    end;

    var x: Int;
    begin
      x := F(0);
      writeln(x);
      x := F(5);
      writeln(x);
      try
        raise EBoom.Create();
      except
        on E: EBoom do writeln('caught');
      end;
      writeln('done');
    end.
    ''';

procedure TE2EExceptionTests.TestRun_OnTObject_CatchesUnitDeclaredException;
const
  { Exception is declared in SysUtils, so its typeinfo's parent link is a
    reference from SysUtils' own object.  The macOS internal linker bound
    that reference to SysUtils' private weak copy of _typeinfo_TObject
    instead of the one copy every other unit uses, so the parent walk never
    met the TObject the handler compared against: `on E: TObject` matched
    nothing and the program aborted.  A program-level class was unaffected,
    which is why the second check is the one that discriminates. }
  Src = '''
    program P;
    uses SysUtils;
    type
      TMine = class end;
      ESem = class(Exception) end;
    var
      Caught: Boolean;
      M: TMine;
      E: Exception;
    begin
      Caught := False;
      try
        raise ESem.Create('x');
      except
        on X: TObject do Caught := True;
      end;
      WriteLn(Caught);
      M := TMine.Create();
      E := ESem.Create('y');
      WriteLn(M is TObject, ' ', E is TObject, ' ', E is Exception);
      M.Free();
      E.Free();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, 'True' + LE + 'True True True' + LE, 0);
end;

procedure TE2EExceptionTests.TestRun_ExitInSecondTry_LaterRaiseStillWorks;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcExitInSecondTry,
    '100' + LE + '50' + LE + 'caught' + LE + 'done' + LE, 0);
end;

procedure TE2EExceptionTests.TestRun_ForLoopInFinally_BothPaths;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { normal-path loop prints 3; exception-path loop prints 3, then 'caught' }
  AssertRunsOnAll(SrcForLoopInFinally,
    '3' + LE + '3' + LE + 'caught' + LE, 0);
end;

procedure TE2EExceptionTests.TestRun_DivNonZero_StillWorks;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcDivNonZeroStillWorks, '5' + LE + '6' + LE, 0);
end;

procedure TE2EExceptionTests.TestRun_CreateFmt_FormatsMessage;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcCreateFmtFormatsMessage, 'code 42 msg boom' + LE, 0);
end;

procedure TE2EExceptionTests.TestRun_FailedAs_RaisesEInvalidCast;
const
  {
    A failed `as` raises a catchable EInvalidCast when SysUtils is in scope --
    to a class and to an interface -- while a good cast still works; integer
    division by zero raises EDivByZero on every native backend (arm64 used to
    trap with brk even with SysUtils in scope). }
  Src = '''
    program InvalidCast;
    uses SysUtils;
    type
      IGreet = interface
        procedure Hi;
      end;
      TAnimal = class end;
      TDog = class(TAnimal) end;
      TCat = class(TAnimal) end;
      TGreeter = class(IGreet)
        procedure Hi; begin WriteLn('hi') end;
      end;
    var
      A: TAnimal;
      D: TDog;
      G: IGreet;
      O: TObject;
      N, Z: Int;
    begin
      A := TCat.Create();
      try
        D := A as TDog;
        WriteLn('not reached')
      except
        on E: EInvalidCast do WriteLn('class: ', E.Message)
      end;
      O := TCat.Create();
      try
        G := O as IGreet;
        WriteLn('not reached')
      except
        on E: EInvalidCast do WriteLn('interface: ', E.Message)
      end;
      O := TGreeter.Create();
      G := O as IGreet;
      G.Hi();
      Z := 0;
      try
        N := 10 div Z;
        WriteLn('not reached ', N)
      except
        on E: EDivByZero do WriteLn('div: ', E.Message)
      end;
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src,
    'class: Invalid class typecast' + LE +
    'interface: Invalid class typecast' + LE +
    'hi' + LE +
    'div: Division by zero' + LE +
    'done' + LE, 0);
end;

procedure TE2EExceptionTests.TestRun_Exceptions_Combined;
const
  {
    Exception handling end to end: finally runs on the normal and the exception
    path and the exception still reaches the outer handler; Exit leaves through
    finally; Exit out of the second of two try/except blocks keeps the frame
    stack balanced (a later raise is still caught); typed handlers pick the
    matching class, with else for the rest; a bare raise in a typed handler
    re-raises to the caller; a string assigned before the raise survives the
    finally re-raise; and a try nested inside a finally body works. }
  Src = '''
    program P;
    type
      EBase = class
        Msg: string;
        constructor Create(const AMsg: string);
      end;
      EFoo = class(EBase) end;
      EBar = class(EBase) end;
      EOther = class end;
    constructor EBase.Create(const AMsg: string);
    begin
      Msg := AMsg
    end;
    var Trace, S: string;
    procedure FinallyBoth(Fail: Boolean);
    begin
      try
        Trace := Trace + 't';
        if Fail then raise EFoo.Create('f');
        Trace := Trace + 'n'
      finally
        Trace := Trace + 'F'
      end
    end;
    procedure ExitThroughFinally;
    begin
      try
        Exit
      finally
        Trace := Trace + 'X'
      end
    end;
    function TwoTries(N: Int): Int;
    begin
      Result := 0;
      try
        if N = 0 then Exit(100)
      except
      end;
      try
        repeat
          if N > 2 then Exit(N * 10);
          N := N + 1
        until False
      except
      end
    end;
    function Classify(K: Int): string;
    begin
      try
        case K of
          0: raise EFoo.Create('foo');
          1: raise EBar.Create('bar');
          2: raise EOther.Create()
        end;
        Result := 'none'
      except
        on E: EFoo do Result := 'EFoo:' + E.Msg;
        on E: EBar do Result := 'EBar:' + E.Msg
      else
        Result := 'else'
      end
    end;
    procedure Rethrow;
    begin
      try
        raise EBar.Create('again')
      except
        on E: EBar do raise
      end
    end;
    procedure StrSurvives;
    begin
      try
        S := 'wor' + 'ld';
        raise EFoo.Create('s')
      finally
      end
    end;
    procedure TryInFinally;
    begin
      try
        Trace := Trace + 'a'
      finally
        try
          raise EFoo.Create('inner')
        except
          on E: EFoo do Trace := Trace + 'c'
        end
      end
    end;
    begin
      Trace := '';
      FinallyBoth(False);
      try
        FinallyBoth(True)
      except
        on E: EFoo do Trace := Trace + 'C'
      end;
      ExitThroughFinally();
      WriteLn(Trace);
      WriteLn(TwoTries(0), ' ', TwoTries(1));
      try
        raise EFoo.Create('after-exits')
      except
        on E: EFoo do WriteLn('caught ', E.Msg)
      end;
      WriteLn(Classify(0), ' ', Classify(1), ' ', Classify(2), ' ', Classify(3));
      try
        Rethrow()
      except
        on E: EBar do WriteLn('outer ', E.Msg)
      end;
      try
        StrSurvives()
      except
        on E: EFoo do WriteLn('S=', S)
      end;
      Trace := '';
      TryInFinally();
      WriteLn(Trace)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'tnFtFCX' + LE +
    '100 30' + LE +
    'caught after-exits' + LE +
    'EFoo:foo EBar:bar else none' + LE +
    'outer again' + LE +
    'S=world' + LE +
    'ac' + LE, 0);
end;

procedure TE2EExceptionTests.TestRun_ReraiseFromBoundHandler_OwnsItsReference;
const
  Src = '''
    program P;
    uses SysUtils;
    type
      EMy = class(Exception)
        Tag: Int;
        destructor Destroy; override;
      end;
    destructor EMy.Destroy;
    begin
      WriteLn('destroy ', Tag);
      inherited Destroy()
    end;
    procedure SameName;
    begin
      try
        try
          raise EMy.Create('a')
        except
          on E: EMy do begin E.Tag := 1; raise end
        end
      except
        on E: EMy do WriteLn('same [', E.Message, '] ', E.Tag)
      end
    end;
    procedure OtherName;
    begin
      try
        try
          raise EMy.Create('b')
        except
          on E: EMy do begin E.Tag := 2; raise end
        end
      except
        on F: EMy do WriteLn('other [', F.Message, '] ', F.Tag)
      end
    end;
    procedure NoVar;
    begin
      try
        try
          raise EMy.Create('c')
        except
          on EMy do raise
        end
      except
        on E: EMy do begin E.Tag := 3; WriteLn('novar [', E.Message, ']') end
      end
    end;
    procedure Chain;
    begin
      try
        try
          try
            raise EMy.Create('d')
          except
            on E: EMy do begin E.Tag := 4; raise end
          end
        except
          on E: Exception do raise
        end
      except
        on E: EMy do WriteLn('chain [', E.Message, '] ', E.Tag)
      end
    end;
    begin
      SameName();
      OtherName();
      NoVar();
      Chain();
      WriteLn('end')
    end.
    ''';
begin
  AssertLeakFreeOnAll(Src, 'same [a] 1' + LE + 'destroy 1' + LE +
    'other [b] 2' + LE + 'destroy 2' + LE + 'novar [c]' + LE + 'destroy 3' +
    LE + 'chain [d] 4' + LE + 'destroy 4' + LE + 'end' + LE);
end;

procedure TE2EExceptionTests.TestRun_ForLoopInFinally_NonLocalExit;
const
  Src = '''
    program fin2;
    uses SysUtils;
    function Run(N: Int): Int;
    var I, J, K: Int;
    begin
      Result := 0;
      try
        for I := 1 to N do
          if I > 2 then
            Exit;
        try
          for J := 1 to 3 do
            if N = 2 then
              Exit;
          Result := 1000;
        finally
          for K := 1 to 2 do
            Result := Result + 100;
        end;
      finally
        for K := 1 to 3 do
          Result := Result + 10;
        for J := 1 to 2 do
          Result := Result + 1;
      end;
    end;
    function InLoop(): Int;
    var I, K: Int;
    begin
      Result := 0;
      for I := 1 to 5 do
      begin
        try
          if I = 3 then
            Break;
          if I = 1 then
            Continue;
        finally
          for K := 1 to I do
            Result := Result + 1;
        end;
      end;
    end;
    function Raises(): Int;
    var K: Int;
    begin
      Result := 0;
      try
        try
          raise Exception.Create('x');
        finally
          for K := 1 to 4 do
            Result := Result + 1;
        end;
      except
        on E: Exception do
          Result := Result + 100;
      end;
    end;
    begin
      WriteLn(Run(5));
      WriteLn(Run(2));
      WriteLn(Run(0));
      WriteLn(InLoop());
      WriteLn(Raises());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '32' + LineEnding + '232' + LineEnding + '1232' +
    LineEnding + '6' + LineEnding + '104' + LineEnding, 0);
end;

procedure TE2EExceptionTests.TestRun_NonLocalExitInsideInlinedFinally;
const
  Src = '''
    program finex;
    function G(N: Int): Int;
    begin
      Result := 0;
      try
        if N > 0 then
          Exit;
        Result := 5;
      finally
        if N > 1 then
          Exit;
        Result := Result + 1;
      end;
    end;
    function BreakOut(): Int;
    var I, J: Int;
    begin
      Result := 0;
      for I := 0 to 2 do
      begin
        try
          for J := 0 to 5 do
          begin
            Result := Result + 1;
            if J = 1 then
              Exit;
          end;
        finally
          Result := Result + 10;
          if I = 0 then
            Break;
        end;
      end;
      Result := Result + 100;
    end;
    function ContinueOn(): Int;
    var I, J: Int;
    begin
      Result := 0;
      for I := 0 to 2 do
      begin
        try
          for J := 0 to 5 do
          begin
            Result := Result + 1;
            Exit;
          end;
        finally
          Result := Result + 10;
          if I < 2 then
            Continue;
        end;
      end;
      Result := Result + 100;
    end;
    function Nested(N: Int): Int;
    begin
      Result := 0;
      try
        if N > 0 then
          Exit;
        Result := 1;
      finally
        try
          Result := Result + 10;
          if N > 1 then
            Exit;
          Result := Result + 20;
        finally
          Result := Result + 100;
        end;
      end;
    end;
    begin
      WriteLn(G(0), ' ', G(1), ' ', G(2));
      WriteLn(BreakOut());
      WriteLn(ContinueOn());
      WriteLn(Nested(0), ' ', Nested(1), ' ', Nested(2));
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    '6 1 0' + #10 + '112' + #10 + '33' + #10 + '131 130 110' + #10, 0);
end;

procedure TE2EExceptionTests.TestRun_NonLocalExitFromExceptionPath_DropsSavedState;
const
  Src = '''
    program exdrop;
    uses SysUtils;
    type
      EMy = class(Exception)
        destructor Destroy(); override;
      end;
    var
      Freed: Int;
    destructor EMy.Destroy();
    begin
      Freed := Freed + 1;
      inherited Destroy();
    end;
    function FinBreak(): Int;
    var I: Int;
    begin
      Result := 0;
      for I := 0 to 2 do
      begin
        try
          raise EMy.Create('x');
        finally
          Result := Result + 1;
          Break;
        end;
      end;
      Result := Result + 10;
    end;
    function FinContinue(): Int;
    var I: Int;
    begin
      Result := 0;
      for I := 0 to 2 do
      begin
        try
          raise EMy.Create('x');
        finally
          Result := Result + 1;
          Continue;
        end;
      end;
      Result := Result + 10;
    end;
    function FinExit(): Int;
    begin
      Result := 1;
      try
        try
          raise EMy.Create('x');
        finally
          Exit;
        end;
      finally
        Result := Result + 1;
      end;
    end;
    function FinLoopInside(): Int;
    var I: Int;
    begin
      Result := 0;
      try
        raise EMy.Create('x');
      finally
        for I := 0 to 5 do
        begin
          Result := Result + 1;
          if I = 2 then
            Break;
        end;
        Exit;
      end;
    end;
    function Many(): Int;
    var I: Int;
    begin
      Result := 0;
      for I := 0 to 999999 do
      begin
        try
          raise EMy.Create('x');
        except
          Result := Result + 1;
          Continue;
        end;
      end;
      for I := 0 to 999999 do
      begin
        try
          raise EMy.Create('x');
        finally
          Result := Result + 1;
          Continue;
        end;
      end;
    end;
    procedure Show(const S: string; N: Int);
    begin
      WriteLn(S, ' ', N, ' freed ', Freed);
      Freed := 0;
    end;
    begin
      Show('finbreak', FinBreak());
      Show('fincont', FinContinue());
      Show('finexit', FinExit());
      Show('loopinside', FinLoopInside());
      Show('many', Many());
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    'finbreak 11 freed 1' + #10 + 'fincont 13 freed 3' + #10 +
    'finexit 2 freed 1' + #10 + 'loopinside 3 freed 1' + #10 +
    'many 2000000 freed 2000000' + #10, 0);
  AssertLeakFreeOnAll(Src, 'many 2000000');
end;

procedure TE2EExceptionTests.TestRun_HandlerVarShadowingLocal_HasItsOwnSlot;
const
  Src = '''
    program OnVarShadow;
    uses SysUtils;
    type
      TExt = record
        Start: Int64;
        Count: Int64;
      end;
    procedure WithRecord(ARaise: Boolean);
    var
      E: TExt;
    begin
      E.Start := 246;
      E.Count := 3;
      try
        if ARaise then
          raise Exception.Create('rec');
      except
        on E: EConvertError do
          WriteLn('convert');
        on E: Exception do
          WriteLn('caught ', E.Message);
      end;
      WriteLn('record ', E.Start, ' ', E.Count);
    end;
    procedure WithParam(E: Int);
    begin
      try
        raise Exception.Create('param');
      except
        on E: Exception do
          WriteLn('caught ', E.Message);
      end;
      WriteLn('param ', E);
    end;
    procedure Nested();
    begin
      try
        raise Exception.Create('outer');
      except
        on E: Exception do
        begin
          try
            raise Exception.Create('inner');
          except
            on E: Exception do
              WriteLn('caught ', E.Message);
          end;
          WriteLn('still ', E.Message);
        end;
      end;
    end;
    procedure Reraised();
    var
      E: Int;
    begin
      E := 7;
      try
        try
          raise Exception.Create('again');
        except
          on E: Exception do
            raise;
        end;
      except
        on X: Exception do
          WriteLn('outer got ', X.Message, ' ', E);
      end;
    end;
    begin
      WithRecord(False);
      WithRecord(True);
      WithParam(42);
      Nested();
      Reraised();
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    'record 246 3' + #10 + 'caught rec' + #10 + 'record 246 3' + #10 +
    'caught param' + #10 + 'param 42' + #10 +
    'caught inner' + #10 + 'still outer' + #10 +
    'outer got again 7' + #10, 0);
  AssertLeakFreeOnAll(Src, 'outer got again 7');
end;

procedure TE2EExceptionTests.TestRun_HandlerVarShadowingGlobal_HasItsOwnSlot;
const
  Src = '''
    program OnVarGlobal;
    uses SysUtils;
    type
      TExt = record
        Start: Int64;
        Count: Int64;
      end;
    var
      E: TExt;
    procedure InRoutine();
    begin
      try
        raise Exception.Create('routine');
      except
        on E: Exception do
          WriteLn('caught ', E.Message);
      end;
      E.Count := E.Count + 1;
      WriteLn('global ', E.Start, ' ', E.Count);
    end;
    begin
      E.Start := 246;
      E.Count := 3;
      InRoutine();
      try
        raise Exception.Create('main');
      except
        on E: Exception do
          WriteLn('caught ', E.Message);
      end;
      WriteLn('global ', E.Start, ' ', E.Count);
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    'caught routine' + #10 + 'global 246 4' + #10 +
    'caught main' + #10 + 'global 246 4' + #10, 0);
  AssertLeakFreeOnAll(Src, 'global 246 4');
end;

procedure TE2EExceptionTests.TestRun_ClosureInHandler_SeesHandlerVar;
const
  Src = '''
    program OnVarClosure;
    uses SysUtils;
    type
      TProc0 = reference to procedure;
    procedure NoShadow();
    var
      P: TProc0;
    begin
      try
        raise Exception.Create('plain');
      except
        on E: Exception do
        begin
          P := procedure
            begin
              WriteLn('closure ', E.Message);
            end;
          P();
        end;
      end;
    end;
    procedure Shadow();
    var
      E: Exception;
      P: TProc0;
    begin
      E := Exception.Create('local');
      try
        raise Exception.Create('handler');
      except
        on E: Exception do
        begin
          P := procedure
            begin
              WriteLn('closure ', E.Message);
            end;
          P();
        end;
      end;
      WriteLn('local ', E.Message);
    end;
    procedure OwnParam();
    var
      Q: reference to procedure(E: Int);
    begin
      try
        raise Exception.Create('own');
      except
        on E: Exception do
        begin
          Q := procedure(E: Int)
            begin
              WriteLn('param ', E);
            end;
          Q(5);
        end;
      end;
    end;
    begin
      NoShadow();
      Shadow();
      OwnParam();
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    'closure plain' + #10 +
    'closure handler' + #10 + 'local local' + #10 + 'param 5' + #10, 0);
  AssertLeakFreeOnAll(Src, 'param 5');
end;

procedure TE2EExceptionTests.TestRun_MainBlockClosureInHandler_SeesHandlerVar;
const
  Plain = '''
    program MainClosure;
    uses SysUtils;
    type
      TProc0 = reference to procedure;
    var
      P: TProc0;
    begin
      try
        raise Exception.Create('main plain');
      except
        on E: Exception do
        begin
          P := procedure
            begin
              WriteLn('closure ', E.Message);
            end;
          P();
        end;
      end;
      P := nil;
    end.
    ''';
  Shadow = '''
    program MainClosureShadow;
    uses SysUtils;
    type
      TProc0 = reference to procedure;
    var
      E: Exception;
      P: TProc0;
    begin
      E := Exception.Create('global');
      try
        raise Exception.Create('main handler');
      except
        on E: Exception do
        begin
          P := procedure
            begin
              WriteLn('closure ', E.Message);
            end;
          P();
        end;
      end;
      P := nil;
      WriteLn('after ', E.Message);
      E := nil;
    end.
    ''';
begin
  AssertRunsOnAll(Plain, 'closure main plain' + #10, 0);
  AssertLeakFreeOnAll(Plain, 'closure main plain');
  AssertRunsOnAll(Shadow, 'closure main handler' + #10 + 'after global' + #10,
    0);
  AssertLeakFreeOnAll(Shadow, 'after global');
end;

initialization
  RegisterTest(TE2EExceptionTests);

end.
