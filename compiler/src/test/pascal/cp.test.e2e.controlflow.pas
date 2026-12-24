{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.controlflow;

{ E2E tests for control flow: if/else, for, while, repeat, break, continue,
  and signed Integer comparisons. }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EControlFlowTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { BUG-20261223-arm64-continue-in-repeat: Continue goes on to the until
      condition, also out of a try block and in nested loops; arm64 jumped
      to the top of the body and never tested it }
    procedure TestRun_ContinueInRepeat_TestsCondition;
    { BUG-20261224-named-uint64-const-operand: a named UInt64 constant above
      High(Int64) beside a narrower operand took its type, as the negative
      number its bits spell: 5 < Big was False }
    procedure TestRun_HugeNamedConstant_ComparesAsUInt64;
    { BUG-20261224-x86-case-32bit: a case selects by the whole value of its
      selector, ordered by its own sign: x86-64 compared 32 bits, signed, so
      4294967297 took the branch of 1 and a UInt32 above High(Int32) no
      range }
    procedure TestRun_CaseSelector_WholeValueAndSign;
    { BUG-20261224-signed-unsigned-compare: a signed operand beside an
      unsigned one of up to 32 bits, and enumerations with negative
      ordinals, compare by value; the bits were compared unsigned }
    procedure TestRun_SignedAgainstUnsigned_ComparesValues;
    { BUG-20261224-uint64-signed-compare: a UInt64 beside a narrower signed
      value was compared as bits, so -1 equalled High(UInt64) }
    procedure TestRun_SignedAgainstUInt64_ComparesValues;
    { BUG-20261224-arm64-for-bound-width: on arm64 the end of a loop kept
      bits its counter does not have, and the loop never ended }
    procedure TestRun_For_BoundWiderThanCounter;
    { a UInt64 above High(Int64) is the larger one on either side of the
      operator, beside every unsigned type and a signed value that is not
      negative }
    procedure TestRun_HugeUInt64_OrdersAboveOthers;
    { BUG-20261224-arm64-nested-promotion: a nested routine's variables named
      like ones of the enclosing routine, with their addresses taken: the
      nested routine took the enclosing one's choice of variables to keep in
      registers }
    procedure TestRun_NestedLocalsNamedLikeOuterOnes;
    { for-in over a collection reached through a call -- a record call's field
      (F(3).A, F(3).D), a getter's (O.R.A), a static-array call, an element
      with a call in its index (Pool[G()].A) -- runs the call ONCE.  x86-64
      ran it once per element (twice a pass for a dyn array) and crashed on
      the managed shapes; arm64 refused the record call bases.  A borrowed
      array is held for the loop, so the body may resize the original. }
    procedure TestRun_ForIn_CollectionThroughCall_EvaluatedOnce;
    procedure TestRun_ForIn_AllCollectionKinds;
    { BUG-029: the writes the for-in diagnostics call discarded leave the
      collection unchanged, and the ones they stay quiet about (through a
      dynamic-array or class link) reach it }
    procedure TestRun_ForIn_WritesThroughLoopVar_WhereTheyLand;
    { for-in over a record with a record enumerator (nested, through a
      call, empty), a class with an interface enumerator (Continue, managed
      Current), a record enumerator with a managed field reached through an
      interface collection, at program level and in a procedure; leak-free }
    procedure TestRun_ForIn_RecordAndInterfaceEnumerators;
    procedure TestRun_Case_SelectsBranch;
    procedure TestRun_BreakAndExit;
    procedure TestRun_Repeat_BodyRunsBeforeTest;
    procedure TestRun_For_BoundsAndDirection;
    { a for loop ending at its counter type's limit stops there (GH #237) }
    procedure TestRun_For_EndsAtTypeLimit_NoWrap;
    procedure TestRun_IfElse_TakesEachBranch;
    procedure TestRun_IntegerCompare_Signed;
    procedure TestRun_For_Upward_PrintsRange;
    procedure TestRun_For_Downto_PrintsRange;
    procedure TestRun_While_PrintsRange;
    procedure TestRun_For_EmptyBody_NoCrash;
    procedure TestRun_While_EmptyBody_NoCrash;
    procedure TestRun_Repeat_PrintsRange;
    procedure TestRun_For_BreakExitsEarly;
    { Exit(V) inside a loop whose counter is Result returns V }
    procedure TestRun_For_ExitValueWithResultCounter;
    procedure TestRun_For_ContinueSkipsIteration;
    procedure TestRun_Nested_For_Loops;
    procedure TestRun_IncDec_CapturedVar;
    procedure TestRun_ExitValue_ReturnsEarly;
    { case-label ranges (lo..hi) and Succ/Pred ordinal builtins. }
    { a case body that leaves by Continue, Break or Exit, over a string and an
      ordinal selector, in a loop: arm64 kept the selector on the stack while
      the body ran, so each such exit lost 16 bytes and the loop crashed }
    procedure TestRun_Case_BodyLeavesLoop_StackBalanced;
    procedure TestRun_Case_Ranges;
    procedure TestRun_Case_RangeMixedWithSingles;
    procedure TestRun_Case_EnumRange;
    procedure TestRun_SuccPred_Integer;
    procedure TestRun_SuccPred_Enum;
  end;

implementation

procedure TE2EControlFlowTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-controlflow');
end;

const
  LE = #10;

  SrcForUp = '''
    program P;
    var I: Int;
    begin
      for I := 1 to 3 do
        WriteLn(I)
    end.
    ''';

  { Exit(X) function-result shorthand — early returns with a value, including
    a string return (exercises ARC on the returned value), and a fall-through
    case where no Exit(X) fires. }
  SrcExitValue = '''
    program P;
    function Classify(n: Int): Int;
    begin
      if n < 0 then Exit(-1);
      if n = 0 then Exit(0);
      Exit(1)
    end;
    function Pick(b: Boolean): string;
    begin
      if b then Exit('yes');
      Result := 'no'
    end;
    begin
      WriteLn(Classify(-9));
      WriteLn(Classify(0));
      WriteLn(Classify(42));
      WriteLn(Pick(True));
      WriteLn(Pick(False))
    end.
    ''';

  SrcForDown = '''
    program P;
    var I: Int;
    begin
      for I := 3 downto 1 do
        WriteLn(I)
    end.
    ''';

  SrcWhile = '''
    program P;
    var I: Int;
    begin
      I := 1;
      while I <= 3 do
      begin
        WriteLn(I);
        I := I + 1
      end
    end.
    ''';

  { Empty loop body — `for ... do;` / `while ... do;` parse to a nil body.
    Regression for issue #150: the native backend segfaulted (nil.ClassName in
    the unsupported-statement fallback) and the QBE backend rejected it; both
    must now treat the empty body as a valid no-op. }
  SrcForEmptyBody = '''
    program P;
    var I: Int;
    begin
      for I := 0 to 9 do;
      WriteLn('done')
    end.
    ''';

  SrcWhileEmptyBody = '''
    program P;
    var I: Int;
    begin
      I := 0;
      while I < 0 do;
      WriteLn('done')
    end.
    ''';

  SrcRepeat = '''
    program P;
    var I: Int;
    begin
      I := 1;
      repeat
        WriteLn(I);
        I := I + 1
      until I > 3
    end.
    ''';

  SrcForBreakE2E = '''
    program P;
    var I: Int;
    begin
      for I := 1 to 10 do
      begin
        if I = 4 then break;
        WriteLn(I)
      end
    end.
    ''';

  SrcForContinue = '''
    program P;
    var I: Int;
    begin
      for I := 1 to 5 do
      begin
        if I = 3 then continue;
        WriteLn(I)
      end
    end.
    ''';

  SrcNestedFor = '''
    program P;
    var I, J: Int;
    begin
      for I := 1 to 2 do
        for J := 1 to 2 do
          WriteLn(I * 10 + J)
    end.
    ''';

  { Inc/Dec on a captured outer-scope variable: the _cap_ slot holds the
    var's address, so Inc must load/modify/store through it.  Regression for
    a codegen bug where Inc(captured) referenced a non-existent %_var_ slot
    (QBE: 'invalid type ... in loadsw'; native: 'undefined reference'). }
  SrcIncCaptured = '''
    program P;
    procedure Outer;
    var
      Counter: Int;
      procedure Inner;
      begin
        Inc(Counter);
        Inc(Counter, 5);
      end;
    begin
      Counter := 0;
      Inner();
      WriteLn(Counter);
    end;
    begin
      Outer();
    end.
    ''';

procedure TE2EControlFlowTests.TestRun_For_Upward_PrintsRange;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcForUp, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('1 2 3', '1' + LE + '2' + LE + '3' + LE, Output);
end;

procedure TE2EControlFlowTests.TestRun_For_Downto_PrintsRange;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcForDown, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('3 2 1', '3' + LE + '2' + LE + '1' + LE, Output);
end;

procedure TE2EControlFlowTests.TestRun_IfElse_TakesEachBranch;
const
  { Each branch taken at least once: a compound then-branch (every
    statement runs), a single-statement else, an if without else, and the
    join point after it.  Replaces the QBE IR checks in cp.test.control. }
  Src = '''
    program P;
    procedure Check(N: Int);
    begin
      if N > 5 then
      begin
        WriteLn('big ', N);
        WriteLn('then')
      end
      else
        WriteLn('small ', N);
      if N = 7 then
        WriteLn('seven');
      WriteLn('end ', N)
    end;
    begin
      Check(10);
      Check(3);
      Check(7)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'big 10' + LE + 'then' + LE + 'end 10' + LE +
    'small 3' + LE + 'end 3' + LE +
    'big 7' + LE + 'then' + LE + 'seven' + LE + 'end 7' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_IntegerCompare_Signed;
const
  { Integer comparisons are SIGNED: an unsigned lowering gets every
    comparison involving a negative operand wrong.  Variables, not
    literals, so nothing is folded at compile time; the while loop counts
    down through zero. }
  Src = '''
    program P;
    var A, B, N: Int;
    procedure Show(const S: string; V: Boolean);
    begin
      if V then
        WriteLn(S, ' T')
      else
        WriteLn(S, ' F')
    end;
    begin
      A := -1;
      B := 0;
      Show('-1<0', A < B);
      Show('-1>0', A > B);
      Show('-1<=0', A <= B);
      Show('-1>=0', A >= B);
      Show('-1=0', A = B);
      Show('-1<>0', A <> B);
      A := -5;
      B := -10;
      Show('-5>-10', A > B);
      Show('-5<-10', A < B);
      N := 2;
      while N > -2 do
      begin
        Write(N, ' ');
        N := N - 1
      end;
      WriteLn('')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '-1<0 T' + LE + '-1>0 F' + LE + '-1<=0 T' + LE + '-1>=0 F' + LE +
    '-1=0 F' + LE + '-1<>0 T' + LE + '-5>-10 T' + LE + '-5<-10 F' + LE +
    '2 1 0 -1 ' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_While_PrintsRange;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcWhile, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('1 2 3', '1' + LE + '2' + LE + '3' + LE, Output);
end;

procedure TE2EControlFlowTests.TestRun_For_EmptyBody_NoCrash;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Issue #150: an empty `for` body must compile + run as a no-op on both
    backends (native previously segfaulted the compiler). }
  AssertRunsOnAll(SrcForEmptyBody, 'done' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_While_EmptyBody_NoCrash;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcWhileEmptyBody, 'done' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_Repeat_PrintsRange;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcRepeat, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('1 2 3', '1' + LE + '2' + LE + '3' + LE, Output);
end;

procedure TE2EControlFlowTests.TestRun_For_ExitValueWithResultCounter;
const
  Src = '''
    program P;
    function FirstAbove(const A: array of Int; ALimit: Int): Int;
    begin
      for Result := 0 to High(A) do
        if A[Result] > ALimit then
          Exit(Result + 100);
      Result := -1
    end;
    begin
      WriteLn(FirstAbove([1, 5, 9], 4));
      WriteLn(FirstAbove([1, 2], 4))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '101' + LE + '-1' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_For_BreakExitsEarly;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcForBreakE2E, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('1 2 3', '1' + LE + '2' + LE + '3' + LE, Output);
end;

procedure TE2EControlFlowTests.TestRun_For_ContinueSkipsIteration;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcForContinue, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('1 2 4 5', '1' + LE + '2' + LE + '4' + LE + '5' + LE, Output);
end;

procedure TE2EControlFlowTests.TestRun_Nested_For_Loops;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcNestedFor, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('nested 2x2', '11' + LE + '12' + LE + '21' + LE + '22' + LE, Output);
end;

procedure TE2EControlFlowTests.TestRun_IncDec_CapturedVar;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIncCaptured, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('Inc(captured) + Inc(captured,5) = 6', '6' + LE, Output);
end;

procedure TE2EControlFlowTests.TestRun_ExitValue_ReturnsEarly;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcExitValue, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  { Classify: -1, 0, 1; Pick: yes (Exit), no (fall-through). }
  AssertEquals('exit-value returns',
    '-1' + LE + '0' + LE + '1' + LE + 'yes' + LE + 'no' + LE, Output);
end;

const
  SrcCaseRanges = '''
    program P;
    var i, r: Int;
    begin
      for i := 0 to 6 do
      begin
        case i of
          0, 1: r := 100;
          2..4: r := 200;
        else r := 999;
        end;
        Write(r); Write(' ');
      end;
      WriteLn()
    end.
    ''';

  SrcCaseRangeMixed = '''
    program P;
    var i: Int;
    begin
      for i := 0 to 10 do
        case i of
          0:       Write('z');
          1..3:    Write('a');
          5, 7..9: Write('b');
        else Write('.');
        end;
      WriteLn()
    end.
    ''';

  SrcCaseEnumRange = '''
    program P;
    type TColor = (Red, Orange, Yellow, Green, Blue, Violet);
    function Warm(c: TColor): Boolean;
    begin case c of Red..Yellow: Result := True else Result := False end end;
    begin
      WriteLn(Warm(Orange));
      WriteLn(Warm(Blue))
    end.
    ''';

  SrcSuccPredInt = '''
    program P;
    var i: Int32;
    begin i := 10; WriteLn(Succ(i)); WriteLn(Pred(i)); WriteLn(Succ(Succ(i))) end.
    ''';

  SrcSuccPredEnum = '''
    program P;
    type TDir = (North, East, South, West);
    function Nm(d: TDir): string;
    begin case d of North: Result:='N'; East: Result:='E'; South: Result:='S'; West: Result:='W' end end;
    var d: TDir;
    begin d := North; WriteLn(Nm(Succ(d))); d := West; WriteLn(Nm(Pred(d))) end.
    ''';

procedure TE2EControlFlowTests.TestRun_Case_Ranges;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcCaseRanges, '100 100 200 200 200 999 999 ' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_Case_RangeMixedWithSingles;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcCaseRangeMixed, 'zaaa.b.bbb.' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_Case_EnumRange;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcCaseEnumRange, 'True' + LE + 'False' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_SuccPred_Integer;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSuccPredInt, '11' + LE + '9' + LE + '12' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_SuccPred_Enum;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSuccPredEnum, 'E' + LE + 'S' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_For_BoundsAndDirection;
const
  {
    for runs its body once per value from start to end INCLUSIVE, counting up
    with to and down with downto, over negative bounds (signed loop test); an
    empty range runs zero times; a compound body runs every statement.
    Replaces the QBE IR checks in cp.test.forloop. }
  Src = '''
    program P;
    var I, S, Lo, Hi: Int;
    begin
      Lo := -2;
      Hi := 1;
      for I := Lo to Hi do
        Write(I, ' ');
      WriteLn('|');
      for I := Hi downto Lo do
        Write(I, ' ');
      WriteLn('|');
      S := 0;
      for I := 1 to 0 do
        S := S + 1;
      for I := 0 downto 1 do
        S := S + 1;
      WriteLn('empty ', S);
      S := 0;
      for I := 1 to 3 do
      begin
        S := S + I;
        S := S + 10
      end;
      WriteLn('compound ', S)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '-2 -1 0 1 |' + LE +
    '1 0 -1 -2 |' + LE +
    'empty 0' + LE +
    'compound 36' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_For_EndsAtTypeLimit_NoWrap;
const
  {
    A for loop runs once per value from start to end INCLUSIVE whatever the
    counter's type -- even when the end is the type's own limit
    (for I := Low(Int8) to High(Int8)).  Both backends incremented the counter
    and then compared it with the end, so the step past High(T) wrapped to
    Low(T) and the loop never ended (GH #237): x86-64 for every type narrower
    than 64 bits, arm64 for Int64 and for a captured counter (stored at its
    declared width).  An unsigned counter compares unsigned (a bound above
    High(Int64) ran zero times), and an Int8 global with literal bounds is
    stored at its own width on x86-64 (a 4-byte store clobbered the next
    global).  Every loop also guards against running away.
  }
  Src = '''
    program P;
    var
      i8: Int8;
      i16: Int16;
      b: Byte;
      w: UInt16;
      u32: UInt32;
      i64: Int64;
      u64: UInt64;
      gA: Int8;
      gB: Int8;
      c: Int;
      big: UInt64;

    procedure Captured;
    var
      k: Int8;
      n: Int;
      F: reference to procedure;
    begin
      n := 0;
      F := procedure
        begin
          if k = High(Int8) then
            n := n + 1000;
          n := n + 1;
        end;
      for k := 120 to High(Int8) do
      begin
        F();
        if n > 3000 then
          Break;
      end;
      WriteLn('cap ', n);
    end;

    procedure Nested;
    var
      k: Int16;
      n: Int;
      procedure Bump;
      begin
        n := n + 1;
      end;
    begin
      n := 0;
      for k := High(Int16) - 3 to High(Int16) do
      begin
        Bump();
        if n > 3000 then
          Break;
      end;
      WriteLn('nest ', n);
    end;

    procedure Locals;
    var
      k: Int8;
      q: UInt64;
      n: Int;
    begin
      n := 0;
      for k := Low(Int8) to High(Int8) do
      begin
        n := n + 1;
        if n > 3000 then
          Break;
      end;
      WriteLn('loc ', n);
      n := 0;
      for q := 2 downto 0 do
      begin
        n := n + 1;
        if n > 3000 then
          Break;
      end;
      WriteLn('locq ', n);
    end;

    begin
      c := 0;
      for i8 := Low(Int8) to High(Int8) do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('i8 ', c);
      c := 0;
      for i8 := High(Int8) downto Low(Int8) do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('i8d ', c);
      c := 0;
      for i16 := Low(Int16) to High(Int16) do
      begin
        c := c + 1;
        if c > 70000 then
          Break;
      end;
      WriteLn('i16 ', c);
      c := 0;
      for b := 0 to 255 do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('b ', c);
      c := 0;
      for b := 255 downto 0 do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('bd ', c);
      c := 0;
      for w := High(UInt16) - 2 to High(UInt16) do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('w ', c);
      c := 0;
      for u32 := High(UInt32) - 2 to High(UInt32) do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('u32 ', c);
      c := 0;
      for i64 := High(Int64) - 2 to High(Int64) do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('i64 ', c);
      c := 0;
      for i64 := Low(Int64) + 2 downto Low(Int64) do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('i64d ', c);
      c := 0;
      for u64 := High(UInt64) - 2 to High(UInt64) do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('u64 ', c);
      c := 0;
      for u64 := 2 downto 0 do
      begin
        c := c + 1;
        if c > 3000 then
          Break;
      end;
      WriteLn('u64d ', c);
      c := 0;
      for i8 := 5 to 4 do
        c := c + 1;
      for u64 := 1 to 0 do
        c := c + 1;
      for b := 0 downto 1 do
        c := c + 1;
      WriteLn('empty ', c);
      c := 0;
      for u64 := 0 to 2 do
        c := c + 1;
      WriteLn('u64s ', c);
      c := 0;
      big := High(UInt64) - 1;
      for u64 := big - 2 to big do
        c := c + 1;
      for u64 := 1 to big do
      begin
        c := c + 1;
        if c > 5 then
          Break;
      end;
      WriteLn('u64big ', c);
      gB := 7;
      for gA := 1 to 3 do
        c := c + 1;
      WriteLn('nb ', gB);
      Captured();
      Nested();
      Locals();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'i8 256' + LE +
    'i8d 256' + LE +
    'i16 65536' + LE +
    'b 256' + LE +
    'bd 256' + LE +
    'w 3' + LE +
    'u32 3' + LE +
    'i64 3' + LE +
    'i64d 3' + LE +
    'u64 3' + LE +
    'u64d 3' + LE +
    'empty 0' + LE +
    'u64s 3' + LE +
    'u64big 6' + LE +
    'nb 7' + LE +
    'cap 1008' + LE +
    'nest 4' + LE +
    'loc 256' + LE +
    'locq 3' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_Repeat_BodyRunsBeforeTest;
const
  {
    repeat runs its body BEFORE the first test, so a condition already true
    still runs it once, and leaves when the condition becomes true.
    Replaces the QBE IR checks in cp.test.repeatloop. }
  Src = '''
    program P;
    var I, N: Int;
    begin
      N := 0;
      repeat
        N := N + 1
      until True;
      WriteLn('once ', N);
      I := 0;
      repeat
        I := I + 1;
        Write(I, ' ')
      until I >= 3;
      WriteLn('|')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'once 1' + LE +
    '1 2 3 |' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_BreakAndExit;
const
  {
    break leaves the innermost for and while loop; exit leaves a function with
    the Result set so far, or the main program; Exit(value) sets Result and
    leaves.  Replaces the QBE IR checks in cp.test.flowjumps. }
  Src = '''
    program P;
    function Abs1(X: Int): Int;
    begin
      if X < 0 then
      begin
        Result := 0 - X;
        exit
      end;
      Result := X
    end;
    function Classify(N: Int): Int;
    begin
      if N < 0 then Exit(-1);
      Result := 1
    end;
    var I: Int;
    begin
      for I := 1 to 10 do
      begin
        if I > 3 then break;
        Write(I, ' ')
      end;
      WriteLn('|');
      I := 0;
      while I < 100 do
      begin
        if I = 2 then break;
        I := I + 1
      end;
      WriteLn('while ', I);
      WriteLn(Abs1(-7), ' ', Abs1(5));
      WriteLn(Classify(-3), ' ', Classify(4));
      if I = 2 then exit;
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1 2 3 |' + LE +
    'while 2' + LE +
    '7 5' + LE +
    '-1 1' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_Case_SelectsBranch;
const
  {
    case selects the matching branch or else, for Integer, enum and string
    selectors; enum ordinals honour explicit values and continue after them; a
    member name shared by two enums resolves by the target type (parameter,
    record field) or by qualification.  Replaces the QBE IR checks in
    cp.test.caseenum. }
  Src = '''
    program P;
    type
      TState = (sIdle, sRunning, sDone);
      TStatus = (Idle=10, Running=20, Done=30);
      TCode = (cA=100, cB, cC);
      TDir = (dN, dE, dS, dW);
      TColorA = (Red, Green);
      TColorB = (Amber, Red);
      TRec = record c: TColorB; end;
    procedure Pick(N: Int);
    begin
      case N of
        1: WriteLn('one');
        2: WriteLn('two')
      else
        WriteLn('other ', N)
      end
    end;
    procedure Named(const S: string);
    begin
      case S of
        'bar': WriteLn('B');
        'foo': WriteLn('F')
      else
        WriteLn('?')
      end
    end;
    procedure TakeB(c: TColorB);
    begin
      WriteLn('takeB ', Ord(c))
    end;
    var St: TState; R: TRec;
    begin
      Pick(1);
      Pick(2);
      Pick(5);
      St := sRunning;
      case St of
        sIdle: WriteLn('idle');
        sRunning: WriteLn('running');
        sDone: WriteLn('done')
      end;
      Named('foo');
      Named('bar');
      Named('baz');
      WriteLn(Ord(Running), ' ', Ord(cB), ' ', Ord(cC), ' ', Ord(TDir.dS));
      TakeB(Red);
      R.c := Red;
      WriteLn('field ', Ord(R.c))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'one' + LE +
    'two' + LE +
    'other 5' + LE +
    'running' + LE +
    'F' + LE +
    'B' + LE +
    '?' + LE +
    '20 101 102 2' + LE +
    'takeB 1' + LE +
    'field 1' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_ForIn_AllCollectionKinds;
const
  {
    for-in over every collection kind, leak-checked: a class with
    GetEnumerator / MoveNext / Current, zero- and non-zero-based static
    arrays, a dynamic array (and an empty one), a string by Byte and by
    code point (Integer loop variable: three code points from four bytes),
    an array of records with a managed field, a set, and an enumerator whose
    Current returns a managed record (refreshed into the loop variable
    each iteration). }
  Src = '''
    program P;
    type
      TColor = (Red, Green, Blue);
      TColorSet = set of TColor;
      TRec = record Name: string; Number: Int32; end;
      TItem = record S: string; end;
      TMyEnum = class
        FI, FMax: Int32;
        function MoveNext: Boolean;
        function GetCurrent: Int32;
        property Current: Int32 read GetCurrent;
      end;
      TMyCol = class
        Count: Int32;
        function GetEnumerator: TMyEnum;
      end;
      TItemEnum = class
        FI: Int32;
        function GetCurrent: TItem;
        function GetEnumerator: TItemEnum;
        function MoveNext: Boolean;
        property Current: TItem read GetCurrent;
      end;
    function TMyEnum.MoveNext: Boolean;
    begin
      FI := FI + 1;
      Result := FI <= FMax
    end;
    function TMyEnum.GetCurrent: Int32; begin Result := FI * 10 end;
    function TMyCol.GetEnumerator: TMyEnum;
    begin
      Result := TMyEnum.Create();
      Result.FMax := Count
    end;
    function TItemEnum.GetCurrent: TItem;
    begin
      Result.S := 'item-' + IntToStr(FI)
    end;
    function TItemEnum.GetEnumerator: TItemEnum; begin Result := Self end;
    function TItemEnum.MoveNext: Boolean;
    begin
      FI := FI + 1;
      Result := FI <= 3
    end;
    var
      Col: TMyCol; X, I: Int32; Arr: array[0..4] of Int32;
      NZ: array[3..7] of Int32; DA: array of Int32; S: string; B: Byte;
      Recs: array[0..2] of TRec; R: TRec; CS: TColorSet; C: TColor;
      E: TItemEnum; It: TItem;
    begin
      Col := TMyCol.Create();
      Col.Count := 3;
      for X in Col do Write(X, ' ');
      WriteLn();
      for I := 0 to 4 do Arr[I] := I * I;
      for X in Arr do Write(X, ' ');
      WriteLn();
      for I := 3 to 7 do NZ[I] := I;
      for X in NZ do Write(X, ' ');
      WriteLn();
      SetLength(DA, 3);
      DA[0] := 7; DA[1] := 8; DA[2] := 9;
      for X in DA do Write(X, ' ');
      WriteLn();
      SetLength(DA, 0);
      for X in DA do Write('never');
      S := 'Hi!';
      for B in S do Write(B, ' ');
      WriteLn();
      S := 'a' + #233 + 'z';
      for I in S do Write(I, ' ');
      Write(Length(S));
      WriteLn();
      for I := 0 to 2 do
      begin
        Recs[I].Name := 'n' + IntToStr(I);
        Recs[I].Number := I + 100
      end;
      for R in Recs do Write(R.Name, '=', R.Number, ' ');
      WriteLn();
      CS := [Red, Blue];
      for C in CS do Write(Ord(C), ' ');
      WriteLn();
      E := TItemEnum.Create();
      for It in E do Write(It.S, ' ');
      WriteLn();
      Col.Free();
      E.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '10 20 30 ' + LE +
    '0 1 4 9 16 ' + LE +
    '3 4 5 6 7 ' + LE +
    '7 8 9 ' + LE +
    '72 105 33 ' + LE +
    '97 233 122 4' + LE +
    'n0=100 n1=101 n2=102 ' + LE +
    '0 2 ' + LE +
    'item-1 item-2 item-3 ' + LE, 0);
  AssertLeakFreeOnAll(Src, 'item-3');
end;

procedure TE2EControlFlowTests.TestRun_ForIn_WritesThroughLoopVar_WhereTheyLand;
const
  Src = '''
    program P;
    type
      TIn = record X: Int32; end;
      TC = class F: Int32; end;
      TSA = array[0..1] of Int32;
      TR = record F: Int32; Arr: array[0..1] of TIn;
        D: array of TIn; C: TC; end;
    procedure Mut(var V: Int32); begin V := 9 end;
    var A: array of TR; r: TR; S: array of string; t: string;
      SA: array of TSA; sa1: TSA;
    begin
      SetLength(A, 1);
      SetLength(A[0].D, 1);
      A[0].C := TC.Create();
      SetLength(S, 1);
      S[0] := 'ab';
      SetLength(SA, 1);
      for r in A do Mut(r.F);
      for r in A do Mut(r.Arr[0].X);
      for t in S do t[0] := 'x';
      for sa1 in SA do sa1[0] := 2;
      for sa1 in SA do Mut(sa1[1]);
      WriteLn(A[0].F, ' ', A[0].Arr[0].X, ' ', S[0], ' ', SA[0][0], ' ', SA[0][1]);
      for r in A do r.D[0].X := 5;
      for r in A do Mut(r.C.F);
      WriteLn(A[0].D[0].X, ' ', A[0].C.F)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '0 0 ab 0 0' + #10 + '5 9' + #10, 0);
end;

procedure TE2EControlFlowTests.TestRun_ForIn_RecordAndInterfaceEnumerators;
const
  Src = '''
    program P;
    type
      TRangeEnum = record
        Cur, Last: Int;
        function MoveNext(): Boolean;
        function GetCurrent(): Int;
        property Current: Int read GetCurrent;
      end;
      TRange = record
        Lo, Hi: Int;
        function GetEnumerator(): TRangeEnum;
      end;
      IWordEnum = interface
        function MoveNext(): Boolean;
        function GetCurrent(): string;
        property Current: string read GetCurrent;
      end;
      TWordEnum = class(TObject, IWordEnum)
        Words: array of string;
        N: Int;
        function MoveNext(): Boolean;
        function GetCurrent(): string;
      end;
      TWords = class
        Items: array of string;
        function GetEnumerator(): IWordEnum;
      end;
      { a record enumerator carrying a managed field }
      TTagEnum = record
        Prefix: string;
        N: Int;
        function MoveNext(): Boolean;
        function GetCurrent(): string;
        property Current: string read GetCurrent;
      end;
      ITagged = interface
        function GetEnumerator(): TTagEnum;
      end;
      TTagged = class(TObject, ITagged)
        function GetEnumerator(): TTagEnum;
      end;
    var
      Calls: Int;

    function TRangeEnum.MoveNext(): Boolean; begin Cur := Cur + 1; Result := Cur <= Last end;
    function TRangeEnum.GetCurrent(): Int; begin Result := Cur end;
    function TRange.GetEnumerator(): TRangeEnum; begin Result.Cur := Lo - 1; Result.Last := Hi end;
    function TWordEnum.MoveNext(): Boolean; begin N := N + 1; Result := N <= Length(Words) end;
    function TWordEnum.GetCurrent(): string; begin Result := Words[N - 1] + '!' end;
    function TWords.GetEnumerator(): IWordEnum;
    var E: TWordEnum;
    begin
      E := TWordEnum.Create();
      E.Words := Items;
      Result := E
    end;
    function TTagEnum.MoveNext(): Boolean; begin N := N + 1; Result := N <= 3 end;
    function TTagEnum.GetCurrent(): string; begin Result := Prefix + IntToStr(N) end;
    function TTagged.GetEnumerator(): TTagEnum; begin Result.Prefix := 'tag' + '-'; Result.N := 0 end;

    function MakeRange(L, H: Int): TRange;
    begin
      Calls := Calls + 1;
      Result.Lo := L;
      Result.Hi := H
    end;

    procedure InProc(W: TWords);
    var S: string; X: Int; T: ITagged;
    begin
      for S in W do
      begin
        if S = 'b!' then Continue;
        Write(S, ' ')
      end;
      WriteLn();
      for X in MakeRange(1, 9) do
      begin
        if X > 3 then Break;
        Write(X, ' ')
      end;
      WriteLn('calls ', Calls);
      T := TTagged.Create();
      for S in T do Write(S, ' ');
      WriteLn()
    end;

    var
      R: TRange;
      X, Y: Int;
      W: TWords;
      S: string;
    begin
      R.Lo := 2;
      R.Hi := 4;
      for X in R do Write(X, ' ');
      WriteLn();
      for X in R do
        for Y in MakeRange(10, 11) do
          Write(X * 100 + Y, ' ');
      WriteLn();
      W := TWords.Create();
      SetLength(W.Items, 3);
      W.Items[0] := 'a';
      W.Items[1] := 'b';
      W.Items[2] := 'c';
      for S in W do Write(S, ' ');
      WriteLn();
      InProc(W);
      R.Hi := 1;
      for X in R do Write('never');
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '2 3 4 ' + LE +
    '210 211 310 311 410 411 ' + LE +
    'a! b! c! ' + LE +
    'a! c! ' + LE +
    '1 2 3 calls 4' + LE +
    'tag-1 tag-2 tag-3 ' + LE +
    'done' + LE, 0);
  AssertLeakFreeOnAll(Src, 'done');
end;

procedure TE2EControlFlowTests.TestRun_ForIn_CollectionThroughCall_EvaluatedOnce;
const
  Src = '''
    program P;
    type
      TArr = array[0..3] of Int;
      TRec = record A: TArr; D: array of Int; end;
      TObj = class
      public
        Arr: TArr;
        D: array of string;
        function GetR: TRec;
        property R: TRec read GetR;
      end;
    var Calls: Int; Pool: array of TRec; Keep: TObj;
    function F(N: Int): TRec;
    begin
      Calls := Calls + 1;
      Result.A[1] := N; SetLength(Result.D, 2); Result.D[1] := N * 10;
    end;
    function TObj.GetR: TRec; begin Result := F(7); end;
    function MkArr: TArr; begin Calls := Calls + 1; Result[3] := 33; end;
    function G: Int; begin Calls := Calls + 1; Result := 1; end;
    function MkObj: TObj;
    begin
      Calls := Calls + 1;
      Result := TObj.Create(); Result.Arr[2] := 22;
      SetLength(Result.D, 2); Result.D[0] := 'x' + IntToStr(Calls); Result.D[1] := 'y';
    end;
    function GetKeep: TObj; begin Calls := Calls + 1; Result := Keep; end;
    procedure Report(const AWhat: string; ASum: Int);
    begin
      WriteLn(AWhat, ' sum=', ASum, ' calls=', Calls);
      Calls := 0;
    end;
    var O: TObj; X, Sum: Int; S, Acc: string;
    begin
      O := TObj.Create();
      SetLength(Pool, 2); Pool[1].A[0] := 5;
      Sum := 0; for X in F(3).A do Sum := Sum + X; Report('F(3).A', Sum);
      Sum := 0; for X in F(3).D do Sum := Sum + X; Report('F(3).D', Sum);
      Sum := 0; for X in O.R.A do Sum := Sum + X; Report('O.R.A', Sum);
      Sum := 0; for X in MkArr() do Sum := Sum + X; Report('MkArr()', Sum);
      Sum := 0; for X in Pool[G()].A do Sum := Sum + X; Report('Pool[G()].A', Sum);
      Keep := TObj.Create(); SetLength(Keep.D, 3); Keep.D[0] := 'a'; Keep.D[1] := 'b'; Keep.D[2] := 'c';
      Acc := '';
      for S in GetKeep().D do
      begin
        SetLength(Keep.D, 0);
        Acc := Acc + S;
      end;
      WriteLn(Acc, ' ', Length(Keep.D)); Report('GetKeep().D', 0);
      O.Free(); Keep.Free();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'F(3).A sum=3 calls=1' + LineEnding +
    'F(3).D sum=30 calls=1' + LineEnding +
    'O.R.A sum=7 calls=1' + LineEnding +
    'MkArr() sum=33 calls=1' + LineEnding +
    'Pool[G()].A sum=5 calls=1' + LineEnding +
    'abc 0' + LineEnding +
    'GetKeep().D sum=0 calls=1' + LineEnding, 0);
end;

procedure TE2EControlFlowTests.TestRun_Case_BodyLeavesLoop_StackBalanced;
const
  Src = '''
    program P;
    uses SysUtils;
    function Pick(N: Int): string;
    begin
      Result := 'v' + IntToStr(N mod 3)
    end;
    function Leave(N: Int): Int;
    begin
      Result := 0;
      case Pick(N) of
        'v0': Exit(1);
        'v1': begin Result := 2; Exit; end;
      else
        Exit(3);
      end;
    end;
    var
      I, J, T: Int;
    begin
      T := 0;
      for I := 1 to 1200000 do
      begin
        T := T + 1;
        case I mod 4 of
          1: Continue;
        end;
        case Pick(I) of
          'v0': Continue;
          'v1': T := T + 1;
        end;
        for J := 0 to 3 do
          case J of
            2: Break;
          end;
        T := T + Leave(I) + J;
      end;
      WriteLn(T);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '4200000' + LineEnding, 0);
end;

procedure TE2EControlFlowTests.TestRun_ContinueInRepeat_TestsCondition;
const
  Src = '''
    program P;
    var
      N, M, Checks, Odd: Int;
    function Again(): Boolean;
    begin
      Inc(Checks);
      Result := N < 3;
    end;
    begin
      repeat
        Inc(N);
        if N > 10 then
          Break;
        Continue;
      until not Again();
      WriteLn(N, ' ', Checks);
      N := 0;
      repeat
        Inc(N);
        M := 0;
        repeat
          Inc(M);
          try
            if M mod 2 = 0 then
              Continue;
            Inc(Odd);
          finally
            Inc(Checks);
          end;
        until M >= 4;
        if N = 2 then
          Continue;
      until N >= 2;
      WriteLn(N, ' ', M, ' ', Odd, ' ', Checks);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '3 3' + LE +
    '2 4 4 11' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_SignedAgainstUnsigned_ComparesValues;
const
  Src = '''
    program P;
    type
      TE = (eA = -3, eB, eC = 5);
    var
      E, G: TE;
      U: UInt32;
      I: Int32;
    { < <= = >= > <> as a value and as a condition }
    procedure P0(X: Int8; Y: Byte);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P1(X: Int8; Y: UInt16);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P2(X: Int8; Y: UInt32);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P3(X: Int16; Y: Byte);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P4(X: Int16; Y: UInt16);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P5(X: Int16; Y: UInt32);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P6(X: Int32; Y: Byte);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P7(X: Int32; Y: UInt16);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P8(X: Int32; Y: UInt32);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P9(X: Int64; Y: Byte);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P10(X: Int64; Y: UInt16);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    procedure P11(X: Int64; Y: UInt32);
    var N: Int;
    begin
      N := Ord(X < Y) + 2 * Ord(X <= Y) + 4 * Ord(X = Y) + 8 * Ord(X >= Y) +
        16 * Ord(X > Y) + 32 * Ord(X <> Y);
      if Y > X then N := N + 100;
      if Y >= X then N := N + 200;
      if X = Y then N := N + 400;
      while Y < X do begin N := N + 800; Break end;
      Write(N, ' ');
    end;
    begin
      P0(-1, 5); P0(7, 5); P0(5, 5); P0(-1, 255);
      WriteLn();
      P1(-1, 5); P1(7, 5); P1(5, 5); P1(-1, 65535);
      WriteLn();
      P2(-1, 5); P2(7, 5); P2(5, 5); P2(-1, 4294967295);
      WriteLn();
      P3(-1, 5); P3(7, 5); P3(5, 5); P3(-1, 255);
      WriteLn();
      P4(-1, 5); P4(7, 5); P4(5, 5); P4(-1, 65535);
      WriteLn();
      P5(-1, 5); P5(7, 5); P5(5, 5); P5(-1, 4294967295);
      WriteLn();
      P6(-1, 5); P6(7, 5); P6(5, 5); P6(-1, 255);
      WriteLn();
      P7(-1, 5); P7(7, 5); P7(5, 5); P7(-1, 65535);
      WriteLn();
      P8(-1, 5); P8(7, 5); P8(5, 5); P8(-1, 4294967295);
      WriteLn();
      P9(-1, 5); P9(7, 5); P9(5, 5); P9(-1, 255);
      WriteLn();
      P10(-1, 5); P10(7, 5); P10(5, 5); P10(-1, 65535);
      WriteLn();
      P11(-1, 5); P11(7, 5); P11(5, 5); P11(-1, 4294967295);
      WriteLn();
      E := eA;
      G := eC;
      U := 7;
      I := -2;
      WriteLn(E < G, ' ', G > E, ' ', U > -1, ' ', -1 < U, ' ', I < U);
      while I < U do
        Inc(I);
      WriteLn(I);
      U := 4000000000;
      I := 5;
      WriteLn(U > I, ' ', U > 3000000000, ' ', U > 5);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    '335 856 614 335 ' + LE +
    'True True True True True' + LE +
    '7' + LE +
    'True True True' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_NestedLocalsNamedLikeOuterOnes;
const
  Src = '''
    program P;
    type
      PInt64 = ^Int64;
    procedure Bump(var V: Int);
    begin
      V := V + 40;
    end;
    procedure Give(out V: Int64);
    begin
      V := 43;
    end;
    function Outer(N: Int): Int;
    var
      I, Sum: Int;
      function Inner(K: Int): Int;
      var
        I, Sum: Int;
        P: ^Int;
      begin
        I := K;
        Sum := 1;
        Bump(I);
        Bump(Sum);
        P := @Sum;
        P^ := P^ + 1;
        Result := I * 1000 + Sum;
      end;
    begin
      Sum := 0;
      for I := 1 to N do
        Sum := Sum + Inner(I) mod 7 + I;
      Result := Sum + Inner(2);
    end;
    function Twice(): Int;
      function Number(): Int64;
      begin
        Give(Result);
      end;
      function Text(): string;
        procedure Fill(var S: string);
        begin
          S := 'text';
        end;
      begin
        Fill(Result);
      end;
    begin
      Result := 2;
      WriteLn(Number(), ' ', Text());
      Result := Result + 1;
    end;
    begin
      WriteLn(Outer(5));
      WriteLn(Twice());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '42073' + LE +
    '43 text' + LE +
    '3' + LE, 0);
  AssertLeakFreeOnAll(Src, 'text');
end;

procedure TE2EControlFlowTests.TestRun_CaseSelector_WholeValueAndSign;
const
  Src = '''
    program P;
    function CI64(X: Int64): Int;
    begin
      case X of
        1: Result := 1;
        5..9: Result := 2;
        -4..-1: Result := 3;
        10000000000..10000000005: Result := 4;
        Low(Int64): Result := 5;
      else
        Result := 0;
      end;
    end;
    function CU64(X: UInt64): Int;
    begin
      case X of
        1: Result := 1;
        5..10000000000: Result := 2;
        18446744073709551615: Result := 3;
        9223372036854775807..9223372036854775809: Result := 4;
      else
        Result := 0;
      end;
    end;
    function CU32(X: UInt32): Int;
    begin
      case X of
        1: Result := 1;
        5..4000000000: Result := 2;
        4294967295: Result := 3;
      else
        Result := 0;
      end;
    end;
    function CI32(X: Int32): Int;
    begin
      case X of
        -2147483648..-1: Result := 1;
        0..2147483647: Result := 2;
      else
        Result := 0;
      end;
    end;
    function CI8(X: Int8): Int;
    begin
      case X of
        -128..-1: Result := 1;
        0..127: Result := 2;
      else
        Result := 0;
      end;
    end;
    function CB(X: Byte): Int;
    begin
      case X of
        0..127: Result := 1;
        128..255: Result := 2;
      else
        Result := 0;
      end;
    end;
    begin
      WriteLn(CI64(1), CI64(4294967297), CI64(6), CI64(4294967302), CI64(-2),
        CI64(4294967295), CI64(10000000003), CI64(1410065411), CI64(Low(Int64)),
        CI64(0));
      WriteLn(CU64(1), CU64(5), CU64(9999999999), CU64(18446744073709551615),
        CU64(10000000001), CU64(9223372036854775808), CU64(4294967295));
      WriteLn(CU32(1), CU32(5), CU32(3000000000), CU32(4294967295), CU32(2),
        CU32(4000000001));
      WriteLn(CI32(Low(Int32)), CI32(-1), CI32(0), CI32(High(Int32)));
      WriteLn(CI8(-128), CI8(-1), CI8(0), CI8(127), CB(0), CB(127), CB(128),
        CB(255));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1020304050' + LE +
    '1223042' + LE +
    '122300' + LE +
    '1122' + LE +
    '11221122' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_HugeNamedConstant_ComparesAsUInt64;
const
  Src = '''
    program P;
    const
      Big = 18446744073709551615;
      Half = 9223372036854775808;
    var
      I8: Int8;
      I3: Int32;
      U3: UInt32;
      U6: UInt64;
    begin
      I8 := 5;
      I3 := 5;
      U3 := 4294967295;
      U6 := 7;
      WriteLn(I3 < Big, ' ', I3 = Big, ' ', Big > I3, ' ', I8 < Half, ' ',
        I8 > Big);
      WriteLn(U3 < Big, ' ', U3 = Big, ' ', U6 < Big, ' ', U6 >= Half);
      if I3 < Half then
        WriteLn('less');
      WriteLn(I3 + Half);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True False True True False' + LE +
    'True False True False' + LE +
    'less' + LE +
    '9223372036854775813' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_HugeUInt64_OrdersAboveOthers;
const
  Src = '''
    program P;
    type
      TE = (eA, eB);
    var
      Q, R: UInt64;
      D: UInt32;
      W: UInt16;
      B: Byte;
      I: Int32;
      E: TE;
    begin
      Q := 18446744073709551615;
      R := 9223372036854775807;
      D := 4294967295;
      W := 5;
      B := 5;
      I := 5;
      E := eB;
      WriteLn(Q > R, ' ', R < Q, ' ', Q < R, ' ', R > Q, ' ', R >= Q);
      WriteLn(Q > D, ' ', D < Q, ' ', Q > W, ' ', W < Q, ' ', Q > B, ' ', B < Q);
      WriteLn(Q > I, ' ', I < Q, ' ', I >= Q, ' ', Q > E, ' ', E < Q);
      if Q <= I then
        WriteLn('wrong');
      if I > Q then
        WriteLn('wrong');
      while Q < E do
        Q := R;
      WriteLn(Q);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True True False False False' + LE +
    'True True True True True True' + LE +
    'True True False True True' + LE +
    '18446744073709551615' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_SignedAgainstUInt64_ComparesValues;
const
  Src = '''
    program P;
    type
      TEn = (eNeg = -1, eZero, eOne);
    const
      Neg: Int32 = -1;
      Two: Int32 = 2;
      Huge: UInt64 = 18446744073709551615;
    var
      U: UInt64;
      I: Int32;
      S: Int8;
      E: TEn;
      N: Int;

    procedure Six(A, B, C, D, F, G: Boolean);
    begin
      WriteLn(Ord(A), Ord(B), Ord(C), Ord(D), Ord(F), Ord(G));
    end;

    procedure Values(X: Int32; Y: UInt64);
    begin
      Six(X = Y, X <> Y, X < Y, X <= Y, X > Y, X >= Y);
      Six(Y = X, Y <> X, Y < X, Y <= X, Y > X, Y >= X);
    end;

    procedure Branches(X: Int8; Y: UInt64);
    var
      T: string;
      K: Int;
    begin
      T := '';
      if X = Y then T := T + 'eq ';
      if X < Y then T := T + 'lt ';
      if Y > X then T := T + 'gt ';
      if Y <= X then T := T + 'le ';
      K := 0;
      while X >= Y do
      begin
        Inc(K);
        if K = 2 then Break;
      end;
      T := T + IntToStr(K);
      repeat
        Inc(K);
      until (X < Y) or (K > 5);
      WriteLn(T, ' ', K);
    end;

    begin
      Values(-1, 18446744073709551615);
      Values(-1, 0);
      Values(5, 5);
      Values(2147483647, 9223372036854775808);
      Branches(-1, 18446744073709551615);
      Branches(7, 7);
      Branches(-128, 0);
      { constants on either side }
      U := 18446744073709551615;
      I := -1;
      S := -1;
      E := eNeg;
      WriteLn(U = Neg, ' ', U > Neg, ' ', Two < U, ' ', U = Two);
      WriteLn(I = Huge, ' ', I < Huge, ' ', S = 18446744073709551615, ' ',
        18446744073709551615 > S);
      WriteLn(E = U, ' ', E < U, ' ', eNeg = U, ' ', U > eNeg);
      { case }
      case U of
        Neg: WriteLn('one');
        Neg..5: WriteLn('range');
      else
        WriteLn('none');
      end;
      U := 3;
      case U of
        Neg..5: WriteLn('range');
      else
        WriteLn('none');
      end;
      case S of
        Huge: WriteLn('one');
        0..Huge: WriteLn('range');
      else
        WriteLn('none');
      end;
      { a negative upper bound of an unsigned counter }
      N := 0;
      for U := 0 to I do
      begin
        Inc(N);
        if N >= 3 then Break;
      end;
      for U := I downto 0 do
      begin
        Inc(N);
        if N >= 3 then Break;
      end;
      Write(N, ' ');
      I := 2;
      for U := 0 to I do Inc(N);
      for U := I downto 0 do Inc(N);
      WriteLn(N);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '011100' + LE +
    '010011' + LE +
    '011100' + LE +
    '010011' + LE +
    '100101' + LE +
    '100101' + LE +
    '011100' + LE +
    '010011' + LE +
    'lt gt 0 1' + LE +
    'eq le 2 6' + LE +
    'lt gt 0 1' + LE +
    'False True True False' + LE +
    'False True False True' + LE +
    'False True False True' + LE +
    'none' + LE +
    'range' + LE +
    'none' + LE +
    '0 6' + LE, 0);
end;

procedure TE2EControlFlowTests.TestRun_For_BoundWiderThanCounter;
const
  Src = '''
    program P;
    var
      B: Byte;
      I, N: Int32;
    begin
      I := 300;
      N := 0;
      for B := 0 to I do
      begin
        Inc(N);
        if N = 1000 then Break;
      end;
      WriteLn(N);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '45' + LE, 0);
end;

initialization
  RegisterTest(TE2EControlFlowTests);

end.
