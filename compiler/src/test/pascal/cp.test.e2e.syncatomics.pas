{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.syncatomics;

{ The lowering of the stdlib's Sync.Atomics, asserted on the assembly the
  compiler emits for it, on BOTH ISAs (--emit-asm --target macos-arm64 and
  linux-x86_64), plus run-time guards against the compiler caching or moving
  memory accesses across an atomic operation.

  Why here and not in the stdlib suite or a GenAsm unit test: the in-process
  GenAsm harness parses a unit from a string and cannot resolve the unit's
  own uses (Sync.Atomics needs SysUtils), and a stdlib test has no reliable
  way to find the compiler binary.  This e2e harness already drives
  compiler/target/blaise with the stdlib on its unit path, which is exactly
  what a program using Sync.Atomics sees.  Functional and multi-threaded
  tests of the unit live in stdlib/src/test/pascal/sync.atomics.tests.pas. }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2ESyncAtomicsTests = class(TE2ETestCase)
  private
    function EmitAsm(const ATarget, AName, ASrc: string): string;
    procedure CheckRoutines(const ATarget: string; AArm64: Boolean);
    procedure CheckDispatch(const ATarget: string; AArm64: Boolean);
    procedure CheckLoadInLoop(const ATarget: string; AArm64: Boolean);
  protected
    procedure SetUp; override;
  published
    { every assembler routine (operation x width x order) holds the
      instruction its order lowers to: LDR/LDAR, STR/STLR, the LSE forms with
      the matching suffix and DMB ISH/ISHLD on arm64 }
    procedure TestAsm_Arm64_EveryOperationAndOrder;
    { MOV loads, MOV or XCHG stores, LOCK XADD, LOCK CMPXCHG loops, XCHG,
      LOCK CMPXCHG and MFENCE on x86-64 }
    procedure TestAsm_X86_64_EveryOperationAndOrder;
    { each method of each atomic type calls exactly the routines of its own
      operation and width, on both ISAs }
    procedure TestAsm_MethodsCallTheirOwnRoutines_BothIsas;
    { a spin loop on Load(moAcquire) calls Load inside the loop: the load is
      not hoisted out of it }
    procedure TestAsm_SpinLoop_LoadStaysInsideTheLoop_BothIsas;
    { the unit builds through the internal assembler and linker for every
      x86-64 target }
    procedure TestCrossBuild_EveryX86Target;
    { a thread spinning on Load(moAcquire) sees another thread's Store: it
      would spin to the cap if the load were hoisted out of the loop }
    procedure TestRun_SpinOnAcquireLoad_SeesTheStore;
    { plain data written before Store(moRelease) is seen after the
      Load(moAcquire) that reads it }
    procedure TestRun_ReleaseAcquire_PublishesPlainData;
  end;

implementation

uses
  Classes, SysUtils;

const
  ProbeSrc = '''
    program atomics_probe;
    uses Sync.Atomics;
    var
      I32: TAtomicInt32;
      U32: TAtomicUInt32;
      I64: TAtomicInt64;
      U64: TAtomicUInt64;
      P: TAtomicPointer;
      E32: Int32;
      EU32: UInt32;
      E64: Int64;
      EU64: UInt64;
      EP: Pointer;
    begin
      I32.Store(I32.Load() + I32.Exchange(1) + I32.FetchAdd(1) + I32.FetchSub(1) +
        I32.FetchAnd(1) + I32.FetchOr(1) + I32.FetchXor(1));
      U32.Store(U32.Load() + U32.Exchange(1) + U32.FetchAdd(1) + U32.FetchSub(1) +
        U32.FetchAnd(1) + U32.FetchOr(1) + U32.FetchXor(1));
      I64.Store(I64.Load() + I64.Exchange(1) + I64.FetchAdd(1) + I64.FetchSub(1) +
        I64.FetchAnd(1) + I64.FetchOr(1) + I64.FetchXor(1));
      U64.Store(U64.Load() + U64.Exchange(1) + U64.FetchAdd(1) + U64.FetchSub(1) +
        U64.FetchAnd(1) + U64.FetchOr(1) + U64.FetchXor(1));
      P.Store(P.Load());
      P.Exchange(nil);
      P.FetchAdd(8);
      P.FetchSub(8);
      P.FetchAnd(1);
      P.FetchOr(1);
      P.FetchXor(1);
      I32.CompareExchange(E32, 1);
      I32.CompareExchange(E32, 1, moAcqRel, moAcquire);
      U32.CompareExchange(EU32, 1);
      U32.CompareExchange(EU32, 1, moAcqRel, moAcquire);
      I64.CompareExchange(E64, 1);
      I64.CompareExchange(E64, 1, moAcqRel, moAcquire);
      U64.CompareExchange(EU64, 1);
      U64.CompareExchange(EU64, 1, moAcqRel, moAcquire);
      P.CompareExchange(EP, nil);
      P.CompareExchange(EP, nil, moAcqRel, moAcquire);
      AtomicFence(moAcquire);
      AtomicSignalFence(moSeqCst)
    end.
    ''';

  SpinSrc = '''
    program atomics_spin;
    uses Sync.Atomics;
    var
      GFlag: TAtomicInt32;
    function Spin: Int;
    var
      N: Int;
    begin
      N := 0;
      while GFlag.Load(moAcquire) = 0 do
        N := N + 1;
      Result := N
    end;
    begin
      GFlag.Store(1);
      WriteLn(Spin())
    end.
    ''';

procedure TE2ESyncAtomicsTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-syncatomics');
end;

{ Only stdout is assembly: the shell writes it to the .s file, so a compiler
  note on stderr never mixes into it. }
function TE2ESyncAtomicsTests.EmitAsm(const ATarget, AName, ASrc: string): string;
var
  Dir, SrcFile, AsmFile, Cache, Out_: string;
  Rc: Int;
  L: TStringList;
begin
  { A directory of its own, emptied first: a unit found compiled in a warm
    cache, or beside the source, is not re-emitted as assembly, and the
    suite's threaded methods must not share one. }
  Dir := FScratch + '/emit-' + AName + '-' + ATarget;
  RunProc('rm', ['-rf', Dir], Out_);
  Cache := Dir + '/cache';
  ForceDirectories(Cache);
  SrcFile := Dir + '/' + AName + '.pas';
  AsmFile := Dir + '/' + AName + '.s';
  WriteFile(SrcFile, ASrc);
  Rc := RunProc('sh',
    ['-c', '"$1" --source "$2" --unit-path "$3" --unit-path "$4" --unit-cache "$5" ' +
     '--target "$6" --emit-asm > "$7"',
     'sh', ProjectRoot() + 'compiler/target/blaise', SrcFile, FRTLUnitPath,
     FStdlibUnitPath, Cache, ATarget, AsmFile], Out_);
  AssertEquals('emit-asm ' + ATarget + ': ' + Out_, 0, Rc);
  L := TStringList.Create();
  try
    L.LoadFromFile(AsmFile);
    Result := L.Text;
  finally
    L.Free();
  end;
end;

{ The trimmed lines of the routine whose label is ASym, up to the next
  global label (a line ending in ':' that does not start with 'L' or '.L'). }
function RoutineLines(const AAsm, ASym: string): TStringList;
var
  All: TStringList;
  I: Int;
  S: string;
  Inside: Boolean;
begin
  Result := TStringList.Create();
  All := TStringList.Create();
  try
    All.Text := AAsm;
    Inside := False;
    for I := 0 to All.Count - 1 do
    begin
      S := Trim(All.Strings[I]);
      if S = ASym + ':' then
      begin
        Inside := True;
        continue;
      end;
      if not Inside then
        continue;
      if (S <> '') and (Copy(S, Length(S) - 1, 1) = ':') and
         (Copy(S, 0, 1) <> 'L') and (Copy(S, 0, 2) <> '.L') then
        break;
      if (S <> '') and (Copy(S, 0, 1) <> '.') then
        Result.Add(S);
    end;
  finally
    All.Free();
  end;
end;

function HasLine(ALines: TStringList; const ALine: string): Boolean;
var
  I: Int;
begin
  Result := False;
  for I := 0 to ALines.Count - 1 do
    if ALines.Strings[I] = ALine then
      Exit(True);
end;

function Joined(ALines: TStringList): string;
var
  I: Int;
begin
  Result := '';
  for I := 0 to ALines.Count - 1 do
    Result := Result + ALines.Strings[I] + ' | ';
end;

procedure TE2ESyncAtomicsTests.CheckRoutines(const ATarget: string; AArm64: Boolean);
const
  Orders: array[0..3] of string = ('Rlx', 'Acq', 'Rel', 'AL');
  Lse: array[0..3] of string = ('', 'a', 'l', 'al');
var
  Asm_, Pre, R, Sx, A, B, C, Si, Ax, Cx, Dx: string;
  W, O: Int;

  procedure Expect(const ARoutine, ALine: string);
  var
    L: TStringList;
  begin
    L := RoutineLines(Asm_, Pre + 'Sync.Atomics.0.' + ARoutine);
    try
      AssertTrue(ATarget + ' ' + ARoutine + ' has no body', L.Count > 0);
      AssertTrue(ATarget + ' ' + ARoutine + ' lacks [' + ALine + ']: ' + Joined(L),
        HasLine(L, ALine));
    finally
      L.Free();
    end;
  end;

  procedure ExpectExactly(const ARoutine, ABody: string);
  var
    L: TStringList;
  begin
    L := RoutineLines(Asm_, Pre + 'Sync.Atomics.0.' + ARoutine);
    try
      AssertEquals(ATarget + ' ' + ARoutine, ABody, Joined(L));
    finally
      L.Free();
    end;
  end;

begin
  Asm_ := EmitAsm(ATarget, 'routines', ProbeSrc);
  if AArm64 then Pre := '_' else Pre := '';
  for W := 0 to 1 do
  begin
    if W = 0 then
    begin
      Sx := '32';
      R := 'w';
      Si := '%esi'; Ax := '%eax'; Cx := '%ecx'; Dx := '%edx';
      A := 'l';
    end
    else
    begin
      Sx := '64';
      R := 'x';
      Si := '%rsi'; Ax := '%rax'; Cx := '%rcx'; Dx := '%rdx';
      A := 'q';
    end;
    if AArm64 then
    begin
      ExpectExactly('AtLoad' + Sx + '_Rlx', 'ldr ' + R + '0, [x0] | ret | ');
      ExpectExactly('AtLoad' + Sx + '_Acq', 'ldar ' + R + '0, [x0] | ret | ');
      ExpectExactly('AtStore' + Sx + '_Rlx', 'str ' + R + '1, [x0] | ret | ');
      ExpectExactly('AtStore' + Sx + '_Rel', 'stlr ' + R + '1, [x0] | ret | ');
      ExpectExactly('AtStore' + Sx + '_Sc', 'stlr ' + R + '1, [x0] | ret | ');
    end
    else
    begin
      ExpectExactly('AtLoad' + Sx + '_Rlx', 'mov' + A + ' (%rdi), ' + Ax + ' | ret | ');
      ExpectExactly('AtLoad' + Sx + '_Acq', 'mov' + A + ' (%rdi), ' + Ax + ' | ret | ');
      ExpectExactly('AtStore' + Sx + '_Rlx', 'mov' + A + ' ' + Si + ', (%rdi) | ret | ');
      ExpectExactly('AtStore' + Sx + '_Rel', 'mov' + A + ' ' + Si + ', (%rdi) | ret | ');
      ExpectExactly('AtStore' + Sx + '_Sc', 'xchg' + A + ' ' + Si + ', (%rdi) | ret | ');
    end;
    for O := 0 to 3 do
    begin
      B := Sx + '_' + Orders[O];
      if AArm64 then
      begin
        C := ' ' + R + '1, ' + R + '9, [x0]';
        Expect('AtXchg' + B, 'swp' + Lse[O] + C);
        Expect('AtAdd' + B, 'ldadd' + Lse[O] + C);
        Expect('AtSub' + B, 'neg ' + R + '1, ' + R + '1');
        Expect('AtSub' + B, 'ldadd' + Lse[O] + C);
        Expect('AtAnd' + B, 'mvn ' + R + '1, ' + R + '1');
        Expect('AtAnd' + B, 'ldclr' + Lse[O] + C);
        Expect('AtOr' + B, 'ldset' + Lse[O] + C);
        Expect('AtXor' + B, 'ldeor' + Lse[O] + C);
        Expect('AtCas' + B, 'cas' + Lse[O] + ' ' + R + '10, ' + R + '2, [x0]');
      end
      else
      begin
        Expect('AtXchg' + B, 'xchg' + A + ' ' + Si + ', (%rdi)');
        Expect('AtAdd' + B, 'lock xadd' + A + ' ' + Ax + ', (%rdi)');
        Expect('AtSub' + B, 'neg' + A + ' ' + Si);
        Expect('AtSub' + B, 'lock xadd' + A + ' ' + Ax + ', (%rdi)');
        Expect('AtAnd' + B, 'and' + A + ' ' + Si + ', ' + Cx);
        Expect('AtAnd' + B, 'lock cmpxchg' + A + ' ' + Cx + ', (%rdi)');
        Expect('AtOr' + B, 'or' + A + ' ' + Si + ', ' + Cx);
        Expect('AtOr' + B, 'lock cmpxchg' + A + ' ' + Cx + ', (%rdi)');
        Expect('AtXor' + B, 'xor' + A + ' ' + Si + ', ' + Cx);
        Expect('AtXor' + B, 'lock cmpxchg' + A + ' ' + Cx + ', (%rdi)');
        Expect('AtCas' + B, 'lock cmpxchg' + A + ' ' + Dx + ', (%rdi)');
      end;
    end;
  end;
  if AArm64 then
  begin
    ExpectExactly('AtFence_Acq', 'dmb ishld | ret | ');
    ExpectExactly('AtFence_Rel', 'dmb ish | ret | ');
    ExpectExactly('AtFence_Sc', 'dmb ish | ret | ');
  end
  else
  begin
    ExpectExactly('AtFence_Acq', 'ret | ');
    ExpectExactly('AtFence_Rel', 'ret | ');
    ExpectExactly('AtFence_Sc', 'mfence | ret | ');
  end;
  ExpectExactly('AtFence_None', 'ret | ');
end;

procedure TE2ESyncAtomicsTests.TestAsm_Arm64_EveryOperationAndOrder;
begin
  CheckRoutines('macos-arm64', True);
end;

procedure TE2ESyncAtomicsTests.TestAsm_X86_64_EveryOperationAndOrder;
begin
  CheckRoutines('linux-x86_64', False);
end;

{ The routines a method body calls, sorted: 'AtAdd32_AL,AtAdd32_Acq,...'. }
function CalledRoutines(const AAsm, AMethodSym, APre: string): string;
var
  L, Names: TStringList;
  I, P: Int;
  S, Key: string;
begin
  L := RoutineLines(AAsm, APre + AMethodSym);
  Names := TStringList.Create();
  try
    Key := APre + 'Sync.Atomics.0.At';
    for I := 0 to L.Count - 1 do
    begin
      S := L.Strings[I];
      P := Pos(Key, S);
      if P >= 0 then
      begin
        S := Copy(S, P + Length(APre) + Length('Sync.Atomics.0.'), Length(S));
        if Names.IndexOf(S) < 0 then
          Names.Add(S);
      end;
    end;
    Names.Sort();
    Result := Names.CommaText;
  finally
    Names.Free();
    L.Free();
  end;
end;

procedure TE2ESyncAtomicsTests.CheckDispatch(const ATarget: string; AArm64: Boolean);
const
  Types: array[0..4] of string = ('TAtomicInt32', 'TAtomicUInt32', 'TAtomicInt64',
    'TAtomicUInt64', 'TAtomicPointer');
  Rmw: array[0..6] of string = ('Exchange', 'FetchAdd', 'FetchSub', 'FetchAnd',
    'FetchOr', 'FetchXor', 'CompareExchange');
  RoutineOf: array[0..6] of string = ('Xchg', 'Add', 'Sub', 'And', 'Or', 'Xor', 'Cas');
var
  Asm_, Pre, W, M, Sym, Expected: string;
  T, K: Int;
  All: TStringList;
  I: Int;
begin
  Asm_ := EmitAsm(ATarget, 'dispatch', ProbeSrc);
  if AArm64 then Pre := '_' else Pre := '';
  for T := 0 to 4 do
  begin
    if T < 2 then W := '32' else W := '64';
    AssertEquals(ATarget + ' ' + Types[T] + '.Load',
      'AtLoad' + W + '_Acq,AtLoad' + W + '_Rlx',
      CalledRoutines(Asm_, 'Sync.Atomics.0.' + Types[T] + '..Load', Pre));
    AssertEquals(ATarget + ' ' + Types[T] + '.Store',
      'AtStore' + W + '_Rel,AtStore' + W + '_Rlx,AtStore' + W + '_Sc',
      CalledRoutines(Asm_, 'Sync.Atomics.0.' + Types[T] + '..Store', Pre));
    for K := 0 to 6 do
    begin
      M := 'At' + RoutineOf[K] + W;
      Expected := M + '_AL,' + M + '_Acq,' + M + '_Rel,' + M + '_Rlx';
      if K = 6 then
      begin
        { both CompareExchange overloads: find their mangled labels }
        All := TStringList.Create();
        try
          All.Text := Asm_;
          for I := 0 to All.Count - 1 do
          begin
            Sym := Trim(All.Strings[I]);
            if (Pos(Pre + 'Sync.Atomics.0.' + Types[T] + '..CompareExchange', Sym) = 0) and
               (Copy(Sym, Length(Sym) - 1, 1) = ':') then
            begin
              Sym := Copy(Sym, Length(Pre), Length(Sym) - Length(Pre) - 1);
              AssertEquals(ATarget + ' ' + Sym, Expected, CalledRoutines(Asm_, Sym, Pre));
            end;
          end;
        finally
          All.Free();
        end;
      end
      else
        AssertEquals(ATarget + ' ' + Types[T] + '.' + Rmw[K], Expected,
          CalledRoutines(Asm_, 'Sync.Atomics.0.' + Types[T] + '..' + Rmw[K], Pre));
    end;
  end;
  AssertEquals(ATarget + ' AtomicFence', 'AtFence_Acq,AtFence_Rel,AtFence_Sc',
    CalledRoutines(Asm_, 'Sync.Atomics.0.AtomicFence', Pre));
  AssertEquals(ATarget + ' AtomicSignalFence', 'AtFence_None',
    CalledRoutines(Asm_, 'Sync.Atomics.0.AtomicSignalFence', Pre));
end;

procedure TE2ESyncAtomicsTests.TestAsm_MethodsCallTheirOwnRoutines_BothIsas;
begin
  CheckDispatch('macos-arm64', True);
  CheckDispatch('linux-x86_64', False);
end;

{ In Spin's body: the call to TAtomicInt32.Load must lie between a label and
  a later branch back to that label. }
procedure TE2ESyncAtomicsTests.CheckLoadInLoop(const ATarget: string; AArm64: Boolean);
var
  Asm_, S, Target, Pre: string;
  All, Body: TStringList;
  I, CallAt, LabelAt, SpacePos: Int;
  Inside: Boolean;
begin
  Asm_ := EmitAsm(ATarget, 'spin', SpinSrc);
  if AArm64 then Pre := '_' else Pre := '';
  { the program's routine label is the last one ending in 'Spin:' }
  All := TStringList.Create();
  Body := TStringList.Create();
  try
    All.Text := Asm_;
    Inside := False;
    for I := 0 to All.Count - 1 do
    begin
      S := Trim(All.Strings[I]);
      if (Length(S) >= 5) and (Copy(S, Length(S) - 5, 5) = 'Spin:') and
         (Pos('Sync.Atomics.0.', S) < 0) then
      begin
        Inside := True;
        Body.Clear();
        continue;
      end;
      if Inside then
      begin
        if (S = 'ret') or (S = 'retq') then
          Inside := False
        else if S <> '' then
          Body.Add(S);
      end;
    end;
    AssertTrue(ATarget + ': Spin not found', Body.Count > 0);
    CallAt := -1;
    for I := 0 to Body.Count - 1 do
      if Pos(Pre + 'Sync.Atomics.0.TAtomicInt32..Load', Body.Strings[I]) >= 0 then
        CallAt := I;
    AssertTrue(ATarget + ': Spin does not call Load: ' + Joined(Body), CallAt >= 0);
    { a branch after the call whose target label precedes the call }
    for I := CallAt + 1 to Body.Count - 1 do
    begin
      S := Body.Strings[I];
      SpacePos := Pos(' ', S);
      if (SpacePos > 0) and ((Copy(S, 0, 1) = 'b') or (Copy(S, 0, 1) = 'j')) then
      begin
        Target := Trim(Copy(S, SpacePos + 1, Length(S)));
        LabelAt := Body.IndexOf(Target + ':');
        if (LabelAt >= 0) and (LabelAt < CallAt) then
          Exit;
      end;
    end;
    Fail(ATarget + ': no loop branch encloses the Load call: ' + Joined(Body));
  finally
    Body.Free();
    All.Free();
  end;
end;

procedure TE2ESyncAtomicsTests.TestAsm_SpinLoop_LoadStaysInsideTheLoop_BothIsas;
begin
  CheckLoadInLoop('macos-arm64', True);
  CheckLoadInLoop('linux-x86_64', False);
end;

procedure TE2ESyncAtomicsTests.TestCrossBuild_EveryX86Target;
const
  Targets: array[0..2] of string = ('linux-x86_64', 'freebsd-x86_64', 'windows-x86_64');
var
  I, Rc: Int;
  Dir, SrcFile, Cache, Out_: string;
begin
  for I := 0 to 2 do
  begin
    Dir := FScratch + '/cross-' + Targets[I];
    RunProc('rm', ['-rf', Dir], Out_);
    Cache := Dir + '/cache';
    ForceDirectories(Cache);
    SrcFile := Dir + '/cross.pas';
    WriteFile(SrcFile, ProbeSrc);
    Rc := RunProc(ProjectRoot() + 'compiler/target/blaise',
      ['--source', SrcFile, '--unit-path', FRTLUnitPath, '--unit-path', FStdlibUnitPath,
       '--unit-cache', Cache, '--target', Targets[I], '--output', Dir + '/cross'], Out_);
    AssertEquals(Targets[I] + ': ' + Out_, 0, Rc);
  end;
end;

procedure TE2ESyncAtomicsTests.TestRun_SpinOnAcquireLoad_SeesTheStore;
const
  Src = '''
    program spin_sees_store;
    uses Classes, SysUtils, Sync.Atomics;
    const
      Cap = 2000000000;
    var
      GFlag: TAtomicInt32;
      GStarted: TAtomicInt32;
      GSpins: Int64;
    type
      TSpinner = class(TThread)
      protected
        procedure Execute; override;
      end;
    procedure TSpinner.Execute;
    var
      N: Int64;
    begin
      N := 0;
      GStarted.Store(1, moRelease);
      while (GFlag.Load(moAcquire) = 0) and (N < Cap) do
        N := N + 1;
      GSpins := N
    end;
    var
      T: TSpinner;
    begin
      T := TSpinner.Create(False);
      while GStarted.Load(moAcquire) = 0 do ;
      Sleep(20);
      GFlag.Store(1, moRelease);
      T.WaitFor();
      if GSpins >= Cap then
        WriteLn('hoisted: spun to the cap')
      else if GSpins = 0 then
        WriteLn('the flag was set before the loop')
      else
        WriteLn('seen')
    end.
    ''';
var
  Out_: string;
  EC: Int;
begin
  AssertTrue('compile+run: ' + Out_, CompileAndRunNative(Src, Out_, EC));
  AssertEquals(0, EC);
  AssertEquals('seen' + LineEnding, Out_);
end;

procedure TE2ESyncAtomicsTests.TestRun_ReleaseAcquire_PublishesPlainData;
const
  Src = '''
    program publishes_plain_data;
    uses Classes, SysUtils, Sync.Atomics;
    const
      Rounds = 200000;
    var
      GData: array[0..3] of Int64;
      GReady: TAtomicInt64;
      GDone: TAtomicInt64;
      GBad: Int;
    type
      TReader = class(TThread)
      protected
        procedure Execute; override;
      end;
    procedure TReader.Execute;
    var
      R, I: Int;
    begin
      for R := 1 to Rounds do
      begin
        while GReady.Load(moAcquire) <> R do ;
        for I := 0 to 3 do
          if GData[I] <> R * (I + 1) then
            GBad := GBad + 1;
        GDone.Store(R, moRelease)
      end
    end;
    var
      T: TReader;
      R, I: Int;
    begin
      T := TReader.Create(False);
      for R := 1 to Rounds do
      begin
        for I := 0 to 3 do
          GData[I] := R * (I + 1);
        GReady.Store(R, moRelease);
        while GDone.Load(moAcquire) <> R do ;
      end;
      T.WaitFor();
      WriteLn('bad ', GBad)
    end.
    ''';
var
  Out_: string;
  EC: Int;
begin
  AssertTrue('compile+run: ' + Out_, CompileAndRunNative(Src, Out_, EC));
  AssertEquals(0, EC);
  AssertEquals('bad 0' + LineEnding, Out_);
end;

initialization
  RegisterTest(TE2ESyncAtomicsTests);
end.
