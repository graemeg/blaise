{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.rtlnames;

{ A program may use any name, whatever the RTL calls its own routines and
  variables (BUG-20261223-program-names-bind-rtl).

  A program's symbols have no prefix, and those of the RTL had none either and
  were bound weak: a program's `WriteDecimal` or `Locks` WAS the RTL's.  The
  programs here declare every name the RTL's sources use at unit level, and
  then make the RTL work, from a unit in which none of them is in scope. }

interface

uses
  classes, sysutils, strutils, contnrs, Generics.Collections, blaise.testing, uAST,
  uRtlNames, blaise.codegen.target, cp.test.rtlnames, cp.test.e2e.base;

type
  [Threaded]
  TE2ERtlNamesTests = class(TE2ETestCase)
  private
    { The names the RTL units linked on the e2e target declare at unit level,
      and those a program must keep off, each once in any case, without the
      ones a program cannot declare or this one needs. }
    function RtlNames(AClasses: Boolean): TStringList;
    { ASrc prints AExpected, compiled with AArgs. }
    procedure AssertPrints(const ASrc, AExpected: string;
      const AArgs: array of string);
    procedure AssertWorks(const ASrc: string; ADebug: Boolean);
    procedure AssertWorksWith(const ASrc: string;
      const AArgs: array of string);
  protected
    procedure SetUp; override;
  published
    { the two programs the defect was found with }
    procedure TestRun_ProgramRoutine_LeavesTheRtlsAlone;
    procedure TestRun_ProgramVariable_LeavesTheRtlsAlone;
    { a routine under every name }
    procedure TestRun_RoutinesUnderEveryRtlName;
    procedure TestRun_RoutinesUnderEveryRtlName_Debug;
    procedure TestRun_RoutinesUnderEveryRtlName_WholeProgram;
    { the same, each declared forward, its body in another case, and called
      through its address }
    procedure TestRun_ForwardRoutinesUnderEveryRtlName;
    { @ of a routine whose body is spelled in another case than its forward }
    procedure TestRun_ForwardAndBodyDifferInCase;
    { a variable under every name: none changes behind the program's back }
    procedure TestRun_VariablesUnderEveryRtlName;
    procedure TestRun_VariablesUnderEveryRtlName_Debug;
    { a class, with a virtual method and a static variable, under every name
      of a class of the RTL }
    procedure TestRun_ClassesUnderEveryRtlName;
    { private routines, variables, threadvars and classes of one name in two
      RTL units: each unit has its own }
    procedure TestRun_TwoRtlUnits_PrivatesOfOneName;
    { names that only spell a system library's once composed: a unit pthread
      with a routine join, a class pthread with a method join, a routine join
      nested in pthread, a unit pthread_mutex with an initialization }
    procedure TestRun_ComposedNames;
    { the same for the members of a program's classes }
    procedure TestRun_ComposedNames_Classes;
    { user units that are called as the RTL's are }
    procedure TestRun_UnitsNamedLikeTheRtl;
    { the labels the compiler makes itself }
    procedure TestRun_CompilerLabels;
    { overloads without parameters, whose symbols end in .5, beside seven
      of each numbered label: a closure, a string, a float, a for-in, an
      environment, a pending release... }
    procedure TestRun_OverloadsBesideNumberedLabels;
    { classes, units, routines and variables named like the compiler's labels
      or their parts were before those had dots }
    procedure TestRun_NamesLikeCompilerLabels;
    { own malloc, free and start-up routine in a program linked with libc }
    procedure TestRun_OwnMalloc_Dynamic;
    { an asm block means the program's or the unit's own routine }
    procedure TestRun_AsmCallsOwnRoutine;
    { an ordinary unit's `send` and the C function are two things, as are a
      program's }
    procedure TestRun_ProgramSend_SocketsStillSend;
    { BUG-20261224-hidden-slot-names: variables named like the compiler's
      hidden frame slots, companions of parameters and halves of interface
      variables; arm64 wrote the hidden slot and crashed or returned the
      wrong record }
    procedure TestRun_VariablesNamedLikeHiddenSlots;
    procedure TestRun_VariablesNamedLikeCompanions;
  end;

implementation

const
  { Prints, allocates, raises, holds weak references, runs threads, writes a
    file.  A unit, so that the program's names are not in its scope. }
  WorkSrc = '''
    unit RtlWork;
    interface
    procedure RunWork;
    implementation
    uses SysUtils, Classes, Sync.Atomics;
    type
      TNode = class
        [Weak] Up: TNode;
        Down: TNode;
        Name: string;
        destructor Destroy; override;
      end;
      TWorker = class(TThread)
      protected
        procedure Execute; override;
      end;
    var
      GFreed: Int;
      GSum: TAtomicInt64;
      GLock: TCriticalSection;
      GText: string;
    destructor TNode.Destroy;
    begin
      Inc(GFreed);
      inherited Destroy();
    end;
    procedure TWorker.Execute;
    var
      I: Int;
      S: string;
    begin
      for I := 1 to 200 do
      begin
        S := IntToStr(I) + ':' + S;
        if Length(S) > 100 then
          S := '';
        GSum.FetchAdd(I);
        GLock.Enter();
        GText := 'text' + IntToStr(I);
        GLock.Leave();
      end;
    end;
    procedure Nodes;
    var
      A: TNode;
      W: TNode;
    begin
      A := TNode.Create();
      A.Name := 'top';
      A.Down := TNode.Create();
      A.Down.Up := A;
      W := A.Down;
      WriteLn(W.Up.Name);
      A := nil;
      WriteLn(W.Up = nil);
    end;
    procedure Raises(N: Int);
    begin
      try
        if N = 0 then
          raise Exception.Create('raised ' + IntToStr(N));
        WriteLn(10 div (N - N));
      finally
        WriteLn('finally');
      end;
    end;
    procedure Files;
    var
      Path: string;
    begin
      Path := GetTempFileName('', 'rtlnames');
      WriteFile(Path, 'one' + #10 + 'two');
      WriteLn(Length(ReadFile(Path)), ' ', FileExists(Path));
      DeleteFile(Path);
      WriteLn(FileExists(Path));
    end;
    procedure RunWork;
    var
      Ts: array of TWorker;
      List: array of string;
      I: Int;
      D: Float64;
    begin
      WriteLn(12345);
      WriteLn(IntToStr(678) + '|' + IntToStr(-9));
      D := 2.5;
      WriteLn(D);
      WriteLn(Format('%d %s %.2f', [42, 'str', 3.14159]));
      WriteLn(UpperCase('abc') + Trim('  x ') + Copy('hello', 1, 3));
      WriteLn(StrToInt('77') + Pos('l', 'hello'));
      SetLength(List, 0);
      for I := 0 to 999 do
      begin
        SetLength(List, I + 1);
        List[I] := IntToStr(I) + 'x';
      end;
      WriteLn(List[999], Length(List));
      Nodes();
      WriteLn(GFreed);
      for I := 0 to 1 do
        try
          Raises(I);
        except
          on E: Exception do
            WriteLn(E.ClassName, ' ', E.Message);
        end;
      GLock := TCriticalSection.Create();
      SetLength(Ts, 4);
      for I := 0 to 3 do
      begin
        Ts[I] := TWorker.Create(True);
        Ts[I].FreeOnTerminate := False;
        Ts[I].Start();
      end;
      for I := 0 to 3 do
        Ts[I].WaitFor();
      WriteLn(GSum.Load(), ' ', GText);
      Files();
    end;
    end.
    ''';

  WorkOut = '''
    12345
    678|-9
    2.5
    42 str 3.14
    ABCxell
    79
    999x1000
    top
    True
    2
    finally
    Exception raised 0
    finally
    EDivByZero Division by zero
    80400 text200
    7 True
    False
    kept
    ''';

procedure TE2ERtlNamesTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test_e2e_rtlnames');
end;

function CannotDeclare(const AName: string): Boolean;
const
  Taken: array[0..9] of string = ('rtlwork', 'runwork', 'steal', 'writeln',
    'exit', 'keep', 'bad', 'nil', 'result', 'self');
var
  I: Int;
begin
  Result := False;
  for I := 0 to High(Taken) do
    if SameText(AName, Taken[I]) then
      Exit(True);
end;

function TE2ERtlNamesTests.RtlNames(AClasses: Boolean): TStringList;
var
  Units, Names: TStringList;
  Seen: TSet<string>;
  U: TUnit;
  Blocks: array[0..1] of TBlock;
  Target: TTargetDesc;
  M, I, J, K, B: Int;
  Name: string;
begin
  Target := E2ETargetDesc();
  Names := TStringList.Create();
  if not AClasses then
    AddReservedNames(Names);
  for M := 0 to 1 do
  begin
    Units := RtlUnitNames(Target, M = 1);
    for I := 0 to Units.Count - 1 do
    begin
      if not FileExists(ProjectRoot() + 'compiler/src/main/pascal/' +
         Units.Strings[I] + '.pas') then
        Continue;
      U := ParseUnitFor(ProjectRoot() + 'compiler/src/main/pascal/' +
        Units.Strings[I] + '.pas', Target);
      Blocks[0] := U.IntfBlock;
      Blocks[1] := U.ImplBlock;
      for B := 0 to 1 do
        if AClasses then
        begin
          for J := 0 to Blocks[B].TypeDecls.Count - 1 do
            if TTypeDecl(Blocks[B].TypeDecls.Items[J]).Def is TClassTypeDef then
              Names.Add(TTypeDecl(Blocks[B].TypeDecls.Items[J]).Name);
        end
        else
        begin
          for J := 0 to Blocks[B].ProcDecls.Count - 1 do
            if TMethodDecl(Blocks[B].ProcDecls.Items[J]).OwnerTypeName = '' then
              Names.Add(TMethodDecl(Blocks[B].ProcDecls.Items[J]).Name);
          for J := 0 to Blocks[B].Decls.Count - 1 do
            for K := 0 to TVarDecl(Blocks[B].Decls.Items[J]).Names.Count - 1 do
              Names.Add(TVarDecl(Blocks[B].Decls.Items[J]).Names.Strings[K]);
        end;
    end;
  end;
  Seen := TSet<string>.Create();
  Result := TStringList.Create();
  for Name in Names do
    if (Pos('.', Name) < 0) and not CannotDeclare(Name) and
       not Seen.Contains(LowerCase(Name)) then
    begin
      Seen.Include(LowerCase(Name));
      Result.Add(Name);
    end;
end;

procedure TE2ERtlNamesTests.AssertWorksWith(const ASrc: string;
  const AArgs: array of string);
var
  Output: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  WriteScratchUnit(WorkSrc);
  FCompilerArgs := nil;
  SetLength(FCompilerArgs, Length(AArgs));
  for Code := 0 to High(AArgs) do
    FCompilerArgs[Code] := AArgs[Code];
  CompileAndRunInScratch(ASrc, Output, Code);
  FCompilerArgs := nil;
  AssertEquals('output', WorkOut, Output);
  AssertEquals('exit code', 0, Code);
end;

procedure TE2ERtlNamesTests.AssertPrints(const ASrc, AExpected: string;
  const AArgs: array of string);
var
  Output: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  FCompilerArgs := nil;
  SetLength(FCompilerArgs, Length(AArgs));
  for Code := 0 to High(AArgs) do
    FCompilerArgs[Code] := AArgs[Code];
  CompileAndRunInScratch(ASrc, Output, Code);
  FCompilerArgs := nil;
  AssertEquals('output', AExpected, Output);
  AssertEquals('exit code', 0, Code);
end;

procedure TE2ERtlNamesTests.AssertWorks(const ASrc: string; ADebug: Boolean);
begin
  if ADebug then
    AssertWorksWith(ASrc, ['--debug'])
  else
    AssertWorksWith(ASrc, []);
end;

procedure TE2ERtlNamesTests.TestRun_ProgramRoutine_LeavesTheRtlsAlone;
begin
  AssertRunsOnAll('''
    program h;
    function WriteDecimal(N: Int64; Buf: PChar): Int;
    begin
      Result := 0;
    end;
    function StrLen(P: Pointer): Int;
    begin
      Result := 7;
    end;
    begin
      if WriteDecimal(1, nil) + StrLen(nil) = 7 then WriteLn('own');
      WriteLn(12345);
      WriteLn(IntToStr(678) + '|');
    end.
    ''', 'own' + #10 + '12345' + #10 + '678|' + #10, 0);
end;

procedure TE2ERtlNamesTests.TestRun_ProgramVariable_LeavesTheRtlsAlone;
begin
  AssertRTLRunsOnAll('''
    program collide;
    uses SysUtils, Sync.Atomics;
    var
      Locks: TAtomicInt64;
      S: string;
    begin
      Locks.Store(5);
      S := IntToStr(Locks.Load());
      WriteLn(S);
    end.
    ''', '5' + #10, 0);
end;

{ A routine under each name of ANames, none of which may be called but by the
  program. }
function RoutinesProgram(ANames: TStringList): string;
var
  B: TStringBuilder;
  I: Int;
begin
  B := TStringBuilder.Create();
  B.Append('program steal;' + #10 + 'uses RtlWork;' + #10 +
    'var Bad: Int64;' + #10);
  for I := 0 to ANames.Count - 1 do
    B.Append('procedure ' + ANames.Strings[I] + ';' + #10 +
      'begin Inc(Bad); end;' + #10);
  B.Append('begin' + #10 + '  RunWork();' + #10 +
    '  if Bad = 0 then WriteLn(''kept'') else WriteLn(Bad);' + #10);
  for I := 0 to ANames.Count - 1 do
    B.Append('  ' + ANames.Strings[I] + '();' + #10);
  B.Append('  if Bad <> ' + IntToStr(ANames.Count) +
    ' then WriteLn(''lost '', Bad);' + #10 + 'end.' + #10);
  Result := B.ToString();
end;

{ As RoutinesProgram, with forward declarations and calls by address. }
function ForwardsProgram(ANames: TStringList): string;
var
  B: TStringBuilder;
  I: Int;
begin
  B := TStringBuilder.Create();
  B.Append('program steal;' + #10 + 'uses RtlWork;' + #10 +
    'type TKeepProc = procedure;' + #10 +
    'var' + #10 + '  Bad: Int64;' + #10 + '  KeepCall: TKeepProc;' + #10);
  for I := 0 to ANames.Count - 1 do
    B.Append('procedure ' + ANames.Strings[I] + '; forward;' + #10);
  for I := 0 to ANames.Count - 1 do
    B.Append('procedure ' + UpperCase(ANames.Strings[I]) + ';' + #10 +
      'begin Inc(Bad); end;' + #10);
  B.Append('begin' + #10 + '  RunWork();' + #10 +
    '  if Bad = 0 then WriteLn(''kept'') else WriteLn(Bad);' + #10);
  for I := 0 to ANames.Count - 1 do
    B.Append('  KeepCall := @' + ANames.Strings[I] + ';' + #10 +
      '  KeepCall();' + #10 + '  ' + ANames.Strings[I] + '();' + #10);
  B.Append('  if Bad <> ' + IntToStr(2 * ANames.Count) +
    ' then WriteLn(''lost '', Bad);' + #10 + 'end.' + #10);
  Result := B.ToString();
end;

function VariablesProgram(ANames: TStringList): string;
var
  B: TStringBuilder;
  I: Int;
begin
  B := TStringBuilder.Create();
  B.Append('program steal;' + #10 + 'uses RtlWork;' + #10 +
    'const Keep = 81985529216486895;' + #10 + 'var' + #10 +
    '  Bad: Int64;' + #10);
  for I := 0 to ANames.Count - 1 do
    B.Append('  ' + ANames.Strings[I] + ': Int64 = Keep;' + #10);
  B.Append('begin' + #10 + '  RunWork();' + #10);
  for I := 0 to ANames.Count - 1 do
    B.Append('  if ' + ANames.Strings[I] + ' <> Keep then' + #10 +
      '  begin Inc(Bad); WriteLn(''' + ANames.Strings[I] + '''); end;' + #10);
  B.Append('  if Bad = 0 then WriteLn(''kept'');' + #10 + 'end.' + #10);
  Result := B.ToString();
end;

procedure TE2ERtlNamesTests.TestRun_RoutinesUnderEveryRtlName;
var
  Names: TStringList;
begin
  Names := RtlNames(False);
  AssertTrue('names found', Names.Count > 600);
  AssertWorks(RoutinesProgram(Names), False);
end;

procedure TE2ERtlNamesTests.TestRun_RoutinesUnderEveryRtlName_Debug;
begin
  AssertWorks(RoutinesProgram(RtlNames(False)), True);
end;

procedure TE2ERtlNamesTests.TestRun_RoutinesUnderEveryRtlName_WholeProgram;
begin
  AssertWorksWith(RoutinesProgram(RtlNames(False)), ['--no-incremental']);
end;

procedure TE2ERtlNamesTests.TestRun_ForwardRoutinesUnderEveryRtlName;
begin
  AssertWorks(ForwardsProgram(RtlNames(False)), False);
end;

procedure TE2ERtlNamesTests.TestRun_ForwardAndBodyDifferInCase;
begin
  AssertRunsOnAll('''
    program casev;
    type
      TF = function(N: Int): Int;
    function MEMCPY(N: Int): Int; forward;
    function Plain(N: Int): Int; forward;
    function Early(N: Int): Int;
    begin
      Result := memcpy(N) + plain(N);
    end;
    function MemCpy(N: Int): Int;
    begin
      Result := N + 1;
    end;
    function PLAIN(N: Int): Int;
    begin
      Result := N * 10;
    end;
    var
      F: TF;
    begin
      F := @memCPY;
      WriteLn(Early(2), ' ', F(3), ' ', mEmcpy(4));
      F := @Plain;
      WriteLn(F(3));
    end.
    ''', '23 4 5' + #10 + '30' + #10, 0);
end;

procedure TE2ERtlNamesTests.TestRun_VariablesUnderEveryRtlName;
begin
  AssertWorks(VariablesProgram(RtlNames(False)), False);
end;

procedure TE2ERtlNamesTests.TestRun_VariablesUnderEveryRtlName_Debug;
begin
  AssertWorks(VariablesProgram(RtlNames(False)), True);
end;

procedure TE2ERtlNamesTests.TestRun_ClassesUnderEveryRtlName;
var
  Names: TStringList;
  B: TStringBuilder;
  I: Int;
  N: string;
begin
  Names := RtlNames(True);
  AssertTrue('classes found', Names.Count >= 4);
  B := TStringBuilder.Create();
  B.Append('program steal;' + #10 + 'uses RtlWork;' + #10 + 'var Bad: Int64;' +
    #10 + 'type' + #10);
  for I := 0 to Names.Count - 1 do
    B.Append('  ' + Names.Strings[I] + ' = class' + #10 +
      '    static var Made: Int64;' + #10 + '    F: Int64;' + #10 +
      '    procedure Hit; virtual;' + #10 + '  end;' + #10);
  for I := 0 to Names.Count - 1 do
    B.Append('procedure ' + Names.Strings[I] + '.Hit;' + #10 +
      'begin Inc(Bad); Inc(Made); end;' + #10);
  B.Append('var' + #10);
  for I := 0 to Names.Count - 1 do
    B.Append('  V' + IntToStr(I) + ': ' + Names.Strings[I] + ';' + #10);
  B.Append('begin' + #10);
  for I := 0 to Names.Count - 1 do
    B.Append('  V' + IntToStr(I) + ' := ' + Names.Strings[I] + '.Create();' +
      #10);
  B.Append('  RunWork();' + #10 +
    '  if Bad = 0 then WriteLn(''kept'') else WriteLn(Bad);' + #10);
  for I := 0 to Names.Count - 1 do
  begin
    N := 'V' + IntToStr(I);
    B.Append('  ' + N + '.Hit(); if (Bad <> ' + IntToStr(I + 1) + ') or (' +
      Names.Strings[I] + '.Made <> 1) or (' + N + '.ClassName <> ''' +
      Names.Strings[I] + ''') then WriteLn(''lost ' + Names.Strings[I] +
      ''');' + #10);
  end;
  B.Append('end.' + #10);
  AssertWorks(B.ToString(), False);
end;

const
  { units of the RTL by name, which no link on this host has otherwise }
  OneRtlUnit = '''
    unit runtime.net.windows;
    interface
    function OneTotal(N: Int64): Int64;
    function OneName: string;
    implementation
    type
      THolder = class
        function Name: string; virtual;
      end;
    var
      Total: Int64;
    threadvar
      Calls: Int64;
    function THolder.Name: string;
    begin
      Result := 'one';
    end;
    function Helper(N: Int64): Int64;
    begin
      Inc(Calls);
      Total := Total + N;
      Result := Total * 10 + Calls;
    end;
    function OneTotal(N: Int64): Int64;
    begin
      Result := Helper(N);
    end;
    function OneName: string;
    begin
      Result := THolder.Create().Name();
    end;
    end.
    ''';
  TwoRtlUnit = '''
    unit runtime.start.windows;
    interface
    function TwoTotal(const S: string): string;
    function TwoName: string;
    implementation
    type
      THolder = class
        Pad: Int64;
        function Name: string; virtual;
      end;
    var
      Total: string;
    threadvar
      Calls: string;
    function THolder.Name: string;
    begin
      Result := 'two';
    end;
    procedure Helper(const S: string; var R: string);
    begin
      Calls := Calls + '.';
      Total := Total + S;
      R := Total + Calls;
    end;
    function TwoTotal(const S: string): string;
    begin
      Helper(S, Result);
    end;
    function TwoName: string;
    begin
      Result := THolder.Create().Name();
    end;
    end.
    ''';

procedure TE2ERtlNamesTests.TestRun_TwoRtlUnits_PrivatesOfOneName;
var
  Output: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  { the units here come before the shipped ones of their names }
  SetLength(FCompilerArgs, 2);
  FCompilerArgs[0] := '--rtl-src';
  FCompilerArgs[1] := FRTLUnitPath;
  FRTLUnitPath := FScratch;
  CompileAndRunWithUnits(OneRtlUnit, TwoRtlUnit, '''
    program p;
    uses runtime.net.windows, runtime.start.windows;
    var
      Total: Int64;
      Calls: Int64;
    begin
      WriteLn(OneTotal(2), ' ', TwoTotal('a'), ' ', OneTotal(3), ' ', TwoTotal('b'));
      WriteLn(OneName(), ' ', TwoName(), ' ', Total, Calls);
    end.
    ''', Output, Code);
  AssertEquals('output', '21 a. 52 ab..' + #10 + 'one two 00' + #10, Output);
  AssertEquals('exit code', 0, Code);
end;

procedure TE2ERtlNamesTests.TestRun_ProgramSend_SocketsStillSend;
begin
  AssertRTLRunsOnAll('''
    program p;
    uses SysUtils, Net.Sockets, Net.Tcp;
    var
      close: Int64;
      Hits: Int;
    procedure socket;
    begin
      Inc(Hits);
    end;
    procedure bind;
    begin
      Inc(Hits);
    end;
    procedure listen;
    begin
      Inc(Hits);
    end;
    var
      L: TTcpServer;
    begin
      L := TTcpServer.Create(0);
      WriteLn(L.Start(), ' ', L.ListenFd > 0);
      L.Stop();
      WriteLn(Hits, close);
      socket(); bind(); listen();
      WriteLn(Hits);
    end.
    ''', 'True True' + #10 + '00' + #10 + '3' + #10, 0);
end;

procedure TE2ERtlNamesTests.TestRun_ComposedNames;
begin
  WriteScratchUnit('''
    unit pthread;
    interface
    var
      cond_wait: Int64;
    procedure join;
    procedure mutex_lock;
    function Hits: Int64;
    implementation
    var
      Count: Int64;
    procedure join;
    begin
      Inc(Count);
      cond_wait := Count;
    end;
    procedure mutex_lock;
    begin
      Inc(Count, 10);
    end;
    function Hits: Int64;
    begin
      Result := Count;
    end;
    end.
    ''');
  WriteScratchUnit('''
    unit pthread_mutex;
    interface
    var
      Started: Int64;
    procedure trylock;
    implementation
    procedure trylock;
    begin
      Inc(Started, 100);
    end;
    initialization
      Started := Started + 5;
    end.
    ''');
  WriteScratchUnit('''
    unit composed;
    interface
    type
      pthread_mutex<T> = class
        N: T;
        procedure lock;
      end;
    function Hits: Int64;
    implementation
    type
      epoll = class
        static var ctl: Int64;
        procedure wait; virtual;
      end;
      IWait = interface
        procedure detach;
      end;
      pthread = class(TObject, IWait)
        N: Int64;
        function join: Int64;
        procedure detach;
        property Sum: Int64 read join;
      end;
    procedure epoll.wait;
    begin
      Inc(ctl);
    end;
    function pthread.join: Int64;
    begin
      Inc(N);
      Result := N;
    end;
    procedure pthread.detach;
    begin
      Inc(N, 10);
    end;
    procedure pthread_mutex<T>.lock;
    begin
      Inc(N);
    end;
    function Hits: Int64;
    var
      E: epoll;
      P: pthread;
      I: IWait;
      M: pthread_mutex<Int64>;
    begin
      E := epoll.Create();
      E.wait();
      P := pthread.Create();
      Result := P.join() + P.Sum;
      I := P;
      I.detach();
      M := pthread_mutex<Int64>.Create();
      M.lock();
      Result := Result * 10000 + epoll.ctl * 1000 + P.N * 10 + M.N;
    end;
    end.
    ''');
  AssertWorks('''
    program p;
    uses RtlWork, pthread, pthread_mutex, composed;
    var
      N: Int64;
    procedure pthread_cond;
      procedure broadcast;
      begin
        Inc(N);
      end;
      procedure init;
      begin
        broadcast();
        Inc(N, 10);
      end;
    begin
      init();
      broadcast();
    end;
    type
      pthread_attr = class
        procedure init;
        procedure setstacksize;
      end;
    procedure pthread_attr.init;
    begin
      Inc(N, 100);
    end;
    procedure pthread_attr.setstacksize;
    begin
      Inc(N, 1000);
    end;
    var
      A: pthread_attr;
      F: procedure;
    begin
      RunWork();
      if (N <> 0) or (pthread.Hits() <> 0) or (Started <> 5) then
        WriteLn('called');
      pthread.join();
      pthread.mutex_lock();
      F := @pthread.mutex_lock;
      F();
      trylock();
      pthread_cond();
      A := pthread_attr.Create();
      A.init();
      A.setstacksize();
      if (N <> 1112) or (pthread.Hits() <> 21) or (pthread.cond_wait <> 1) or
         (Started <> 105) or (composed.Hits() <> 31121) then
        WriteLn('lost ', N, ' ', pthread.Hits(), ' ', pthread.cond_wait, ' ',
          Started, ' ', composed.Hits());
      WriteLn('kept');
    end.
    ''', False);
end;

procedure TE2ERtlNamesTests.TestRun_ComposedNames_Classes;
begin
  AssertPrints('program p;' + #10 + ComposedClassesSrc + #10 +
    'begin UseClasses(); end.', '18 1018' + #10 +
    '395' + #10 +
    '118c' + #10 +
    '638' + #10 +
    'attr gone' + #10 +
    '11' + #10 +
    'relative' + #10 +
    'watch' + #10 +
    'generic' + #10 +
    '28' + #10, []);
end;

procedure TE2ERtlNamesTests.TestRun_NamesLikeCompilerLabels;
const
  UnitSrc = '''
    interface
    type
      TC = class
        F: Int;
        constructor Create;
        destructor Destroy; override;
        procedure V; virtual;
        function G: Int;
        property P: Int read G;
      end;
    var
      Count: Int;
    procedure init;
    procedure fini;
    procedure final;
    procedure release;
    implementation
    var
      S: string;
    constructor TC.Create;
    begin
      F := 1;
    end;
    destructor TC.Destroy;
    begin
      Inc(Count, 100);
      inherited Destroy();
    end;
    procedure TC.V;
    begin
      Inc(F);
    end;
    function TC.G: Int;
    begin
      Result := F * 10;
    end;
    procedure init;
    begin
      Inc(Count);
    end;
    procedure fini;
    begin
      Inc(Count);
    end;
    procedure final;
    begin
      Inc(Count);
    end;
    procedure release;
    begin
      Inc(Count);
    end;
    initialization
      Count := 5;
      S := '';
    ''';
begin
  WriteScratchUnit('unit methods;' + #10 + UnitSrc + #10 + '  S := S + ''x'';' +
    #10 + 'finalization WriteLn(''methods '', Count, S); end.');
  WriteScratchUnit('unit itab;' + #10 + UnitSrc + #10 + '  S := S + ''y'';' +
    #10 + 'finalization WriteLn(''itab '', Count, S); end.');
  AssertPrints('''
    program p;
    uses methods, itab;
    type
      IMine = interface
        procedure Hit;
      end;
      attrs_t = class(TObject, IMine)
        F: Int;
        static var S: string;
        constructor Create;
        destructor Destroy; override;
        procedure Hit; virtual;
        function G: Int;
        property P: Int read G;
      end;
      methods_x = class(attrs_t)
        procedure Hit; override;
      end;
      itab_t = class(attrs_t) end;
      vtable_x = class(attrs_t) end;
      typeinfo_x = class(attrs_t) end;
      xx = class(attrs_t) N: string; end;
      __cn_xx = class(attrs_t) end;
      __cn__cn_xx_h = class(attrs_t) end;
      _FieldCleanup_xx = class(attrs_t) N: string; end;
      { two classes and interfaces whose names compose alike }
      A_B = class(TObject, IMine)
        procedure Hit;
      end;
      B_C = interface
        procedure Hat;
      end;
      A = class(TObject, B_C)
        procedure Hat;
      end;
      TB<T> = class
        static var V: string;
      end;
    constructor attrs_t.Create;
    begin
      F := 3;
    end;
    destructor attrs_t.Destroy;
    begin
      S := S + 'd';
      inherited Destroy();
    end;
    procedure attrs_t.Hit;
    begin
      Inc(F);
    end;
    function attrs_t.G: Int;
    begin
      Result := F;
    end;
    procedure methods_x.Hit;
    begin
      inherited Hit();
      Inc(F, 10);
    end;
    procedure A_B.Hit;
    begin
      WriteLn('A_B');
    end;
    procedure A.Hat;
    begin
      WriteLn('A');
    end;
    var
      Count: Int;
      I: IMine;
      H: B_C;
      D: Float64;
      I_obj, I_itab, _ts_X, _tv_X: Int;
    threadvar
      X: string;
    function g_Count: Int;
    begin
      Result := 1;
    end;
    function _g_Count: Int;
    begin
      Result := 1;
    end;
    function _s0: Int;
    begin
      Result := 1;
    end;
    function _d0: Int;
    begin
      Result := 1;
    end;
    function __s0: Int;
    begin
      Result := 1;
    end;
    function __s1: Int;
    begin
      Result := 1;
    end;
    function __d0: Int;
    begin
      Result := 1;
    end;
    function p_init: Int;
    begin
      Result := 1;
    end;
    function p_final: Int;
    begin
      Result := 1;
    end;
    function p_fini: Int;
    begin
      Result := 1;
    end;
    function _tvn_X: Int;
    begin
      Result := 1;
    end;
    function _tvf_X: Int;
    begin
      Result := 1;
    end;
    function __pv_Clash: Int;
    begin
      Result := 1;
    end;
    function gsv_TB_Int32_V: Int;
    begin
      Result := 1;
    end;
    function itab_A_B_C: Int;
    begin
      Result := 1;
    end;
    function typeinfo_xx: Int;
    begin
      Result := 1;
    end;
    function vtable_xx: Int;
    begin
      Result := 1;
    end;
    function impllist_xx: Int;
    begin
      Result := 1;
    end;
    function __sig_xx: Int;
    begin
      Result := 1;
    end;
    procedure One(P: attrs_t);
    begin
      P.Hit();
      WriteLn(P.ClassName, ' ', P.P);
    end;
    begin
      One(attrs_t.Create());
      One(methods_x.Create());
      One(itab_t.Create());
      One(vtable_x.Create());
      One(typeinfo_x.Create());
      One(xx.Create());
      One(__cn_xx.Create());
      One(__cn__cn_xx_h.Create());
      One(_FieldCleanup_xx.Create());
      Count := 5;
      I := A_B.Create();
      I.Hit();
      H := A.Create();
      H.Hat();
      I_obj := 1;
      I_itab := 2;
      _ts_X := 3;
      _tv_X := 4;
      I.Hit();
      D := 2.5;
      X := 'th';
      X := X + 'x';
      TB<Int>.V := X + X;
      WriteLn(Count, I_obj, I_itab, _ts_X, _tv_X, D * 3.0, X, TB<Int>.V);
      WriteLn(g_Count() + _g_Count() +
        _s0() +
        _d0() +
        __s0() +
        __s1() +
        __d0() +
        p_init() +
        p_final() +
        p_fini() +
        _tvn_X() +
        _tvf_X() +
        __pv_Clash() +
        gsv_TB_Int32_V() +
        itab_A_B_C() +
        typeinfo_xx() +
        vtable_xx() +
        impllist_xx() +
        __sig_xx());
      methods.init();
      methods.fini();
      methods.final();
      methods.release();
      itab.init();
      WriteLn(methods.TC.Create().P, itab.TC.Create().P, attrs_t.S);
    end.
    ''', 'attrs_t 4' + #10 +
    'methods_x 14' + #10 +
    'itab_t 4' + #10 +
    'vtable_x 4' + #10 +
    'typeinfo_x 4' + #10 +
    'xx 4' + #10 +
    '__cn_xx 4' + #10 +
    '__cn__cn_xx_h 4' + #10 +
    '_FieldCleanup_xx 4' + #10 +
    'A_B' + #10 +
    'A' + #10 +
    'A_B' + #10 +
    '512347.5thxthxthx' + #10 +
    '19' + #10 +
    '1010ddddddddd' + #10 +
    'itab 106y' + #10 +
    'methods 109x' + #10, []);
end;

procedure TE2ERtlNamesTests.TestRun_OwnMalloc_Dynamic;
const
  Src = '''
    program p;
    uses SysUtils;
    var
      N: Int;
      optarg: Int64;
    function malloc(X: Int64): Pointer;
    begin
      Inc(N);
      Result := nil;
    end;
    procedure free(P: Pointer);
    begin
      Inc(N);
    end;
    function calloc(X, Y: Int64): Pointer;
    begin
      Inc(N);
      Result := nil;
    end;
    function __libc_start_main: Int;
    begin
      Result := 6;
    end;
    function getauxval(X: Int64): Int64;
    begin
      Inc(N);
      Result := 0;
    end;
    begin
      optarg := 5;
      WriteLn(FileExists(ParamStr(0)), N);
      getauxval(1);
      free(calloc(1, 1));
      WriteLn(N + 1, ' ', malloc(1) = nil, ' ', optarg, ' ', __libc_start_main());
    end.
    ''';
  Expected = 'True0' + #10 + '4 True 5 6' + #10;
begin
  AssertPrints(Src, Expected, ['--dynamic']);
  AssertPrints(Src, Expected, ['--dynamic', '--linker', 'external']);
end;

procedure TE2ERtlNamesTests.TestRun_UnitsNamedLikeTheRtl;
const
  UnitSrc = '''
    interface
    function write(N: Int): Int;
    function Sleep(N: Int): Int;
    implementation
    var
      open: Int;
    function write(N: Int): Int;
    begin
      Inc(open);
      Result := N + open;
    end;
    function Sleep(N: Int): Int;
    begin
      Result := write(N) * 2;
    end;
    end.
    ''';
begin
  WriteScratchUnit('unit blaise_utils;' + #10 + UnitSrc);
  WriteScratchUnit('unit runtime.helper;' + #10 + UnitSrc);
  WriteScratchUnit('unit rtl.mine;' + #10 + UnitSrc);
  AssertWorks('''
    program p;
    uses RtlWork, blaise_utils, runtime.helper, rtl.mine;
    begin
      RunWork();
      if blaise_utils.write(1) + blaise_utils.Sleep(2) +
         runtime.helper.write(3) + rtl.mine.Sleep(4) = 24 then
        WriteLn('kept');
    end.
    ''', False);
end;

procedure TE2ERtlNamesTests.TestRun_CompilerLabels;
const
  Labels: array[0..11] of string = ('typeinfo_TObject', 'vtable_TObject',
    '_FieldCleanup_TObject', '__cn_TObject', '_exc_frame_0', '_jset_scratch_0',
    '_pendrel_0', 'typeinfo_TMine', 'vtable_TMine', '__cn_TMine',
    '_FieldCleanup_TMine', 'itab_TMine_IMine');
  Classes_ = '''
    type
      IMine = interface
        procedure Hit;
      end;
      TMine = class(TObject, IMine)
        S: string;
        procedure Hit;
      end;
    procedure TMine.Hit;
    begin
      if S <> 'text' then WriteLn('S');
    end;
    function Make: TMine;
    begin
      Result := TMine.Create();
      Result.S := 'text';
    end;
    procedure Work;
    var
      I: IMine;
    begin
      I := Make();
      I.Hit();
      Make().Hit();
      try
        Make().Hit();
        raise TMine.Create();
      except
        on E: TMine do
          if E.ClassName <> 'TMine' then WriteLn('class');
      end;
    end;
    ''';
var
  V, R: TStringBuilder;
  I: Int;
begin
  V := TStringBuilder.Create();
  R := TStringBuilder.Create();
  V.Append('program p;' + #10 + 'uses RtlWork;' + #10 + Classes_ + #10 +
    'var' + #10);
  R.Append('program p;' + #10 + 'uses RtlWork;' + #10 + 'var N: Int64;' + #10 +
    Classes_ + #10);
  for I := 0 to High(Labels) do
  begin
    V.Append('  ' + Labels[I] + ': Int64 = 77;' + #10);
    R.Append('procedure ' + Labels[I] + '; begin Inc(N); end;' + #10);
  end;
  V.Append('begin' + #10 + '  RunWork();' + #10 + '  Work();' + #10 +
    '  Make().Hit();' + #10 + '  try Make().Hit(); finally Work(); end;' + #10);
  R.Append('begin' + #10 + '  RunWork();' + #10 + '  Work();' + #10);
  for I := 0 to High(Labels) do
  begin
    V.Append('  if ' + Labels[I] + ' <> 77 then WriteLn(''' + Labels[I] +
      ''');' + #10);
    R.Append('  ' + Labels[I] + '();' + #10);
  end;
  V.Append('  WriteLn(''kept'');' + #10 + 'end.' + #10);
  R.Append('  if N = 12 then WriteLn(''kept'') else WriteLn(N);' + #10 +
    'end.' + #10);
  AssertWorks(V.ToString(), False);
  AssertWorks(R.ToString(), False);
  { locals, which share the frame with the compiler's slots }
  AssertWorks('''
    program p;
    uses RtlWork;
    '''  + #10 + Classes_ + #10 + '''
    procedure Locals;
    var
      _pendrel_0, _pendrel_1, _exc_frame_0, _jset_scratch_0: Int64;
    begin
      _pendrel_0 := 1;
      _pendrel_1 := 2;
      _exc_frame_0 := 3;
      _jset_scratch_0 := 4;
      Make().Hit();
      try
        Make().Hit();
      finally
        Work();
      end;
      if _pendrel_0 * 1000 + _pendrel_1 * 100 + _exc_frame_0 * 10 +
         _jset_scratch_0 = 1234 then
        WriteLn('kept');
    end;
    begin
      RunWork();
      Locals();
    end.
    ''', False);
end;

procedure TE2ERtlNamesTests.TestRun_OverloadsBesideNumberedLabels;
const
  Names: array[0..17] of string = ('__closure', '__anonv', '__s', '__d',
    '_exc_frame', '__forin', '__env', '_pendrel', '__idx', '__excv',
    '__ficoll', '_for_end', '__fret', '__jret', '__dret', '_promo_save',
    '_jset_scratch', '_sacall');
var
  P: TStringBuilder;
  I: Int;
  K: string;
begin
  P := TStringBuilder.Create();
  P.Append('''
    program p;
    type
      TF = reference to function(): Int;
      TR = record S: string; N: Int; end;
      TA = array[0..7] of Int;
    const
      C: array[0..1] of Int = (1, 2);
    var
      N: Int;
    ''' + #10);
  for I := 0 to High(Names) do
    P.Append('procedure ' + Names[I] + '(); overload; begin Inc(N); end;' +
      #10 + 'procedure ' + Names[I] + '(A: Int); overload; begin Inc(N, A); end;' +
      #10);
  P.Append('''
    procedure __DynElems_0(); begin Inc(N); end;
    function G(): TA;
    var
      I: Int;
    begin
      for I := 0 to 7 do
        Result[I] := I;
    end;
    function Cap(K: Int): TF;
    begin
      Result := function(): Int begin Result := K; end;
    end;
    var
      F: array[0..6] of TF;
      I, J: Int;
      X: Float64;
      S: string;
      A: array of TR;
      _sacall_0: Int;
      T: TA;
    begin
    ''' + #10);
  for I := 0 to 6 do
  begin
    K := IntToStr(I);
    P.Append('  F[' + K + '] := function(): Int begin Result := ' + K +
      '; end;' + #10 + '  S := S + ''lit' + K + ''';' + #10 +
      '  X := X + ' + K + '.25;' + #10 +
      '  try if Length(S) < 0 then raise TObject.Create(); except end;' +
      #10 + '  for J in C do Inc(I, 0);' + #10 +
      '  Write(F[' + K + '](), Cap(' + K + ')());' + #10);
  end;
  P.Append('''
      WriteLn();
      WriteLn(S, ' ', X:0:2);
      SetLength(A, 3);
      A[1].S := 'x';
      SetLength(A, 5);
      _sacall_0 := 5;
      T := G();
      WriteLn(A[1].S, Length(A), ' ', T[7] + G()[3], ' ', _sacall_0);
    ''' + #10);
  for I := 0 to High(Names) do
    P.Append('  ' + Names[I] + '();' + #10 + '  ' + Names[I] + '(2);' + #10);
  P.Append('''
      __DynElems_0();
      WriteLn(N);
    end.
    ''');
  AssertPrints(P.ToString(), '00112233445566' + #10 +
    'lit0lit1lit2lit3lit4lit5lit6 22.75' + #10 + 'x5 10 5' + #10 + '55' + #10,
    []);
end;

{ The body of an assembler routine that passes its parameter on to AName. }
function AsmCall(const AName: string): string;
begin
  if E2ETargetDesc().CPU = cpuArm64 then
    Result := 'asm' + #10 + '    stp x29, x30, [sp, #-16]!' + #10 +
      '    bl _' + AName + #10 + '    ldp x29, x30, [sp], #16' + #10 +
      '    ret' + #10 + 'end;' + #10
  else
    Result := 'asm' + #10 + '    subq $8, %rsp' + #10 + '    call ' + AName +
      #10 + '    addq $8, %rsp' + #10 + '    ret' + #10 + 'end;' + #10;
end;

procedure TE2ERtlNamesTests.TestRun_AsmCallsOwnRoutine;
begin
  WriteScratchUnit('unit epoll;' + #10 + 'interface' + #10 +
    'function wait(N: Int64): Int64;' + #10 +
    'function Go(N: Int64): Int64;' + #10 + 'implementation' + #10 +
    'function wait(N: Int64): Int64;' + #10 +
    'begin if N > 1000 then WriteLn(N); Result := N + 2; end;' + #10 +
    'function Go(N: Int64): Int64; assembler; nostackframe;' + #10 +
    AsmCall('epoll.0.wait') + 'end.' + #10);
  AssertWorks('program p;' + #10 + 'uses RtlWork, epoll;' + #10 +
    'function Go1(N: Int64): Int64; assembler; nostackframe;' + #10 +
    AsmCall('send') +
    'function send(N: Int64): Int64;' + #10 +
    'begin if N > 1000 then WriteLn(N); Result := N + 1; end;' + #10 +
    'begin' + #10 + '  RunWork();' + #10 +
    '  if (Go1(5) = 6) and (epoll.Go(5) = 7) then WriteLn(''kept'');' + #10 +
    'end.' + #10, False);
end;

procedure TE2ERtlNamesTests.TestRun_VariablesNamedLikeHiddenSlots;
const
  Src = '''
    program P;
    type TR = record A, B, C: Int64; end;
    function G(): TR; begin Result.A := 1; Result.B := 2; Result.C := 3 end;
    function F(): TR;
    var __sret, __rtmp_0, __rtmp_1, __fret_0, __strtrans_0, __promo_save: Int64;
    begin
      __sret := 11; __rtmp_0 := 12; __rtmp_1 := 13; __fret_0 := 14; __strtrans_0 := 15; __promo_save := 16;
      Result := G();
      WriteLn(G().B + G().C, ' ', 'a' + IntToStr(3) + 'b');
      Result.A := __sret + __rtmp_0 + __rtmp_1 + __fret_0 + __strtrans_0 + __promo_save;
    end;
    var R: TR;
    begin R := F(); WriteLn(R.A, ' ', R.B, ' ', R.C) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '5 a3b' + #10 + '81 2 3' + #10, 0);
end;

procedure TE2ERtlNamesTests.TestRun_VariablesNamedLikeCompanions;
const
  Src = '''
    program P;
    type
      IFoo = interface procedure Say(); end;
      TFoo = class(IFoo) procedure Say(); begin WriteLn('foo') end; end;
      TR = record A, B, C: Int64; end;
    var
      G: IFoo; G_obj, G_itab: Int;
    function Sum(A: array of Int; R: TR): Int;
    var A_high, R_data, __pptr_R, __for_end_0, _for_end_0, _inl_s0, _promo_save_0: Int; I: Int; L: IFoo; L_itab, L_obj: Int;
      procedure Nest(); var _cap_I, _cap_Result: Int; begin _cap_I := 5; _cap_Result := 6; Result := Result + I + _cap_I + _cap_Result end;
    begin
      A_high := 100; R_data := 200; __pptr_R := 300; __for_end_0 := 0; _for_end_0 := 0; _inl_s0 := 400; _promo_save_0 := 500;
      L := TFoo.Create(); L_itab := 1; L_obj := 2; L.Say();
      Result := 0;
      for I := 0 to High(A) do Result := Result + A[I];
      I := 7; Nest();
      Result := Result + R.A + R.B + R.C + A_high + R_data + __pptr_R + __for_end_0 + _for_end_0 + _inl_s0 + _promo_save_0 + L_itab + L_obj;
    end;
    var R: TR;
    begin
      G := TFoo.Create(); G_obj := 11; G_itab := 12; G.Say(); WriteLn(G_obj + G_itab);
      R.A := 1; R.B := 2; R.C := 3; WriteLn(Sum([1, 2, 3], R));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'foo' + #10 + '23' + #10 + 'foo' + #10 + '1533' + #10, 0);
end;

initialization
  RegisterTest(TE2ERtlNamesTests);

end.
