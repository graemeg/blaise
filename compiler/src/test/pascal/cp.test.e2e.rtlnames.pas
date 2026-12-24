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
    { an ordinary unit's `send` and the C function are two things, as are a
      program's }
    procedure TestRun_ProgramSend_SocketsStillSend;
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
  OneRtlUnit = '''
    unit rtl.testone;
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
    unit rtl.testtwo;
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
  AssertTrue('compiles', CompileAndRunWithUnits(OneRtlUnit, TwoRtlUnit, '''
    program p;
    uses rtl.testone, rtl.testtwo;
    var
      Total: Int64;
      Calls: Int64;
    begin
      WriteLn(OneTotal(2), ' ', TwoTotal('a'), ' ', OneTotal(3), ' ', TwoTotal('b'));
      WriteLn(OneName(), ' ', TwoName(), ' ', Total, Calls);
    end.
    ''', Output, Code));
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

initialization
  RegisterTest(TE2ERtlNamesTests);

end.
