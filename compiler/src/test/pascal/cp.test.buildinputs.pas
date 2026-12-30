{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.buildinputs;

{ --emit-deps: the list of what a compilation read, looked for and wrote. }

interface

uses
  Classes, SysUtils, process, blaise.testing, cp.test.e2e.base, uBuildInputs,
  uToolchain, blaise.codegen.target;

type
  TBuildInputsTests = class(TTestCase)
  private
    function FreshDir(const AName: string): string;
  protected
    procedure TearDown; override;
  published
    procedure TestHashBytes_IsFnv1a64;
    procedure TestNothingRecordedUnlessStarted;
    procedure TestInput_ReadTwiceAlike_IsListedOnce;
    procedure TestInput_ReadTwiceDifferently_MatchesNoContent;
    procedure TestInput_AlsoWritten_IsAnOutputOnly;
    procedure TestUnitDir_OnlyUnitNamesCount;
    procedure TestUnitDir_WrittenTo_IsReadAtTheEnd;
    procedure TestUnitDir_Missing_IsAbsent;
    { a variable the compiler reads but does not list would be a change that
      no build tool sees }
    procedure TestEnvironment_ListsWhatTheCompilerReads;
  end;

  TEmitDepsTests = class(TE2ETestCase)
  private
    FDir, FList: string;
    procedure WriteProject;
    function BlaisePath(): string;
    function Build(const AArgs: array of string; out AOut: string): Int;
    { The hash of AKind's entry for APath, '' when it has none. }
    function HashFor(const AKind, APath: string): string;
    procedure AssertInput(const APath: string);
  protected
    procedure SetUp; override;
  published
    procedure TestLinkedProgram_ListsEveryKind;
    procedure TestCachedUnits_AreStillListed;
    procedure TestCachedUnitWithoutSource_ListsItsObject;
    procedure TestNoLink_ListsNoExecutable;
    procedure TestUnit_ListsItsObject;
    procedure TestFailedBuild_LeavesNoList;
    procedure TestExternalLinker_WritesNoList;
    procedure TestLibrary_ListsWhereItLooked;
  end;

implementation

{ TBuildInputsTests }

procedure TBuildInputsTests.TearDown;
begin
  StopBuildInputs();
  inherited TearDown();
end;

function TBuildInputsTests.FreshDir(const AName: string): string;
var
  Names: TStringList;
  I: Int;
begin
  Result := ExpandFileName('compiler/target/buildinputs_scratch/' + AName);
  ForceDirectories(Result);
  Names := TStringList.Create();
  Names.Text := ListDir(Result);
  for I := 0 to Names.Count - 1 do
    DeleteFile(Result + '/' + Names.Strings[I]);
end;

procedure TBuildInputsTests.TestHashBytes_IsFnv1a64;
begin
  { the published test values: a build tool computes the same }
  AssertEquals('cbf29ce484222325', HashBytes(''));
  AssertEquals('af63dc4c8601ec8c', HashBytes('a'));
  AssertEquals('85944171f73967e8', HashBytes('foobar'));
end;

procedure TBuildInputsTests.TestNothingRecordedUnlessStarted;
begin
  RecordInput('/x/before.pas', 'a');
  StartBuildInputs();
  AssertEquals(-1, Pos('before.pas', BuildInputsText()));
  StopBuildInputs();
  RecordInput('/x/after.pas', 'a');
  AssertEquals(-1, Pos('after.pas', BuildInputsText()));
end;

procedure TBuildInputsTests.TestInput_ReadTwiceAlike_IsListedOnce;
var
  Entry, Text: string;
begin
  StartBuildInputs();
  RecordInput('/x/u.pas', 'a');
  RecordInput('/x/y/../u.pas', 'a');
  Entry := 'in'#9'af63dc4c8601ec8c'#9 + ExpandFileName('/x/u.pas') + LineEnding;
  Text := BuildInputsText();
  AssertEquals(0, Pos(Entry, Text));
  AssertEquals('once', -1, Pos('u.pas', Copy(Text, Length(Entry), Length(Text))));
end;

procedure TBuildInputsTests.TestInput_ReadTwiceDifferently_MatchesNoContent;
begin
  StartBuildInputs();
  RecordInput('/x/u.pas', 'a');
  RecordInput('/x/u.pas', 'b');
  AssertEquals(0, Pos('in'#9'changed'#9, BuildInputsText()));
end;

procedure TBuildInputsTests.TestInput_AlsoWritten_IsAnOutputOnly;
var
  Text: string;
begin
  StartBuildInputs();
  RecordInput('/x/u.o', 'an outdated object');
  RecordOutput('/x/u.o');
  Text := BuildInputsText();
  AssertEquals(-1, Pos('in'#9, Text));
  AssertTrue(Pos('out'#9'-'#9 + ExpandFileName('/x/u.o'), Text) >= 0);
end;

procedure TBuildInputsTests.TestUnitDir_OnlyUnitNamesCount;
var
  Dir, Before: string;
begin
  Dir := FreshDir('names');
  WriteFile(Dir + '/a.pas', '');
  WriteFile(Dir + '/b.O', '');
  Before := HashOfUnitNames(Dir);
  WriteFile(Dir + '/TestRunner', '');
  WriteFile(Dir + '/notes.txt', '');
  WriteFile(Dir + '/a.pas', 'content is no matter');
  AssertEquals(Before, HashOfUnitNames(Dir));
  WriteFile(Dir + '/c.pas', '');
  AssertFalse('a new unit', HashOfUnitNames(Dir) = Before);
end;

procedure TBuildInputsTests.TestUnitDir_WrittenTo_IsReadAtTheEnd;
var
  Read, Written: string;
begin
  Read := FreshDir('read');
  Written := FreshDir('written');
  StartBuildInputs();
  RecordUnitDir(Read, False);
  RecordUnitDir(Written, True);
  RecordUnitDir(Written, False);
  WriteFile(Read + '/u.o', '');
  WriteFile(Written + '/u.o', '');
  AssertTrue('as it was when searched',
    Pos('dir'#9'0000000000000000'#9 + Read, BuildInputsText()) >= 0);
  AssertTrue('as this build left it',
    Pos('dir'#9 + HashOfUnitNames(Written) + #9 + Written, BuildInputsText()) >= 0);
  AssertFalse('u.o counts', HashOfUnitNames(Written) = '0000000000000000');
end;

procedure TBuildInputsTests.TestUnitDir_Missing_IsAbsent;
begin
  AssertEquals(AbsentHash, HashOfUnitNames('/no/such/directory'));
end;

procedure TBuildInputsTests.TestEnvironment_ListsWhatTheCompilerReads;
const
  { Where caches and external tools are, logging and the unwind of a path:
    none changes what is built without the change showing elsewhere. }
  NotListed: array[0..6] of string = ('BLAISE_PROMO_LOG', 'BLAISE_INLINE_LOG',
    'BLAISE_RTL_CACHE', 'XDG_CACHE_HOME', 'PATH', 'BLAISE_TOOLCHAIN_PREFIX', '');
  Call = 'GetEnvironmentVariable(''';
var
  Dir, Text, Name: string;
  Names, Known: TStringList;
  I, P: Int;
begin
  Known := TStringList.Create();
  for I := Low(BuildEnvironment) to High(BuildEnvironment) do
    Known.Add(BuildEnvironment[I]);
  for I := Low(NotListed) to High(NotListed) do
    Known.Add(NotListed[I]);
  Dir := 'compiler/src/main/pascal';
  Names := TStringList.Create();
  Names.Text := ListDir(Dir);
  AssertTrue('sources found', Names.Count > 50);
  for I := 0 to Names.Count - 1 do
  begin
    { the units of the RTL run in programs }
    if (ExtractFileExt(Names.Strings[I]) <> '.pas') or
       (Pos('runtime.', Names.Strings[I]) = 0) or (Pos('rtl.', Names.Strings[I]) = 0) then
      Continue;
    Text := ReadFile(Dir + '/' + Names.Strings[I]);
    P := Pos(Call, Text);
    while P >= 0 do
    begin
      Text := Copy(Text, P + Length(Call), Length(Text));
      Name := Copy(Text, 0, Pos('''', Text));
      AssertTrue(Names.Strings[I] + ' reads ' + Name, Known.IndexOf(Name) >= 0);
      P := Pos(Call, Text);
    end;
  end;
end;

{ TEmitDepsTests }

procedure TEmitDepsTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-emitdeps/' + TestName);
  FDir := FScratch;
  FList := FDir + '/build.deps';
  WriteProject();
end;

{ A program, a unit it uses, one only that unit's implementation uses, and
  a file embedded from another directory. }
procedure TEmitDepsTests.WriteProject;
begin
  ForceDirectories(FDir + '/src');
  ForceDirectories(FDir + '/res');
  if FileExists(FDir + '/units/edleaf.o') then
    DeleteFile(FDir + '/units/edleaf.o');
  if FileExists(FDir + '/units/edmid.o') then
    DeleteFile(FDir + '/units/edmid.o');
  if FileExists(FDir + '/prog') then
    DeleteFile(FDir + '/prog');
  WriteFile(FDir + '/res/icon.bin', 'icon');
  WriteFile(FDir + '/src/edleaf.pas',
    '''
    unit edleaf;
    interface
    function Leaf(): Int;
    implementation
    const
      Icon: array of Byte = {$EMBED '../res/icon.bin'};
    function Leaf(): Int; begin Result := Length(Icon) end;
    end.
    ''');
  WriteFile(FDir + '/src/edmid.pas',
    '''
    unit edmid;
    interface
    function Mid(): Int;
    implementation
    uses edleaf;
    function Mid(): Int; begin Result := Leaf() + 1 end;
    end.
    ''');
  WriteFile(FDir + '/edprog.pas',
    '''
    program edprog;
    uses edmid;
    begin
      WriteLn(Mid())
    end.
    ''');
end;

function TEmitDepsTests.BlaisePath(): string;
begin
  Result := ProjectRoot() + 'compiler/target/blaise';
end;

function TEmitDepsTests.Build(const AArgs: array of string; out AOut: string): Int;
var
  Proc: TProcess;
  I: Int;
  Chunk: string;
begin
  Proc := TProcess.Create(nil);
  Proc.Executable := BlaisePath();
  Proc.Parameters.Add('--emit-deps');
  Proc.Parameters.Add(FList);
  Proc.Parameters.Add('--unit-cache');
  Proc.Parameters.Add(FDir + '/units');
  Proc.Parameters.Add('--unit-path');
  Proc.Parameters.Add(FDir + '/src');
  for I := 0 to High(AArgs) do
    Proc.Parameters.Add(AArgs[I]);
  Proc.Execute();
  AOut := '';
  repeat
    Chunk := Proc.ReadOutput();
    AOut := AOut + Chunk;
  until (Chunk = '') and not Proc.Running;
  Proc.WaitOnExit();
  Result := Proc.ExitCode;
end;

function TEmitDepsTests.HashFor(const AKind, APath: string): string;
var
  Lines: TStringList;
  I: Int;
  Line, Tail: string;
begin
  Result := '';
  Lines := TStringList.Create();
  Lines.Text := ReadFile(FList);
  Tail := #9 + ExpandFileName(APath);
  for I := 0 to Lines.Count - 1 do
  begin
    Line := Lines.Strings[I];
    if (Pos(AKind + #9, Line) = 0) and (Length(Line) > Length(Tail)) and
       (Copy(Line, Length(Line) - Length(Tail), Length(Tail)) = Tail) then
      Exit(Copy(Line, Length(AKind) + 1, Length(Line) - Length(Tail) - Length(AKind) - 1));
  end;
end;

procedure TEmitDepsTests.AssertInput(const APath: string);
begin
  AssertEquals(APath, HashBytes(ReadFile(APath)), HashFor('in', APath));
end;

procedure TEmitDepsTests.TestLinkedProgram_ListsEveryKind;
var
  Captured: string;
begin
  AssertEquals('build', 0, Build(['--source', FDir + '/edprog.pas',
    '--output', FDir + '/prog'], Captured));
  AssertInput(FDir + '/edprog.pas');
  AssertInput(FDir + '/src/edmid.pas');
  AssertInput(FDir + '/src/edleaf.pas');
  AssertInput(FDir + '/res/icon.bin');
  AssertInput(BlaisePath());
  AssertInput(ProjectRoot() + 'compiler/src/main/pascal/runtime.arc.pas');
  AssertEquals('a searched directory', HashOfUnitNames(FDir + '/src'),
    HashFor('dir', FDir + '/src'));
  AssertEquals('the unit cache', HashOfUnitNames(FDir + '/units'),
    HashFor('dir', FDir + '/units'));
  AssertEquals('-', HashFor('out', FDir + '/prog'));
  AssertEquals('-', HashFor('out', FDir + '/units/edmid.o'));
  AssertEquals('-', HashFor('out', FDir + '/units/edleaf.o'));
  AssertTrue('the environment', Pos(#10'env'#9, ReadFile(FList)) >= 0);
  AssertEquals('nothing changed under it', -1, Pos('changed', ReadFile(FList)));
end;

{ Reusing a unit reads its object, and its source to see that it is good. }
procedure TEmitDepsTests.TestCachedUnits_AreStillListed;
var
  Captured: string;
begin
  AssertEquals(0, Build(['--source', FDir + '/edprog.pas', '--output',
    FDir + '/prog'], Captured));
  AssertEquals(0, Build(['--source', FDir + '/edprog.pas', '--output',
    FDir + '/prog'], Captured));
  AssertInput(FDir + '/src/edmid.pas');
  AssertInput(FDir + '/src/edleaf.pas');
  AssertInput(FDir + '/res/icon.bin');
  AssertInput(FDir + '/units/edmid.o');
  AssertInput(FDir + '/units/edleaf.o');
end;

procedure TEmitDepsTests.TestCachedUnitWithoutSource_ListsItsObject;
var
  Captured: string;
begin
  AssertEquals(0, Build(['--source', FDir + '/edprog.pas', '--output',
    FDir + '/prog'], Captured));
  DeleteFile(FDir + '/src/edleaf.pas');
  DeleteFile(FDir + '/src/edmid.pas');
  AssertEquals('build (out: ' + Captured + ')', 0, Build(['--source',
    FDir + '/edprog.pas', '--output', FDir + '/prog'], Captured));
  AssertInput(FDir + '/units/edmid.o');
  AssertInput(FDir + '/units/edleaf.o');
end;

procedure TEmitDepsTests.TestNoLink_ListsNoExecutable;
var
  Captured: string;
begin
  AssertEquals(0, Build(['--source', FDir + '/edprog.pas', '--no-link',
    '--output', FDir + '/prog'], Captured));
  AssertInput(FDir + '/res/icon.bin');
  AssertEquals('-', HashFor('out', FDir + '/units/edleaf.o'));
  AssertEquals('', HashFor('out', FDir + '/prog'));
end;

procedure TEmitDepsTests.TestUnit_ListsItsObject;
var
  Captured: string;
begin
  AssertEquals(0, Build(['--source', FDir + '/src/edleaf.pas', '--output',
    FDir + '/one.o'], Captured));
  AssertInput(FDir + '/src/edleaf.pas');
  AssertInput(FDir + '/res/icon.bin');
  AssertEquals('-', HashFor('out', FDir + '/one.o'));
end;

procedure TEmitDepsTests.TestFailedBuild_LeavesNoList;
var
  Captured: string;
begin
  WriteFile(FList, 'from an earlier build');
  WriteFile(FDir + '/src/edleaf.pas', 'unit edleaf; interface implementation nonsense end.');
  AssertEquals(1, Build(['--source', FDir + '/edprog.pas', '--output',
    FDir + '/prog'], Captured));
  AssertFalse(FileExists(FList));
end;

{ It reads files the compiler does not see. }
procedure TEmitDepsTests.TestExternalLinker_WritesNoList;
var
  Captured: string;
begin
  if (HostTarget().OS = osWindows) or not ToolchainAvailable() then
  begin
    Ignore('no external linker');
    Exit;
  end;
  AssertEquals('build', 0, Build(['--source', FDir + '/edprog.pas', '--output',
    FDir + '/prog', '--linker', 'external'], Captured));
  AssertFalse(FileExists(FList));
end;

{ A library found later on the path: one put earlier would be taken next
  time. }
procedure TEmitDepsTests.TestLibrary_ListsWhereItLooked;
var
  Captured: string;
begin
  if HostTarget().OS <> osMacOS then
  begin
    Ignore('macOS stub libraries');
    Exit;
  end;
  ForceDirectories(FDir + '/lib1');
  WriteFile(FDir + '/edlib.pas',
    '''
    program edlib;
    function zlibVersion(): PChar; external 'z';
    begin
      WriteLn(string(zlibVersion()) <> '')
    end.
    ''');
  AssertEquals('build', 0, Build(['--source', FDir + '/edlib.pas', '--output',
    FDir + '/prog', '--lib-path', FDir + '/lib1'], Captured));
  AssertEquals('-', HashFor('absent', FDir + '/lib1/libz.dylib'));
  AssertTrue('the one it found (' + ReadFile(FList) + ')',
    Pos('libz.', Copy(ReadFile(FList), 0, Pos('absent'#9, ReadFile(FList)))) >= 0);
end;

initialization
  RegisterTest(TBuildInputsTests);
  RegisterTest(TEmitDepsTests);

end.
