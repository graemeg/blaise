{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.rtlnames;

{ The names of the RTL's symbols (BUG-20261223-program-names-bind-rtl).

  What an RTL unit declares carries the unit's name ('runtime.str.0.StrLen'),
  except the names listed in uRtlNames; a program keeps off those.  The tests
  here read the RTL's own sources and objects, so a routine added there is
  covered as it lands. }

interface

uses
  classes, sysutils, strutils, process, contnrs, Generics.Collections, blaise.testing, uStrCompat,
  uLexer, uParser, uAST, uSymbolTable, uRtlNames,
  blaise.codegen.target, blaise.codegen.driver, blaise.codegen.native.driver,
  blaise.elfreader, blaise.machoreader, cp.test.harness;

type
  TRtlNamesTests = class(TTestCase)
  private
    function  ProjectRoot: string;
    function  RunCompiler(const AArgs: array of string; out AOut: string): Int;
    { The exported definitions of object APath, C names. }
    procedure ExportedSymbols(const APath: string; const ATarget: TTargetDesc;
      ASyms: TStringList);
    { Builds a program for ATarget with a copy of the compiler in a fresh
      directory, and checks every object of the RTL cache it fills. }
    procedure CheckObjects(const ATarget, AMode: string);
  published
    procedure TestUnitSymName_RtlNameCarriesItsUnit;
    procedure TestProgramSymName_OnlyAReservedNameChanges;
    { the units called the RTL's are the files in its source directory }
    procedure TestRtlUnits_AreTheShippedOnes;
    { a reference in an asm block, among registers, comments and labels }
    procedure TestOwnSymbolsInAsm;
    { a private routine and variable of an RTL unit, called and read from the
      unit itself, on both ISAs }
    procedure TestCodegen_RtlPrivates_CarryTheirUnit;
    { program routines and variables under names the RTL's code reaches }
    procedure TestCodegen_ProgramRoutine_KeepsOffReservedNames;
    { nor does a member of a program's class define one, on any target }
    procedure TestCodegen_ClassMembers_KeepOffReservedNames;
    { every name a unit of the RTL or the standard library binds with an
      `external` clause is reserved, on every target }
    procedure TestSources_BoundNamesAreReserved;
    { and every name that only an asm block of them has }
    procedure TestSources_NamesInAsmAreReserved;
    { a bare name has one body among the units linked together }
    procedure TestSources_BareNameHasOneBody;
    { an RTL routine that a backend names in a string is listed }
    procedure TestSources_NamesInTheBackendsAreReserved;
    { no list entry has outlived its routine }
    procedure TestSources_NoStaleEntries;
    { an ELF link that lacks a symbol of the RTL's, or has one twice, fails;
      it does not go to the C library or take the first }
    procedure TestLink_Elf_RefusesWhatItCannotMean;
    { a C function is linked whatever the compiler's labels look like }
    procedure TestLink_Elf_TakesNamesAProgramBinds;
    procedure TestLink_Elf_TakesNamesAUnitBinds;
    { the debug records of a renamed routine and variable, and of a variable
      in a program with a routine of its name, point at the symbols the code
      defines and show the names as declared }
    procedure TestDebugRecords_NamesAndSymbols;
    procedure TestObjects_MacOS;
    procedure TestObjects_LinuxStatic;
    procedure TestObjects_LinuxDynamic;
    procedure TestObjects_FreeBSDStatic;
    procedure TestObjects_FreeBSDDynamic;
    procedure TestObjects_Windows;
  end;

const
  { every target the RTL is built for }
  RTL_TARGETS: array[0..3] of string = ('macos-arm64', 'linux-x86_64',
    'freebsd-x86_64', 'windows-x86_64');

{ The names of the RTL units a program for ATarget may link, for both link
  modes (AStatic) and with the watch unit.  The caller frees the list. }
function RtlUnitNames(const ATarget: TTargetDesc; AStatic: Boolean): TStringList;

{ The unit in source file APath, parsed for ATarget (not analysed). }
function ParseUnitFor(const APath: string; const ATarget: TTargetDesc): TUnit;

const
  { Classes of a program whose members, composed with the class, spell names
    of the C library and the RTL: pthread_mutex_unlock, epoll_wait. }
  ComposedClassesSrc = '''
    type
      lock = class
      end;
      timedwait = class
      end;
      trylock = class
      end;
      stacksize = class
      end;
      add = class
      end;
      pthread = class
        N: Int64;
        const cond_init: array[0..2] of Int = (4, 5, 6);
        static var self: Int64;
        constructor mutex_init;
        procedure mutex_unlock; virtual;
        procedure cond_wait; virtual;
        function mutex<T>(A: T): Int64;
        function detach: Int64;
        procedure SetN(A: Int64);
        property D: Int64 read detach write SetN;
      end;
      epoll = class(pthread)
        static var ctl: string;
        procedure mutex_unlock; override;
        procedure wait; virtual;
      end;
      epoll_create1 = class(epoll)
        procedure wait; override;
      end;
      pthread_attr = class
        static function setstacksize(N: Int): Int;
        function init: Int; virtual; abstract;
        destructor destroy; override;
      end;
      pthread_attrs = class(pthread_attr)
        function init: Int; override;
      end;
      pthread_cond<T> = class
        static var Hits: Int64;
        constructor init;
        procedure broadcast; virtual;
        procedure wait;
        procedure relative_np;
      end;
      inotify<T> = class
        constructor init;
        procedure watch; virtual;
      end;
      pthread_get<T> = record
        V: T;
        function np: Int;
      end;
    function pthread_mutex<T>(A: T): Int;
    begin
      if A = nil then
        WriteLn('generic');
      Result := 2;
    end;
    function pthread_get<T>.np: Int;
    begin
      Result := 8;
    end;
    constructor pthread.mutex_init;
    begin
      N := 7;
    end;
    procedure pthread.mutex_unlock;
    begin
      Inc(N);
    end;
    procedure pthread.cond_wait;
    begin
      Inc(N, 10);
    end;
    function pthread.mutex<T>(A: T): Int64;
    begin
      Result := N + 1000;
    end;
    function pthread.detach: Int64;
    begin
      Result := N;
    end;
    procedure pthread.SetN(A: Int64);
    begin
      N := A;
    end;
    procedure epoll.mutex_unlock;
    begin
      inherited mutex_unlock();
      Inc(N, 100);
      ctl := ctl + 'c';
    end;
    procedure epoll.wait;
    begin
      Inc(N, 5);
    end;
    procedure epoll_create1.wait;
    begin
      inherited wait();
      Inc(N);
    end;
    static function pthread_attr.setstacksize(N: Int): Int;
    begin
      Result := N * 2;
    end;
    destructor pthread_attr.destroy;
    begin
      WriteLn('attr gone');
      inherited destroy();
    end;
    function pthread_attrs.init: Int;
    begin
      Result := 3;
    end;
    constructor pthread_cond<T>.init;
    begin
    end;
    procedure pthread_cond<T>.broadcast;
    begin
      Inc(Hits);
    end;
    procedure pthread_cond<T>.wait;
    begin
      Inc(Hits, 10);
    end;
    procedure pthread_cond<T>.relative_np;
    begin
      WriteLn('relative');
    end;
    constructor inotify<T>.init;
    begin
    end;
    procedure inotify<T>.watch;
    begin
      WriteLn('watch');
    end;
    procedure UseClasses;
    var
      P: pthread;
      E: epoll;
      A: pthread_attr;
      C: pthread_cond<Int>;
      G: pthread_cond<timedwait>;
      W: inotify<add>;
      R: pthread_get<stacksize>;
    begin
      P := pthread.mutex_init();
      P.mutex_unlock();
      P.cond_wait();
      WriteLn(P.D, ' ', P.mutex<lock>(nil));
      P.D := 3;
      pthread.self := 9;
      WriteLn(P.D, pthread.self, pthread.cond_init[1]);
      P := epoll.mutex_init();
      P.mutex_unlock();
      P.cond_wait();
      WriteLn(P.N, epoll.ctl);
      E := epoll_create1.Create();
      E.wait();
      A := pthread_attrs.Create();
      WriteLn(E.N, A.init(), pthread_attr.setstacksize(4));
      A := nil;
      C := pthread_cond<Int>.init();
      C.broadcast();
      C.wait();
      WriteLn(pthread_cond<Int>.Hits);
      G := pthread_cond<timedwait>.init();
      G.relative_np();
      W := inotify<add>.init();
      W.watch();
      WriteLn(pthread_mutex<trylock>(nil), R.np());
    end;
    ''';

implementation

function RtlUnitNames(const ATarget: TTargetDesc; AStatic: Boolean): TStringList;
begin
  Result := BuildRTLUnitList(AStatic, ATarget.OS, ATarget.CPU);
  if Result.IndexOf(RTLWatchUnit(ATarget.OS)) < 0 then
    Result.Add(RTLWatchUnit(ATarget.OS));
end;

function ParseUnitFor(const APath: string; const ATarget: TTargetDesc): TUnit;
var
  L: TLexer;
  P: TParser;
  Defines: TStringList;
begin
  Defines := TStringList.Create();
  { runtime.mem's _MemRefuse exists only with this one }
  Defines.Add('BLAISE_MEMFAULT');
  case ATarget.OS of
    osFreeBSD: Defines.Add('FREEBSD');
    osWindows: Defines.Add('WINDOWS');
    osMacOS: Defines.Add('DARWIN');
  else
    Defines.Add('LINUX');
  end;
  if ATarget.OS <> osWindows then
    Defines.Add('UNIX');
  if ATarget.CPU = cpuArm64 then
  begin
    Defines.Add('CPUARM64');
    Defines.Add('CPUAARCH64');
  end
  else
  begin
    Defines.Add('CPUX86_64');
    Defines.Add('CPUAMD64');
  end;
  L := TLexer.Create(ReadFile(APath));
  L.ApplyDefines(Defines);
  P := TParser.Create(L);
  Result := P.ParseUnit();
end;

function TargetOf(const AName: string): TTargetDesc;
begin
  if not ParseTargetName(AName, Result) then
    raise Exception.Create('unknown target ' + AName);
end;

{ The names in directory ADir. }
function DirNames(const ADir: string): TStringList;
begin
  Result := TStringList.Create();
  Result.Text := ListDir(ADir);
end;

{ The bare symbol a routine has at link time when it is external. }
function BoundName(ADecl: TMethodDecl): string;
begin
  if ADecl.ExternalName <> '' then
    Result := ADecl.ExternalName
  else
    Result := ADecl.Name;
end;

function TRtlNamesTests.ProjectRoot: string;
begin
  Result := GetEnvironmentVariable('BLAISE_PROJECT_ROOT');
  if Result = '' then
  begin
    Result := GetCurrentDir();
    while (Length(Result) > 1) and
          not DirectoryExists(Result + '/compiler/src/main/pascal') do
      Result := ExtractFileDir(Result);
  end;
  Result := IncludeTrailingPathDelimiter(Result);
end;

function TRtlNamesTests.RunCompiler(const AArgs: array of string;
  out AOut: string): Int;
var
  Proc: TProcess;
  I: Int;
  Chunk: string;
begin
  Proc := TProcess.Create(nil);
  Proc.Executable := AArgs[0];
  for I := 1 to High(AArgs) do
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

procedure TRtlNamesTests.TestUnitSymName_RtlNameCarriesItsUnit;
begin
  AssertEquals('RTL routine', 'runtime.str.0.StrLen',
    UnitSymName('runtime.str', 'StrLen'));
  AssertEquals('however the unit is spelled', 'runtime.str.0.StrLen',
    UnitSymName('Runtime.Str', 'StrLen'));
  AssertEquals('platform unit', 'rtl.platform.0.GRtlPlatform',
    UnitSymName('rtl.platform', 'GRtlPlatform'));
  AssertEquals('called by the backends', '_StringConcat',
    UnitSymName('runtime.str', '_StringConcat'));
  AssertEquals('an ordinary unit', 'Net.Tcp.0.write',
    UnitSymName('Net.Tcp', 'write'));
  AssertEquals('no longer a C name', 'pthread.0.join',
    UnitSymName('pthread', 'join'));
  AssertEquals('a user unit called runtime.*', 'runtime.helper.0.Sleep',
    UnitSymName('runtime.helper', 'Sleep'));
end;

procedure TRtlNamesTests.TestProgramSymName_OnlyAReservedNameChanges;
begin
  AssertEquals('ordinary', 'WriteDecimal', ProgramSymName('WriteDecimal'));
  AssertEquals('C name', 'program.write', ProgramSymName('write'));
  AssertEquals('Windows name', 'program.ReadFile', ProgramSymName('ReadFile'));
  AssertEquals('RTL name', 'program._IntToStr', ProgramSymName('_IntToStr'));
  AssertEquals('symbols have case', 'readfile', ProgramSymName('readfile'));
  { a label of the compiler's has a dot, so no name can be one }
  AssertEquals('almost the label of a class', 'typeinfo_TObject',
    ProgramSymName('typeinfo_TObject'));
end;

procedure TRtlNamesTests.TestRtlUnits_AreTheShippedOnes;
var
  Files, Units: TStringList;
  I: Int;
  Name, Bad: string;
begin
  Units := TStringList.Create();
  Units.CaseSensitive := False;
  AddRtlUnitNames(Units);
  Files := DirNames(ProjectRoot() + 'compiler/src/main/pascal/');
  Bad := '';
  for I := 0 to Files.Count - 1 do
  begin
    Name := ChangeFileExt(Files.Strings[I], '');
    if (ExtractFileExt(Files.Strings[I]) = '.pas') and
       ((Pos('rtl.', Name) = 0) or (Pos('runtime.', Name) = 0)) and
       (Units.IndexOf(Name) < 0) then
      Bad := Bad + ' ' + Name;
  end;
  AssertEquals('units not in uRtlNames', '', Bad);
  for I := 0 to Units.Count - 1 do
  begin
    AssertTrue(Units.Strings[I] + ' has a source', FileExists(ProjectRoot() +
      'compiler/src/main/pascal/' + Units.Strings[I] + '.pas'));
    AssertTrue(Units.Strings[I], IsRtlUnit(Units.Strings[I]));
  end;
  AssertTrue('System', IsRtlUnit('System'));
  AssertTrue('in any case', IsRtlUnit('Runtime.Str'));
  AssertFalse('blaise_utils', IsRtlUnit('blaise_utils'));
  AssertFalse('runtime.helper', IsRtlUnit('runtime.helper'));
  AssertFalse('rtl.mine', IsRtlUnit('rtl.mine'));
end;

procedure TRtlNamesTests.TestOwnSymbolsInAsm;
var
  Names: TSet<string>;
begin
  Names := TSet<string>.Create();
  Names.Include('send');
  Names.Include('read');
  Names.Include('pthread_join');
  AssertEquals('x86-64', '''
    # call send
    read:  call program.send@PLT  # send
      leaq program.send(%rip), %rax; jmp program.pthread_join
      movq $program.send, %send
      call resend
      call Send
      .ascii "send \" send"
      jmp read
      /* send */ call program.send // send
    ''', OwnSymbolsInAsm('''
    # call send
    read:  call send@PLT  # send
      leaq send(%rip), %rax; jmp pthread_join
      movq $send, %send
      call resend
      call Send
      .ascii "send \" send"
      jmp read
      /* send */ call send // send
    ''', Names, False));
  AssertEquals('arm64', '''
      bl _program.send // _send
      mov x0, #16
      adrp x1, _program.send@PAGE
      add x1, x1, _program.send@PAGEOFF
      bl send
      ret
    ''', OwnSymbolsInAsm('''
      bl _send // _send
      mov x0, #16
      adrp x1, _send@PAGE
      add x1, x1, _send@PAGEOFF
      bl send
      ret
    ''', Names, True));
end;

procedure TRtlNamesTests.TestCodegen_RtlPrivates_CarryTheirUnit;
const
  Src = '''
    unit runtime.civil;
    interface
    function _IntToStr(N: Int32): Pointer;
    implementation
    var
      Locks: Int64;
    threadvar
      Depth: Int64;
    function Helper(N: Int64): Int64;
    begin
      { a loop, so that it is not inlined }
      while Depth < N do
      begin
        Locks := Locks + N;
        Depth := Depth + 1;
      end;
      Result := Locks;
    end;
    function _IntToStr(N: Int32): Pointer;
    begin
      Result := Pointer(Helper(N));
    end;
    end.
    ''';
var
  X86, A64: string;
begin
  X86 := GenUnitAsm(Src, 'linux-x86_64');
  A64 := GenUnitAsm(Src, 'macos-arm64');
  AssertTrue('x86-64 routine', Pos(#10 + 'runtime.civil.0.Helper:', X86) >= 0);
  AssertTrue('x86-64 call', Pos('callq runtime.civil.0.Helper' + #10, X86) >= 0);
  AssertTrue('x86-64 variable', Pos('runtime.civil.0.Locks(%rip)', X86) >= 0);
  AssertTrue('x86-64 threadvar', Pos('runtime.civil.0.Depth', X86) >= 0);
  AssertTrue('x86-64 no bare routine', Pos(#10 + 'Helper:', X86) < 0);
  AssertTrue('x86-64 no bare variable', Pos(#10 + 'Locks:', X86) < 0);
  AssertTrue('x86-64 listed name', Pos(#10 + '_IntToStr:', X86) >= 0);
  AssertTrue('arm64 routine', Pos(#10 + '_runtime.civil.0.Helper:', A64) >= 0);
  AssertTrue('arm64 call', Pos('bl _runtime.civil.0.Helper' + #10, A64) >= 0);
  AssertTrue('arm64 variable', Pos('_g.runtime.civil.0.Locks', A64) >= 0);
  AssertTrue('arm64 threadvar', Pos('runtime.civil.0.Depth', A64) >= 0);
  AssertTrue('arm64 no bare variable', Pos('_g.Locks', A64) < 0);
  AssertTrue('arm64 listed name', Pos(#10 + '__IntToStr:', A64) >= 0);
end;

procedure TRtlNamesTests.TestCodegen_ProgramRoutine_KeepsOffReservedNames;
const
  Src = '''
    program P;
    var
      read: Int64;
    procedure Sleep(N: Int64);
    begin
      read := N;
    end;
    procedure Other;
    begin
      Sleep(4);
    end;
    begin
      Sleep(3);
      Other();
    end.
    ''';
var
  X86, A64: string;
begin
  X86 := GenAsm(Src, 'linux-x86_64');
  A64 := GenAsm(Src, 'macos-arm64');
  AssertTrue('x86-64 routine', Pos(#10 + 'program.Sleep:', X86) >= 0);
  AssertTrue('x86-64 call', Pos('callq program.Sleep' + #10, X86) >= 0);
  AssertTrue('x86-64 no bare routine', Pos(#10 + 'Sleep:', X86) < 0);
  AssertTrue('x86-64 variable', Pos('program.read(%rip)', X86) >= 0);
  AssertTrue('x86-64 no bare variable', Pos(#10 + 'read:', X86) < 0);
  AssertTrue('x86-64 other names stay', Pos(#10 + 'Other:', X86) >= 0);
  AssertTrue('arm64 routine', Pos(#10 + '_program.Sleep:', A64) >= 0);
  AssertTrue('arm64 call', Pos('bl _program.Sleep' + #10, A64) >= 0);
  AssertTrue('arm64 no bare routine', Pos(#10 + '_Sleep:', A64) < 0);
end;

procedure TRtlNamesTests.TestCodegen_ClassMembers_KeepOffReservedNames;
const
  Members: array[0..6] of string = ('pthread..mutex_unlock',
    'pthread_attr..setstacksize', 'pthread..mutex_init', 'pthread..detach',
    'pthread..self', 'epoll..ctl', 'pthread..cond_init');
var
  T, I: Int;
  Arm: Boolean;
  Lines: TStringList;
  Text, Line, Bad: string;
begin
  for T := 0 to High(RTL_TARGETS) do
  begin
    Text := GenAsm('program p;' + #10 + ComposedClassesSrc + #10 +
      'begin UseClasses(); end.', RTL_TARGETS[T]);
    Arm := TargetOf(RTL_TARGETS[T]).CPU = cpuArm64;
    Lines := TStringList.Create();
    Lines.Text := Text;
    Bad := '';
    for I := 0 to Lines.Count - 1 do
    begin
      Line := Lines.Strings[I];
      if (Line = '') or (StrAt(Line, Length(Line) - 1) <> Ord(':')) or
         (StrAt(Line, 0) = 9) then
        Continue;
      Line := Copy(Line, 0, Length(Line) - 1);
      if Arm and (StrAt(Line, 0) = Ord('_')) then
        Line := StrCopyTail(Line, 1);
      if IsReservedSymbol(Line) and (Line <> 'main') then
        Bad := Bad + ' ' + Line;
    end;
    AssertEquals(RTL_TARGETS[T] + ': reserved names defined', '', Bad);
    for I := 0 to High(Members) do
      AssertTrue(RTL_TARGETS[T] + ' has ' + Members[I],
        Pos(Members[I], Text) >= 0);
  end;
end;

{ Fails when a routine of ABlock binds a name that is not reserved. }
function UnreservedIn(ABlock: TBlock): string;
var
  I: Int;
  D: TMethodDecl;
begin
  Result := '';
  for I := 0 to ABlock.ProcDecls.Count - 1 do
  begin
    D := TMethodDecl(ABlock.ProcDecls.Items[I]);
    if D.IsExternal and not IsReservedSymbol(BoundName(D)) then
      Result := Result + ' ' + BoundName(D);
  end;
end;

procedure TRtlNamesTests.TestSources_BoundNamesAreReserved;
var
  T, I, Dir: Int;
  Dirs: array[0..1] of string;
  Files: TStringList;
  U: TUnit;
  Bad, Seen: string;
  Count: Int;
begin
  Dirs[0] := ProjectRoot() + 'compiler/src/main/pascal/';
  Dirs[1] := ProjectRoot() + 'stdlib/src/main/pascal/';
  Bad := '';
  Count := 0;
  for T := 0 to High(RTL_TARGETS) do
    for Dir := 0 to 1 do
    begin
      Files := DirNames(Dirs[Dir]);
      for I := 0 to Files.Count - 1 do
      begin
        if ExtractFileExt(Files.Strings[I]) <> '.pas' then
          Continue;
        if (Dir = 0) and
           not IsRtlUnit(ChangeFileExt(Files.Strings[I], '')) then
          Continue;
        U := ParseUnitFor(Dirs[Dir] + Files.Strings[I],
          TargetOf(RTL_TARGETS[T]));
        Inc(Count);
        Seen := UnreservedIn(U.IntfBlock) + UnreservedIn(U.ImplBlock);
        if (Seen <> '') and (Pos(U.Name + ':' + Seen, Bad) < 0) then
          Bad := Bad + ' ' + U.Name + ':' + Seen;
      end;
    end;
  AssertTrue('units read', Count > 200);
  AssertEquals('bound but not in uRtlNames', '', Bad);
end;

{ The symbols that asm text ACode calls or takes the address of, less its own
  labels and the names in AOwn. }
function OutsideNamesInAsm(const ACode: string; AArm: Boolean;
  AOwn: TSet<string>): TStringList;
var
  Lines: TStringList;
  Labels: TSet<string>;
  I, At, From: Int;
  Line, Name: string;
begin
  Result := TStringList.Create();
  Labels := TSet<string>.Create();
  Lines := TStringList.Create();
  Lines.Text := ACode;
  for I := 0 to Lines.Count - 1 do
  begin
    At := Pos(':', Lines.Strings[I]);
    if At > 0 then
      Labels.Include(Trim(Copy(Lines.Strings[I], 0, At)));
  end;
  for I := 0 to Lines.Count - 1 do
  begin
    Line := Trim(Lines.Strings[I]);
    At := Pos('(%rip)', Line);
    if At < 0 then
      At := Pos('@', Line);
    if At < 0 then
    begin
      if not (StartsStr('call', Line) or StartsStr('jmp', Line) or
              StartsStr('bl ', Line) or StartsStr('b ', Line)) then
        Continue;
      At := Pos('#', Line);
      if At < 0 then
        At := Length(Line);
      while (At > 0) and (StrAt(Line, At - 1) <= 32) do
        Dec(At);
    end;
    From := At;
    while (From > 0) and
          (Pos(Copy(LowerCase(Line), From - 1, 1),
            'abcdefghijklmnopqrstuvwxyz0123456789_.') >= 0) do
      Dec(From);
    if (From = 0) or (From = At) or (StrAt(Line, From - 1) = Ord('%')) then
      Continue;
    Name := Copy(Line, From, At - From);
    if Labels.Contains(Name) or (StrAt(Name, 0) < Ord('A')) then
      Continue;
    if AArm then
    begin
      if StrAt(Name, 0) <> Ord('_') then
        Continue;
      Name := StrCopyTail(Name, 1);
    end;
    if (Pos('.', Name) < 0) and not AOwn.Contains(Name) then
      Result.Add(Name);
  end;
end;

procedure TRtlNamesTests.TestSources_NamesInAsmAreReserved;
var
  T, M, I, J, K, V: Int;
  Units, Names: TStringList;
  Blocks: array[0..1] of TBlock;
  Own: TSet<string>;
  U: TUnit;
  D: TMethodDecl;
  Path, Bad: string;
  Seen: TSet<string>;
begin
  Bad := '';
  Seen := TSet<string>.Create();
  for T := 0 to High(RTL_TARGETS) do
    for M := 0 to 1 do
    begin
      Units := RtlUnitNames(TargetOf(RTL_TARGETS[T]), M = 1);
      for I := 0 to Units.Count - 1 do
      begin
        Path := ProjectRoot() + 'compiler/src/main/pascal/' +
          Units.Strings[I] + '.pas';
        if not FileExists(Path) then
          Continue;
        U := ParseUnitFor(Path, TargetOf(RTL_TARGETS[T]));
        Blocks[0] := U.IntfBlock;
        Blocks[1] := U.ImplBlock;
        Own := TSet<string>.Create();
        for K := 0 to 1 do
        begin
          for J := 0 to Blocks[K].ProcDecls.Count - 1 do
            Own.Include(TMethodDecl(Blocks[K].ProcDecls.Items[J]).Name);
          for J := 0 to Blocks[K].Decls.Count - 1 do
            if TASTNode(Blocks[K].Decls.Items[J]) is TVarDecl then
              for V := 0 to TVarDecl(Blocks[K].Decls.Items[J]).Names.Count - 1 do
                Own.Include(TVarDecl(Blocks[K].Decls.Items[J]).Names.Strings[V]);
        end;
        for J := 0 to U.ImplBlock.ProcDecls.Count - 1 do
        begin
          D := TMethodDecl(U.ImplBlock.ProcDecls.Items[J]);
          if (D.Body = nil) or (D.Body.Stmts.Count = 0) or
             not (TASTStmt(D.Body.Stmts.Items[0]) is TAsmStmt) then
            Continue;
          Names := OutsideNamesInAsm(TAsmStmt(D.Body.Stmts.Items[0]).Code,
            TargetOf(RTL_TARGETS[T]).CPU = cpuArm64, Own);
          for K := 0 to Names.Count - 1 do
          begin
            Seen.Include(Names.Strings[K]);
            if not IsReservedSymbol(Names.Strings[K]) then
              Bad := Bad + ' ' + U.Name + ':' + Names.Strings[K];
          end;
        end;
      end;
    end;
  AssertTrue('reads asm blocks', Seen.Contains('__libc_start_main'));
  AssertEquals('in asm but not in uRtlNames', '', Bad);
end;

procedure TRtlNamesTests.TestSources_BareNameHasOneBody;
var
  T, M, I, J: Int;
  Units: TStringList;
  U: TUnit;
  D: TMethodDecl;
  Owner: TDictionary<string, string>;
  Other, Bad, Path: string;
begin
  Bad := '';
  for T := 0 to High(RTL_TARGETS) do
    for M := 0 to 1 do
    begin
      Units := RtlUnitNames(TargetOf(RTL_TARGETS[T]), M = 1);
      Owner := TDictionary<string, string>.Create();
      for I := 0 to Units.Count - 1 do
      begin
        { macOS has no static link, so its list names units that never were }
        Path := ProjectRoot() + 'compiler/src/main/pascal/' +
          Units.Strings[I] + '.pas';
        if not FileExists(Path) then
          Continue;
        U := ParseUnitFor(Path, TargetOf(RTL_TARGETS[T]));
        for J := 0 to U.ImplBlock.ProcDecls.Count - 1 do
        begin
          D := TMethodDecl(U.ImplBlock.ProcDecls.Items[J]);
          if D.IsExternal or (D.Body = nil) or (D.OwnerTypeName <> '') or
             not IsReservedSymbol(D.Name) then
            Continue;
          if Owner.TryGetValue(D.Name, Other) and (Other <> U.Name) then
            Bad := Bad + ' ' + RTL_TARGETS[T] + ':' + D.Name + ' in ' + Other +
              ' and ' + U.Name;
          Owner.Add(D.Name, U.Name);
        end;
      end;
    end;
  AssertEquals('bare names with two bodies', '', Bad);
end;

{ Adds the words of the string literals in source text ASrc to AWords.  Works
  by lines: a literal does not cross one, but for the text blocks, which the
  backends do not have. }
procedure WordsInLiterals(const ASrc: string; AWords: TSet<string>);
var
  I, From: Int;
  InLiteral, InComment: Boolean;
  B: Int;
begin
  InLiteral := False;
  InComment := False;
  From := -1;
  for I := 0 to Length(ASrc) - 1 do
  begin
    B := ASrc[I];
    if InComment then
    begin
      InComment := B <> 125;
      Continue;
    end;
    if (B = 123) and not InLiteral then
      InComment := True;
    if B = 10 then
      InLiteral := False;
    if InLiteral and (((B >= 97) and (B <= 122)) or ((B >= 65) and (B <= 90)) or
       ((B >= 48) and (B <= 57)) or (B = 95) or (B = 46)) then
    begin
      if From < 0 then
        From := I;
      Continue;
    end;
    if From >= 0 then
      AWords.Include(Copy(ASrc, From, I - From));
    From := -1;
    if B = 39 then
      InLiteral := not InLiteral;
  end;
end;

procedure TRtlNamesTests.TestSources_NamesInTheBackendsAreReserved;
var
  Dir, Bad, W: string;
  Files: TStringList;
  Words, Seen: TSet<string>;
  U: TUnit;
  D: TMethodDecl;
  I, J, T, Found: Int;
begin
  Dir := ProjectRoot() + 'compiler/src/main/pascal/';
  Files := DirNames(Dir);
  Words := TSet<string>.Create();
  for I := 0 to Files.Count - 1 do
    if (Pos('blaise.codegen', Files.Strings[I]) = 0) and
       (ExtractFileExt(Files.Strings[I]) = '.pas') then
      WordsInLiterals(ReadFile(Dir + Files.Strings[I]), Words);
  Seen := TSet<string>.Create();
  Bad := '';
  Found := 0;
  for T := 0 to High(RTL_TARGETS) do
    for I := 0 to Files.Count - 1 do
    begin
      if (ExtractFileExt(Files.Strings[I]) <> '.pas') or
         not IsRtlUnit(ChangeFileExt(Files.Strings[I], '')) then
        Continue;
      U := ParseUnitFor(Dir + Files.Strings[I], TargetOf(RTL_TARGETS[T]));
      for J := 0 to U.ImplBlock.ProcDecls.Count - 1 do
      begin
        D := TMethodDecl(U.ImplBlock.ProcDecls.Items[J]);
        W := D.Name;
        if D.IsExternal or (D.OwnerTypeName <> '') or Seen.Contains(W) then
          Continue;
        Seen.Include(W);
        { on arm64 the names are written with the Darwin underscore too }
        if not Words.Contains(W) and not Words.Contains('_' + W) then
          Continue;
        Inc(Found);
        if not IsReservedSymbol(W) then
          Bad := Bad + ' ' + W;
      end;
    end;
  AssertTrue('names found', Found > 100);
  AssertEquals('named by a backend but not in uRtlNames', '', Bad);
end;

procedure TRtlNamesTests.TestSources_NoStaleEntries;
var
  I, J: Int;
  Files, Names: TStringList;
  Known: TSet<string>;
  Dir, Bad: string;
  U: TUnit;
  T: Int;
begin
  { what the RTL defines, over every target }
  Dir := ProjectRoot() + 'compiler/src/main/pascal/';
  Known := TSet<string>.Create();
  Files := DirNames(Dir);
  for T := 0 to High(RTL_TARGETS) do
    for I := 0 to Files.Count - 1 do
    begin
      if (ExtractFileExt(Files.Strings[I]) <> '.pas') or
         not IsRtlUnit(ChangeFileExt(Files.Strings[I], '')) then
        Continue;
      U := ParseUnitFor(Dir + Files.Strings[I], TargetOf(RTL_TARGETS[T]));
      for J := 0 to U.ImplBlock.ProcDecls.Count - 1 do
        if not TMethodDecl(U.ImplBlock.ProcDecls.Items[J]).IsExternal then
          Known.Include(TMethodDecl(U.ImplBlock.ProcDecls.Items[J]).Name);
    end;
  Names := TStringList.Create();
  AddRtlDefinedNames(Names);
  AssertTrue('names listed', Names.Count > 300);
  Bad := '';
  for I := 0 to Names.Count - 1 do
    if not Known.Contains(Names.Strings[I]) then
      Bad := Bad + ' ' + Names.Strings[I];
  AssertEquals('listed in uRtlNames, defined nowhere', '', Bad);
end;

procedure TRtlNamesTests.ExportedSymbols(const APath: string;
  const ATarget: TTargetDesc; ASyms: TStringList);
var
  Elf: TElfObjectFile;
  Mach: TMachOFile;
  I: Int;
begin
  if TargetObjectIsElf(ATarget) then
  begin
    Elf := ReadElfObjectFile(APath);
    for I := 0 to Elf.Symbols.Count - 1 do
      if (Elf.Symbols.Get(I).Bind <> STB_LOCAL) and
         (Elf.Symbols.Get(I).Shndx <> SHN_UNDEF) then
        ASyms.Add(Elf.Symbols.Get(I).Name);
    Exit;
  end;
  Mach := ParseMachO(ReadWholeFile(APath), APath);
  for I := 0 to Mach.Symbols.Count - 1 do
    if Mach.Symbols.Get(I).IsExt() and not Mach.Symbols.Get(I).IsUndef() then
      { without the underscore every C name takes on macOS }
      ASyms.Add(StrCopyFrom(Mach.Symbols.Get(I).Name, 1,
        Length(Mach.Symbols.Get(I).Name) - 1));
end;

{ What each object that needs it defines (weak) for the built-in classes. }
function IsBuiltinClassSymbol(const AName: string): Boolean;
begin
  Result := (AName = 'typeinfo.TObject') or (AName = 'vtable.TObject') or
    (AName = '_FieldCleanup.TObject') or
    (AName = 'typeinfo.TCustomAttribute') or
    (AName = 'vtable.TCustomAttribute') or
    (AName = '_FieldCleanup.TCustomAttribute');
end;

procedure TRtlNamesTests.TestLink_Elf_RefusesWhatItCannotMean;
const
  Sources: array[0..3] of string = (
    'program p; procedure Go; external name ''WriteDecimal''; begin Go(); end.',
    'program p; procedure Go; external name ''runtime.str.0.Gone''; begin Go(); end.',
    'program p; uses SysUtils; procedure SysUtils_GetEnvironmentString; begin end; begin end.',
    'program p; procedure Go; external name ''qsort''; begin Go(); end.');
  Expected: array[0..3] of string = (
    'has the symbol ''runtime.str.0.WriteDecimal''',
    'never defined (runtime.str.0.Gone)',
    '',
    'linking dynamically against libc: unresolved C symbols (qsort)');
var
  Root, Dir, Out_: string;
  Rc, I: Int;
begin
  Root := ProjectRoot();
  if not FileExists(Root + 'compiler/target/blaise') then
  begin
    Ignore('compiler/target/blaise not built');
    Exit;
  end;
  Dir := Root + 'compiler/target/rtlnames_scratch/link';
  ForceDirectories(Dir + '/units');
  for I := 0 to High(Sources) do
  begin
    WriteFile(Dir + '/p.pas', Sources[I]);
    Rc := RunCompiler([Root + 'compiler/target/blaise', '--source',
      Dir + '/p.pas', '--output', Dir + '/p', '--target', 'linux-x86_64',
      '--unit-cache', Dir + '/units', '--rtl-src',
      Root + 'compiler/src/main/pascal', '--unit-path',
      Root + 'stdlib/src/main/pascal'], Out_);
    if Expected[I] <> '' then
      AssertTrue(Expected[I] + ' in: ' + Out_, Pos(Expected[I], Out_) >= 0);
    { A program's SysUtils_GetEnvironmentString is not the unit's
      routine (ADR-0154), and the last one is a program for the C library. }
    AssertEquals(Sources[I] + ', linked: ' + Out_, (I = 2) or (I = 3), Rc = 0);
  end;
end;

procedure TRtlNamesTests.TestLink_Elf_TakesNamesAProgramBinds;
const
  Names: array[0..6] of string = ('attrs_get', 'methods_count',
    'typeinfo_new', '_tvn_x', 'itab_get', '_sys_read', '_WouldBlock');
var
  Root, Dir, Out_, Src: string;
  Rc, I: Int;
begin
  Root := ProjectRoot();
  if not FileExists(Root + 'compiler/target/blaise') then
  begin
    Ignore('compiler/target/blaise not built');
    Exit;
  end;
  Dir := Root + 'compiler/target/rtlnames_scratch/link';
  ForceDirectories(Dir + '/units');
  Src := 'program p;' + #10;
  for I := 0 to High(Names) do
    Src := Src + 'function F' + IntToStr(I) + ': Int32; external ''foo'' name ''' +
      Names[I] + ''';' + #10;
  Src := Src + 'begin WriteLn(0';
  for I := 0 to High(Names) do
    Src := Src + ' + F' + IntToStr(I) + '()';
  WriteFile(Dir + '/p.pas', Src + '); end.');
  Rc := RunCompiler([Root + 'compiler/target/blaise', '--source',
    Dir + '/p.pas', '--output', Dir + '/p', '--target', 'linux-x86_64',
    '--unit-cache', Dir + '/units', '--rtl-src',
    Root + 'compiler/src/main/pascal', '--unit-path',
    Root + 'stdlib/src/main/pascal'], Out_);
  AssertEquals('linked: ' + Out_, 0, Rc);
  { the RTL's own names are refused beside a library too }
  WriteFile(Dir + '/p.pas', 'program p; procedure Z; external ''foo'' name ''zzz'';' +
    ' procedure Go; external name ''AllocArena''; begin Z(); Go(); end.');
  Rc := RunCompiler([Root + 'compiler/target/blaise', '--source',
    Dir + '/p.pas', '--output', Dir + '/p', '--target', 'linux-x86_64',
    '--unit-cache', Dir + '/units', '--rtl-src',
    Root + 'compiler/src/main/pascal', '--unit-path',
    Root + 'stdlib/src/main/pascal'], Out_);
  AssertTrue('refused: ' + Out_, (Rc <> 0) and
    (Pos('has the symbol ''runtime.mem.0.AllocArena''', Out_) >= 0));
end;

procedure TRtlNamesTests.TestLink_Elf_TakesNamesAUnitBinds;
var
  Root, Dir, Out_: string;
  Rc, I: Int;
begin
  { by a unit the program uses and by one that only this unit uses, whether
    they are compiled or come from the cache }
  Root := ProjectRoot();
  if not FileExists(Root + 'compiler/target/blaise') then
  begin
    Ignore('compiler/target/blaise not built');
    Exit;
  end;
  Dir := Root + 'compiler/target/rtlnames_scratch/linkunit';
  ForceDirectories(Dir + '/units');
  WriteFile(Dir + '/bnear.pas', 'unit bnear; interface function Near: Int32; ' +
    'implementation uses bfar; function A: Int32; external ''foo'' name ' +
    '''attrs_get''; function B: Int32; external ''foo'' name ''AllocArena''; ' +
    'function Near: Int32; begin Result := A() + B() + Far(); end; end.');
  WriteFile(Dir + '/bfar.pas', 'unit bfar; interface function Far: Int32; ' +
    'implementation function A: Int32; external ''foo'' name ' +
    '''methods_count''; function B: Int32; external ''foo'' name ' +
    '''RemoteFreePush''; function Far: Int32; begin Result := A() + B(); end; end.');
  WriteFile(Dir + '/p.pas',
    'program p; uses bnear; begin WriteLn(Near()); end.');
  DeleteFile(Dir + '/units/bnear.o');
  DeleteFile(Dir + '/units/bfar.o');
  for I := 0 to 1 do
  begin
    Rc := RunCompiler([Root + 'compiler/target/blaise', '--source',
      Dir + '/p.pas', '--output', Dir + '/p', '--target', 'linux-x86_64',
      '--unit-cache', Dir + '/units', '--rtl-src',
      Root + 'compiler/src/main/pascal', '--unit-path', Dir, '--unit-path',
      Root + 'stdlib/src/main/pascal'], Out_);
    AssertEquals('linked, ' + IntToStr(I) + ': ' + Out_, 0, Rc);
  end;
end;

procedure TRtlNamesTests.TestDebugRecords_NamesAndSymbols;
const
  Src = '''
    program p;
    var
      write: Int64 = 5;
      Plain: Int64 = 6;
    procedure Sleep(N: Int);
    begin
      if N > 0 then
        Inc(write);
    end;
    procedure Boom;
    begin
    end;
    begin
      Sleep(3);
      Boom();
      try
        raise TObject.Create();
      except
        on Boom: TObject do
          WriteLn(write, Plain, Boom.ClassName);
      end;
    end.
    ''';
  Targets: array[0..1] of string = ('linux-x86_64', 'macos-arm64');
  Symbols: array[0..1, 0..3] of string = (
    ('program.Sleep', 'program.write', 'Plain', 'Boom'),
    ('_program.Sleep', '_g.write', '_g.Plain', '_Boom'));
  Names: array[0..3] of string = ('Sleep', 'write', 'Plain', 'Boom');
var
  Root, Dir, Out_, Rec, Line, What: string;
  T, I, At, Upto: Int;
begin
  Root := ProjectRoot();
  if not FileExists(Root + 'compiler/target/blaise') then
  begin
    Ignore('compiler/target/blaise not built');
    Exit;
  end;
  Dir := Root + 'compiler/target/rtlnames_scratch/debug';
  ForceDirectories(Dir);
  WriteFile(Dir + '/p.pas', Src);
  for T := 0 to 1 do
  begin
    RunCompiler([Root + 'compiler/target/blaise', '--source', Dir + '/p.pas',
      '--emit-asm', '--debug-opdf', '--target', Targets[T], '--rtl-src',
      Root + 'compiler/src/main/pascal'], Out_);
    for I := 0 to High(Names) do
    begin
      What := Targets[T] + ', ' + Names[I];
      if (I = 0) or (I = 3) then
        Line := '# recFunctionScope: ' + Symbols[T][I] + #10
      else
        Line := '# recGlobalVar: ' + Names[I] + #10;
      At := Pos(Line, Out_);
      AssertTrue(What + ': ' + Line, At >= 0);
      Rec := Copy(Out_, At, Length(Out_) - At);
      Upto := Pos('# rec', Copy(Rec, 5, Length(Rec) - 5));
      if Upto >= 0 then
        Rec := Copy(Rec, 0, Upto + 5);
      AssertTrue(What + ' has its address: ' + Rec,
        Pos('.quad ' + Symbols[T][I] + ' ', Rec) >= 0);
      AssertTrue(What + ' has its name: ' + Rec,
        Pos('.ascii "' + Names[I] + '"', Rec) >= 0);
      AssertTrue(What + ' is defined',
        Pos(#10 + Symbols[T][I] + ':', Out_) >= 0);
    end;
    { the handler's variable has a label apart from the routine's }
    if T = 0 then
      AssertTrue('the variable Boom', Pos(#10 + '__pv.Boom:', Out_) >= 0);
  end;
end;

procedure TRtlNamesTests.CheckObjects(const ATarget, AMode: string);
const
  Src = '''
    program p;
    uses IO.Watch, runtime.thread;
    begin
      WriteLn('x');
    end.
    ''';
var
  Root, Dir, Compiler, Cache, Out_, Sym, Other, Bad, Twice: string;
  Dirs, Files, Syms: TStringList;
  Owner: TDictionary<string, string>;
  Rc, I, J, Objects: Int;
begin
  Root := ProjectRoot();
  if not FileExists(Root + 'compiler/target/blaise') then
  begin
    Ignore('compiler/target/blaise not built');
    Exit;
  end;
  { the cache lies beside the compiler: a copy has one of its own }
  Dir := Root + 'compiler/target/rtlnames_scratch/' + ATarget + AMode;
  RunCompiler(['/bin/rm', '-rf', Dir], Out_);
  ForceDirectories(Dir + '/units');
  Compiler := Dir + '/blaise';
  AssertEquals('copy the compiler', 0,
    RunCompiler(['/bin/cp', Root + 'compiler/target/blaise', Compiler], Out_));
  WriteFile(Dir + '/p.pas', Src);
  if AMode <> '' then
    Rc := RunCompiler([Compiler, '--source', Dir + '/p.pas', '--output',
      Dir + '/p', '--target', ATarget, '--unit-cache', Dir + '/units',
      '--rtl-src', Root + 'compiler/src/main/pascal', '--unit-path',
      Root + 'stdlib/src/main/pascal', AMode], Out_)
  else
    Rc := RunCompiler([Compiler, '--source', Dir + '/p.pas', '--output',
      Dir + '/p', '--target', ATarget, '--unit-cache', Dir + '/units',
      '--rtl-src', Root + 'compiler/src/main/pascal', '--unit-path',
      Root + 'stdlib/src/main/pascal'], Out_);
  AssertEquals(ATarget + AMode + ': ' + Out_, 0, Rc);

  Dirs := DirNames(Dir + '/rtl');
  Owner := TDictionary<string, string>.Create();
  Objects := 0;
  Bad := '';
  Twice := '';
  for I := 0 to Dirs.Count - 1 do
  begin
    Cache := Dir + '/rtl/' + Dirs.Strings[I] + '/';
    Files := DirNames(Cache);
    for J := 0 to Files.Count - 1 do
    begin
      if ExtractFileExt(Files.Strings[J]) <> '.o' then
        Continue;
      Inc(Objects);
      Syms := TStringList.Create();
      ExportedSymbols(Cache + Files.Strings[J], TargetOf(ATarget), Syms);
      for Sym in Syms do
      begin
        if IsBuiltinClassSymbol(Sym) then
          Continue;
        { one with a dot carries its unit }
        if (Pos('.', Sym) < 0) and not IsReservedSymbol(Sym) then
          Bad := Bad + ' ' + Files.Strings[J] + ':' + Sym;
        if Owner.TryGetValue(Sym, Other) then
          Twice := Twice + ' ' + Sym + ' in ' + Other + ' and ' +
            Files.Strings[J];
        Owner.Add(Sym, Files.Strings[J]);
      end;
    end;
  end;
  AssertTrue(ATarget + AMode + ': RTL objects read', Objects >= 15);
  AssertEquals(ATarget + AMode + ': bare names not in uRtlNames', '', Bad);
  AssertEquals(ATarget + AMode + ': symbols two objects define', '', Twice);
end;

procedure TRtlNamesTests.TestObjects_MacOS;
begin
  CheckObjects('macos-arm64', '');
end;

procedure TRtlNamesTests.TestObjects_LinuxStatic;
begin
  CheckObjects('linux-x86_64', '--static');
end;

procedure TRtlNamesTests.TestObjects_LinuxDynamic;
begin
  CheckObjects('linux-x86_64', '--dynamic');
end;

procedure TRtlNamesTests.TestObjects_FreeBSDStatic;
begin
  CheckObjects('freebsd-x86_64', '--static');
end;

procedure TRtlNamesTests.TestObjects_FreeBSDDynamic;
begin
  CheckObjects('freebsd-x86_64', '--dynamic');
end;

procedure TRtlNamesTests.TestObjects_Windows;
begin
  CheckObjects('windows-x86_64', '');
end;

initialization
  RegisterTest(TRtlNamesTests);

end.
