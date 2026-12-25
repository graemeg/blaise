{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.driver;

{ Unit tests for the backend-driver option contract (Steps 2-5 of
  docs/backend-options-design.adoc).

  These exercise the real registered driver singleton (the native driver,
  pulled in via the uses clause so its initialization block registers it).  A
  test-only stub driver is deliberately avoided: it would need a slot in the
  fixed registry array and muddy the real singleton.  Testing the actual
  driver is both possible and more honest. }

interface

uses
  SysUtils, Classes, blaise.testing,
  uStrCompat,                     { StrAt — byte reads, house style }
  blaise.codegen.driver,
  blaise.codegen.target,          { TTargetOS: osLinux / osFreeBSD }
  blaise.codegen.native.driver,   { registers the native driver }
  blaise.codegen.toolkit;         { per-target soname table }

type
  TBackendDriverContractTests = class(TTestCase)
  private
    FAgeCounter: Int;   { unique scratch dir per NewestRTLSourceAge test }
    function ListContains(AList: TStringList; const AName: string): Boolean;
  published
    { the RTL object cache is keyed by the CONTENT of the RTL sources, so
      objects built from one source tree are never served to another }
    procedure TestRTLCacheDir_IsSourceKeyed;
    { Per-target RTL unit-list selection (FreeBSD Step 5).  BuildRTLUnitList is
      the pure selection helper EnsureRTLObjects drives off AOpts.Static +
      AOpts.Target.OS; these assert Linux vs FreeBSD swaps without invoking the
      whole compile+link pipeline. }
    procedure TestRTLUnits_LinuxDynamic_UsesLinuxLayout;
    procedure TestRTLUnits_LinuxStatic_SwapsLinuxLeaf;
    procedure TestRTLUnits_FreeBSDStatic_SwapsFreeBSDLeaf;
    procedure TestRTLUnits_FreeBSDStatic_NoLinuxLeaf;

    { P3 (async design): the errno-classification leaf (WouldBlock) follows
      the same per-OS + per-profile swap as runtime.start — the libc variant
      in dynamic links, the raw negative-errno variant under --static. }
    procedure TestRTLUnits_Errno_LinuxDynamic_LibcVariant;
    procedure TestRTLUnits_Errno_LinuxStatic_StaticVariant;
    procedure TestRTLUnits_Errno_FreeBSD_FollowsTarget;
    procedure TestRTLUnits_MacOSArm64_DarwinProfile;
    { Windows: its own start, errno, layout and adapter, the kernel32
      leaves, the C stubs and the pthread leaf; no POSIX adapter. }
    procedure TestRTLUnits_Windows_Profile;
    procedure TestRTLUnits_WatchUnit_FollowsKernel;

    { BUG-20260726: the RTL object cache must be keyed on the COMPILER as well
      as the target.  Cached objects are invalidated on source mtime, which
      cannot see that the compiler changed, so a target-only key handed a
      rebuilt compiler the previous one's RTL objects. }
    procedure TestRTLCacheDir_IsCompilerKeyed_NotTargetOnly;
    procedure TestRTLCacheDir_DiffersPerTarget;
    procedure TestRTLCacheDir_StableAcrossCalls;

    { BUG-20260801: mtime staleness must be measured against the NEWEST source
      in the RTL set, not each unit's own source.  Per-unit comparison cannot
      see a unit changing under another one, and the RTL's classes are shared
      across units: a virtual method added to TPlatformLayout renumbered the
      vtable, rtl.platform.posix.o stayed cached against the old numbering, and
      the compiler built from it read every source file truncated. }
    procedure TestNewestRTLSourceAge_IsTheMaximumOverTheSet;
    procedure TestNewestRTLSourceAge_MissingSourceDoesNotWin;

    { The registry after the QBE backend's removal (v0.15.0): native is the
      only backend, and 'qbe' no longer names one. }
    procedure TestRegistry_NativeIsTheOnlyBackend;

    { SupportsLibrary is keyed on the TARGET, not just the backend: shared
      objects are ELF-specific, so the native backend supports a library for
      an ELF target and refuses for Mach-O. }
    procedure TestNative_SupportsLibrary_LinuxX86_64_True;
    procedure TestNative_SupportsLibrary_FreeBSDX86_64_True;
    procedure TestNative_SupportsLibrary_MacOSArm64_False;

    { Native owns --assembler via AcceptOption. }
    procedure TestNative_AcceptInternal_ConsumesValue_SetsFlag;
    procedure TestNative_AcceptExternal_ConsumesValue_ClearsFlag;
    procedure TestNative_AcceptBogus_ConsumesValue_FlagsBad;
    procedure TestNative_AcceptUnknownFlag_Unknown;

    { ValidateOptions. }
    procedure TestNative_Validate_BadValue_NonEmpty;
    procedure TestNative_Validate_GoodValue_Empty;

    { DescribeOptions surfaces the native flag. }
    procedure TestNative_DescribeOptions_MentionsAssembler;

    { FormatFlagLine column helper. }
    procedure TestFormatFlagLine_Indents_And_Pads;

    { DT_NEEDED soname mapping is per-TARGET, not per-host.  The internal
      linker writes DT_NEEDED itself, so it must name the soname the TARGET's
      loader will resolve.  These differ on every entry that matters: FreeBSD
      threads live in libthr (not libpthread), and the libc/libm versions are
      unrelated to glibc's.  A cross-link from Linux cannot probe the target's
      filesystem, so this table is the authority in that direction. }
    procedure TestLinkLibSoname_Linux_GlibcSonames;
    procedure TestLinkLibSoname_FreeBSD_UsesLibthrAndSo7;
    procedure TestLinkLibSoname_UnknownLib_FallsBackToDevSymlink;

    { The DYNAMIC entry point is per-OS too, not just the static one.  The old
      shared runtime.start called glibc's __libc_start_main, a symbol FreeBSD
      libc does not export — so the dynamic profile follows the target OS the
      same way runtime.start.static.<os> already does. }
    procedure TestRTLUnits_LinuxDynamic_UsesLinuxStart;
    procedure TestRTLUnits_FreeBSDDynamic_UsesFreeBSDStart;
    procedure TestRTLUnits_Dynamic_NeverUsesSharedStart;

    { The pre-link probe's compiler-emitted-symbol classifier.  An unresolved
      symbol carrying one of the backends' own metadata prefixes is a codegen
      bug that libc can never satisfy, so it must be told apart from a real
      C binding and hard-errored rather than silently forcing a dynamic link. }
    procedure TestCompilerSym_MetadataPrefixes_AreOurs;
    procedure TestCompilerSym_CBindings_AreNotOurs;
    procedure TestCompilerSym_BarePrefixWithoutSuffix_IsNotOurs;
  end;

implementation

function TBackendDriverContractTests.ListContains(AList: TStringList;
  const AName: string): Boolean;
var
  I: Int;
begin
  Result := False;
  for I := 0 to AList.Count - 1 do
    if SameText(AList.Strings[I], AName) then
      Exit(True);
end;

procedure TBackendDriverContractTests.TestRTLUnits_LinuxDynamic_UsesLinuxLayout;
var
  U: TStringList;
begin
  { A dynamic (libc) Linux link keeps the plain RTL list: the Linux layout
    adapter is present and no freestanding kernel leaf is pulled in. }
  U := BuildRTLUnitList(False, osLinux);
  try
    AssertTrue('linux layout present',
      ListContains(U, 'rtl.platform.layout.linux'));
    AssertFalse('no static start in dynamic mode',
      ListContains(U, 'runtime.start.static.linux'));
    AssertFalse('no syscall leaf in dynamic mode',
      ListContains(U, 'runtime.syscall.linux'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRTLUnits_LinuxStatic_SwapsLinuxLeaf;
var
  U: TStringList;
begin
  { A --static Linux link swaps runtime.start for the freestanding
    runtime.start.static.linux and adds the Linux syscall/cstub/libc leaf. }
  U := BuildRTLUnitList(True, osLinux);
  try
    AssertTrue('freestanding start present',
      ListContains(U, 'runtime.start.static.linux'));
    AssertFalse('libc start dropped',
      ListContains(U, 'runtime.start'));
    AssertTrue('linux syscall leaf present',
      ListContains(U, 'runtime.syscall.linux'));
    AssertTrue('linux libc2 present',
      ListContains(U, 'runtime.libc2.linux'));
    AssertTrue('linux static thread leaf present',
      ListContains(U, 'runtime.thread.static.linux'));
    AssertTrue('linux layout present',
      ListContains(U, 'rtl.platform.layout.linux'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRTLUnits_FreeBSDStatic_SwapsFreeBSDLeaf;
var
  U: TStringList;
begin
  { A --static FreeBSD link selects the FreeBSD adapter set: the FreeBSD
    layout, freestanding start, syscall leaf, libc2 and static thread leaf. }
  U := BuildRTLUnitList(True, osFreeBSD);
  try
    AssertTrue('freebsd layout present',
      ListContains(U, 'rtl.platform.layout.freebsd'));
    AssertTrue('freebsd freestanding start present',
      ListContains(U, 'runtime.start.static.freebsd'));
    AssertTrue('freebsd syscall leaf present',
      ListContains(U, 'runtime.syscall.freebsd'));
    AssertTrue('freebsd libc2 present',
      ListContains(U, 'runtime.libc2.freebsd'));
    AssertTrue('freebsd static thread leaf present',
      ListContains(U, 'runtime.thread.static.freebsd'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRTLUnits_FreeBSDStatic_NoLinuxLeaf;
var
  U: TStringList;
begin
  { The FreeBSD list must contain NO Linux-specific RTL unit — the whole point
    of the per-target swap. }
  U := BuildRTLUnitList(True, osFreeBSD);
  try
    AssertFalse('no linux layout',
      ListContains(U, 'rtl.platform.layout.linux'));
    AssertFalse('no linux start',
      ListContains(U, 'runtime.start.static.linux'));
    AssertFalse('no linux syscall leaf',
      ListContains(U, 'runtime.syscall.linux'));
    AssertFalse('no linux libc2',
      ListContains(U, 'runtime.libc2.linux'));
    AssertFalse('no linux static thread leaf',
      ListContains(U, 'runtime.thread.static.linux'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRTLUnits_Errno_LinuxDynamic_LibcVariant;
var
  U: TStringList;
begin
  { Dynamic (libc) Linux link: the __errno_location-reading variant is linked;
    the raw negative-errno variant is not. }
  U := BuildRTLUnitList(False, osLinux);
  try
    AssertTrue('libc errno leaf present',
      ListContains(U, 'runtime.errno.linux'));
    AssertFalse('no static errno leaf in dynamic mode',
      ListContains(U, 'runtime.errno.static.linux'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRTLUnits_Errno_LinuxStatic_StaticVariant;
var
  U: TStringList;
begin
  { --static Linux link: the raw negative-errno variant replaces the libc one
    (the raw syscall leaves return -errno; there is no errno variable). }
  U := BuildRTLUnitList(True, osLinux);
  try
    AssertTrue('static errno leaf present',
      ListContains(U, 'runtime.errno.static.linux'));
    AssertFalse('libc errno leaf dropped',
      ListContains(U, 'runtime.errno.linux'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRTLUnits_MacOSArm64_DarwinProfile;
var
  U: TStringList;
begin
  { macos-arm64: darwin OS leaves, arm64 CPU leaves, and NO start unit at
    all — LC_MAIN + dyld's libSystem glue call main directly and exit()
    its return, and the backend's _main already follows that contract. }
  U := BuildRTLUnitList(False, osMacOS, cpuArm64);
  try
    AssertTrue('darwin layout present',
      ListContains(U, 'rtl.platform.layout.darwin'));
    AssertTrue('darwin errno leaf present',
      ListContains(U, 'runtime.errno.darwin'));
    AssertTrue('atomics unit present (CPU picked via defines)',
      ListContains(U, 'runtime.atomic'));
    AssertTrue('setjmp unit present (CPU picked via defines)',
      ListContains(U, 'runtime.setjmp'));
    AssertFalse('no start unit under LC_MAIN',
      ListContains(U, 'runtime.start'));
    AssertFalse('no linux layout on darwin',
      ListContains(U, 'rtl.platform.layout.linux'));
    AssertFalse('no syscall leaf — libSystem only',
      ListContains(U, 'runtime.syscall.darwin'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRTLUnits_Windows_Profile;
var
  U: TStringList;
begin
  U := BuildRTLUnitList(False, osWindows);
  try
    AssertTrue('start', ListContains(U, 'runtime.start.windows'));
    AssertTrue('errno', ListContains(U, 'runtime.errno.windows'));
    AssertTrue('layout', ListContains(U, 'rtl.platform.layout.windows'));
    AssertTrue('adapter', ListContains(U, 'rtl.platform.windows'));
    AssertTrue('flat ABI', ListContains(U, 'rtl.platform.abi'));
    AssertTrue('kernel32 leaves', ListContains(U, 'runtime.syscall.windows'));
    AssertTrue('Winsock leaves', ListContains(U, 'runtime.net.windows'));
    AssertTrue('C stubs', ListContains(U, 'runtime.cstub'));
    AssertTrue('pthread leaf', ListContains(U, 'runtime.thread.windows'));
    AssertFalse('no POSIX adapter', ListContains(U, 'rtl.platform.posix'));
    AssertFalse('no Linux unit', ListContains(U, 'runtime.start.linux') or
      ListContains(U, 'rtl.platform.layout.linux'));
  finally
    U.Free();
  end;
end;

{ IO.Watch's flat _Watch* functions come from one unit per kernel
  mechanism; a program linked for one target must not carry another's (the
  inotify names do not exist on the BSDs, nor kqueue on Linux). }
procedure TBackendDriverContractTests.TestRTLUnits_WatchUnit_FollowsKernel;
const
  ALL: array[0..2] of string = ('rtl.platform.watch.inotify',
    'rtl.platform.watch.kqueue', 'rtl.platform.watch.windows');

  procedure Check(AStatic: Boolean; AOS: TTargetOS; const AWant: string);
  var
    U: TStringList;
    I: Int;
  begin
    U := BuildRTLUnitList(AStatic, AOS);
    try
      for I := 0 to 2 do
        AssertEquals(AWant + ' vs ' + ALL[I], ALL[I] = AWant,
          ListContains(U, ALL[I]));
    finally
      U.Free();
    end;
  end;

begin
  Check(False, osLinux, 'rtl.platform.watch.inotify');
  Check(True, osLinux, 'rtl.platform.watch.inotify');
  Check(False, osMacOS, 'rtl.platform.watch.kqueue');
  Check(True, osFreeBSD, 'rtl.platform.watch.kqueue');
  Check(False, osWindows, 'rtl.platform.watch.windows');
end;

procedure TBackendDriverContractTests.TestRTLUnits_Errno_FreeBSD_FollowsTarget;
var
  U: TStringList;
begin
  { The errno leaf follows the target OS on both profiles. }
  U := BuildRTLUnitList(False, osFreeBSD);
  try
    AssertTrue('freebsd libc errno leaf present',
      ListContains(U, 'runtime.errno.freebsd'));
    AssertFalse('no linux errno leaf on freebsd',
      ListContains(U, 'runtime.errno.linux'));
  finally
    U.Free();
  end;
  U := BuildRTLUnitList(True, osFreeBSD);
  try
    AssertTrue('freebsd static errno leaf present',
      ListContains(U, 'runtime.errno.static.freebsd'));
    AssertFalse('no freebsd libc errno leaf under --static',
      ListContains(U, 'runtime.errno.freebsd'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRegistry_NativeIsTheOnlyBackend;
var
  Names: TStringList;
  K: TBackendKind;
begin
  Names := RegisteredBackendNames();
  try
    AssertEquals('one registered backend', 1, Names.Count);
    AssertEquals('it is native', 'native', Names.Strings[0]);
  finally
    Names.Free();
  end;
  AssertTrue('native parses', ParseBackendName('native', K));
  AssertFalse('qbe is not a backend any more', ParseBackendName('qbe', K));
end;

procedure TBackendDriverContractTests.TestNative_SupportsLibrary_LinuxX86_64_True;
var
  T: TTargetDesc;
begin
  MakeTarget(osLinux, cpuX86_64, T);
  AssertTrue('native emits shared objects for an ELF target',
    GetDriver(bkNative).SupportsLibrary(T));
end;

procedure TBackendDriverContractTests.TestNative_SupportsLibrary_FreeBSDX86_64_True;
var
  T: TTargetDesc;
begin
  MakeTarget(osFreeBSD, cpuX86_64, T);
  AssertTrue('native emits shared objects for FreeBSD (also ELF)',
    GetDriver(bkNative).SupportsLibrary(T));
end;

procedure TBackendDriverContractTests.TestNative_SupportsLibrary_MacOSArm64_False;
var
  T: TTargetDesc;
begin
  { The gate that stops an ELF ET_DYN being written for a Mach-O target.
    Lift this only when __mod_init_func + LC_DYLD_INFO exports are emitted. }
  MakeTarget(osMacOS, cpuArm64, T);
  AssertFalse('native must refuse a library for a Mach-O target',
    GetDriver(bkNative).SupportsLibrary(T));
end;

procedure TBackendDriverContractTests.TestNative_AcceptInternal_ConsumesValue_SetsFlag;
var
  Opts: TBackendOpts;
  R: TOptionAccept;
begin
  Opts := TBackendOpts.Create();
  try
    R := GetDriver(bkNative).AcceptOption('--assembler', 'internal', Opts);
    AssertEquals('internal must consume a value', Ord(oaConsumedValue), Ord(R));
    AssertTrue('internal must set UseInternalAsm', Opts.UseInternalAsm);
    AssertFalse('internal is a valid value', Opts.AssemblerChoiceBad);
  finally
    Opts.Free();
  end;
end;

procedure TBackendDriverContractTests.TestNative_AcceptExternal_ConsumesValue_ClearsFlag;
var
  Opts: TBackendOpts;
  R: TOptionAccept;
begin
  Opts := TBackendOpts.Create();
  try
    R := GetDriver(bkNative).AcceptOption('--assembler', 'external', Opts);
    AssertEquals('external must consume a value', Ord(oaConsumedValue), Ord(R));
    AssertFalse('external must clear UseInternalAsm', Opts.UseInternalAsm);
    AssertFalse('external is a valid value', Opts.AssemblerChoiceBad);
  finally
    Opts.Free();
  end;
end;

procedure TBackendDriverContractTests.TestNative_AcceptBogus_ConsumesValue_FlagsBad;
var
  Opts: TBackendOpts;
  R: TOptionAccept;
begin
  Opts := TBackendOpts.Create();
  try
    { A bad value is still CONSUMED here; ValidateOptions rejects it later. }
    R := GetDriver(bkNative).AcceptOption('--assembler', 'bogus', Opts);
    AssertEquals('bogus must consume a value', Ord(oaConsumedValue), Ord(R));
    AssertTrue('bogus must be flagged bad', Opts.AssemblerChoiceBad);
  finally
    Opts.Free();
  end;
end;

procedure TBackendDriverContractTests.TestNative_AcceptUnknownFlag_Unknown;
var
  Opts: TBackendOpts;
begin
  Opts := TBackendOpts.Create();
  try
    AssertEquals('an unowned flag is oaUnknown', Ord(oaUnknown),
      Ord(GetDriver(bkNative).AcceptOption('--nope', '', Opts)));
  finally
    Opts.Free();
  end;
end;

procedure TBackendDriverContractTests.TestNative_Validate_BadValue_NonEmpty;
var
  Opts: TBackendOpts;
begin
  Opts := TBackendOpts.Create();
  try
    GetDriver(bkNative).AcceptOption('--assembler', 'bogus', Opts);
    AssertTrue('bad --assembler must produce a diagnostic',
      GetDriver(bkNative).ValidateOptions(Opts) <> '');
  finally
    Opts.Free();
  end;
end;

procedure TBackendDriverContractTests.TestNative_Validate_GoodValue_Empty;
var
  Opts: TBackendOpts;
begin
  Opts := TBackendOpts.Create();
  try
    GetDriver(bkNative).AcceptOption('--assembler', 'internal', Opts);
    AssertEquals('valid --assembler must validate clean', '',
      GetDriver(bkNative).ValidateOptions(Opts));
  finally
    Opts.Free();
  end;
end;

procedure TBackendDriverContractTests.TestNative_DescribeOptions_MentionsAssembler;
var
  Lines: TStringList;
  I: Int;
  Found: Boolean;
begin
  Lines := TStringList.Create();
  try
    GetDriver(bkNative).DescribeOptions(Lines);
    Found := False;
    for I := 0 to Lines.Count - 1 do
      if Pos('--assembler', Lines.Strings[I]) >= 0 then
        Found := True;
    AssertTrue('native DescribeOptions must mention --assembler', Found);
  finally
    Lines.Free();
  end;
end;

procedure TBackendDriverContractTests.TestFormatFlagLine_Indents_And_Pads;
var
  Line: string;
begin
  Line := FormatFlagLine('--x <v>', 'a description');
  { Two-space indent, flag, then the description after column padding. }
  AssertEquals('must start with two-space indent', '  ', Copy(Line, 0, 2));
  AssertTrue('must contain the flag', Pos('--x <v>', Line) >= 0);
  AssertTrue('must contain the description', Pos('a description', Line) >= 0);
  AssertTrue('description must come after the flag',
    Pos('a description', Line) > Pos('--x <v>', Line));
end;

{ ---- RTL object-cache keying (BUG-20260726) ---- }

procedure TBackendDriverContractTests.TestRTLCacheDir_IsCompilerKeyed_NotTargetOnly;
var
  T: TTargetDesc;
  Dir, Leaf, Key: string;
  I, Dash, Slash: Int;
  C: Int;
begin
  { The regression this pins: the directory used to end at the bare target name
    ('.../rtl/macos-arm64'), so two different compilers shared one cache and
    mtime could not tell them apart.  It must now carry a compiler-identity
    suffix. }
  MakeTarget(osMacOS, cpuArm64, T);
  Dir := RTLObjectCacheDir(T);
  Slash := -1;
  for I := 0 to Length(Dir) - 1 do
    if StrAt(Dir, I) = 47 then   { 47 = '/' }
      Slash := I;
  AssertTrue('cache dir must be a path', Slash >= 0);
  Leaf := Copy(Dir, Slash + 1, Length(Dir) - Slash - 1);
  AssertTrue('cache leaf must not be the bare target name (got ''' + Leaf +
    ''') — a target-only key is exactly BUG-20260726',
    Leaf <> 'macos-arm64');
  AssertTrue('cache leaf must still name the target for legibility, got ''' +
    Leaf + '''', Pos('macos-arm64-', Leaf) = 0);

  { ...and the suffix must be the hex key, not some other decoration. }
  Dash := -1;
  for I := 0 to Length(Leaf) - 1 do
    if StrAt(Leaf, I) = 45 then   { 45 = '-' }
      Dash := I;
  AssertTrue('leaf must have a ''-''-separated suffix', Dash > 0);
  Key := Copy(Leaf, Dash + 1, Length(Leaf) - Dash - 1);
  AssertEquals('compiler key length', 12, Length(Key));
  for I := 0 to Length(Key) - 1 do
  begin
    C := StrAt(Key, I);
    AssertTrue('compiler key must be lowercase hex, got ''' + Key + '''',
      ((C >= 48) and (C <= 57)) or ((C >= 97) and (C <= 102)));
  end;
end;

procedure TBackendDriverContractTests.TestRTLCacheDir_DiffersPerTarget;
var
  TMac, TLinux: TTargetDesc;
begin
  { The original target-keying invariant still holds: one compiler must not
    hand a macos-arm64 link the Linux objects. }
  MakeTarget(osMacOS, cpuArm64, TMac);
  MakeTarget(osLinux, cpuX86_64, TLinux);
  AssertTrue('per-target caches must stay distinct',
    RTLObjectCacheDir(TMac) <> RTLObjectCacheDir(TLinux));
end;

procedure TBackendDriverContractTests.TestRTLCacheDir_StableAcrossCalls;
var
  T: TTargetDesc;
begin
  { Warm-cache reuse depends on this: the key is derived from the running
    binary, so it must be identical for every call within one process (and,
    because stage-2 and stage-3 are byte-identical, across a fixpoint too). }
  MakeTarget(osMacOS, cpuArm64, T);
  AssertEquals('cache dir must be stable within a process',
    RTLObjectCacheDir(T), RTLObjectCacheDir(T));
end;

procedure TBackendDriverContractTests.TestNewestRTLSourceAge_IsTheMaximumOverTheSet;
var
  Dir: string;
  Units: TStringList;
begin
  Dir := IncludeTrailingPathDelimiter(GetTempDir()) + 'blz_rtlage_' +
         IntToStr(FAgeCounter) + '/';
  FAgeCounter := FAgeCounter + 1;
  ForceDirectories(Dir);
  WriteFile(Dir + 'older_a.pas', 'unit older_a; end.');
  WriteFile(Dir + 'older_b.pas', 'unit older_b; end.');
  { mtime granularity is a whole second on some filesystems, so the two
    generations have to be more than a second apart to be distinguishable. }
  Sleep(1100);
  WriteFile(Dir + 'newer_c.pas', 'unit newer_c; end.');
  WriteFile(Dir + 'outside_z.pas', 'unit outside_z; end.');

  Units := TStringList.Create();
  try
    Units.Add('older_a');
    Units.Add('older_b');
    Units.Add('newer_c');
    AssertEquals('the newest member of the set wins',
      FileAge(Dir + 'newer_c.pas'), NewestRTLSourceAge(Dir, Units));

    { Drop the newest member: the answer must fall back to the older pair, which
      also proves outside_z.pas — newer still, but not listed — is not counted. }
    Units.Delete(2);
    AssertEquals('only listed units count',
      FileAge(Dir + 'older_b.pas'), NewestRTLSourceAge(Dir, Units));
    AssertTrue('an unlisted newer file must not raise the threshold',
      NewestRTLSourceAge(Dir, Units) < FileAge(Dir + 'outside_z.pas'));
  finally
    Units.Free();
  end;
end;

procedure TBackendDriverContractTests.TestNewestRTLSourceAge_MissingSourceDoesNotWin;
var
  Dir: string;
  Units: TStringList;
begin
  { A missing source ages -1.  It must not become the threshold, or every
    cached object would look current and nothing would ever rebuild — the
    exact failure this guard exists to prevent. }
  Dir := IncludeTrailingPathDelimiter(GetTempDir()) + 'blz_rtlage_' +
         IntToStr(FAgeCounter) + '/';
  FAgeCounter := FAgeCounter + 1;
  ForceDirectories(Dir);
  WriteFile(Dir + 'present.pas', 'unit present; end.');

  Units := TStringList.Create();
  try
    Units.Add('no_such_unit');
    Units.Add('present');
    AssertEquals('a missing source is skipped, not taken as the newest',
      FileAge(Dir + 'present.pas'), NewestRTLSourceAge(Dir, Units));
  finally
    Units.Free();
  end;
end;

{ The soname table moved from the driver to the target toolkit (Windows M0);
  these tests keep their original assertions through it. }
function LinkLibSoname(const ALibName: string;
  const ATarget: TTargetDesc): string;
begin
  Result := ResolveToolkit(ATarget).LibraryImageName(ALibName);
end;

procedure TBackendDriverContractTests.TestLinkLibSoname_Linux_GlibcSonames;
var
  T: TTargetDesc;
begin
  MakeTarget(osLinux, cpuX86_64, T);
  AssertEquals('linux libc',    'libc.so.6',       LinkLibSoname('c', T));
  AssertEquals('linux libm',    'libm.so.6',       LinkLibSoname('m', T));
  AssertEquals('linux pthread', 'libpthread.so.0', LinkLibSoname('pthread', T));
  AssertEquals('linux libdl',   'libdl.so.2',      LinkLibSoname('dl', T));
  AssertEquals('linux librt',   'librt.so.1',      LinkLibSoname('rt', T));
end;

procedure TBackendDriverContractTests.TestLinkLibSoname_FreeBSD_UsesLibthrAndSo7;
var
  T: TTargetDesc;
begin
  MakeTarget(osFreeBSD, cpuX86_64, T);
  AssertEquals('freebsd libc', 'libc.so.7', LinkLibSoname('c', T));
  AssertEquals('freebsd libm', 'libm.so.5', LinkLibSoname('m', T));
  { FreeBSD's threads live in libthr; there is no libpthread.so.N to load.
    Naming libpthread here is an unresolvable DT_NEEDED at exec time. }
  AssertEquals('freebsd pthread maps to libthr', 'libthr.so.3',
    LinkLibSoname('pthread', T));
  { dlopen/dlsym are in libc on FreeBSD — there is no separate libdl. }
  AssertEquals('freebsd dl folds into libc', 'libc.so.7',
    LinkLibSoname('dl', T));
  { The POSIX realtime routines are likewise in libc on FreeBSD. }
  AssertEquals('freebsd rt folds into libc', 'libc.so.7',
    LinkLibSoname('rt', T));
end;

procedure TBackendDriverContractTests.TestLinkLibSoname_UnknownLib_FallsBackToDevSymlink;
var
  TL, TF: TTargetDesc;
begin
  { A third-party lib (X11, ncurses, ssl) has no entry in the table; both
    targets fall back to the unversioned dev-symlink name, matching -l<name>.
    On a native link ResolveLibNeeded reads the real DT_SONAME instead. }
  MakeTarget(osLinux, cpuX86_64, TL);
  MakeTarget(osFreeBSD, cpuX86_64, TF);
  AssertEquals('linux X11 fallback',   'libX11.so', LinkLibSoname('X11', TL));
  AssertEquals('freebsd X11 fallback', 'libX11.so', LinkLibSoname('X11', TF));
end;

procedure TBackendDriverContractTests.TestRTLUnits_LinuxDynamic_UsesLinuxStart;
var
  U: TStringList;
begin
  U := BuildRTLUnitList(False, osLinux);
  try
    AssertTrue('dynamic linux start leaf',
      ListContains(U, 'runtime.start.linux'));
    AssertTrue('freebsd start must not appear',
      not ListContains(U, 'runtime.start.freebsd'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRTLUnits_FreeBSDDynamic_UsesFreeBSDStart;
var
  U: TStringList;
begin
  U := BuildRTLUnitList(False, osFreeBSD);
  try
    AssertTrue('dynamic freebsd start leaf',
      ListContains(U, 'runtime.start.freebsd'));
    { Linking the Linux start into a FreeBSD binary leaves an unresolvable
      __libc_start_main in .dynsym — the loader fails at exec time. }
    AssertTrue('linux start must not appear',
      not ListContains(U, 'runtime.start.linux'));
    { rtld and libthr own TLS on a dynamic binary, so the static profile's
      sysarch-based start (and its kernel leaf) must stay out. }
    AssertTrue('static start must not appear',
      not ListContains(U, 'runtime.start.static.freebsd'));
    AssertTrue('kernel syscall leaf must not appear',
      not ListContains(U, 'runtime.syscall.freebsd'));
  finally
    U.Free();
  end;
end;

procedure TBackendDriverContractTests.TestRTLUnits_Dynamic_NeverUsesSharedStart;
var
  U: TStringList;
begin
  { The OS-agnostic 'runtime.start' is gone; nothing may still select it. }
  U := BuildRTLUnitList(False, osLinux);
  try
    AssertTrue('no OS-agnostic start on linux',
      not ListContains(U, 'runtime.start'));
  finally
    U.Free();
  end;
  U := BuildRTLUnitList(False, osFreeBSD);
  try
    AssertTrue('no OS-agnostic start on freebsd',
      not ListContains(U, 'runtime.start'));
  finally
    U.Free();
  end;
end;

{ ---- Compiler-emitted symbol classifier ---- }

procedure TBackendDriverContractTests.TestCompilerSym_MetadataPrefixes_AreOurs;
begin
  { The six prefixes all three backends emit for class/interface metadata.
    The real case that motivated the guard is the first one: a generic
    interface instance whose typeinfo definition went out unmangled. }
  AssertTrue('typeinfo. is ours',
    IsCompilerEmittedSymbol('typeinfo.IMap.1string.2TList.1TPosting.3.3'));
  AssertTrue('vtable. is ours',   IsCompilerEmittedSymbol('vtable.TFoo'));
  AssertTrue('itab. is ours',     IsCompilerEmittedSymbol('itab.TFoo.IBar'));
  AssertTrue('impllist. is ours', IsCompilerEmittedSymbol('impllist.TFoo'));
  AssertTrue('__cn. is ours',     IsCompilerEmittedSymbol('__cn.TFoo'));
  AssertTrue('__mn. is ours',     IsCompilerEmittedSymbol('__mn.TFoo_Bar'));
  AssertTrue('_FieldCleanup. is ours',
    IsCompilerEmittedSymbol('_FieldCleanup.TFoo'));
  { nothing but the RTL defines these }
  AssertTrue('an RTL symbol',
    IsCompilerEmittedSymbol('runtime.str.0.WriteDecimal'));
  AssertTrue('a reserved RTL name', IsCompilerEmittedSymbol('_StringRelease'));
end;

procedure TBackendDriverContractTests.TestCompilerSym_CBindings_AreNotOurs;
begin
  { Genuine C symbols must stay on the ordinary path, where a freestanding
    link may legitimately fall back to dynamic+libc.  These are exactly the
    names a socket server / process launcher binds. }
  AssertFalse('socket is a C binding',  IsCompilerEmittedSymbol('socket'));
  AssertFalse('write is a C binding',   IsCompilerEmittedSymbol('write'));
  AssertFalse('getenv is a C binding',  IsCompilerEmittedSymbol('getenv'));
  AssertFalse('__libc_start1 is libc',
    IsCompilerEmittedSymbol('__libc_start1'));
  AssertFalse('__cxa_atexit is libc',
    IsCompilerEmittedSymbol('__cxa_atexit'));
  { A name that merely CONTAINS a prefix is not one of ours. }
  AssertFalse('prefix must be at the start',
    IsCompilerEmittedSymbol('my_typeinfo.helper'));
end;

procedure TBackendDriverContractTests.TestCompilerSym_BarePrefixWithoutSuffix_IsNotOurs;
begin
  { A bare prefix names nothing — the classifier requires a symbol AFTER it,
    so a hypothetical C function called exactly 'itab.' is not misread as
    ours and misreported as an internal error. }
  AssertFalse('bare typeinfo. has no subject',
    IsCompilerEmittedSymbol('typeinfo.'));
  AssertFalse('bare itab. has no subject', IsCompilerEmittedSymbol('itab.'));
end;

{ ---- Registration ---- }

procedure TBackendDriverContractTests.TestRTLCacheDir_IsSourceKeyed;
var
  Base, DirA, DirB, DirC: string;
  Units: TStringList;
  T: TTargetDesc;
  KA, KB, KC: string;
begin
  { BUG-20261014-rtl-objcache-keyed-by-compiler-only: one compile with
    --rtl-src at another (newer-mtime) tree poisoned the cache, and every
    later compile linked that tree's objects.  The key now follows what the
    sources SAY, not where they live or how old they are. }
  Base := IncludeTrailingPathDelimiter(GetTempDir()) + 'blz_rtlkey_' +
          IntToStr(FAgeCounter) + '/';
  FAgeCounter := FAgeCounter + 1;
  DirA := Base + 'a/';
  DirB := Base + 'b/';
  DirC := Base + 'c/';
  ForceDirectories(DirA);
  ForceDirectories(DirB);
  ForceDirectories(DirC);
  WriteFile(DirA + 'u1.pas', 'unit u1; procedure P; begin end; end.');
  WriteFile(DirA + 'u2.pas', 'unit u2; end.');
  WriteFile(DirB + 'u1.pas', 'unit u1; procedure Q; begin end; end.');
  WriteFile(DirB + 'u2.pas', 'unit u2; end.');
  WriteFile(DirC + 'u1.pas', 'unit u1; procedure P; begin end; end.');
  WriteFile(DirC + 'u2.pas', 'unit u2; end.');
  Units := TStringList.Create();
  try
    Units.Add('u1');
    Units.Add('u2');
    KA := RTLSourceKey(DirA, Units);
    KB := RTLSourceKey(DirB, Units);
    KC := RTLSourceKey(DirC, Units);
  finally
    Units.Free();
  end;
  AssertEquals('source key length', 12, Length(KA));
  AssertTrue('different sources, different key', KA <> KB);
  AssertEquals('same sources in another tree, same key', KA, KC);
  MakeTarget(osMacOS, cpuArm64, T);
  AssertTrue('different sources, different cache dir',
    RTLObjectCacheDir(T, KA) <> RTLObjectCacheDir(T, KB));
end;

initialization
  RegisterTest(TBackendDriverContractTests);

end.
