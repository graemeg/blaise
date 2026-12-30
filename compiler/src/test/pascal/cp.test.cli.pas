{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.cli;

{ CLI-level end-to-end tests for the compiler driver front-end.

  These shell out to the compiler binary and assert on stdout/stderr and
  exit codes.  They cover behaviour the IR-only / unit harness cannot see:

    * FPC-style CLI removal (Step 0): the old -iV/-iTP/-iTO info probe and
      single-dash FPC flags are gone; the binary is double-dash-only now.

    * Driver option contract surfacing (Steps 2-5): --assembler value
      validation, and that ValidateOptions fires even in stdout-only modes
      (--emit-asm).  These prove the
      drain -> ValidateOptions -> error -> exit-1 wiring in Blaise.pas,
      which is not unit-testable (ParseArgs is a non-exported program
      local). }

interface

uses
  SysUtils, Classes, Process, blaise.testing,
  blaise.codegen.target,   { TargetImageIsElf / HostTarget: link-mode gating }
  blaise.pereader, blaise.pewriter, blaise.machoreader, blaise.machowriter,
  uStrCompat;

type
  { Invokes the compiler binary directly and inspects the CLI contract. }
  TCLIContractTests = class(TTestCase)
  private
    FCompiler: string;
    { Run a /bin/sh script; capture combined stdout+stderr. }
    function RunShell(const AScript: string; out ACombined: string): Int;
    { Lay out an install directory under a fresh scratch root: <root>inst/
      holds the compiler and a blaise.cfg, <root>work/ a hello program and
      <root>home/ is empty.  Returns <root>. }
    function MakeInstall(const ATag: string): string;
    FRTLPath: string;
    FStdlibPath: string;
    FScratch: string;
    FCounter: Int;
    function ProjectRoot: string;
    function CompilerAvailable: Boolean;
    { True when the host links ELF executables (Linux, FreeBSD).  The link-mode
      policy (AUTO / --static / --dynamic) applies only there: macOS always
      links dynamically against libSystem and rejects --static. }
    function ElfHost: Boolean;
    { Run the compiler with the given args; capture combined stdout+stderr. }
    function RunCompiler(const AArgs: array of string;
      out ACombined: string): Int;
    function WriteScratchSource(const ASrc: string): string;
    { Run a produced binary, capturing stdout/stderr; returns its exit code. }
    function RunBinary(const AExe: string; out ACombined: string): Int;
    { `readelf -dW <exe>` output — the DT_NEEDED lines reveal which shared libs
      the binary links.  Empty string if readelf is unavailable. }
    function ReadelfDynamic(const AExe: string): string;
    { Compile ASrc with the given backend (empty = the default), link against
      the full RTL, run it, and report stdout + exit code.  Used for features
      that need stdlib units loaded + linked, which the in-process e2e harness
      cannot do. }
    function CompileRunFull(const ASrc, ABackend: string;
      out AStdout: string; out AExitCode: Int): Boolean;
  protected
    procedure SetUp; override;
  published
    { the threads of an incremental build share the address space that
      'ulimit -v' allows: each asking for the compiler's full stack left
      none for the others, or for the heap }
    procedure TestLimitedAddressSpace_Compiles;
    { ---- Step 0: FPC CLI removal ---- }
    procedure TestHelpStillWorks;
    { --version prints the version banner and exits 0, without asking for
      --source (discussion #277). }
    procedure TestVersionFlag;
    { The banner's copyright line covers the whole compiler, which holds
      contributors' work, so it names them as well as the project's author. }
    procedure TestVersionFlag_CopyrightNamesContributors;
    { windows-x86_64 from the command line: an output name without an
      extension gets .exe, the image is a console PE32+ executable that
      imports kernel32, and the options a PE image cannot honour are
      refused. }
    procedure TestWindows_OutputGetsExeAndIsPe;
    procedure TestWindows_PthreadBindings_ImportNoDll;
    procedure TestWindows_OpenSSLBindings_ImportVersionedDlls;
    { Net.Tls.Provider loads OpenSSL on first use, so a program using it
      starts without OpenSSL installed. }
    procedure TestWindows_TlsProvider_ImportsNoOpenSSL;
    procedure TestHost_TlsProvider_LoadsNoOpenSSLAtStart;
    procedure TestWindows_ExceptionDirectory_CoversBlaiseFrames;
    procedure TestWindows_StaticRefused;
    procedure TestWindows_ExternalToolsRefused;
    { Apple's ld refused the unaligned pointers of the OPDF records }
    procedure TestExternalLinker_DebugOpdf;
    { --check: parse and analyse only (no output file, no toolchain);
      --diagnostics=json: one JSON object per line. }
    procedure TestCheck_CleanSourceSucceedsSilently;
    procedure TestCheck_SemanticErrorAsJson;
    procedure TestCheck_ParseErrorAsJson;
    procedure TestCheck_WarningAsJson;
    procedure TestCheck_TextDiagnosticsByDefault;
    procedure TestCheck_UnitWritesNothing;
    { A unit compiled as the top level loads its implementation's uses. }
    procedure TestCheck_UnterminatedString;
    procedure TestCheck_UnitWithImplementationUses;
    { --emit-xref FILE: each plain identifier use and its declaration. }
    procedure TestEmitXref_PlainNames;
    procedure TestEmitXref_InheritedPropertyAndExit;
    procedure TestEmitXref_Members;
    { A member of a type from a unit the file does not use names that
      unit; a default argument's names are not recorded at the call. }
    procedure TestEmitXref_MemberOfIndirectUnit;
    procedure TestEmitXref_DefaultArgumentNotAtCall;
    { O.Items[I] with a field Items whose type's default property is also
      Items: the name written is the field. }
    procedure TestEmitXref_FieldNamedAsDefaultProperty;
    { --emit-tokens FILE: the lexer's tokens for the source, as the parser
      sees them (inactive conditional branches left out). }
    procedure TestEmitTokens;
    procedure TestNormalCompileStillWorks;
    procedure TestFPCVersionProbeGone;
    { ---- Steps 2-5: driver option contract surfacing through the CLI ----
      These prove the drain -> ValidateOptions -> error -> exit-1 wiring in
      Blaise.pas, which is not unit-testable (ParseArgs is a non-exported
      program local). }
    procedure TestAssemblerInternalAccepted;
    procedure TestAssemblerBogusRejected;          { ValidateOptions surfaces }
    procedure TestEmitAsmStillValidatesAssembler;  { addendum 1: validate runs in stdout mode }
    procedure TestAssemblerLineInHelp;             { DescribeOptions drives --help }
    { ---- the QBE backend was removed in v0.15.0 ----
      --backend qbe and --emit-ir (which printed QBE IR) are hard errors that
      name the release and the replacement, not a generic unknown flag. }
    procedure TestBackendQbe_Removed_Rejected;
    procedure TestEmitIr_Removed_Rejected;
    { ---- external 'lib' propagates a -l<name> to the real link command ---- }
    { A program declaring `external 'lib'` for a NON-EXISTENT library must fail
      the link with the linker's "cannot find -l<lib>" — which only happens if
      the driver actually emitted -l<lib>.  The e2e harness can't test this (it
      links with a hardcoded `cc ... -lm -lpthread` and never calls
      LinkViaToolchain), so this drives the real compiler binary end to end. }
    procedure TestExternalLib_MissingLib_FailsLink_Native;
    { ---- demand-driven link libs: no libm, and -lpthread only on demand ---- }
    { Float math lowers to the pure-Pascal runtime.math, so libm is never
      linked.  libpthread flows from
      runtime.thread's `external 'pthread'` — only when threads are used — and
      is a DT_NEEDED on the dynamic path, absent on --static/freestanding. }
    procedure TestLibm_FloatMath_NoLibm;
    procedure TestLibm_NoFloatMath_NoLibm;
    procedure TestPthread_NativeThreads_LinksLibpthread;
    { AUTO link mode (docs/toolchain-independence.adoc): freestanding when no
      C libraries/symbols are bound, dynamic+libc with a note otherwise. }
    procedure TestLinkAuto_PureProgram_Freestanding;
    procedure TestLinkAuto_ExternalLib_DynamicWithNote;
    procedure TestLinkAuto_BareLibcSymbol_FallsBackWithNote;
    procedure TestLinkStatic_ExternalLib_Errors;
    procedure TestLinkStatic_UnresolvedSymbol_Errors;
    procedure TestLinkDynamic_Flag_ForcesDynamic;
    { a unit-path from blaise.cfg is a FALLBACK: an explicit --unit-path is
      searched first.  The config's paths were put ahead of it, so a stale
      stdlib in ~/.blaise.cfg shadowed a worktree's own (and the dev-layout
      config shadowed the compiler sources when building the TestRunner). }
    procedure TestConfigUnitPath_DoesNotShadowCliUnitPath;
    { The auto-dynamic binary must RUN, not merely link.  Everything the
      dynamic profile changes — the PIE container, PT_INTERP, the per-OS entry
      unit's hand-off into libc, the crt-owned exports the loader resolves
      against us — only fails at exec time, so shape assertions on their own
      let a non-starting binary pass.  Both bugs found bringing FreeBSD up
      (PT_LOADs sharing a page; a .hash built with a truncated ELF hash)
      produced a perfectly well-formed image that died before main. }
    procedure TestLinkAuto_ExternalLib_BinaryRuns;
    procedure TestPthread_StaticThreads_NoNeeded;
    { GetCPUCount must answer with a CPU COUNT, on both link profiles.  It asks
      sysconf for the online-processor name, and that name is numbered per OS —
      84 on Linux, 58 on FreeBSD, where 84 is _SC_THREAD_CPUTIME and answers
      200112 instead of failing.  A `GetCPUCount() > 0` assertion cannot tell
      the two apart, so this one bounds the answer; the fiber pool sizes its
      worker set from it, so a wrong answer means 200112 threads. }
    procedure TestGetCPUCount_IsAPlausibleCount;
    { TThread.StackSize and ThreadStackRemaining on both link profiles: the
      freestanding one has thread leaves of its own, which the stdlib suite
      (linked against libc) never runs. }
    procedure TestThreadStack_SizeAndRemaining_BothProfiles;
    { ---- GH #188: internal linker resolves a -l<name> whose lib<name>.so is a
           GNU ld linker script (INPUT/GROUP) to the real versioned SONAME(s),
           not the bare (unmappable) linker-script filename. ---- }
    procedure TestLinkerScriptLib_ResolvesToVersionedSoname_Native;
    { ---- div/mod by zero raises a catchable EDivByZero (needs stdlib) ---- }
    procedure TestDivByZeroCaught_Native;
    procedure TestModByZeroCaught_Native;
    { ---- a bare --output (no directory part) must not anchor per-unit
           .o/.bif artefacts at the filesystem root ---- }
    procedure TestBareOutput_UnitArtefacts_NotWrittenToRoot;
    { ---- BLAISE_BACKEND environment variable ----
      Backend precedence is: an explicit --backend flag first, then the
      BLAISE_BACKEND env var, then the compiled-in default (native).  Observed
      through the native driver's --assembler flag, which only a native
      selection accepts. }
    procedure TestBackendEnv_Native_AcceptsNativeOnlyFlag;
    procedure TestBackendEnv_InvalidValue_WarnsAndFallsBack;
    { a `with` statement fails the compile with the "recognise, reject,
      explain" message, its position and file (discussion #230: it was
      "Bare reference to 'with' requires () for a call") }
    procedure TestWithStatement_RejectedWithExplanation;
    { GH #215: a unit routine implemented with other parameter types than
      its interface declaration fails the compile, naming both lists (only
      the parameter count was compared: a Byte implementation read the
      caller's Integer 300 as 300) }
    procedure TestUnitImplMismatch_RejectedWithBothLists;
    { ---- an installed compiler finds itself (GH #251, discussion #245) ----
      Each test lays out an install directory -- a copy of the compiler and a
      blaise.cfg naming the RTL and stdlib sources -- and runs it from a
      scratch working directory with an empty $HOME. }
    procedure TestInstall_RunViaPath_FindsConfigAndCache;
    procedure TestInstall_RunViaSymlink_UsesTheInstallDir;
    procedure TestInstall_ReadOnlyInstall_CachesUnderHome;
    procedure TestInstall_RtlCacheFlag_PlacesTheCache;
    procedure TestInstall_RtlCacheEnv_PlacesTheCache;
    { --print-unit-paths: the directories the unit loader searches, in
      order, for tools that look up a unit's source as the compiler would. }
    procedure TestPrintUnitPaths_FlagsThenConfigThenRtl;
  end;

implementation

{ Print the "tests skipped" note at most once per suite run, so a CI
  environment that lacks the compiler binary surfaces the skip loudly
  instead of silently reporting green with ~12 ignored tests. }
var
  GCLISkipNoted: Boolean = False;

{ Validity-probe cache for the compiler under test.  Running the contract
  tests against a stale or broken binary produces a cascade of cryptic
  failures that look like regressions but are not.  We probe the binary once
  (compile+run a trivial program) and, if it does not behave, skip the suite
  with an actionable message instead of failing.
  0 = not probed, 1 = good, 2 = bad. }
var
  GCLIProbeState: Int32 = 0;

{ ---- helpers ---- }

function TCLIContractTests.ProjectRoot: string;
var
  Dir, Parent: string;
  Steps: Int;
begin
  Result := GetEnvironmentVariable('BLAISE_PROJECT_ROOT');
  if Result <> '' then
  begin
    Result := IncludeTrailingPathDelimiter(Result);
    Exit;
  end;
  Dir := GetCurrentDir();
  for Steps := 0 to 5 do
  begin
    if DirectoryExists(IncludeTrailingPathDelimiter(Dir) + 'compiler/src/main/pascal') and
       DirectoryExists(IncludeTrailingPathDelimiter(Dir) + 'runtime') then
    begin
      Result := IncludeTrailingPathDelimiter(Dir);
      Exit;
    end;
    Parent := ExtractFileDir(Dir);
    if (Parent = '') or (Parent = Dir) then Break;
    Dir := Parent;
  end;
  Result := IncludeTrailingPathDelimiter(GetCurrentDir());
end;

procedure TCLIContractTests.SetUp;
begin
  inherited SetUp();
  { The compiler the suite drives: $BLAISE_TEST_COMPILER, else the tree's own
    compiler/target/blaise (the binary the e2e harness drives too). }
  FCompiler := GetEnvironmentVariable('BLAISE_TEST_COMPILER');
  if FCompiler = '' then
    FCompiler := ProjectRoot() + 'compiler/target/blaise';
  FRTLPath := ProjectRoot() + 'compiler/src/main/pascal';
  FStdlibPath := ProjectRoot() + 'stdlib/src/main/pascal';
  FScratch := ProjectRoot() + 'compiler/target/cli_scratch/';
  ForceDirectories(FScratch);
  FCounter := 0;
end;

function TCLIContractTests.ElfHost: Boolean;
begin
  Result := TargetImageIsElf(HostTarget());
end;

function TCLIContractTests.CompilerAvailable: Boolean;
var
  Out_: string;
  EC: Int;
begin
  { The compiler binary source-builds the RTL itself (no blaise_rtl.a); only
    the binary and the RTL source need to be present. }
  Result := FileExists(FCompiler)
        and FileExists(FRTLPath + '/runtime.arc.pas');
  if (not Result) and (not GCLISkipNoted) then
  begin
    GCLISkipNoted := True;
    WriteLn(StdErr, 'note: TCLIContractTests skipped — compiler binary "',
            FCompiler, '" or RTL source not found ',
            '(set BLAISE_TEST_COMPILER to a blaise binary to run them)');
    Exit;
  end;
  if not Result then Exit;

  { Validity probe: a stale fallback binary would otherwise turn into a cascade
    of cryptic failures.  Probe once; on a bad probe, treat as unavailable. }
  if GCLIProbeState = 0 then
  begin
    if CompileRunFull('program p; begin WriteLn(42); end.', 'native', Out_, EC)
       and (EC = 0) and (Pos('42', Out_) >= 0) then
      GCLIProbeState := 1
    else
    begin
      GCLIProbeState := 2;
      WriteLn(StdErr, 'note: TCLIContractTests skipped — compiler binary "',
              FCompiler, '" is stale/broken (probe program did not run); ',
              'rebuild it or set BLAISE_TEST_COMPILER to a current blaise binary.');
    end;
  end;
  Result := GCLIProbeState = 1;
end;

function TCLIContractTests.RunCompiler(const AArgs: array of string;
  out ACombined: string): Int;
var
  Proc: TProcess;
  I: Int;
  Chunk: string;
begin
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := FCompiler;
    for I := 0 to High(AArgs) do
      Proc.Parameters.Add(AArgs[I]);
    { The posix process shim already redirects the child's stderr into the
      same pipe as stdout (dup2(pipe,2) in rtl.platform.posix), so a
      diagnostic printed to StdErr is visible in ReadOutput below. }
    Proc.Execute();
    ACombined := '';
    repeat
      Chunk := Proc.ReadOutput();
      ACombined := ACombined + Chunk;
    until (Chunk = '') and not Proc.Running;
    Proc.WaitOnExit();
    Result := Proc.ExitCode;
  finally
    Proc.Free();
  end;
end;

function TCLIContractTests.WriteScratchSource(const ASrc: string): string;
begin
  FCounter := FCounter + 1;
  Result := FScratch + 'cli_' + IntToStr(FCounter) + '.pas';
  WriteFile(Result, ASrc);
end;

{ ---- Step 0: FPC CLI removal ---- }

{ ---- windows-x86_64 ---- }

procedure TCLIContractTests.TestWindows_OutputGetsExeAndIsPe;
var
  Src, Out_, Exe: string;
  EC, I: Int;
  Img: TPeImage;
  Kernel32: Boolean;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program winhello;' + LineEnding + 'begin' +
    LineEnding + '  WriteLn(''hi'')' + LineEnding + 'end.');
  Exe := FScratch + 'winhello';
  DeleteFile(Exe + '.exe');
  EC := RunCompiler(['--source', Src, '--target', 'windows-x86_64',
    '--output', Exe, '--rtl-src', FRTLPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  AssertTrue('.exe appended', FileExists(Exe + '.exe'));
  AssertFalse('no extensionless output', FileExists(Exe));
  Img := ReadPeImageFile(Exe + '.exe');
  try
    AssertEquals('x86-64', $8664, Img.Machine);
    AssertEquals('console', PeSubsystemConsole, Img.Subsystem);
    Kernel32 := False;
    for I := 0 to Img.Imports.Count - 1 do
      if Img.Imports[I].Dll = 'kernel32.dll' then
        Kernel32 := True;
    AssertTrue('imports kernel32.dll', Kernel32);
    { The RTL loads bcrypt and ws2_32 when first asked, so a program that
      needs neither imports neither. }
    for I := 0 to Img.Imports.Count - 1 do
      AssertEquals('only kernel32 is imported', 'kernel32.dll',
        LowerCase(Img.Imports[I].Dll));
    AssertFalse('no pthread DLL: the leaf defines those',
      Pos('pthread', LowerCase(Img.Imports[0].Dll)) >= 0);
  finally
    Img.Free();
  end;
end;

{ The stdlib binds the pthread names with `external 'pthread'` (async.io's
  DNS helper thread uses pthread_create and pthread_detach).  On Windows the
  RTL's runtime.thread.windows supplies every one of them as a C entry, so
  the image imports no pthread DLL -- one it lacked was imported from
  pthread.dll, and the program died at load with STATUS_DLL_NOT_FOUND. }
procedure TCLIContractTests.TestWindows_PthreadBindings_ImportNoDll;
var
  Src, Out_, Exe: string;
  EC, I: Int;
  Img: TPeImage;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program winpth;' + LineEnding +
    'function pthread_create(T, A, F, P: Pointer): Int32;' + LineEnding +
    '  external ''pthread'' name ''pthread_create'';' + LineEnding +
    'function pthread_detach(T: Int64): Int32;' + LineEnding +
    '  external ''pthread'' name ''pthread_detach'';' + LineEnding +
    'function CreateThreadWithStack(T: Pointer; S: Int64; F, P: Pointer): Int32;' + LineEnding +
    '  external name ''CreateThreadWithStack'';' + LineEnding +
    'function ThreadStackRemaining: Int64;' + LineEnding +
    '  external name ''ThreadStackRemaining'';' + LineEnding +
    'var' + LineEnding + '  T: Int64;' + LineEnding +
    'begin' + LineEnding +
    '  if pthread_create(@T, nil, nil, nil) = 0 then' + LineEnding +
    '    pthread_detach(T);' + LineEnding +
    '  CreateThreadWithStack(@T, ThreadStackRemaining(), nil, nil);' + LineEnding +
    'end.');
  Exe := FScratch + 'winpth';
  DeleteFile(Exe + '.exe');
  EC := RunCompiler(['--source', Src, '--target', 'windows-x86_64',
    '--output', Exe, '--rtl-src', FRTLPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  Img := ReadPeImageFile(Exe + '.exe');
  try
    for I := 0 to Img.Imports.Count - 1 do
      AssertEquals('only kernel32 is imported', 'kernel32.dll',
        LowerCase(Img.Imports[I].Dll));
  finally
    Img.Free();
  end;
end;

{ Net.Tls.Provider binds OpenSSL as external 'ssl' and 'crypto'.  OpenSSL
  3's Windows builds name their DLLs by version and CPU, so those are what
  the image must import -- ssl.dll and crypto.dll exist nowhere. }
procedure TCLIContractTests.TestWindows_OpenSSLBindings_ImportVersionedDlls;
var
  Src, Out_, Exe: string;
  EC, I: Int;
  Img: TPeImage;
  Dlls: string;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program winssl;' + LineEnding +
    'function SSL_new(C: Pointer): Pointer;' + LineEnding +
    '  external ''ssl'' name ''SSL_new'';' + LineEnding +
    'function BIO_s_mem: Pointer;' + LineEnding +
    '  external ''crypto'' name ''BIO_s_mem'';' + LineEnding +
    'begin' + LineEnding +
    '  if ParamCount() > 5 then' + LineEnding +
    '    SSL_new(BIO_s_mem());' + LineEnding +
    'end.');
  Exe := FScratch + 'winssl';
  DeleteFile(Exe + '.exe');
  EC := RunCompiler(['--source', Src, '--target', 'windows-x86_64',
    '--output', Exe, '--rtl-src', FRTLPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  Img := ReadPeImageFile(Exe + '.exe');
  try
    Dlls := '';
    for I := 0 to Img.Imports.Count - 1 do
      Dlls := Dlls + ' ' + LowerCase(Img.Imports[I].Dll);
    AssertTrue('libssl-3-x64.dll:' + Dlls, Pos(' libssl-3-x64.dll', Dlls) >= 0);
    AssertTrue('libcrypto-3-x64.dll:' + Dlls,
      Pos(' libcrypto-3-x64.dll', Dlls) >= 0);
  finally
    Img.Free();
  end;
end;

const
  TlsProviderProgram = 'program tlsondemand;' + LineEnding +
    'uses Net.Tls.Provider;' + LineEnding +
    'begin' + LineEnding +
    '  if ParamCount() > 5 then' + LineEnding +
    '    InstallOpenSSLProvider();' + LineEnding +
    'end.';

{ A program that uses Net.Tls.Provider must start on a machine with no
  OpenSSL: the provider loads libssl and libcrypto when the first TLS
  context is made, so the image imports neither DLL. }
procedure TCLIContractTests.TestWindows_TlsProvider_ImportsNoOpenSSL;
var
  Src, Out_, Exe, Dlls: string;
  EC, I: Int;
  Img: TPeImage;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource(TlsProviderProgram);
  Exe := FScratch + 'tlsondemand_win';
  DeleteFile(Exe + '.exe');
  EC := RunCompiler(['--source', Src, '--target', 'windows-x86_64',
    '--output', Exe, '--rtl-src', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  Img := ReadPeImageFile(Exe + '.exe');
  try
    Dlls := '';
    for I := 0 to Img.Imports.Count - 1 do
      Dlls := Dlls + ' ' + LowerCase(Img.Imports[I].Dll);
    AssertTrue('no libssl import:' + Dlls, Pos('libssl', Dlls) < 0);
    AssertTrue('no libcrypto import:' + Dlls, Pos('libcrypto', Dlls) < 0);
  finally
    Img.Free();
  end;
end;

{ The same on the host: no LC_LOAD_DYLIB (macOS) or DT_NEEDED (ELF) names
  libssl or libcrypto. }
procedure TCLIContractTests.TestHost_TlsProvider_LoadsNoOpenSSLAtStart;
var
  Src, Out_, Exe, Deps: string;
  EC, I: Int;
  F: TMachOFile;
  LC: TMoLoadCmd;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource(TlsProviderProgram);
  Exe := FScratch + 'tlsondemand_host';
  DeleteFile(Exe);
  EC := RunCompiler(['--source', Src, '--output', Exe, '--rtl-src', FRTLPath,
    '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  if ElfHost() then
  begin
    Deps := ReadelfDynamic(Exe);
    if Deps = '' then begin Ignore('readelf unavailable'); Exit; end;
  end
  else
  begin
    Deps := '';
    F := ParseMachO(ReadFile(Exe), Exe);
    try
      for I := 0 to F.LoadCmds.Count - 1 do
      begin
        LC := F.LoadCmds[I];
        if LC.Cmd = LC_LOAD_DYLIB then
          Deps := Deps + ' ' + Copy(F.Raw, LC.Offset, LC.CmdSize);
      end;
    finally
      F.Free();
    end;
  end;
  AssertTrue('no libssl dependency:' + Deps, Pos('libssl', Deps) < 0);
  AssertTrue('no libcrypto dependency:' + Deps, Pos('libcrypto', Deps) < 0);
end;

{ Windows walks a stack with the image's exception directory; a routine
  with no entry is taken for a leaf, and a walk through a Blaise frame lost
  its way (the m7unwind fixture shows the walk in the guest).  Every entry
  must cover a routine that opens with the Blaise frame and name the one
  UNWIND_INFO that describes it, and the entries must be sorted and
  disjoint, as the system's binary search needs. }
procedure TCLIContractTests.TestWindows_ExceptionDirectory_CoversBlaiseFrames;
const
  Info: array[0..7] of Int = ($01, $04, $02, $05, $04, $03, $01, $50);
  Prologue: array[0..3] of Int = ($55, $48, $89, $E5);
var
  Src, Out_, Exe, Ent: string;
  EC, I, N: Int;
  Img: TPeImage;
  B, E, U, PrevEnd, K: Int;
  Bytes: string;

  function U32(const S: string; AOff: Int): Int;
  begin
    Result := StrAt(S, AOff) or (StrAt(S, AOff + 1) shl 8) or
      (StrAt(S, AOff + 2) shl 16) or (StrAt(S, AOff + 3) shl 24);
  end;

begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program winunw;' + LineEnding +
    'function Twice(A: Int): Int;' + LineEnding +
    'begin' + LineEnding + '  Result := A * 2' + LineEnding + 'end;' +
    LineEnding + 'begin' + LineEnding + '  WriteLn(Twice(21))' + LineEnding +
    'end.');
  Exe := FScratch + 'winunw';
  DeleteFile(Exe + '.exe');
  EC := RunCompiler(['--source', Src, '--target', 'windows-x86_64',
    '--output', Exe, '--rtl-src', FRTLPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  Img := ReadPeImageFile(Exe + '.exe');
  try
    N := Img.DirectorySize(3) div 12;
    AssertTrue('an exception directory', Img.DirectoryRva(3) <> 0);
    AssertEquals('whole entries', 0, Img.DirectorySize(3) mod 12);
    AssertTrue('the RTL''s routines and the program''s: ' + IntToStr(N),
      N > 50);
    PrevEnd := 0;
    for I := 0 to N - 1 do
    begin
      Ent := Img.ReadRva(Img.DirectoryRva(3) + I * 12, 12);
      B := U32(Ent, 0);
      E := U32(Ent, 4);
      U := U32(Ent, 8);
      AssertTrue('sorted and disjoint at ' + IntToStr(I), B >= PrevEnd);
      AssertTrue('a routine longer than its prologue', E - B > 4);
      Bytes := Img.ReadRva(B, 4);
      for K := 0 to 3 do
        AssertEquals('opens with the frame', Prologue[K], StrAt(Bytes, K));
      Bytes := Img.ReadRva(U, 8);
      for K := 0 to 7 do
        AssertEquals('the frame''s UNWIND_INFO', Info[K], StrAt(Bytes, K));
      PrevEnd := E;
    end;
  finally
    Img.Free();
  end;
end;

procedure TCLIContractTests.TestWindows_StaticRefused;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program winstatic;' + LineEnding + 'begin' +
    LineEnding + 'end.');
  EC := RunCompiler(['--source', Src, '--target', 'windows-x86_64',
    '--static', '--output', FScratch + 'winstatic', '--rtl-src', FRTLPath], Out_);
  AssertTrue('refused', EC <> 0);
  AssertTrue('says why: ' + Out_, Pos('system DLLs', Out_) >= 0);
end;

procedure TCLIContractTests.TestWindows_ExternalToolsRefused;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program winext;' + LineEnding + 'begin' +
    LineEnding + 'end.');
  EC := RunCompiler(['--source', Src, '--target', 'windows-x86_64',
    '--linker', 'external', '--output', FScratch + 'winext',
    '--rtl-src', FRTLPath], Out_);
  AssertTrue('refused', EC <> 0);
  AssertTrue('says why: ' + Out_, Pos('internal assembler and linker', Out_) >= 0);
end;

procedure TCLIContractTests.TestExternalLinker_DebugOpdf;
var
  Src, Bin, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program extopdf;' + LineEnding +
    'type TR = class N: Int; end;' + LineEnding +
    'var R: TR;' + LineEnding +
    'begin R := TR.Create(); R.N := 3; WriteLn(R.N); end.');
  Bin := FScratch + 'extopdf_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', Src, '--linker', 'external', '--debug-opdf',
    '--rtl-src', FRTLPath, '--unit-path', FStdlibPath, '--output', Bin], Out_);
  AssertEquals('links: ' + Out_, 0, EC);
  AssertEquals('runs', 0, RunBinary(Bin, Out_));
  AssertEquals('output', '3', Trim(Out_));
end;

procedure TCLIContractTests.TestHelpStillWorks;
var
  Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  EC := RunCompiler(['--help'], Out_);
  AssertEquals('--help exits 0', 0, EC);
  AssertTrue('usage banner present',
    Pos('Usage:', Out_) >= 0);
end;

procedure TCLIContractTests.TestVersionFlag;
var
  Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  EC := RunCompiler(['--version'], Out_);
  AssertEquals('--version exits 0', 0, EC);
  AssertTrue('version banner present',
    Pos('Blaise Compiler v', Out_) >= 0);
  AssertTrue('no --source error',
    Pos('Error:', Out_) < 0);
  AssertTrue('no usage text',
    Pos('Usage:', Out_) < 0);
end;

procedure TCLIContractTests.TestVersionFlag_CopyrightNamesContributors;
var
  Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  EC := RunCompiler(['--version'], Out_);
  AssertEquals('--version exits 0', 0, EC);
  AssertTrue('copyright names contributors: ' + Out_,
    Pos('Copyright (c) 2026 Graeme Geldenhuys and contributors', Out_) >= 0);
end;

procedure TCLIContractTests.TestCheck_CleanSourceSucceedsSilently;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program chk_ok;' + LineEnding + 'begin' + LineEnding +
    '  WriteLn(1)' + LineEnding + 'end.');
  EC := RunCompiler(['--check', '--diagnostics=json', '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  AssertEquals('nothing printed', '', Trim(Out_));
end;

procedure TCLIContractTests.TestCheck_UnterminatedString;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program chk_str;' + LineEnding + 'var S: string;' + LineEnding +
    'begin' + LineEnding + '  S := ''abc;' + LineEnding + 'end.');
  EC := RunCompiler(['--check', '--diagnostics=json', '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 1: ' + Out_, 1, EC);
  AssertTrue('the message: ' + Out_, Pos('Unterminated string literal: the closing quote is missing', Out_) >= 0);
  AssertTrue('where the string starts: ' + Out_, Pos('"line":4,"col":8', Out_) >= 0);
end;

procedure TCLIContractTests.TestCheck_UnitWithImplementationUses;
var
  Dep, Top, Out_: string;
  EC: Int;
  L: TStringList;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Dep := FScratch + 'implusesdep.pas';
  Top := FScratch + 'implusestop.pas';
  L := TStringList.Create();
  try
    L.Text := 'unit implusesdep;' + LineEnding + 'interface' + LineEnding + 'type' + LineEnding +
      '  TA = class' + LineEnding + '    N: Int;' + LineEnding + '  end;' + LineEnding +
      'implementation' + LineEnding + 'end.';
    L.SaveToFile(Dep);
    L.Text := 'unit implusestop;' + LineEnding + 'interface' + LineEnding + 'function Get(): Int;' +
      LineEnding + 'implementation' + LineEnding + 'uses implusesdep;' + LineEnding +
      'function Get(): Int;' + LineEnding + 'var' + LineEnding + '  A: TA;' + LineEnding + 'begin' +
      LineEnding + '  A := TA.Create();' + LineEnding + '  Result := A.N' + LineEnding + 'end;' +
      LineEnding + 'end.';
    L.SaveToFile(Top);
  finally
    L.Free();
  end;
  EC := RunCompiler(['--check', '--source', Top, '--unit-path', FScratch,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
end;

procedure TCLIContractTests.TestEmitXref_PlainNames;
var
  Src, Out_, XrefPath, X: string;
  EC: Int;
  L: TStringList;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource(
    'program xr;' + LineEnding +                   { 1 }
    'const' + LineEnding +                         { 2 }
    '  Limit = 3;' + LineEnding +                  { 3 }
    'var' + LineEnding +                           { 4 }
    '  G: Int;' + LineEnding +                     { 5 }
    'type' + LineEnding +                          { 6 }
    '  TBox = class' + LineEnding +                { 7 }
    '    FSize: Int;' + LineEnding +               { 8 }
    '    procedure Grow();' + LineEnding +         { 9 }
    '    procedure Reset();' + LineEnding +        { 10 }
    '  end;' + LineEnding +                        { 11 }
    'function Twice(N: Int): Int;' + LineEnding +  { 12 }
    'begin' + LineEnding +                         { 13 }
    '  Result := N * 2' + LineEnding +             { 14 }
    'end;' + LineEnding +                          { 15 }
    'procedure TBox.Reset();' + LineEnding +       { 16 }
    'begin' + LineEnding +                         { 17 }
    'end;' + LineEnding +                          { 18 }
    'procedure TBox.Grow();' + LineEnding +        { 19 }
    'var' + LineEnding +                           { 20 }
    '  L: Int;' + LineEnding +                     { 21 }
    'begin' + LineEnding +                         { 22 }
    '  L := Limit;' + LineEnding +                 { 23 }
    '  L := FSize + G;' + LineEnding +             { 24 }
    '  FSize := Twice(L);' + LineEnding +          { 25 }
    '  Reset()' + LineEnding +                     { 26 }
    'end;' + LineEnding +                          { 27 }
    'begin' + LineEnding +                         { 28 }
    '  G := Limit' + LineEnding +                  { 29 }
    'end.');
  XrefPath := Src + '.xref';
  EC := RunCompiler(['--check', '--emit-xref', XrefPath, '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  AssertTrue('written', FileExists(XrefPath));
  L := TStringList.Create();
  try
    L.LoadFromFile(XrefPath);
    X := L.Text;
  finally
    L.Free();
  end;
  { file, line, col (1-based), the name as written, kind, the declaring
    unit (or program) and the qualified name. }
  AssertTrue('a global const: ' + X,
    Pos(#9'23'#9'8'#9'Limit'#9'global'#9'xr'#9'Limit', X) >= 0);
  AssertTrue('an implicit Self field: ' + X,
    Pos(#9'24'#9'8'#9'FSize'#9'member'#9'xr'#9'TBox.FSize', X) >= 0);
  AssertTrue('a global var: ' + X,
    Pos(#9'24'#9'16'#9'G'#9'global'#9'xr'#9'G', X) >= 0);
  AssertTrue('a parameter: ' + X,
    Pos(#9'14'#9'13'#9'N'#9'local'#9#9'N', X) >= 0);
  AssertTrue('an assignment''s target field: ' + X,
    Pos(#9'25'#9'3'#9'FSize'#9'member'#9'xr'#9'TBox.FSize', X) >= 0);
  AssertTrue('a function called: ' + X,
    Pos(#9'25'#9'12'#9'Twice'#9'global'#9'xr'#9'Twice', X) >= 0);
  AssertTrue('a local argument: ' + X,
    Pos(#9'25'#9'18'#9'L'#9'local'#9#9'L', X) >= 0);
  AssertTrue('a method called on Self: ' + X,
    Pos(#9'26'#9'3'#9'Reset'#9'member'#9'xr'#9'TBox.Reset', X) >= 0);
  AssertTrue('the file: ' + X, Pos(ExpandFileName(Src) + #9'29'#9'3'#9'G', X) >= 0);
end;

procedure TCLIContractTests.TestEmitXref_InheritedPropertyAndExit;
var
  Src, Out_, XrefPath, X: string;
  EC: Int;
  L: TStringList;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource(
    'program xr2;' + LineEnding +                       { 1 }
    'type' + LineEnding +                               { 2 }
    '  TBase = class' + LineEnding +                    { 3 }
    '    FSize: Int;' + LineEnding +                    { 4 }
    '    property Size: Int read FSize;' + LineEnding + { 5 }
    '  end;' + LineEnding +                             { 6 }
    '  TBox = class(TBase)' + LineEnding +              { 7 }
    '    const Limit = 9;' + LineEnding +               { 8 }
    '    function Twice(): Int;' + LineEnding +         { 9 }
    '  end;' + LineEnding +                             { 10 }
    'function TBox.Twice(): Int;' + LineEnding +        { 11 }
    'begin' + LineEnding +                              { 12 }
    '  if Size > Limit then' + LineEnding +             { 13 }
    '    Exit(0);' + LineEnding +                       { 14 }
    '  Result := Size * 2' + LineEnding +               { 15 }
    'end;' + LineEnding +                               { 16 }
    'begin' + LineEnding +                              { 17 }
    'end.');
  XrefPath := Src + '.xref';
  EC := RunCompiler(['--check', '--emit-xref', XrefPath, '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  L := TStringList.Create();
  try
    L.LoadFromFile(XrefPath);
    X := L.Text;
  finally
    L.Free();
  end;
  AssertTrue('an inherited property: its declaring class: ' + X,
    Pos(#9'13'#9'6'#9'Size'#9'member'#9'xr2'#9'TBase.Size', X) >= 0);
  AssertTrue('a class''s const: ' + X,
    Pos(#9'13'#9'13'#9'Limit'#9'member'#9'xr2'#9'TBox.Limit', X) >= 0);
  AssertTrue('Result written: ' + X, Pos(#9'15'#9'3'#9'Result'#9'local', X) >= 0);
  AssertTrue('Exit(V) writes no Result: ' + X, Pos(ExpandFileName(Src) + #9'14'#9, X) < 0);
end;

procedure TCLIContractTests.TestCheck_SemanticErrorAsJson;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program chk_sem;' + LineEnding + 'begin' + LineEnding +
    '  Frob := 1' + LineEnding + 'end.');
  EC := RunCompiler(['--check', '--diagnostics=json', '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 1: ' + Out_, 1, EC);
  AssertTrue(Out_, Pos('"severity":"error"', Out_) >= 0);
  AssertTrue(Out_, Pos('"kind":"semantic"', Out_) >= 0);
  AssertTrue(Out_, Pos('"line":3', Out_) >= 0);
  AssertTrue(Out_, Pos('"col":3', Out_) >= 0);
  AssertTrue(Out_, Pos('"unit":"chk_sem"', Out_) >= 0);
  AssertTrue('the bare message: ' + Out_, Pos('"message":"Undeclared variable ''Frob''"', Out_) >= 0);
end;

procedure TCLIContractTests.TestCheck_ParseErrorAsJson;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program chk_parse;' + LineEnding + 'begin' + LineEnding +
    '  if then' + LineEnding + 'end.');
  EC := RunCompiler(['--check', '--diagnostics=json', '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 1: ' + Out_, 1, EC);
  AssertTrue(Out_, Pos('"kind":"parse"', Out_) >= 0);
  AssertTrue(Out_, Pos('"line":3', Out_) >= 0);
  AssertTrue('names the file: ' + Out_, Pos('"file":', Out_) >= 0);
end;

procedure TCLIContractTests.TestCheck_WarningAsJson;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program chk_warn;' + LineEnding + 'var I: UInt32;' + LineEnding +
    '  N: UInt64;' + LineEnding + 'begin' + LineEnding + '  N := 0;' + LineEnding +
    '  for I := N - 1 downto 0 do' + LineEnding + '    WriteLn(I)' + LineEnding + 'end.');
  EC := RunCompiler(['--check', '--diagnostics=json', '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('a warning does not fail the check: ' + Out_, 0, EC);
  AssertTrue(Out_, Pos('"severity":"warning"', Out_) >= 0);
  AssertTrue(Out_, Pos('"line":6', Out_) >= 0);
  AssertTrue('JSON only: ' + Out_, Pos('Warning:', Out_) < 0);
end;

procedure TCLIContractTests.TestCheck_TextDiagnosticsByDefault;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('program chk_text;' + LineEnding + 'begin' + LineEnding +
    '  Frob := 1' + LineEnding + 'end.');
  EC := RunCompiler(['--check', '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals(1, EC);
  AssertTrue(Out_, Pos('Semantic error: Undeclared variable', Out_) >= 0);
end;

procedure TCLIContractTests.TestCheck_UnitWritesNothing;
var
  Dir, Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource('unit chk_unit;' + LineEnding + 'interface' + LineEnding +
    'function Twice(N: Int): Int;' + LineEnding + 'implementation' + LineEnding +
    'function Twice(N: Int): Int;' + LineEnding + 'begin' + LineEnding +
    '  Result := N * 2' + LineEnding + 'end;' + LineEnding + 'end.');
  Dir := GetCurrentDir();
  EC := RunCompiler(['--check', '--diagnostics=json', '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('a clean unit: ' + Out_, 0, EC);
  AssertFalse('no interface file left behind',
    FileExists(IncludeTrailingPathDelimiter(Dir) + 'chk_unit.bif.tmp'));
end;

procedure TCLIContractTests.TestWithStatement_RejectedWithExplanation;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  Src := WriteScratchSource(
    'program cli_with;' + LineEnding +
    'type TR = record A, B: Int; end;' + LineEnding +
    'var R: TR;' + LineEnding +
    'begin' + LineEnding +
    '  with R do' + LineEnding +
    '    A := 1' + LineEnding +
    'end.');
  EC := RunCompiler([
    '--source', Src,
    '--unit-path', FRTLPath,
    '--unit-path', FStdlibPath,
    '--output', FScratch + 'cli_with_bin'
  ], Out_);
  AssertTrue('the compile fails: ' + Out_, EC <> 0);
  AssertTrue('names the construct: ' + Out_,
    Pos('''with'' is not supported in Blaise', Out_) >= 0);
  AssertTrue('gives the Blaise form: ' + Out_,
    Pos('name the record or object in each access', Out_) >= 0);
  AssertTrue('points at the statement: ' + Out_,
    Pos('at line 5 col 3', Out_) >= 0);
end;

procedure TCLIContractTests.TestUnitImplMismatch_RejectedWithBothLists;
var
  UnitDir, Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  UnitDir := FScratch + 'u215/';
  ForceDirectories(UnitDir);
  WriteFile(UnitDir + 'uimpl215.pas',
    'unit uimpl215;' + LineEnding +
    'interface' + LineEnding +
    'procedure Foo(X: Int32);' + LineEnding +
    'implementation' + LineEnding +
    'procedure Foo(X: Byte);' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(X)' + LineEnding +
    'end;' + LineEnding +
    'end.');
  Src := WriteScratchSource(
    'program cli_impl215;' + LineEnding +
    'uses uimpl215;' + LineEnding +
    'begin' + LineEnding +
    '  Foo(300)' + LineEnding +
    'end.');
  EC := RunCompiler([
    '--source', Src,
    '--unit-path', UnitDir,
    '--unit-path', FRTLPath,
    '--unit-path', FStdlibPath,
    '--output', FScratch + 'cli_impl215_bin'
  ], Out_);
  AssertTrue('the compile fails: ' + Out_, EC <> 0);
  AssertTrue('names both parameter lists: ' + Out_,
    Pos('Implementation of ''Foo'' does not match its declaration at ' +
      'line 3: declared (Int32), implemented (Byte)', Out_) >= 0);
  AssertTrue('points at the implementation: ' + Out_,
    Pos('at line 5 col 1 in uimpl215', Out_) >= 0);

  { the parameter names are repeated too (GH #289) }
  WriteFile(UnitDir + 'uimpl215.pas',
    'unit uimpl215;' + LineEnding +
    'interface' + LineEnding +
    'procedure Foo(X, Y: Int32);' + LineEnding +
    'implementation' + LineEnding +
    'procedure Foo(Y, X: Int32);' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(X)' + LineEnding +
    'end;' + LineEnding +
    'end.');
  EC := RunCompiler([
    '--source', Src,
    '--unit-path', UnitDir,
    '--unit-path', FRTLPath,
    '--unit-path', FStdlibPath,
    '--output', FScratch + 'cli_impl215_bin'
  ], Out_);
  AssertTrue('swapped names fail the compile: ' + Out_, EC <> 0);
  AssertTrue('names the parameter: ' + Out_,
    Pos('Implementation of ''Foo'' does not match its declaration at ' +
      'line 3: parameter 1 is declared as ''X'', implemented as ''Y''',
      Out_) >= 0);
end;

procedure TCLIContractTests.TestEmitTokens;
var
  Src, Out_, TokPath, X: string;
  EC: Int;
  L: TStringList;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource(
    'program tk;' + LineEnding +                         { 1 }
    '{$IFDEF NOPE}' + LineEnding +                       { 2 }
    'var Hidden: Int;' + LineEnding +                    { 3 }
    '{$ENDIF}' + LineEnding +                            { 4 }
    'begin' + LineEnding +                               { 5 }
    '  WriteLn(''it''''s'', 42 + 1.5);' + LineEnding +   { 6 }
    'end.');
  TokPath := Src + '.tokens';
  EC := RunCompiler(['--check', '--emit-tokens', TokPath, '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  AssertTrue('written', FileExists(TokPath));
  L := TStringList.Create();
  try
    L.LoadFromFile(TokPath);
    X := L.Text;
  finally
    L.Free();
  end;
  { line, col (1-based), kind, value. }
  AssertTrue('a keyword: ' + X, Pos('1'#9'1'#9'program'#9'program', X) >= 0);
  AssertTrue('an identifier: ' + X, Pos('1'#9'9'#9'identifier'#9'tk', X) >= 0);
  AssertTrue('an inactive branch is left out: ' + X, Pos('Hidden', X) < 0);
  AssertTrue('a string, unescaped: ' + X, Pos('6'#9'11'#9'string literal'#9'it''s', X) >= 0);
  AssertTrue('an integer: ' + X, Pos('6'#9'20'#9'integer literal'#9'42', X) >= 0);
  AssertTrue('a float: ' + X, Pos('6'#9'25'#9'float literal'#9'1.5', X) >= 0);
  AssertTrue('the end: ' + X, Pos('7'#9'4'#9'.', X) >= 0);
  { A value's line breaks are escaped: one token, one line. }
  Src := WriteScratchSource('program tb; const S = ''''''' + LineEnding +
    '  a\b' + LineEnding + '  c' + LineEnding + '  ''''''; begin end.');
  TokPath := Src + '.tokens';
  EC := RunCompiler(['--emit-tokens', TokPath, '--source', Src], Out_);
  AssertEquals('text block, exit 0: ' + Out_, 0, EC);
  L := TStringList.Create();
  try
    L.LoadFromFile(TokPath);
    X := L.Text;
    AssertTrue('escaped: ' + X, Pos('string literal'#9'a\\b\nc', X) >= 0);
    AssertEquals('one line a token: ' + X, 11, L.Count);
  finally
    L.Free();
  end;
  { On its own it only lexes: no --output needed, and a source that would
    not compile is still lexed. }
  Src := WriteScratchSource('program bad; begin Undeclared := 1 end.');
  TokPath := Src + '.tokens';
  EC := RunCompiler(['--emit-tokens', TokPath, '--source', Src], Out_);
  AssertEquals('lex only, exit 0: ' + Out_, 0, EC);
  AssertTrue('written', FileExists(TokPath));
end;

{ A member after a dot is recorded at its own name, not the access's. }
procedure TCLIContractTests.TestEmitXref_Members;
var
  Src, Out_, XrefPath, X: string;
  EC: Int;
  L: TStringList;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource(
    'program xm;' + LineEnding +                              { 1 }
    'type' + LineEnding +                                     { 2 }
    '  TColour = (cRed, cBlue);' + LineEnding +               { 3 }
    '  TBase = class' + LineEnding +                          { 4 }
    '    FSize: Int;' + LineEnding +                          { 5 }
    '    property Size: Int read FSize;' + LineEnding +       { 6 }
    '  end;' + LineEnding +                                   { 7 }
    '  TBox = class(TBase)' + LineEnding +                    { 8 }
    '    Next: TBox;' + LineEnding +                          { 9 }
    '    const Limit = 9;' + LineEnding +                     { 10 }
    '    procedure Grow();' + LineEnding +                    { 11 }
    '    function Twice(): Int;' + LineEnding +               { 12 }
    '  end;' + LineEnding +                                   { 13 }
    'procedure TBox.Grow();' + LineEnding +                   { 14 }
    'begin' + LineEnding +                                    { 15 }
    'end;' + LineEnding +                                     { 16 }
    'function TBox.Twice(): Int;' + LineEnding +              { 17 }
    'begin' + LineEnding +                                    { 18 }
    '  Result := 2' + LineEnding +                            { 19 }
    'end;' + LineEnding +                                     { 20 }
    'var' + LineEnding +                                      { 21 }
    '  B: TBox;' + LineEnding +                               { 22 }
    '  C: TColour;' + LineEnding +                            { 23 }
    'begin' + LineEnding +                                    { 24 }
    '  B := TBox.Create();' + LineEnding +                    { 25 }
    '  B.FSize := TBox.Limit;' + LineEnding +                 { 26 }
    '  B.Grow();' + LineEnding +                              { 27 }
    '  WriteLn(B.Twice() + B.Size);' + LineEnding +           { 28 }
    '  B.Next := B;' + LineEnding +                           { 29 }
    '  WriteLn(B.Next.FSize);' + LineEnding +                 { 30 }
    '  C := TColour.cBlue' + LineEnding +                     { 31 }
    'end.');
  XrefPath := Src + '.xref';
  EC := RunCompiler(['--check', '--emit-xref', XrefPath, '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  L := TStringList.Create();
  try
    L.LoadFromFile(XrefPath);
    X := L.Text;
  finally
    L.Free();
  end;
  AssertTrue('a type before the dot: ' + X,
    Pos(#9'25'#9'8'#9'TBox'#9'global'#9'xm'#9'TBox', X) >= 0);
  AssertTrue('a variable before the dot: ' + X,
    Pos(#9'27'#9'3'#9'B'#9'global'#9'xm'#9'B', X) >= 0);
  AssertTrue('a field assigned: ' + X,
    Pos(#9'26'#9'5'#9'FSize'#9'member'#9'xm'#9'TBase.FSize', X) >= 0);
  AssertTrue('a class constant: ' + X,
    Pos(#9'26'#9'19'#9'Limit'#9'member'#9'xm'#9'TBox.Limit', X) >= 0);
  AssertTrue('a method statement: ' + X,
    Pos(#9'27'#9'5'#9'Grow'#9'member'#9'xm'#9'TBox.Grow', X) >= 0);
  AssertTrue('a method in an expression: ' + X,
    Pos(#9'28'#9'13'#9'Twice'#9'member'#9'xm'#9'TBox.Twice', X) >= 0);
  AssertTrue('an inherited property: ' + X,
    Pos(#9'28'#9'25'#9'Size'#9'member'#9'xm'#9'TBase.Size', X) >= 0);
  AssertTrue('a field in a chain: ' + X,
    Pos(#9'30'#9'13'#9'Next'#9'member'#9'xm'#9'TBox.Next', X) >= 0);
  AssertTrue('the end of the chain: ' + X,
    Pos(#9'30'#9'18'#9'FSize'#9'member'#9'xm'#9'TBase.FSize', X) >= 0);
  AssertTrue('an enum value: ' + X,
    Pos(#9'31'#9'16'#9'cBlue'#9'enum'#9'xm'#9'TColour.cBlue', X) >= 0);
end;

procedure TCLIContractTests.TestEmitXref_MemberOfIndirectUnit;
var
  Base, Mid, Top, Out_, XrefPath, X: string;
  EC: Int;
  L: TStringList;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Base := FScratch + 'xrefindbase.pas';
  Mid := FScratch + 'xrefindmid.pas';
  L := TStringList.Create();
  try
    L.Text :=
      'unit xrefindbase;' + LineEnding +
      'interface' + LineEnding +
      'type' + LineEnding +
      '  TThing = class' + LineEnding +
      '    procedure Go();' + LineEnding +
      '  end;' + LineEnding +
      '  TRec = record' + LineEnding +
      '    V: Int;' + LineEnding +
      '    function Twice(): Int;' + LineEnding +
      '  end;' + LineEnding +
      'implementation' + LineEnding +
      'procedure TThing.Go();' + LineEnding +
      'begin' + LineEnding +
      'end;' + LineEnding +
      'function TRec.Twice(): Int;' + LineEnding +
      'begin' + LineEnding +
      '  Result := V * 2' + LineEnding +
      'end;' + LineEnding +
      'end.';
    L.SaveToFile(Base);
    L.Text :=
      'unit xrefindmid;' + LineEnding +
      'interface' + LineEnding +
      'uses xrefindbase;' + LineEnding +
      'type' + LineEnding +
      '  TOwner = class' + LineEnding +
      '    Thing: TThing;' + LineEnding +
      '    R: TRec;' + LineEnding +
      '  end;' + LineEnding +
      'implementation' + LineEnding +
      'end.';
    L.SaveToFile(Mid);
  finally
    L.Free();
  end;
  Top := WriteScratchSource(
    'program xi;' + LineEnding +                              { 1 }
    'uses xrefindmid;' + LineEnding +                         { 2 }
    'var' + LineEnding +                                      { 3 }
    '  O: TOwner;' + LineEnding +                             { 4 }
    'begin' + LineEnding +                                    { 5 }
    '  O := TOwner.Create();' + LineEnding +                  { 6 }
    '  O.Thing.Go();' + LineEnding +                          { 7 }
    '  WriteLn(O.R.Twice())' + LineEnding +                   { 8 }
    'end.');
  XrefPath := Top + '.xref';
  EC := RunCompiler(['--check', '--emit-xref', XrefPath, '--source', Top,
    '--unit-path', FScratch, '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  L := TStringList.Create();
  try
    L.LoadFromFile(XrefPath);
    X := L.Text;
  finally
    L.Free();
  end;
  AssertTrue('a class method: ' + X,
    Pos(#9'7'#9'11'#9'Go'#9'member'#9'xrefindbase'#9'TThing.Go', X) >= 0);
  AssertTrue('a record method: ' + X,
    Pos(#9'8'#9'15'#9'Twice'#9'member'#9'xrefindbase'#9'TRec.Twice', X) >= 0);
end;

procedure TCLIContractTests.TestEmitXref_DefaultArgumentNotAtCall;
var
  Dep, Top, Out_, XrefPath, X: string;
  EC: Int;
  L: TStringList;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Dep := FScratch + 'xrefdefdep.pas';
  L := TStringList.Create();
  try
    L.Text :=
      'unit xrefdefdep;' + LineEnding +
      'interface' + LineEnding +
      'const DefaultName = ''x'';' + LineEnding +
      'procedure Greet(const AName: string = DefaultName);' + LineEnding +
      'implementation' + LineEnding +
      'procedure Greet(const AName: string);' + LineEnding +
      'begin' + LineEnding +
      'end;' + LineEnding +
      'end.';
    L.SaveToFile(Dep);
  finally
    L.Free();
  end;
  Top := WriteScratchSource(
    'program xd;' + LineEnding +                              { 1 }
    'uses xrefdefdep;' + LineEnding +                         { 2 }
    'begin' + LineEnding +                                    { 3 }
    '  Greet()' + LineEnding +                                { 4 }
    'end.');
  XrefPath := Top + '.xref';
  EC := RunCompiler(['--check', '--emit-xref', XrefPath, '--source', Top,
    '--unit-path', FScratch, '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  L := TStringList.Create();
  try
    L.LoadFromFile(XrefPath);
    X := L.Text;
  finally
    L.Free();
  end;
  AssertTrue('the call: ' + X,
    Pos(#9'4'#9'3'#9'Greet'#9'global'#9'xrefdefdep'#9'Greet', X) >= 0);
  AssertTrue('no default argument at the call: ' + X,
    Pos(#9'DefaultName'#9, X) < 0);
end;

procedure TCLIContractTests.TestEmitXref_FieldNamedAsDefaultProperty;
var
  Src, Out_, XrefPath, X: string;
  EC: Int;
  L: TStringList;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource(
    'program xf;' + LineEnding +                              { 1 }
    'uses Generics.Collections;' + LineEnding +               { 2 }
    'type' + LineEnding +                                     { 3 }
    '  TBox = class' + LineEnding +                           { 4 }
    '    Items: TList<Int>;' + LineEnding +                   { 5 }
    '  end;' + LineEnding +                                   { 6 }
    'var' + LineEnding +                                      { 7 }
    '  B: TBox;' + LineEnding +                               { 8 }
    'begin' + LineEnding +                                    { 9 }
    '  B := TBox.Create();' + LineEnding +                    { 10 }
    '  B.Items := TList<Int>.Create();' + LineEnding +        { 11 }
    '  B.Items.Add(1);' + LineEnding +                        { 12 }
    '  WriteLn(B.Items[0])' + LineEnding +                    { 13 }
    'end.');
  XrefPath := Src + '.xref';
  EC := RunCompiler(['--check', '--emit-xref', XrefPath, '--source', Src,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath], Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  L := TStringList.Create();
  try
    L.LoadFromFile(XrefPath);
    X := L.Text;
  finally
    L.Free();
  end;
  AssertTrue('assigned: ' + X,
    Pos(#9'11'#9'5'#9'Items'#9'member'#9'xf'#9'TBox.Items', X) >= 0);
  AssertTrue('indexed by the default property: ' + X,
    Pos(#9'13'#9'13'#9'Items'#9'member'#9'xf'#9'TBox.Items', X) >= 0);
end;

procedure TCLIContractTests.TestNormalCompileStillWorks;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  Src := WriteScratchSource(
    'program cli_ok;' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(42)' + LineEnding +
    'end.');
  EC := RunCompiler([
    '--source', Src,
    '--unit-path', FRTLPath,
    '--unit-path', FStdlibPath,
    '--output', FScratch + 'cli_ok_bin'
  ], Out_);
  AssertEquals('normal compile exits 0: ' + Out_, 0, EC);
end;

procedure TCLIContractTests.TestFPCVersionProbeGone;
var
  Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  { The FPC info-query path is removed.  -iV must no longer print FPC's
    '3.2.2'; it is now an unrecognised flag and fails. }
  EC := RunCompiler(['-iV'], Out_);
  AssertTrue('-iV must not return FPC version 3.2.2',
    Pos('3.2.2', Out_) < 0);
  AssertTrue('-iV must be rejected (non-zero exit)', EC <> 0);
end;

{ ---- Steps 2-5: driver option contract ---- }

procedure TCLIContractTests.TestAssemblerInternalAccepted;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  { --backend native --assembler internal flows through the native driver's
    AcceptOption (drain) and compiles successfully. }
  Src := WriteScratchSource(
    'program cli_asm;' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(1)' + LineEnding +
    'end.');
  EC := RunCompiler([
    '--source', Src,
    '--unit-path', FRTLPath,
    '--unit-path', FStdlibPath,
    '--backend', 'native',
    '--assembler', 'internal',
    '--output', FScratch + 'cli_asm_bin'
  ], Out_);
  AssertEquals('--assembler internal must compile: ' + Out_, 0, EC);
end;

procedure TCLIContractTests.TestAssemblerBogusRejected;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  { Bad --assembler value: accepted by AcceptOption, rejected by the native
    driver's ValidateOptions with the exact legacy message.  Proves the
    drain -> ValidateOptions -> error -> exit-1 wiring. }
  Src := WriteScratchSource(
    'program cli_bad;' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(1)' + LineEnding +
    'end.');
  EC := RunCompiler([
    '--source', Src,
    '--unit-path', FRTLPath,
    '--unit-path', FStdlibPath,
    '--backend', 'native',
    '--assembler', 'bogus',
    '--output', FScratch + 'cli_bad_bin'
  ], Out_);
  AssertTrue('bad --assembler value must be rejected', EC <> 0);
  AssertTrue('diagnostic must mention internal/external: ' + Out_,
    Pos('internal', Out_) >= 0);
end;

procedure TCLIContractTests.TestEmitAsmStillValidatesAssembler;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  { Addendum 1: ValidateOptions runs unconditionally, above the stdout-mode
    toolchain skip.  So a bad --assembler value is rejected even with
    --emit-asm present — the point is it does NOT silently succeed. }
  Src := WriteScratchSource(
    'program cli_eir;' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(1)' + LineEnding +
    'end.');
  EC := RunCompiler([
    '--source', Src,
    '--unit-path', FRTLPath,
    '--unit-path', FStdlibPath,
    '--backend', 'native',
    '--assembler', 'bogus',
    '--emit-asm'
  ], Out_);
  AssertTrue('bad --assembler must be rejected even with --emit-asm', EC <> 0);
end;

procedure TCLIContractTests.TestAssemblerLineInHelp;
var
  Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  { The native driver's DescribeOptions contributes the --assembler line to
    --help; Blaise.pas no longer hard-codes it. }
  EC := RunCompiler(['--help'], Out_);
  AssertEquals('--help exits 0', 0, EC);
  AssertTrue('--help must list --assembler (via DescribeOptions)',
    Pos('--assembler', Out_) >= 0);
end;

procedure TCLIContractTests.TestBackendQbe_Removed_Rejected;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource(
    'program cli_bq;' + LineEnding + 'begin WriteLn(1) end.');
  EC := RunCompiler([
    '--source', Src, '--backend', 'qbe', '--output', FScratch + 'cli_bq_bin'],
    Out_);
  AssertTrue('--backend qbe must be rejected: ' + Out_, EC <> 0);
  AssertTrue('error names the removal and the release: ' + Out_,
    (Pos('removed', Out_) >= 0) and (Pos('v0.15.0', Out_) >= 0));
end;

procedure TCLIContractTests.TestEmitIr_Removed_Rejected;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  Src := WriteScratchSource(
    'program cli_ei;' + LineEnding + 'begin WriteLn(1) end.');
  EC := RunCompiler(['--source', Src, '--emit-ir'], Out_);
  AssertTrue('--emit-ir must be rejected: ' + Out_, EC <> 0);
  AssertTrue('error names the replacement: ' + Out_,
    (Pos('removed', Out_) >= 0) and (Pos('--emit-asm', Out_) >= 0));
end;

function TCLIContractTests.RunBinary(const AExe: string;
  out ACombined: string): Int;
var
  Proc: TProcess;
  Chunk: string;
begin
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := AExe;
    Proc.Execute();
    ACombined := '';
    repeat
      Chunk := Proc.ReadOutput();
      ACombined := ACombined + Chunk;
    until (Chunk = '') and not Proc.Running;
    Proc.WaitOnExit();
    Result := Proc.ExitCode;
  finally
    Proc.Free();
  end;
end;

function TCLIContractTests.ReadelfDynamic(const AExe: string): string;
var
  Proc: TProcess;
  Chunk: string;
begin
  Result := '';
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := 'readelf';
    Proc.Parameters.Add('-dW');
    Proc.Parameters.Add(AExe);
    try
      Proc.Execute();
    except
      Exit;   { readelf not installed — caller Ignores }
    end;
    repeat
      Chunk := Proc.ReadOutput();
      Result := Result + Chunk;
    until (Chunk = '') and not Proc.Running;
    Proc.WaitOnExit();
  finally
    Proc.Free();
  end;
end;

function TCLIContractTests.CompileRunFull(const ASrc, ABackend: string;
  out AStdout: string; out AExitCode: Int): Boolean;
var
  SrcPath, BinPath, CompileOut: string;
  EC: Int;
begin
  Result := False;
  SrcPath := WriteScratchSource(ASrc);
  BinPath := FScratch + 'cli_run_' + IntToStr(FCounter);
  if ABackend = '' then
    EC := RunCompiler(['--source', SrcPath,
      '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
      '--output', BinPath], CompileOut)
  else
    EC := RunCompiler(['--source', SrcPath, '--backend', ABackend,
      '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
      '--output', BinPath], CompileOut);
  if EC <> 0 then
  begin
    AStdout := 'compile failed: ' + CompileOut;
    AExitCode := EC;
    Exit;
  end;
  AExitCode := RunBinary(BinPath, AStdout);
  Result := True;
end;

const
  SrcDivByZeroCaught =
    'program P;' + LineEnding +
    'uses SysUtils;' + LineEnding +
    'var a, b: Int;' + LineEnding +
    'begin' + LineEnding +
    '  a := 10; b := 0;' + LineEnding +
    '  try' + LineEnding +
    '    WriteLn(a div b)' + LineEnding +
    '  except' + LineEnding +
    '    on E: EDivByZero do WriteLn(''caught: '' + E.Message)' + LineEnding +
    '  end;' + LineEnding +
    '  WriteLn(''after'')' + LineEnding +
    'end.';

  SrcModByZeroCaught =
    'program P;' + LineEnding +
    'uses SysUtils;' + LineEnding +
    'var a, b: Int;' + LineEnding +
    'begin' + LineEnding +
    '  a := 10; b := 0;' + LineEnding +
    '  try' + LineEnding +
    '    WriteLn(a mod b)' + LineEnding +
    '  except' + LineEnding +
    '    on E: EDivByZero do WriteLn(''mod caught'')' + LineEnding +
    '  end' + LineEnding +
    'end.';

const
  { Declares an external from a library that does not exist.  The function is
    never called, but the parser collects the library into Prog.LinkLibs at
    parse time, so the driver must still emit -lnosuchlib_blaise_xyz on the link
    line — which the system linker then rejects.  If the -l<name> propagation
    were broken (no flag emitted), the link would SUCCEED. }
  SrcMissingExternalLib =
    'program P;' + LineEnding +
    'function f(X: Int): Int;' +
    ' external ''nosuchlib_blaise_xyz'' name ''nope'';' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(''unreached'')' + LineEnding +
    'end.';

procedure TCLIContractTests.TestExternalLib_MissingLib_FailsLink_Native;
var SrcPath, BinPath, Out_: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  SrcPath := WriteScratchSource(SrcMissingExternalLib);
  BinPath := FScratch + 'cli_misslib_nat_' + IntToStr(FCounter);
  { --linker external: the toolchain linker emits and consumes -l<name>, so a
    missing library fails at LINK time with "cannot find -l<name>".  (The
    internal linker instead records a DT_NEEDED and would fail at RUN time when
    the loader can't find the .so — a different contract, not tested here.) }
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native',
    '--linker', 'external',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertTrue('link must fail (missing library)', EC <> 0);
  AssertTrue('linker reports the -l<name> it could not find',
    Pos('nosuchlib_blaise_xyz', Out_) >= 0);
end;

procedure TCLIContractTests.TestLibm_FloatMath_NoLibm;
var SrcPath, BinPath, Out_, Dyn: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  { Sqrt (and all float math) now lowers to the pure-Pascal runtime.math
    RTL ($_BlaiseSqrtD), so a float-math binary must NOT link libm --
    the exact inverse of the pre-runtime.math contract this test used to
    pin.  GH #199 was the visible failure of the old scheme: the lib
    requirement was lost for cached/separately-compiled units and the
    binary died at run time with "undefined symbol: pow". }
  SrcPath := WriteScratchSource(
    'program p; var d: Float64; begin d := Sqrt(2.0); WriteLn(d > 1.0); end.');
  BinPath := FScratch + 'cli_libm_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('Sqrt program links (out: ' + Out_ + ')', 0, EC);
  Dyn := ReadelfDynamic(BinPath);
  if Dyn = '' then begin Ignore('readelf unavailable'); Exit; end;
  AssertTrue('float-math binary does NOT link libm (runtime.math replaces it)',
    Pos('libm.so', Dyn) < 0);
end;

procedure TCLIContractTests.TestLibm_NoFloatMath_NoLibm;
var SrcPath, BinPath, Out_, Dyn: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  { A program with no float math must NOT drag in libm — proves -lm is
    demand-driven, not on every link. }
  SrcPath := WriteScratchSource(
    'program p; begin WriteLn(6 * 7); end.');
  BinPath := FScratch + 'cli_nolibm_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('plain program links (out: ' + Out_ + ')', 0, EC);
  Dyn := ReadelfDynamic(BinPath);
  if Dyn = '' then begin Ignore('readelf unavailable'); Exit; end;
  AssertTrue('non-math binary does NOT link libm', Pos('libm.so', Dyn) < 0);
end;

procedure TCLIContractTests.TestLinkAuto_PureProgram_Freestanding;
var SrcPath, BinPath, Out_, Dyn: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  if not ElfHost() then
  begin
    Ignore('link modes are ELF-only; macOS always links dynamically');
    Exit;
  end;
  { A program binding no C libraries links FREESTANDING by default: no
    .dynamic section, no DT_NEEDED, no note on stderr. }
  SrcPath := WriteScratchSource(
    'program p; begin WriteLn(6 * 7); end.');
  BinPath := FScratch + 'cli_lmauto_pure_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('pure program links (out: ' + Out_ + ')', 0, EC);
  AssertTrue('no dynamic-link note for a freestanding link',
    Pos('linking dynamically', Out_) < 0);
  Dyn := ReadelfDynamic(BinPath);
  if Dyn = '' then begin Ignore('readelf unavailable'); Exit; end;
  AssertTrue('freestanding binary has no DT_NEEDED',
    Pos('(NEEDED)', Dyn) < 0);
end;

procedure TCLIContractTests.TestLinkAuto_ExternalLib_DynamicWithNote;
var SrcPath, BinPath, Out_, Dyn: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  if not ElfHost() then
  begin
    Ignore('link modes are ELF-only; macOS always links dynamically');
    Exit;
  end;
  { Binding an external C library flips the link to dynamic+libc and says
    so, naming the library. }
  SrcPath := WriteScratchSource(
    'program p; ' +
    'function sf(x: Float32): Float32; cdecl; external ''m'' name ''sinf''; ' +
    'begin WriteLn(sf(0.0) = 0.0); end.');
  BinPath := FScratch + 'cli_lmauto_lib_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('external-lib program links (out: ' + Out_ + ')', 0, EC);
  AssertTrue('note names the binding libraries',
    Pos('linking dynamically against libc: the program binds external C ' +
        'libraries (m)', Out_) >= 0);
  Dyn := ReadelfDynamic(BinPath);
  if Dyn = '' then begin Ignore('readelf unavailable'); Exit; end;
  { Soname substrings, not whole names: libm is libm.so.6 on Linux and
    libm.so.5 on FreeBSD; libc is libc.so.6 / libc.so.7. }
  AssertTrue('libm is a DT_NEEDED', Pos('libm.so', Dyn) >= 0);
  AssertTrue('libc is a DT_NEEDED', Pos('libc.so', Dyn) >= 0);
end;

procedure TCLIContractTests.TestLinkAuto_BareLibcSymbol_FallsBackWithNote;
var SrcPath, BinPath, Out_, Dyn: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  if not ElfHost() then
  begin
    Ignore('link modes are ELF-only; macOS always links dynamically');
    Exit;
  end;
  { A bare `external name` binding a libc-only symbol: the freestanding
    probe finds it unresolved and falls back to dynamic+libc, naming the
    SYMBOL in the note.  (A bare symbol the static RTL provides — getenv,
    getrlimit — stays freestanding and produces no note.) }
  SrcPath := WriteScratchSource(
    'program p; ' +
    'function tty(fd: Int): Int; cdecl; external name ''ttyname''; ' +
    'begin tty(0); WriteLn(1); end.');
  BinPath := FScratch + 'cli_lmauto_bare_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('bare-libc program links (out: ' + Out_ + ')', 0, EC);
  AssertTrue('note names the unresolved symbols',
    Pos('unresolved C symbols (ttyname)', Out_) >= 0);
  Dyn := ReadelfDynamic(BinPath);
  if Dyn = '' then begin Ignore('readelf unavailable'); Exit; end;
  AssertTrue('libc is a DT_NEEDED', Pos('libc.so', Dyn) >= 0);
end;

procedure TCLIContractTests.TestLinkStatic_ExternalLib_Errors;
var SrcPath, BinPath, Out_: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  if not ElfHost() then
  begin
    Ignore('link modes are ELF-only; macOS always links dynamically');
    Exit;
  end;
  { --static + external 'lib' is a contradiction: a freestanding binary
    cannot load shared libraries.  Hard error naming the libs. }
  SrcPath := WriteScratchSource(
    'program p; ' +
    'function sf(x: Float32): Float32; cdecl; external ''m'' name ''sinf''; ' +
    'begin WriteLn(sf(0.0) = 0.0); end.');
  BinPath := FScratch + 'cli_lmstatic_lib_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native', '--static',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertTrue('link must fail', EC <> 0);
  AssertTrue('error names the libraries',
    Pos('binds external C libraries (m)', Out_) >= 0);
end;

procedure TCLIContractTests.TestLinkStatic_UnresolvedSymbol_Errors;
var SrcPath, BinPath, Out_: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  if not ElfHost() then
  begin
    Ignore('link modes are ELF-only; macOS always links dynamically');
    Exit;
  end;
  { --static + a bare libc-only symbol: the pre-link probe names the
    symbols instead of dying mid-link with a bare undefined reference. }
  SrcPath := WriteScratchSource(
    'program p; ' +
    'function tty(fd: Int): Int; cdecl; external name ''ttyname''; ' +
    'begin tty(0); WriteLn(1); end.');
  BinPath := FScratch + 'cli_lmstatic_sym_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native', '--static',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertTrue('link must fail', EC <> 0);
  AssertTrue('error names the symbols',
    Pos('unresolved C symbols (ttyname)', Out_) >= 0);
end;

procedure TCLIContractTests.TestLinkDynamic_Flag_ForcesDynamic;
var SrcPath, BinPath, Out_, Dyn: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  if not ElfHost() then
  begin
    Ignore('link modes are ELF-only; macOS always links dynamically');
    Exit;
  end;
  { --dynamic forces the libc-linked PIE for a program that would
    otherwise go freestanding; explicit choice, so no note. }
  SrcPath := WriteScratchSource(
    'program p; begin WriteLn(6 * 7); end.');
  BinPath := FScratch + 'cli_lmdyn_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native', '--dynamic',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('pure program links dynamically (out: ' + Out_ + ')', 0, EC);
  AssertTrue('no note for an explicit mode',
    Pos('linking dynamically', Out_) < 0);
  Dyn := ReadelfDynamic(BinPath);
  if Dyn = '' then begin Ignore('readelf unavailable'); Exit; end;
  AssertTrue('libc is a DT_NEEDED', Pos('libc.so', Dyn) >= 0);
end;

procedure TCLIContractTests.TestLinkAuto_ExternalLib_BinaryRuns;
var SrcPath, BinPath, Out_, RunOut: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  { sinf(0) is 0, so the program prints TRUE — a value that could only come
    from a real call through the PLT into libm. }
  SrcPath := WriteScratchSource(
    'program p; ' +
    'function sf(x: Float32): Float32; cdecl; external ''m'' name ''sinf''; ' +
    'begin WriteLn(sf(0.0) = 0.0); end.');
  BinPath := FScratch + 'cli_lmauto_run_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('external-lib program links (out: ' + Out_ + ')', 0, EC);

  EC := RunBinary(BinPath, RunOut);
  AssertEquals('the dynamic binary runs (out: ' + RunOut + ')', 0, EC);
  AssertTrue('sinf(0) = 0 came back through libm (out: ' + RunOut + ')',
    Pos('TRUE', UpperCase(RunOut)) >= 0);
end;

procedure TCLIContractTests.TestPthread_NativeThreads_LinksLibpthread;
var SrcPath, BinPath, Out_, Dyn: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  { A native program that uses runtime.thread pulls libpthread via
    runtime.thread's `external 'pthread'` — the internal linker emits the
    DT_NEEDED (no hardcoded -lpthread).  The default binary is DYNAMIC on a
    libc host (Linux) but STATIC/freestanding on FreeBSD, where threads come
    from the static kernel leaf and there is no .dynamic section at all.  So
    key the assertion on the emitted ELF, not the host: IF the binary is
    dynamic (has any DT_NEEDED), libpthread must be among them; a fully static
    binary correctly has none.  This keeps the test valid on both the Linux and
    FreeBSD CI hosts. }
  SrcPath := WriteScratchSource(
    'program p; uses runtime.thread; begin WriteLn(GetCPUCount() > 0); end.');
  BinPath := FScratch + 'cli_pthr_nat_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('native threaded program links (out: ' + Out_ + ')', 0, EC);
  Dyn := ReadelfDynamic(BinPath);
  if Dyn = '' then begin Ignore('readelf unavailable'); Exit; end;
  if Pos('(NEEDED)', Dyn) >= 0 then
    { Dynamic host (Linux): libpthread must be a DT_NEEDED. }
    AssertTrue('dynamic native threaded binary links libpthread (DT_NEEDED)',
      Pos('libpthread.so', Dyn) >= 0)
  else
    { Freestanding host (FreeBSD): static binary, no shared-lib dependency. }
    AssertTrue('static native threaded binary has no DT_NEEDED',
      Pos('libpthread.so', Dyn) < 0);
end;

procedure TCLIContractTests.TestPthread_StaticThreads_NoNeeded;
var SrcPath, BinPath, Out_, Dyn: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  if not ElfHost() then
  begin
    Ignore('link modes are ELF-only; macOS always links dynamically');
    Exit;
  end;
  { A --static threaded binary is freestanding (no .dynamic section), so it must
    carry NO DT_NEEDED at all — threads come from the static kernel leaf, not
    libpthread.  Guards that AddNeededLib is skipped in static mode. }
  SrcPath := WriteScratchSource(
    'program p; uses runtime.thread; begin WriteLn(GetCPUCount() > 0); end.');
  BinPath := FScratch + 'cli_pthr_static_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native', '--static',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('static threaded program links (out: ' + Out_ + ')', 0, EC);
  Dyn := ReadelfDynamic(BinPath);
  if Dyn = '' then begin Ignore('readelf unavailable'); Exit; end;
  AssertTrue('static binary has no DT_NEEDED', Pos('(NEEDED)', Dyn) < 0);
end;

procedure TCLIContractTests.TestGetCPUCount_IsAPlausibleCount;
var SrcPath, BinPath, Out_, RunOut: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  { The program prints the count and then the verdict, so a failure message
    carries the bogus number rather than just 'FALSE'. }
  SrcPath := WriteScratchSource(
    'program p; uses runtime.thread; var N: Int; ' +
    'begin N := GetCPUCount(); WriteLn(N); ' +
    'WriteLn((N >= 1) and (N <= 4096)); end.');

  BinPath := FScratch + 'cli_ncpu_auto_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('threaded program links (out: ' + Out_ + ')', 0, EC);
  EC := RunBinary(BinPath, RunOut);
  AssertEquals('threaded binary runs (out: ' + RunOut + ')', 0, EC);
  AssertTrue('auto-profile GetCPUCount is a CPU count (out: ' + RunOut + ')',
    Pos('TRUE', UpperCase(RunOut)) >= 0);

  { --static takes the freestanding sysconf shim instead of the host libc; it
    must agree on the name it is being asked about.  ELF hosts only: macOS
    rejects --static (always dynamic against libSystem). }
  if not ElfHost() then Exit;
  BinPath := FScratch + 'cli_ncpu_static_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native', '--static',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('static threaded program links (out: ' + Out_ + ')', 0, EC);
  EC := RunBinary(BinPath, RunOut);
  AssertEquals('static threaded binary runs (out: ' + RunOut + ')', 0, EC);
  AssertTrue('static-profile GetCPUCount is a CPU count (out: ' + RunOut + ')',
    Pos('TRUE', UpperCase(RunOut)) >= 0);
end;

procedure TCLIContractTests.TestThreadStack_SizeAndRemaining_BothProfiles;
const
  { Each thread runs down to 16 KiB before the end of its stack, so a wrong
    bound crashes or stops too early.  The main thread's is measured only
    where it has a limit (-1 otherwise). }
  Src = '''
    program stk;
    uses SysUtils, Classes, runtime.thread;
    type
      TW = class(TThread)
        AtStart, Used: Int64;
        procedure Execute; override;
      end;
    { the bytes used between the caller and the turning point }
    function Down(AFrom: Int64): Int64;
    var
      F: array[0..511] of Byte;
    begin
      F[0] := 1;
      F[511] := F[0];
      if ThreadStackRemaining() < 16384 then
        Exit(AFrom - ThreadStackRemaining());
      Result := Down(AFrom) + F[511] - F[0];
    end;
    procedure TW.Execute;
    begin
      AtStart := ThreadStackRemaining();
      Used := Down(AtStart);
    end;
    procedure Check(ASize: Int64);
    var
      T: TW;
    begin
      T := TW.Create(True);
      T.StackSize := ASize;
      T.Start();
      T.WaitFor();
      if (T.AtStart < ASize - 131072) or (T.AtStart > ASize + 65536)
        or (T.Used < T.AtStart - 16384) then
        WriteLn('BAD ', ASize, ' ', T.AtStart, ' ', T.Used);
    end;
    var
      T: TW;
      Left: Int64;
    begin
      Check(262144);
      Check(1000001);
      Check(67108864);
      T := TW.Create(False);
      T.WaitFor();
      if (T.AtStart < 262144) or (T.Used < T.AtStart - 16384) then
        WriteLn('BAD default ', T.AtStart, ' ', T.Used);
      Left := ThreadStackRemaining();
      if (Left <> -1) and (Down(Left) < Left - 16384) then
        WriteLn('BAD main ', Left);
      WriteLn('checked');
    end.
    ''';
var
  SrcPath, BinPath, Out_, RunOut: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  SrcPath := WriteScratchSource(Src);
  BinPath := FScratch + 'cli_stk_dyn_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--dynamic', '--rtl-src', FRTLPath,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('links (out: ' + Out_ + ')', 0, EC);
  EC := RunBinary(BinPath, RunOut);
  AssertEquals('dynamic: runs (out: ' + RunOut + ')', 0, EC);
  AssertEquals('dynamic', 'checked', Trim(RunOut));

  if not ElfHost() then Exit;
  BinPath := FScratch + 'cli_stk_static_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--static', '--rtl-src', FRTLPath,
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('links freestanding (out: ' + Out_ + ')', 0, EC);
  EC := RunBinary(BinPath, RunOut);
  AssertEquals('static: runs (out: ' + RunOut + ')', 0, EC);
  AssertEquals('static', 'checked', Trim(RunOut));
end;

procedure TCLIContractTests.TestLinkerScriptLib_ResolvesToVersionedSoname_Native;

  { True if <ADir>/lib<AName>.so exists and is a GNU ld linker script — a text
    file naming its inputs via INPUT(...) or GROUP(...).  A real ELF .so is
    binary and contains no leading INPUT/GROUP token, so a substring probe on
    the loaded text is a safe discriminator (and avoids raw byte I/O). }
  function IsLinkerScript(const ADir, AName: string): Boolean;
  var Path, Txt: string; L: TStringList;
  begin
    Result := False;
    Path := ADir + '/lib' + AName + '.so';
    if not FileExists(Path) then Exit;
    L := TStringList.Create();
    try
      try
        L.LoadFromFile(Path);
      except
        Exit;
      end;
      Txt := L.Text;
    finally
      L.Free();
    end;
    Result := (Pos('INPUT', Txt) >= 0) or (Pos('GROUP', Txt) >= 0);
  end;

var
  SrcPath, BinPath, Out_, Dyn, LibName: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  { Find a system library whose lib<name>.so is a linker script.  ncurses is
    the reported case (Debian/Ubuntu: INPUT(libncurses.so.6 -ltinfo)); libm is
    the near-universal fallback (GROUP(libm.so.6 ...)).  If neither is a script
    on this host, the platform does not exhibit the bug — skip. }
  LibName := '';
  if IsLinkerScript('/usr/lib/x86_64-linux-gnu', 'ncurses')
     or IsLinkerScript('/lib/x86_64-linux-gnu', 'ncurses') then
    LibName := 'ncurses'
  else if IsLinkerScript('/usr/lib/x86_64-linux-gnu', 'm')
          or IsLinkerScript('/lib/x86_64-linux-gnu', 'm') then
    LibName := 'm';
  if LibName = '' then
  begin
    Ignore('no linker-script system lib on this host');
    Exit;
  end;
  { A native program declaring an external symbol from that lib.  We do not run
    it (ncurses needs a tty); we only inspect the emitted DT_NEEDED. }
  SrcPath := WriteScratchSource(
    'program p;' + LineEnding +
    'function ext_probe(): Int; external ''' + LibName +
      ''' name ''' + LibName + ''';' + LineEnding +
    'begin WriteLn(0); end.');
  BinPath := FScratch + 'cli_lnkscript_' + IntToStr(FCounter);
  EC := RunCompiler(['--source', SrcPath, '--backend', 'native',
    '--unit-path', FRTLPath, '--unit-path', FStdlibPath,
    '--output', BinPath], Out_);
  AssertEquals('native program with linker-script lib links (out: '
    + Out_ + ')', 0, EC);
  Dyn := ReadelfDynamic(BinPath);
  if Dyn = '' then begin Ignore('readelf unavailable'); Exit; end;
  { The versioned SONAME must appear, and the bare lib<name>.so linker-script
    name must NOT be recorded as a DT_NEEDED (that was the "file too short" bug). }
  AssertTrue('DT_NEEDED carries the versioned SONAME lib' + LibName + '.so.',
    Pos('lib' + LibName + '.so.', Dyn) >= 0);
  AssertTrue('bare linker-script name lib' + LibName
    + '.so is NOT a DT_NEEDED',
    Pos('[lib' + LibName + '.so]', Dyn) < 0);
end;

procedure TCLIContractTests.TestDivByZeroCaught_Native;
var Out_: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  AssertTrue('compile+run', CompileRunFull(SrcDivByZeroCaught, 'native', Out_, EC));
  AssertEquals('exit code 0 (exception caught, not SIGFPE)', 0, EC);
  AssertTrue('EDivByZero caught with message',
    Pos('caught: Division by zero', Out_) >= 0);
  AssertTrue('execution continued past the catch', Pos('after', Out_) >= 0);
end;

procedure TCLIContractTests.TestModByZeroCaught_Native;
var Out_: string; EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  AssertTrue('compile+run', CompileRunFull(SrcModByZeroCaught, 'native', Out_, EC));
  AssertEquals('exit code 0', 0, EC);
  AssertTrue('mod by zero caught', Pos('mod caught', Out_) >= 0);
end;

procedure TCLIContractTests.TestBareOutput_UnitArtefacts_NotWrittenToRoot;
var
  UnitPath, ProgPath, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('<toolchain-missing>'); Exit; end;
  { Regression: incremental compilation (default) compiles each used unit to
    its own .o/.bif via a worker.  The worker's output directory was derived
    from --output via IncludeTrailingPathDelimiter(ExtractFilePath(OutputFile)).
    For a bare --output filename (no directory part) ExtractFilePath returns ''
    and IncludeTrailingPathDelimiter('') yields '/', so the worker tried to
    write '/<unit>.o.bif.tmp' at the filesystem root and failed with
    'Cannot open file for writing: /<unit>.o.bif.tmp'.  The artefacts must land
    in the current directory instead. }
  UnitPath := FScratch + 'clidemo_unit.pas';
  WriteFile(UnitPath,
    'unit clidemo_unit;' + LineEnding +
    'interface' + LineEnding +
    'function Answer: Int;' + LineEnding +
    'implementation' + LineEnding +
    'function Answer: Int;' + LineEnding +
    'begin' + LineEnding +
    '  Result := 42' + LineEnding +
    'end;' + LineEnding +
    'end.');
  ProgPath := WriteScratchSource(
    'program cli_bareout;' + LineEnding +
    'uses clidemo_unit;' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(Answer())' + LineEnding +
    'end.');
  { Bare --output name (no '/') is the trigger; the unit is found via the
    scratch --unit-path. }
  EC := RunCompiler([
    '--source', ProgPath,
    '--unit-path', FScratch,
    '--unit-path', FRTLPath,
    '--unit-path', FStdlibPath,
    '--output', 'cli_bareout_bin'
  ], Out_);
  { The bare output name resolves relative to the compiler's CWD (the test
    runner's working directory): the program binary and the per-unit .o land
    there.  Remove them so the working tree stays clean. }
  if FileExists('cli_bareout_bin') then DeleteFile('cli_bareout_bin');
  if FileExists('clidemo_unit.o') then DeleteFile('clidemo_unit.o');
  AssertTrue('no root-path worker failure: ' + Out_,
    Pos('Cannot open file for writing: /', Out_) < 0);
  AssertTrue('no worker exception: ' + Out_,
    Pos('Worker exception', Out_) < 0);
  AssertEquals('bare --output compile exits 0: ' + Out_, 0, EC);
end;

{ ---- BLAISE_BACKEND env-var precedence ----
  These drive the real compiler binary with BLAISE_BACKEND set in the child's
  inherited environment (setenv in this process; the child inherits it across
  fork+exec).  The native driver's --assembler flag is the observable: only a
  native selection accepts it.  setenv/unsetenv are bound directly
  to libc (already linked); no SetEnvironmentVariable builtin is needed. }
function _setenv(Name, Value: Pointer; Overwrite: Int32): Int32;
  external name 'setenv';
function _unsetenv(Name: Pointer): Int32; external name 'unsetenv';

procedure SetBackendEnv(const AValue: string);
var
  Key: string;
begin
  Key := 'BLAISE_BACKEND';
  _setenv(PChar(Key), PChar(AValue), 1)
end;

procedure ClearBackendEnv;
var
  Key: string;
begin
  Key := 'BLAISE_BACKEND';
  _unsetenv(PChar(Key))
end;

procedure TCLIContractTests.TestBackendEnv_Native_AcceptsNativeOnlyFlag;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  { BLAISE_BACKEND=native routes to the native driver, which owns --assembler
    and compiles successfully. }
  Src := WriteScratchSource(
    'program cli_env_native;' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(1)' + LineEnding +
    'end.');
  SetBackendEnv('native');
  try
    EC := RunCompiler([
      '--source', Src,
      '--unit-path', FRTLPath,
      '--unit-path', FStdlibPath,
      '--assembler', 'internal',
      '--output', FScratch + 'cli_env_native_bin'
    ], Out_);
  finally
    ClearBackendEnv();
  end;
  AssertEquals('BLAISE_BACKEND=native must route to native (accepts --assembler): '
    + Out_, 0, EC);
end;

procedure TCLIContractTests.TestBackendEnv_InvalidValue_WarnsAndFallsBack;
var
  Src, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  { An unrecognised BLAISE_BACKEND value warns and falls back to the default
    (native) rather than aborting — so the native-only --assembler still
    compiles, and the warning names the offending value. }
  Src := WriteScratchSource(
    'program cli_env_bogus;' + LineEnding +
    'begin' + LineEnding +
    '  WriteLn(1)' + LineEnding +
    'end.');
  SetBackendEnv('bogus');
  try
    EC := RunCompiler([
      '--source', Src,
      '--unit-path', FRTLPath,
      '--unit-path', FStdlibPath,
      '--assembler', 'internal',
      '--output', FScratch + 'cli_env_bogus_bin'
    ], Out_);
  finally
    ClearBackendEnv();
  end;
  AssertEquals('invalid BLAISE_BACKEND must fall back to default (compiles): '
    + Out_, 0, EC);
  AssertTrue('invalid BLAISE_BACKEND must warn and name the value: ' + Out_,
    Pos('BLAISE_BACKEND=bogus', Out_) >= 0);
end;

{ ---- Registration ---- }

procedure TCLIContractTests.TestConfigUnitPath_DoesNotShadowCliUnitPath;
var
  Base, CfgDir, CliDir, BinDir, Src, Exe, Out_: string;
  Saved: string;
  Proc: TProcess;
  EC: Int;
begin
  if not CompilerAvailable() then begin Ignore('compiler unavailable'); Exit end;
  Base := FScratch + 'cfgorder/';
  CfgDir := Base + 'fromcfg/';
  CliDir := Base + 'fromcli/';
  BinDir := Base + 'bin/';
  ForceDirectories(CfgDir);
  ForceDirectories(CliDir);
  ForceDirectories(BinDir);
  WriteFile(CfgDir + 'cfgprobe.pas',
    'unit cfgprobe;' + LineEnding + 'interface' + LineEnding +
    'const Who = ''config'';' + LineEnding + 'implementation' + LineEnding + 'end.');
  WriteFile(CliDir + 'cfgprobe.pas',
    'unit cfgprobe;' + LineEnding + 'interface' + LineEnding +
    'const Who = ''cli'';' + LineEnding + 'implementation' + LineEnding + 'end.');
  { a copy of the compiler with its own blaise.cfg naming the config dir }
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := '/bin/cp';
    Proc.Parameters.Add(FCompiler);
    Proc.Parameters.Add(BinDir + 'blaise');
    Proc.Execute();
    Proc.WaitOnExit();
  finally
    Proc.Free();
  end;
  WriteFile(BinDir + 'blaise.cfg',
    'unit-path=' + CfgDir + LineEnding +
    'rtl-src=' + ProjectRoot() + 'compiler/src/main/pascal' + LineEnding);
  Src := WriteScratchSource(
    'program P;' + LineEnding + 'uses cfgprobe;' + LineEnding +
    'begin' + LineEnding + '  WriteLn(Who)' + LineEnding + 'end.');
  Exe := Base + 'probe';
  Saved := FCompiler;
  FCompiler := BinDir + 'blaise';
  try
    EC := RunCompiler(['--source', Src, '--unit-path', CliDir, '--output', Exe],
      Out_);
  finally
    FCompiler := Saved;
  end;
  AssertEquals('compiles: ' + Out_, 0, EC);
  AssertEquals('runs', 0, RunBinary(Exe, Out_));
  AssertEquals('the --unit-path unit wins', 'cli', Trim(Out_));
end;

procedure TCLIContractTests.TestLimitedAddressSpace_Compiles;
var
  Src, Out_: string;
  Rc: Int;
begin
  Rc := RunShell('test "$(uname -s)" = Linux && ulimit -v 1200000', Out_);
  if Rc <> 0 then
  begin
    Ignore('the system does not limit the address space');
    Exit;
  end;
  Src := FScratch + 'limited.pas';
  WriteFile(Src, 'program limited; uses SysUtils, Classes, contnrs, ' +
    'Generics.Collections; begin WriteLn(IntToStr(1)) end.');
  Rc := RunShell('ulimit -v 1200000; ''' + FCompiler + ''' --source ''' + Src +
    ''' --rtl-src ''' + FRTLPath + ''' --unit-path ''' + FStdlibPath +
    ''' --unit-cache ''' + FScratch + 'limited-cache'' --output ''' + FScratch +
    'limited''', Out_);
  AssertEquals('compiles: ' + Out_, 0, Rc);
end;

function TCLIContractTests.RunShell(const AScript: string;
  out ACombined: string): Int;
var
  Proc: TProcess;
  Chunk: string;
begin
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := '/bin/sh';
    Proc.Parameters.Add('-c');
    Proc.Parameters.Add(AScript);
    Proc.Execute();
    ACombined := '';
    repeat
      Chunk := Proc.ReadOutput();
      ACombined := ACombined + Chunk;
    until (Chunk = '') and not Proc.Running;
    Proc.WaitOnExit();
    Result := Proc.ExitCode;
  finally
    Proc.Free();
  end;
end;

function TCLIContractTests.MakeInstall(const ATag: string): string;
var
  Out_: string;
begin
  Result := FScratch + 'install_' + ATag + '/';
  RunShell('chmod -R u+w ''' + Result + ''' 2>/dev/null; rm -rf ''' + Result +
    '''', Out_);
  ForceDirectories(Result + 'inst');
  ForceDirectories(Result + 'work');
  ForceDirectories(Result + 'home');
  RunShell('cp ''' + FCompiler + ''' ''' + Result + 'inst/blaise''', Out_);
  WriteFile(Result + 'inst/blaise.cfg',
    'rtl-src=' + FRTLPath + LineEnding +
    'unit-path=' + FStdlibPath + LineEnding);
  WriteFile(Result + 'work/hello.pas',
    'program hello; begin WriteLn(42) end.' + LineEnding);
end;

procedure TCLIContractTests.TestInstall_RunViaPath_FindsConfigAndCache;
var
  R, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  R := MakeInstall('path');
  EC := RunShell('cd ''' + R + 'work'' && env -u BLAISE_RTL_SRC ' +
    '-u BLAISE_RTL_CACHE -u XDG_CACHE_HOME HOME=''' + R + 'home'' ' +
    'PATH=''' + R + 'inst'':/usr/bin:/bin blaise --source hello.pas ' +
    '--output hello && ./hello', Out_);
  AssertEquals('compiles and runs via PATH: ' + Out_, 0, EC);
  AssertTrue('prints 42: ' + Out_, Pos('42', Out_) >= 0);
  AssertTrue('RTL cached beside the installed binary',
    DirectoryExists(R + 'inst/rtl'));
end;

procedure TCLIContractTests.TestInstall_RunViaSymlink_UsesTheInstallDir;
var
  R, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  R := MakeInstall('link');
  ForceDirectories(R + 'bin');
  RunShell('ln -s ''' + R + 'inst/blaise'' ''' + R + 'bin/blaise''', Out_);
  EC := RunShell('cd ''' + R + 'work'' && env -u BLAISE_RTL_SRC ' +
    '-u BLAISE_RTL_CACHE -u XDG_CACHE_HOME HOME=''' + R + 'home'' ' +
    'PATH=''' + R + 'bin'':/usr/bin:/bin blaise --source hello.pas ' +
    '--output hello && ./hello', Out_);
  AssertEquals('compiles and runs via a symlink: ' + Out_, 0, EC);
  AssertTrue('prints 42: ' + Out_, Pos('42', Out_) >= 0);
  AssertTrue('RTL cached in the install directory',
    DirectoryExists(R + 'inst/rtl'));
  AssertFalse('nothing cached beside the link', DirectoryExists(R + 'bin/rtl'));
end;

procedure TCLIContractTests.TestInstall_ReadOnlyInstall_CachesUnderHome;
var
  R, Out_, Ignored: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  R := MakeInstall('ro');
  RunShell('chmod a-w ''' + R + 'inst''', Ignored);
  { root ignores the permission, so the case cannot arise there }
  if RunShell('touch ''' + R + 'inst/probe'' 2>/dev/null', Ignored) = 0 then
  begin
    RunShell('chmod u+w ''' + R + 'inst''', Ignored);
    Ignore('<install directory stays writable for this user>');
    Exit;
  end;
  EC := RunShell('cd ''' + R + 'work'' && env -u BLAISE_RTL_SRC ' +
    '-u BLAISE_RTL_CACHE -u XDG_CACHE_HOME HOME=''' + R + 'home'' ' +
    'PATH=''' + R + 'inst'':/usr/bin:/bin blaise --source hello.pas ' +
    '--output hello && ./hello', Out_);
  RunShell('chmod u+w ''' + R + 'inst''', Ignored);
  AssertEquals('compiles and runs from a read-only install: ' + Out_, 0, EC);
  AssertTrue('prints 42: ' + Out_, Pos('42', Out_) >= 0);
  AssertTrue('RTL cached under ~/.cache/blaise/rtl',
    DirectoryExists(R + 'home/.cache/blaise/rtl'));
end;

procedure TCLIContractTests.TestInstall_RtlCacheFlag_PlacesTheCache;
var
  R, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  R := MakeInstall('flag');
  EC := RunShell('cd ''' + R + 'work'' && env -u BLAISE_RTL_CACHE ' +
    'HOME=''' + R + 'home'' ''' + R + 'inst/blaise'' --source hello.pas ' +
    '--output hello --rtl-cache ''' + R + 'cache'' && ./hello', Out_);
  AssertEquals('compiles and runs: ' + Out_, 0, EC);
  AssertTrue('RTL cached where --rtl-cache says', DirectoryExists(R + 'cache'));
  AssertFalse('nothing cached beside the binary', DirectoryExists(R + 'inst/rtl'));
end;

procedure TCLIContractTests.TestInstall_RtlCacheEnv_PlacesTheCache;
var
  R, Out_: string;
  EC: Int;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  R := MakeInstall('env');
  EC := RunShell('cd ''' + R + 'work'' && BLAISE_RTL_CACHE=''' + R +
    'cache'' HOME=''' + R + 'home'' ''' + R + 'inst/blaise'' --source ' +
    'hello.pas --output hello && ./hello', Out_);
  AssertEquals('compiles and runs: ' + Out_, 0, EC);
  AssertTrue('RTL cached where $BLAISE_RTL_CACHE says',
    DirectoryExists(R + 'cache'));
  AssertFalse('nothing cached beside the binary', DirectoryExists(R + 'inst/rtl'));
end;

procedure TCLIContractTests.TestPrintUnitPaths_FlagsThenConfigThenRtl;
var
  R, Out_, Extra: string;
  EC: Int;
  L: TStringList;
begin
  if not CompilerAvailable() then
  begin
    Ignore('<toolchain-missing>');
    Exit;
  end;
  R := MakeInstall('paths');
  Extra := R + 'work';
  EC := RunShell('cd ''' + R + 'work'' && env -u BLAISE_RTL_SRC ' +
    'HOME=''' + R + 'home'' ''' + R + 'inst/blaise'' --print-unit-paths ' +
    '--unit-path ''' + Extra + '''', Out_);
  AssertEquals('exit 0: ' + Out_, 0, EC);
  L := TStringList.Create();
  try
    L.Text := Out_;
    AssertEquals('one line per directory: ' + Out_, 3, L.Count);
    AssertEquals('the --unit-path first', Extra, ExcludeTrailingPathDelimiter(L[0]));
    AssertEquals('then the config''s unit-path',
      ExcludeTrailingPathDelimiter(FStdlibPath), ExcludeTrailingPathDelimiter(L[1]));
    AssertEquals('then the RTL source',
      ExcludeTrailingPathDelimiter(FRTLPath), ExcludeTrailingPathDelimiter(L[2]));
  finally
    L.Free();
  end;
end;

initialization
  RegisterTest(TCLIContractTests);

end.
