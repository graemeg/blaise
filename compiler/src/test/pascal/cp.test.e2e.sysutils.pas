{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.sysutils;

{ E2E tests for file I/O, CLI arguments, OS utility functions, and process
  management built-ins. }

interface

uses
  blaise.testing, classes, sysutils, blaise.codegen.target, cp.test.e2e.base;

type
  [Threaded]
  TE2ESysUtilsTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_ListDir_ReturnsWholeNames;
    procedure TestRun_FileOps_MadeByTheProgram;
    { the platform operations the compiler itself needs (M6): the target of
      a symbolic link, and the executable bit an ELF link sets.  On Windows
      neither exists: no link target, and marking succeeds as a no-op. }
    procedure TestRun_ReadLinkAndMakeExecutable;
    { Exec returns the command's exit code on every target (POSIX returned
      system()'s raw wait status, 768 for 'exit 3') }
    procedure TestRun_Exec_ReturnsExitCode;
    { drives and UNC paths on Windows; on POSIX 'C:' is a file name }
    procedure TestRun_ExtractFileDrive_ExpandFileName;
    { the platform's CSPRNG (M7): getentropy on POSIX, BCryptGenRandom on
      Windows; more than one getentropy call's 256 bytes in one request }
    procedure TestRun_RandomBytes;
    procedure TestRun_ParamStr_PrintsArg;
    procedure TestRun_ParamCount_WithArgs;
    procedure TestRun_ReadWriteFile_RoundTrip;
    { A file whose stat size is 0 although it has content (a pipe on Linux,
      everything under /proc) is read to its end, not as empty. }
    procedure TestRun_ReadFile_ZeroStatSize_ReadsToEnd;
    procedure TestRun_FileExists_TrueAndFalse;
    procedure TestRun_GetEnvVar_Path;
    procedure TestRun_Halt_ExitCode;
    procedure TestRun_ChangeFileExt_ChangesExtension;
    procedure TestRun_ExtractFileName_ReturnsName;
    procedure TestRun_ExtractFilePath_ReturnsDir;
    procedure TestRun_IncludeTrailingPathDelimiter_AppendsSlash;
    procedure TestRun_GetProcessID_ReturnsNonZero;
    procedure TestRun_DirectoryExists_TrueAndFalse;
    procedure TestRun_GetTempDir_ReturnsPath;
    procedure TestRun_ForceDirectories_CreatesTree;
    { leg 13: ForceDirectories called as a bare STATEMENT (return discarded),
      then DirectoryExists confirms the tree was created.  Exercises the
      statement-context lowering (distinct from the expression form above). }
    procedure TestRun_ForceDirectories_Statement_CreatesTree;
    { any value-returning builtin called as a bare statement: its side effect
      happens, and a discarded managed result is released (no leak) }
    procedure TestRun_BuiltinFunctions_AsStatements;
    procedure TestRun_BuiltinFunctions_AsStatements_LeakFree;
    procedure TestRun_Sleep_DoesNotCrash;
    procedure TestRun_ProcessBuiltins_CapturesOutput;
    procedure TestRun_ProcessBuiltins_ExitCode;
    { New tests for Step 5 builtins }
    procedure TestRun_RenameFile_Works;
    procedure TestRun_RenameFile_MissingSource_ReturnsFalse;
    procedure TestRun_SetCurrentDir_ChangesDir;
    procedure TestRun_ExtractFileExt_ReturnsExt;
    procedure TestRun_BoolToStr_TrueAndFalse;
    procedure TestRun_SameFileName_ExactMatch;
    procedure TestRun_PlatformConstants;
    procedure TestRun_GetCurrentDir_ReturnsNonEmpty;
    procedure TestRun_FileAge_ReturnsTimestamp;
    { stat a known file through the RTL and check the struct stat accessors
      against a kernel-filled buffer: ReadFile's length (st_size) is the
      file's size, FileAge (st_mtime) matches the system stat tool, and
      DirectoryExists (st_mode) tells the file from its directory.  Runs
      natively, so each host checks its own layout (the sentinel tests in
      cp.test.platformlayout.* cover the foreign ones). }
    procedure TestRun_StatKnownFile_SizeMtimeMode;
    procedure TestRun_StrToIntDef_ValidAndInvalid;
    procedure TestRun_StrToInt64Def_ValidAndInvalid;
    procedure TestRun_StrToInt_RaisesOnInvalid;
    procedure TestRun_StrToInt_SurroundingWhitespace_Raises;
    procedure TestRun_StrToInt64_RaisesOnInvalid;
    procedure TestRun_StrToInt_OutOfRange_RaisesAndHexForms;
  end;

implementation

procedure TE2ESysUtilsTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-sysutils');
end;

const
  SrcParamStrPrint =
    '''
        program P;
        begin
          WriteLn(ParamStr(1))
        end.
        ''';

  SrcParamCountPrint =
    '''
        program P;
        begin
          WriteLn(ParamCount())
        end.
        ''';

  SrcReadWriteFile =
    '''
        program P;
        var S: string;
        begin
          WriteFile(ParamStr(1), 'hello file');
          S := ReadFile(ParamStr(1));
          WriteLn(S)
        end.
        ''';

  SrcReadFileZeroStatSize =
    '''
        program P;
        type
          TFds = array[0..1] of Int32;
        function c_pipe(AFds: Pointer): Int32; cdecl; external 'c' name 'pipe';
        function c_write(AFd: Int32; ABuf: Pointer; ACount: UInt64): Int64; cdecl;
          external 'c' name 'write';
        function c_close(AFd: Int32): Int32; cdecl; external 'c' name 'close';
        { AMsg through a pipe, read back with ReadFile.  The writes stay under
          FreeBSD's direct-write size, which would block with no reader. }
        function ThroughPipe(const AMsg: string; out AGot: string): Boolean;
        var
          Fds: TFds;
          Done, N: Int;
        begin
          c_pipe(@Fds);
          Done := 0;
          while Done < Length(AMsg) do
          begin
            N := Length(AMsg) - Done;
            if N > 2000 then
              N := 2000;
            c_write(Fds[1], Pointer(AMsg) + Done, UInt64(N));
            Done := Done + N;
          end;
          c_close(Fds[1]);
          { FreeBSD's /dev/fd holds only 0 to 2 unless fdescfs is mounted }
          Result := FileExists('/dev/fd/' + IntToStr(Fds[0]));
          if Result then
            AGot := ReadFile('/dev/fd/' + IntToStr(Fds[0]));
          c_close(Fds[0]);
        end;
        var
          Msg, S: string;
          I: Int;
        begin
          if ThroughPipe('piped content', S) then
            WriteLn('[', S, ']')
          else
            WriteLn('[piped content]');
          { past the 4 KiB chunks the rest is read in, so the result grows }
          Msg := '';
          for I := 1 to 1000 do
            Msg := Msg + '0123456789';
          if ThroughPipe(Msg, S) then
            WriteLn(S = Msg)
          else
            WriteLn(True);
          if FileExists('/proc/self/status') then
            WriteLn(Pos('Name:', ReadFile('/proc/self/status')) = 0)
          else
            WriteLn(True)
        end.
        ''';

  SrcFileExistsTest =
    '''
        program P;
        begin
          WriteLn(FileExists(ParamStr(1)));
          WriteLn(FileExists('__no_such_file_xyz__'))
        end.
        ''';

  SrcGetEnvVarTest =
    '''
        program P;
        var S: string;
        begin
          S := GetEnvVar('BLAISE_TEST_VAR');
          WriteLn(S)
        end.
        ''';

  SrcHaltTest =
    '''
        program P;
        begin
          WriteLn(42);
          Halt(7)
        end.
        ''';

  SrcChangeFileExtTest =
    '''
        program P;
        begin
          WriteLn(ChangeFileExt('test.pas', '.bak'));
          WriteLn(ChangeFileExt('noext', '.o'));
          WriteLn(ChangeFileExt('a.b.c', ''))
        end.
        ''';

  SrcExtractFileNameTest =
    '''
        program P;
        begin
          WriteLn(ExtractFileName('/usr/bin/ls'));
          WriteLn(ExtractFileName('ls'))
        end.
        ''';

  SrcExtractFilePathTest =
    '''
        program P;
        begin
          WriteLn(ExtractFilePath('/usr/bin/ls'));
          WriteLn('[' + ExtractFilePath('ls') + ']')
        end.
        ''';

  SrcIncludeTrailingPathDelimiterTest =
    '''
        program P;
        begin
          WriteLn(IncludeTrailingPathDelimiter('/usr/bin'));
          WriteLn(IncludeTrailingPathDelimiter('/usr/bin/'))
        end.
        ''';

  SrcGetProcessID =
    '''
        program P;
        begin
          WriteLn(GetProcessID())
        end.
        ''';

  SrcDirectoryExists =
    '''
        program P;
        begin
          WriteLn(DirectoryExists(GetTempDir()));
          WriteLn(DirectoryExists(GetTempDir() + '__no_such_dir__'))
        end.
        ''';

  SrcGetTempDir =
    '''
        program P;
        begin
          WriteLn(GetTempDir())
        end.
        ''';

  SrcForceDirectories =
    '''
        program P;
        var Dir: string;
        begin
          Dir := ParamStr(1);
          WriteLn(ForceDirectories(Dir));
          WriteLn(DirectoryExists(Dir))
        end.
        ''';

  { statement-context ForceDirectories: the result is discarded (leg 13) }
  SrcForceDirectoriesStmt =
    '''
        program P;
        var Dir: string;
        begin
          Dir := ParamStr(1);
          ForceDirectories(Dir);
          WriteLn(DirectoryExists(Dir))
        end.
        ''';

  { Value-returning builtins in statement position.  Before the semantic pass
    lowered these to their expression form, every one of them was an internal
    error in both native backends (only ForceDirectories / RemoveDir had a
    hand-written statement arm). }
  SrcBuiltinFunctionStmts =
    '''
        program P;
        var Dir: string;
        begin
          Dir := ParamStr(1);
          ForceDirectories(Dir);
          Exec('echo hi > ' + Dir + '/a.txt');
          RenameFile(Dir + '/a.txt', Dir + '/b.txt');
          WriteLn(FileExists(Dir + '/a.txt'), ' ', FileExists(Dir + '/b.txt'));
          SetCurrentDir(Dir);
          WriteLn(FileExists('b.txt'));
          Length(Dir);
          Pos('x', Dir);
          DirectoryExists(Dir);
          WriteLn('done')
        end.
        ''';

  { Discarded STRING results, many times over: each must be released. }
  SrcBuiltinFunctionStmtsLeak =
    '''
        program P;
        var I: Int; S: string;
        begin
          S := 'dir/name.pas';
          for I := 0 to 99 do
          begin
            GetTempDir();
            ExtractFileName(S);
            ChangeFileExt(S, '.bak');
            IntToStr(I);
            Copy(S, 0, 3)
          end;
          WriteLn('ok')
        end.
        ''';

  SrcSleepTest =
    '''
        program P;
        begin
          Sleep(1);
          WriteLn('ok')
        end.
        ''';

  SrcProcessBuiltinsCapture =
    '''
        program P;
        var
          H:     Pointer;
          Output: string;
          Chunk:  string;
        begin
          { the child is this program, so the test needs no host command }
          if ParamCount() > 0 then
          begin
            Write(ParamStr(1));
            Exit
          end;
          H := ProcessCreate();
          ProcessSetExe(H, ParamStr(0));
          ProcessAddArg(H, 'hello from process');
          ProcessExecute(H);
          Output := '';
          Chunk := ProcessReadOutput(H);
          while Chunk <> '' do
          begin
            Output := Output + Chunk;
            Chunk := ProcessReadOutput(H)
          end;
          ProcessWaitOnExit(H);
          ProcessFree(H);
          Write(Output)
        end.
        ''';

  SrcProcessBuiltinsExitCode =
    '''
        program P;

        { Run this program again with argument AArg; its exit code. }
        function RunChild(const AArg: string): Int;
        var
          H: Pointer;
          Chunk: string;
        begin
          H := ProcessCreate();
          ProcessSetExe(H, ParamStr(0));
          ProcessAddArg(H, AArg);
          ProcessExecute(H);
          Chunk := ProcessReadOutput(H);
          while Chunk <> '' do
            Chunk := ProcessReadOutput(H);
          ProcessWaitOnExit(H);
          Result := ProcessExitCode(H);
          ProcessFree(H)
        end;

        begin
          { the child is this program, so the test needs no host command }
          if ParamCount() > 0 then
            Halt(StrToInt(ParamStr(1)));
          WriteLn(IntToStr(RunChild('0')), ' ', IntToStr(RunChild('7')))
        end.
        ''';

procedure TE2ESysUtilsTests.TestRun_RandomBytes;
const
  Src = '''
    program P;
    function _RandomBytes(ABuf: Pointer; ACount: Int): Int32;
      external name '_RandomBytes';
    var
      A, B: array[0..599] of Byte;
      I, NonZeroA, Diff: Int;
    begin
      WriteLn(_RandomBytes(@A[0], 600), ' ', _RandomBytes(@B[0], 600), ' ',
        _RandomBytes(@A[0], 0));
      NonZeroA := 0;
      Diff := 0;
      for I := 0 to 599 do
      begin
        if A[I] <> 0 then Inc(NonZeroA);
        if A[I] <> B[I] then Inc(Diff);
      end;
      { 600 random bytes: some 2 are zero, and A and B agree in about 2 }
      WriteLn(NonZeroA > 550, ' ', Diff > 550);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, '1 1 1' + LineEnding + 'True True' + LineEnding, 0);
end;

procedure TE2ESysUtilsTests.TestRun_ExtractFileDrive_ExpandFileName;
const
  Src = '''
    program P;
    uses SysUtils;
    var
      Cwd: string;
    begin
      WriteLn('[', ExtractFileDrive('C:\a\b'), '] [',
        ExtractFileDrive('\\srv\share\x'), '] [',
        ExtractFileDrive('/usr/lib'), ']');
      Cwd := GetCurrentDir();
      WriteLn(ExpandFileName('/a/b/../c/./d') =
        ExtractFileDrive(Cwd) + DirectorySeparator + 'a' +
        DirectorySeparator + 'c' + DirectorySeparator + 'd');
      WriteLn(ExpandFileName('x/../y') = ExpandFileName(Cwd) +
        DirectorySeparator + 'y');
      if DirectorySeparator = '\' then
      begin
        WriteLn(ExpandFileName('C:\a\..\b/c'));
        WriteLn(ExpandFileName('\\srv\share\p\..\q'));
      end
      else
      begin
        WriteLn(ExpandFileName('/'));
        WriteLn(ExpandFileName('/x/../../y'));
      end;
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  if E2ETargetDesc().OS = osWindows then
    AssertRTLRunsOnAll(Src,
      '[C:] [\\srv\share] []' + LineEnding +
      'True' + LineEnding +
      'True' + LineEnding +
      'C:\b\c' + LineEnding +
      '\\srv\share\q' + LineEnding, 0)
  else
    AssertRTLRunsOnAll(Src,
      '[] [] []' + LineEnding +
      'True' + LineEnding +
      'True' + LineEnding +
      '/' + LineEnding +
      '/y' + LineEnding, 0);
end;

procedure TE2ESysUtilsTests.TestRun_Exec_ReturnsExitCode;
const
  Src = '''
    program P;
    uses SysUtils;
    begin
      WriteLn(Exec('exit 0'), ' ', Exec('exit 3'), ' ', Exec('exit 255'));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, '0 3 255' + LineEnding, 0);
end;

procedure TE2ESysUtilsTests.TestRun_ReadLinkAndMakeExecutable;
const
  Src = '''
    program P;
    uses SysUtils;
    function _ReadLink(const Path: string): string; external name '_ReadLink';
    function _MakeExecutable(const Path: string): Int32;
      external name '_MakeExecutable';
    var
      D, F, L: string;
      Posix: Boolean;
    begin
      Posix := DirectorySeparator = '/';
      D := GetTempDir() + 'blaise_rlmx_' + IntToStr(GetProcessID());
      ForceDirectories(D);
      F := D + DirectorySeparator + 'run.sh';
      WriteFile(F, '#!/bin/sh' + #10 + 'exit 7' + #10);
      WriteLn('[', _ReadLink(F), '] ', _MakeExecutable(F));
      WriteLn(_MakeExecutable(D + DirectorySeparator + 'missing') = 0);
      if Posix then
      begin
        WriteLn(Exec(F));
        L := D + '/link';
        Exec('ln -s run.sh ' + L);
        WriteLn('[', _ReadLink(L), ']');
        DeleteFile(L);
      end
      else
      begin
        WriteLn(7);
        WriteLn('[run.sh]');
      end;
      DeleteFile(F);
      RemoveDir(D);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src,
    '[] 1' + LineEnding +
    'True' + LineEnding +
    '7' + LineEnding +
    '[run.sh]' + LineEnding, 0);
end;

procedure TE2ESysUtilsTests.TestRun_FileOps_MadeByTheProgram;
const
  { The file and directory operations on paths the program makes itself, so
    it runs on any machine: '/' and the target's own separator both appear,
    and ListDir's order is the file system's. }
  Src = '''
    program P;
    uses SysUtils;
    var
      D, F, S, T: string;
    begin
      D := GetTempDir() + 'blaise_fileops_' + IntToStr(GetProcessID());
      WriteLn(ForceDirectories(D + '/sub' + DirectorySeparator + 'deeper'), ' ',
        DirectoryExists(D + DirectorySeparator + 'sub/deeper'));
      F := D + '/sub/data.txt';
      WriteLn(FileExists(F));
      WriteFile(F, 'hello');
      AppendFile(F, ' world');
      WriteLn(FileExists(F), ' ', ReadFile(F), ' ', Length(ReadFile(F)));
      WriteLn(FileAge(F) > 1700000000, ' ', FileAge(F + '.missing'));
      WriteLn(DirectoryExists(F), ' ', DirectoryExists(D + '/sub'));
      WriteLn(RenameFile(F, D + '/sub/moved.txt'), ' ', FileExists(F), ' ',
        ReadFile(D + '/sub/moved.txt'));
      S := ListDir(D + '/sub');
      WriteLn((S = 'deeper' + #10 + 'moved.txt') or (S = 'moved.txt' + #10 + 'deeper'));
      T := GetTempFileName(D, 'bfo');
      WriteLn(FileExists(T), ' ', Copy(ExtractFileName(T), 0, 3));
      DeleteFile(T);
      DeleteFile(D + '/sub/moved.txt');
      RemoveDir(D + '/sub/deeper');
      RemoveDir(D + '/sub');
      RemoveDir(D);
      WriteLn(FileExists(D + '/sub/moved.txt'), ' ', DirectoryExists(D))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src,
    'True True' + LineEnding +
    'False' + LineEnding +
    'True hello world 11' + LineEnding +
    'True -1' + LineEnding +
    'False True' + LineEnding +
    'True False hello world' + LineEnding +
    'True' + LineEnding +
    'True bfo' + LineEnding +
    'False False' + LineEnding, 0);
end;

procedure TE2ESysUtilsTests.TestRun_ListDir_ReturnsWholeNames;
var
  Dir, Src: string;
begin
  { ListDir must return each entry's WHOLE name.  On macOS the RTL bound the
    legacy getdirentries, whose 32-bit-inode dirent puts the name at offset
    8, while the Darwin layout reads the 64-bit-inode layout (name at 21):
    'alpha.txt' came back as 'lpha.txt'.  The entries are sorted
    case-insensitively so the expectation does not depend on directory
    order (a TStringList is case-sensitive by default, and Sorted := True
    did not sort at all until it was fixed -- the test passed or failed
    with the filesystem's listing order). }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  if not E2ERunsOnHost() then
  begin
    Ignore('the program runs on another machine and cannot see the test''s files'
      + ' (TestRun_FileOps_MadeByTheProgram covers it there)');
    Exit
  end;
  Dir := FScratch + '/listdir_probe';
  ForceDirectories(Dir);
  WriteFile(Dir + '/alpha.txt', 'a');
  WriteFile(Dir + '/Beta.pas', 'b');
  Src :=
    'program P;' + LineEnding +
    'uses SysUtils, Classes;' + LineEnding +
    'var L: TStringList;' + LineEnding +
    'begin' + LineEnding +
    '  L := TStringList.Create();' + LineEnding +
    '  L.Text := ListDir(''' + Dir + ''');' + LineEnding +
    '  L.CaseSensitive := False;' + LineEnding +
    '  L.Sorted := True;' + LineEnding +
    '  WriteLn(L.Count, '' '', L[0], '' '', L[1]);' + LineEnding +
    '  L.Free()' + LineEnding +
    'end.';
  AssertRTLRunsOnAll(Src, '2 alpha.txt Beta.pas' + LineEnding, 0);
end;

procedure TE2ESysUtilsTests.TestRun_ParamStr_PrintsArg;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run',
    CompileAndRun(SrcParamStrPrint, Output, RCode, ['hello']));
  AssertEquals('ParamStr(1) = hello', 'hello', Trim(Output));
end;

procedure TE2ESysUtilsTests.TestRun_ParamCount_WithArgs;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run',
    CompileAndRun(SrcParamCountPrint, Output, RCode, ['a', 'b', 'c']));
  AssertEquals('ParamCount = 3', '3', Trim(Output));
end;

procedure TE2ESysUtilsTests.TestRun_ReadWriteFile_RoundTrip;
var Output: string; RCode: Int; TmpFile: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  TmpFile := GetTempFileName('', 'blaise_rwtest');
  try
    { a program on another machine writes beside itself instead }
    if E2ERunsOnHost() then
      AssertTrue('compile+run',
        CompileAndRun(SrcReadWriteFile, Output, RCode, [TmpFile]))
    else
      AssertTrue('compile+run',
        CompileAndRun(SrcReadWriteFile, Output, RCode, [ExtractFileName(TmpFile)]));
    AssertEquals('ReadFile content', 'hello file', Trim(Output));
  finally
    if FileExists(TmpFile) then DeleteFile(TmpFile);
  end;
end;

procedure TE2ESysUtilsTests.TestRun_ReadFile_ZeroStatSize_ReadsToEnd;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run',
    CompileAndRun(SrcReadFileZeroStatSize, Output, RCode));
  AssertEquals('pipe and /proc content', '[piped content]' + LineEnding + 'True' + LineEnding + 'True',
    Trim(Output));
end;

procedure TE2ESysUtilsTests.TestRun_FileExists_TrueAndFalse;
var
  Output: string;
  RCode: Int;
  TmpFile: string;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  if not E2ERunsOnHost() then
  begin
    Ignore('the program runs on another machine and cannot see the test''s files'
      + ' (TestRun_FileOps_MadeByTheProgram covers it there)');
    Exit
  end;
  TmpFile := GetTempFileName('', 'blaise_fe_test');
  Lines := TStringList.Create();
  Lines.Add('x');
  Lines.SaveToFile(TmpFile);
  Lines.Free();
  try
    AssertTrue('compile+run',
      CompileAndRun(SrcFileExistsTest, Output, RCode, [TmpFile]));
    Lines := TStringList.Create();
    try
      Lines.Text := Trim(Output);
      AssertEquals('existing file = True', 'True', Lines.Strings[0]);
      AssertEquals('missing file = False', 'False', Lines.Strings[1]);
    finally
      Lines.Free();
    end;
  finally
    if FileExists(TmpFile) then DeleteFile(TmpFile);
  end;
end;

procedure TE2ESysUtilsTests.TestRun_GetEnvVar_Path;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcGetEnvVarTest, Output, RCode));
  AssertTrue('GetEnvVar(BLAISE_TEST_VAR) returns empty when unset',
    Trim(Output) = '');
end;

procedure TE2ESysUtilsTests.TestRun_Halt_ExitCode;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  CompileAndRun(SrcHaltTest, Output, RCode);
  AssertEquals('WriteLn before Halt', '42', Trim(Output));
  AssertEquals('Halt(7) sets exit code', 7, RCode);
end;

procedure TE2ESysUtilsTests.TestRun_ChangeFileExt_ChangesExtension;
var Output: string; RCode: Int; Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcChangeFileExtTest, Output, RCode));
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('test.pas->bak', 'test.bak', Lines.Strings[0]);
    AssertEquals('noext->o',      'noext.o',  Lines.Strings[1]);
    AssertEquals('a.b.c->empty',  'a.b',      Lines.Strings[2]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_ExtractFileName_ReturnsName;
var Output: string; RCode: Int; Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcExtractFileNameTest, Output, RCode));
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('/usr/bin/ls -> ls', 'ls', Lines.Strings[0]);
    AssertEquals('ls -> ls',          'ls', Lines.Strings[1]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_ExtractFilePath_ReturnsDir;
var Output: string; RCode: Int; Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcExtractFilePathTest, Output, RCode));
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('/usr/bin/ls -> /usr/bin/', '/usr/bin/', Lines.Strings[0]);
    AssertEquals('ls -> empty',              '[]',        Lines.Strings[1]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_IncludeTrailingPathDelimiter_AppendsSlash;
var Output: string; RCode: Int; Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run',
    CompileAndRun(SrcIncludeTrailingPathDelimiterTest, Output, RCode));
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    { the delimiter added is the target's own separator }
    AssertEquals('/usr/bin -> /usr/bin + separator',
      '/usr/bin' + TargetDirectorySeparator(E2ETargetDesc()), Lines.Strings[0]);
    AssertEquals('/usr/bin/ unchanged',   '/usr/bin/', Lines.Strings[1]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_GetProcessID_ReturnsNonZero;
var Output: string; RCode: Int; PID: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcGetProcessID, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  PID := StrToInt(Trim(Output));
  AssertTrue('PID > 0', PID > 0);
end;

procedure TE2ESysUtilsTests.TestRun_DirectoryExists_TrueAndFalse;
var Output: string; RCode: Int; Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcDirectoryExists, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('temp dir exists = True',  'True',  Lines.Strings[0]);
    AssertEquals('missing dir = False', 'False', Lines.Strings[1]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_GetTempDir_ReturnsPath;
var Output: string; RCode: Int; Dir: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcGetTempDir, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Dir := Trim(Output);
  AssertTrue('dir is non-empty', Length(Dir) > 0);
  AssertEquals('dir ends with the directory separator',
    TargetDirectorySeparator(E2ETargetDesc()), Copy(Dir, Length(Dir) - 1, 1));
end;

procedure TE2ESysUtilsTests.TestRun_ForceDirectories_CreatesTree;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
  Dir: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Dir := IncludeTrailingPathDelimiter(GetTempDir()) +
         'blaise_test_' + IntToStr(GetProcessID()) + '/a/b/c';
  try
    AssertTrue('compile+run',
      CompileAndRun(SrcForceDirectories, Output, RCode, [Dir]));
    AssertEquals('exit code 0', 0, RCode);
    Lines := TStringList.Create();
    try
      Lines.Text := Trim(Output);
      AssertEquals('ForceDirectories returned True', 'True', Lines.Strings[0]);
      AssertEquals('DirectoryExists returned True',  'True', Lines.Strings[1]);
    finally
      Lines.Free();
    end;
  finally
    RemoveDir(Dir);
    RemoveDir(ExtractFilePath(ExcludeTrailingPathDelimiter(Dir)));
    RemoveDir(ExtractFilePath(ExcludeTrailingPathDelimiter(
      ExtractFilePath(ExcludeTrailingPathDelimiter(Dir)))));
    RemoveDir(ExtractFilePath(ExcludeTrailingPathDelimiter(
      ExtractFilePath(ExcludeTrailingPathDelimiter(
        ExtractFilePath(ExcludeTrailingPathDelimiter(Dir)))))));
  end;
end;

procedure TE2ESysUtilsTests.TestRun_ForceDirectories_Statement_CreatesTree;
var
  Output: string;
  RCode: Int;
  Dir: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Dir := IncludeTrailingPathDelimiter(GetTempDir()) +
         'blaise_leg13_' + IntToStr(GetProcessID()) + '/p/q';
  try
    AssertTrue('compile+run',
      CompileAndRun(SrcForceDirectoriesStmt, Output, RCode, [Dir]));
    AssertEquals('exit code 0', 0, RCode);
    AssertEquals('DirectoryExists after statement-call', 'True', Trim(Output));
  finally
    RemoveDir(Dir);
    RemoveDir(ExtractFilePath(ExcludeTrailingPathDelimiter(Dir)));
    RemoveDir(ExtractFilePath(ExcludeTrailingPathDelimiter(
      ExtractFilePath(ExcludeTrailingPathDelimiter(Dir)))));
  end;
end;

procedure TE2ESysUtilsTests.TestRun_BuiltinFunctions_AsStatements;
var
  Output: string;
  RCode: Int;
  Dir: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Dir := IncludeTrailingPathDelimiter(GetTempDir()) +
         'blaise_bifstmt_' + IntToStr(GetProcessID());
  try
    AssertTrue('compile+run',
      CompileAndRun(SrcBuiltinFunctionStmts, Output, RCode, [Dir]));
    AssertEquals('exit code 0', 0, RCode);
    AssertEquals('side effects happened',
      'False True' + LineEnding + 'True' + LineEnding + 'done', Trim(Output));
  finally
    DeleteFile(Dir + '/b.txt');
    RemoveDir(Dir);
  end;
end;

procedure TE2ESysUtilsTests.TestRun_BuiltinFunctions_AsStatements_LeakFree;
begin
  AssertLeakFreeOnAll(SrcBuiltinFunctionStmtsLeak, 'ok');
end;

procedure TE2ESysUtilsTests.TestRun_Sleep_DoesNotCrash;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcSleepTest, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('output is ok', 'ok', Trim(Output));
end;

procedure TE2ESysUtilsTests.TestRun_ProcessBuiltins_CapturesOutput;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcProcessBuiltinsCapture, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('captured echo output', 'hello from process', Trim(Output));
end;

procedure TE2ESysUtilsTests.TestRun_ProcessBuiltins_ExitCode;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcProcessBuiltinsExitCode, Output, RCode));
  AssertEquals('program exit code 0', 0, RCode);
  AssertEquals('children exit with 0 and 7', '0 7', Trim(Output));
end;

const
  SrcRenameFileWorks =
    '''
        program P;
        var OldName, NewName: string;
        begin
          OldName := ParamStr(1);
          NewName := ParamStr(2);
          WriteFile(OldName, 'rename-me');
          WriteLn(RenameFile(OldName, NewName));
          WriteLn(FileExists(OldName));
          WriteLn(FileExists(NewName))
        end.
        ''';

  SrcRenameFileMissing =
    '''
        program P;
        begin
          WriteLn(RenameFile('__no_such_source_xyz__', '__no_such_dest_xyz__'))
        end.
        ''';

  SrcSetCurrentDir =
    '''
        program P;
        var D: string;
        begin
          WriteLn(SetCurrentDir(GetTempDir()));
          D := GetCurrentDir();
          WriteLn(Length(D) > 0)
        end.
        ''';

  SrcExtractFileExt =
    '''
        program P;
        begin
          WriteLn(ExtractFileExt('/foo/bar.txt'));
          WriteLn(ExtractFileExt('noext'));
          WriteLn(ExtractFileExt('/usr/bin/ls.sh'))
        end.
        ''';

  SrcBoolToStr =
    '''
        program P;
        uses SysUtils;
        begin
          WriteLn(BoolToStr(True));
          WriteLn(BoolToStr(False))
        end.
        ''';

  SrcSameFileName =
    '''
        program P;
        uses SysUtils;
        begin
          WriteLn(SameFileName('a/b.pas', 'a/b.pas'));
          WriteLn(SameFileName('a/b.pas', 'a/c.pas'))
        end.
        ''';

  SrcPlatformConstants =
    '''
        program P;
        begin
          WriteLn(Length(LineEnding), ' ', Ord(LineEnding[Length(LineEnding) - 1]));
          WriteLn(DirectorySeparator);
          WriteLn(PathSeparator)
        end.
        ''';

  SrcGetCurrentDir =
    '''
        program P;
        begin
          WriteLn(Length(GetCurrentDir()) > 0)
        end.
        ''';

  SrcFileAge =
    '''
        program P;
        var Age: Int64;
        begin
          Age := FileAge(ParamStr(1));
          WriteLn(Age > 0);
          WriteLn(FileAge('__no_such_file_xyz__'))
        end.
        ''';

procedure TE2ESysUtilsTests.TestRun_RenameFile_Works;
var
  Output: string;
  RCode: Int;
  OldFile, NewFile: string;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  OldFile := GetTempFileName('', 'blaise_rename_old');
  NewFile := OldFile + '.renamed';
  try
    AssertTrue('compile+run',
      CompileAndRun(SrcRenameFileWorks, Output, RCode, [OldFile, NewFile]));
    AssertEquals('exit code 0', 0, RCode);
    Lines := TStringList.Create();
    try
      Lines.Text := Trim(Output);
      AssertEquals('RenameFile returns True',  'True',  Lines.Strings[0]);
      AssertEquals('old name gone (False)',    'False', Lines.Strings[1]);
      AssertEquals('new name exists (True)',   'True',  Lines.Strings[2]);
    finally
      Lines.Free();
    end;
  finally
    if FileExists(OldFile) then DeleteFile(OldFile);
    if FileExists(NewFile) then DeleteFile(NewFile);
  end;
end;

procedure TE2ESysUtilsTests.TestRun_RenameFile_MissingSource_ReturnsFalse;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcRenameFileMissing, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('RenameFile missing = False', 'False', Trim(Output));
end;

procedure TE2ESysUtilsTests.TestRun_SetCurrentDir_ChangesDir;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcSetCurrentDir, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('SetCurrentDir temp dir returns True', 'True', Lines.Strings[0]);
    AssertEquals('GetCurrentDir non-empty',         'True', Lines.Strings[1]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_ExtractFileExt_ReturnsExt;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcExtractFileExt, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('/foo/bar.txt -> .txt', '.txt', Lines.Strings[0]);
    AssertEquals('noext -> empty',       '',     Lines.Strings[1]);
    AssertEquals('/usr/bin/ls.sh -> .sh', '.sh', Lines.Strings[2]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_BoolToStr_TrueAndFalse;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcBoolToStr, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('BoolToStr(True)',  'True',  Lines.Strings[0]);
    AssertEquals('BoolToStr(False)', 'False', Lines.Strings[1]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_SameFileName_ExactMatch;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcSameFileName, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('identical names match',   'True',  Lines.Strings[0]);
    AssertEquals('different names differ',  'False', Lines.Strings[1]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_PlatformConstants;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcPlatformConstants, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    { the target's values, from the facts the compiler reads }
    AssertEquals('LineEnding',
      IntToStr(Length(TargetLineEnding(E2ETargetDesc()))) + ' 10',
      Lines.Strings[0]);
    AssertEquals('DirectorySeparator',
      TargetDirectorySeparator(E2ETargetDesc()), Lines.Strings[1]);
    AssertEquals('PathSeparator',
      TargetPathSeparator(E2ETargetDesc()), Lines.Strings[2]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_GetCurrentDir_ReturnsNonEmpty;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcGetCurrentDir, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('GetCurrentDir non-empty', 'True', Trim(Output));
end;

procedure TE2ESysUtilsTests.TestRun_FileAge_ReturnsTimestamp;
var
  Output: string;
  RCode: Int;
  TmpFile: string;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  if not E2ERunsOnHost() then
  begin
    Ignore('the program runs on another machine and cannot see the test''s files'
      + ' (TestRun_FileOps_MadeByTheProgram covers it there)');
    Exit
  end;
  TmpFile := GetTempFileName('', 'blaise_fileage_test');
  Lines := TStringList.Create();
  Lines.Add('x');
  Lines.SaveToFile(TmpFile);
  Lines.Free();
  try
    AssertTrue('compile+run',
      CompileAndRun(SrcFileAge, Output, RCode, [TmpFile]));
    Lines := TStringList.Create();
    try
      Lines.Text := Trim(Output);
      AssertEquals('existing file age > 0', 'True', Lines.Strings[0]);
      AssertEquals('missing file age = -1', '-1', Lines.Strings[1]);
    finally
      Lines.Free();
    end;
  finally
    if FileExists(TmpFile) then DeleteFile(TmpFile);
  end;
end;

procedure TE2ESysUtilsTests.TestRun_StatKnownFile_SizeMtimeMode;
const
  Src =
    '''
        program P;
        var F, D: string;
        begin
          F := ParamStr(1);
          D := ParamStr(2);
          WriteLn(Length(ReadFile(F)));
          WriteLn(FileAge(F));
          WriteLn(DirectoryExists(F), ' ', DirectoryExists(D))
        end.
        ''';
var
  Output, StatOut, Content: string;
  RCode, I: Int;
  Dir, TmpFile: string;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  if not E2ERunsOnHost() then
  begin
    Ignore('the program runs on another machine and cannot see the test''s files'
      + ' (TestRun_FileOps_MadeByTheProgram covers it there)');
    Exit
  end;
  Dir := FScratch + '/statfile';
  ForceDirectories(Dir);
  TmpFile := Dir + '/known.dat';
  Content := '';
  for I := 1 to 5000 do
    Content := Content + Chr(48 + I mod 10);
  WriteFile(TmpFile, Content);
  { the expected mtime from the system tool: GNU stat -c %Y, else BSD /
    macOS stat -f %m (GNU's -f is --file-system, so it must not go first) }
  if RunProc('/usr/bin/stat', ['-c', '%Y', TmpFile], StatOut) <> 0 then
    AssertEquals('stat -f %m', 0,
      RunProc('/usr/bin/stat', ['-f', '%m', TmpFile], StatOut));
  try
    AssertTrue('compile+run',
      CompileAndRun(Src, Output, RCode, [TmpFile, Dir]));
    AssertEquals('exit code', 0, RCode);
    Lines := TStringList.Create();
    try
      Lines.Text := Trim(Output);
      AssertEquals('st_size', '5000', Lines.Strings[0]);
      AssertEquals('st_mtime', Trim(StatOut), Lines.Strings[1]);
      AssertEquals('st_mode', 'False True', Lines.Strings[2]);
    finally
      Lines.Free();
    end;
  finally
    if FileExists(TmpFile) then DeleteFile(TmpFile);
  end;
end;

const
  SrcStrToIntDef =
    '''
        program P;
        uses SysUtils;
        begin
          WriteLn(StrToIntDef('42', -1));
          WriteLn(StrToIntDef('not-a-number', -1));
          WriteLn(StrToIntDef('', 99));
          WriteLn(StrToIntDef('-7', 0))
        end.
        ''';

  SrcStrToInt64Def =
    '''
        program P;
        uses SysUtils;
        begin
          WriteLn(StrToInt64Def('1234567890123', -1));
          WriteLn(StrToInt64Def('bad', -1));
          WriteLn(StrToInt64Def('', 77))
        end.
        ''';

procedure TE2ESysUtilsTests.TestRun_StrToIntDef_ValidAndInvalid;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcStrToIntDef, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('valid int',     '42', Lines.Strings[0]);
    AssertEquals('invalid int',   '-1', Lines.Strings[1]);
    AssertEquals('empty string',  '99', Lines.Strings[2]);
    AssertEquals('negative int',  '-7', Lines.Strings[3]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_StrToInt64Def_ValidAndInvalid;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcStrToInt64Def, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('valid int64',   '1234567890123', Lines.Strings[0]);
    AssertEquals('invalid int64', '-1',            Lines.Strings[1]);
    AssertEquals('empty int64',   '77',            Lines.Strings[2]);
  finally
    Lines.Free();
  end;
end;

const
  SrcStrToIntRaises =
    '''
        program P;
        uses SysUtils;
        var
          N: Int;
        begin
          { valid input still parses }
          WriteLn(StrToInt('42'));
          WriteLn(StrToInt('-7'));
          { trailing non-digit chars must raise }
          try
            N := StrToInt('42abc');
            WriteLn('NO-RAISE ', N)
          except
            on E: EConvertError do WriteLn('caught: 42abc')
          end;
          { fully non-numeric must raise }
          try
            N := StrToInt('hello');
            WriteLn('NO-RAISE ', N)
          except
            on E: EConvertError do WriteLn('caught: hello')
          end;
          { empty string must raise }
          try
            N := StrToInt('');
            WriteLn('NO-RAISE ', N)
          except
            on E: EConvertError do WriteLn('caught: empty')
          end
        end.
        ''';

  SrcStrToInt64Raises =
    '''
        program P;
        uses SysUtils;
        var
          N: Int64;
        begin
          WriteLn(StrToInt64('1234567890123'));
          try
            N := StrToInt64('99bad');
            WriteLn('NO-RAISE ', N)
          except
            on E: EConvertError do WriteLn('caught: 99bad')
          end;
          try
            N := StrToInt64('');
            WriteLn('NO-RAISE ', N)
          except
            on E: EConvertError do WriteLn('caught: empty')
          end
        end.
        ''';

procedure TE2ESysUtilsTests.TestRun_StrToInt_SurroundingWhitespace_Raises;
const
  { BUG-025: StrToInt and StrToInt64 are strict -- whitespace around the
    digits is not part of an integer, so it raises EConvertError, leading or
    trailing, space or tab (docs/language-rationale.adoc, "StrToInt Does
    Not Skip Whitespace").  Trim first to accept it. }
  Src = '''
    program P;
    uses SysUtils;
    procedure Try32(const S, ALabel: string);
    var N: Int32;
    begin
      try
        N := StrToInt(S);
        WriteLn('NO-RAISE ', N)
      except
        on E: EConvertError do WriteLn('caught: ', ALabel)
      end
    end;
    procedure Try64(const S, ALabel: string);
    var N: Int64;
    begin
      try
        N := StrToInt64(S);
        WriteLn('NO-RAISE ', N)
      except
        on E: EConvertError do WriteLn('caught64: ', ALabel)
      end
    end;
    begin
      Try32(' 42', 'leading space');
      Try32('42 ', 'trailing space');
      Try32(#9 + '42', 'leading tab');
      Try32(' ', 'blank');
      Try64(' 1234567890123', 'leading space');
      Try64('1234567890123 ', 'trailing space');
      WriteLn(StrToInt(Trim(' 42 ')));
      WriteLn(StrToInt64(Trim(#9 + '-1234567890123' + #9)))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src,
    'caught: leading space' + #10 + 'caught: trailing space' + #10 +
    'caught: leading tab' + #10 + 'caught: blank' + #10 +
    'caught64: leading space' + #10 + 'caught64: trailing space' + #10 +
    '42' + #10 + '-1234567890123' + #10, 0);
end;

procedure TE2ESysUtilsTests.TestRun_StrToInt_RaisesOnInvalid;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcStrToIntRaises, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('valid int',      '42',           Lines.Strings[0]);
    AssertEquals('negative int',   '-7',           Lines.Strings[1]);
    AssertEquals('trailing chars', 'caught: 42abc', Lines.Strings[2]);
    AssertEquals('non-numeric',    'caught: hello', Lines.Strings[3]);
    AssertEquals('empty string',   'caught: empty', Lines.Strings[4]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_StrToInt64_RaisesOnInvalid;
var
  Output: string;
  RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcStrToInt64Raises, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('valid int64',    '1234567890123', Lines.Strings[0]);
    AssertEquals('trailing chars', 'caught: 99bad', Lines.Strings[1]);
    AssertEquals('empty string',   'caught: empty', Lines.Strings[2]);
  finally
    Lines.Free();
  end;
end;

procedure TE2ESysUtilsTests.TestRun_StrToInt_OutOfRange_RaisesAndHexForms;
const
  { A decimal value past the type's range raises rather than wrapping; a hex
    value may fill the whole width, so $FFFFFFFF is -1 for Int32, as in FPC
    and Delphi.  0x is accepted beside $. }
  Src = '''
    program P;
    uses SysUtils;

    procedure Try64(const S: string);
    var
      N: Int64;
    begin
      try
        N := StrToInt64(S);
        WriteLn(S, '=', N);
      except
        on E: EConvertError do WriteLn(S, ' raises');
      end;
    end;

    procedure Try32(const S: string);
    var
      N: Int;
    begin
      try
        N := StrToInt(S);
        WriteLn(S, '=', N);
      except
        on E: EConvertError do WriteLn(S, ' raises');
      end;
    end;

    begin
      Try64('9223372036854775807');
      Try64('-9223372036854775808');
      Try64('9223372036854775808');
      Try64('18446744073709551615');
      Try64('$FFFFFFFFFFFFFFFF');
      Try64('$10000000000000000');
      Try64('0x1F');
      Try64('-0X10');
      Try64('0x');
      Try32('2147483647');
      Try32('-2147483648');
      Try32('3000000000');
      Try32('$FFFFFFFF');
      Try32('$100000000');
      WriteLn(StrToIntDef('99999999999', 7));
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(Src, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('output',
    '9223372036854775807=9223372036854775807'#10 +
    '-9223372036854775808=-9223372036854775808'#10 +
    '9223372036854775808 raises'#10 +
    '18446744073709551615 raises'#10 +
    '$FFFFFFFFFFFFFFFF=-1'#10 +
    '$10000000000000000 raises'#10 +
    '0x1F=31'#10 +
    '-0X10=-16'#10 +
    '0x raises'#10 +
    '2147483647=2147483647'#10 +
    '-2147483648=-2147483648'#10 +
    '3000000000 raises'#10 +
    '$FFFFFFFF=-1'#10 +
    '$100000000 raises'#10 +
    '7'#10, Output);
end;

initialization
  RegisterTest(TE2ESysUtilsTests);

end.
