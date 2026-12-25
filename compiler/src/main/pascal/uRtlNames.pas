{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ The names of the RTL's symbols that are written down somewhere.

  A routine or variable of an RTL unit (IsRtlUnitName) takes
  its unit's name as a prefix, as one of any other unit does -- except the
  ones below, which something reaches by their bare name: the code the
  backends emit, an `external name` clause, an asm block, the linker.

  The same list keeps a PROGRAM off those names.  A program's own routines
  and variables have no prefix, so one called `write` or `ReadFile` would be
  the definition the RTL's calls bind to: it gets a label of its own
  (ProgramSymName).

  A name missing here shows up as an undefined symbol when a program is
  linked.  TRtlNamesTests keeps the lists and the RTL sources in step. }
unit uRtlNames;

interface

uses
  Classes, Generics.Collections;

{ True for a name that keeps its bare symbol: one defined by the RTL for the
  callers above, or one a system library defines and the RTL or the standard
  library binds.  Exact case, as symbols are. }
function IsReservedSymbol(const AName: string): Boolean;

{ True for a label the compiler itself makes for a class or an interface
  ('typeinfo.TFoo').  The dot keeps such a label apart from every symbol that
  is made of Pascal or C names alone. }
function IsCompilerLabel(const AName: string): Boolean;

{ True for a symbol that only the RTL can define: a name of
  AddRtlDefinedNames, or one with an RTL unit's prefix. }
function IsRtlSymbol(const AName: string): Boolean;

{ The symbol of a routine or variable at program level. }
function ProgramSymName(const AName: string): string;

{ The symbol of AMember -- a method, a static variable, a class constant -- of
  the type whose symbol is AOwner, or of a routine nested in AOwner:
  'TFoo..Bar'.  An underscore would give TFoo's member Bar and a routine
  TFoo_Bar one symbol; a single dot is what the compiler's other labels have
  ('u.init').  The two classes of System that the backends name in full keep
  the underscore ('TObject_Destroy'). }
function MemberSymName(const AOwner, AMember: string): string;

{ True for a unit of the RTL: System and those the compiler ships in its RTL
  source directory.  Any other unit called runtime.* or rtl.* is an ordinary
  one. }
function IsRtlUnitName(const AName: string): Boolean;

{ Appends the names of the RTL's units, but for System. }
procedure AddRtlUnitNames(ANames: TStringList);

{ The assembly text ACode with every reference to a symbol S that ANames holds
  replaced by ProgramSymName(S): the program or unit has a routine or variable
  of the name, so its own code means that one and not the RTL's or a system
  library's.  ADarwin: the text spells symbols with a leading underscore.
  Instructions, registers, comments, strings and labels that the text defines
  itself are left alone. }
function OwnSymbolsInAsm(const ACode: string; ANames: TSet<string>;
  ADarwin: Boolean): string;

{ Appends the reserved names an RTL unit defines on some target: every list
  below but the system libraries' own. }
procedure AddRtlDefinedNames(ANames: TStringList);

{ Appends every reserved name. }
procedure AddReservedNames(ANames: TStringList);

implementation

uses
  SysUtils, StrUtils;

const
  { called by the code the backends emit }
  RTL_CALLED: array[0..164] of string = (
    'TObject_AfterConstruction', 'TObject_Destroy', 'TObject_ToString',
    '_AbstractMethodError', '_AppendFile', '_BlaiseCeilD', '_BlaiseFMod',
    '_BlaiseFabs', '_BlaiseFillByte', '_BlaiseFloorD', '_BlaiseFreeMem',
    '_BlaiseGetMem', '_BlaiseInit', '_BlaiseMove', '_BlaiseReallocMem',
    '_BlaiseSqrtD', '_ChangeFileExt', '_Chr', '_ClassAddRef', '_ClassAlloc',
    '_ClassCreate', '_ClassRelease', '_CurrentException',
    '_CurrentExceptionMessage', '_DeleteFile', '_DirectoryExists',
    '_DivByZero', '_DoubleToStr', '_DynArrayAddRef', '_DynArrayConcat',
    '_DynArrayCopy', '_DynArrayDeleteAt', '_DynArrayFromElems',
    '_DynArrayInsert', '_DynArrayLength', '_DynArrayRelease',
    '_DynArraySetLength', '_DynArraySetLengthAt', '_DynArraySetLengthM',
    '_DynElemsClass', '_DynElemsDynArray', '_DynElemsIntf',
    '_DynElemsRefEnv', '_DynElemsString', '_ExcludeTrailingPathDelimiter',
    '_Exec', '_ExtractFileDir', '_ExtractFileExt', '_ExtractFileName',
    '_ExtractFilePath', '_FileAge', '_FileExists', '_ForceDirectories',
    '_GetClassAttribute', '_GetCurrentDir', '_GetEnvVar', '_GetItab',
    '_GetMethodAttribute', '_GetMethodAttributeAt', '_GetProcessID',
    '_GetTempDir', '_GetTempFileName', '_HaltProgram', '_HasClassAttribute',
    '_HasMethodAttribute', '_ImplementsInterface',
    '_IncludeTrailingPathDelimiter', '_InheritsFrom', '_Int64ToStr',
    '_IntToStr', '_IsInstance', '_LeakTrackerEnable', '_LeakTrackerRegister',
    '_ListDir', '_MakeExecutable', '_MethodAddress', '_MethodAttributeCount',
    '_OrdAt', '_ParamCount', '_ParamStr', '_PopExcFrame', '_ProcessAddArg',
    '_ProcessCreate', '_ProcessExecute', '_ProcessExitCode', '_ProcessFree',
    '_ProcessReadOutput', '_ProcessRunning', '_ProcessSetExe',
    '_ProcessWaitOnExit', '_PushExcFrame', '_Raise', '_Raise_InvalidCast',
    '_Raise_RangeError', '_ReadFile', '_ReadLink', '_RemoveDir',
    '_RenameFile', '_Reraise', '_RunProgramTeardown', '_RuntimeError',
    '_SetArgs', '_SetCurrentDir', '_SetDiff', '_SetEqual', '_SetExclude',
    '_SetIn', '_SetInclude', '_SetInter', '_SetProgramTeardown',
    '_SetSubset', '_SetUnion', '_SingleToStr', '_Sleep',
    '_StaticSlotRegister', '_StaticSlotsRelease', '_StrToDouble',
    '_StrToInt64Checked', '_StrToIntChecked', '_StringAddRef',
    '_StringAppend', '_StringCompare', '_StringCompareText', '_StringConcat',
    '_StringCopy', '_StringDelete', '_StringEquals', '_StringFormatN',
    '_StringFormatVarRecs', '_StringFromPChar', '_StringLength',
    '_StringLowerCase', '_StringPos', '_StringPosEx', '_StringRelease',
    '_StringSameText', '_StringSetLength', '_StringTrim', '_StringUnique',
    '_StringUpperCase', '_SysWriteBool', '_SysWriteDouble', '_SysWriteInt',
    '_SysWriteInt64', '_SysWriteNewline', '_SysWritePChar',
    '_SysWriteSingle', '_SysWriteStr', '_SysWriteUInt64', '_ThreadVarArm',
    '_ThreadVarsRelease', '_UInt64ToStr', '_UnwindInit', '_UpCase',
    '_Utf8DecodeAt', '_WeakAddRef', '_WeakAssign', '_WeakAssignIntf',
    '_WeakClear', '_WeakLoad', '_WeakLoadIntf', '_WeakRelease', '_WriteFile',
    '_blaise_setjmp', '_start');

  { bound by an `external name` clause of the RTL or the standard library }
  RTL_BOUND: array[0..145] of string = (
    '_AddrInfoAddrOffset', '_AiAddrConfig', '_AtomicAddInt32',
    '_AtomicCASInt32', '_AtomicSubInt32', '_AtomicXchgPtr', '_BlaiseArcCos',
    '_BlaiseArcSin', '_BlaiseArcTan', '_BlaiseArcTan2', '_BlaiseCos',
    '_BlaiseCosh', '_BlaiseExp', '_BlaiseExpm1', '_BlaiseLn', '_BlaiseLog10',
    '_BlaiseLog2', '_BlaisePlatformInit', '_BlaisePow', '_BlaiseSin',
    '_BlaiseSinh', '_BlaiseTan', '_BlaiseTanh', '_BlaiseThreadAtExit',
    '_BlaiseTryGetMem', '_CivilFromDays', '_ClassAbandon', '_CleanupGuarded',
    '_ClockMonotonicId', '_ConnectPending', '_DaysFromCivil',
    '_DynArrayUnwind', '_ElemsReleaseGuarded', '_EnvVector',
    '_ExcGetCurrent', '_ExcGetTop', '_ExcGetWalk', '_ExcReplace',
    '_ExcSetCurrent', '_ExcSetTop', '_ExcSetWalk', '_FFullFsync', '_FdClose',
    '_FdExhausted', '_FdOpenAppend', '_FdOpenRead', '_FdOpenWrite',
    '_FdRead', '_FdSeek', '_FdSize', '_FdWrite', '_FiberSetStackBounds',
    '_FiberStackBounds', '_FormatFloatSpec', '_FsAccess', '_FsChmod',
    '_FsClose', '_FsFileSize', '_FsIsHidden', '_FsLock', '_FsMkdir',
    '_FsMoveToTrash', '_FsOpen', '_FsPread', '_FsPwrite', '_FsReadlink',
    '_FsRename', '_FsRmdir', '_FsSetModified', '_FsSymlink', '_FsSync',
    '_FsSyncDir', '_FsTruncate', '_FsUnlink', '_GetOsErrno', '_Interrupted',
    '_IsTerminal', '_KeventSize', '_LeakTrackDynArray', '_LeakTrackString',
    '_LeakTrackerResume', '_LeakTrackerSuspend', '_MapAnonFlag',
    '_MsgNoSignal', '_OCloExec', '_OExcl', '_ONonBlock', '_OsErrorOf',
    '_OutOfMemory', '_ParkWait', '_ParkWake', '_ParseWholeInt', '_PathKind',
    '_PathStat', '_ProcPid', '_ProcPollRead', '_ProcRelease', '_ProcSignal',
    '_ProcSpawn', '_ProcWait', '_RandomBytes', '_RunAtExitAndExit',
    '_SetConvertErrorHook', '_SetExceptionMessageHook', '_SetFileErrorHook',
    '_SetOutOfMemoryHook', '_SetRangeErrorHook', '_SetRuntimeErrorHooks',
    '_SoError', '_SoNoSigPipe', '_SoReuseAddr', '_SoReusePort',
    '_SockAddrIn4Fill', '_SockNonBlock', '_SolSocket', '_StatMtimeNsec',
    '_StringDisown', '_ThreadStackBounds', '_TimeDaysInMonth',
    '_TimeIsLeapYear', '_TimeJoin', '_TimeLocalOffsetSecs', '_TimeNow',
    '_TimeSplit', '_Utf8CountCodePoints', '_UtimeOmit', '_WatchAdd',
    '_WatchClose', '_WatchOpen', '_WatchOpenFlags', '_WatchRemove',
    '_WatchWait', '_WeakZeroSlots', '_WinFdAdd', '_WinFdAddFlags',
    '_WinFdClose', '_WinFdFlags', '_WinFdRemove', '_WinFdSetFlags',
    '_WinHandleOfFd', '_WinSetSocketCloser', '_WinSetSocketReceiver',
    '_WinSetSocketSender', '_WouldBlock', '_blaise_getfp', '_blaise_longjmp');

  { jumped to or called from asm blocks; and entry points that only tests and
    tools bind (allocator, unwinder and leak-tracker state, thread stacks) }
  RTL_OTHER: array[0..15] of string = (
    'AssignLayoutDarwin', 'AssignLayoutFreeBSD', 'AssignLayoutLinux',
    'CreateThreadWithStack', 'ThreadStackRemaining', '_AtomicAddInt64',
    '_AtomicCASPtr', '_BlaiseStartC', '_LeakTrackerIsEnabled',
    '_MemAbandonedArenaCount', '_MemArenaCount', '_MemRefuse',
    '_StaticThreadExitRun', '_UnwindLastWalk', '_sys_read', '_sys_write');

  { the system libraries' names: on the freestanding targets the runtime.*
    units define them, elsewhere the RTL and the standard library import them }
  SYSTEM_NAMES: array[0..227] of string = (
    'AcquireSRWLockExclusive', 'AddVectoredExceptionHandler', 'CancelIoEx',
    'CertCloseStore', 'CertEnumCertificatesInStore', 'CertOpenSystemStoreA',
    'CloseHandle', 'CompareStringOrdinal', 'CreateDirectoryW', 'CreateFileW',
    'CreateIoCompletionPort', 'CreatePipe', 'CreateProcessW',
    'CreateSymbolicLinkW', 'CreateThread', 'CreateWaitableTimerExW',
    'DeleteFileW', 'DeleteProcThreadAttributeList', 'DeviceIoControl',
    'ExitProcess', 'FindClose', 'FindFirstFileW', 'FindNextFileW',
    'FlushFileBuffers', 'GetCommandLineW', 'GetConsoleMode',
    'GetCurrentDirectoryW', 'GetCurrentProcess', 'GetCurrentProcessId',
    'GetCurrentThreadId', 'GetCurrentThreadStackLimits', 'GetDriveTypeW',
    'GetEnvironmentStringsW', 'GetEnvironmentVariableW',
    'GetExitCodeProcess', 'GetFileAttributesExW', 'GetFileAttributesW',
    'GetFileInformationByHandle', 'GetFileSizeEx', 'GetLastError',
    'GetModuleFileNameW', 'GetProcAddress', 'GetProcessId',
    'GetQueuedCompletionStatus', 'GetStdHandle', 'GetSystemInfo',
    'GetSystemTimePreciseAsFileTime', 'GetTempPathW', 'GetTickCount64',
    'GetTimeZoneInformation', 'InitializeProcThreadAttributeList',
    'InitializeSRWLock', 'LoadLibraryA', 'LockFileEx', 'MoveFileExW',
    'MultiByteToWideChar', 'PeekNamedPipe', 'QueryPerformanceCounter',
    'QueryPerformanceFrequency', 'ReadDirectoryChangesW', 'ReadFile',
    'ReleaseSRWLockExclusive', 'RemoveDirectoryW', 'SetConsoleCP',
    'SetConsoleMode', 'SetConsoleOutputCP', 'SetCurrentDirectoryW',
    'SetEndOfFile', 'SetErrorMode', 'SetFileAttributesW', 'SetFilePointerEx',
    'SetFileTime', 'SetHandleInformation', 'SetLastError',
    'SetThreadStackGuarantee', 'SetWaitableTimer', 'Sleep',
    'TerminateProcess', 'TryAcquireSRWLockExclusive', 'UnlockFileEx',
    'UpdateProcThreadAttribute', 'VirtualAlloc', 'VirtualFree',
    'VirtualProtect', 'VirtualQuery', 'WaitForSingleObject',
    'WideCharToMultiByte', 'WriteFile', '__cxa_atexit',
    '__ImageBase', '__cxa_thread_atexit_impl', '__errno_location', '__error',
    '__getdirentries64', '__libc_start1',
    '__libc_start_main', '__progname', '_exit', '_tls_index', '_tlv_atexit', '_umtx_op',
    'abort', 'accept', 'accept4', 'access', 'bind', 'chdir', 'chmod',
    'clock_gettime', 'close', 'connect', 'dlopen', 'dlsym', 'dup2',
    'environ', 'epoll_create1', 'epoll_ctl', 'epoll_wait', 'eventfd',
    'execve', 'execvp', 'exit', 'fcntl', 'fdatasync', 'flock', 'fork',
    'freeaddrinfo', 'fstat', 'fsync', 'ftruncate', 'futimens', 'getaddrinfo',
    'getcwd', 'getdirentries', 'getentropy', 'getenv', 'getpeername',
    'getpid', 'getrandom', 'getrlimit', 'getsockname', 'getsockopt',
    'gmtime_r', 'htons', 'inotify_add_watch', 'inotify_init1',
    'inotify_rm_watch', 'ioctl', 'isatty', 'kevent', 'kill', 'kqueue',
    'listen', 'localtime_r', 'lseek', 'lstat', 'main', 'memcmp', 'memcpy',
    'memmove', 'memset', 'mkdir', 'mkstemp', 'mmap', 'mprotect', 'mremap',
    'munmap', 'nanosleep', 'ntohs', 'open', 'pipe', 'poll', 'pread',
    'pthread_attr_destroy', 'pthread_attr_get_np', 'pthread_attr_getstack',
    'pthread_attr_init', 'pthread_attr_setstacksize',
    'pthread_cond_broadcast', 'pthread_cond_init',
    'pthread_cond_timedwait_relative_np', 'pthread_cond_wait',
    'pthread_create', 'pthread_detach', 'pthread_get_stackaddr_np',
    'pthread_get_stacksize_np', 'pthread_getattr_np', 'pthread_join',
    'pthread_mutex_destroy', 'pthread_mutex_init', 'pthread_mutex_lock',
    'pthread_mutex_trylock', 'pthread_mutex_unlock', 'pthread_self',
    'pwrite', 'read', 'readlink', 'recv', 'rename', 'rmdir',
    'sched_getaffinity', 'sched_yield', 'send', 'setenv', 'setrlimit',
    'setsockopt', 'shutdown', 'signal', 'socket', 'socketpair', 'stat',
    'strlen', 'symlink', 'sysarch', 'sysconf', 'sysctl', 'sysctlbyname',
    'system', 'thr_exit', 'thr_new', 'thr_self', 'time', 'timegm', 'unlink',
    'unsetenv', 'wait4', 'waitpid', 'write');

  { how the compiler's own labels start: identity token, virtual method table,
    interface method table and list, class and method names, field release,
    published methods, attributes, threadvars, static variables of generic
    instances }
  COMPILER_LABELS: array[0..12] of string = ('typeinfo.', 'vtable.', 'itab.',
    'impllist.', '__cn.', '__mn.', '_FieldCleanup.', 'methods.',
    'methattrs.', 'attrs.', '_tvn.', '_tvf.', 'gsv.');

  RTL_UNIT_NAMES: array[0..46] of string = (
    'rtl.platform', 'rtl.platform.abi', 'rtl.platform.layout.darwin',
    'rtl.platform.layout.freebsd', 'rtl.platform.layout.linux',
    'rtl.platform.layout.windows', 'rtl.platform.posix',
    'rtl.platform.watch.inotify', 'rtl.platform.watch.kqueue',
    'rtl.platform.watch.windows', 'rtl.platform.windows', 'runtime.arc',
    'runtime.atomic', 'runtime.civil', 'runtime.cstub', 'runtime.errno.darwin',
    'runtime.errno.freebsd', 'runtime.errno.linux',
    'runtime.errno.static.freebsd', 'runtime.errno.static.linux',
    'runtime.errno.windows', 'runtime.exc', 'runtime.float',
    'runtime.libc.freebsd', 'runtime.libc.linux', 'runtime.libc2.freebsd',
    'runtime.libc2.linux', 'runtime.math', 'runtime.mem',
    'runtime.net.windows', 'runtime.set', 'runtime.setjmp',
    'runtime.start.freebsd', 'runtime.start.linux',
    'runtime.start.static.freebsd', 'runtime.start.static.linux',
    'runtime.start.windows', 'runtime.str', 'runtime.syscall.freebsd',
    'runtime.syscall.linux', 'runtime.syscall.windows', 'runtime.thread',
    'runtime.thread.static.freebsd', 'runtime.thread.static.linux',
    'runtime.thread.windows', 'runtime.utf8', 'runtime.weak');

var
  GReserved: TSet<string>;
  GRtlUnits: TSet<string>;  { in lower case }
  GRtlDefined: TSet<string>;

procedure AddNames(const ANames: array of string);
var
  I: Int;
begin
  for I := 0 to High(ANames) do
    GReserved.Include(ANames[I]);
end;

procedure AddRtlDefinedNames(ANames: TStringList);
var
  I: Int;
begin
  for I := 0 to High(RTL_CALLED) do
    ANames.Add(RTL_CALLED[I]);
  for I := 0 to High(RTL_BOUND) do
    ANames.Add(RTL_BOUND[I]);
  for I := 0 to High(RTL_OTHER) do
    ANames.Add(RTL_OTHER[I]);
end;

procedure AddReservedNames(ANames: TStringList);
var
  I: Int;
begin
  AddRtlDefinedNames(ANames);
  for I := 0 to High(SYSTEM_NAMES) do
    ANames.Add(SYSTEM_NAMES[I]);
end;

function IsReservedSymbol(const AName: string): Boolean;
begin
  Result := GReserved.Contains(AName);
end;

function ProgramSymName(const AName: string): string;
begin
  { no Pascal identifier has a dot, and no unit is called `program` }
  if IsReservedSymbol(AName) then
    Result := 'program.' + AName
  else
    Result := AName;
end;

function MemberSymName(const AOwner, AMember: string): string;
begin
  if (AOwner = 'TObject') or (AOwner = 'TCustomAttribute') then
    Result := AOwner + '_' + AMember
  else
    Result := AOwner + '..' + AMember;
end;

function IsCompilerLabel(const AName: string): Boolean;
var
  I: Int;
begin
  for I := 0 to High(COMPILER_LABELS) do
    if (Length(AName) > Length(COMPILER_LABELS[I])) and
       (Copy(AName, 0, Length(COMPILER_LABELS[I])) = COMPILER_LABELS[I]) then
      Exit(True);
  Result := False;
end;

function IsRtlSymbol(const AName: string): Boolean;
var
  P: Int;
begin
  if GRtlDefined.Contains(AName) then
    Exit(True);
  { the unit's name ends at the first '.0' (MangleUnitPrefix, UnitInitSym) }
  P := Pos('.0', AName);
  Result := (P > 0) and GRtlUnits.Contains(Copy(AName, 0, P));
end;

function IsRtlUnitName(const AName: string): Boolean;
begin
  Result := SameText(AName, 'System') or GRtlUnits.Contains(LowerCase(AName));
end;

procedure AddRtlUnitNames(ANames: TStringList);
var
  I: Int;
begin
  for I := 0 to High(RTL_UNIT_NAMES) do
    ANames.Add(RTL_UNIT_NAMES[I]);
end;

{ True for a byte that can stand in a symbol. }
function IsSymbolByte(AByte: Int): Boolean;
begin
  Result := ((AByte >= 97) and (AByte <= 122)) or
    ((AByte >= 65) and (AByte <= 90)) or ((AByte >= 48) and (AByte <= 57)) or
    (AByte = Ord('_')) or (AByte = Ord('.')) or (AByte = Ord('$'));
end;

type
  { One walk over assembly text: OnWord sees each word with its place. }
  TAsmWords = class
    Code: string;
    Names: TSet<string>;
    Defined: TSet<string>;   { labels the text defines }
    Darwin: Boolean;
    Output: TStringBuilder;     { nil: only collect Defined }
    procedure Word(AFrom, ATo: Int; AIsFirst: Boolean);
    procedure Walk;
  end;

{ The word at AFrom up to ATo; AIsFirst: at the start of a statement. }
procedure TAsmWords.Word(AFrom, ATo: Int; AIsFirst: Boolean);
var
  W, Name: string;
  Label_, Register_: Boolean;
begin
  W := Copy(Code, AFrom, ATo - AFrom);
  Name := W;
  if Darwin then
  begin
    if (Length(W) < 2) or (W[0] <> Ord('_')) then
      Name := ''
    else
      Name := Copy(W, 1, Length(W) - 1);
  end;
  Label_ := AIsFirst and (ATo < Length(Code)) and (Code[ATo] = Ord(':'));
  if Output = nil then
  begin
    if Label_ and (Name <> '') then
      Defined.Include(Name);
    Exit;
  end;
  Register_ := (AFrom > 0) and (Code[AFrom - 1] = Ord('%'));
  if (Name <> '') and not AIsFirst and not Register_ and
     Names.Contains(Name) and not Defined.Contains(Name) then
  begin
    if Darwin then
      Output.Append('_');
    Output.Append(ProgramSymName(Name));
  end
  else
    Output.Append(W);
end;

procedure TAsmWords.Walk;
var
  I, From, N: Int;
  B, Next: Int;
  First: Boolean;
begin
  I := 0;
  N := Length(Code);
  First := True;
  while I < N do
  begin
    B := Code[I];
    Next := 0;
    if I + 1 < N then
      Next := Code[I + 1];
    From := I;
    if (B = Ord('/')) and (Next = Ord('*')) then
    begin
      I := I + 2;
      while (I < N) and
            not ((Code[I - 1] = Ord('*')) and (Code[I] = Ord('/')) and (I > From + 2)) do
        Inc(I);
      Inc(I);
    end
    { '#' starts a comment on x86-64 and an immediate on arm64 }
    else if ((B = Ord('/')) and (Next = Ord('/'))) or
            ((B = Ord('#')) and not Darwin) then
      while (I < N) and (Code[I] <> 10) do
        Inc(I)
    else if B = Ord('"') then
    begin
      Inc(I);
      while (I < N) and (Code[I] <> Ord('"')) do
      begin
        if Code[I] = 92 then
          Inc(I);
        Inc(I);
      end;
      Inc(I);
    end
    { a '$' in front is AT&T's immediate mark }
    else if IsSymbolByte(B) and (B <> Ord('$')) then
    begin
      while (I < N) and IsSymbolByte(Code[I]) do
        Inc(I);
      Self.Word(From, I, First);
      { a label leaves the statement to come }
      if not (First and (I < N) and (Code[I] = Ord(':'))) then
        First := False;
      Continue;
    end
    else
    begin
      if (B = 10) or (B = Ord(';')) then
        First := True;
      Inc(I);
    end;
    if I > N then
      I := N;
    if Output <> nil then
      Output.Append(Copy(Code, From, I - From));
  end;
end;

function OwnSymbolsInAsm(const ACode: string; ANames: TSet<string>;
  ADarwin: Boolean): string;
var
  W: TAsmWords;
begin
  W := TAsmWords.Create();
  W.Code := ACode;
  W.Names := ANames;
  W.Darwin := ADarwin;
  W.Defined := TSet<string>.Create();
  W.Walk();
  W.Output := TStringBuilder.Create();
  W.Walk();
  Result := W.Output.ToString();
end;

procedure InitUnits;
var
  I: Int;
  Names: TStringList;
begin
  Names := TStringList.Create();
  AddRtlDefinedNames(Names);
  GRtlDefined := TSet<string>.Create();
  for I := 0 to Names.Count - 1 do
    GRtlDefined.Include(Names.Strings[I]);
  GRtlUnits := TSet<string>.Create();
  for I := 0 to High(RTL_UNIT_NAMES) do
    GRtlUnits.Include(RTL_UNIT_NAMES[I]);
end;

initialization
  InitUnits();
  GReserved := TSet<string>.Create();
  AddNames(RTL_CALLED);
  AddNames(RTL_BOUND);
  AddNames(RTL_OTHER);
  AddNames(SYSTEM_NAMES);
end.
