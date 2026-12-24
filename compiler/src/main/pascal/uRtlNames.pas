{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ The names of the RTL's symbols that are written down somewhere.

  A routine or variable of an RTL unit (runtime.*, rtl.*, blaise_*) takes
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
  Classes;

{ True for a name that keeps its bare symbol: one defined by the RTL for the
  callers above, or one a system library defines and the RTL or the standard
  library binds.  Exact case, as symbols are. }
function IsReservedSymbol(const AName: string): Boolean;

{ The symbol of a routine or variable at program level. }
function ProgramSymName(const AName: string): string;

{ Appends the reserved names an RTL unit defines on some target: every list
  below but the system libraries' own. }
procedure AddRtlDefinedNames(ANames: TStringList);

{ Appends every reserved name. }
procedure AddReservedNames(ANames: TStringList);

implementation

uses
  Generics.Collections;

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
    'ConnectPending', 'FdExhausted', 'GetOsErrno', 'Interrupted',
    'OsErrorOf', 'WouldBlock', '_AddrInfoAddrOffset', '_AiAddrConfig',
    '_AtomicAddInt32', '_AtomicCASInt32', '_AtomicSubInt32',
    '_AtomicXchgPtr', '_BlaiseArcCos', '_BlaiseArcSin', '_BlaiseArcTan',
    '_BlaiseArcTan2', '_BlaiseCos', '_BlaiseCosh', '_BlaiseExp',
    '_BlaiseExpm1', '_BlaiseLn', '_BlaiseLog10', '_BlaiseLog2',
    '_BlaisePlatformInit', '_BlaisePow', '_BlaiseSin', '_BlaiseSinh',
    '_BlaiseTan', '_BlaiseTanh', '_BlaiseThreadAtExit', '_BlaiseTryGetMem',
    '_CivilFromDays', '_ClassAbandon', '_CleanupGuarded',
    '_ClockMonotonicId', '_DaysFromCivil', '_DynArrayUnwind',
    '_ElemsReleaseGuarded', '_EnvVector', '_ExcGetCurrent', '_ExcGetTop',
    '_ExcGetWalk', '_ExcReplace', '_ExcSetCurrent', '_ExcSetTop',
    '_ExcSetWalk', '_FFullFsync', '_FdClose', '_FdOpenAppend', '_FdOpenRead',
    '_FdOpenWrite', '_FdRead', '_FdSeek', '_FdSize', '_FdWrite',
    '_FiberSetStackBounds', '_FiberStackBounds', '_FormatFloatSpec',
    '_FsAccess', '_FsChmod', '_FsClose', '_FsFileSize', '_FsIsHidden',
    '_FsLock', '_FsMkdir', '_FsMoveToTrash', '_FsOpen', '_FsPread',
    '_FsPwrite', '_FsReadlink', '_FsRename', '_FsRmdir', '_FsSetModified',
    '_FsSymlink', '_FsSync', '_FsSyncDir', '_FsTruncate', '_FsUnlink',
    '_IsTerminal', '_KeventSize', '_LeakTrackDynArray', '_LeakTrackString',
    '_LeakTrackerResume', '_LeakTrackerSuspend', '_MapAnonFlag',
    '_MsgNoSignal', '_OCloExec', '_OExcl', '_ONonBlock', '_OutOfMemory',
    '_ParkWait', '_ParkWake', '_ParseWholeInt', '_PathKind', '_PathStat',
    '_ProcPid', '_ProcPollRead', '_ProcRelease', '_ProcSignal', '_ProcSpawn',
    '_ProcWait', '_RandomBytes', '_RunAtExitAndExit', '_SetConvertErrorHook',
    '_SetExceptionMessageHook', '_SetFileErrorHook', '_SetOutOfMemoryHook',
    '_SetRangeErrorHook', '_SetRuntimeErrorHooks', '_SoError',
    '_SoNoSigPipe', '_SoReuseAddr', '_SoReusePort', '_SockAddrIn4Fill',
    '_SockNonBlock', '_SolSocket', '_StatMtimeNsec', '_StringDisown',
    '_ThreadStackBounds', '_TimeDaysInMonth', '_TimeIsLeapYear', '_TimeJoin',
    '_TimeLocalOffsetSecs', '_TimeNow', '_TimeSplit', '_Utf8CountCodePoints',
    '_UtimeOmit', '_WatchAdd', '_WatchClose', '_WatchOpen',
    '_WatchOpenFlags', '_WatchRemove', '_WatchWait', '_WeakZeroSlots',
    '_WinFdAdd', '_WinFdAddFlags', '_WinFdClose', '_WinFdFlags',
    '_WinFdRemove', '_WinFdSetFlags', '_WinHandleOfFd',
    '_WinSetSocketCloser', '_WinSetSocketReceiver', '_WinSetSocketSender',
    '_blaise_getfp', '_blaise_longjmp');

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
  SYSTEM_NAMES: array[0..223] of string = (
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
    '__cxa_thread_atexit_impl', '__errno_location', '__error',
    '__getdirentries64', '__progname', '_exit', '_tlv_atexit', '_umtx_op',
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

var
  GReserved: TSet<string>;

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

initialization
  GReserved := TSet<string>.Create();
  AddNames(RTL_CALLED);
  AddNames(RTL_BOUND);
  AddNames(RTL_OTHER);
  AddNames(SYSTEM_NAMES);
end.
