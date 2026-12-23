{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}
unit runtime.thread.windows;
// The pthread_* names over Windows threads and slim reader/writer locks
// (docs/windows-x86_64-backend-design.adoc, "runtime.thread.windows").
//
// runtime.thread and runtime.weak bind these through `external 'pthread'`, so
// by design decision D6 their call sites use the C convention, and every
// definition here is declared cdecl: on Windows each gets a foreign entry
// that takes the Win64 arguments.  The PE linker ignores the 'pthread' import
// metadata for symbols the link defines, so no pthread DLL is imported.
//
// A thread's start routine is a Blaise routine, called the internal way.
// _BlaiseThreadAtExit registers a handler the calling thread runs when its
// start routine returns, while its threadvars are still readable; for the
// main thread the at-exit list (__cxa_atexit) does the same job.

interface

{ Returns 0, or the GetLastError code that says why there is no thread. }
function pthread_create(Thread: Pointer; Attr: Pointer;
  StartRoutine: Pointer; Arg: Pointer): Int32; cdecl;
function pthread_join(Thread: Int64; RetVal: Pointer): Int32; cdecl;
{ Thread attributes, in the caller's 64-byte buffer: its first word is the
  stack size, 0 for the default.  pthread_create reserves that much and
  commits it as the thread uses it. }
function pthread_attr_init(Attr: Pointer): Int32; cdecl;
function pthread_attr_setstacksize(Attr: Pointer; StackSize: Int64): Int32; cdecl;
function pthread_attr_destroy(Attr: Pointer): Int32; cdecl;
{ Let the thread run on unjoined: its handle is closed now, and the system
  frees the thread when it ends. }
function pthread_detach(Thread: Int64): Int32; cdecl;
{ The calling thread's id (GetCurrentThreadId): equal for calls on one
  thread and different between threads running at once, which is all a
  caller may compare.  Not the handle pthread_create gave. }
function pthread_self: Int64;
{ The mutex buffer is runtime.thread's 64-byte block; an SRWLOCK is its
  first pointer-sized word.  Not recursive, as a default pthread mutex. }
function pthread_mutex_init(Mutex: Pointer; Attr: Pointer): Int32; cdecl;
function pthread_mutex_lock(Mutex: Pointer): Int32; cdecl;
function pthread_mutex_unlock(Mutex: Pointer): Int32; cdecl;
{ 0 when it took the lock, EBUSY (16) when another thread holds it; it
  never waits. }
function pthread_mutex_trylock(Mutex: Pointer): Int32; cdecl;
function pthread_mutex_destroy(Mutex: Pointer): Int32; cdecl;

{ Register Fn(Arg) to run when the calling thread ends.  Returns 0, or -1
  when the thread's list is full. }
function _BlaiseThreadAtExit(Fn, Arg: Pointer): Int32;

{ Flat function for runtime.thread's ThreadStackRemaining: the calling
  thread's own stack, from its lowest usable address to its end.  False on a
  fiber's stack. }
function _ThreadStackBounds(out ALow, AHigh: Pointer): Boolean;

implementation

function CreateThread(AAttributes: Pointer; AStackSize: UInt64;
  AStart: Pointer; AParam: Pointer; AFlags: UInt32;
  AThreadId: Pointer): Pointer; external 'kernel32' name 'CreateThread';
function WaitForSingleObject(AHandle: Pointer; AMilliseconds: UInt32): UInt32;
  external 'kernel32' name 'WaitForSingleObject';
{ Windows 8 and later. }
procedure GetCurrentThreadStackLimits(ALow, AHigh: Pointer);
  external 'kernel32' name 'GetCurrentThreadStackLimits';
function VirtualQuery(AAddress, ABuffer: Pointer; ALength: UInt64): UInt64;
  external 'kernel32' name 'VirtualQuery';
function GetCurrentThreadId: UInt32; external 'kernel32' name 'GetCurrentThreadId';
function GetLastError: UInt32; external 'kernel32' name 'GetLastError';
function CloseHandle(AHandle: Pointer): Int32;
  external 'kernel32' name 'CloseHandle';
procedure InitializeSRWLock(ALock: Pointer);
  external 'kernel32' name 'InitializeSRWLock';
procedure AcquireSRWLockExclusive(ALock: Pointer);
  external 'kernel32' name 'AcquireSRWLockExclusive';
procedure ReleaseSRWLockExclusive(ALock: Pointer);
  external 'kernel32' name 'ReleaseSRWLockExclusive';
{ A Windows BOOLEAN: non-zero when it took the lock. }
function TryAcquireSRWLockExclusive(ALock: Pointer): UInt8;
  external 'kernel32' name 'TryAcquireSRWLockExclusive';

function _BlaiseGetMem(Size: Int64): Pointer; external name '_BlaiseGetMem';
procedure _BlaiseFreeMem(Ptr: Pointer); external name '_BlaiseFreeMem';

const
  INFINITE = $FFFFFFFF;
  MAX_THREAD_EXIT = 16;
  STACK_SIZE_PARAM_IS_A_RESERVATION = $00010000;
  { The lowest pages of a stack the thread cannot use: the last page is never
    committed, and the guard page above it raises the stack overflow. }
  STACK_END_RESERVE = 3 * 4096;

type
  { What CreateThread hands the new thread: the start routine and its
    argument. }
  TThreadStart = record
    Start: Pointer;
    Arg: Pointer;
  end;
  PThreadStart = ^TThreadStart;
  PInt64 = ^Int64;
  PPointer = ^Pointer;

threadvar
  GExitFns: array[0..MAX_THREAD_EXIT - 1] of Pointer;
  GExitArgs: array[0..MAX_THREAD_EXIT - 1] of Pointer;
  GExitCount: Int;

{ Call Fn(Arg) the internal way and return its result. }
function CallRoutine(Fn, Arg: Pointer): Pointer; assembler; nostackframe;
asm
    movq %rdi, %r11
    movq %rsi, %rdi
    jmp  *%r11
end;

function _BlaiseThreadAtExit(Fn, Arg: Pointer): Int32;
var
  N: Int;
begin
  N := GExitCount;
  if N >= MAX_THREAD_EXIT then
    Exit(-1);
  GExitFns[N] := Fn;
  GExitArgs[N] := Arg;
  GExitCount := N + 1;
  Result := 0;
end;

function _ThreadStackBounds(out ALow, AHigh: Pointer): Boolean;
var
  { MEMORY_BASIC_INFORMATION, 48 bytes; AllocationBase is its second word }
  Info: array[0..5] of Int64;
  Low, High: Int64;
begin
  ALow := nil;
  AHigh := nil;
  Low := 0;
  High := 0;
  GetCurrentThreadStackLimits(@Low, @High);
  { A fiber switch changes the end the system records but not the start, so
    the pair cannot be trusted there.  The memory in use tells: on the
    thread's own stack it was reserved at the start. }
  Info[1] := 0;
  if VirtualQuery(@Info[0], @Info[0], SizeOf(Info)) = 0 then
    Exit(False);
  if (Low = 0) or (Info[1] <> Low) then
    Exit(False);
  ALow := Pointer(Low + STACK_END_RESERVE);
  AHigh := Pointer(High);
  Result := True;
end;

{ The routine CreateThread starts: Windows calls it, so it is cdecl. }
function ThreadEntry(AParam: Pointer): UInt32; cdecl;
var
  P: PThreadStart;
  Start, Arg: Pointer;
  I: Int;
begin
  P := PThreadStart(AParam);
  Start := P^.Start;
  Arg := P^.Arg;
  _BlaiseFreeMem(P);
  CallRoutine(Start, Arg);
  { the thread's exit handlers, last registered first }
  I := GExitCount - 1;
  while I >= 0 do
  begin
    CallRoutine(GExitFns[I], GExitArgs[I]);
    I := I - 1;
  end;
  GExitCount := 0;
  Result := 0;
end;

function pthread_attr_init(Attr: Pointer): Int32; cdecl;
begin
  PInt64(Attr)^ := 0;
  Result := 0;
end;

function pthread_attr_setstacksize(Attr: Pointer; StackSize: Int64): Int32; cdecl;
begin
  if StackSize < 0 then
    Exit(87);                       { ERROR_INVALID_PARAMETER }
  PInt64(Attr)^ := StackSize;
  Result := 0;
end;

function pthread_attr_destroy(Attr: Pointer): Int32; cdecl;
begin
  Result := 0;
end;

function pthread_create(Thread: Pointer; Attr: Pointer;
  StartRoutine: Pointer; Arg: Pointer): Int32; cdecl;
var
  P: PThreadStart;
  H: Pointer;
  StackSize: UInt64;
  Flags: UInt32;
begin
  P := PThreadStart(_BlaiseGetMem(SizeOf(TThreadStart)));
  if P = nil then
    Exit(8);                        { ERROR_NOT_ENOUGH_MEMORY }
  P^.Start := StartRoutine;
  P^.Arg := Arg;
  StackSize := 0;
  Flags := 0;
  if (Attr <> nil) and (PInt64(Attr)^ > 0) then
  begin
    { without the flag the size is what is committed at once, not reserved }
    StackSize := UInt64(PInt64(Attr)^);
    Flags := STACK_SIZE_PARAM_IS_A_RESERVATION;
  end;
  H := CreateThread(nil, StackSize, Pointer(@ThreadEntry), P, Flags, nil);
  if H = nil then
  begin
    { read before the free, which may change it }
    Result := Int32(GetLastError());
    _BlaiseFreeMem(P);
    if Result = 0 then
      Result := 8;
    Exit;
  end;
  PInt64(Thread)^ := Int64(H);
  Result := 0;
end;

function pthread_join(Thread: Int64; RetVal: Pointer): Int32; cdecl;
begin
  WaitForSingleObject(Pointer(Thread), INFINITE);
  CloseHandle(Pointer(Thread));
  if RetVal <> nil then
    PPointer(RetVal)^ := nil;
  Result := 0;
end;

function pthread_detach(Thread: Int64): Int32; cdecl;
begin
  if CloseHandle(Pointer(Thread)) <> 0 then
    Result := 0
  else
    Result := 3;                    { ESRCH }
end;

function pthread_self: Int64;
begin
  Result := GetCurrentThreadId();
end;

function pthread_mutex_init(Mutex: Pointer; Attr: Pointer): Int32; cdecl;
begin
  InitializeSRWLock(Mutex);
  Result := 0;
end;

function pthread_mutex_lock(Mutex: Pointer): Int32; cdecl;
begin
  AcquireSRWLockExclusive(Mutex);
  Result := 0;
end;

function pthread_mutex_unlock(Mutex: Pointer): Int32; cdecl;
begin
  ReleaseSRWLockExclusive(Mutex);
  Result := 0;
end;

function pthread_mutex_trylock(Mutex: Pointer): Int32; cdecl;
begin
  if TryAcquireSRWLockExclusive(Mutex) <> 0 then
    Result := 0
  else
    Result := 16;
end;

function pthread_mutex_destroy(Mutex: Pointer): Int32; cdecl;
begin
  Result := 0;
end;

end.
