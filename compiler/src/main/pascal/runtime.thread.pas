{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit runtime.thread;

{ POSIX thread primitives — direct bindings to pthread and sysconf.
  No C shim required; all functions use the standard C ABI which QBE
  already emits. }

interface

uses
  rtl.platform;   { GPlatformLayout — the per-OS sysconf name numbering }

{ Thread creation / join }
function pthread_create(Thread: Pointer; Attr: Pointer;
  StartRoutine: Pointer; Arg: Pointer): Int32;
  external 'pthread' name 'pthread_create';
function pthread_join(Thread: Int64; RetVal: Pointer): Int32;
  external 'pthread' name 'pthread_join';

{ Thread attributes -- callers allocate a 64-byte buffer (array[0..7] of
  Int64) and pass its address: pthread_attr_t is 56 bytes on Linux x86-64,
  64 on macOS and a pointer on FreeBSD. }
function pthread_attr_init(Attr: Pointer): Int32;
  external 'pthread' name 'pthread_attr_init';
function pthread_attr_setstacksize(Attr: Pointer; StackSize: Int64): Int32;
  external 'pthread' name 'pthread_attr_setstacksize';
function pthread_attr_destroy(Attr: Pointer): Int32;
  external 'pthread' name 'pthread_attr_destroy';

{ pthread_create for a thread with a stack of at least StackSize bytes; 0
  asks for the platform's default size.  The size is rounded up to a multiple
  of 64 KiB, which is a multiple of the page size and no less than the
  smallest stack allowed on every target.  Returns 0, or the system's error
  number: an errno, or on Windows the GetLastError code. }
function CreateThreadWithStack(Thread: Pointer; StackSize: Int64;
  StartRoutine: Pointer; Arg: Pointer): Int32;

{ Mutex — callers allocate a 64-byte buffer (array[0..7] of Int64)
  and pass its address.  pthread_mutex_t is 40 bytes on Linux
  (x86_64 and aarch64) but 64 on macOS, so the buffer is sized for the
  largest supported target; the former 48-byte contract let
  pthread_mutex_init overrun into the next field or global on macOS. }
function pthread_mutex_init(Mutex: Pointer; Attr: Pointer): Int32;
  external 'pthread' name 'pthread_mutex_init';
function pthread_mutex_lock(Mutex: Pointer): Int32;
  external 'pthread' name 'pthread_mutex_lock';
function pthread_mutex_unlock(Mutex: Pointer): Int32;
  external 'pthread' name 'pthread_mutex_unlock';
{ 0 when it took the mutex, EBUSY (non-zero) when another thread holds
  it; it never waits. }
function pthread_mutex_trylock(Mutex: Pointer): Int32;
  external 'pthread' name 'pthread_mutex_trylock';
function pthread_mutex_destroy(Mutex: Pointer): Int32;
  external 'pthread' name 'pthread_mutex_destroy';

{ sysconf(_SC_NPROCESSORS_ONLN) — returns number of online CPUs. }
function sysconf(Name: Int32): Int64; external name 'sysconf';

function GetCPUCount: Int;

{ How many bytes of the calling thread's stack are left below the caller,
  so that a recursion can turn back in time.  Leave a margin of some tens of
  KiB: whatever is called from there needs its own frames, and the last pages
  may be the system's guard.

  -1 when it is not known: on a stack that is not the thread's own, which a
  fiber's is, and on the main thread of a freestanding Linux or FreeBSD
  program whose stack has no limit (ulimit -s unlimited).  The main thread's
  limit is the one in force at the first call.  Cheap after that first call:
  the thread's bounds are kept. }
function ThreadStackRemaining: Int64;

implementation

{ The calling thread's own stack, from the lowest usable address to the end:
  True when the platform tells (rtl.platform.layout.<os>, or on Windows
  runtime.thread.windows). }
function _ThreadStackBounds(out ALow, AHigh: Pointer): Boolean;
  external name '_ThreadStackBounds';

threadvar
  { This thread's stack once asked for; 0 and 0 before. }
  StackLow: Int64;
  StackHigh: Int64;

function ThreadStackRemaining: Int64;
var
  Here: Int64;
  SP: Int64;
  Low, High: Pointer;
begin
  Here := 0;
  SP := Int64(@Here);
  if (SP < StackLow) or (SP >= StackHigh) then
  begin
    { the first call on this thread, or a call on a fiber's stack }
    if not _ThreadStackBounds(Low, High) then
      Exit(-1);
    if (SP < Int64(Low)) or (SP >= Int64(High)) then
      Exit(-1);
    StackLow := Int64(Low);
    StackHigh := Int64(High)
  end;
  Result := SP - StackLow
end;

const
  STACK_GRANULE = 65536;

function CreateThreadWithStack(Thread: Pointer; StackSize: Int64;
  StartRoutine: Pointer; Arg: Pointer): Int32;
var
  Attr: array[0..7] of Int64;
  Size: Int64;
begin
  if StackSize <= 0 then
    Exit(pthread_create(Thread, nil, StartRoutine, Arg));
  { a size too large to round up is too large for any system: ask for the
    largest multiple, and let the system refuse it }
  if StackSize > High(Int64) - STACK_GRANULE then
    Size := High(Int64) - (STACK_GRANULE - 1)
  else
    Size := (StackSize + (STACK_GRANULE - 1)) and (not Int64(STACK_GRANULE - 1));
  Result := pthread_attr_init(@Attr[0]);
  if Result <> 0 then
    Exit;
  Result := pthread_attr_setstacksize(@Attr[0], Size);
  if Result = 0 then
    Result := pthread_create(Thread, @Attr[0], StartRoutine, Arg);
  pthread_attr_destroy(@Attr[0])
end;

function GetCPUCount: Int;
var N: Int64;
begin
  { The name is numbered per OS (Linux 84, FreeBSD/Darwin 58), so it comes from
    the layout rather than a constant here.  There is no safe default: FreeBSD's
    84 is _SC_THREAD_CPUTIME and answers 200112 instead of -1, so guessing wrong
    produces a large positive "CPU count" that passes every sanity check the
    callers apply. }
  N := sysconf(GPlatformLayout.SC_NPROCESSORS_ONLN());
  if N > 0 then
    Result := Int32(N)
  else
    Result := 1
end;

end.
