{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit runtime.errno.linux;

// errno classification for the dynamic (libc) Linux profile — the P3
// prerequisite of docs/async-networking-design.adoc.
//
// The readiness loops of the fiber I/O layer branch on "would this call have
// blocked?", but the two build profiles report that condition differently:
//
//   * libc build (this unit) — a failing call returns -1 and sets glibc's
//     errno, which is *__errno_location() (a TLS-indirect call).  _WouldBlock
//     therefore tests N = -1 and reads EAGAIN through __errno_location.
//   * static build (runtime.errno.static.linux) — the raw syscall leaves
//     return -errno directly; there is no errno variable at all.
//
// BuildRTLUnitList (blaise.codegen.driver) swaps the matching variant in at
// link time, exactly like the runtime.start / runtime.start.static.<os> swap.
// Shared code binds the bare symbols via `external name` so it has one call
// site and never names a profile-specific unit:
//
//   function _WouldBlock(N: Int64): Boolean; external name '_WouldBlock';
//
// On Linux EWOULDBLOCK = EAGAIN (11), so one comparison covers both names.

interface

{ True when N is the return value of a call that failed because it would have
  blocked (EAGAIN/EWOULDBLOCK). }
function _WouldBlock(N: Int64): Boolean;

{ True when N is the return value of a call interrupted by a signal (EINTR). }
function _Interrupted(N: Int64): Boolean;

{ True when N is the return value of a call that failed because the process
  (EMFILE) or the whole system (ENFILE) is out of file descriptors.  The fiber
  accept/socket paths back off on this instead of busy-retrying a call that
  cannot succeed until an fd is freed. }
function _FdExhausted(N: Int64): Boolean;

{ True when N is the return value of a non-blocking connect(2) that has not
  failed but is still completing (EINPROGRESS), or was interrupted by a signal
  (EINTR -- the connection then also completes asynchronously).  The caller
  waits for the socket to become writable and reads SO_ERROR. }
function _ConnectPending(N: Int64): Boolean;

{ The OS error code (an errno value, positive) behind N, a failed call's
  return value: errno for -1 in the libc profiles, -N in the freestanding
  ones, where a raw syscall returns the negated code.  0 when N is not a
  failure. }
function _OsErrorOf(N: Int64): Int;

{ The current thread's errno value.  Returns 0 in the static profile (raw
  syscalls carry the errno in their negative return instead). }
function _GetOsErrno: Int;

implementation

const
  EINTR = 4;
  EINPROGRESS = 115;
  EAGAIN = 11;   { EWOULDBLOCK = EAGAIN on Linux }
  EMFILE = 24;   { per-process fd limit reached }
  ENFILE = 23;   { system-wide fd limit reached }

type
  PInteger = ^Int32;

function __errno_location: Pointer; external name '__errno_location';

function _GetOsErrno: Int;
var
  P: PInteger;
begin
  P := __errno_location();
  Result := P^;
end;

function _WouldBlock(N: Int64): Boolean;
begin
  Result := (N = -1) and (_GetOsErrno() = EAGAIN);
end;

function _FdExhausted(N: Int64): Boolean;
begin
  Result := (N = -1) and ((_GetOsErrno() = EMFILE) or (_GetOsErrno() = ENFILE));
end;

function _Interrupted(N: Int64): Boolean;
begin
  Result := (N = -1) and (_GetOsErrno() = EINTR);
end;

function _ConnectPending(N: Int64): Boolean;
begin
  Result := (N = -1) and
    ((_GetOsErrno() = EINPROGRESS) or (_GetOsErrno() = EINTR));
end;

function _OsErrorOf(N: Int64): Int;
begin
  if N = -1 then
    Result := _GetOsErrno()
  else
    Result := 0;
end;

end.
