{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit runtime.errno.freebsd;

// errno classification for the dynamic (libc) FreeBSD profile — the P3
// prerequisite of docs/async-networking-design.adoc.  FreeBSD libc exposes
// errno via __error() (the __errno_location equivalent), EAGAIN is 35 and
// EWOULDBLOCK = EAGAIN.  See runtime.errno.linux for the full rationale and
// the link-time swap model.

interface

{ True when N is the return value of a call that failed because it would have
  blocked (EAGAIN/EWOULDBLOCK). }
function _WouldBlock(N: Int64): Boolean;

{ True when N is the return value of a call interrupted by a signal (EINTR). }
function _Interrupted(N: Int64): Boolean;

{ True when N is the return value of a call that failed because the process
  (EMFILE) or the whole system (ENFILE) is out of file descriptors. }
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

{ The current thread's errno value. }
function _GetOsErrno: Int;

implementation

const
  EINTR = 4;
  EINPROGRESS = 36;
  EAGAIN = 35;   { EWOULDBLOCK = EAGAIN on FreeBSD }
  EMFILE = 24;   { per-process fd limit reached }
  ENFILE = 23;   { system-wide fd limit reached }

type
  PInteger = ^Int32;

function __error: Pointer; external name '__error';

function _GetOsErrno: Int;
var
  P: PInteger;
begin
  P := __error();
  Result := P^;
end;

function _WouldBlock(N: Int64): Boolean;
begin
  Result := (N = -1) and (_GetOsErrno() = EAGAIN);
end;

function _Interrupted(N: Int64): Boolean;
begin
  Result := (N = -1) and (_GetOsErrno() = EINTR);
end;

function _FdExhausted(N: Int64): Boolean;
begin
  Result := (N = -1) and ((_GetOsErrno() = EMFILE) or (_GetOsErrno() = ENFILE));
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
