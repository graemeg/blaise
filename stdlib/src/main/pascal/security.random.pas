{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Random - random bytes for keys, salts, nonces and tokens, from
  the operating system's cryptographically secure generator.  There is no
  generator in user space to seed, fork or get wrong: every call asks the
  kernel.

    Salt := RandomBytes(16);
    Key := Pbkdf2HmacSha256(Password, Salt, 600000, 32);

  The bytes come from the platform layer of the runtime, the same source
  as SysUtils.SecureRandomBytes:

    * Linux: the getrandom system call, made directly in a freestanding
      program, through glibc's getentropy in one linked with libc;
    * FreeBSD: the getrandom system call;
    * macOS: getentropy in libSystem;
    * Windows: BCryptGenRandom with the system-preferred generator,
      bcrypt.dll being loaded on first use.

  Requests are split into the 256 bytes getentropy accepts at a time, and
  an interrupted or short getrandom is retried, so any length works.  None
  of this links a C library a program would not otherwise link: on Linux a
  program using this unit still links freestanding.

  Where SysUtils.SecureRandomBytes reports failure with False, these
  routines raise ECryptoError: a key or nonce must never be used when the
  generator failed.  For simulations and games use the Math unit's Random
  and TRandom, which are much faster and can repeat a sequence. }

unit Security.Random;

interface

{ ACount (0 or more) bytes from the operating system's CSPRNG.  Raises
  ECryptoError when ACount is negative or the generator fails. }
function RandomBytes(ACount: Int): string;

{ Fills ACount (0 or more) bytes at ABuf from the operating system's CSPRNG.
  Raises ECryptoError when ACount is negative or the generator fails, in
  which case the buffer's contents must not be used. }
procedure FillRandomBytes(ABuf: Pointer; ACount: Int);

implementation

uses
  SysUtils, Security.Crypto;

procedure FillRandomBytes(ABuf: Pointer; ACount: Int);
begin
  if ACount < 0 then
    raise ECryptoError.Create(Format(
      'FillRandomBytes: the count must not be negative, not %d', [ACount]));
  if ACount = 0 then
    Exit;
  if not SecureRandomBytes(ABuf, ACount) then
    raise ECryptoError.Create(
      'FillRandomBytes: the operating system''s random generator failed');
end;

function RandomBytes(ACount: Int): string;
begin
  if ACount < 0 then
    raise ECryptoError.Create(Format(
      'RandomBytes: the count must not be negative, not %d', [ACount]));
  Result := '';
  if ACount = 0 then
    Exit;
  SetLength(Result, ACount);
  FillRandomBytes(Pointer(Result), ACount);
end;

end.
