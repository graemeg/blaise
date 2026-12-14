{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Helpers shared by the block-cipher tests (Aes.Tests, Xts.Tests,
  Gcm.Tests): hex conversion and a deterministic byte generator for random
  inputs.  The OpenSSL reference they compare against is
  OpenSSL.Reference. }

unit CipherTest.Support;

interface

uses
  SysUtils;

{ The bytes of the hex string AHex ('' for ''). }
function UnHex(const AHex: string): string;

{ Lower-case hex of the bytes of S. }
function ToHex(const S: string): string;

type
  { A small deterministic generator (xorshift64*) for test inputs: not for
    keys in real use. }
  TTestBytes = class
  private
    FState: UInt64;
  public
    constructor Create(ASeed: UInt64);
    function Next: UInt64;
    { ACount pseudo-random bytes. }
    function Bytes(ACount: Int): string;
    { A pseudo-random integer in 0..AMax - 1. }
    function Below(AMax: Int): Int;
  end;

implementation

type
  PByte = ^Byte;

function HexVal(C: Int): Int;
begin
  if (C >= Ord('0')) and (C <= Ord('9')) then
    Result := C - Ord('0')
  else if (C >= Ord('a')) and (C <= Ord('f')) then
    Result := C - Ord('a') + 10
  else if (C >= Ord('A')) and (C <= Ord('F')) then
    Result := C - Ord('A') + 10
  else
    raise Exception.Create('bad hex digit');
end;

function UnHex(const AHex: string): string;
var
  I: Int;
  P: PByte;
begin
  Result := '';
  if Length(AHex) = 0 then
    Exit;
  SetLength(Result, Length(AHex) div 2);
  P := Pointer(Result);
  for I := 0 to Length(AHex) div 2 - 1 do
    (P + I)^ := Byte(HexVal(Byte(AHex[2 * I])) * 16 + HexVal(Byte(AHex[2 * I + 1])));
end;

function ToHex(const S: string): string;
const
  Digits = '0123456789abcdef';
var
  I: Int;
begin
  Result := '';
  for I := 0 to Length(S) - 1 do
    Result := Result + Copy(Digits, Byte(S[I]) shr 4, 1) + Copy(Digits, Byte(S[I]) and 15, 1);
end;

constructor TTestBytes.Create(ASeed: UInt64);
begin
  inherited Create();
  FState := ASeed or 1;
end;

function TTestBytes.Next: UInt64;
begin
  FState := FState xor (FState shr 12);
  FState := FState xor (FState shl 25);
  FState := FState xor (FState shr 27);
  Result := FState * $2545F4914F6CDD1D;
end;

function TTestBytes.Bytes(ACount: Int): string;
var
  I: Int;
  P: PByte;
begin
  Result := '';
  if ACount <= 0 then
    Exit;
  SetLength(Result, ACount);
  P := Pointer(Result);
  for I := 0 to ACount - 1 do
    (P + I)^ := Byte((Next() shr 32) and $FF);
end;

function TTestBytes.Below(AMax: Int): Int;
begin
  Result := Int((Next() shr 33) mod UInt64(AMax));
end;

end.
