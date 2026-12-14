{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Kdf - key derivation over HMAC (Security.Crypto's THmac):

    * PBKDF2 (RFC 8018 section 5.2), which stretches a password into a key
      by iterating HMAC; use it to store and check passwords, and wherever
      a protocol names it (SCRAM, WPA2, encrypted archives).

    * HKDF (RFC 5869), extract-then-expand, which turns key material that
      is already strong but not uniform (a Diffie-Hellman secret) into as
      many keys as are needed; TLS 1.3 derives its keys with it.

  Every routine takes the hash as a THashDigest class, so PBKDF2-HMAC-SHA1,
  -SHA256 and -SHA512 are the same code:

    Key := Pbkdf2(TSha256Digest, Password, Salt, 600000, 32);
    Okm := Hkdf(TSha256Digest, Salt, SharedSecret, 'my app v1', 64);

  Inputs and outputs are strings of raw bytes.  The intermediate blocks
  are zeroed before they are released; the returned key is the caller's to
  wipe.  Misuse (no iterations, a negative or overlong length) raises
  ECryptoError. }

unit Security.Kdf;

interface

uses
  Security.Crypto;

{ PBKDF2 (RFC 8018 section 5.2) with HMAC over AHash as the pseudorandom
  function: AKeyLength bytes derived from APassword and ASalt (raw bytes)
  with AIterations iterations.  AIterations must be at least 1 and
  AKeyLength at least 0, else ECryptoError. }
function Pbkdf2(AHash: THashDigestClass; const APassword, ASalt: string;
  AIterations, AKeyLength: Int): string;

{ Pbkdf2 with HMAC-SHA256. }
function Pbkdf2HmacSha256(const APassword, ASalt: string;
  AIterations, AKeyLength: Int): string;

{ Pbkdf2 with HMAC-SHA512. }
function Pbkdf2HmacSha512(const APassword, ASalt: string;
  AIterations, AKeyLength: Int): string;

{ HKDF-Extract (RFC 5869 section 2.2): the pseudorandom key
  HMAC-Hash(ASalt, AIkm), one digest long.  An empty ASalt stands for
  HashLen zero bytes, as the RFC specifies for an absent salt. }
function HkdfExtract(AHash: THashDigestClass; const ASalt, AIkm: string): string;

{ HKDF-Expand (RFC 5869 section 2.3): ALength bytes of output keying
  material from the pseudorandom key APrk and the context AInfo (which may
  be empty).  ALength must be in 0..255 * HashLen, else ECryptoError. }
function HkdfExpand(AHash: THashDigestClass; const APrk, AInfo: string;
  ALength: Int): string;

{ HKDF (RFC 5869): HkdfExpand(AHash, HkdfExtract(AHash, ASalt, AIkm), AInfo,
  ALength), with the pseudorandom key zeroed afterwards. }
function Hkdf(AHash: THashDigestClass; const ASalt, AIkm, AInfo: string;
  ALength: Int): string;

implementation

uses
  SysUtils;

{ Zeroes the bytes of S, a string this unit made and alone refers to, then
  empties it. }
procedure WipeOwned(var S: string);
var
  I: Int;
begin
  for I := 0 to Length(S) - 1 do
    S[I] := 0;
  S := '';
end;

function DigestSizeOf(AHash: THashDigestClass): Int;
var
  D: THashDigest;
begin
  D := AHash.Create();
  Result := D.DigestSize();
  D.Free();
end;

function Pbkdf2(AHash: THashDigestClass; const APassword, ASalt: string;
  AIterations, AKeyLength: Int): string;
var
  Mac: THmac;
  T: array[0..127] of Byte;   { F(P, S, c, i), the block being summed }
  U, NextU: string;
  HLen, BlockIndex, Done, Take, Iter, J: Int;
  Counter: array[0..3] of Byte;
begin
  if AIterations < 1 then
    raise ECryptoError.Create(Format(
      'Pbkdf2: the iteration count must be at least 1, not %d', [AIterations]));
  if AKeyLength < 0 then
    raise ECryptoError.Create(Format(
      'Pbkdf2: the key length must not be negative, not %d', [AKeyLength]));
  Result := '';
  if AKeyLength = 0 then
    Exit;
  Mac := THmac.Create(AHash, APassword);
  try
    HLen := Mac.MacSize();
    { RFC 8018 step 1: dkLen > (2^32 - 1) * hLen is "derived key too long" }
    if (AKeyLength - 1) div HLen + 1 > Int64($FFFFFFFF) then
      raise ECryptoError.Create('Pbkdf2: the derived key is too long');
    SetLength(Result, AKeyLength);
    Done := 0;
    BlockIndex := 1;
    while Done < AKeyLength do
    begin
      { U_1 = PRF(P, S || INT(i)), INT big-endian }
      Counter[0] := Byte((BlockIndex shr 24) and $FF);
      Counter[1] := Byte((BlockIndex shr 16) and $FF);
      Counter[2] := Byte((BlockIndex shr 8) and $FF);
      Counter[3] := Byte(BlockIndex and $FF);
      Mac.Update(ASalt);
      Mac.UpdateBuf(@Counter[0], 4);
      U := Mac.Finish();
      for J := 0 to HLen - 1 do
        T[J] := Byte(U[J]);
      (* U_j = PRF(P, U_{j-1}); T = U_1 xor ... xor U_c *)
      for Iter := 2 to AIterations do
      begin
        Mac.Update(U);
        NextU := Mac.Finish();
        WipeOwned(U);
        U := NextU;
        NextU := '';
        for J := 0 to HLen - 1 do
          T[J] := T[J] xor Byte(U[J]);
      end;
      WipeOwned(U);
      Take := AKeyLength - Done;
      if Take > HLen then
        Take := HLen;
      for J := 0 to Take - 1 do
        Result[Done + J] := T[J];
      Done := Done + Take;
      BlockIndex := BlockIndex + 1;
    end;
  finally
    FillByte(T, SizeOf(T), 0);
    Mac.Free();
  end;
end;

function Pbkdf2HmacSha256(const APassword, ASalt: string;
  AIterations, AKeyLength: Int): string;
begin
  Result := Pbkdf2(TSha256Digest, APassword, ASalt, AIterations, AKeyLength);
end;

function Pbkdf2HmacSha512(const APassword, ASalt: string;
  AIterations, AKeyLength: Int): string;
begin
  Result := Pbkdf2(TSha512Digest, APassword, ASalt, AIterations, AKeyLength);
end;

function HkdfExtract(AHash: THashDigestClass; const ASalt, AIkm: string): string;
var
  ZeroSalt: string;
  I: Int;
begin
  if Length(ASalt) = 0 then
  begin
    SetLength(ZeroSalt, DigestSizeOf(AHash));
    for I := 0 to Length(ZeroSalt) - 1 do
      ZeroSalt[I] := 0;
    Result := Hmac(AHash, ZeroSalt, AIkm);
  end
  else
    Result := Hmac(AHash, ASalt, AIkm);
end;

function HkdfExpand(AHash: THashDigestClass; const APrk, AInfo: string;
  ALength: Int): string;
var
  Mac: THmac;
  T: string;
  HLen, Done, Take, J: Int;
  Counter: array[0..0] of Byte;
begin
  HLen := DigestSizeOf(AHash);
  if (ALength < 0) or (ALength > 255 * HLen) then
    raise ECryptoError.Create(Format(
      'HkdfExpand: the length must be in 0..%d (255 * HashLen), not %d',
      [255 * HLen, ALength]));
  Result := '';
  if ALength = 0 then
    Exit;
  SetLength(Result, ALength);
  Mac := THmac.Create(AHash, APrk);
  try
    { T(0) = empty; T(i) = HMAC-Hash(PRK, T(i-1) | info | i) }
    T := '';
    Done := 0;
    Counter[0] := 0;
    while Done < ALength do
    begin
      Counter[0] := Counter[0] + 1;
      Mac.Update(T);
      Mac.Update(AInfo);
      Mac.UpdateBuf(@Counter[0], 1);
      WipeOwned(T);
      T := Mac.Finish();
      Take := ALength - Done;
      if Take > HLen then
        Take := HLen;
      for J := 0 to Take - 1 do
        Result[Done + J] := Byte(T[J]);
      Done := Done + Take;
    end;
    WipeOwned(T);
  finally
    Mac.Free();
  end;
end;

function Hkdf(AHash: THashDigestClass; const ASalt, AIkm, AInfo: string;
  ALength: Int): string;
var
  Prk: string;
begin
  Prk := HkdfExtract(AHash, ASalt, AIkm);
  try
    Result := HkdfExpand(AHash, Prk, AInfo, ALength);
  finally
    WipeOwned(Prk);
  end;
end;

end.
