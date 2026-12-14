{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Differential tests: HMAC, PBKDF2 and HKDF from Security.Crypto and
  Security.Kdf against OpenSSL's libcrypto (OpenSSL.Reference) on random
  keys, messages and lengths, including the block-size boundaries.  Each
  test is ignored when libcrypto cannot be loaded.  The random inputs come
  from a TRandom whose seed every failure message carries, so a failure can
  be replayed with TRandom.Create(Seed).  Self-registers via the
  initialization section. }

unit Crypto.OpenSSL.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Math, Security.Crypto, Security.Kdf,
  OpenSSL.Reference;

type
  TCryptoOpenSSLTests = class(TTestCase)
  published
    procedure TestHmac_MatchesOpenSSL;
    procedure TestPbkdf2_MatchesOpenSSL;
    procedure TestHkdf_MatchesOpenSSL;
    { SHA-384 (and SHA-512, which shares its compression function) of
      random messages, lengths around the 128-byte block, against
      OpenSSL's EVP_Digest. }
    procedure TestSha384_MatchesOpenSSL;
  end;

implementation

function RandomBytes(var R: TRandom; ACount: Int): string;
var
  I: Int;
begin
  SetLength(Result, ACount);
  for I := 0 to ACount - 1 do
    Result[I] := Byte(R.Next(256));
end;

{ A length around the block sizes (64, 128) more often than not, else any
  length up to AMax. }
function RandomLength(var R: TRandom; AMax: Int): Int;
const
  Edges: array[0..9] of Int = (0, 1, 63, 64, 65, 127, 128, 129, 191, 256);
begin
  if R.Next(2) = 0 then
    Result := Edges[R.Next(10)]
  else
    Result := R.Next(AMax + 1);
end;

function HexOf(const ARaw: string): string;
const
  Digits = '0123456789abcdef';
var
  I: Int;
begin
  Result := '';
  for I := 0 to Length(ARaw) - 1 do
    Result := Result + Copy(Digits, Byte(ARaw[I]) div 16, 1) +
      Copy(Digits, Byte(ARaw[I]) mod 16, 1);
end;

const
  OsslNames: array[0..3] of string = ('SHA1', 'SHA256', 'SHA512', 'SHA384');

function HashClass(AIndex: Int): THashDigestClass;
begin
  case AIndex of
    0: Result := TSha1Digest;
    1: Result := TSha256Digest;
    2: Result := TSha512Digest;
  else
    Result := TSha384Digest;
  end;
end;

procedure TCryptoOpenSSLTests.TestHmac_MatchesOpenSSL;
var
  R: TRandom;
  Key, Data: string;
  Round, H: Int;
begin
  if not OpenSSLAvailable() then
  begin
    Ignore('OpenSSL libcrypto 3 not found');
    Exit;
  end;
  { the reference itself reproduces RFC 4231 test case 2 }
  AssertEquals('reference',
    '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843',
    HexOf(OsslHmac('SHA256', 'Jefe', 'what do ya want for nothing?')));
  R := TRandom.Create();
  for Round := 1 to 200 do
  begin
    H := R.Next(4);
    Key := RandomBytes(R, RandomLength(R, 300));
    Data := RandomBytes(R, RandomLength(R, 1000));
    AssertEquals(Format('seed %d round %d %s key %d data %d',
      [Int64(R.Seed), Round, OsslNames[H], Length(Key), Length(Data)]),
      OsslHmac(OsslNames[H], Key, Data), Hmac(HashClass(H), Key, Data));
  end;
end;

procedure TCryptoOpenSSLTests.TestPbkdf2_MatchesOpenSSL;
var
  R: TRandom;
  Password, Salt: string;
  Round, H, Iterations, KeyLength: Int;
begin
  if not OpenSSLAvailable() then
  begin
    Ignore('OpenSSL libcrypto 3 not found');
    Exit;
  end;
  { the reference itself reproduces RFC 6070's second vector }
  AssertEquals('reference', 'ea6c014dc72d6f8ccd1ed92ace1d41f0d8de8957',
    HexOf(OsslPbkdf2('SHA1', 'password', 'salt', 2, 20)));
  R := TRandom.Create();
  for Round := 1 to 60 do
  begin
    H := R.Next(4);
    Password := RandomBytes(R, RandomLength(R, 200));
    Salt := RandomBytes(R, R.Next(1, 64));
    Iterations := R.Next(1, 300);
    KeyLength := R.Next(1, 200);
    AssertEquals(Format('seed %d round %d %s password %d salt %d c=%d dkLen %d',
      [Int64(R.Seed), Round, OsslNames[H], Length(Password), Length(Salt),
       Iterations, KeyLength]),
      OsslPbkdf2(OsslNames[H], Password, Salt, Iterations, KeyLength),
      Pbkdf2(HashClass(H), Password, Salt, Iterations, KeyLength));
  end;
end;

procedure TCryptoOpenSSLTests.TestHkdf_MatchesOpenSSL;
var
  R: TRandom;
  Salt, Ikm, Info: string;
  Round, H, OkmLength: Int;
begin
  if not OpenSSLAvailable() then
  begin
    Ignore('OpenSSL libcrypto 3 not found');
    Exit;
  end;
  { the reference itself reproduces RFC 5869 appendix A.3 }
  AssertEquals('reference',
    '8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d' +
    '9d201395faa4b61a96c8',
    HexOf(OsslHkdf('SHA256', '', DupeString(Chr($0B), 22), '', 42)));
  R := TRandom.Create();
  for Round := 1 to 150 do
  begin
    H := R.Next(4);
    Salt := RandomBytes(R, RandomLength(R, 200));
    Ikm := RandomBytes(R, R.Next(1, 200));
    Info := RandomBytes(R, R.Next(0, 100));
    OkmLength := R.Next(1, 600);
    AssertEquals(Format('seed %d round %d %s salt %d ikm %d info %d L=%d',
      [Int64(R.Seed), Round, OsslNames[H], Length(Salt), Length(Ikm),
       Length(Info), OkmLength]),
      OsslHkdf(OsslNames[H], Salt, Ikm, Info, OkmLength),
      Hkdf(HashClass(H), Salt, Ikm, Info, OkmLength));
  end;
end;

procedure TCryptoOpenSSLTests.TestSha384_MatchesOpenSSL;
var
  R: TRandom;
  Data: string;
  Round: Int;
begin
  if not OpenSSLAvailable() then
  begin
    Ignore('OpenSSL libcrypto 3 not found');
    Exit;
  end;
  AssertEquals('reference',
    'cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed' +
    '8086072ba1e7cc2358baeca134c825a7', HexOf(OsslDigest('SHA384', 'abc')));
  R := TRandom.Create();
  for Round := 1 to 200 do
  begin
    Data := RandomBytes(R, RandomLength(R, 1000));
    AssertEquals(Format('seed %d round %d SHA-384 data %d',
      [Int64(R.Seed), Round, Length(Data)]),
      HexOf(OsslDigest('SHA384', Data)), Sha384Hex(Data));
    AssertEquals(Format('seed %d round %d SHA-512 data %d',
      [Int64(R.Seed), Round, Length(Data)]),
      HexOf(OsslDigest('SHA512', Data)), Sha512Hex(Data));
  end;
end;

initialization
  RegisterTest(TCryptoOpenSSLTests);

end.
