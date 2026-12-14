{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Kdf: PBKDF2 (RFC 8018) and HKDF (RFC 5869), each
  against the published vectors named in the test.  Self-registers via the
  initialization section. }

unit Kdf.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Security.Crypto, Security.Kdf;

type
  TPbkdf2Tests = class(TTestCase)
  published
    procedure TestPbkdf2HmacSha1_Rfc6070;
    procedure TestPbkdf2HmacSha256_Rfc7914;
    procedure TestPbkdf2HmacSha512_PublishedVectors;
    procedure TestPbkdf2_GenericMatchesNamed;
    procedure TestPbkdf2_OutputIsPrefixOfLonger;
    procedure TestPbkdf2_ZeroLengthKey;
    procedure TestPbkdf2_RejectsBadArguments;
  end;

  THkdfTests = class(TTestCase)
  published
    procedure TestHkdfSha256_Rfc5869;
    procedure TestHkdfSha1_Rfc5869;
    procedure TestHkdf_EmptySaltIsHashLenZeros;
    procedure TestHkdf_MaximumLength;
    procedure TestHkdf_RejectsBadLength;
  end;

implementation

{ The bytes a lower-case hex string spells. }
function Unhex(const AHex: string): string;
var
  I, Hi, Lo: Int;

  function Nibble(C: Int): Int;
  begin
    if C <= Ord('9') then
      Result := C - Ord('0')
    else
      Result := C - Ord('a') + 10;
  end;

begin
  SetLength(Result, Length(AHex) div 2);
  for I := 0 to Length(AHex) div 2 - 1 do
  begin
    Hi := Nibble(Byte(AHex[2 * I]));
    Lo := Nibble(Byte(AHex[2 * I + 1]));
    Result[I] := Chr(Hi * 16 + Lo);
  end;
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

{ ACount bytes AFirst, AFirst + 1, ... }
function Ramp(AFirst, ACount: Int): string;
var
  I: Int;
begin
  SetLength(Result, ACount);
  for I := 0 to ACount - 1 do
    Result[I] := Chr((AFirst + I) and 255);
end;

{ ------------------------------------------------------------------ }
{ TPbkdf2Tests                                                        }
{ ------------------------------------------------------------------ }

procedure TPbkdf2Tests.TestPbkdf2HmacSha1_Rfc6070;
begin
  { RFC 6070 section 2.  The fourth vector (16777216 iterations) is left
    out: it takes minutes and checks nothing the others do not. }
  AssertEquals('c=1', '0c60c80f961f0e71f3a9b524af6012062fe037a6',
    HexOf(Pbkdf2(TSha1Digest, 'password', 'salt', 1, 20)));
  AssertEquals('c=2', 'ea6c014dc72d6f8ccd1ed92ace1d41f0d8de8957',
    HexOf(Pbkdf2(TSha1Digest, 'password', 'salt', 2, 20)));
  AssertEquals('c=4096', '4b007901b765489abead49d926f721d065a429c1',
    HexOf(Pbkdf2(TSha1Digest, 'password', 'salt', 4096, 20)));
  AssertEquals('dkLen=25, two blocks',
    '3d2eec4fe41c849b80c8d83662c0e44a8b291a964cf2f07038',
    HexOf(Pbkdf2(TSha1Digest, 'passwordPASSWORDpassword',
      'saltSALTsaltSALTsaltSALTsaltSALTsalt', 4096, 25)));
  AssertEquals('embedded NULs', '56fa6aa75548099dcc37d7f03425e0c3',
    HexOf(Pbkdf2(TSha1Digest, 'pass' + Chr(0) + 'word', 'sa' + Chr(0) + 'lt',
      4096, 16)));
end;

procedure TPbkdf2Tests.TestPbkdf2HmacSha256_Rfc7914;
begin
  { RFC 7914 section 11, the two PBKDF2-HMAC-SHA256 vectors. }
  AssertEquals('passwd/salt c=1',
    '55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc' +
    '49ca9cccf179b645991664b39d77ef317c71b845b1e30bd509112041d3a19783',
    HexOf(Pbkdf2HmacSha256('passwd', 'salt', 1, 64)));
  AssertEquals('Password/NaCl c=80000',
    '4ddcd8f60b98be21830cee5ef22701f9641a4418d04c0414aeff08876b34ab56' +
    'a1d425a1225833549adb841b51c9b3176a272bdebba1d078478f62b397f33c8d',
    HexOf(Pbkdf2HmacSha256('Password', 'NaCl', 80000, 64)));
end;

procedure TPbkdf2Tests.TestPbkdf2HmacSha512_PublishedVectors;
begin
  { The PBKDF2-HMAC-SHA512 vectors published with RFC 6070's inputs (as in
    the Go, .NET and Python test suites), each checked with
    'openssl kdf -kdfopt digest:SHA512 ... PBKDF2' (OpenSSL 3). }
  AssertEquals('c=1',
    '867f70cf1ade02cff3752599a3a53dc4af34c7a669815ae5d513554e1c8cf252' +
    'c02d470a285a0501bad999bfe943c08f050235d7d68b1da55e63f73b60a57fce',
    HexOf(Pbkdf2HmacSha512('password', 'salt', 1, 64)));
  AssertEquals('c=2',
    'e1d9c16aa681708a45f5c7c4e215ceb66e011a2e9f0040713f18aefdb866d53c' +
    'f76cab2868a39b9f7840edce4fef5a82be67335c77a6068e04112754f27ccf4e',
    HexOf(Pbkdf2HmacSha512('password', 'salt', 2, 64)));
  AssertEquals('c=4096',
    'd197b1b33db0143e018b12f3d1d1479e6cdebdcc97c5c0f87f6902e072f457b5' +
    '143f30602641b3d55cd335988cb36b84376060ecd532e039b742a239434af2d5',
    HexOf(Pbkdf2HmacSha512('password', 'salt', 4096, 64)));
  AssertEquals('long password and salt',
    '8c0511f4c6e597c6ac6315d8f0362e225f3c501495ba23b868c005174dc4ee71' +
    '115b59f9e60cd9532fa33e0f75aefe30225c583a186cd82bd4daea9724a3d3b8',
    HexOf(Pbkdf2HmacSha512('passwordPASSWORDpassword',
      'saltSALTsaltSALTsaltSALTsaltSALTsalt', 4096, 64)));
end;

procedure TPbkdf2Tests.TestPbkdf2_GenericMatchesNamed;
begin
  AssertEquals('sha256', HexOf(Pbkdf2HmacSha256('pw', 'NaCl', 3, 40)),
    HexOf(Pbkdf2(TSha256Digest, 'pw', 'NaCl', 3, 40)));
  AssertEquals('sha512', HexOf(Pbkdf2HmacSha512('pw', 'NaCl', 3, 70)),
    HexOf(Pbkdf2(TSha512Digest, 'pw', 'NaCl', 3, 70)));
end;

procedure TPbkdf2Tests.TestPbkdf2_OutputIsPrefixOfLonger;
var
  Long: string;
  N: Int;
begin
  { block i of the output does not depend on dkLen (RFC 8018 5.2) }
  Long := Pbkdf2HmacSha256('pw', 'salt', 5, 100);
  for N := 1 to 99 do
    AssertEquals(Format('dkLen %d', [N]), HexOf(Copy(Long, 0, N)),
      HexOf(Pbkdf2HmacSha256('pw', 'salt', 5, N)));
end;

procedure TPbkdf2Tests.TestPbkdf2_ZeroLengthKey;
begin
  AssertEquals('empty', '', Pbkdf2HmacSha256('pw', 'salt', 1, 0));
end;

procedure TPbkdf2Tests.TestPbkdf2_RejectsBadArguments;
var
  Raised: Boolean;
begin
  Raised := False;
  try
    Pbkdf2HmacSha256('pw', 'salt', 0, 32);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('zero iterations', Raised);
  Raised := False;
  try
    Pbkdf2HmacSha256('pw', 'salt', 1, -1);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('negative length', Raised);
end;

{ ------------------------------------------------------------------ }
{ THkdfTests                                                          }
{ ------------------------------------------------------------------ }

procedure THkdfTests.TestHkdfSha256_Rfc5869;
var
  Prk: string;
begin
  { RFC 5869 appendix A.1: basic test case with SHA-256 }
  Prk := HkdfExtract(TSha256Digest, Ramp(0, 13), DupeString(Chr($0B), 22));
  AssertEquals('A.1 PRK',
    '077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5', HexOf(Prk));
  AssertEquals('A.1 OKM',
    '3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf' +
    '34007208d5b887185865',
    HexOf(HkdfExpand(TSha256Digest, Prk, Ramp($F0, 10), 42)));
  AssertEquals('A.1 one call', HexOf(HkdfExpand(TSha256Digest, Prk, Ramp($F0, 10), 42)),
    HexOf(Hkdf(TSha256Digest, Ramp(0, 13), DupeString(Chr($0B), 22), Ramp($F0, 10), 42)));
  { A.2: longer inputs and outputs }
  Prk := HkdfExtract(TSha256Digest, Ramp($60, 80), Ramp(0, 80));
  AssertEquals('A.2 PRK',
    '06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244', HexOf(Prk));
  AssertEquals('A.2 OKM',
    'b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c' +
    '59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71' +
    'cc30c58179ec3e87c14c01d5c1f3434f1d87',
    HexOf(HkdfExpand(TSha256Digest, Prk, Ramp($B0, 80), 82)));
  { A.3: zero-length salt and info }
  Prk := HkdfExtract(TSha256Digest, '', DupeString(Chr($0B), 22));
  AssertEquals('A.3 PRK',
    '19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04', HexOf(Prk));
  AssertEquals('A.3 OKM',
    '8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d' +
    '9d201395faa4b61a96c8',
    HexOf(HkdfExpand(TSha256Digest, Prk, '', 42)));
end;

procedure THkdfTests.TestHkdfSha1_Rfc5869;
var
  Prk: string;
begin
  { RFC 5869 appendix A.4: basic test case with SHA-1 }
  Prk := HkdfExtract(TSha1Digest, Ramp(0, 13), DupeString(Chr($0B), 11));
  AssertEquals('A.4 PRK', '9b6c18c432a7bf8f0e71c8eb88f4b30baa2ba243', HexOf(Prk));
  AssertEquals('A.4 OKM',
    '085a01ea1b10f36933068b56efa5ad81a4f14b822f5b091568a9cdd4f155fda2' +
    'c22e422478d305f3f896',
    HexOf(HkdfExpand(TSha1Digest, Prk, Ramp($F0, 10), 42)));
  { A.5: longer inputs and outputs }
  Prk := HkdfExtract(TSha1Digest, Ramp($60, 80), Ramp(0, 80));
  AssertEquals('A.5 PRK', '8adae09a2a307059478d309b26c4115a224cfaf6', HexOf(Prk));
  AssertEquals('A.5 OKM',
    '0bd770a74d1160f7c9f12cd5912a06ebff6adcae899d92191fe4305673ba2ffe' +
    '8fa3f1a4e5ad79f3f334b3b202b2173c486ea37ce3d397ed034c7f9dfeb15c5e' +
    '927336d0441f4c4300e2cff0d0900b52d3b4',
    HexOf(HkdfExpand(TSha1Digest, Prk, Ramp($B0, 80), 82)));
  { A.6: zero-length salt and info }
  Prk := HkdfExtract(TSha1Digest, '', DupeString(Chr($0B), 22));
  AssertEquals('A.6 PRK', 'da8c8a73c7fa77288ec6f5e7c297786aa0d32d01', HexOf(Prk));
  AssertEquals('A.6 OKM',
    '0ac1af7002b3d761d1e55298da9d0506b9ae52057220a306e07b6b87e8df21d0' +
    'ea00033de03984d34918',
    HexOf(HkdfExpand(TSha1Digest, Prk, '', 42)));
  { A.7: salt not provided (defaults to HashLen zeros), zero-length info }
  Prk := HkdfExtract(TSha1Digest, '', DupeString(Chr($0C), 22));
  AssertEquals('A.7 PRK', '2adccada18779e7c2077ad2eb19d3f3e731385dd', HexOf(Prk));
  AssertEquals('A.7 OKM',
    '2c91117204d745f3500d636a62f64f0ab3bae548aa53d423b0d1f27ebba6f5e5' +
    '673a081d70cce7acfc48',
    HexOf(HkdfExpand(TSha1Digest, Prk, '', 42)));
end;

procedure THkdfTests.TestHkdf_EmptySaltIsHashLenZeros;
begin
  { RFC 5869 section 2.2: an absent salt is HashLen zero bytes }
  AssertEquals('sha256', HexOf(HkdfExtract(TSha256Digest, DupeString(Chr(0), 32), 'ikm')),
    HexOf(HkdfExtract(TSha256Digest, '', 'ikm')));
  AssertEquals('sha512', HexOf(HkdfExtract(TSha512Digest, DupeString(Chr(0), 64), 'ikm')),
    HexOf(HkdfExtract(TSha512Digest, '', 'ikm')));
end;

procedure THkdfTests.TestHkdf_MaximumLength;
var
  Okm: string;
begin
  { L may be at most 255 * HashLen (RFC 5869 section 2.3) }
  Okm := HkdfExpand(TSha256Digest, DupeString(Chr(7), 32), 'info', 255 * 32);
  AssertEquals('length', 255 * 32, Length(Okm));
  AssertEquals('prefix', HexOf(HkdfExpand(TSha256Digest, DupeString(Chr(7), 32), 'info', 33)),
    HexOf(Copy(Okm, 0, 33)));
  AssertEquals('empty', '', HkdfExpand(TSha256Digest, DupeString(Chr(7), 32), 'info', 0));
end;

procedure THkdfTests.TestHkdf_RejectsBadLength;
var
  Raised: Boolean;
begin
  Raised := False;
  try
    HkdfExpand(TSha256Digest, DupeString(Chr(7), 32), '', 255 * 32 + 1);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('longer than 255 blocks', Raised);
  Raised := False;
  try
    HkdfExpand(TSha256Digest, DupeString(Chr(7), 32), '', -1);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('negative', Raised);
end;

initialization
  RegisterTest(TPbkdf2Tests);
  RegisterTest(THkdfTests);

end.
