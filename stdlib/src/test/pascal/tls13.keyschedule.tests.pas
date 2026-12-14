{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Tls13.KeySchedule: HKDF-Expand-Label and Derive-Secret
  (RFC 8446 section 7.1), checked by rebuilding the key schedule of RFC 8448
  section 3 (the simple 1-RTT handshake) from its inputs, and against
  OpenSSL's TLS13-KDF on random inputs for SHA-256 and SHA-384.
  Self-registers via the initialization section. }

unit Tls13.KeySchedule.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Security.Crypto, Security.Kdf,
  Security.Tls13.KeySchedule, CipherTest.Support, OpenSSL.Reference;

type
  TTls13KeyScheduleTests = class(TTestCase)
  published
    { RFC 8448 section 3: from the (EC)DHE shared secret and the two
      transcript hashes the trace gives, the early secret, both "derived"
      secrets, the handshake secret, the client and server handshake
      traffic secrets, the master secret, the client and server
      application traffic secrets, and the write key and IV of each of the
      four traffic secrets (AES-128-GCM, 16-byte keys, 12-byte IVs). }
    procedure TestKeySchedule_Rfc8448SimpleHandshake;
    { The HkdfLabel structure (RFC 8446 section 7.1) is the 2-byte length,
      the 1-byte length of "tls13 " + label, that string, the 1-byte length
      of the context and the context. }
    procedure TestExpandLabel_EncodesHkdfLabel;
    { Derive-Secret is Expand-Label with the hash's length: 32 bytes for
      SHA-256, 48 for SHA-384. }
    procedure TestDeriveSecret_HashLength;
    { Random secrets, labels, contexts and lengths: SHA-256 and SHA-384
      Expand-Label against OpenSSL's TLS13-KDF (ignored without OpenSSL 3). }
    procedure TestExpandLabel_MatchesOpenSsl_Random;
    { A label that makes "tls13 " + label longer than 255 bytes, a context
      longer than 255 bytes, and a length outside 0..65535 raise
      ECryptoError. }
    procedure TestExpandLabel_RejectsBadArguments;
  end;

implementation

const
  { RFC 8448 section 3 inputs }
  ECDHE = '8bd4054fb55b9d63fdfbacf9f04b9f0d35e6d63f537563efd46272900f89492d';
  { Transcript-Hash(ClientHello, ServerHello) }
  HASH_CH_SH = '860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8';
  { Transcript-Hash(ClientHello .. server Finished) }
  HASH_CH_SF = '9608102a0f1ccc6db6250b7b7e417b1a000eaada3daae4777a7686c9ff83df13';

procedure TTls13KeyScheduleTests.TestKeySchedule_Rfc8448SimpleHandshake;
var
  Zero, EmptyHash, Early, Derived, Hs, Chs, Shs, Master, Cap, Sap: string;
begin
  Zero := DupeString(Chr(0), 32);
  EmptyHash := Sha256('');
  { early secret = HKDF-Extract(0, 0): no PSK }
  Early := HkdfExtract(TSha256Digest, Zero, Zero);
  AssertEquals('early secret',
    '33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a', ToHex(Early));
  Derived := Tls13DeriveSecret(TSha256Digest, Early, 'derived', EmptyHash);
  AssertEquals('derived (early)',
    '6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba', ToHex(Derived));
  Hs := HkdfExtract(TSha256Digest, Derived, UnHex(ECDHE));
  AssertEquals('handshake secret',
    '1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac', ToHex(Hs));
  Chs := Tls13DeriveSecret(TSha256Digest, Hs, 'c hs traffic', UnHex(HASH_CH_SH));
  AssertEquals('client handshake traffic secret',
    'b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21', ToHex(Chs));
  Shs := Tls13DeriveSecret(TSha256Digest, Hs, 's hs traffic', UnHex(HASH_CH_SH));
  AssertEquals('server handshake traffic secret',
    'b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38', ToHex(Shs));
  Derived := Tls13DeriveSecret(TSha256Digest, Hs, 'derived', EmptyHash);
  AssertEquals('derived (handshake)',
    '43de77e0c77713859a944db9db2590b53190a65b3ee2e4f12dd7a0bb7ce254b4', ToHex(Derived));
  Master := HkdfExtract(TSha256Digest, Derived, Zero);
  AssertEquals('master secret',
    '18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919', ToHex(Master));
  Cap := Tls13DeriveSecret(TSha256Digest, Master, 'c ap traffic', UnHex(HASH_CH_SF));
  AssertEquals('client application traffic secret',
    '9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5', ToHex(Cap));
  Sap := Tls13DeriveSecret(TSha256Digest, Master, 's ap traffic', UnHex(HASH_CH_SF));
  AssertEquals('server application traffic secret',
    'a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643', ToHex(Sap));
  { RFC 8446 section 7.3: key = Expand-Label(secret, "key", "", 16),
    iv = Expand-Label(secret, "iv", "", 12) }
  AssertEquals('server handshake key', '3fce516009c21727d0f2e4e86ee403bc',
    ToHex(Tls13HkdfExpandLabel(TSha256Digest, Shs, 'key', '', 16)));
  AssertEquals('server handshake iv', '5d313eb2671276ee13000b30',
    ToHex(Tls13HkdfExpandLabel(TSha256Digest, Shs, 'iv', '', 12)));
  AssertEquals('client handshake key', 'dbfaa693d1762c5b666af5d950258d01',
    ToHex(Tls13HkdfExpandLabel(TSha256Digest, Chs, 'key', '', 16)));
  AssertEquals('client handshake iv', '5bd3c71b836e0b76bb73265f',
    ToHex(Tls13HkdfExpandLabel(TSha256Digest, Chs, 'iv', '', 12)));
  AssertEquals('server application key', '9f02283b6c9c07efc26bb9f2ac92e356',
    ToHex(Tls13HkdfExpandLabel(TSha256Digest, Sap, 'key', '', 16)));
  AssertEquals('server application iv', 'cf782b88dd83549aadf1e984',
    ToHex(Tls13HkdfExpandLabel(TSha256Digest, Sap, 'iv', '', 12)));
  AssertEquals('client application key', '17422dda596ed5d9acd890e3c63f5051',
    ToHex(Tls13HkdfExpandLabel(TSha256Digest, Cap, 'key', '', 16)));
  AssertEquals('client application iv', '5b78923dee08579033e523d9',
    ToHex(Tls13HkdfExpandLabel(TSha256Digest, Cap, 'iv', '', 12)));
end;

procedure TTls13KeyScheduleTests.TestExpandLabel_EncodesHkdfLabel;
var
  Secret, Ctx: string;
begin
  Secret := UnHex('b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38');
  Ctx := UnHex('0102030405');
  { length 0x0020, label length 6 + 4, "tls13 test", context length 5 }
  AssertEquals('SHA-256',
    ToHex(HkdfExpand(TSha256Digest, Secret,
      UnHex('00200a' + '746c73313320' + '74657374' + '05' + '0102030405'), 32)),
    ToHex(Tls13HkdfExpandLabel(TSha256Digest, Secret, 'test', Ctx, 32)));
  AssertEquals('SHA-384, empty context',
    ToHex(HkdfExpand(TSha384Digest, Secret,
      UnHex('01000a' + '746c73313320' + '74657374' + '00'), 256)),
    ToHex(Tls13HkdfExpandLabel(TSha384Digest, Secret, 'test', '', 256)));
end;

procedure TTls13KeyScheduleTests.TestDeriveSecret_HashLength;
var
  Secret: string;
begin
  Secret := UnHex('18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919');
  AssertEquals('SHA-256', 32, Length(Tls13DeriveSecret(TSha256Digest, Secret,
    'derived', Sha256(''))));
  AssertEquals('SHA-384', 48, Length(Tls13DeriveSecret(TSha384Digest, Secret,
    'derived', Sha384(''))));
  AssertEquals('SHA-384 is Expand-Label with 48 bytes',
    ToHex(Tls13HkdfExpandLabel(TSha384Digest, Secret, 'c hs traffic', Sha384('x'), 48)),
    ToHex(Tls13DeriveSecret(TSha384Digest, Secret, 'c hs traffic', Sha384('x'))));
end;

procedure TTls13KeyScheduleTests.TestExpandLabel_MatchesOpenSsl_Random;
const
  Labels: array[0..7] of string = ('key', 'iv', 'finished', 'derived',
    'c hs traffic', 's ap traffic', 'traffic upd', 'exp master');
var
  R: TTestBytes;
  Secret, Lbl, Ctx: string;
  I, Len: Int;
  UseSha384: Boolean;
begin
  if not OpenSSLAvailable() then
  begin
    Ignore('OpenSSL libcrypto 3 not found');
    Exit;
  end;
  { the reference reproduces RFC 8448's server handshake key }
  AssertEquals('reference', '3fce516009c21727d0f2e4e86ee403bc',
    ToHex(OsslTls13ExpandLabel('SHA256', UnHex(
      'b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38'),
      'key', '', 16)));
  R := TTestBytes.Create(844613);
  for I := 0 to 99 do
  begin
    UseSha384 := (I mod 2) = 1;
    if UseSha384 then
      Secret := R.Bytes(48)
    else
      Secret := R.Bytes(32);
    if (I mod 4) < 2 then
      Lbl := Labels[R.Below(8)]
    else
      Lbl := R.Bytes(1 + R.Below(60));
    Ctx := R.Bytes(R.Below(70));
    Len := 1 + R.Below(300);
    if UseSha384 then
      AssertEquals('SHA-384 round ' + IntToStr(I),
        ToHex(OsslTls13ExpandLabel('SHA384', Secret, Lbl, Ctx, Len)),
        ToHex(Tls13HkdfExpandLabel(TSha384Digest, Secret, Lbl, Ctx, Len)))
    else
      AssertEquals('SHA-256 round ' + IntToStr(I),
        ToHex(OsslTls13ExpandLabel('SHA256', Secret, Lbl, Ctx, Len)),
        ToHex(Tls13HkdfExpandLabel(TSha256Digest, Secret, Lbl, Ctx, Len)));
  end;
end;

procedure TTls13KeyScheduleTests.TestExpandLabel_RejectsBadArguments;
var
  Secret: string;
  Raised: Boolean;
begin
  Secret := Sha256('secret');
  Raised := False;
  try
    Tls13HkdfExpandLabel(TSha256Digest, Secret, DupeString('a', 250), '', 16);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('label of 256 bytes with the prefix', Raised);
  { 249 bytes + the 6-byte prefix is exactly 255: accepted }
  AssertEquals('label of 255 bytes with the prefix', 16,
    Length(Tls13HkdfExpandLabel(TSha256Digest, Secret, DupeString('a', 249), '', 16)));
  Raised := False;
  try
    Tls13HkdfExpandLabel(TSha256Digest, Secret, 'key', DupeString('c', 256), 16);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('context of 256 bytes', Raised);
  Raised := False;
  try
    Tls13HkdfExpandLabel(TSha256Digest, Secret, 'key', '', -1);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('negative length', Raised);
  Raised := False;
  try
    Tls13HkdfExpandLabel(TSha256Digest, Secret, 'key', '', 65536);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('length over 65535', Raised);
end;

initialization
  RegisterTest(TTls13KeyScheduleTests);

end.
