{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Xts, XTS-AES (IEEE Std 1619-2007, NIST SP 800-38E).
  Every vector runs on the software AES path and, where the CPU has AES
  instructions, the hardware one.  Self-registers via the initialization
  section. }

unit Xts.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Aes, Security.Xts, CipherTest.Support, OpenSSL.Reference;

type
  TXtsTests = class(TTestCase)
  private
    procedure NeedHardware;
    { Encrypts APlain as data unit ADataUnit, expects ACipher, decrypts it
      back (hex arguments). }
    procedure CheckUnit(const ALabel: string; AImpl: TAesImplementation;
      const AKey: string; ADataUnit: UInt64; const APlain, ACipher: string);
    procedure CheckIeee1619(AImpl: TAesImplementation);
  published
    { IEEE Std 1619-2007 annex B: vectors 2 and 3 (XTS-AES-128, 32 bytes),
      4 (XTS-AES-128, 512 bytes), 10 (XTS-AES-256, 512 bytes) and the
      ciphertext-stealing vectors 15 to 18 (17 to 20 bytes), encrypt and
      decrypt. }
    procedure TestIeee1619Vectors_Software;
    procedure TestIeee1619Vectors_Hardware;
    { IEEE 1619 vector 1 has two equal (all-zero) key halves, which the
      SP 800-38E key check forbids: Create raises, for both key sizes. }
    procedure TestEqualKeyHalves_Rejected;
    { The 16-byte tweak forms give what the data unit number does for the
      same tweak (its 128-bit little-endian encoding). }
    procedure TestTweakFormMatchesDataUnit;
    { Every length from 16 to 80 bytes (whole blocks and ciphertext
      stealing) round-trips, in place on a buffer as well as between
      strings, and the software and default paths agree. }
    procedure TestLengths_RoundTripInPlace;
    { Random keys, tweaks and lengths (with and without ciphertext
      stealing) against OpenSSL's aes-128-xts and aes-256-xts (ignored
      without OpenSSL 3). }
    procedure TestMatchesOpenSsl_Random;
    { A key of the wrong length, a data unit shorter than 16 bytes and a
      tweak that is not 16 bytes raise EAesError. }
    procedure TestBadSizes_Raise;
  end;

implementation

procedure TXtsTests.NeedHardware;
begin
  if not AesHardwareAvailable() then
    Ignore('this CPU has no AES instructions');
end;

procedure TXtsTests.CheckUnit(const ALabel: string; AImpl: TAesImplementation;
  const AKey: string; ADataUnit: UInt64; const APlain, ACipher: string);
var
  X: TAesXts;
begin
  X := TAesXts.Create(UnHex(AKey), AImpl);
  AssertEquals(ALabel + ' encrypt', ACipher, ToHex(X.Encrypt(UnHex(APlain), ADataUnit)));
  AssertEquals(ALabel + ' decrypt', APlain, ToHex(X.Decrypt(UnHex(ACipher), ADataUnit)));
end;

{ 000102..ff twice: the plaintext of IEEE 1619 vectors 4 and 10 }
function Ramp512: string;
var
  I: Int;
begin
  Result := '';
  for I := 0 to 511 do
    Result := Result + Chr(I and $FF);
  Result := ToHex(Result);
end;

procedure TXtsTests.CheckIeee1619(AImpl: TAesImplementation);
const
  K15 = 'fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0';
begin
  { IEEE 1619-2007 vector 2 }
  CheckUnit('vector 2', AImpl,
    '1111111111111111111111111111111122222222222222222222222222222222',
    $3333333333,
    '4444444444444444444444444444444444444444444444444444444444444444',
    'c454185e6a16936e39334038acef838bfb186fff7480adc4289382ecd6d394f0');
  { IEEE 1619-2007 vector 3 }
  CheckUnit('vector 3', AImpl,
    'fffefdfcfbfaf9f8f7f6f5f4f3f2f1f022222222222222222222222222222222',
    $3333333333,
    '4444444444444444444444444444444444444444444444444444444444444444',
    'af85336b597afc1a900b2eb21ec949d292df4c047e0b21532186a5971a227a89');
  { IEEE 1619-2007 vector 4 (data unit 0, 512 bytes); the published
    ciphertext was also confirmed against OpenSSL 3 }
  CheckUnit('vector 4', AImpl,
    '2718281828459045235360287471352631415926535897932384626433832795',
    0, Ramp512(),
    '27a7479befa1d476489f308cd4cfa6e2a96e4bbe3208ff25287dd3819616e89c'
    + 'c78cf7f5e543445f8333d8fa7f56000005279fa5d8b5e4ad40e736ddb4d35412'
    + '328063fd2aab53e5ea1e0a9f332500a5df9487d07a5c92cc512c8866c7e860ce'
    + '93fdf166a24912b422976146ae20ce846bb7dc9ba94a767aaef20c0d61ad0265'
    + '5ea92dc4c4e41a8952c651d33174be51a10c421110e6d81588ede82103a252d8'
    + 'a750e8768defffed9122810aaeb99f9172af82b604dc4b8e51bcb08235a6f434'
    + '1332e4ca60482a4ba1a03b3e65008fc5da76b70bf1690db4eae29c5f1badd03c'
    + '5ccf2a55d705ddcd86d449511ceb7ec30bf12b1fa35b913f9f747a8afd1b130e'
    + '94bff94effd01a91735ca1726acd0b197c4e5b03393697e126826fb6bbde8ecc'
    + '1e08298516e2c9ed03ff3c1b7860f6de76d4cecd94c8119855ef5297ca67e9f3'
    + 'e7ff72b1e99785ca0a7e7720c5b36dc6d72cac9574c8cbbc2f801e23e56fd344'
    + 'b07f22154beba0f08ce8891e643ed995c94d9a69c9f1b5f499027a78572aeebd'
    + '74d20cc39881c213ee770b1010e4bea718846977ae119f7a023ab58cca0ad752'
    + 'afe656bb3c17256a9f6e9bf19fdd5a38fc82bbe872c5539edb609ef4f79c203e'
    + 'bb140f2e583cb2ad15b4aa5b655016a8449277dbd477ef2c8d6c017db738b18d'
    + 'eb4a427d1923ce3ff262735779a418f20a282df920147beabe421ee5319d0568');
  { IEEE 1619-2007 vector 10 (XTS-AES-256, data unit $ff, 512 bytes) }
  CheckUnit('vector 10', AImpl,
    '27182818284590452353602874713526624977572470936999595749669676273141592653589793238462643383279502884197169399375105820974944592',
    $ff, Ramp512(),
    '1c3b3a102f770386e4836c99e370cf9bea00803f5e482357a4ae12d414a3e63b'
    + '5d31e276f8fe4a8d66b317f9ac683f44680a86ac35adfc3345befecb4bb188fd'
    + '5776926c49a3095eb108fd1098baec70aaa66999a72a82f27d848b21d4a741b0'
    + 'c5cd4d5fff9dac89aeba122961d03a757123e9870f8acf1000020887891429ca'
    + '2a3e7a7d7df7b10355165c8b9a6d0a7de8b062c4500dc4cd120c0f7418dae3d0'
    + 'b5781c34803fa75421c790dfe1de1834f280d7667b327f6c8cd7557e12ac3a0f'
    + '93ec05c52e0493ef31a12d3d9260f79a289d6a379bc70c50841473d1a8cc81ec'
    + '583e9645e07b8d9670655ba5bbcfecc6dc3966380ad8fecb17b6ba02469a020a'
    + '84e18e8f84252070c13e9f1f289be54fbc481457778f616015e1327a02b140f1'
    + '505eb309326d68378f8374595c849d84f4c333ec4423885143cb47bd71c5edae'
    + '9be69a2ffeceb1bec9de244fbe15992b11b77c040f12bd8f6a975a44a0f90c29'
    + 'a9abc3d4d893927284c58754cce294529f8614dcd2aba991925fedc4ae74ffac'
    + '6e333b93eb4aff0479da9a410e4450e0dd7ae4c6e2910900575da401fc07059f'
    + '645e8b7e9bfdef33943054ff84011493c27b3429eaedb4ed5376441a77ed4385'
    + '1ad77f16f541dfd269d50d6a5f14fb0aab1cbb4c1550be97f7ab4066193c4caa'
    + '773dad38014bd2092fa755c824bb5e54c4f36ffda9fcea70b9c6e693e148c151');
  { IEEE 1619-2007 vectors 15 to 18: ciphertext stealing, data unit
    $123456789a, 17 to 20 bytes }
  CheckUnit('vector 15', AImpl, K15, $123456789a,
    '000102030405060708090a0b0c0d0e0f10', '6c1625db4671522d3d7599601de7ca09ed');
  CheckUnit('vector 16', AImpl, K15, $123456789a,
    '000102030405060708090a0b0c0d0e0f1011', 'd069444b7a7e0cab09e24447d24deb1fedbf');
  CheckUnit('vector 17', AImpl, K15, $123456789a,
    '000102030405060708090a0b0c0d0e0f101112', 'e5df1351c0544ba1350b3363cd8ef4beedbf9d');
  CheckUnit('vector 18', AImpl, K15, $123456789a,
    '000102030405060708090a0b0c0d0e0f10111213',
    '9d84c813f719aa2c7be3f66171c7c5c2edbf9dac');
end;

procedure TXtsTests.TestIeee1619Vectors_Software;
begin
  CheckIeee1619(aiSoftware);
end;

procedure TXtsTests.TestIeee1619Vectors_Hardware;
begin
  NeedHardware();
  CheckIeee1619(aiHardware);
end;

procedure TXtsTests.TestEqualKeyHalves_Rejected;
var
  X: TAesXts;
  Raised: Boolean;
begin
  { IEEE 1619-2007 vector 1: Key1 = Key2 = 0 }
  Raised := False;
  try
    X := TAesXts.Create(UnHex('0000000000000000000000000000000000000000000000000000000000000000'));
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('XTS-AES-128 with equal halves', Raised);
  Raised := False;
  try
    X := TAesXts.Create(UnHex('000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f'
      + '000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f'));
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('XTS-AES-256 with equal halves', Raised);
  { halves differing in the last byte only are accepted }
  X := TAesXts.Create(UnHex('0000000000000000000000000000000000000000000000000000000000000001'));
  AssertEquals('one differing byte is enough', 32,
    Length(X.Encrypt(UnHex('4444444444444444444444444444444444444444444444444444444444444444'), 0)));
end;

procedure TXtsTests.TestTweakFormMatchesDataUnit;
var
  X: TAesXts;
  P: string;
begin
  X := TAesXts.Create(UnHex('fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0'));
  P := UnHex('000102030405060708090a0b0c0d0e0f1011121314151617');
  AssertEquals('encrypt', ToHex(X.Encrypt(P, $123456789a)),
    ToHex(X.EncryptWithTweak(P, UnHex('9a785634120000000000000000000000'))));
  AssertEquals('decrypt', ToHex(X.Decrypt(P, $123456789a)),
    ToHex(X.DecryptWithTweak(P, UnHex('9a785634120000000000000000000000'))));
end;

procedure TXtsTests.TestLengths_RoundTripInPlace;
var
  R: TTestBytes;
  Soft, Auto: TAesXts;
  Key, Plain, C, Buf: string;
  N: Int;
begin
  R := TTestBytes.Create(1619);
  Key := R.Bytes(64);
  Soft := TAesXts.Create(Key, aiSoftware);
  Auto := TAesXts.Create(Key);
  for N := 16 to 80 do
  begin
    Plain := R.Bytes(N);
    C := Soft.Encrypt(Plain, UInt64(N) * 977);
    AssertEquals('length kept', N, Length(C));
    AssertEquals('default path, ' + IntToStr(N) + ' bytes', ToHex(C),
      ToHex(Auto.Encrypt(Plain, UInt64(N) * 977)));
    Buf := Copy(Plain, 0, N);
    Auto.EncryptBuf(Pointer(Buf), Pointer(Buf), N, UInt64(N) * 977);
    AssertEquals('in place, ' + IntToStr(N) + ' bytes', ToHex(C), ToHex(Buf));
    Soft.DecryptBuf(Pointer(Buf), Pointer(Buf), N, UInt64(N) * 977);
    AssertEquals('decrypt in place, ' + IntToStr(N) + ' bytes', ToHex(Plain), ToHex(Buf));
    AssertFalse('another data unit differs',
      ToHex(C) = ToHex(Soft.Encrypt(Plain, UInt64(N) * 977 + 1)));
  end;
end;

procedure TXtsTests.TestMatchesOpenSsl_Random;
var
  R: TTestBytes;
  Soft, Auto: TAesXts;
  Key, Tweak, Data, Name, Want: string;
  I, KeyLen, Len: Int;
begin
  if not OsslCiphersAvailable() then
    Ignore('OpenSSL 3 libcrypto not found');
  R := TTestBytes.Create(800038);
  for I := 0 to 39 do
  begin
    KeyLen := 32 + 32 * (I mod 2);
    Key := R.Bytes(KeyLen);
    Tweak := R.Bytes(16);
    Len := 16 + R.Below(600);
    if (I mod 4) = 0 then
      Len := 4096;
    Data := R.Bytes(Len);
    Name := 'aes-' + IntToStr(KeyLen * 4) + '-xts';
    Soft := TAesXts.Create(Key, aiSoftware);
    Auto := TAesXts.Create(Key);
    Want := ToHex(OsslCipher(Name, Key, Tweak, Data, False));
    AssertEquals(Name + ' software, ' + IntToStr(Len) + ' bytes', Want,
      ToHex(Soft.EncryptWithTweak(Data, Tweak)));
    AssertEquals(Name + ' default, ' + IntToStr(Len) + ' bytes', Want,
      ToHex(Auto.EncryptWithTweak(Data, Tweak)));
    Want := ToHex(OsslCipher(Name, Key, Tweak, Data, True));
    AssertEquals(Name + ' decrypt, ' + IntToStr(Len) + ' bytes', Want,
      ToHex(Auto.DecryptWithTweak(Data, Tweak)));
  end;
end;

procedure TXtsTests.TestBadSizes_Raise;
var
  X: TAesXts;
  Raised: Boolean;
begin
  Raised := False;
  try
    X := TAesXts.Create(UnHex('000102030405060708090a0b0c0d0e0f'));
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('16-byte key', Raised);
  X := TAesXts.Create(UnHex('1111111111111111111111111111111122222222222222222222222222222222'));
  Raised := False;
  try
    X.Encrypt(UnHex('000102030405060708090a0b0c0d0e'), 0);
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('15-byte data unit', Raised);
  Raised := False;
  try
    X.EncryptWithTweak(UnHex('000102030405060708090a0b0c0d0e0f'), UnHex('0001'));
  except
    on E: EAesError do
      Raised := True;
  end;
  AssertTrue('2-byte tweak', Raised);
end;

initialization
  RegisterTest(TXtsTests);

end.
