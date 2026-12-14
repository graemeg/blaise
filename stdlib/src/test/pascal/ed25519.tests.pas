{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Ed25519, Ed25519 verification (RFC 8032 5.1.7): the
  RFC 8032 section 7.1 vectors, every Wycheproof ed25519_test case, and
  signatures OpenSSL makes on random messages with flipped-bit negatives.
  Self-registers via the initialization section. }

unit Ed25519.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Crypto, Security.Ed25519,
  CipherTest.Support, SigTest.Support, OpenSSL.Reference, Wycheproof.Ed25519;

type
  TEd25519Tests = class(TTestCase)
  private
    procedure NeedOpenSsl;
  published
    { RFC 8032 section 7.1: TEST 1, TEST 2, TEST 3 and TEST SHA(abc)
      verify, and each fails with a flipped bit in the key, the message or
      the signature. }
    procedure TestRfc8032Vectors;
    { Wycheproof ed25519_test.json, all 210 cases: S + nL and other
      malleated S values, non-canonical and off-curve R and A, truncated and
      extended signatures are rejected; "acceptable" cases may go either
      way. }
    procedure TestWycheproof;
    { RFC 8032 TEST 1 with S replaced by S + L (same value mod L) is
      rejected, as is S = L; a wrong key or signature length is False. }
    procedure TestNonCanonicalS_AndLengths;
    { Fresh OpenSSL Ed25519 keys sign random messages (EVP_DigestSign);
      each verifies, a flipped bit anywhere does not. }
    procedure TestOpenSsl_SignVerify;
    { Signing, RFC 8032 section 7.1: from each test's SECRET KEY (the
      seed) the PUBLIC KEY is derived (5.1.5) and the SIGNATURE produced
      (5.1.6) byte for byte, for TEST 1, 2, 3 and SHA(abc). }
    procedure TestSign_Rfc8032Vectors;
    { Ed25519 is deterministic, so for fresh OpenSSL keys (seed read with
      EVP_PKEY_get_raw_private_key) the public key and every signature on
      random messages equal OpenSSL's exactly, and verify here. }
    procedure TestSign_MatchesOpenSsl;
    { A seed that is not 32 bytes raises; Wipe clears the key, after which
      Sign raises. }
    procedure TestSign_KeyChecks;
  end;

implementation

procedure TEd25519Tests.NeedOpenSsl;
begin
  if not OsslPkeyAvailable() then
    Ignore('OpenSSL 3 libcrypto is not available');
end;

procedure CheckRfc(T: TTestCase; const ALabel, APub, AMsg, ASig: string);
var
  Pub, Msg, Sig: string;
begin
  Pub := UnHex(APub);
  Msg := UnHex(AMsg);
  Sig := UnHex(ASig);
  T.AssertTrue(ALabel + ' verifies', Ed25519Verify(Pub, Msg, Sig));
  T.AssertFalse(ALabel + ' flipped key', Ed25519Verify(FlipBit(Pub, 3), Msg, Sig));
  T.AssertFalse(ALabel + ' flipped R', Ed25519Verify(Pub, Msg, FlipBit(Sig, 9)));
  T.AssertFalse(ALabel + ' flipped S', Ed25519Verify(Pub, Msg, FlipBit(Sig, 300)));
  T.AssertFalse(ALabel + ' other message', Ed25519Verify(Pub, Msg + 'x', Sig));
end;

procedure TEd25519Tests.TestRfc8032Vectors;
begin
  CheckRfc(Self, 'TEST 1', 'd75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a', '',
    'e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e3970'
    + '1cf9b46bd25bf5f0595bbe24655141438e7a100b');
  CheckRfc(Self, 'TEST 2', '3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c', '72',
    '92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613'
    + 'd0f11d8c387b2eaeb4302aeeb00d291612bb0c00');
  CheckRfc(Self, 'TEST 3', 'fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025', 'af82',
    '6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760'
    + '984dc6594a7c15e9716ed28dc027beceea1ec40a');
  CheckRfc(Self, 'TEST SHA(abc)', 'ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf',
    'ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23'
    + 'a3feebbd454d4423643ce80e2a9ac94fa54ca49f',
    'dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c6'
    + '6431e0303dca179c138ac17ad9bef1177331a704');
end;

procedure TEd25519Tests.TestWycheproof;
var
  I, Valid, Invalid: Int;
  C: TWycheproofCase;
  Ok: Boolean;
begin
  Valid := 0;
  Invalid := 0;
  for I := 0 to High(ED25519_CASES) do
  begin
    C := ParseWycheproofCase(ED25519_CASES[I]);
    Ok := Ed25519Verify(UnHex(ED25519_KEYS[C.Group]), C.Msg, C.Sig);
    if C.Outcome = 'v' then
    begin
      AssertTrue('tcId ' + IntToStr(C.TcId) + ' valid', Ok);
      Valid := Valid + 1;
    end
    else if C.Outcome = 'i' then
    begin
      AssertFalse('tcId ' + IntToStr(C.TcId) + ' invalid', Ok);
      Invalid := Invalid + 1;
    end;
  end;
  AssertEquals('valid cases', 117, Valid);
  AssertEquals('invalid cases', 64, Invalid);
end;

{ Adds the little-endian 32-byte A and B mod 2^256. }
function AddLE(const A, B: string): string;
var
  I, Carry, S: Int;
begin
  SetLength(Result, 32);
  Carry := 0;
  for I := 0 to 31 do
  begin
    S := Byte(A[I]) + Byte(B[I]) + Carry;
    Result[I] := Byte(S and $FF);
    Carry := S shr 8;
  end;
end;

function ReverseBytes(const S: string): string;
var
  I: Int;
begin
  SetLength(Result, Length(S));
  for I := 0 to Length(S) - 1 do
    Result[I] := Byte(S[Length(S) - 1 - I]);
end;

procedure TEd25519Tests.TestNonCanonicalS_AndLengths;
var
  Pub, Sig, L: string;
begin
  Pub := UnHex('d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a');
  Sig := UnHex('e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e3970'
    + '1cf9b46bd25bf5f0595bbe24655141438e7a100b');
  L := ReverseBytes(UnHex('1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed'));
  AssertTrue('original', Ed25519Verify(Pub, '', Sig));
  AssertFalse('S + L', Ed25519Verify(Pub, '', Copy(Sig, 0, 32) + AddLE(Copy(Sig, 32, 32), L)));
  AssertFalse('S = L', Ed25519Verify(Pub, '', Copy(Sig, 0, 32) + L));
  AssertFalse('short key', Ed25519Verify(Copy(Pub, 0, 31), '', Sig));
  AssertFalse('short signature', Ed25519Verify(Pub, '', Copy(Sig, 0, 63)));
  AssertFalse('long signature', Ed25519Verify(Pub, '', Sig + 'x'));
  AssertFalse('empty', Ed25519Verify('', '', ''));
end;

procedure TEd25519Tests.TestOpenSsl_SignVerify;
var
  Rand: TTestBytes;
  OKey: Pointer;
  Pub, Msg, Sig: string;
  K, J: Int;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(25519);
  for K := 0 to 3 do
  begin
    OKey := OsslGenerateKey('ED25519', '');
    try
      Pub := OsslRawPublicKey(OKey);
      AssertEquals('raw key length', 32, Length(Pub));
      for J := 0 to 4 do
      begin
        Msg := Rand.Bytes(Rand.Below(200));
        Sig := OsslSign(OKey, '', Msg, False, 0);
        AssertTrue('OpenSSL signature', Ed25519Verify(Pub, Msg, Sig));
        AssertFalse('flipped signature', Ed25519Verify(Pub, Msg,
          FlipBit(Sig, Rand.Below(512))));
        AssertFalse('flipped message', Ed25519Verify(Pub, FlipBit(Msg + 'm',
          Rand.Below(8 * (Length(Msg) + 1))), Sig));
        AssertFalse('flipped key', Ed25519Verify(FlipBit(Pub, Rand.Below(256)), Msg, Sig));
      end;
    finally
      OsslFreeKey(OKey);
    end;
  end;
  Rand.Free();
end;

procedure CheckSign(T: TTestCase; const ALabel, ASeed, APub, AMsg, ASig: string);
var
  Key: TEd25519PrivateKey;
begin
  Key := TEd25519PrivateKey.Create(UnHex(ASeed));
  try
    T.AssertEquals(ALabel + ' public key', APub, ToHex(Key.PublicKey));
    T.AssertEquals(ALabel + ' signature', ASig, ToHex(Key.Sign(UnHex(AMsg))));
  finally
    Key.Free();
  end;
  T.AssertEquals(ALabel + ' Ed25519PublicKeyFromSeed', APub, ToHex(Ed25519PublicKeyFromSeed(UnHex(ASeed))));
  T.AssertEquals(ALabel + ' Ed25519Sign', ASig, ToHex(Ed25519Sign(UnHex(ASeed), UnHex(AMsg))));
end;

procedure TEd25519Tests.TestSign_Rfc8032Vectors;
begin
  CheckSign(Self, 'TEST 1', '9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60',
    'd75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a', '',
    'e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e3970'
    + '1cf9b46bd25bf5f0595bbe24655141438e7a100b');
  CheckSign(Self, 'TEST 2', '4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb',
    '3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c', '72',
    '92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613'
    + 'd0f11d8c387b2eaeb4302aeeb00d291612bb0c00');
  CheckSign(Self, 'TEST 3', 'c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7',
    'fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025', 'af82',
    '6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760'
    + '984dc6594a7c15e9716ed28dc027beceea1ec40a');
  CheckSign(Self, 'TEST SHA(abc)', '833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42',
    'ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf',
    'ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23'
    + 'a3feebbd454d4423643ce80e2a9ac94fa54ca49f',
    'dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c6'
    + '6431e0303dca179c138ac17ad9bef1177331a704');
end;

procedure TEd25519Tests.TestSign_MatchesOpenSsl;
var
  Rand: TTestBytes;
  OKey: Pointer;
  Key: TEd25519PrivateKey;
  Msg, Sig: string;
  K, J: Int;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(8032);
  for K := 0 to 3 do
  begin
    OKey := OsslGenerateKey('ED25519', '');
    Key := TEd25519PrivateKey.Create(OsslRawPrivateKey(OKey));
    try
      AssertEquals('public key', ToHex(OsslRawPublicKey(OKey)), ToHex(Key.PublicKey));
      for J := 0 to 4 do
      begin
        Msg := Rand.Bytes(Rand.Below(300));
        Sig := Key.Sign(Msg);
        AssertEquals('signature equals OpenSSL''s', ToHex(OsslSign(OKey, '', Msg, False, 0)), ToHex(Sig));
        AssertTrue('verifies', Ed25519Verify(Key.PublicKey, Msg, Sig));
      end;
    finally
      Key.Free();
      OsslFreeKey(OKey);
    end;
  end;
  Rand.Free();
end;

procedure TEd25519Tests.TestSign_KeyChecks;
var
  Key: TEd25519PrivateKey;
  Raised: Boolean;
begin
  Raised := False;
  try
    TEd25519PrivateKey.Create(UnHex('0011'));
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('short seed raises', Raised);
  Key := TEd25519PrivateKey.Create(UnHex(
    '9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60'));
  Key.Wipe();
  Raised := False;
  try
    Key.Sign('x');
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('Sign after Wipe raises', Raised);
  Key.Free();
end;

initialization
  RegisterTest(TEd25519Tests);
end.
