{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Signature verification with SHA-384, as TLS 1.3 uses it
  (rsa_pss_rsae_sha384, rsa_pkcs1_sha384 in certificates,
  ecdsa_secp384r1_sha384): every Wycheproof case of
  rsa_signature_2048_sha384_test, rsa_pss_2048_sha384_mgf1_48_test and
  ecdsa_secp384r1_sha384_test, and OpenSSL signatures on random messages.
  Needs TSha384Digest from Security.Crypto.  Self-registers via the
  initialization section. }

unit Sha384Sig.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Crypto, Security.Rsa, Security.Ecdsa,
  CipherTest.Support, SigTest.Support, OpenSSL.Reference, Wycheproof.Sha384;

type
  TSha384SigTests = class(TTestCase)
  private
    procedure NeedOpenSsl;
  published
    { Wycheproof rsa_signature_2048_sha384_test.json, all 258 cases. }
    procedure TestWycheproof_RsaPkcs1Sha384;
    { Wycheproof rsa_pss_2048_sha384_mgf1_48_test.json, all 141 cases. }
    procedure TestWycheproof_RsaPssSha384;
    { Wycheproof ecdsa_secp384r1_sha384_test.json, all 504 cases. }
    procedure TestWycheproof_EcdsaP384Sha384;
    { OpenSSL signs random messages with SHA-384: RSA-PSS and PKCS#1 v1.5
      (2048-bit key), ECDSA P-384 and P-256.  Each verifies; a flipped bit
      in the signature or the message does not, nor does SHA-512. }
    procedure TestOpenSsl_SignVerify;
  end;

implementation

procedure TSha384SigTests.NeedOpenSsl;
begin
  if not OsslPkeyAvailable() then
    Ignore('OpenSSL 3 libcrypto is not available');
end;

procedure TSha384SigTests.TestWycheproof_RsaPkcs1Sha384;
var
  I, Valid, Invalid: Int;
  C: TWycheproofCase;
  Key: TRsaPublicKey;
  Ok: Boolean;
begin
  Valid := 0;
  Invalid := 0;
  for I := 0 to High(RSA_PKCS1_SHA384_CASES) do
  begin
    C := ParseWycheproofCase(RSA_PKCS1_SHA384_CASES[I]);
    Key := TRsaPublicKey.Create(UnHex(SplitColon(RSA_PKCS1_SHA384_KEYS[C.Group], 0)),
      UnHex(SplitColon(RSA_PKCS1_SHA384_KEYS[C.Group], 1)));
    Ok := Key.VerifyPkcs1(C.Msg, C.Sig, TSha384Digest);
    Key.Free();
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
  AssertEquals('valid cases', 7, Valid);
  AssertEquals('invalid cases', 250, Invalid);
end;

procedure TSha384SigTests.TestWycheproof_RsaPssSha384;
var
  I, Valid, Invalid: Int;
  C: TWycheproofCase;
  Key: TRsaPublicKey;
  Ok: Boolean;
begin
  Valid := 0;
  Invalid := 0;
  for I := 0 to High(RSA_PSS_SHA384_CASES) do
  begin
    C := ParseWycheproofCase(RSA_PSS_SHA384_CASES[I]);
    Key := TRsaPublicKey.Create(UnHex(SplitColon(RSA_PSS_SHA384_KEYS[C.Group], 0)),
      UnHex(SplitColon(RSA_PSS_SHA384_KEYS[C.Group], 1)));
    Ok := Key.VerifyPss(C.Msg, C.Sig, TSha384Digest, 48);
    Key.Free();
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
  AssertEquals('valid cases', 95, Valid);
  AssertEquals('invalid cases', 46, Invalid);
end;

procedure TSha384SigTests.TestWycheproof_EcdsaP384Sha384;
var
  I, Valid, Invalid: Int;
  C: TWycheproofCase;
  Key: TEcdsaPublicKey;
  Ok: Boolean;
begin
  Valid := 0;
  Invalid := 0;
  for I := 0 to High(ECDSA_P384_SHA384_CASES) do
  begin
    C := ParseWycheproofCase(ECDSA_P384_SHA384_CASES[I]);
    Key := TEcdsaPublicKey.Create(EcCurveP384(), UnHex(ECDSA_P384_SHA384_KEYS[C.Group]));
    Ok := Key.Verify(C.Msg, C.Sig, TSha384Digest);
    Key.Free();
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
  AssertEquals('valid cases', 194, Valid);
  AssertEquals('invalid cases', 310, Invalid);
end;

procedure TSha384SigTests.TestOpenSsl_SignVerify;
var
  Rand: TTestBytes;
  OKey: Pointer;
  N, E, Pub, Msg, Sig: string;
  Rsa: TRsaPublicKey;
  Ec: TEcdsaPublicKey;
  K: Int;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(384);
  OKey := OsslGenerateKey('RSA', '2048');
  try
    OsslRsaPublicKey(OKey, N, E);
    Rsa := TRsaPublicKey.Create(N, E);
    for K := 0 to 3 do
    begin
      Msg := Rand.Bytes(Rand.Below(200));
      Sig := OsslSign(OKey, 'SHA384', Msg, True, -1);
      AssertTrue('PSS SHA-384', Rsa.VerifyPss(Msg, Sig, TSha384Digest));
      AssertFalse('PSS flipped', Rsa.VerifyPss(Msg, FlipBit(Sig, Rand.Below(2048)),
        TSha384Digest));
      AssertFalse('PSS as SHA-512', Rsa.VerifyPss(Msg, Sig, TSha512Digest));
      Sig := OsslSign(OKey, 'SHA384', Msg, False, 0);
      AssertTrue('PKCS1 SHA-384', Rsa.VerifyPkcs1(Msg, Sig, TSha384Digest));
      AssertFalse('PKCS1 flipped message', Rsa.VerifyPkcs1(Msg + 'x', Sig, TSha384Digest));
      AssertFalse('PKCS1 as SHA-512', Rsa.VerifyPkcs1(Msg, Sig, TSha512Digest));
    end;
    Rsa.Free();
  finally
    OsslFreeKey(OKey);
  end;
  OKey := OsslGenerateKey('EC', 'P-384');
  try
    Pub := OsslEcPublicKey(OKey);
    Ec := TEcdsaPublicKey.Create(EcCurveP384(), Pub);
    for K := 0 to 3 do
    begin
      Msg := Rand.Bytes(Rand.Below(200));
      Sig := OsslSign(OKey, 'SHA384', Msg, False, 0);
      AssertTrue('P-384 SHA-384', Ec.Verify(Msg, Sig, TSha384Digest));
      AssertFalse('P-384 flipped', Ec.Verify(Msg, FlipBit(Sig, Rand.Below(8 * Length(Sig))),
        TSha384Digest));
      AssertFalse('P-384 as SHA-512', Ec.Verify(Msg, Sig, TSha512Digest));
    end;
    Ec.Free();
  finally
    OsslFreeKey(OKey);
  end;
  OKey := OsslGenerateKey('EC', 'P-256');
  try
    Pub := OsslEcPublicKey(OKey);
    Ec := TEcdsaPublicKey.Create(EcCurveP256(), Pub);
    Msg := Rand.Bytes(64);
    Sig := OsslSign(OKey, 'SHA384', Msg, False, 0);
    AssertTrue('P-256 SHA-384', Ec.Verify(Msg, Sig, TSha384Digest));
    Ec.Free();
  finally
    OsslFreeKey(OKey);
  end;
  Rand.Free();
end;

initialization
  RegisterTest(TSha384SigTests);
end.
