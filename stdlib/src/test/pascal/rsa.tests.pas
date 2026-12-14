{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Rsa, RSASSA-PSS and RSASSA-PKCS1-v1_5 verification
  (RFC 8017): every Wycheproof case of rsa_signature_2048_sha256_test and
  rsa_pss_2048_sha256_mgf1_32_test, signatures OpenSSL makes on random
  messages with flipped-bit negatives, and key validation.  The SHA-384
  vectors are in Sha384Sig.Tests.  Self-registers via the initialization
  section. }

unit Rsa.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Crypto, Security.BigInt, Security.Rsa,
  CipherTest.Support, SigTest.Support, OpenSSL.Reference, Wycheproof.Rsa, StrUtils;

type
  TRsaTests = class(TTestCase)
  private
    procedure NeedOpenSsl;
    procedure CheckOpenSslKey(ABits: Int; ARand: TTestBytes);
  published
    { Wycheproof rsa_signature_2048_sha256_test.json, all 259 cases:
      valid signatures verify, and every invalid one (BER and missing-NULL
      DigestInfo, wrong hash, short or modified padding, signatures equal
      to or above the modulus, wrong length) is rejected. }
    procedure TestWycheproof_Pkcs1Sha256;
    { Wycheproof rsa_pss_2048_sha256_mgf1_32_test.json, all 108 cases, with
      the 32-byte salt the file states. }
    procedure TestWycheproof_PssSha256;
    { The valid PSS cases verify with RSA_PSS_SALT_ANY too, and fail with a
      wrong fixed salt length. }
    procedure TestPss_SaltLengthModes;
    { OpenSSL signs random messages with fresh 2048-, 3072- and 4096-bit
      keys: PSS (salt = digest length, and salts of 0 and 20 bytes checked
      with RSA_PSS_SALT_ANY) and PKCS#1 v1.5, with SHA-256 and SHA-512.
      Each verifies; a flipped bit in the signature or the message, the
      other scheme and the other digest do not. }
    procedure TestOpenSsl_SignVerify;
    { A modulus below 2048 bits raises unless AMinBits allows it; an even,
      too small or too large exponent raises; FromDer reads an
      RSAPublicKey and rejects anything else; a SHA-1 PKCS#1 check raises. }
    procedure TestKeyValidation;
    { A signature one byte short or long, or empty, is rejected. }
    procedure TestWrongSignatureLength_Rejected;
  end;

implementation

procedure TRsaTests.NeedOpenSsl;
begin
  if not OsslPkeyAvailable() then
    Ignore('OpenSSL 3 libcrypto is not available');
end;

function KeyFromHex(const AKeyHex: string): TRsaPublicKey;
begin
  Result := TRsaPublicKey.Create(UnHex(SplitColon(AKeyHex, 0)),
    UnHex(SplitColon(AKeyHex, 1)));
end;

procedure TRsaTests.TestWycheproof_Pkcs1Sha256;
var
  I, Valid, Invalid: Int;
  C: TWycheproofCase;
  Key: TRsaPublicKey;
  Ok: Boolean;
begin
  Valid := 0;
  Invalid := 0;
  for I := 0 to High(RSA_PKCS1_SHA256_CASES) do
  begin
    C := ParseWycheproofCase(RSA_PKCS1_SHA256_CASES[I]);
    Key := KeyFromHex(RSA_PKCS1_SHA256_KEYS[C.Group]);
    Ok := Key.VerifyPkcs1(C.Msg, C.Sig, TSha256Digest);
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
  AssertEquals('valid cases', 9, Valid);
  AssertEquals('invalid cases', 249, Invalid);
end;

procedure TRsaTests.TestWycheproof_PssSha256;
var
  I, Valid, Invalid: Int;
  C: TWycheproofCase;
  Key: TRsaPublicKey;
  Ok: Boolean;
begin
  Valid := 0;
  Invalid := 0;
  for I := 0 to High(RSA_PSS_SHA256_CASES) do
  begin
    C := ParseWycheproofCase(RSA_PSS_SHA256_CASES[I]);
    Key := KeyFromHex(RSA_PSS_SHA256_KEYS[C.Group]);
    Ok := Key.VerifyPss(C.Msg, C.Sig, TSha256Digest, 32);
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
  AssertEquals('valid cases', 63, Valid);
  AssertEquals('invalid cases', 45, Invalid);
end;

procedure TRsaTests.TestPss_SaltLengthModes;
var
  I: Int;
  C: TWycheproofCase;
  Key: TRsaPublicKey;
begin
  for I := 0 to High(RSA_PSS_SHA256_CASES) do
  begin
    C := ParseWycheproofCase(RSA_PSS_SHA256_CASES[I]);
    if C.Outcome <> 'v' then
      Continue;
    Key := KeyFromHex(RSA_PSS_SHA256_KEYS[C.Group]);
    AssertTrue('tcId ' + IntToStr(C.TcId) + ' digest-length salt',
      Key.VerifyPss(C.Msg, C.Sig, TSha256Digest));
    AssertTrue('tcId ' + IntToStr(C.TcId) + ' any salt',
      Key.VerifyPss(C.Msg, C.Sig, TSha256Digest, RSA_PSS_SALT_ANY));
    AssertFalse('tcId ' + IntToStr(C.TcId) + ' 20-byte salt',
      Key.VerifyPss(C.Msg, C.Sig, TSha256Digest, 20));
    Key.Free();
  end;
end;

procedure TRsaTests.CheckOpenSslKey(ABits: Int; ARand: TTestBytes);
var
  OKey: Pointer;
  N, E, Msg, Sig, Tag: string;
  Key: TRsaPublicKey;
  K: Int;
begin
  OKey := OsslGenerateKey('RSA', IntToStr(ABits));
  try
    OsslRsaPublicKey(OKey, N, E);
    Key := TRsaPublicKey.Create(N, E);
    AssertEquals('bits', ABits, Key.ModulusBits());
    for K := 0 to 3 do
    begin
      Msg := ARand.Bytes(ARand.Below(300));
      Tag := IntToStr(ABits) + '-bit #' + IntToStr(K);
      { PSS, salt = digest length }
      Sig := OsslSign(OKey, 'SHA256', Msg, True, -1);
      AssertTrue(Tag + ' PSS SHA-256', Key.VerifyPss(Msg, Sig, TSha256Digest));
      AssertFalse(Tag + ' PSS flipped sig', Key.VerifyPss(Msg,
        FlipBit(Sig, ARand.Below(8 * Length(Sig))), TSha256Digest));
      AssertFalse(Tag + ' PSS flipped msg', Key.VerifyPss(FlipBit(Msg + 'x',
        ARand.Below(8 * (Length(Msg) + 1))), Sig, TSha256Digest));
      AssertFalse(Tag + ' PSS as PKCS1', Key.VerifyPkcs1(Msg, Sig, TSha256Digest));
      AssertFalse(Tag + ' PSS wrong digest', Key.VerifyPss(Msg, Sig, TSha512Digest));
      Sig := OsslSign(OKey, 'SHA512', Msg, True, -1);
      AssertTrue(Tag + ' PSS SHA-512', Key.VerifyPss(Msg, Sig, TSha512Digest));
      { other salt lengths }
      Sig := OsslSign(OKey, 'SHA256', Msg, True, 0);
      AssertTrue(Tag + ' PSS empty salt', Key.VerifyPss(Msg, Sig, TSha256Digest,
        RSA_PSS_SALT_ANY));
      AssertTrue(Tag + ' PSS empty salt fixed', Key.VerifyPss(Msg, Sig, TSha256Digest, 0));
      Sig := OsslSign(OKey, 'SHA256', Msg, True, 20);
      AssertTrue(Tag + ' PSS 20-byte salt', Key.VerifyPss(Msg, Sig, TSha256Digest,
        RSA_PSS_SALT_ANY));
      AssertFalse(Tag + ' PSS 20-byte salt as 32', Key.VerifyPss(Msg, Sig, TSha256Digest));
      { PKCS#1 v1.5 }
      Sig := OsslSign(OKey, 'SHA256', Msg, False, 0);
      AssertTrue(Tag + ' PKCS1 SHA-256', Key.VerifyPkcs1(Msg, Sig, TSha256Digest));
      AssertFalse(Tag + ' PKCS1 flipped sig', Key.VerifyPkcs1(Msg,
        FlipBit(Sig, ARand.Below(8 * Length(Sig))), TSha256Digest));
      AssertFalse(Tag + ' PKCS1 flipped msg', Key.VerifyPkcs1(FlipBit(Msg + 'x',
        ARand.Below(8 * (Length(Msg) + 1))), Sig, TSha256Digest));
      AssertFalse(Tag + ' PKCS1 as PSS', Key.VerifyPss(Msg, Sig, TSha256Digest));
      AssertFalse(Tag + ' PKCS1 wrong digest', Key.VerifyPkcs1(Msg, Sig, TSha512Digest));
      Sig := OsslSign(OKey, 'SHA512', Msg, False, 0);
      AssertTrue(Tag + ' PKCS1 SHA-512', Key.VerifyPkcs1(Msg, Sig, TSha512Digest));
      AssertTrue(Tag + ' PKCS1 one-shot', RsaPkcs1Verify(N, E, Msg, Sig, TSha512Digest));
    end;
    Key.Free();
  finally
    OsslFreeKey(OKey);
  end;
end;

procedure TRsaTests.TestOpenSsl_SignVerify;
var
  Rand: TTestBytes;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(8017);
  CheckOpenSslKey(2048, Rand);
  CheckOpenSslKey(3072, Rand);
  CheckOpenSslKey(4096, Rand);
  Rand.Free();
end;

{ True when creating a key from AModHex / AExpHex raises ECryptoError. }
function CreateRaises(const AModHex, AExpHex: string; AMinBits: Int): Boolean;
var
  Key: TRsaPublicKey;
begin
  Result := False;
  try
    Key := TRsaPublicKey.Create(UnHex(AModHex), UnHex(AExpHex), AMinBits);
    Key.Free();
  except
    on E: ECryptoError do
      Result := True;
  end;
end;

{ DER length octets for ALen. }
function DerLen(ALen: Int): string;
begin
  if ALen < 128 then
    Result := UnHex(IntToHex(ALen, 2))
  else if ALen < 256 then
    Result := UnHex('81' + IntToHex(ALen, 2))
  else
    Result := UnHex('82' + IntToHex(ALen, 4));
end;

procedure TRsaTests.TestKeyValidation;
var
  N1024, N2048, E: string;
  Key: TRsaPublicKey;
  Der, Body: string;
  Raised: Boolean;
begin
  N2048 := SplitColon(RSA_PKCS1_SHA256_KEYS[0], 0);
  E := SplitColon(RSA_PKCS1_SHA256_KEYS[0], 1);
  { an odd 1024-bit number: Create does not test primality }
  N1024 := 'c' + Copy(N2048, 3, 254) + '1';
  AssertFalse('2048 accepted', CreateRaises(N2048, E, RSA_MIN_MODULUS_BITS));
  AssertTrue('1024 refused', CreateRaises(N1024, E, RSA_MIN_MODULUS_BITS));
  AssertFalse('1024 allowed explicitly', CreateRaises(N1024, E, 1024));
  AssertTrue('even modulus', CreateRaises(Copy(N2048, 0, 513) + '0', E, 2048));
  AssertTrue('even exponent', CreateRaises(N2048, '010000', 2048));
  AssertTrue('exponent 1', CreateRaises(N2048, '01', 2048));
  AssertTrue('exponent 0', CreateRaises(N2048, '', 2048));
  AssertTrue('exponent = modulus', CreateRaises(N2048, N2048, 2048));
  AssertFalse('exponent 3', CreateRaises(N2048, '03', 2048));

  (* RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER } *)
  Body := UnHex('02') + DerLen(Length(UnHex(N2048))) + UnHex(N2048) + UnHex('0203') + UnHex(E);
  Der := UnHex('30') + DerLen(Length(Body)) + Body;
  Key := TRsaPublicKey.FromDer(Der);
  AssertEquals('DER modulus', Copy(N2048, 2, 512), ToHex(Key.Modulus));
  AssertEquals('DER exponent', '010001', ToHex(Key.Exponent));
  AssertEquals('DER bits', 2048, Key.ModulusBits());
  Raised := False;
  try
    Key.VerifyPkcs1('x', UnHex(DupeString('00', 256)), TSha1Digest);
  except
    on Ex: ECryptoError do
      Raised := True;
  end;
  AssertTrue('SHA-1 PKCS1 raises', Raised);
  Key.Free();
  Raised := False;
  try
    TRsaPublicKey.FromDer(Der + UnHex('00'));
  except
    on Ex: ECryptoError do
      Raised := True;
  end;
  AssertTrue('trailing byte', Raised);
end;

procedure TRsaTests.TestWrongSignatureLength_Rejected;
var
  I: Int;
  C: TWycheproofCase;
  Key: TRsaPublicKey;
begin
  for I := 0 to High(RSA_PKCS1_SHA256_CASES) do
  begin
    C := ParseWycheproofCase(RSA_PKCS1_SHA256_CASES[I]);
    if (C.Outcome = 'v') and (C.Group = 0) then
      Break;
  end;
  Key := KeyFromHex(RSA_PKCS1_SHA256_KEYS[C.Group]);
  AssertTrue('the valid case', Key.VerifyPkcs1(C.Msg, C.Sig, TSha256Digest));
  AssertFalse('short', Key.VerifyPkcs1(C.Msg, Copy(C.Sig, 1, 255), TSha256Digest));
  AssertFalse('long', Key.VerifyPkcs1(C.Msg, UnHex('00') + C.Sig, TSha256Digest));
  AssertFalse('empty', Key.VerifyPkcs1(C.Msg, '', TSha256Digest));
  AssertFalse('PSS empty', Key.VerifyPss(C.Msg, '', TSha256Digest));
  Key.Free();
end;

initialization
  RegisterTest(TRsaTests);
end.
