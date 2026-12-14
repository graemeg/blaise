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
  CipherTest.Support, SigTest.Support, OpenSSL.Reference, Wycheproof.Rsa, StrUtils,
  Security.PrivateKey, Classes;

type
  TRsaTests = class(TTestCase)
  private
    procedure NeedOpenSsl;
    procedure CheckOpenSslKey(ABits: Int; ARand: TTestBytes);
    procedure CheckOpenSslSigning(ABits: Int; ARand: TTestBytes);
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
    { NIST CAVP FIPS 186-3 SigGenPSS_186-3.txt (resources/rsa): with the
      salt the file gives, SignPssWithSalt reproduces S byte for byte for
      SHA-256, SHA-384 and SHA-512 at 2048 and 3072 bits (the CRT result
      with blinding equals the non-CRT m^d mod n the file holds), and every
      signature verifies. }
    procedure TestSignPss_CavpVectors;
    { Fresh OpenSSL 2048- and 3072-bit keys: SignPss with a random salt of
      the digest's length verifies with VerifyPss and with OpenSSL's
      EVP_DigestVerify; the representative s^e mod n raised to OpenSSL's d
      gives s back (CRT against non-CRT); two signatures of one message
      differ, while one salt signed twice (fresh blinding each time) gives
      the same signature. }
    procedure TestSignPss_MatchesOpenSsl;
    { n mod p <> 0, n mod q <> 0, a corrupted dP or qInv (caught by the
      pairwise check and fault check), a modulus below AMinBits and a key
      used after Wipe all raise ECryptoError. }
    procedure TestPrivateKeyValidation;
    { The PKCS#8 fixture (resources/privatekey/rsa-pkcs8.pem) loaded by
      Security.PrivateKey signs, and the signature verifies under the
      key's public half. }
    procedure TestSignPss_PrivateKeyFixture;
  end;

implementation

const
  CAVP_SIGGENPSS = {$EMBEDSTR '../resources/rsa/siggenpss-186-3-subset.txt'};
  PEM_RSA_PKCS8 = {$EMBEDSTR '../resources/privatekey/rsa-pkcs8.pem'};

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

function HashByName(const AName: string): THashDigestClass;
begin
  if AName = 'SHA256' then
    Result := TSha256Digest
  else if AName = 'SHA384' then
    Result := TSha384Digest
  else if AName = 'SHA512' then
    Result := TSha512Digest
  else
    raise Exception.Create('unknown digest ' + AName);
end;

{ One CAVP key: [mod = ...] then n, e, d, p, q, dp, dq, qinv lines. }
type
  TCavpKey = record
    N, E, D, P, Q, DP, DQ, QInv: string;
  end;

function MakePrivateKey(const K: TCavpKey; AMinBits: Int = RSA_MIN_MODULUS_BITS): TRsaPrivateKey;
begin
  Result := TRsaPrivateKey.Create(K.N, K.E, K.P, K.Q, K.DP, K.DQ, K.QInv, AMinBits);
end;

{ Reads the CAVP subset: ACases receives one 'mod:alg:msg:salt:s' entry
  per case (hex), AKeys the keys in file order. }
procedure ReadCavp(var AKeys: array of TCavpKey; out AKeyCount: Int; ACases: TStringList);
var
  Lines: TStringList;
  I, Eq: Int;
  Line, Name, Value, Alg, Msg, Sig: string;
begin
  Lines := TStringList.Create();
  Lines.Text := CAVP_SIGGENPSS;
  AKeyCount := 0;
  for I := 0 to Lines.Count - 1 do
  begin
    Line := Trim(Lines[I]);
    if (Length(Line) = 0) or (Line[0] = '#') then
      Continue;
    if Line[0] = '[' then
    begin
      AKeyCount := AKeyCount + 1;
      Continue;
    end;
    Eq := Pos('=', Line);
    Name := Trim(Copy(Line, 0, Eq));
    Value := Trim(Copy(Line, Eq + 1, Length(Line) - Eq - 1));
    if Name = 'n' then
      AKeys[AKeyCount - 1].N := UnHex(Value)
    else if Name = 'e' then
      AKeys[AKeyCount - 1].E := UnHex(Value)
    else if Name = 'd' then
      AKeys[AKeyCount - 1].D := UnHex(Value)
    else if Name = 'p' then
      AKeys[AKeyCount - 1].P := UnHex(Value)
    else if Name = 'q' then
      AKeys[AKeyCount - 1].Q := UnHex(Value)
    else if Name = 'dp' then
      AKeys[AKeyCount - 1].DP := UnHex(Value)
    else if Name = 'dq' then
      AKeys[AKeyCount - 1].DQ := UnHex(Value)
    else if Name = 'qinv' then
      AKeys[AKeyCount - 1].QInv := UnHex(Value)
    else if Name = 'SHAAlg' then
      Alg := Value
    else if Name = 'Msg' then
      Msg := Value
    else if Name = 'S' then
      Sig := Value
    else if Name = 'SaltVal' then
      ACases.Add(IntToStr(AKeyCount - 1) + ':' + Alg + ':' + Msg + ':' + Value + ':' + Sig);
  end;
  Lines.Free();
end;

{ Field APart (0-based) of a colon-separated entry. }
function Field(const AEntry: string; APart: Int): string;
var
  Rest: string;
  I: Int;
begin
  Rest := AEntry;
  for I := 1 to APart do
    Rest := SplitColon(Rest, 1);
  if Pos(':', Rest) >= 0 then
    Result := SplitColon(Rest, 0)
  else
    Result := Rest;
end;

procedure TRsaTests.TestSignPss_CavpVectors;
var
  Keys: array[0..1] of TCavpKey;
  KeyCount, I, KeyIdx: Int;
  Cases: TStringList;
  Priv: array[0..1] of TRsaPrivateKey;
  Msg, Salt, Expected, Sig, Tag: string;
  Hash: THashDigestClass;
begin
  Cases := TStringList.Create();
  ReadCavp(Keys, KeyCount, Cases);
  AssertEquals('keys', 2, KeyCount);
  AssertEquals('cases', 12, Cases.Count);
  for I := 0 to KeyCount - 1 do
    Priv[I] := MakePrivateKey(Keys[I]);
  AssertEquals('2048 bits', 2048, Priv[0].ModulusBits());
  AssertEquals('3072 bits', 3072, Priv[1].ModulusBits());
  for I := 0 to Cases.Count - 1 do
  begin
    KeyIdx := StrToInt(Field(Cases[I], 0));
    Hash := HashByName(Field(Cases[I], 1));
    Msg := UnHex(Field(Cases[I], 2));
    Salt := UnHex(Field(Cases[I], 3));
    Expected := Field(Cases[I], 4);
    Tag := IntToStr(Priv[KeyIdx].ModulusBits()) + '-bit ' + Field(Cases[I], 1) + ' #' + IntToStr(I);
    Sig := Priv[KeyIdx].SignPssWithSalt(Msg, Salt, Hash);
    AssertEquals(Tag + ' signature', Expected, ToHex(Sig));
    AssertTrue(Tag + ' verifies', Priv[KeyIdx].PublicKey.VerifyPss(Msg, Sig, Hash,
      Length(Salt)));
  end;
  for I := 0 to KeyCount - 1 do
    Priv[I].Free();
  Cases.Free();
end;

procedure TRsaTests.CheckOpenSslSigning(ABits: Int; ARand: TTestBytes);
const
  Digests: array[0..2] of string = ('SHA256', 'SHA384', 'SHA512');
var
  OKey: Pointer;
  N, E, D, Msg, Sig, Sig2, Salt, Em, Tag: string;
  Priv: TRsaPrivateKey;
  K: Int;
  Hash: THashDigestClass;
begin
  OKey := OsslGenerateKey('RSA', IntToStr(ABits));
  try
    OsslRsaPublicKey(OKey, N, E);
    D := OsslBnParam(OKey, 'd');
    Priv := TRsaPrivateKey.Create(N, E, OsslBnParam(OKey, 'rsa-factor1'),
      OsslBnParam(OKey, 'rsa-factor2'), OsslBnParam(OKey, 'rsa-exponent1'),
      OsslBnParam(OKey, 'rsa-exponent2'), OsslBnParam(OKey, 'rsa-coefficient1'));
    AssertEquals('bits', ABits, Priv.ModulusBits());
    AssertEquals('byte length', ABits div 8, Priv.ByteLength());
    for K := 0 to 2 do
    begin
      Hash := HashByName(Digests[K]);
      Msg := ARand.Bytes(ARand.Below(300));
      Tag := IntToStr(ABits) + '-bit ' + Digests[K];
      Sig := Priv.SignPss(Msg, Hash);
      AssertEquals(Tag + ' length', ABits div 8, Length(Sig));
      AssertTrue(Tag + ' VerifyPss', Priv.PublicKey.VerifyPss(Msg, Sig, Hash));
      AssertTrue(Tag + ' OpenSSL verifies', OsslVerify(OKey, Digests[K], Msg, Sig, True, -1));
      AssertFalse(Tag + ' OpenSSL rejects other message',
        OsslVerify(OKey, Digests[K], Msg + 'x', Sig, True, -1));
      { non-CRT: (s^e)^d = s }
      Em := OsslModExp(Sig, E, N);
      AssertEquals(Tag + ' CRT = non-CRT', ToHex(StripLeadingZeros(Sig)),
        ToHex(StripLeadingZeros(OsslModExp(Em, D, N))));
      Sig2 := Priv.SignPss(Msg, Hash);
      AssertTrue(Tag + ' random salt', Sig <> Sig2);
      AssertTrue(Tag + ' second verifies', Priv.PublicKey.VerifyPss(Msg, Sig2, Hash));
      Salt := ARand.Bytes(Length(OsslDigest(Digests[K], '')));
      Sig := Priv.SignPssWithSalt(Msg, Salt, Hash);
      Sig2 := Priv.SignPssWithSalt(Msg, Salt, Hash);
      AssertEquals(Tag + ' blinding does not change the signature', ToHex(Sig), ToHex(Sig2));
    end;
    Priv.Free();
  finally
    OsslFreeKey(OKey);
  end;
end;

procedure TRsaTests.TestSignPss_MatchesOpenSsl;
var
  Rand: TTestBytes;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(8446);
  CheckOpenSslSigning(2048, Rand);
  CheckOpenSslSigning(3072, Rand);
  Rand.Free();
end;

{ True when MakePrivateKey(AKey, AMinBits) raises ECryptoError. }
function PrivateRaises(const AKey: TCavpKey; AMinBits: Int = RSA_MIN_MODULUS_BITS): Boolean;
var
  Priv: TRsaPrivateKey;
begin
  Result := False;
  try
    Priv := MakePrivateKey(AKey, AMinBits);
    Priv.Free();
  except
    on E: ECryptoError do
      Result := True;
  end;
end;

{ S with its last byte xor AMask. }
function XorLast(const S: string; AMask: Int): string;
begin
  Result := Copy(S, 0, Length(S));
  Result[Length(Result) - 1] := Byte(Byte(Result[Length(Result) - 1]) xor AMask);
end;

procedure TRsaTests.TestPrivateKeyValidation;
var
  Keys: array[0..1] of TCavpKey;
  KeyCount: Int;
  Cases: TStringList;
  Bad: TCavpKey;
  Priv: TRsaPrivateKey;
  Raised: Boolean;
begin
  Cases := TStringList.Create();
  ReadCavp(Keys, KeyCount, Cases);
  Cases.Free();
  AssertFalse('the good key', PrivateRaises(Keys[0]));
  Bad := Keys[0];
  Bad.P := XorLast(Keys[0].P, 2);
  AssertTrue('n mod p <> 0', PrivateRaises(Bad));
  Bad := Keys[0];
  Bad.Q := XorLast(Keys[0].Q, 2);
  AssertTrue('n mod q <> 0', PrivateRaises(Bad));
  Bad := Keys[0];
  Bad.DP := XorLast(Keys[0].DP, 4);
  AssertTrue('corrupted dP', PrivateRaises(Bad));
  Bad := Keys[0];
  Bad.DQ := XorLast(Keys[0].DQ, 4);
  AssertTrue('corrupted dQ', PrivateRaises(Bad));
  Bad := Keys[0];
  Bad.QInv := XorLast(Keys[0].QInv, 1);
  AssertTrue('corrupted qInv', PrivateRaises(Bad));
  Bad := Keys[0];
  Bad.P := Keys[0].Q;
  Bad.Q := Keys[0].P;
  AssertTrue('p and q swapped (qInv belongs to the other order)', PrivateRaises(Bad));
  AssertTrue('below AMinBits', PrivateRaises(Keys[0], 3072));
  AssertFalse('3072 at 3072', PrivateRaises(Keys[1], 3072));
  Priv := MakePrivateKey(Keys[0]);
  Priv.Wipe();
  Raised := False;
  try
    Priv.SignPss('message', TSha256Digest);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('sign after Wipe', Raised);
  Priv.Free();
end;

procedure TRsaTests.TestSignPss_PrivateKeyFixture;
var
  Info: TPrivateKeyInfo;
  Priv: TRsaPrivateKey;
  Sig: string;
begin
  Info := ParsePrivateKeyPem(PEM_RSA_PKCS8);
  Priv := TRsaPrivateKey.Create(Info.RsaModulus, Info.RsaPublicExponent, Info.RsaPrime1,
    Info.RsaPrime2, Info.RsaExponent1, Info.RsaExponent2, Info.RsaCoefficient);
  Info.Free();
  Sig := Priv.SignPss('TLS 1.3, server CertificateVerify', TSha256Digest);
  AssertTrue('verifies', Priv.PublicKey.VerifyPss('TLS 1.3, server CertificateVerify', Sig,
    TSha256Digest));
  AssertFalse('other message', Priv.PublicKey.VerifyPss('TLS 1.3, client CertificateVerify', Sig,
    TSha256Digest));
  Priv.Free();
end;

initialization
  RegisterTest(TRsaTests);
end.
