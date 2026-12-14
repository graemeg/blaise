{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Ecdsa, ECDSA verification over P-256 and P-384: every
  Wycheproof case of ecdsa_secp256r1_sha256_test (DER),
  ecdsa_secp256r1_sha256_p1363_test (raw r || s) and
  ecdsa_secp384r1_sha512_test, public-key validation, and signatures
  OpenSSL makes on random messages with flipped-bit negatives.  The
  P-384 / SHA-384 vectors are in Sha384Sig.Tests.  Self-registers via the
  initialization section. }

unit Ecdsa.Tests;

interface

uses
  blaise.testing, SysUtils, Security.Crypto, Security.BigInt, Security.Ecdsa,
  CipherTest.Support, SigTest.Support, OpenSSL.Reference, Wycheproof.Ecdsa;

type
  TEcdsaTests = class(TTestCase)
  private
    procedure NeedOpenSsl;
    procedure CheckOpenSsl(ACurve: TEcCurve; const AGroup, ADigest: string;
      AHash: THashDigestClass; ARand: TTestBytes);
  published
    { Wycheproof ecdsa_secp256r1_sha256_test.json, all 484 cases: BER and
      malformed DER, r or s zero, n or above, negative, the point at
      infinity as the result, special hashes and keys. }
    procedure TestWycheproof_P256Sha256;
    { Wycheproof ecdsa_secp256r1_sha256_p1363_test.json, all 262 cases,
      through VerifyRaw. }
    procedure TestWycheproof_P256Sha256_P1363;
    { Wycheproof ecdsa_secp384r1_sha512_test.json, all 542 cases (P-384
      with a digest longer than n, truncated). }
    procedure TestWycheproof_P384Sha512;
    { The generators are accepted as keys; a point off the curve, a
      coordinate equal to p, a compressed point, the infinity encoding 00
      and wrong lengths raise ECryptoError. }
    procedure TestPublicKeyValidation;
    { Fresh OpenSSL keys sign random messages: P-256 with SHA-256 and
      SHA-512, P-384 with SHA-512 and SHA-256.  Each verifies as DER and as
      raw r || s; a flipped bit in the signature or message, the other
      curve's key and the other digest do not. }
    procedure TestOpenSsl_SignVerify;
  end;

implementation

const
  P256_GX = '6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296';
  P256_GY = '4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5';
  P256_P = 'ffffffff00000001000000000000000000000000ffffffffffffffffffffffff';
  P384_GX = 'aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a38'
    + '5502f25dbf55296c3a545e3872760ab7';
  P384_GY = '3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c0'
    + '0a60b1ce1d7e819d7a431d7c90ea0e5f';

procedure TEcdsaTests.NeedOpenSsl;
begin
  if not OsslPkeyAvailable() then
    Ignore('OpenSSL 3 libcrypto is not available');
end;

{ Runs every case of a Wycheproof suite; ARaw selects VerifyRaw. }
procedure RunSuite(T: TTestCase; ACurve: TEcCurve; const AKeys, ACases: array of string;
  AHash: THashDigestClass; ARaw: Boolean; AValid, AInvalid: Int);
var
  I, Valid, Invalid: Int;
  C: TWycheproofCase;
  Key: TEcdsaPublicKey;
  Ok: Boolean;
begin
  Valid := 0;
  Invalid := 0;
  for I := 0 to High(ACases) do
  begin
    C := ParseWycheproofCase(ACases[I]);
    Key := TEcdsaPublicKey.Create(ACurve, UnHex(AKeys[C.Group]));
    if ARaw then
      Ok := Key.VerifyRaw(C.Msg, C.Sig, AHash)
    else
      Ok := Key.Verify(C.Msg, C.Sig, AHash);
    Key.Free();
    if C.Outcome = 'v' then
    begin
      T.AssertTrue('tcId ' + IntToStr(C.TcId) + ' valid', Ok);
      Valid := Valid + 1;
    end
    else if C.Outcome = 'i' then
    begin
      T.AssertFalse('tcId ' + IntToStr(C.TcId) + ' invalid', Ok);
      Invalid := Invalid + 1;
    end;
  end;
  T.AssertEquals('valid cases', AValid, Valid);
  T.AssertEquals('invalid cases', AInvalid, Invalid);
end;

procedure TEcdsaTests.TestWycheproof_P256Sha256;
begin
  RunSuite(Self, EcCurveP256(), ECDSA_P256_SHA256_KEYS, ECDSA_P256_SHA256_CASES,
    TSha256Digest, False, 174, 310);
end;

procedure TEcdsaTests.TestWycheproof_P256Sha256_P1363;
begin
  RunSuite(Self, EcCurveP256(), ECDSA_P256_SHA256_P1363_KEYS, ECDSA_P256_SHA256_P1363_CASES,
    TSha256Digest, True, 173, 89);
end;

procedure TEcdsaTests.TestWycheproof_P384Sha512;
begin
  RunSuite(Self, EcCurveP384(), ECDSA_P384_SHA512_KEYS, ECDSA_P384_SHA512_CASES,
    TSha512Digest, False, 231, 311);
end;

function KeyRaises(ACurve: TEcCurve; const APointHex: string): Boolean;
var
  Key: TEcdsaPublicKey;
begin
  Result := False;
  try
    Key := TEcdsaPublicKey.Create(ACurve, UnHex(APointHex));
    Key.Free();
  except
    on E: ECryptoError do
      Result := True;
  end;
end;

procedure TEcdsaTests.TestPublicKeyValidation;
begin
  AssertFalse('P-256 G', KeyRaises(EcCurveP256(), '04' + P256_GX + P256_GY));
  AssertFalse('P-384 G', KeyRaises(EcCurveP384(), '04' + P384_GX + P384_GY));
  AssertTrue('P-256 G on P-384', KeyRaises(EcCurveP384(), '04' + P256_GX + P256_GY));
  AssertTrue('off the curve', KeyRaises(EcCurveP256(), '04' + P256_GX
    + Copy(P256_GY, 0, 63) + '6'));
  AssertTrue('x = p', KeyRaises(EcCurveP256(), '04' + P256_P + P256_GY));
  AssertTrue('compressed', KeyRaises(EcCurveP256(), '03' + P256_GX));
  AssertTrue('hybrid 06', KeyRaises(EcCurveP256(), '06' + P256_GX + P256_GY));
  AssertTrue('infinity', KeyRaises(EcCurveP256(), '00'));
  AssertTrue('empty', KeyRaises(EcCurveP256(), ''));
  AssertTrue('short', KeyRaises(EcCurveP256(), '04' + P256_GX + Copy(P256_GY, 0, 62)));
  AssertEquals('P-256 sizes', 32, EcCurveP256().FieldBytes());
  AssertEquals('P-384 sizes', 48, EcCurveP384().OrderBytes());
  AssertEquals('P-256 name', 'P-256', EcCurveP256().Name);
end;

{ The DER signature ASig as raw r || s of AWidth bytes each. }
function DerToRaw(const ASig: string; AWidth: Int): string;
var
  R, S: string;

  function Pad(const V: string): string;
  begin
    Result := V;
    while Length(Result) < AWidth do
      Result := UnHex('00') + Result;
  end;

begin
  if not DerDecodeIntegerPair(ASig, R, S) then
    raise Exception.Create('OpenSSL signature is not DER');
  Result := Pad(R) + Pad(S);
end;

procedure TEcdsaTests.CheckOpenSsl(ACurve: TEcCurve; const AGroup, ADigest: string;
  AHash: THashDigestClass; ARand: TTestBytes);
var
  OKey, OOther: Pointer;
  Pub, Other, Msg, Sig, Raw, Tag: string;
  Key, OtherKey: TEcdsaPublicKey;
  K: Int;
  WrongHash: THashDigestClass;
begin
  if AHash = TSha256Digest then
    WrongHash := TSha512Digest
  else
    WrongHash := TSha256Digest;
  OKey := OsslGenerateKey('EC', AGroup);
  OOther := OsslGenerateKey('EC', AGroup);
  try
    Pub := OsslEcPublicKey(OKey);
    Other := OsslEcPublicKey(OOther);
    Key := TEcdsaPublicKey.Create(ACurve, Pub);
    OtherKey := TEcdsaPublicKey.Create(ACurve, Other);
    for K := 0 to 5 do
    begin
      Tag := AGroup + ' ' + ADigest + ' #' + IntToStr(K);
      Msg := ARand.Bytes(ARand.Below(200));
      Sig := OsslSign(OKey, ADigest, Msg, False, 0);
      Raw := DerToRaw(Sig, ACurve.OrderBytes());
      AssertTrue(Tag + ' DER', Key.Verify(Msg, Sig, AHash));
      AssertTrue(Tag + ' raw', Key.VerifyRaw(Msg, Raw, AHash));
      AssertTrue(Tag + ' one-shot', EcdsaVerify(ACurve, Pub, Msg, Sig, AHash));
      AssertFalse(Tag + ' flipped raw', Key.VerifyRaw(Msg,
        FlipBit(Raw, ARand.Below(8 * Length(Raw))), AHash));
      AssertFalse(Tag + ' flipped DER', Key.Verify(Msg,
        FlipBit(Sig, ARand.Below(8 * Length(Sig))), AHash));
      AssertFalse(Tag + ' flipped message', Key.Verify(FlipBit(Msg + 'm',
        ARand.Below(8 * (Length(Msg) + 1))), Sig, AHash));
      AssertFalse(Tag + ' other key', OtherKey.Verify(Msg, Sig, AHash));
      AssertFalse(Tag + ' other digest', Key.Verify(Msg, Sig, WrongHash));
    end;
    Key.Free();
    OtherKey.Free();
  finally
    OsslFreeKey(OKey);
    OsslFreeKey(OOther);
  end;
end;

procedure TEcdsaTests.TestOpenSsl_SignVerify;
var
  Rand: TTestBytes;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(186);
  CheckOpenSsl(EcCurveP256(), 'P-256', 'SHA256', TSha256Digest, Rand);
  CheckOpenSsl(EcCurveP256(), 'P-256', 'SHA512', TSha512Digest, Rand);
  CheckOpenSsl(EcCurveP384(), 'P-384', 'SHA512', TSha512Digest, Rand);
  CheckOpenSsl(EcCurveP384(), 'P-384', 'SHA256', TSha256Digest, Rand);
  Rand.Free();
end;

initialization
  RegisterTest(TEcdsaTests);
end.
