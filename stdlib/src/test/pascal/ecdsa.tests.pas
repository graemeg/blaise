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
  CipherTest.Support, SigTest.Support, OpenSSL.Reference, Wycheproof.Ecdsa, Security.X509,
  Security.PrivateKey, Generics.Collections, StrUtils;

type
  TEcdsaTests = class(TTestCase)
  private
    procedure NeedOpenSsl;
    procedure CheckOpenSsl(ACurve: TEcCurve; const AGroup, ADigest: string;
      AHash: THashDigestClass; ARand: TTestBytes);
    procedure CheckRfc6979(ACurve: TEcCurve; const AX, APoint, ACases: string);
    procedure CheckOpenSslSigning(ACurve: TEcCurve; const AGroup, ADigest: string;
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
    { RFC 6979 A.2.5 (P-256) and A.2.6 (P-384), messages "sample" and
      "test" with SHA-256, SHA-384 and SHA-512: the derived public point,
      and with no additional data r and s exactly (so k is RFC 6979's);
      each signature verifies. }
    procedure TestSign_Rfc6979Vectors;
    { Hedged signing: one message signed twice gives two signatures, both
      valid; fresh OpenSSL P-256 and P-384 keys sign here and OpenSSL's
      EVP_DigestVerify accepts the signatures. }
    procedure TestSign_HedgedMatchesOpenSsl;
    { d = 0, d = n and a scalar wider than n raise; a public point that is
      not [d]G raises; the PKCS#8 and SEC1 fixtures' public points equal
      [d]G; signing after Wipe raises. }
    procedure TestPrivateKeyValidation;
  end;

implementation

const
  { RFC 6979 appendix A.2.5 and A.2.6: the private key x, the public point
    (Ux, Uy) and, per digest and message, k, r and s. }
  RFC6979_P256_X = 'c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721';
  RFC6979_P256_POINT = '04' +
    '60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6' +
    '7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299';
  { digest:message:k:r:s cases, separated by ';' }
  RFC6979_P256_CASES =
    'SHA256:sample:a6e3c57dd01abe90086538398355dd4c3b17aa873382b0f24d6129493d8aad60:' +
    'efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716:' +
    'f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8' + ';' +
    'SHA384:sample:09f634b188cefd98e7ec88b1aa9852d734d0bc272f7d2a47decc6ebeb375aad4:' +
    '0eafea039b20e9b42309fb1d89e213057cbf973dc0cfc8f129edddc800ef7719:' +
    '4861f0491e6998b9455193e34e7b0d284ddd7149a74b95b9261f13abde940954' + ';' +
    'SHA512:sample:5fa81c63109badb88c1f367b47da606da28cad69aa22c4fe6ad7df73a7173aa5:' +
    '8496a60b5e9b47c825488827e0495b0e3fa109ec4568fd3f8d1097678eb97f00:' +
    '2362ab1adbe2b8adf9cb9edab740ea6049c028114f2460f96554f61fae3302fe' + ';' +
    'SHA256:test:d16b6ae827f17175e040871a1c7ec3500192c4c92677336ec2537acaee0008e0:' +
    'f1abb023518351cd71d881567b1ea663ed3efcf6c5132b354f28d3b0b7d38367:' +
    '019f4113742a2b14bd25926b49c649155f267e60d3814b4c0cc84250e46f0083' + ';' +
    'SHA384:test:16aeffa357260b04b1dd199693960740066c1a8f3e8edd79070aa914d361b3b8:' +
    '83910e8b48bb0c74244ebdf7f07a1c5413d61472bd941ef3920e623fbccebeb6:' +
    '8ddbec54cf8cd5874883841d712142a56a8d0f218f5003cb0296b6b509619f2c' + ';' +
    'SHA512:test:6915d11632aca3c40d5d51c08daf9c555933819548784480e93499000d9f0b7f:' +
    '461d93f31b6540894788fd206c07cfa0cc35f46fa3c91816fff1040ad1581a04:' +
    '39af9f15de0db8d97e72719c74820d304ce5226e32dedae67519e840d1194e55';
  RFC6979_P384_X = '6b9d3dad2e1b8c1c05b19875b6659f4de23c3b667bf297ba9aa47740787137d896d5724e4c70a825f872c9ea60d2edf5';
  RFC6979_P384_POINT = '04' +
    'ec3a4e415b4e19a4568618029f427fa5da9a8bc4ae92e02e06aae5286b300c64def8f0ea9055866064a254515480bc13' +
    '8015d9b72d7d57244ea8ef9ac0c621896708a59367f9dfb9f54ca84b3f1c9db1288b231c3ae0d4fe7344fd2533264720';
  { digest:message:k:r:s cases, separated by ';' }
  RFC6979_P384_CASES =
    'SHA256:sample:180ae9f9aec5438a44bc159a1fcb277c7be54fa20e7cf404b490650a8acc414e375572342863c899f9f2edf9747a9b60:' +
    '21b13d1e013c7fa1392d03c5f99af8b30c570c6f98d4ea8e354b63a21d3daa33bde1e888e63355d92fa2b3c36d8fb2cd:' +
    'f3aa443fb107745bf4bd77cb3891674632068a10ca67e3d45db2266fa7d1feebefdc63eccd1ac42ec0cb8668a4fa0ab0' + ';' +
    'SHA384:sample:94ed910d1a099dad3254e9242ae85abde4ba15168eaf0ca87a555fd56d10fbca2907e3e83ba95368623b8c4686915cf9:' +
    '94edbb92a5ecb8aad4736e56c691916b3f88140666ce9fa73d64c4ea95ad133c81a648152e44acf96e36dd1e80fabe46:' +
    '99ef4aeb15f178cea1fe40db2603138f130e740a19624526203b6351d0a3a94fa329c145786e679e7b82c71a38628ac8' + ';' +
    'SHA512:sample:92fc3c7183a883e24216d1141f1a8976c5b0dd797dfa597e3d7b32198bd35331a4e966532593a52980d0e3aaa5e10ec3:' +
    'ed0959d5880ab2d869ae7f6c2915c6d60f96507f9cb3e047c0046861da4a799cfe30f35cc900056d7c99cd7882433709:' +
    '512c8cceee3890a84058ce1e22dbc2198f42323ce8aca9135329f03c068e5112dc7cc3ef3446defceb01a45c2667fdd5' + ';' +
    'SHA256:test:0cfac37587532347dc3389fdc98286bba8c73807285b184c83e62e26c401c0faa48dd070ba79921a3457abff2d630ad7:' +
    '6d6defac9ab64dabafe36c6bf510352a4cc27001263638e5b16d9bb51d451559f918eedaf2293be5b475cc8f0188636b:' +
    '2d46f3becbcc523d5f1a1256bf0c9b024d879ba9e838144c8ba6baeb4b53b47d51ab373f9845c0514eefb14024787265' + ';' +
    'SHA384:test:015ee46a5bf88773ed9123a5ab0807962d193719503c527b031b4c2d225092ada71f4a459bc0da98adb95837db8312ea:' +
    '8203b63d3c853e8d77227fb377bcf7b7b772e97892a80f36ab775d509d7a5feb0542a7f0812998da8f1dd3ca3cf023db:' +
    'ddd0760448d42d8a43af45af836fce4de8be06b485e9b61b827c2f13173923e06a739f040649a667bf3b828246baa5a5' + ';' +
    'SHA512:test:3780c4f67cb15518b6acae34c9f83568d2e12e47deab6c50a4e4ee5319d1e8ce0e2cc8a136036dc4b9c00e6888f66b6c:' +
    'a0d5d090c9980faf3c2ce57b7ae951d31977dd11c775d314af55f76c676447d06fb6495cd21b4b6e340fc236584fb277:' +
    '976984e59b4c77b0e8e4460dca3d9f20e07b9bb1f63beefaf576f6b2e8b224634a2092cd3792e0159ad9cee37659c736';

  PEM_P256_PKCS8 = {$EMBEDSTR '../resources/privatekey/p256-pkcs8.pem'};
  PEM_P256_SEC1 = {$EMBEDSTR '../resources/privatekey/p256-sec1.pem'};
  PEM_P384_PKCS8 = {$EMBEDSTR '../resources/privatekey/p384-pkcs8.pem'};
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

function HashNamed(const AName: string): THashDigestClass;
begin
  if AName = 'SHA256' then
    Result := TSha256Digest
  else if AName = 'SHA384' then
    Result := TSha384Digest
  else
    Result := TSha512Digest;
end;

function DigestOf(AHash: THashDigestClass; const AData: string): string;
var
  D: THashDigest;
begin
  D := AHash.Create();
  D.Update(AData);
  Result := D.Finish();
  D.Free();
end;

{ The colon-separated field APart of AEntry. }
function FieldOf(const AEntry: string; APart: Int): string;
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

procedure TEcdsaTests.CheckRfc6979(ACurve: TEcCurve; const AX, APoint, ACases: string);
var
  Key: TEcdsaPrivateKey;
  Pub: TEcdsaPublicKey;
  I: Int;
  Hash: THashDigestClass;
  Msg, Sig, R, S, Tag: string;
  Cases: TList<string>;
  Rest: string;
begin
  Cases := TList<string>.Create();
  Rest := ACases;
  while Pos(';', Rest) >= 0 do
  begin
    Cases.Add(Copy(Rest, 0, Pos(';', Rest)));
    Rest := Copy(Rest, Pos(';', Rest) + 1, Length(Rest) - Pos(';', Rest) - 1);
  end;
  Cases.Add(Rest);
  AssertEquals(ACurve.Name + ' cases', 6, Cases.Count);
  Key := TEcdsaPrivateKey.Create(ACurve, UnHex(AX));
  AssertEquals(ACurve.Name + ' public point', APoint, ToHex(Key.PublicPoint));
  Pub := TEcdsaPublicKey.Create(ACurve, Key.PublicPoint);
  for I := 0 to Cases.Count - 1 do
  begin
    Hash := HashNamed(FieldOf(Cases[I], 0));
    Msg := FieldOf(Cases[I], 1);
    Tag := ACurve.Name + ' ' + FieldOf(Cases[I], 0) + ' "' + Msg + '"';
    Sig := Key.SignDigestWithExtra(DigestOf(Hash, Msg), Hash, '');
    AssertTrue(Tag + ' DER', DerDecodeIntegerPair(Sig, R, S));
    AssertEquals(Tag + ' r', ToHex(StripLeadingZeros(UnHex(FieldOf(Cases[I], 3)))), ToHex(R));
    AssertEquals(Tag + ' s', ToHex(StripLeadingZeros(UnHex(FieldOf(Cases[I], 4)))), ToHex(S));
    AssertTrue(Tag + ' verifies', Pub.Verify(Msg, Sig, Hash));
  end;
  Pub.Free();
  Key.Free();
end;

procedure TEcdsaTests.TestSign_Rfc6979Vectors;
begin
  CheckRfc6979(EcCurveP256(), RFC6979_P256_X, RFC6979_P256_POINT, RFC6979_P256_CASES);
  CheckRfc6979(EcCurveP384(), RFC6979_P384_X, RFC6979_P384_POINT, RFC6979_P384_CASES);
end;

procedure TEcdsaTests.CheckOpenSslSigning(ACurve: TEcCurve; const AGroup, ADigest: string;
  AHash: THashDigestClass; ARand: TTestBytes);
var
  OKey: Pointer;
  Key: TEcdsaPrivateKey;
  Pub: TEcdsaPublicKey;
  Msg, Sig, Sig2, Tag: string;
  K: Int;
begin
  OKey := OsslGenerateKey('EC', AGroup);
  try
    Key := TEcdsaPrivateKey.Create(ACurve, OsslBnParam(OKey, 'priv'), OsslEcPublicKey(OKey));
    Pub := TEcdsaPublicKey.Create(ACurve, Key.PublicPoint);
    for K := 0 to 3 do
    begin
      Msg := ARand.Bytes(ARand.Below(200));
      Tag := AGroup + ' ' + ADigest + ' #' + IntToStr(K);
      Sig := Key.Sign(Msg, AHash);
      Sig2 := Key.Sign(Msg, AHash);
      AssertTrue(Tag + ' hedged: two signatures differ', Sig <> Sig2);
      AssertTrue(Tag + ' verifies here', Pub.Verify(Msg, Sig, AHash));
      AssertTrue(Tag + ' second verifies here', Pub.Verify(Msg, Sig2, AHash));
      AssertTrue(Tag + ' OpenSSL verifies', OsslVerify(OKey, ADigest, Msg, Sig, False, 0));
      AssertFalse(Tag + ' OpenSSL rejects another message',
        OsslVerify(OKey, ADigest, Msg + 'x', Sig, False, 0));
    end;
    Pub.Free();
    Key.Free();
  finally
    OsslFreeKey(OKey);
  end;
end;

procedure TEcdsaTests.TestSign_HedgedMatchesOpenSsl;
var
  Rand: TTestBytes;
begin
  NeedOpenSsl();
  Rand := TTestBytes.Create(6979);
  CheckOpenSslSigning(EcCurveP256(), 'P-256', 'SHA256', TSha256Digest, Rand);
  CheckOpenSslSigning(EcCurveP384(), 'P-384', 'SHA384', TSha384Digest, Rand);
  CheckOpenSslSigning(EcCurveP256(), 'P-256', 'SHA512', TSha512Digest, Rand);
  Rand.Free();
end;

function PrivateRaises(ACurve: TEcCurve; const AScalar, APoint: string): Boolean;
var
  Key: TEcdsaPrivateKey;
begin
  Result := False;
  try
    Key := TEcdsaPrivateKey.Create(ACurve, AScalar, APoint);
    Key.Free();
  except
    on E: ECryptoError do
      Result := True;
  end;
end;

procedure TEcdsaTests.TestPrivateKeyValidation;
const
  P256_N = 'ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551';
  P256_N_MINUS_1 = 'ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632550';
var
  Info: TPrivateKeyInfo;
  Key: TEcdsaPrivateKey;
  Raised: Boolean;
begin
  AssertTrue('d = 0', PrivateRaises(EcCurveP256(), UnHex(DupeString('00', 32)), ''));
  AssertTrue('d = n', PrivateRaises(EcCurveP256(), UnHex(P256_N), ''));
  AssertFalse('d = n - 1', PrivateRaises(EcCurveP256(), UnHex(P256_N_MINUS_1), ''));
  AssertTrue('wider than n', PrivateRaises(EcCurveP256(), UnHex('01' + RFC6979_P256_X), ''));
  AssertFalse('the right point', PrivateRaises(EcCurveP256(), UnHex(RFC6979_P256_X),
    UnHex(RFC6979_P256_POINT)));
  AssertTrue('another point', PrivateRaises(EcCurveP256(), UnHex(RFC6979_P256_X),
    UnHex('04' + P256_GX + P256_GY)));
  { d = 1: the public point is G }
  Key := TEcdsaPrivateKey.Create(EcCurveP256(), UnHex('01'));
  AssertEquals('[1]G = G', '04' + P256_GX + P256_GY, ToHex(Key.PublicPoint));
  Key.Free();
  Info := ParsePrivateKeyPem(PEM_P256_PKCS8);
  Key := TEcdsaPrivateKey.Create(EcCurveP256(), Info.EcPrivateKey);
  AssertEquals('PKCS#8 fixture point', ToHex(Info.EcPublicPoint), ToHex(Key.PublicPoint));
  Key.Free();
  Info := ParsePrivateKeyPem(PEM_P256_SEC1);
  Key := TEcdsaPrivateKey.Create(EcCurveP256(), Info.EcPrivateKey, Info.EcPublicPoint);
  Key.Free();
  Info := ParsePrivateKeyPem(PEM_P384_PKCS8);
  Key := TEcdsaPrivateKey.Create(EcCurveP384(), Info.EcPrivateKey, Info.EcPublicPoint);
  AssertTrue('P-384 fixture signs', TEcdsaPublicKey.Create(EcCurveP384(), Key.PublicPoint).Verify(
    'message', Key.Sign('message', TSha384Digest), TSha384Digest));
  Key.Wipe();
  Raised := False;
  try
    Key.Sign('message', TSha384Digest);
  except
    on E: ECryptoError do
      Raised := True;
  end;
  AssertTrue('sign after Wipe', Raised);
  Key.Free();
end;

initialization
  RegisterTest(TEcdsaTests);
end.
