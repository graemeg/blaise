{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.PrivateKey: the PEM reader (RFC 7468) and the private
  key structures PKCS#8 (RFC 5208, RFC 5958), PKCS#1 RSAPrivateKey (RFC
  8017 A.1.2), SEC1 ECPrivateKey (RFC 5915) and Ed25519 keys (RFC 8410).

  The keys are the OpenSSL-made fixtures of
  stdlib/src/test/resources/privatekey (make-fixtures.sh there); the
  expected values below are what 'openssl pkey -text -noout' prints for
  them, so the parser is checked against OpenSSL, not against itself. }

unit PrivateKey.Tests;

interface

uses
  blaise.testing, SysUtils, Generics.Collections, Security.X509, Security.PrivateKey;

const
  PEM_RSA_PKCS8 = {$EMBEDSTR '../resources/privatekey/rsa-pkcs8.pem'};
  DER_RSA_PKCS8 = {$EMBEDSTR '../resources/privatekey/rsa-pkcs8.der'};
  PEM_RSA_PKCS1 = {$EMBEDSTR '../resources/privatekey/rsa-pkcs1.pem'};
  PEM_RSA_PKCS1_ENCRYPTED = {$EMBEDSTR '../resources/privatekey/rsa-pkcs1-encrypted.pem'};
  PEM_RSA_MULTIPRIME = {$EMBEDSTR '../resources/privatekey/rsa-multiprime.pem'};
  PEM_RSA_PSS_PKCS8 = {$EMBEDSTR '../resources/privatekey/rsa-pss-pkcs8.pem'};
  PEM_P256_PKCS8 = {$EMBEDSTR '../resources/privatekey/p256-pkcs8.pem'};
  PEM_P256_SEC1 = {$EMBEDSTR '../resources/privatekey/p256-sec1.pem'};
  PEM_P256_ENCRYPTED = {$EMBEDSTR '../resources/privatekey/p256-encrypted.pem'};
  PEM_P384_PKCS8 = {$EMBEDSTR '../resources/privatekey/p384-pkcs8.pem'};
  PEM_P521_PKCS8 = {$EMBEDSTR '../resources/privatekey/p521-pkcs8.pem'};
  PEM_ED25519_PKCS8 = {$EMBEDSTR '../resources/privatekey/ed25519-pkcs8.pem'};
  PEM_RSA_CERT = {$EMBEDSTR '../resources/privatekey/rsa-cert.pem'};

  { openssl pkey -text -noout, leading zero octets removed }
  RSA_N =
    'c75cbf935c5123dbfeede9562beecd2599ae79d46ce26d3b3621cbbe19f62397' +
    '95e686def1c8e205c2485cb3e8843354e93af3107031a4dec971b11db85682d9' +
    'c0f97bb4d5617b4354862412d01362a1980ac2a7f367b89c17d581a1e7aabd0f' +
    '3e19c1f08b49abc8772c0647c3a8f3086c5fb4a909d1ee7eec4716ee550c0ff3' +
    '463e9c3c337f443fe4b64cfa3797c869e31c9359d8059038a242bbf800728dce' +
    'fbde133dfc7a172a42931a43c86abae0fa65370b788a0d0ce58f11b15b9e050e' +
    '8d7362a760498c10d511f74435518083f21635cf2de9e5de3f05103985b4f935' +
    '5d590505ff9d2a74d25f641aef94ab4ce2641d998f9088b40f6bd17bdfc84237';
  RSA_E =
    '010001';
  RSA_D =
    '071b2738f9716af5cc806e70c3e01f2fd7ea802d32345ff05c5d98058ea7575d' +
    '6fda67b44aa9fe6476285e258b842ad03bfffde9f815cceaa403896ca5c56fa4' +
    '935c512c80ee98962dcd1a3c116e9f756315ff1a3d72d501bb57c0e7247ad182' +
    '5994517561819ebde6818b37c3a1a2080ad4de7ba7fdf3a25289b62788a08570' +
    'f64f7e02a4a598528bef5328b11829bf3c44f155866495c2ddccee477cb19052' +
    'd4c8dc518c8b55c1aaa96cbfde6fee367ffca9c61317e14e03d1719726b15a9b' +
    '1fa3c6bd0a837b0c2fc96d91ef3099a30619f5cfac40f3bc0a6d3dfd0b52ed63' +
    '27e7a05dd8ccd9305ef9f0091632a74fc591488599c3f44ff5c3858019475a01';
  RSA_P =
    'ee032fcc282e6b8f8eede7efa96028b7f7dd3a6c3e474293adbfafc2728eb71a' +
    'ceb1cdf23aee3329d731bf7c85714035485b3206f032a073ba0be90c9b0330c8' +
    '088d1fd6614b6208effec71f6ac8ac5b3ad8f97efc7ff1a749ed79092e88c9f5' +
    'dc339a74984b148f6373811f3cfe4edeece121f399041fbe82bc8aa4c8f2cc4f';
  RSA_Q =
    'd66dcca45b120e2719f6154232f20d5996a00c623bb43447a21f8837dbcd5efd' +
    '42afa819b05a8ae7d35ec9faa36f53640098bb12e74025d0b7d87bddb526f5f9' +
    'ffc27e57df5fbf1bbfa3422faab1f191f32fa7f84ba5925a3a363ae22b5710c5' +
    'f02f07c6c1539ef7d37d877942d5c1dcc44cd6126cbbf68ebf270751f674a999';
  RSA_DP =
    '12f16dfc71b640194ce6e26ed0ac36916dc8cdbd8fb75c3524befcde1cfffed2' +
    'c360a363840d3145433b526236bcacbf90e2b1389c256b5fca8ee81d78b8e849' +
    '0365380377fae7f28e2758f1c72df189d145339647c267194968fd191dfb0517' +
    'ec4eaf1c5882a140484a091cd35dea2913f157226c2b47db81cc3fbc9dc1b541';
  RSA_DQ =
    'b82bac65c9f6b303309024e82bdbac4db34a99f8517150a9e9fc8d41f4deeae4' +
    '39bfa77111006368042ad8ee162bcb030c6421e1758faa2b1f8ca7aee025ab85' +
    '62ffc9066e4bcd57e6fc311fc1cb7e41ae0ed385366bea4ce6cca73c949efe40' +
    '143040cc9c45d736e28661b26c0e2ea9104d325cb6d9a6462ab639da53051699';
  RSA_QINV =
    'b2eb97fc8a6be78b13b8d382e65a7803cb86f1787602eb1214b5b63ebdce8290' +
    '1e0809108b7eb1e8e0cb0de55f796592067a310eebd85b2b404b039aa32f1c27' +
    'c824960e2eb1feeeea8e80460bf7dca5ef0b7aa6d0da9ee0748f34262ae68726' +
    '8d1cd71d04a3002d0c676e8a1c45d0a990304a17c5e367326b44a2b5d319e315';
  P256_PRIV =
    'b7e8b9acc197d608d4659d85f6c03d88cf1a3688e5a3089f768ce956f4714403';
  P256_PUB =
    '04816f9bd01b4c0692627c056525f01e3af0b7977411a74ed50345e5c8536451' +
    'd9ed54eaac800f252fd46357dc3a201b72b140466898e757dc89d3e6ea887ae2' +
    'df';
  P256SEC1_PRIV =
    '123e5a419e44cd8e38ec2946e6566535cf8b3444992da303877745f0892238f7';
  P256SEC1_PUB =
    '044a51f10d47b0b3159bbac21378ece2c954166442b8b1a5afc247e2ca223f53' +
    'c367722ca069f5b418fb9aca5931786893e4619cc8d931796915880ce52713c8' +
    '40';
  P384_PRIV =
    '73a8e890ccc7a4261f46bc2f05d7ce531a9e42ca7ccfbf1920a4b07ab11dea87' +
    '0ef31682c4d1a295e693241f49c82174';
  P384_PUB =
    '04f1d6a101cb8391dab49ef58c93545485d2f8be2fe783a2b6244f01133c4065' +
    '8fcea1f51077066d6f21f2cf9cde47d71b2fcddd0c76a82229848b24ae138827' +
    'b4a0d317430b3e8449f9cf21a5d5ffb0e9c18526bcc4123dcae1096f9ec62252' +
    'b0';
  ED25519_SEED =
    'a24b496bbda020e78d7cdcb90598fd00399c4d1f0d939044885b8a29aec04203';
  ED25519_PUB =
    '525aca5660c47e4aca035bacb6551511fe62348e46656c3a07f9132582ff5678';


type
  TPrivateKeyTests = class(TTestCase)
  private
    procedure CheckRsa(const AWhat: string; AKey: TPrivateKeyInfo);
  published
    { rsa-pkcs8.pem: every RSAPrivateKey component, as OpenSSL prints it. }
    procedure TestPkcs8_Rsa;
    { The same key as PKCS#1 'RSA PRIVATE KEY' and as DER PKCS#8. }
    procedure TestPkcs1_Rsa;
    procedure TestDer_Pkcs8Rsa;
    { P-256 and P-384 in PKCS#8: the curve, the scalar and the public
      point. }
    procedure TestPkcs8_Ec;
    { SEC1 'EC PRIVATE KEY' after an 'EC PARAMETERS' block, which is
      skipped. }
    procedure TestSec1_P256;
    { RFC 8410: the 32-byte seed inside the OCTET STRING. }
    procedure TestPkcs8_Ed25519;
    { Encrypted keys (PKCS#8 and legacy Proc-Type) are refused with a
      message saying how to decrypt them. }
    procedure TestEncryptedRefused;
    { Multi-prime RSA, id-RSASSA-PSS keys and P-521 are refused. }
    procedure TestUnsupportedRefused;
    { No key, two keys, bad base64, trailing DER bytes, a key cut short. }
    procedure TestMalformedRefused;
    { PemBlocks returns every block's label and DER, in order. }
    procedure TestPemBlocks;
    { LoadPrivateKeyFromFile reads PEM and DER files and names the file
      in its errors. }
    procedure TestLoadFromFile;
    { Wipe empties every secret field. }
    procedure TestWipe;
  end;

implementation

uses
  Encoding.Base64, CipherTest.Support;

function ParseError(const APem: string): string;
var
  K: TPrivateKeyInfo;
begin
  Result := '';
  try
    K := ParsePrivateKeyPem(APem);
    K.Free();
  except
    on E: EPrivateKeyError do
      Result := E.Message;
  end;
end;

procedure TPrivateKeyTests.CheckRsa(const AWhat: string; AKey: TPrivateKeyInfo);
begin
  AssertTrue(AWhat + ' algorithm', AKey.Algorithm = pkRsa);
  AssertEquals(AWhat + ' n', RSA_N, ToHex(AKey.RsaModulus));
  AssertEquals(AWhat + ' e', RSA_E, ToHex(AKey.RsaPublicExponent));
  AssertEquals(AWhat + ' d', RSA_D, ToHex(AKey.RsaPrivateExponent));
  AssertEquals(AWhat + ' p', RSA_P, ToHex(AKey.RsaPrime1));
  AssertEquals(AWhat + ' q', RSA_Q, ToHex(AKey.RsaPrime2));
  AssertEquals(AWhat + ' dP', RSA_DP, ToHex(AKey.RsaExponent1));
  AssertEquals(AWhat + ' dQ', RSA_DQ, ToHex(AKey.RsaExponent2));
  AssertEquals(AWhat + ' qInv', RSA_QINV, ToHex(AKey.RsaCoefficient));
  AssertEquals(AWhat + ' bits', 2048, AKey.KeySizeBits());
end;

procedure TPrivateKeyTests.TestPkcs8_Rsa;
var
  K: TPrivateKeyInfo;
begin
  K := ParsePrivateKeyPem(PEM_RSA_PKCS8);
  Self.CheckRsa('PKCS#8', K);
  K.Free();
end;

procedure TPrivateKeyTests.TestPkcs1_Rsa;
var
  K: TPrivateKeyInfo;
begin
  K := ParsePrivateKeyPem(PEM_RSA_PKCS1);
  Self.CheckRsa('PKCS#1', K);
  K.Free();
end;

procedure TPrivateKeyTests.TestDer_Pkcs8Rsa;
var
  K: TPrivateKeyInfo;
begin
  K := ParsePrivateKeyDer(DER_RSA_PKCS8);
  Self.CheckRsa('DER', K);
  K.Free();
end;

procedure TPrivateKeyTests.TestPkcs8_Ec;
var
  K: TPrivateKeyInfo;
begin
  K := ParsePrivateKeyPem(PEM_P256_PKCS8);
  AssertTrue('P-256 algorithm', K.Algorithm = pkEc);
  AssertTrue('P-256 curve', K.Curve = ecP256);
  AssertEquals('P-256 d', P256_PRIV, ToHex(K.EcPrivateKey));
  AssertEquals('P-256 Q', P256_PUB, ToHex(K.EcPublicPoint));
  AssertEquals('P-256 bits', 256, K.KeySizeBits());
  K.Free();
  K := ParsePrivateKeyPem(PEM_P384_PKCS8);
  AssertTrue('P-384 curve', K.Curve = ecP384);
  AssertEquals('P-384 d', P384_PRIV, ToHex(K.EcPrivateKey));
  AssertEquals('P-384 Q', P384_PUB, ToHex(K.EcPublicPoint));
  AssertEquals('P-384 bits', 384, K.KeySizeBits());
  K.Free();
end;

procedure TPrivateKeyTests.TestSec1_P256;
var
  K: TPrivateKeyInfo;
begin
  K := ParsePrivateKeyPem(PEM_P256_SEC1);
  AssertTrue('algorithm', K.Algorithm = pkEc);
  AssertTrue('curve', K.Curve = ecP256);
  AssertEquals('d', P256SEC1_PRIV, ToHex(K.EcPrivateKey));
  AssertEquals('Q', P256SEC1_PUB, ToHex(K.EcPublicPoint));
  K.Free();
end;

procedure TPrivateKeyTests.TestPkcs8_Ed25519;
var
  K: TPrivateKeyInfo;
begin
  K := ParsePrivateKeyPem(PEM_ED25519_PKCS8);
  AssertTrue('algorithm', K.Algorithm = pkEd25519);
  AssertEquals('seed', ED25519_SEED, ToHex(K.Ed25519Seed));
  AssertEquals('no public key in a v1 key', '', K.Ed25519PublicKey);
  AssertEquals('bits', 256, K.KeySizeBits());
  K.Free();
end;

procedure TPrivateKeyTests.TestEncryptedRefused;
var
  Msg: string;
begin
  Msg := ParseError(PEM_P256_ENCRYPTED);
  AssertTrue('PKCS#8 encrypted refused: ' + Msg, Pos('encrypted private keys are not supported', Msg) >= 0);
  AssertTrue('says how to decrypt', Pos('openssl pkey', Msg) >= 0);
  Msg := ParseError(PEM_RSA_PKCS1_ENCRYPTED);
  AssertTrue('legacy encrypted refused: ' + Msg, Pos('encrypted private keys are not supported', Msg) >= 0);
end;

procedure TPrivateKeyTests.TestUnsupportedRefused;
var
  Msg: string;
begin
  Msg := ParseError(PEM_RSA_MULTIPRIME);
  AssertTrue('multi-prime: ' + Msg, Pos('multi-prime', Msg) >= 0);
  Msg := ParseError(PEM_RSA_PSS_PKCS8);
  AssertTrue('RSASSA-PSS key: ' + Msg, Pos('RSASSA-PSS', Msg) >= 0);
  Msg := ParseError(PEM_P521_PKCS8);
  AssertTrue('P-521: ' + Msg, Pos('curve', Msg) >= 0);
end;

{ The PEM with its single block's base64 body replaced by ABody. }
function WithBody(const APem, ABody: string): string;
var
  A, B: Int;
begin
  A := Pos('-----' + #10, APem) + 6;
  B := Pos('-----END', APem);
  Result := Copy(APem, 0, A) + ABody + Copy(APem, B, Length(APem) - B);
end;

function PemOf(const ALabel, ADer: string): string;
begin
  Result := '-----BEGIN ' + ALabel + '-----' + #10 + Base64Encode(ADer) + #10 +
    '-----END ' + ALabel + '-----' + #10;
end;

procedure TPrivateKeyTests.TestMalformedRefused;
var
  Msg: string;
begin
  Msg := ParseError(PEM_RSA_CERT);
  AssertTrue('no key: ' + Msg, Pos('no private key', Msg) >= 0);
  Msg := ParseError(PEM_P256_PKCS8 + PEM_P384_PKCS8);
  AssertTrue('two keys: ' + Msg, Pos('more than one private key', Msg) >= 0);
  AssertTrue('bad base64 character', ParseError(WithBody(PEM_P256_PKCS8, 'MIGH*AgEAMBMG' + #10)) <> '');
  AssertTrue('bad base64 length', ParseError(WithBody(PEM_P256_PKCS8, 'MIGHAgEAMBM' + #10)) <> '');
  AssertTrue('no END line', ParseError('-----BEGIN PRIVATE KEY-----' + #10 + 'AAAA' + #10) <> '');
  AssertTrue('trailing DER byte',
    ParseError(PemOf('PRIVATE KEY', DER_RSA_PKCS8 + Chr(0))) <> '');
  AssertTrue('cut short',
    ParseError(PemOf('PRIVATE KEY', Copy(DER_RSA_PKCS8, 0, Length(DER_RSA_PKCS8) - 10))) <> '');
  AssertTrue('not a key at all', ParseError(PemOf('PRIVATE KEY', Chr($30) + Chr(0))) <> '');
end;

procedure TPrivateKeyTests.TestPemBlocks;
var
  Blocks: TList<TPemBlock>;
begin
  Blocks := PemBlocks(PEM_P256_SEC1 + PEM_RSA_CERT);
  AssertEquals('count', 3, Blocks.Count);
  AssertEquals('label 0', 'EC PARAMETERS', Blocks[0].BlockLabel);
  AssertEquals('label 1', 'EC PRIVATE KEY', Blocks[1].BlockLabel);
  AssertEquals('label 2', 'CERTIFICATE', Blocks[2].BlockLabel);
  { the namedCurve OID of P-256 }
  AssertEquals('params DER', '06082a8648ce3d030107', ToHex(Blocks[0].Der));
  AssertFalse('no headers', Blocks[1].HasHeaders);
  Blocks := PemBlocks(PEM_RSA_PKCS1_ENCRYPTED);
  AssertTrue('legacy headers seen', Blocks[0].HasHeaders);
end;

procedure TPrivateKeyTests.TestLoadFromFile;
var
  Dir, PemPath, DerPath: string;
  K: TPrivateKeyInfo;
  Msg: string;
begin
  Dir := ExcludeTrailingPathDelimiter(GetTempDir());
  PemPath := Dir + '/blaise-pk-test-' + IntToStr(GetProcessID()) + '.pem';
  DerPath := Dir + '/blaise-pk-test-' + IntToStr(GetProcessID()) + '.der';
  WriteFile(PemPath, PEM_P256_PKCS8);
  WriteFile(DerPath, DER_RSA_PKCS8);
  try
    K := LoadPrivateKeyFromFile(PemPath);
    AssertEquals('PEM file', P256_PRIV, ToHex(K.EcPrivateKey));
    K.Free();
    K := LoadPrivateKeyFromFile(DerPath);
    Self.CheckRsa('DER file', K);
    K.Free();
    WriteFile(PemPath, PEM_RSA_CERT);
    Msg := '';
    try
      LoadPrivateKeyFromFile(PemPath);
    except
      on E: EPrivateKeyError do
        Msg := E.Message;
    end;
    AssertTrue('names the file: ' + Msg, Pos(PemPath, Msg) >= 0);
  finally
    DeleteFile(PemPath);
    DeleteFile(DerPath);
  end;
  Msg := '';
  try
    LoadPrivateKeyFromFile(PemPath);
  except
    on E: EPrivateKeyError do
      Msg := E.Message;
  end;
  AssertTrue('missing file: ' + Msg, Pos(PemPath, Msg) >= 0);
end;

procedure TPrivateKeyTests.TestWipe;
var
  K: TPrivateKeyInfo;
begin
  K := ParsePrivateKeyPem(PEM_RSA_PKCS8);
  K.Wipe();
  AssertEquals('d', '', K.RsaPrivateExponent);
  AssertEquals('p', '', K.RsaPrime1);
  AssertEquals('q', '', K.RsaPrime2);
  AssertEquals('dP', '', K.RsaExponent1);
  AssertEquals('dQ', '', K.RsaExponent2);
  AssertEquals('qInv', '', K.RsaCoefficient);
  K.Free();
  K := ParsePrivateKeyPem(PEM_ED25519_PKCS8);
  K.Wipe();
  AssertEquals('seed', '', K.Ed25519Seed);
  K.Free();
  K := ParsePrivateKeyPem(PEM_P256_PKCS8);
  K.Wipe();
  AssertEquals('scalar', '', K.EcPrivateKey);
  K.Free();
end;

initialization
  RegisterTest(TPrivateKeyTests);
end.
