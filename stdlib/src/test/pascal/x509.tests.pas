{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.X509 parsing: the openssl-generated fixtures of
  X509.Fixtures (RSA, RSA-PSS, ECDSA P-256 and P-384, Ed25519, and the
  extension variants), hand-built DER for the cases openssl will not
  produce (RFC 5280 4.1 and 4.2 violations), PEM handling, every
  certificate in this host's system bundle, and truncation and corruption
  fuzzing.  Self-registers via the initialization section. }

unit X509.Tests;

interface

uses
  blaise.testing, SysUtils, Generics.Collections, Security.Asn1,
  Security.X509, X509.Fixtures, Asn1.Tests;

type
  TX509ParseTests = class(TTestCase)
  published
    procedure TestRsaLeafFields;
    procedure TestDerAndPemAgree;
    procedure TestRootIsCa;
    procedure TestAuthorityKeyIdMatchesIssuerSubjectKeyId;
    procedure TestSignatureAlgorithms;
    procedure TestRsaPssParameters;
    procedure TestEcAndEd25519Keys;
    procedure TestGeneralizedTimeValidity;
    procedure TestNameConstraintsParsed;
    procedure TestPathLenConstraint;
    procedure TestUnknownCriticalExtensionIsListed;
    procedure TestPrintableNames;
    procedure TestRejectsSignatureAlgorithmMismatch;
    procedure TestRejectsTrailingBytes;
    procedure TestRejectsDuplicateExtension;
    procedure TestRejectsExplicitDefaultCriticalFalse;
    procedure TestRejectsEmptySubjectAltName;
    procedure TestRejectsExtensionsBeforeVersion3;
    procedure TestRejectsBadIpAddressLength;
    procedure TestRejectsNonAsciiDnsName;
    procedure TestVersion1CertificateParses;
  end;

  TX509PemTests = class(TTestCase)
  published
    procedure TestSeveralBlocksAndOtherTypesSkipped;
    procedure TestRejectsBadBase64;
    procedure TestRejectsMissingEnd;
    procedure TestRoundTripThroughCertificateToPem;
    procedure TestSystemBundleParses;
  end;

  TX509FuzzTests = class(TTestCase)
  published
    procedure TestEveryTruncationIsRejected;
    procedure TestRandomCorruptionsFailClosed;
  end;

{ A DER TLV with identifier ATag and content AContent. }
function Tlv(ATag: Int; const AContent: string): string;

implementation

function Tlv(ATag: Int; const AContent: string): string;
var
  N: Int;
begin
  N := Length(AContent);
  if N < $80 then
    Result := Chr(ATag) + Chr(N) + AContent
  else if N < $100 then
    Result := Chr(ATag) + Chr($81) + Chr(N) + AContent
  else
    Result := Chr(ATag) + Chr($82) + Chr(N shr 8) + Chr(N and $FF) + AContent;
end;

function Oid(const AHex: string): string;
begin
  Result := Tlv(ASN1_OID, Unhex(AHex));
end;

{ A certificate built from parts: the leaf's key and signature algorithm,
  a junk signature, and AExtensions (the content of the Extensions
  SEQUENCE, '' for none) at AVersion. }
function BuildCert(AVersion: Int; const AExtensions: string): string;
var
  Leaf: TCertificate;
  Name, Tbs, Ver: string;
begin
  Leaf := Cert(PEM_LEAF_RSA);
  Name := Tlv(ASN1_SEQUENCE, Tlv(ASN1_SET, Tlv(ASN1_SEQUENCE,
    Oid('55 04 03') + Tlv(ASN1_UTF8_STRING, 'test'))));
  Ver := '';
  if AVersion > 1 then
    Ver := Tlv($A0, Tlv(ASN1_INTEGER, Chr(AVersion - 1)));
  Tbs := Ver + Tlv(ASN1_INTEGER, Chr(1)) + Leaf.SignatureAlgorithm.Der + Name +
    Tlv(ASN1_SEQUENCE, Tlv(ASN1_UTC_TIME, '250101000000Z') +
      Tlv(ASN1_UTC_TIME, '450101000000Z')) +
    Name + Leaf.PublicKey.Der;
  if AExtensions <> '' then
    Tbs := Tbs + Tlv($A3, Tlv(ASN1_SEQUENCE, AExtensions));
  Result := Tlv(ASN1_SEQUENCE, Tlv(ASN1_SEQUENCE, Tbs) +
    Leaf.SignatureAlgorithm.Der + Tlv(ASN1_BIT_STRING, Chr(0) + 'sig'));
end;

{ An Extension: OID hex, critical flag encoding ('' for absent), value. }
function Ext(const AOidHex, ACritical, AValue: string): string;
begin
  Result := Tlv(ASN1_SEQUENCE, Oid(AOidHex) + ACritical + Tlv(ASN1_OCTET_STRING, AValue));
end;

function Rejected(const ADer: string): Boolean;
begin
  Result := False;
  try
    ParseCertificate(ADer);
  except
    on E: EX509Error do
      Result := True;
  end;
end;

{ TX509ParseTests }

procedure TX509ParseTests.TestRsaLeafFields;
var
  C: TCertificate;
begin
  C := Cert(PEM_LEAF_RSA);
  AssertEquals('version', 3, C.Version);
  AssertEquals('serial 0x2001', Unhex('20 01'), C.SerialNumber);
  AssertTrue('sha256WithRSAEncryption', C.SignatureAlgorithm.Kind = saRsaPkcs1Sha256);
  AssertEquals('subject', 'CN=www.example.com', C.Subject.ToString());
  AssertEquals('issuer', 'C=ZA, O=Blaise Test, CN=Blaise Test Intermediate RSA', C.Issuer.ToString());
  AssertEquals('notBefore', Int64(FIXTURE_NOT_BEFORE), C.NotBefore);
  AssertEquals('notAfter', Int64(FIXTURE_NOT_AFTER), C.NotAfter);
  AssertTrue('RSA key', C.PublicKey.Algorithm = pkRsa);
  AssertEquals('2048-bit modulus', 2048, C.PublicKey.KeySizeBits());
  AssertEquals('exponent 65537', Unhex('01 00 01'), C.PublicKey.RsaExponent);
  AssertTrue('basicConstraints', C.HasBasicConstraints);
  AssertFalse('not a CA', C.IsCA);
  AssertTrue('keyUsage', C.HasKeyUsage);
  AssertEquals('digitalSignature only', KU_DIGITAL_SIGNATURE, C.KeyUsage);
  AssertTrue('serverAuth', C.HasExtKeyUsageOid(OID_KP_SERVER_AUTH));
  AssertEquals('two DNS names', 2, C.DnsNames.Count);
  AssertEquals('first DNS name', 'www.example.com', C.DnsNames[0]);
  AssertEquals('second DNS name', 'example.com', C.DnsNames[1]);
  AssertEquals('two IP addresses', 2, C.IpAddresses.Count);
  AssertEquals('127.0.0.1', Unhex('7F 00 00 01'), C.IpAddresses[0]);
  AssertEquals('::1', Unhex('00000000000000000000000000000001'), C.IpAddresses[1]);
  AssertEquals('four SANs', 4, C.SubjectAltNames.Count);
  AssertEquals('no unhandled critical extensions', 0, C.UnhandledCriticalExtensions.Count);
  AssertEquals('256-byte signature', 256, Length(C.SignatureValue));
  AssertEquals('the TBS is inside the certificate', 4, Pos(C.TbsDer, C.RawDer));
  AssertEquals('fingerprint length', 64, Length(C.FingerprintSha256()));
end;

procedure TX509ParseTests.TestDerAndPemAgree;
var
  A, B: TCertificate;
begin
  A := ParseCertificate(LEAF_RSA_DER);
  B := Cert(PEM_LEAF_RSA);
  AssertEquals('same bytes', A.RawDer, B.RawDer);
  AssertEquals('same subject', A.Subject.Der, B.Subject.Der);
end;

procedure TX509ParseTests.TestRootIsCa;
var
  C: TCertificate;
begin
  C := Cert(PEM_ROOT_RSA);
  AssertTrue('CA', C.IsCA);
  AssertEquals('no pathLen', -1, C.PathLenConstraint);
  AssertTrue('keyCertSign', C.HasKeyUsageBit(KU_KEY_CERT_SIGN));
  AssertTrue('cRLSign', C.HasKeyUsageBit(KU_CRL_SIGN));
  AssertFalse('no digitalSignature', C.HasKeyUsageBit(KU_DIGITAL_SIGNATURE));
  AssertTrue('self-issued', C.IsSelfIssued());
  AssertFalse('the leaf is not self-issued', Cert(PEM_LEAF_RSA).IsSelfIssued());
  AssertEquals('20-byte SKI', 20, Length(C.SubjectKeyId));
end;

procedure TX509ParseTests.TestAuthorityKeyIdMatchesIssuerSubjectKeyId;
begin
  AssertEquals('leaf AKI = intermediate SKI', Cert(PEM_INT_RSA).SubjectKeyId,
    Cert(PEM_LEAF_RSA).AuthorityKeyId);
  AssertEquals('intermediate AKI = root SKI', Cert(PEM_ROOT_RSA).SubjectKeyId,
    Cert(PEM_INT_RSA).AuthorityKeyId);
end;

procedure TX509ParseTests.TestSignatureAlgorithms;
begin
  AssertTrue('SHA-1', Cert(PEM_LEAF_RSA_SHA1).SignatureAlgorithm.Kind = saRsaPkcs1Sha1);
  AssertTrue('SHA-384', Cert(PEM_LEAF_RSA_SHA384).SignatureAlgorithm.Kind = saRsaPkcs1Sha384);
  AssertTrue('SHA-512', Cert(PEM_LEAF_RSA_SHA512).SignatureAlgorithm.Kind = saRsaPkcs1Sha512);
  AssertTrue('ECDSA SHA-384', Cert(PEM_INT_P256).SignatureAlgorithm.Kind = saEcdsaSha384);
  AssertTrue('ECDSA SHA-256', Cert(PEM_LEAF_P256).SignatureAlgorithm.Kind = saEcdsaSha256);
  AssertTrue('Ed25519', Cert(PEM_LEAF_ED25519).SignatureAlgorithm.Kind = saEd25519);
  AssertTrue('hash of ECDSA SHA-384', Cert(PEM_INT_P256).SignatureAlgorithm.Hash = haSha384);
  AssertEquals('name', 'ecdsa-with-SHA256', SignatureAlgorithmName(saEcdsaSha256));
end;

procedure TX509ParseTests.TestRsaPssParameters;
var
  A: TSignatureAlgorithmId;
begin
  A := Cert(PEM_LEAF_RSA_PSS).SignatureAlgorithm;
  AssertTrue('PSS', A.Kind = saRsaPss);
  AssertTrue('SHA-256', A.Hash = haSha256);
  AssertTrue('MGF1 SHA-256', A.PssMgfHash = haSha256);
  AssertEquals('salt 32', 32, A.PssSaltLength);
  A := Cert(PEM_LEAF_RSA_PSS384).SignatureAlgorithm;
  AssertTrue('SHA-384', A.Hash = haSha384);
  AssertTrue('MGF1 SHA-384', A.PssMgfHash = haSha384);
  AssertEquals('salt 48', 48, A.PssSaltLength);
end;

procedure TX509ParseTests.TestEcAndEd25519Keys;
var
  K: TPublicKeyInfo;
begin
  K := Cert(PEM_LEAF_P256).PublicKey;
  AssertTrue('EC', K.Algorithm = pkEc);
  AssertTrue('P-256', K.Curve = ecP256);
  AssertEquals('uncompressed point', 65, Length(K.EcPoint));
  AssertEquals('256 bits', 256, K.KeySizeBits());
  K := Cert(PEM_ROOT_P384).PublicKey;
  AssertTrue('P-384', K.Curve = ecP384);
  AssertEquals('P-384 point', 97, Length(K.EcPoint));
  AssertEquals('P-384 curve OID', '1.3.132.0.34', K.CurveOid);
  K := Cert(PEM_LEAF_ED25519).PublicKey;
  AssertTrue('Ed25519', K.Algorithm = pkEd25519);
  AssertEquals('32-byte key', 32, Length(K.Ed25519Key));
  AssertEquals('the SPKI is in the certificate', True,
    Pos(K.Der, Cert(PEM_LEAF_ED25519).RawDer) > 0);
end;

procedure TX509ParseTests.TestGeneralizedTimeValidity;
begin
  AssertEquals('notAfter 2055 is a GeneralizedTime', Int64(2682374400),
    Cert(PEM_LEAF_GENTIME).NotAfter);
end;

procedure TX509ParseTests.TestNameConstraintsParsed;
var
  C: TCertificate;
begin
  C := Cert(PEM_INT_NC);
  AssertTrue('nameConstraints', C.HasNameConstraints);
  AssertEquals('two permitted', 2, C.PermittedSubtrees.Count);
  AssertTrue('permitted DNS', C.PermittedSubtrees[0].Kind = gnDnsName);
  AssertEquals('permitted example.com', 'example.com', C.PermittedSubtrees[0].Value);
  AssertTrue('permitted IP', C.PermittedSubtrees[1].Kind = gnIpAddress);
  AssertEquals('127/8', Unhex('7F000000 FF000000'), C.PermittedSubtrees[1].Value);
  AssertEquals('one excluded', 1, C.ExcludedSubtrees.Count);
  AssertEquals('excluded', 'bad.example.com', C.ExcludedSubtrees[0].Value);
end;

procedure TX509ParseTests.TestPathLenConstraint;
begin
  AssertEquals('pathlen 0', 0, Cert(PEM_INT_PATHLEN0).PathLenConstraint);
  AssertTrue('a CA', Cert(PEM_INT_PATHLEN0).IsCA);
end;

procedure TX509ParseTests.TestUnknownCriticalExtensionIsListed;
var
  C: TCertificate;
begin
  C := Cert(PEM_LEAF_UNKNOWNCRIT);
  AssertEquals('one unhandled', 1, C.UnhandledCriticalExtensions.Count);
  AssertEquals('its OID', '1.3.6.1.4.1.55555.2', C.UnhandledCriticalExtensions[0]);
  C := Cert(PEM_LEAF_UNKNOWNNONCRIT);
  AssertEquals('a non-critical one is fine', 0, C.UnhandledCriticalExtensions.Count);
  AssertEquals('but kept', 6, C.Extensions.Count);
end;

procedure TX509ParseTests.TestPrintableNames;
var
  C: TCertificate;
begin
  C := Cert(PEM_ROOT_RSA);
  AssertEquals('root', 'C=ZA, O=Blaise Test, CN=Blaise Test Root RSA', C.Subject.ToString());
  AssertEquals('common name', 'Blaise Test Root RSA', C.Subject.CommonName());
  AssertTrue('same DER as the intermediate''s issuer',
    C.Subject.SameAs(Cert(PEM_INT_RSA).Issuer));
end;

procedure TX509ParseTests.TestRejectsSignatureAlgorithmMismatch;
var
  Der, Outer: string;
  P: Int;
begin
  { change the OUTER sha256WithRSAEncryption to sha384WithRSAEncryption }
  Der := LEAF_RSA_DER;
  Outer := Cert(PEM_LEAF_RSA).SignatureAlgorithm.Der;
  P := Length(Der) - 256 - 5 - Length(Outer);
  AssertEquals('found the outer AlgorithmIdentifier', Outer, Copy(Der, P, Length(Outer)));
  Der[P + 12] := Chr($0C);
  AssertTrue('RFC 5280 4.1.1.2', Rejected(Der));
end;

procedure TX509ParseTests.TestRejectsTrailingBytes;
begin
  AssertTrue('one byte after the certificate', Rejected(LEAF_RSA_DER + Chr(0)));
end;

procedure TX509ParseTests.TestRejectsDuplicateExtension;
var
  Bc: string;
begin
  Bc := Ext('55 1D 13', '', Tlv(ASN1_SEQUENCE, ''));
  AssertFalse('the builder makes a valid certificate', Rejected(BuildCert(3, Bc)));
  AssertTrue('basicConstraints twice', Rejected(BuildCert(3, Bc + Bc)));
end;

procedure TX509ParseTests.TestRejectsExplicitDefaultCriticalFalse;
begin
  AssertTrue('critical FALSE must be omitted in DER',
    Rejected(BuildCert(3, Ext('55 1D 13', Tlv(ASN1_BOOLEAN, Chr(0)), Tlv(ASN1_SEQUENCE, '')))));
  AssertFalse('critical TRUE is fine',
    Rejected(BuildCert(3, Ext('55 1D 13', Tlv(ASN1_BOOLEAN, Chr($FF)), Tlv(ASN1_SEQUENCE, '')))));
  AssertTrue('cA FALSE must be omitted', Rejected(BuildCert(3,
    Ext('55 1D 13', '', Tlv(ASN1_SEQUENCE, Tlv(ASN1_BOOLEAN, Chr(0)))))));
end;

procedure TX509ParseTests.TestRejectsEmptySubjectAltName;
begin
  AssertTrue('an empty GeneralNames', Rejected(BuildCert(3, Ext('55 1D 11', '', Tlv(ASN1_SEQUENCE, '')))));
end;

procedure TX509ParseTests.TestRejectsExtensionsBeforeVersion3;
var
  Bc: string;
begin
  Bc := Ext('55 1D 13', '', Tlv(ASN1_SEQUENCE, ''));
  AssertTrue('v1 with extensions', Rejected(BuildCert(1, Bc)));
  AssertTrue('v2 with extensions', Rejected(BuildCert(2, Bc)));
end;

procedure TX509ParseTests.TestRejectsBadIpAddressLength;
begin
  AssertTrue('a 5-octet iPAddress', Rejected(BuildCert(3,
    Ext('55 1D 11', '', Tlv(ASN1_SEQUENCE, Tlv($87, Unhex('7F 00 00 01 00')))))));
  AssertFalse('a 4-octet iPAddress', Rejected(BuildCert(3,
    Ext('55 1D 11', '', Tlv(ASN1_SEQUENCE, Tlv($87, Unhex('7F 00 00 01')))))));
end;

procedure TX509ParseTests.TestRejectsNonAsciiDnsName;
begin
  AssertTrue('a U-label in a dNSName (IA5String)', Rejected(BuildCert(3,
    Ext('55 1D 11', '', Tlv(ASN1_SEQUENCE, Tlv($82, 'b' + Unhex('C3 BC') + 'cher.example'))))));
  AssertFalse('an A-label', Rejected(BuildCert(3,
    Ext('55 1D 11', '', Tlv(ASN1_SEQUENCE, Tlv($82, 'xn--bcher-kva.example'))))));
end;

procedure TX509ParseTests.TestVersion1CertificateParses;
var
  C: TCertificate;
begin
  C := ParseCertificate(BuildCert(1, ''));
  AssertEquals('version 1', 1, C.Version);
  AssertFalse('no basicConstraints', C.HasBasicConstraints);
  AssertEquals('no extensions', 0, C.Extensions.Count);
end;

{ TX509PemTests }

procedure TX509PemTests.TestSeveralBlocksAndOtherTypesSkipped;
var
  L: TList<TCertificate>;
begin
  L := ParsePemCertificates('leading text' + #10 + PEM_LEAF_RSA +
    '-----BEGIN PRIVATE KEY-----' + #10 + 'AAAA' + #10 + '-----END PRIVATE KEY-----' + #10 +
    PEM_INT_RSA + PEM_ROOT_RSA);
  AssertEquals('three certificates', 3, L.Count);
  AssertEquals('in order', 'CN=www.example.com', L[0].Subject.ToString());
  AssertTrue('root last', L[2].IsSelfIssued());
  AssertEquals('none in plain text', 0, ParsePemCertificates('no PEM here').Count);
end;

function PemRejected(const APem: string): Boolean;
begin
  Result := False;
  try
    ParsePemCertificates(APem);
  except
    on E: EX509Error do
      Result := True;
  end;
end;

procedure TX509PemTests.TestRejectsBadBase64;
begin
  AssertTrue('a stray character', PemRejected(
    '-----BEGIN CERTIFICATE-----' + #10 + 'MII*' + #10 + '-----END CERTIFICATE-----'));
  AssertTrue('data after padding', PemRejected(
    '-----BEGIN CERTIFICATE-----' + #10 + 'MA==MA==' + #10 + '-----END CERTIFICATE-----'));
  AssertTrue('not a multiple of four', PemRejected(
    '-----BEGIN CERTIFICATE-----' + #10 + 'MAA' + #10 + '-----END CERTIFICATE-----'));
  AssertTrue('valid base64, not a certificate', PemRejected(
    '-----BEGIN CERTIFICATE-----' + #10 + 'MAA=' + #10 + '-----END CERTIFICATE-----'));
end;

procedure TX509PemTests.TestRejectsMissingEnd;
begin
  AssertTrue('no END line', PemRejected(Copy(PEM_LEAF_RSA, 0, Length(PEM_LEAF_RSA) - 30)));
end;

procedure TX509PemTests.TestRoundTripThroughCertificateToPem;
var
  Pem: string;
begin
  Pem := CertificateToPem(LEAF_RSA_DER);
  AssertEquals('round trip', LEAF_RSA_DER, Cert(Pem).RawDer);
  AssertEquals('openssl''s layout', PEM_LEAF_RSA, Pem);
end;

procedure TX509PemTests.TestSystemBundleParses;
var
  Blocks: TList<string>;
  Path: string;
  I, Bad: Int;
  Msg: string;
begin
  Path := '';
  if FileExists('/etc/ssl/cert.pem') then
    Path := '/etc/ssl/cert.pem'
  else if FileExists('/etc/ssl/certs/ca-certificates.crt') then
    Path := '/etc/ssl/certs/ca-certificates.crt'
  else if FileExists('/usr/local/share/certs/ca-root-nss.crt') then
    Path := '/usr/local/share/certs/ca-root-nss.crt';
  if Path = '' then
    Ignore('no system CA bundle on this host');
  Blocks := PemCertificateBlocks(ReadFile(Path));
  AssertTrue('the bundle has certificates', Blocks.Count > 50);
  Bad := 0;
  Msg := '';
  for I := 0 to Blocks.Count - 1 do
    try
      ParseCertificate(Blocks[I]);
    except
      on E: EX509Error do
      begin
        Bad := Bad + 1;
        Msg := Msg + ' [' + IntToStr(I) + '] ' + E.Message;
      end;
    end;
  AssertEquals(Format('of %d certificates in %s, these failed:%s',
    [Blocks.Count, Path, Msg]), 0, Bad);
end;

{ TX509FuzzTests }

function FailsClosed(const ADer: string): Boolean;
begin
  Result := False;
  try
    ParseCertificate(ADer);
  except
    on E: EX509Error do
      Result := True;
  end;
end;

procedure TX509FuzzTests.TestEveryTruncationIsRejected;
var
  L: Int;
begin
  for L := 0 to Length(LEAF_RSA_DER) - 1 do
    if not FailsClosed(Copy(LEAF_RSA_DER, 0, L)) then
      Fail(Format('a certificate cut to %d bytes parsed', [L]));
end;

procedure TX509FuzzTests.TestRandomCorruptionsFailClosed;
var
  Seed: UInt64;
  I, K, P: Int;
  Data, Src: string;

  function Next: Int;
  begin
    Seed := Seed xor (Seed shr 12);
    Seed := Seed xor (Seed shl 25);
    Seed := Seed xor (Seed shr 27);
    Result := Int((Seed * UInt64($2545F4914F6CDD1D)) shr 33);
  end;

begin
  Seed := UInt64($0123456789ABCDEF);
  for I := 0 to 2999 do
  begin
    { corrupt the TBS region, where the structure is }
    if I mod 2 = 0 then
      Src := LEAF_RSA_DER
    else
      Src := Cert(PEM_INT_NC).RawDer;
    Data := Src;
    for K := 0 to Next() mod 3 do
    begin
      P := Next() mod (Length(Data) - 300);
      Data[P] := Chr(Next() mod 256);
    end;
    { must either parse or raise EX509Error; anything else escapes }
    FailsClosed(Data);
  end;
end;

initialization
  RegisterTest(TX509ParseTests);
  RegisterTest(TX509PemTests);
  RegisterTest(TX509FuzzTests);
end.
