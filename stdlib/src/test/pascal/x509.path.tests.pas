{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.X509.Verify: path building and RFC 5280 section 6
  validation profiled for TLS server authentication, and RFC 6125 / RFC
  9110 4.3.4 hostname matching.

  The certificates are X509.Fixtures' openssl-generated chains.
  TX509PathTests run the validator's logic with a fake signature verifier
  (every signature valid unless a test marks it), so they run everywhere;
  TX509RealSignatureTests check the same chains' real signatures through
  libcrypto and skip without OpenSSL 3.  The expected outcome of each
  fixture chain matches what 'openssl verify -x509_strict -purpose
  sslserver' reports for it.  Self-registers via the initialization
  section. }

unit X509.Path.Tests;

interface

uses
  blaise.testing, SysUtils, Generics.Collections, Security.X509,
  Security.X509.Trust, Security.X509.Verify, X509.Fixtures,
  X509.TestVerifiers;

type
  TX509PathTests = class(TTestCase)
  published
    procedure TestValidChainsOfEveryKeyType;
    procedure TestValidatedChainIsLeafToAnchor;
    procedure TestValidityPeriods;
    procedure TestExpiredIntermediate;
    procedure TestHostnameChecked;
    procedure TestExtKeyUsage;
    procedure TestKeyUsage;
    procedure TestUnknownCriticalExtensions;
    procedure TestIntermediateMustBeCa;
    procedure TestPathLenConstraint;
    procedure TestNameConstraints;
    procedure TestOutOfOrderDuplicateAndExtraCertificates;
    procedure TestCrossSignedIntermediate;
    procedure TestUntrustedRoots;
    procedure TestPinnedSelfSignedLeaf;
    procedure TestSha1Refused;
    procedure TestBadSignatureFromVerifier;
    procedure TestUnsupportedAlgorithmFromVerifier;
    procedure TestSearchIsBounded;
    procedure TestValidateChainFunction;
  end;

  TX509RealSignatureTests = class(TTestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRsaPkcs1Chains;
    procedure TestRsaPssChains;
    procedure TestEcdsaChains;
    procedure TestEd25519Chain;
    procedure TestCrossSignedPath;
    procedure TestTamperedTbsFails;
    procedure TestTamperedSignatureFails;
    procedure TestWrongIssuerKeyFails;
  end;

  THostnameTests = class(TTestCase)
  published
    procedure TestExactNames;
    procedure TestWildcards;
    procedure TestIpAddressParsing;
    procedure TestIpAddressesMatchOnlyIpSans;
    procedure TestInvalidAndInternationalNames;
    procedure TestNoCommonNameFallback;
  end;

implementation

function Store(const ARoots: array of string): TTrustStore;
var
  I: Int;
begin
  Result := TTrustStore.Create();
  for I := 0 to High(ARoots) do
    Result.Add(Cert(ARoots[I]));
end;

function RunChain(AVerifier: TSignatureVerifier; const ALeaf: string;
  const AInts: array of string; const ARoots: array of string;
  const AHost: string; ANow: Int64): TVerifyResult;
var
  V: TChainVerifier;
begin
  V := TChainVerifier.Create(Store(ARoots), AVerifier);
  V.SetTime(ANow);
  Result := V.Verify(Cert(ALeaf), Certs(AInts), AHost);
end;

function Fake: TFakeSignatureVerifier;
begin
  Result := TFakeSignatureVerifier.Create();
end;

procedure Expect(ATest: TTestCase; const AMsg: string; AExpected, AActual: TVerifyResult);
begin
  ATest.AssertEquals(AMsg, VerifyResultName(AExpected), VerifyResultName(AActual));
end;

{ TX509PathTests }

procedure TX509PathTests.TestValidChainsOfEveryKeyType;
var
  V: TChainVerifier;
begin
  Expect(Self, 'RSA', vrOk, RunChain(Fake(), PEM_LEAF_RSA, [PEM_INT_RSA], [PEM_ROOT_RSA],
    'www.example.com', FIXTURE_NOW));
  Expect(Self, 'RSA-PSS', vrOk, RunChain(Fake(), PEM_LEAF_RSA_PSS, [PEM_INT_RSA], [PEM_ROOT_RSA],
    'www.example.com', FIXTURE_NOW));
  Expect(Self, 'ECDSA', vrOk, RunChain(Fake(), PEM_LEAF_P256, [PEM_INT_P256], [PEM_ROOT_P384],
    'www.example.com', FIXTURE_NOW));
  Expect(Self, 'Ed25519', vrOk, RunChain(Fake(), PEM_LEAF_ED25519, [], [PEM_ROOT_ED25519],
    'example.com', FIXTURE_NOW));
  { a forgotten host name must not turn the hostname check off: any valid
    certificate for any site would then be accepted }
  Expect(Self, 'no host name given', vrInvalidHostname, RunChain(Fake(), PEM_LEAF_RSA,
    [PEM_INT_RSA], [PEM_ROOT_RSA], '', FIXTURE_NOW));
  V := TChainVerifier.Create(Store([PEM_ROOT_RSA]), Fake());
  V.SetTime(FIXTURE_NOW);
  V.VerifyHostname := False;
  Expect(Self, 'hostname check turned off explicitly', vrOk,
    V.Verify(Cert(PEM_LEAF_RSA), Certs([PEM_INT_RSA]), ''));
  Expect(Self, 'a host name given is still ignored when turned off', vrOk,
    V.Verify(Cert(PEM_LEAF_RSA), Certs([PEM_INT_RSA]), 'www.example.org'));
end;

procedure TX509PathTests.TestValidatedChainIsLeafToAnchor;
var
  V: TChainVerifier;
begin
  V := TChainVerifier.Create(Store([PEM_ROOT_RSA, PEM_ROOT_P384]), Fake());
  V.SetTime(FIXTURE_NOW);
  Expect(Self, 'verify', vrOk, V.Verify(Cert(PEM_LEAF_RSA), Certs([PEM_INT_RSA]), 'example.com'));
  AssertEquals('three certificates', 3, V.Chain.Count);
  AssertEquals('leaf', 'CN=www.example.com', V.Chain[0].Subject.ToString());
  AssertEquals('anchor', 'Blaise Test Root RSA', V.Chain[2].Subject.CommonName());
  AssertEquals('no error text', '', V.ErrorText);
end;

procedure TX509PathTests.TestValidityPeriods;
begin
  { 2024-06-01: before every notBefore; 2045-06-01: after the notAfter }
  Expect(Self, 'before notBefore', vrNotYetValid, RunChain(Fake(), PEM_LEAF_RSA, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.example.com', 1717200000));
  Expect(Self, 'after notAfter', vrExpired, RunChain(Fake(), PEM_LEAF_RSA, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.example.com', 2380233600));
  Expect(Self, 'at notBefore exactly', vrOk, RunChain(Fake(), PEM_LEAF_RSA, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOT_BEFORE));
  Expect(Self, 'at notAfter exactly (RFC 5280 4.1.2.5: inclusive)', vrOk, RunChain(Fake(),
    PEM_LEAF_RSA, [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOT_AFTER));
  Expect(Self, 'expired leaf', vrExpired, RunChain(Fake(), PEM_LEAF_EXPIRED, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'future leaf', vrNotYetValid, RunChain(Fake(), PEM_LEAF_FUTURE, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'GeneralizedTime notAfter', vrOk, RunChain(Fake(), PEM_LEAF_GENTIME, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestExpiredIntermediate;
var
  V: TChainVerifier;
begin
  V := TChainVerifier.Create(Store([PEM_ROOT_RSA]), Fake());
  V.SetTime(FIXTURE_NOW);
  Expect(Self, 'intermediate expired 2026-06-01', vrExpired,
    V.Verify(Cert(PEM_LEAF_UNDER_EXPIRED), Certs([PEM_INT_RSA_EXPIRED]), 'www.example.com'));
  AssertContains('names the intermediate', 'Intermediate RSA Expired', V.ErrorText);
  Expect(Self, 'valid before it expired', vrOk, RunChain(Fake(), PEM_LEAF_UNDER_EXPIRED,
    [PEM_INT_RSA_EXPIRED], [PEM_ROOT_RSA], 'www.example.com', 1767225600));
end;

procedure TX509PathTests.TestHostnameChecked;
begin
  Expect(Self, 'wrong host', vrHostnameMismatch, RunChain(Fake(), PEM_LEAF_RSA, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.example.org', FIXTURE_NOW));
  Expect(Self, 'wildcard', vrOk, RunChain(Fake(), PEM_LEAF_WILDCARD, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'api.wild.example.com', FIXTURE_NOW));
  Expect(Self, 'wildcard does not cover the base', vrHostnameMismatch, RunChain(Fake(),
    PEM_LEAF_WILDCARD, [PEM_INT_RSA], [PEM_ROOT_RSA], 'wild.example.com', FIXTURE_NOW));
  Expect(Self, 'wildcard covers one label', vrHostnameMismatch, RunChain(Fake(),
    PEM_LEAF_WILDCARD, [PEM_INT_RSA], [PEM_ROOT_RSA], 'a.b.wild.example.com', FIXTURE_NOW));
  Expect(Self, 'IP SAN', vrOk, RunChain(Fake(), PEM_LEAF_RSA, [PEM_INT_RSA], [PEM_ROOT_RSA],
    '127.0.0.1', FIXTURE_NOW));
  Expect(Self, 'IPv6 SAN', vrOk, RunChain(Fake(), PEM_LEAF_RSA, [PEM_INT_RSA], [PEM_ROOT_RSA],
    '[::1]', FIXTURE_NOW));
  Expect(Self, 'CN only, no SAN', vrHostnameMismatch, RunChain(Fake(), PEM_LEAF_NOSAN,
    [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'U-label', vrInvalidHostname, RunChain(Fake(), PEM_LEAF_RSA, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.b' + Chr($C3) + Chr($BC) + 'cher.example', FIXTURE_NOW));
end;

procedure TX509PathTests.TestExtKeyUsage;
begin
  Expect(Self, 'leaf with clientAuth only', vrExtKeyUsage, RunChain(Fake(), PEM_LEAF_CLIENTAUTH,
    [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'leaf without extKeyUsage', vrOk, RunChain(Fake(), PEM_LEAF_NOEKU,
    [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'intermediate restricted to clientAuth', vrExtKeyUsage, RunChain(Fake(),
    PEM_LEAF_UNDER_CLIENTAUTH, [PEM_INT_CLIENTAUTH], [PEM_ROOT_RSA], 'www.example.com',
    FIXTURE_NOW));
end;

procedure TX509PathTests.TestKeyUsage;
begin
  Expect(Self, 'leaf with keyEncipherment only', vrKeyUsage, RunChain(Fake(),
    PEM_LEAF_KEYENCIPHERMENT, [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'intermediate without keyCertSign', vrKeyUsage, RunChain(Fake(),
    PEM_LEAF_UNDER_NOKEYCERTSIGN, [PEM_INT_NOKEYCERTSIGN], [PEM_ROOT_RSA], 'www.example.com',
    FIXTURE_NOW));
end;

procedure TX509PathTests.TestUnknownCriticalExtensions;
begin
  Expect(Self, 'in the leaf', vrUnhandledCriticalExtension, RunChain(Fake(), PEM_LEAF_UNKNOWNCRIT,
    [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'in an intermediate', vrUnhandledCriticalExtension, RunChain(Fake(),
    PEM_LEAF_UNDER_UNKNOWNCRIT, [PEM_INT_UNKNOWNCRIT], [PEM_ROOT_RSA], 'www.example.com',
    FIXTURE_NOW));
  Expect(Self, 'non-critical is ignored', vrOk, RunChain(Fake(), PEM_LEAF_UNKNOWNNONCRIT,
    [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'an anchor''s own extensions are not processed', vrOk, RunChain(Fake(),
    PEM_LEAF_UNDER_UNKNOWNCRIT, [], [PEM_INT_UNKNOWNCRIT], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestIntermediateMustBeCa;
begin
  Expect(Self, 'cA FALSE', vrNotCA, RunChain(Fake(), PEM_LEAF_UNDER_NOTCA, [PEM_INT_NOTCA],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'an end entity used as an anchor for another', vrNotCA, RunChain(Fake(),
    PEM_LEAF_UNDER_NOTCA, [], [PEM_INT_NOTCA], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestPathLenConstraint;
begin
  Expect(Self, 'leaf directly below pathlen:0', vrOk, RunChain(Fake(), PEM_LEAF_UNDER_PATHLEN0,
    [PEM_INT_PATHLEN0], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'a CA below pathlen:0', vrPathLength, RunChain(Fake(), PEM_LEAF_PATHLEN_VIOLATION,
    [PEM_INT_BELOW_PATHLEN0, PEM_INT_PATHLEN0], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'pathlen:0 as the anchor', vrPathLength, RunChain(Fake(),
    PEM_LEAF_PATHLEN_VIOLATION, [PEM_INT_BELOW_PATHLEN0], [PEM_INT_PATHLEN0],
    'www.example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestNameConstraints;
begin
  Expect(Self, 'inside permitted', vrOk, RunChain(Fake(), PEM_LEAF_NC_OK, [PEM_INT_NC],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'one name outside permitted', vrNameConstraints, RunChain(Fake(), PEM_LEAF_NC_OUTSIDE,
    [PEM_INT_NC], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'in the excluded subtree', vrNameConstraints, RunChain(Fake(), PEM_LEAF_NC_EXCLUDED,
    [PEM_INT_NC], [PEM_ROOT_RSA], 'www.bad.example.com', FIXTURE_NOW));
  Expect(Self, 'IP outside 127/8', vrNameConstraints, RunChain(Fake(), PEM_LEAF_NC_IP_OUTSIDE,
    [PEM_INT_NC], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'constraints on the anchor apply too', vrNameConstraints, RunChain(Fake(),
    PEM_LEAF_NC_OUTSIDE, [], [PEM_INT_NC], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestOutOfOrderDuplicateAndExtraCertificates;
var
  V: TChainVerifier;
begin
  Expect(Self, 'extras and duplicates', vrOk, RunChain(Fake(), PEM_LEAF_RSA,
    [PEM_LEAF_P256, PEM_INT_NC, PEM_INT_RSA, PEM_INT_RSA, PEM_ROOT_ED25519, PEM_INT_P256],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'out of order', vrOk, RunChain(Fake(), PEM_LEAF_UNDER_PATHLEN0,
    [PEM_INT_NC, PEM_LEAF_RSA, PEM_INT_P256, PEM_INT_PATHLEN0, PEM_INT_PATHLEN0],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  { the root sent along is ignored: it is not in the store }
  Expect(Self, 'a root sent by the server is not trusted', vrUntrustedRoot, RunChain(Fake(),
    PEM_LEAF_RSA, [PEM_INT_RSA, PEM_ROOT_RSA], [PEM_ROOT_P384], 'www.example.com', FIXTURE_NOW));
  V := TChainVerifier.Create(Store([PEM_ROOT_RSA]), Fake());
  V.SetTime(FIXTURE_NOW);
  Expect(Self, 'a root sent by the server that is also in the store', vrOk,
    V.Verify(Cert(PEM_LEAF_RSA), Certs([PEM_ROOT_RSA, PEM_INT_RSA]), 'www.example.com'));
  AssertEquals('leaf, intermediate, root', 3, V.Chain.Count);
end;

procedure TX509PathTests.TestCrossSignedIntermediate;
var
  V: TChainVerifier;
begin
  { only root 2 trusted: int-rsa (by root 1) must be passed over for the
    cross-signed int-rsa-cross }
  V := TChainVerifier.Create(Store([PEM_ROOT2_RSA]), Fake());
  V.SetTime(FIXTURE_NOW);
  Expect(Self, 'via the cross certificate', vrOk, V.Verify(Cert(PEM_LEAF_RSA),
    Certs([PEM_INT_RSA, PEM_INT_RSA_CROSS]), 'www.example.com'));
  AssertEquals('anchored at root 2', 'Blaise Test Root RSA 2', V.Chain[2].Subject.CommonName());
  Expect(Self, 'without the cross certificate', vrUntrustedRoot, RunChain(Fake(), PEM_LEAF_RSA,
    [PEM_INT_RSA], [PEM_ROOT2_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'both roots, both intermediates', vrOk, RunChain(Fake(), PEM_LEAF_RSA,
    [PEM_INT_RSA_CROSS, PEM_INT_RSA], [PEM_ROOT_RSA, PEM_ROOT2_RSA], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestUntrustedRoots;
var
  V: TChainVerifier;
begin
  Expect(Self, 'empty store', vrUntrustedRoot, RunChain(Fake(), PEM_LEAF_RSA, [PEM_INT_RSA], [],
    'www.example.com', FIXTURE_NOW));
  Expect(Self, 'missing intermediate', vrUntrustedRoot, RunChain(Fake(), PEM_LEAF_RSA, [],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  V := TChainVerifier.Create(Store([PEM_ROOT_RSA]), Fake());
  V.SetTime(FIXTURE_NOW);
  Expect(Self, 'self-signed leaf not in the store', vrUntrustedRoot,
    V.Verify(Cert(PEM_SELFSIGNED), nil, 'www.example.com'));
  AssertContains('says why', 'trust anchor', V.ErrorText);
end;

procedure TX509PathTests.TestPinnedSelfSignedLeaf;
begin
  Expect(Self, 'a self-signed leaf in the store', vrOk, RunChain(Fake(), PEM_SELFSIGNED, [],
    [PEM_SELFSIGNED], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'still name-checked', vrHostnameMismatch, RunChain(Fake(), PEM_SELFSIGNED, [],
    [PEM_SELFSIGNED], 'example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestSha1Refused;
begin
  Expect(Self, 'sha1WithRSAEncryption', vrUnsupportedSignatureAlgorithm, RunChain(Fake(),
    PEM_LEAF_RSA_SHA1, [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestBadSignatureFromVerifier;
var
  F: TFakeSignatureVerifier;
begin
  F := Fake();
  F.BadSignatures.Add(Cert(PEM_INT_RSA).SignatureValue);
  Expect(Self, 'the intermediate''s signature', vrBadSignature, RunChain(F, PEM_LEAF_RSA,
    [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  F := Fake();
  F.BadSignatures.Add(Cert(PEM_LEAF_RSA).SignatureValue);
  Expect(Self, 'the leaf''s signature', vrBadSignature, RunChain(F, PEM_LEAF_RSA,
    [PEM_INT_RSA], [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  { a bad signature on one intermediate, a good path through another }
  F := Fake();
  F.BadSignatures.Add(Cert(PEM_INT_RSA).SignatureValue);
  Expect(Self, 'another path still works', vrOk, RunChain(F, PEM_LEAF_RSA,
    [PEM_INT_RSA, PEM_INT_RSA_CROSS], [PEM_ROOT_RSA, PEM_ROOT2_RSA], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestUnsupportedAlgorithmFromVerifier;
var
  F: TFakeSignatureVerifier;
begin
  F := Fake();
  F.Unsupported.Add(saEd25519);
  Expect(Self, 'no Ed25519', vrUnsupportedSignatureAlgorithm, RunChain(F, PEM_LEAF_ED25519, [],
    [PEM_ROOT_ED25519], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509PathTests.TestSearchIsBounded;
var
  V: TChainVerifier;
  F: TFakeSignatureVerifier;
begin
  V := TChainVerifier.Create(Store([PEM_ROOT_RSA]), Fake());
  V.SetTime(FIXTURE_NOW);
  V.MaxIntermediates := 1;
  Expect(Self, 'two intermediates when one is allowed', vrChainTooLong,
    V.Verify(Cert(PEM_LEAF_PATHLEN_VIOLATION), Certs([PEM_INT_PATHLEN0, PEM_INT_BELOW_PATHLEN0]),
    'www.example.com'));
  F := Fake();
  V := TChainVerifier.Create(Store([PEM_ROOT_P384]), F);
  V.SetTime(FIXTURE_NOW);
  V.MaxSignatureChecks := 1;
  Expect(Self, 'one signature check allowed', vrChainTooLong,
    V.Verify(Cert(PEM_LEAF_RSA), Certs([PEM_INT_RSA, PEM_INT_RSA_CROSS]), 'www.example.com'));
  { two intermediates with the same name and key, neither anchored: the
    search must end }
  F := Fake();
  Expect(Self, 'no anchor for either', vrUntrustedRoot, RunChain(F, PEM_LEAF_RSA,
    [PEM_INT_RSA, PEM_INT_RSA_CROSS, PEM_INT_RSA_EXPIRED], [PEM_ROOT_P384], 'www.example.com', FIXTURE_NOW));
  AssertTrue('a handful of checks', F.Calls <= 4);
end;

procedure TX509PathTests.TestValidateChainFunction;
begin
  Expect(Self, 'leaf first, then the rest', vrOk, ValidateChain(
    Certs([PEM_LEAF_RSA, PEM_INT_RSA]), 'example.com', Store([PEM_ROOT_RSA]), Fake(), FIXTURE_NOW));
  Expect(Self, 'empty chain', vrMalformed, ValidateChain(TList<TCertificate>.Create(),
    'example.com', Store([PEM_ROOT_RSA]), Fake(), FIXTURE_NOW));
end;

{ TX509RealSignatureTests }

procedure TX509RealSignatureTests.SetUp;
begin
  if not OpenSSLVerifierAvailable() then
    Ignore('OpenSSL 3 libcrypto is not available');
end;

function Real: TSignatureVerifier;
begin
  Result := TOpenSSLSignatureVerifier.Create();
end;

procedure TX509RealSignatureTests.TestRsaPkcs1Chains;
begin
  Expect(Self, 'SHA-256', vrOk, RunChain(Real(), PEM_LEAF_RSA, [PEM_INT_RSA], [PEM_ROOT_RSA],
    'www.example.com', FIXTURE_NOW));
  Expect(Self, 'SHA-384', vrOk, RunChain(Real(), PEM_LEAF_RSA_SHA384, [PEM_INT_RSA], [PEM_ROOT_RSA],
    'www.example.com', FIXTURE_NOW));
  Expect(Self, 'SHA-512', vrOk, RunChain(Real(), PEM_LEAF_RSA_SHA512, [PEM_INT_RSA], [PEM_ROOT_RSA],
    'www.example.com', FIXTURE_NOW));
end;

procedure TX509RealSignatureTests.TestRsaPssChains;
begin
  Expect(Self, 'PSS SHA-256 salt 32', vrOk, RunChain(Real(), PEM_LEAF_RSA_PSS, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'PSS SHA-384 salt 48', vrOk, RunChain(Real(), PEM_LEAF_RSA_PSS384, [PEM_INT_RSA],
    [PEM_ROOT_RSA], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509RealSignatureTests.TestEcdsaChains;
begin
  Expect(Self, 'P-256 leaf, P-384 root', vrOk, RunChain(Real(), PEM_LEAF_P256, [PEM_INT_P256],
    [PEM_ROOT_P384], 'www.example.com', FIXTURE_NOW));
  Expect(Self, 'P-384 leaf', vrOk, RunChain(Real(), PEM_LEAF_P384, [PEM_INT_P256],
    [PEM_ROOT_P384], 'www.example.com', FIXTURE_NOW));
end;

procedure TX509RealSignatureTests.TestEd25519Chain;
begin
  Expect(Self, 'Ed25519', vrOk, RunChain(Real(), PEM_LEAF_ED25519, [], [PEM_ROOT_ED25519],
    'www.example.com', FIXTURE_NOW));
end;

procedure TX509RealSignatureTests.TestCrossSignedPath;
begin
  Expect(Self, 'root 2 via the cross certificate', vrOk, RunChain(Real(), PEM_LEAF_RSA,
    [PEM_INT_RSA, PEM_INT_RSA_CROSS], [PEM_ROOT2_RSA], 'www.example.com', FIXTURE_NOW));
end;

{ The certificate with one byte of its DER changed at AOffset from the
  start (negative: from the end), re-parsed. }
function Tampered(const APem: string; AOffset: Int): TCertificate;
var
  Der: string;
  P: Int;
begin
  Der := Cert(APem).RawDer;
  P := AOffset;
  if P < 0 then
    P := Length(Der) + P;
  Der[P] := Chr(Byte(Der[P]) xor $01);
  Result := ParseCertificate(Der);
end;

procedure TX509RealSignatureTests.TestTamperedTbsFails;
var
  V: TChainVerifier;
  C: TCertificate;
begin
  { a byte of the leaf's public key, inside tbsCertificate }
  C := Cert(PEM_LEAF_P256);
  V := TChainVerifier.Create(Store([PEM_ROOT_P384]), Real());
  V.SetTime(FIXTURE_NOW);
  Expect(Self, 'ECDSA', vrBadSignature, V.Verify(Tampered(PEM_LEAF_P256,
    Pos(C.PublicKey.EcPoint, C.RawDer) + 10), Certs([PEM_INT_P256]), 'www.example.com'));
  C := Cert(PEM_LEAF_RSA);
  V := TChainVerifier.Create(Store([PEM_ROOT_RSA]), Real());
  V.SetTime(FIXTURE_NOW);
  Expect(Self, 'RSA', vrBadSignature, V.Verify(Tampered(PEM_LEAF_RSA,
    Pos(C.PublicKey.RsaModulus, C.RawDer) + 100), Certs([PEM_INT_RSA]), 'www.example.com'));
end;

procedure TX509RealSignatureTests.TestTamperedSignatureFails;
var
  V: TChainVerifier;
begin
  V := TChainVerifier.Create(Store([PEM_ROOT_ED25519]), Real());
  V.SetTime(FIXTURE_NOW);
  Expect(Self, 'Ed25519', vrBadSignature, V.Verify(Tampered(PEM_LEAF_ED25519, -1), nil,
    'www.example.com'));
  V := TChainVerifier.Create(Store([PEM_ROOT_RSA]), Real());
  V.SetTime(FIXTURE_NOW);
  Expect(Self, 'RSA-PSS', vrBadSignature, V.Verify(Tampered(PEM_LEAF_RSA_PSS, -1),
    Certs([PEM_INT_RSA]), 'www.example.com'));
end;

procedure TX509RealSignatureTests.TestWrongIssuerKeyFails;
begin
  { int-rsa-impostor has int-rsa's name, a valid root signature, and
    another key: the leaf's signature does not verify with it }
  Expect(Self, 'an issuer with the right name and the wrong key', vrBadSignature,
    RunChain(Real(), PEM_LEAF_RSA, [PEM_INT_RSA_IMPOSTOR], [PEM_ROOT_RSA], 'www.example.com',
    FIXTURE_NOW));
  Expect(Self, 'the real intermediate sent as well', vrOk,
    RunChain(Real(), PEM_LEAF_RSA, [PEM_INT_RSA_IMPOSTOR, PEM_INT_RSA], [PEM_ROOT_RSA],
    'www.example.com', FIXTURE_NOW));
end;

{ THostnameTests }

procedure THostnameTests.TestExactNames;
begin
  AssertTrue('same', MatchDnsName('www.example.com', 'www.example.com'));
  AssertTrue('case-insensitive', MatchDnsName('WWW.Example.COM', 'www.example.com'));
  AssertTrue('host with a trailing dot', MatchDnsName('www.example.com', 'www.example.com.'));
  AssertTrue('pattern with a trailing dot', MatchDnsName('www.example.com.', 'www.example.com'));
  AssertFalse('different', MatchDnsName('www.example.com', 'example.com'));
  AssertFalse('suffix is not a match', MatchDnsName('example.com', 'www.example.com'));
  AssertFalse('empty pattern', MatchDnsName('', 'example.com'));
  AssertTrue('A-labels compare as ASCII', MatchDnsName('xn--bcher-kva.example', 'XN--BCHER-KVA.example'));
end;

procedure THostnameTests.TestWildcards;
begin
  { RFC 6125 6.4.3, RFC 9110 4.3.4 }
  AssertTrue('one left-most label', MatchDnsName('*.example.com', 'www.example.com'));
  AssertTrue('an A-label under a wildcard', MatchDnsName('*.example.com', 'xn--bcher-kva.example.com'));
  AssertFalse('not the base domain', MatchDnsName('*.example.com', 'example.com'));
  AssertFalse('not two labels', MatchDnsName('*.example.com', 'a.b.example.com'));
  AssertFalse('partial label w*', MatchDnsName('w*.example.com', 'www.example.com'));
  AssertFalse('partial label *w', MatchDnsName('*w.example.com', 'www.example.com'));
  AssertFalse('partial label inside', MatchDnsName('f*o.example.com', 'foo.example.com'));
  AssertFalse('not left-most', MatchDnsName('www.*.example.com', 'www.a.example.com'));
  AssertFalse('two wildcards', MatchDnsName('*.*.example.com', 'a.b.example.com'));
  AssertFalse('*.com (one label after the wildcard)', MatchDnsName('*.com', 'example.com'));
  AssertFalse('* alone', MatchDnsName('*', 'example'));
  AssertFalse('*. alone', MatchDnsName('*.', 'example.'));
  AssertFalse('empty left label', MatchDnsName('*.example.com', '.example.com'));
  AssertFalse('xn-- partial wildcard', MatchDnsName('xn--*.example.com', 'xn--bcher-kva.example.com'));
end;

function IpOf(const S: string): string;
begin
  if not ParseIpAddress(S, Result) then
    Result := 'invalid';
end;

procedure THostnameTests.TestIpAddressParsing;
begin
  AssertEquals('IPv4', Chr(127) + Chr(0) + Chr(0) + Chr(1), IpOf('127.0.0.1'));
  AssertEquals('255', Chr(255) + Chr(255) + Chr(255) + Chr(255), IpOf('255.255.255.255'));
  AssertEquals('256', 'invalid', IpOf('256.0.0.1'));
  AssertEquals('three parts', 'invalid', IpOf('1.2.3'));
  AssertEquals('five parts', 'invalid', IpOf('1.2.3.4.5'));
  AssertEquals('leading zero', 'invalid', IpOf('01.2.3.4'));
  AssertEquals('empty part', 'invalid', IpOf('1..3.4'));
  AssertEquals('a name', 'invalid', IpOf('example.com'));
  AssertEquals('::1', 16, Length(IpOf('::1')));
  AssertEquals('::1 last octet', 1, Byte(IpOf('::1')[15]));
  AssertEquals('[::1]', IpOf('::1'), IpOf('[::1]'));
  AssertEquals('full form', IpOf('::1'), IpOf('0:0:0:0:0:0:0:1'));
  AssertEquals('::', 16, Length(IpOf('::')));
  AssertEquals('2001:db8::', Chr($20) + Chr($01) + Chr($0D) + Chr($B8),
    Copy(IpOf('2001:DB8::'), 0, 4));
  AssertEquals('embedded IPv4', Chr(192) + Chr(0) + Chr(2) + Chr(1),
    Copy(IpOf('::ffff:192.0.2.1'), 12, 4));
  AssertEquals('two gaps', 'invalid', IpOf('1::2::3'));
  AssertEquals('nine groups', 'invalid', IpOf('1:2:3:4:5:6:7:8:9'));
  AssertEquals('seven groups', 'invalid', IpOf('1:2:3:4:5:6:7'));
  AssertEquals('five hex digits', 'invalid', IpOf('12345::'));
  AssertEquals('zone id', 'invalid', IpOf('fe80::1%en0'));
  AssertEquals('trailing colon', 'invalid', IpOf('1:2:3:4:5:6:7:'));
end;

procedure THostnameTests.TestIpAddressesMatchOnlyIpSans;
var
  C: TCertificate;
begin
  C := Cert(PEM_LEAF_RSA);
  Expect(Self, '127.0.0.1', vrOk, CheckHostname(C, '127.0.0.1'));
  Expect(Self, '::1', vrOk, CheckHostname(C, '0:0::1'));
  Expect(Self, '127.0.0.2', vrHostnameMismatch, CheckHostname(C, '127.0.0.2'));
  Expect(Self, 'an IP never matches a dNSName', vrHostnameMismatch,
    CheckHostname(Cert(PEM_LEAF_WILDCARD), '127.0.0.1'));
end;

procedure THostnameTests.TestInvalidAndInternationalNames;
var
  C: TCertificate;
begin
  C := Cert(PEM_LEAF_RSA);
  Expect(Self, 'U-label', vrInvalidHostname, CheckHostname(C, 'b' + Chr($C3) + Chr($BC) + 'cher.example'));
  Expect(Self, 'empty', vrInvalidHostname, CheckHostname(C, ''));
  Expect(Self, 'empty label', vrInvalidHostname, CheckHostname(C, 'www..example.com'));
  Expect(Self, 'space', vrInvalidHostname, CheckHostname(C, 'www example.com'));
  Expect(Self, 'a wildcard in the host', vrInvalidHostname, CheckHostname(C, '*.example.com'));
  Expect(Self, 'upper case host', vrOk, CheckHostname(C, 'WWW.EXAMPLE.COM'));
  Expect(Self, 'trailing dot', vrOk, CheckHostname(C, 'example.com.'));
end;

procedure THostnameTests.TestNoCommonNameFallback;
begin
  Expect(Self, 'the CN is www.example.com', vrHostnameMismatch,
    CheckHostname(Cert(PEM_LEAF_NOSAN), 'www.example.com'));
end;

initialization
  RegisterTest(TX509PathTests);
  RegisterTest(TX509RealSignatureTests);
  RegisterTest(THostnameTests);
end.
