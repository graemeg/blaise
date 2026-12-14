{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.X509.Trust and the per-OS loaders: the in-memory
  store, PEM, DER, file and hashed-directory loading against a scratch
  directory, the candidate-path search, and each system loader on the
  system it is for (it is skipped elsewhere; the Windows one only when the
  ROOT store genuinely cannot be opened).  Self-registers via the
  initialization section. }

unit X509.Trust.Tests;

interface

uses
  blaise.testing, SysUtils, Generics.Collections, IO.Files, Security.X509,
  Security.X509.Trust, Security.X509.Trust.Linux, Security.X509.Trust.FreeBSD,
  Security.X509.Trust.MacOS, Security.X509.Trust.Windows,
  Security.X509.Trust.System, Security.X509.Verify, X509.Fixtures,
  X509.TestVerifiers;

type
  TTrustStoreTests = class(TTestCase)
  private
    FRoot: string;
  protected
    procedure SetUp; override;
    procedure TearDown; override;
  published
    procedure TestAddKeepsOneCopy;
    procedure TestFindIssuersBySubject;
    procedure TestAddPemStrictAndSkipping;
    procedure TestPemBundleStore;
    procedure TestAddFilePemAndDer;
    procedure TestAddDirectoryHashedLayout;
    procedure TestCandidatePaths;
    procedure TestNothingFoundRaises;
  end;

  TSystemTrustStoreTests = class(TTestCase)
  published
    procedure TestLinuxLoader;
    procedure TestFreeBSDLoader;
    procedure TestMacOSLoader;
    procedure TestWindowsLoader;
    procedure TestSystemStore;
  end;

implementation

const
  BAD_PEM = '-----BEGIN CERTIFICATE-----' + #10 + 'MAA=' + #10 + '-----END CERTIFICATE-----' + #10;

{ TTrustStoreTests }

procedure TTrustStoreTests.SetUp;
begin
  FRoot := ExcludeTrailingPathDelimiter(GetTempDir()) + DirectorySeparator +
    'blaise-x509trust-' + IntToStr(GetProcessID());
  if DirectoryExists(FRoot) then
    DeleteTree(FRoot);
  ForceDirectories(FRoot + '/certs');
end;

procedure TTrustStoreTests.TearDown;
begin
  if DirectoryExists(FRoot) then
    DeleteTree(FRoot);
end;

procedure TTrustStoreTests.TestAddKeepsOneCopy;
var
  S: TTrustStore;
begin
  S := TTrustStore.Create();
  AssertTrue('first', S.Add(Cert(PEM_ROOT_RSA)));
  AssertFalse('the same certificate again', S.Add(Cert(PEM_ROOT_RSA)));
  AssertTrue('another', S.Add(Cert(PEM_ROOT_P384)));
  AssertEquals('two anchors', 2, S.Count());
  AssertTrue('contains', S.Contains(Cert(PEM_ROOT_RSA)));
  AssertFalse('not the intermediate', S.Contains(Cert(PEM_INT_RSA)));
end;

procedure TTrustStoreTests.TestFindIssuersBySubject;
var
  S: TTrustStore;
  L: TList<TCertificate>;
begin
  S := TTrustStore.Create();
  S.Add(Cert(PEM_ROOT_RSA));
  S.Add(Cert(PEM_ROOT2_RSA));
  S.Add(Cert(PEM_INT_RSA));
  L := S.FindIssuers(Cert(PEM_INT_RSA));
  AssertEquals('one issuer of int-rsa', 1, L.Count);
  AssertEquals('root 1', 'Blaise Test Root RSA', L[0].Subject.CommonName());
  AssertEquals('one issuer of the leaf', 1, S.FindIssuers(Cert(PEM_LEAF_RSA)).Count);
  AssertEquals('none for Ed25519', 0, S.FindIssuers(Cert(PEM_LEAF_ED25519)).Count);
end;

procedure TTrustStoreTests.TestAddPemStrictAndSkipping;
var
  S: TTrustStore;
  Raised: Boolean;
begin
  S := TTrustStore.Create();
  Raised := False;
  try
    S.AddPem(PEM_ROOT_RSA + BAD_PEM);
  except
    on E: EX509Error do
      Raised := True;
  end;
  AssertTrue('strict by default', Raised);
  S := TTrustStore.Create();
  AssertEquals('two good ones added', 2, S.AddPem(PEM_ROOT_RSA + BAD_PEM + PEM_ROOT_P384 + PEM_ROOT_RSA, True));
  AssertEquals('one skipped', 1, S.SkippedCount);
end;

procedure TTrustStoreTests.TestPemBundleStore;
var
  S: TPemBundleTrustStore;
  V: TChainVerifier;
begin
  S := TPemBundleTrustStore.Create(PEM_ROOT_RSA + PEM_ROOT_P384 + PEM_ROOT_ED25519);
  AssertEquals('three', 3, S.Count());
  V := TChainVerifier.Create(S, TFakeSignatureVerifier.Create());
  V.SetTime(FIXTURE_NOW);
  AssertEquals('validates against it', VerifyResultName(vrOk),
    VerifyResultName(V.Verify(Cert(PEM_LEAF_P256), Certs([PEM_INT_P256]), 'www.example.com')));
end;

procedure TTrustStoreTests.TestAddFilePemAndDer;
var
  S: TTrustStore;
begin
  WriteFile(FRoot + '/bundle.pem', PEM_ROOT_RSA + PEM_ROOT_P384);
  WriteFile(FRoot + '/leaf.der', LEAF_RSA_DER);
  S := TTrustStore.Create();
  AssertEquals('PEM bundle', 2, S.AddFile(FRoot + '/bundle.pem'));
  AssertEquals('DER', 1, S.AddFile(FRoot + '/leaf.der'));
  AssertEquals('DER again', 0, S.AddFile(FRoot + '/leaf.der'));
  AssertEquals('from file', 2, TPemBundleTrustStore.CreateFromFile(FRoot + '/bundle.pem').Count());
end;

procedure TTrustStoreTests.TestAddDirectoryHashedLayout;
var
  S: TTrustStore;
begin
  { the OpenSSL c_rehash layout: files plus hash-named links to them }
  WriteFile(FRoot + '/certs/root-rsa.pem', PEM_ROOT_RSA);
  WriteFile(FRoot + '/certs/root-p384.crt', PEM_ROOT_P384);
  WriteFile(FRoot + '/certs/leaf.der', LEAF_RSA_DER);
  WriteFile(FRoot + '/certs/README', 'not a certificate');
  WriteFile(FRoot + '/certs/broken.pem', BAD_PEM);
  CreateSymlink('root-rsa.pem', FRoot + '/certs/5ad8a5d6.0');
  ForceDirectories(FRoot + '/certs/subdir');
  S := TTrustStore.Create();
  AssertEquals('three distinct certificates', 3, S.AddDirectory(FRoot + '/certs'));
  AssertEquals('the broken one skipped', 1, S.SkippedCount);
end;

procedure TTrustStoreTests.TestCandidatePaths;
var
  S: TTrustStore;
begin
  WriteFile(FRoot + '/second.pem', PEM_ROOT_P384);
  WriteFile(FRoot + '/third.pem', PEM_ROOT_RSA);
  WriteFile(FRoot + '/certs/a.pem', PEM_ROOT_ED25519);
  S := LoadTrustStoreFromPaths([FRoot + '/missing.pem', FRoot + '/second.pem',
    FRoot + '/third.pem'], [FRoot + '/certs'], False);
  AssertEquals('only the first file found', 1, S.Count());
  AssertEquals('source', FRoot + '/second.pem', S.Source);
  S := LoadTrustStoreFromPaths([FRoot + '/missing.pem'], [FRoot + '/nodir', FRoot + '/certs'], False);
  AssertEquals('the directory when no file', 1, S.Count());
  AssertEquals('Ed25519 root', 'Blaise Test Root Ed25519', S.Anchors()[0].Subject.CommonName());
end;

procedure TTrustStoreTests.TestNothingFoundRaises;
var
  Raised: Boolean;
begin
  WriteFile(FRoot + '/empty.pem', 'no certificates here');
  Raised := False;
  try
    LoadTrustStoreFromPaths([FRoot + '/empty.pem', FRoot + '/missing.pem'],
      [FRoot + '/nodir'], False);
  except
    on E: ETrustStoreError do
      Raised := True;
  end;
  AssertTrue('ETrustStoreError', Raised);
end;

{ TSystemTrustStoreTests }

{ A loaded system store: at least AMinCount anchors, and ISRG Root X1
  (Let's Encrypt) among them when ARequireIsrg, as every current system
  bundle carries it. }
procedure CheckSystemStore(ATest: TTestCase; AStore: TTrustStore; AMinCount: Int;
  ARequireIsrg: Boolean);
var
  I: Int;
  Found: Boolean;
begin
  ATest.AssertTrue(Format('%d anchors from %s', [AStore.Count(), AStore.Source]), AStore.Count() >= AMinCount);
  Found := False;
  for I := 0 to AStore.Count() - 1 do
    if AStore.Anchors()[I].Subject.CommonName() = 'ISRG Root X1' then
      Found := True;
  if ARequireIsrg then
    ATest.AssertTrue('ISRG Root X1 is among them', Found);
  ATest.AssertFalse('the test root is not', AStore.Contains(Cert(PEM_ROOT_RSA)));
end;

procedure TSystemTrustStoreTests.TestLinuxLoader;
begin
  {$IFDEF LINUX}
  CheckSystemStore(Self, LoadLinuxTrustStore(), 50, True);
  {$ELSE}
  Ignore('the Linux loader is tested on Linux');
  {$ENDIF}
end;

procedure TSystemTrustStoreTests.TestFreeBSDLoader;
begin
  {$IFDEF FREEBSD}
  CheckSystemStore(Self, LoadFreeBSDTrustStore(), 50, True);
  {$ELSE}
  Ignore('the FreeBSD loader is tested on FreeBSD');
  {$ENDIF}
end;

procedure TSystemTrustStoreTests.TestMacOSLoader;
begin
  {$IFDEF DARWIN}
  CheckSystemStore(Self, LoadMacOSTrustStore(), 50, True);
  {$ELSE}
  Ignore('the macOS loader is tested on macOS');
  {$ENDIF}
end;

procedure TSystemTrustStoreTests.TestWindowsLoader;
var
  Raised: Boolean;
begin
  {$IFDEF WINDOWS}
  { Windows ships a few roots and fetches the rest from Windows Update on
    demand: a fresh installation holds about 20, and ISRG Root X1 may not
    be among them }
  CheckSystemStore(Self, LoadWindowsTrustStore('ROOT'), 10, False);
  {$ELSE}
  Raised := False;
  try
    LoadWindowsTrustStore('ROOT');
  except
    on E: ETrustStoreError do
      Raised := True;
  end;
  AssertTrue('raises off Windows', Raised);
  {$ENDIF}
end;

procedure TSystemTrustStoreTests.TestSystemStore;
var
  S: TTrustStore;
begin
  S := LoadSystemTrustStore();
  AssertTrue('loaded', S.Count() > 0);
  AssertEquals('no certificate skipped', 0, S.SkippedCount);
end;

initialization
  RegisterTest(TTrustStoreTests);
  RegisterTest(TSystemTrustStoreTests);
end.
