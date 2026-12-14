{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Tls13.Server, the TLS 1.3 server handshake engine,
  and the server codecs of Security.Tls13.Handshake.

  Offline.  The builders are checked against RFC 8448's bytes; RFC 8448's
  section 3 and 7 server flights come out byte for byte with the trace's
  random, x25519 key, EncryptedExtensions body, RSA key and PSS salt; the
  Blaise client and server then run against each other through memory
  for every suite and key type, with HelloRetryRequest, ALPN, KeyUpdate,
  close_notify, rejected 0-RTT records and tampering.  Each ClientHello
  fault of the design's validation table asserts the alert the server
  sent. }

unit Tls13.Server.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Generics.Collections, Security.Crypto, Security.X509,
  Security.X509.Verify, Security.X509.Trust, Security.X25519, Security.Rsa,
  Security.PrivateKey, Security.Tls13.Record, Security.Tls13.Handshake, Security.Tls13.Engine,
  Security.Tls13.Client, Security.Tls13.Server, CipherTest.Support, Tls13.Rfc8448;

type
  TTls13ServerTests = class(TTestCase)
  private
    function RsaCredentials: TTls13ServerCredentials;
    function Ed25519Credentials: TTls13ServerCredentials;
    function Rfc8448Credentials: TTls13ServerCredentials;
    function ServerAlertFor(const AMessage: string): Int;
    procedure CheckRfc8448Server(const AChRecord, AServerHello, APayload, AServerPrivate,
      ASalt, AExpected, AClientRecords, AAppRecord, AAppPayload: string);
    procedure CheckMatrix(ACreds: TTls13ServerCredentials; ASuite: Int; const ATag: string);
  published
    { BuildServerHello reproduces RFC 8448's section 3 ServerHello;
      BuildHelloRetryRequest, BuildEncryptedExtensions (with and without
      ALPN) match hand-built bytes; BuildCertificate and
      BuildCertificateVerify reproduce the section 3 messages. }
    procedure TestBuilders;
    { ParseClientHello reads RFC 8448's section 3 ClientHello. }
    procedure TestParseClientHello_Rfc8448;
    { Framing faults are decode_error: trailing bytes, a repeated
      extension, malformed lists, a malformed server_name, an oversized
      message; a ClientHello cut at every offset raises ETlsAlert and
      nothing else, and the engine answers each with an alert. }
    procedure TestParseClientHello_Malformed;
    { One ClientHello per row of the design's validation table, each with
      the alert the server sends. }
    procedure TestClientHello_ValidationTable;
    { RFC 8448 section 3 from the server side: ServerHello and the
      encrypted flight byte for byte, then the client's Finished,
      application data and close_notify. }
    procedure TestRfc8448_Section3_Server;
    { RFC 8448 section 7 (compatibility mode): the change_cipher_spec
      after the ServerHello, and the client's dropped. }
    procedure TestRfc8448_Section7_Server;
    { The Blaise client against the server: each suite with an RSA, a
      P-256 and an Ed25519 key, the chain verified, data both ways. }
    procedure TestEngineMatrix;
    { The client's suite order decides unless PreferServerCiphers. }
    procedure TestSuitePreference;
    { ALPN: the server's first protocol the client offers; none in common
      is no_application_protocol; no server list ignores the offer. }
    procedure TestAlpn;
    { KeyUpdate both ways with update_requested, then data; close_notify
      ends the stream. }
    procedure TestKeyUpdateAndClose;
    { The whole exchange with every byte fed on its own. }
    procedure TestByteAtATime;
    { A ClientHello with no x25519 share gets a HelloRetryRequest (with a
      change_cipher_spec in compatibility mode); the second ClientHello
      completes the flight; its faults are illegal_parameter. }
    procedure TestHelloRetryRequest;
    { Records that fail under the client handshake key are skipped when
      early data was offered, up to MaxSkippedEarlyData; beyond the limit,
      or without the offer, bad_record_mac. }
    procedure TestRejectedEarlyData;
    { A flipped bit in the server flight or the client's Finished: the
      receiver sends bad_record_mac.  Write before the handshake raises. }
    procedure TestTampering;
    { The credentials refuse a key that does not match the certificate,
      an RSA key below the floor and an empty chain; SelectScheme follows
      the key's candidates; LoadFromFiles names the file. }
    procedure TestCredentials;
  end;

implementation

const
  RSA_CERT_PEM = {$EMBEDSTR '../resources/privatekey/rsa-cert.pem'};
  RSA_KEY_PEM = {$EMBEDSTR '../resources/privatekey/rsa-pkcs8.pem'};
  ED25519_CERT_PEM = {$EMBEDSTR '../resources/privatekey/ed25519-cert.pem'};
  ED25519_KEY_PEM = {$EMBEDSTR '../resources/privatekey/ed25519-pkcs8.pem'};
  P256_CERT_PEM = {$EMBEDSTR '../resources/privatekey/p256-cert.pem'};
  P256_KEY_PEM = {$EMBEDSTR '../resources/privatekey/p256-pkcs8.pem'};
  P384_CERT_PEM = {$EMBEDSTR '../resources/privatekey/p384-cert.pem'};
  P384_KEY_PEM = {$EMBEDSTR '../resources/privatekey/p384-pkcs8.pem'};

  { a fixed client x25519 private key for hand-built ClientHellos }
  CLIENT_PRIVATE = '77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a';

{ ---- helpers ---- }

function Creds(const ACertPem, AKeyPem: string; AMinBits: Int = RSA_MIN_MODULUS_BITS): TTls13ServerCredentials;
var
  Key: TPrivateKeyInfo;
begin
  Key := ParsePrivateKeyPem(AKeyPem);
  Result := TTls13ServerCredentials.Create(ParsePemCertificates(ACertPem), Key, AMinBits);
  Key.Free();
end;

function TTls13ServerTests.RsaCredentials: TTls13ServerCredentials;
begin
  Result := Creds(RSA_CERT_PEM, RSA_KEY_PEM);
end;

function TTls13ServerTests.Ed25519Credentials: TTls13ServerCredentials;
begin
  Result := Creds(ED25519_CERT_PEM, ED25519_KEY_PEM);
end;

{ The RFC 8448 section 3 Certificate message (from the server's flight). }
function Rfc8448CertificateMessage: string;
var
  Payload: string;
begin
  Payload := UnHex(S3_SERVER_HS_PAYLOAD);
  { EncryptedExtensions is the first 40 bytes; Certificate follows }
  Result := Copy(Payload, 40, 4 + $1b9);
end;

function Rfc8448Key: TPrivateKeyInfo;
begin
  Result := TPrivateKeyInfo.Create();
  Result.Algorithm := pkRsa;
  Result.RsaModulus := UnHex(RFC8448_RSA_MODULUS);
  Result.RsaPublicExponent := UnHex(RFC8448_RSA_PUBLIC_EXPONENT);
  Result.RsaPrivateExponent := UnHex(RFC8448_RSA_PRIVATE_EXPONENT);
  Result.RsaPrime1 := UnHex(RFC8448_RSA_PRIME1);
  Result.RsaPrime2 := UnHex(RFC8448_RSA_PRIME2);
  Result.RsaExponent1 := UnHex(RFC8448_RSA_EXPONENT1);
  Result.RsaExponent2 := UnHex(RFC8448_RSA_EXPONENT2);
  Result.RsaCoefficient := UnHex(RFC8448_RSA_COEFFICIENT);
end;

function Rfc8448Chain: TList<TCertificate>;
var
  Msg: TTls13CertificateMessage;
  Body: string;
begin
  Body := Rfc8448CertificateMessage();
  Msg := ParseCertificateMessage(Copy(Body, 4, Length(Body) - 4));
  Result := TList<TCertificate>.Create();
  Result.Add(ParseCertificate(Msg.Certificates[0]));
end;

function TTls13ServerTests.Rfc8448Credentials: TTls13ServerCredentials;
begin
  Result := TTls13ServerCredentials.Create(Rfc8448Chain(), Rfc8448Key(), 1024);
end;

{ ClientHello extensions }

function ExtVersions(const AVersions: array of Int): string;
var
  I: Int;
  L: string;
begin
  L := '';
  for I := 0 to High(AVersions) do
    L := L + TlsU16(AVersions[I]);
  Result := TlsExtensionBytes(TLS_EXT_SUPPORTED_VERSIONS, TlsVector8(L));
end;

function ExtGroups(const AGroups: array of Int): string;
var
  I: Int;
  L: string;
begin
  L := '';
  for I := 0 to High(AGroups) do
    L := L + TlsU16(AGroups[I]);
  Result := TlsExtensionBytes(TLS_EXT_SUPPORTED_GROUPS, TlsVector16(L));
end;

function ClientPublic: string;
var
  K: TX25519KeyPair;
begin
  K := TX25519KeyPair.CreateFromPrivateKey(UnHex(CLIENT_PRIVATE));
  Result := K.PublicKey;
  K.Free();
end;

{ key_share with one entry per (group, bytes) pair given as AEntries }
function ExtKeyShare(const AEntries: string): string;
begin
  Result := TlsExtensionBytes(TLS_EXT_KEY_SHARE, TlsVector16(AEntries));
end;

function ShareEntry(AGroup: Int; const AKey: string): string;
begin
  Result := TlsU16(AGroup) + TlsVector16(AKey);
end;

function ExtSigAlgs(const ASchemes: array of Int): string;
var
  I: Int;
  L: string;
begin
  L := '';
  for I := 0 to High(ASchemes) do
    L := L + TlsU16(ASchemes[I]);
  Result := TlsExtensionBytes(TLS_EXT_SIGNATURE_ALGORITHMS, TlsVector16(L));
end;

function ExtAlpn(const AProtocols: array of string): string;
var
  I: Int;
  L: string;
begin
  L := '';
  for I := 0 to High(AProtocols) do
    L := L + TlsVector8(AProtocols[I]);
  Result := TlsExtensionBytes(TLS_EXT_ALPN, TlsVector16(L));
end;

{ supported_versions, supported_groups, key_share, signature_algorithms:
  a minimal good TLS 1.3 offer for an Ed25519 or RSA server }
function GoodExts: string;
begin
  Result := ExtVersions([TLS_VERSION_13]) + ExtGroups([TLS_GROUP_X25519]) +
    ExtKeyShare(ShareEntry(TLS_GROUP_X25519, ClientPublic())) +
    ExtSigAlgs([TLS_SIG_ED25519, TLS_SIG_RSA_PSS_RSAE_SHA256]);
end;

function ClientHelloWith(AVersion: Int; const ASessionId: string; const ASuites: array of Int;
  const ACompression, AExts: string): string;
var
  I: Int;
  Suites: string;
begin
  Suites := '';
  for I := 0 to High(ASuites) do
    Suites := Suites + TlsU16(ASuites[I]);
  Result := TlsHandshakeMessage(TLS_HS_CLIENT_HELLO, TlsU16(AVersion) + DupeString('R', 32) +
    TlsVector8(ASessionId) + TlsVector16(Suites) + TlsVector8(ACompression) + TlsVector16(AExts));
end;

function SimpleHello(const AExts: string): string;
begin
  Result := ClientHelloWith(TLS_VERSION_12, '', [TLS_AES_128_GCM_SHA256], Chr(0), AExts);
end;

{ The alert an Ed25519 server sends for the ClientHello AMessage, -1 when
  it accepts it. }
function TTls13ServerTests.ServerAlertFor(const AMessage: string): Int;
var
  S: TTls13ServerEngine;
begin
  S := TTls13ServerEngine.Create(TTls13ServerOptions.Create(Self.Ed25519Credentials()));
  S.FeedCiphertext(TlsPlaintextRecords(TLS_CT_HANDSHAKE, AMessage, $0301));
  try
    S.Handshake();
  except
    on E: ETlsAlert do
      ;
  end;
  Result := S.SentAlert;
end;

{ A client engine trusting ACreds' leaf, for localhost. }
function NewClient(ACreds: TTls13ServerCredentials): TTls13ClientEngine;
var
  Opts: TTls13ClientOptions;
  Trust: TTrustStore;
begin
  Opts := TTls13ClientOptions.Create();
  Opts.HostName := 'localhost';
  Trust := TTrustStore.Create();
  Trust.Add(ACreds.Leaf);
  Opts.TrustStore := Trust;
  Result := TTls13ClientEngine.Create(Opts);
end;

{ AHello (a whole ClientHello) with AExt appended to its extensions. }
function AppendExtension(const AHello, AExt: string): string;
var
  R: TTlsReader;
  Head, Exts: string;
begin
  R := TTlsReader.Create(Copy(AHello, 4, Length(AHello) - 4), 'ClientHello');
  Head := R.Bytes(2 + 32);
  Head := Head + TlsVector8(R.Vector8());
  Head := Head + TlsVector16(R.Vector16());
  Head := Head + TlsVector8(R.Vector8());
  Exts := R.Vector16();
  Result := TlsHandshakeMessage(TLS_HS_CLIENT_HELLO, Head + TlsVector16(Exts + AExt));
end;

{ The production ClientHello with the suite list narrowed to ASuite (0
  keeps all three) and, with AEarlyData, an early_data extension; the
  matching private key goes into AOpts. }
procedure NarrowSuites(AOpts: TTls13ClientOptions; ASuite: Int; AEarlyData: Boolean);
var
  Offer: TTls13Offer;
  Hello: string;
begin
  AOpts.TestX25519PrivateKey := UnHex(CLIENT_PRIVATE);
  Offer := NewTls13Offer(DupeString('c', 32), DupeString('s', 32), AOpts.HostName,
    ClientPublic(), AOpts.Alpn);
  if ASuite <> 0 then
  begin
    Offer.CipherSuites.Clear();
    Offer.CipherSuites.Add(ASuite);
  end;
  Hello := BuildClientHello(Offer, '');
  if AEarlyData then
    Hello := AppendExtension(Hello, TlsExtensionBytes(TLS_EXT_EARLY_DATA, ''));
  AOpts.TestClientHello := Hello;
end;

{ Moves bytes until both sides are connected (or one raises). }
procedure Exchange(C: TTls13ClientEngine; S: TTls13ServerEngine);
var
  I: Int;
begin
  for I := 0 to 10 do
  begin
    if not C.Connected() then
      C.Handshake();
    S.FeedCiphertext(C.TakeCiphertext());
    if not S.Connected() then
      S.Handshake();
    C.FeedCiphertext(S.TakeCiphertext());
    if C.Connected() and S.Connected() then
      Exit;
  end;
end;

{ ---- builders and parser ---- }

procedure TTls13ServerTests.TestBuilders;
var
  Sh, Random, Pub, Payload, Cm, Cv, Body: string;
  Msg: TTls13CertificateMessage;
  Scheme: Int;
  Sig: string;
begin
  Sh := UnHex(S3_SERVER_HELLO);
  Random := Copy(Sh, 6, 32);
  Pub := Copy(Sh, Length(Sh) - 6 - 32, 32);
  AssertEquals('RFC 8448 3 ServerHello', S3_SERVER_HELLO,
    ToHex(BuildServerHello(Random, '', TLS_AES_128_GCM_SHA256, Pub)));
  AssertEquals('HelloRetryRequest', '020000340303' + ToHex(TlsHelloRetryRandom()) +
    '00130100000c00330002001d002b00020304',
    ToHex(BuildHelloRetryRequest('', TLS_AES_128_GCM_SHA256, TLS_GROUP_X25519)));
  AssertEquals('HelloRetryRequest with session id', '020000380303' + ToHex(TlsHelloRetryRandom()) +
    '0401020304130200000c00330002001d002b00020304',
    ToHex(BuildHelloRetryRequest(UnHex('01020304'), TLS_AES_256_GCM_SHA384, TLS_GROUP_X25519)));
  AssertEquals('EncryptedExtensions, none', '080000020000', ToHex(BuildEncryptedExtensions('')));
  AssertEquals('EncryptedExtensions, ALPN h2', '0800000b000900100005000302' + '6832',
    ToHex(BuildEncryptedExtensions('h2')));
  Payload := UnHex(S3_SERVER_HS_PAYLOAD);
  Cm := Rfc8448CertificateMessage();
  AssertEquals('Certificate type', TLS_HS_CERTIFICATE, Byte(Cm[0]));
  Msg := ParseCertificateMessage(Copy(Cm, 4, Length(Cm) - 4));
  AssertEquals('RFC 8448 3 Certificate', ToHex(Cm), ToHex(BuildCertificate(Msg.Certificates)));
  Cv := Copy(Payload, 40 + Length(Cm), 4 + $84);
  AssertEquals('CertificateVerify type', TLS_HS_CERTIFICATE_VERIFY, Byte(Cv[0]));
  Body := Copy(Cv, 4, Length(Cv) - 4);
  ParseCertificateVerify(Body, Scheme, Sig);
  AssertEquals('RFC 8448 3 CertificateVerify', ToHex(Cv), ToHex(BuildCertificateVerify(Scheme, Sig)));
end;

procedure TTls13ServerTests.TestParseClientHello_Rfc8448;
var
  Ch: TTls13ClientHello;
  Share: string;
begin
  Ch := ParseClientHello(UnHex(S3_CLIENT_HELLO));
  AssertEquals('legacy_version', TLS_VERSION_12, Ch.LegacyVersion);
  AssertEquals('random', 'cb34ecb1e78163ba1c38c6dacb196a6dffa21a8d9912ec18a2ef6283024dece7',
    ToHex(Ch.Random));
  AssertEquals('session id', '', Ch.SessionId);
  AssertEquals('suites', 3, Ch.CipherSuites.Count);
  AssertEquals('suite 0', TLS_AES_128_GCM_SHA256, Ch.CipherSuites[0]);
  AssertEquals('suite 1', TLS_CHACHA20_POLY1305_SHA256, Ch.CipherSuites[1]);
  AssertEquals('compression', '00', ToHex(Ch.CompressionMethods));
  AssertEquals('SNI', 'server', Ch.ServerName);
  AssertTrue('supported_versions', Ch.HasSupportedVersions and Ch.OffersVersion(TLS_VERSION_13));
  AssertTrue('x25519 listed', Ch.OffersGroup(TLS_GROUP_X25519));
  AssertTrue('x25519 share', Ch.FindKeyShare(TLS_GROUP_X25519, Share));
  AssertEquals('share', S3_CLIENT_PUBLIC, ToHex(Share));
  AssertTrue('pss sha256 offered', Ch.OffersScheme(TLS_SIG_RSA_PSS_RSAE_SHA256));
  AssertFalse('no ALPN', Ch.HasAlpn);
  AssertFalse('no early data', Ch.OffersEarlyData);
  AssertFalse('no psk', Ch.HasPreSharedKey);
end;

function ParseRaises(const AMessage: string; out AAlert: Int): Boolean;
begin
  Result := False;
  AAlert := -1;
  try
    ParseClientHello(AMessage);
  except
    on E: ETlsAlert do
    begin
      Result := True;
      AAlert := E.Alert;
    end;
  end;
end;

procedure TTls13ServerTests.TestParseClientHello_Malformed;
var
  Good, Body, Cut: string;
  Alert, K, Parsed, Other: Int;
begin
  Good := SimpleHello(GoodExts());
  AssertFalse('the good one parses', ParseRaises(Good, Alert));
  AssertEquals('the good one is accepted', -1, Self.ServerAlertFor(Good));
  Body := Copy(Good, 4, Length(Good) - 4);
  AssertTrue('trailing byte', ParseRaises(TlsHandshakeMessage(1, Body + 'x'), Alert));
  AssertEquals('trailing byte alert', TLS_ALERT_DECODE_ERROR, Alert);
  AssertTrue('repeated extension', ParseRaises(SimpleHello(GoodExts() + ExtAlpn(['a']) +
    ExtAlpn(['b'])), Alert));
  AssertEquals('repeated extension alert', TLS_ALERT_DECODE_ERROR, Alert);
  AssertTrue('odd groups', ParseRaises(SimpleHello(TlsExtensionBytes(TLS_EXT_SUPPORTED_GROUPS,
    TlsVector16('abc'))), Alert));
  AssertEquals('odd groups alert', TLS_ALERT_DECODE_ERROR, Alert);
  AssertTrue('empty versions', ParseRaises(SimpleHello(TlsExtensionBytes(
    TLS_EXT_SUPPORTED_VERSIONS, TlsVector8(''))), Alert));
  AssertTrue('empty ALPN name', ParseRaises(SimpleHello(ExtAlpn([''])), Alert));
  AssertTrue('empty SNI list', ParseRaises(SimpleHello(TlsExtensionBytes(TLS_EXT_SERVER_NAME,
    TlsVector16(''))), Alert));
  AssertEquals('empty SNI alert', TLS_ALERT_DECODE_ERROR, Alert);
  AssertTrue('two host names', ParseRaises(SimpleHello(TlsExtensionBytes(TLS_EXT_SERVER_NAME,
    TlsVector16(TlsU8(0) + TlsVector16('a') + TlsU8(0) + TlsVector16('b')))), Alert));
  AssertTrue('empty host name', ParseRaises(SimpleHello(TlsExtensionBytes(TLS_EXT_SERVER_NAME,
    TlsVector16(TlsU8(0) + TlsVector16('')))), Alert));
  AssertTrue('early_data with data', ParseRaises(SimpleHello(GoodExts() +
    TlsExtensionBytes(TLS_EXT_EARLY_DATA, 'x')), Alert));
  AssertTrue('oversized', ParseRaises(TlsHandshakeMessage(1, Body +
    DupeString(Chr(0), TLS_MAX_CLIENT_HELLO)), Alert));
  AssertEquals('oversized alert', TLS_ALERT_DECODE_ERROR, Alert);
  { every truncation of the body raises ETlsAlert or parses (the cut at
    the start of the extensions leaves a valid extension-less hello) }
  Parsed := 0;
  Other := 0;
  for K := 0 to Length(Body) - 1 do
  begin
    Cut := TlsHandshakeMessage(1, Copy(Body, 0, K));
    try
      if not ParseRaises(Cut, Alert) then
        Parsed := Parsed + 1;
    except
      on E: Exception do
        Other := Other + 1;
    end;
    AssertTrue('cut ' + IntToStr(K) + ' answered with an alert', Self.ServerAlertFor(Cut) >= 0);
  end;
  AssertEquals('no other exception', 0, Other);
  AssertEquals('only the extension-less cut parses', 1, Parsed);
end;

procedure TTls13ServerTests.TestClientHello_ValidationTable;
var
  Share: string;
begin
  Share := ExtKeyShare(ShareEntry(TLS_GROUP_X25519, ClientPublic()));
  AssertEquals('legacy_version 0x0301', TLS_ALERT_PROTOCOL_VERSION,
    Self.ServerAlertFor(ClientHelloWith($0301, '', [TLS_AES_128_GCM_SHA256], Chr(0), GoodExts())));
  AssertEquals('no supported_versions', TLS_ALERT_PROTOCOL_VERSION,
    Self.ServerAlertFor(SimpleHello(ExtGroups([TLS_GROUP_X25519]) + Share +
    ExtSigAlgs([TLS_SIG_ED25519]))));
  AssertEquals('TLS 1.2 only', TLS_ALERT_PROTOCOL_VERSION,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_12]) +
    ExtGroups([TLS_GROUP_X25519]) + Share + ExtSigAlgs([TLS_SIG_ED25519]))));
  AssertEquals('no extensions at all', TLS_ALERT_PROTOCOL_VERSION,
    Self.ServerAlertFor(TlsHandshakeMessage(TLS_HS_CLIENT_HELLO, TlsU16(TLS_VERSION_12) +
    DupeString('R', 32) + TlsVector8('') + TlsVector16(TlsU16(TLS_AES_128_GCM_SHA256)) +
    TlsVector8(Chr(0)))));
  AssertEquals('compression [0, 1]', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ServerAlertFor(ClientHelloWith(TLS_VERSION_12, '', [TLS_AES_128_GCM_SHA256],
    Chr(0) + Chr(1), GoodExts())));
  AssertEquals('pre_shared_key not last', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ServerAlertFor(SimpleHello(TlsExtensionBytes(TLS_EXT_PRE_SHARED_KEY, 'psk') +
    GoodExts())));
  AssertEquals('pre_shared_key last is ignored', -1,
    Self.ServerAlertFor(SimpleHello(GoodExts() + TlsExtensionBytes(TLS_EXT_PRE_SHARED_KEY,
    'psk'))));
  AssertEquals('groups without key_share', TLS_ALERT_MISSING_EXTENSION,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_13]) +
    ExtGroups([TLS_GROUP_X25519]) + ExtSigAlgs([TLS_SIG_ED25519]))));
  AssertEquals('key_share without groups', TLS_ALERT_MISSING_EXTENSION,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_13]) + Share +
    ExtSigAlgs([TLS_SIG_ED25519]))));
  AssertEquals('no signature_algorithms', TLS_ALERT_MISSING_EXTENSION,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_13]) +
    ExtGroups([TLS_GROUP_X25519]) + Share)));
  AssertEquals('share for an unlisted group', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_13]) +
    ExtGroups([TLS_GROUP_X25519]) + ExtKeyShare(ShareEntry(TLS_GROUP_SECP256R1, 'p') +
    ShareEntry(TLS_GROUP_X25519, ClientPublic())) + ExtSigAlgs([TLS_SIG_ED25519]))));
  AssertEquals('a group shared twice', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_13]) +
    ExtGroups([TLS_GROUP_X25519]) + ExtKeyShare(ShareEntry(TLS_GROUP_X25519, ClientPublic()) +
    ShareEntry(TLS_GROUP_X25519, ClientPublic())) + ExtSigAlgs([TLS_SIG_ED25519]))));
  AssertEquals('a short x25519 share', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_13]) +
    ExtGroups([TLS_GROUP_X25519]) + ExtKeyShare(ShareEntry(TLS_GROUP_X25519, 'short')) +
    ExtSigAlgs([TLS_SIG_ED25519]))));
  AssertEquals('no suite in common', TLS_ALERT_HANDSHAKE_FAILURE,
    Self.ServerAlertFor(ClientHelloWith(TLS_VERSION_12, '', [$C02F, $1304], Chr(0), GoodExts())));
  AssertEquals('no x25519', TLS_ALERT_HANDSHAKE_FAILURE,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_13]) +
    ExtGroups([TLS_GROUP_SECP256R1]) + ExtKeyShare(ShareEntry(TLS_GROUP_SECP256R1, 'p')) +
    ExtSigAlgs([TLS_SIG_ED25519]))));
  AssertEquals('no scheme for an Ed25519 key', TLS_ALERT_HANDSHAKE_FAILURE,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_13]) +
    ExtGroups([TLS_GROUP_X25519]) + Share + ExtSigAlgs([TLS_SIG_RSA_PSS_RSAE_SHA256,
    TLS_SIG_ECDSA_SECP256R1_SHA256]))));
  AssertEquals('an all-zero x25519 share', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ServerAlertFor(SimpleHello(ExtVersions([TLS_VERSION_13]) +
    ExtGroups([TLS_GROUP_X25519]) + ExtKeyShare(ShareEntry(TLS_GROUP_X25519,
    DupeString(Chr(0), 32))) + ExtSigAlgs([TLS_SIG_ED25519]))));
  AssertEquals('a malformed server_name', TLS_ALERT_DECODE_ERROR,
    Self.ServerAlertFor(SimpleHello(GoodExts() + TlsExtensionBytes(TLS_EXT_SERVER_NAME,
    TlsVector16(TlsU8(0) + TlsVector16(''))))));
  AssertEquals('unknown extensions are ignored', -1,
    Self.ServerAlertFor(SimpleHello(TlsExtensionBytes($FAFA, 'grease') + GoodExts() +
    TlsExtensionBytes(TLS_EXT_PSK_KEY_EXCHANGE_MODES, TlsVector8(Chr(1))))));
end;

{ ---- RFC 8448 ---- }

procedure TTls13ServerTests.CheckRfc8448Server(const AChRecord, AServerHello, APayload,
  AServerPrivate, ASalt, AExpected, AClientRecords, AAppRecord, AAppPayload: string);
var
  Opts: TTls13ServerOptions;
  S: TTls13ServerEngine;
  Payload: string;
begin
  Opts := TTls13ServerOptions.Create(Self.Rfc8448Credentials());
  Opts.TestServerRandom := Copy(UnHex(AServerHello), 6, 32);
  Opts.TestX25519PrivateKey := UnHex(AServerPrivate);
  Payload := UnHex(APayload);
  { the trace's EncryptedExtensions body: the first message of the flight }
  Opts.TestEncryptedExtensions := Copy(Payload, 4, (Byte(Payload[2]) shl 8) or Byte(Payload[3]));
  Opts.TestSignatureSalt := UnHex(ASalt);
  S := TTls13ServerEngine.Create(Opts);
  S.FeedCiphertext(UnHex(AChRecord));
  AssertTrue('wants to write the flight', S.Handshake() = twWrite);
  AssertEquals('server flight', AExpected, ToHex(S.TakeCiphertext()));
  AssertEquals('scheme', TLS_SIG_RSA_PSS_RSAE_SHA256, S.NegotiatedSignatureScheme);
  AssertEquals('SNI', 'server', S.RequestedServerName);
  AssertTrue('waits for the client Finished', S.State = ssWaitClientFinished);
  S.FeedCiphertext(UnHex(AClientRecords));
  AssertTrue('handshake done', S.Handshake() = twNone);
  AssertTrue('connected', S.Connected());
  S.FeedCiphertext(UnHex(AAppRecord));
  AssertEquals('application data', AAppPayload, ToHex(S.ReadString()));
end;

procedure TTls13ServerTests.TestRfc8448_Section3_Server;
var
  Opts: TTls13ServerOptions;
  S: TTls13ServerEngine;
begin
  CheckRfc8448Server(S3_CH_RECORD, S3_SERVER_HELLO, S3_SERVER_HS_PAYLOAD, S3_SERVER_PRIVATE,
    S3_PSS_SALT, S3_SH_RECORD + S3_SERVER_HS_RECORD, S3_CLIENT_FIN_RECORD, S3_CLIENT_APP_RECORD,
    S3_CLIENT_APP_PAYLOAD);
  { a wrong salt changes the CertificateVerify: the flight differs }
  Opts := TTls13ServerOptions.Create(Self.Rfc8448Credentials());
  Opts.TestServerRandom := Copy(UnHex(S3_SERVER_HELLO), 6, 32);
  Opts.TestX25519PrivateKey := UnHex(S3_SERVER_PRIVATE);
  Opts.TestEncryptedExtensions := Copy(UnHex(S3_SERVER_HS_PAYLOAD), 4, $24);
  S := TTls13ServerEngine.Create(Opts);
  S.FeedCiphertext(UnHex(S3_CH_RECORD));
  S.Handshake();
  AssertFalse('a random salt gives another flight', S3_SH_RECORD + S3_SERVER_HS_RECORD =
    ToHex(S.TakeCiphertext()));
end;

procedure TTls13ServerTests.TestRfc8448_Section7_Server;
begin
  CheckRfc8448Server(S7_CH_RECORD, S7_SERVER_HELLO, S7_SERVER_HS_PAYLOAD, S7_SERVER_PRIVATE,
    S7_PSS_SALT, S7_SH_RECORD + S7_SERVER_CCS_RECORD + S7_SERVER_HS_RECORD,
    S7_CLIENT_CCS_RECORD + S7_CLIENT_FIN_RECORD, S7_CLIENT_ALERT_RECORD, '');
end;

{ ---- engine against engine ---- }

procedure TTls13ServerTests.CheckMatrix(ACreds: TTls13ServerCredentials; ASuite: Int;
  const ATag: string);
var
  C: TTls13ClientEngine;
  S: TTls13ServerEngine;
  Opts: TTls13ClientOptions;
  Suite: TTls13CipherSuite;
begin
  Opts := TTls13ClientOptions.Create();
  Opts.HostName := 'localhost';
  Opts.TrustStore := TTrustStore.Create();
  Opts.TrustStore.Add(ACreds.Leaf);
  NarrowSuites(Opts, ASuite, False);
  C := TTls13ClientEngine.Create(Opts);
  S := TTls13ServerEngine.Create(TTls13ServerOptions.Create(ACreds));
  Exchange(C, S);
  AssertTrue(ATag + ' client connected', C.Connected());
  AssertTrue(ATag + ' server connected', S.Connected());
  TlsCipherSuiteFromCode(ASuite, Suite);
  AssertTrue(ATag + ' server suite', S.NegotiatedCipherSuite() = Suite);
  AssertTrue(ATag + ' client suite', C.NegotiatedCipherSuite() = Suite);
  AssertTrue(ATag + ' chain verified', C.VerifyResult = vrOk);
  AssertEquals(ATag + ' SNI', 'localhost', S.RequestedServerName);
  C.Write('ping from the client');
  S.FeedCiphertext(C.TakeCiphertext());
  AssertEquals(ATag + ' client to server', 'ping from the client', S.ReadString());
  S.Write('pong from the server');
  C.FeedCiphertext(S.TakeCiphertext());
  AssertEquals(ATag + ' server to client', 'pong from the server', C.ReadString());
end;

procedure TTls13ServerTests.TestEngineMatrix;
const
  Suites: array[0..2] of Int = (TLS_AES_128_GCM_SHA256, TLS_AES_256_GCM_SHA384,
    TLS_CHACHA20_POLY1305_SHA256);
var
  Rsa, Ed, Ec: TTls13ServerCredentials;
  I: Int;
begin
  Rsa := Self.RsaCredentials();
  Ed := Self.Ed25519Credentials();
  Ec := Creds(P256_CERT_PEM, P256_KEY_PEM);
  for I := 0 to 2 do
  begin
    CheckMatrix(Rsa, Suites[I], 'RSA ' + IntToHex(Suites[I], 4));
    CheckMatrix(Ed, Suites[I], 'Ed25519 ' + IntToHex(Suites[I], 4));
    CheckMatrix(Ec, Suites[I], 'P-256 ' + IntToHex(Suites[I], 4));
  end;
end;

procedure TTls13ServerTests.TestSuitePreference;
var
  Creds: TTls13ServerCredentials;
  C: TTls13ClientEngine;
  S: TTls13ServerEngine;
  SOpts: TTls13ServerOptions;
begin
  Creds := Self.Ed25519Credentials();
  { the Blaise client offers ChaCha20-Poly1305 first }
  C := NewClient(Creds);
  S := TTls13ServerEngine.Create(TTls13ServerOptions.Create(Creds));
  Exchange(C, S);
  AssertTrue('client order', S.NegotiatedCipherSuite() = tcsChaCha20Poly1305Sha256);
  AssertEquals('ed25519 scheme', TLS_SIG_ED25519, S.NegotiatedSignatureScheme);
  SOpts := TTls13ServerOptions.Create(Creds);
  SOpts.PreferServerCiphers := True;
  C := NewClient(Creds);
  S := TTls13ServerEngine.Create(SOpts);
  Exchange(C, S);
  AssertTrue('server order', S.NegotiatedCipherSuite() = tcsAes128GcmSha256);
  AssertTrue('connected', C.Connected() and S.Connected());
end;

procedure TTls13ServerTests.TestAlpn;
var
  Creds: TTls13ServerCredentials;
  C: TTls13ClientEngine;
  S: TTls13ServerEngine;
  SOpts: TTls13ServerOptions;
  COpts: TTls13ClientOptions;
  Raised: Boolean;
begin
  Creds := Self.Ed25519Credentials();
  SOpts := TTls13ServerOptions.Create(Creds);
  SOpts.AddAlpn('h2');
  SOpts.AddAlpn('http/1.1');
  COpts := TTls13ClientOptions.Create();
  COpts.HostName := 'localhost';
  COpts.VerifyPeer := False;
  COpts.AddAlpn('http/1.1');
  COpts.AddAlpn('h2');
  C := TTls13ClientEngine.Create(COpts);
  S := TTls13ServerEngine.Create(SOpts);
  Exchange(C, S);
  AssertEquals('server preference wins', 'h2', S.NegotiatedAlpn());
  AssertEquals('client sees it', 'h2', C.NegotiatedAlpn());
  { no overlap }
  COpts := TTls13ClientOptions.Create();
  COpts.VerifyPeer := False;
  COpts.AddAlpn('imap');
  C := TTls13ClientEngine.Create(COpts);
  S := TTls13ServerEngine.Create(SOpts);
  Raised := False;
  try
    Exchange(C, S);
  except
    on E: ETlsAlert do
      Raised := True;
  end;
  AssertTrue('no overlap raises', Raised);
  AssertEquals('no_application_protocol', TLS_ALERT_NO_APPLICATION_PROTOCOL, S.SentAlert);
  { a client offering no ALPN to a server with a list: no ALPN }
  COpts := TTls13ClientOptions.Create();
  COpts.VerifyPeer := False;
  C := TTls13ClientEngine.Create(COpts);
  S := TTls13ServerEngine.Create(SOpts);
  Exchange(C, S);
  AssertTrue('connected without ALPN', S.Connected());
  AssertEquals('no protocol', '', S.NegotiatedAlpn());
  { a server with no list ignores the offer }
  C := TTls13ClientEngine.Create(COpts);
  COpts.AddAlpn('h2');
  S := TTls13ServerEngine.Create(TTls13ServerOptions.Create(Creds));
  Exchange(C, S);
  AssertTrue('connected, offer ignored', S.Connected());
  AssertEquals('ignored', '', C.NegotiatedAlpn());
end;

procedure TTls13ServerTests.TestKeyUpdateAndClose;
var
  Creds: TTls13ServerCredentials;
  C: TTls13ClientEngine;
  S: TTls13ServerEngine;
begin
  Creds := Self.Ed25519Credentials();
  C := NewClient(Creds);
  S := TTls13ServerEngine.Create(TTls13ServerOptions.Create(Creds));
  Exchange(C, S);
  { the client updates and asks the server to }
  C.UpdateKeys(True);
  C.Write('after the client update');
  S.FeedCiphertext(C.TakeCiphertext());
  AssertEquals('server reads under the new key', 'after the client update', S.ReadString());
  AssertEquals('server saw one KeyUpdate', 1, S.KeyUpdatesReceived);
  S.Write('server reply');
  C.FeedCiphertext(S.TakeCiphertext());
  AssertEquals('client reads under the server''s new key', 'server reply', C.ReadString());
  AssertEquals('client saw the answering KeyUpdate', 1, C.KeyUpdatesReceived);
  { the server updates on its own }
  S.UpdateKeys(False);
  S.Write('second');
  C.FeedCiphertext(S.TakeCiphertext());
  AssertEquals('second', 'second', C.ReadString());
  AssertEquals('client saw two', 2, C.KeyUpdatesReceived);
  C.Write('still fine');
  S.FeedCiphertext(C.TakeCiphertext());
  AssertEquals('client data after', 'still fine', S.ReadString());
  { close_notify }
  C.Shutdown();
  S.FeedCiphertext(C.TakeCiphertext());
  AssertEquals('nothing more', '', S.ReadString());
  AssertTrue('server sees the close', S.PeerClosed);
  S.Shutdown();
  C.FeedCiphertext(S.TakeCiphertext());
  C.ReadString();
  AssertTrue('client sees the close', C.PeerClosed);
end;

procedure TTls13ServerTests.TestByteAtATime;
var
  Creds: TTls13ServerCredentials;
  C: TTls13ClientEngine;
  S: TTls13ServerEngine;
  Data: string;
  I, Round: Int;
begin
  Creds := Self.RsaCredentials();
  C := NewClient(Creds);
  S := TTls13ServerEngine.Create(TTls13ServerOptions.Create(Creds));
  for Round := 0 to 5 do
  begin
    if not C.Connected() then
      C.Handshake();
    Data := C.TakeCiphertext();
    for I := 0 to Length(Data) - 1 do
    begin
      S.FeedCiphertext(Copy(Data, I, 1));
      if not S.Connected() then
        S.Handshake();
    end;
    Data := S.TakeCiphertext();
    for I := 0 to Length(Data) - 1 do
    begin
      C.FeedCiphertext(Copy(Data, I, 1));
      if not C.Connected() then
        C.Handshake();
    end;
  end;
  AssertTrue('client connected', C.Connected());
  AssertTrue('server connected', S.Connected());
  C.Write('bytes');
  Data := C.TakeCiphertext();
  for I := 0 to Length(Data) - 1 do
    S.FeedCiphertext(Copy(Data, I, 1));
  AssertEquals('data', 'bytes', S.ReadString());
end;

procedure TTls13ServerTests.TestHelloRetryRequest;
var
  Creds: TTls13ServerCredentials;
  S: TTls13ServerEngine;
  Exts1, Exts2, Out1, Hrr, Session: string;
  Sh: TTls13ServerHello;
  Pos: Int;

  function NewServer: TTls13ServerEngine;
  begin
    Result := TTls13ServerEngine.Create(TTls13ServerOptions.Create(Creds));
  end;

  function FaultMessage(const AMessage2: string): Int;
  var
    F: TTls13ServerEngine;
  begin
    F := NewServer();
    F.FeedCiphertext(TlsPlaintextRecords(TLS_CT_HANDSHAKE,
      ClientHelloWith(TLS_VERSION_12, Session, [TLS_AES_128_GCM_SHA256], Chr(0), Exts1), $0301));
    F.Handshake();
    F.TakeCiphertext();
    F.FeedCiphertext(TlsPlaintextRecords(TLS_CT_HANDSHAKE, AMessage2));
    try
      F.Handshake();
    except
      on E: ETlsAlert do
        ;
    end;
    Result := F.SentAlert;
  end;

  function Fault(const AExts2, ASession2: string): Int;
  begin
    Result := FaultMessage(ClientHelloWith(TLS_VERSION_12, ASession2, [TLS_AES_128_GCM_SHA256],
      Chr(0), AExts2));
  end;

begin
  Creds := Self.Ed25519Credentials();
  Session := DupeString('i', 32);
  { the first ClientHello lists x25519 and P-256 but shares only P-256 }
  Exts1 := ExtVersions([TLS_VERSION_13]) + ExtGroups([TLS_GROUP_SECP256R1, TLS_GROUP_X25519]) +
    ExtKeyShare(ShareEntry(TLS_GROUP_SECP256R1, DupeString('p', 65))) +
    ExtSigAlgs([TLS_SIG_ED25519]);
  Exts2 := ExtVersions([TLS_VERSION_13]) + ExtGroups([TLS_GROUP_SECP256R1, TLS_GROUP_X25519]) +
    ExtKeyShare(ShareEntry(TLS_GROUP_X25519, ClientPublic())) + ExtSigAlgs([TLS_SIG_ED25519]);
  S := NewServer();
  S.FeedCiphertext(TlsPlaintextRecords(TLS_CT_HANDSHAKE,
    ClientHelloWith(TLS_VERSION_12, Session, [TLS_AES_128_GCM_SHA256], Chr(0), Exts1), $0301));
  AssertTrue('HRR to write', S.Handshake() = twWrite);
  Out1 := S.TakeCiphertext();
  Hrr := BuildHelloRetryRequest(Session, TLS_AES_128_GCM_SHA256, TLS_GROUP_X25519);
  AssertEquals('HRR record then change_cipher_spec',
    ToHex(TlsPlaintextRecords(TLS_CT_HANDSHAKE, Hrr) + TlsPlaintextRecords(TLS_CT_CHANGE_CIPHER_SPEC,
    Chr(1))), ToHex(Out1));
  AssertTrue('waits for the second ClientHello', S.State = ssWaitClientHello2);
  AssertTrue('retried', S.HelloRetried);
  { the client's change_cipher_spec and the second ClientHello }
  S.FeedCiphertext(TlsPlaintextRecords(TLS_CT_CHANGE_CIPHER_SPEC, Chr(1)) +
    TlsPlaintextRecords(TLS_CT_HANDSHAKE, ClientHelloWith(TLS_VERSION_12, Session,
    [TLS_AES_128_GCM_SHA256], Chr(0), Exts2)));
  AssertTrue('flight to write', S.Handshake() = twWrite);
  Out1 := S.TakeCiphertext();
  AssertEquals('a handshake record first', TLS_CT_HANDSHAKE, Byte(Out1[0]));
  Sh := ParseServerHello(Copy(Out1, 9, ((Byte(Out1[3]) shl 8) or Byte(Out1[4])) - 4));
  AssertFalse('a real ServerHello', Sh.IsHelloRetryRequest);
  AssertEquals('suite kept', TLS_AES_128_GCM_SHA256, Sh.CipherSuite);
  Pos := 5 + ((Byte(Out1[3]) shl 8) or Byte(Out1[4]));
  AssertEquals('no second change_cipher_spec, the encrypted flight follows',
    TLS_CT_APPLICATION_DATA, Byte(Out1[Pos]));
  AssertTrue('waits for Finished', S.State = ssWaitClientFinished);

  { second ClientHello faults }
  AssertEquals('two key shares', TLS_ALERT_ILLEGAL_PARAMETER, Fault(ExtVersions([TLS_VERSION_13]) +
    ExtGroups([TLS_GROUP_SECP256R1, TLS_GROUP_X25519]) +
    ExtKeyShare(ShareEntry(TLS_GROUP_SECP256R1, 'p') + ShareEntry(TLS_GROUP_X25519,
    ClientPublic())) + ExtSigAlgs([TLS_SIG_ED25519]), Session));
  AssertEquals('still no x25519 share', TLS_ALERT_ILLEGAL_PARAMETER, Fault(Exts1, Session));
  AssertEquals('session id changed', TLS_ALERT_ILLEGAL_PARAMETER, Fault(Exts2, ''));
  AssertEquals('a cookie never sent', TLS_ALERT_ILLEGAL_PARAMETER, Fault(Exts2 +
    TlsExtensionBytes(TLS_EXT_COOKIE, TlsVector16('c')), Session));
  AssertEquals('early_data after HRR', TLS_ALERT_ILLEGAL_PARAMETER, Fault(Exts2 +
    TlsExtensionBytes(TLS_EXT_EARLY_DATA, ''), Session));
  AssertEquals('another message where the second ClientHello was due',
    TLS_ALERT_UNEXPECTED_MESSAGE, FaultMessage(BuildFinished(DupeString('f', 32))));
  AssertEquals('the suite of the HRR dropped', TLS_ALERT_ILLEGAL_PARAMETER,
    FaultMessage(ClientHelloWith(TLS_VERSION_12, Session, [TLS_AES_256_GCM_SHA384], Chr(0),
    Exts2)));
end;

{ A client and server through the server flight; AFinished receives the
  client's Finished (and change_cipher_spec) records, not yet delivered. }
procedure RunToClientFinished(C: TTls13ClientEngine; S: TTls13ServerEngine; out AFinished: string);
begin
  C.Handshake();
  S.FeedCiphertext(C.TakeCiphertext());
  S.Handshake();
  C.FeedCiphertext(S.TakeCiphertext());
  C.Handshake();
  AFinished := C.TakeCiphertext();
end;

{ An application_data record of ALength random-looking bytes: what a
  0-RTT record looks like to a server without the early keys. }
function FakeEarlyRecord(ALength: Int; ASeed: Int): string;
var
  I: Int;
begin
  Result := TlsRecordHeader(TLS_CT_APPLICATION_DATA, ALength);
  for I := 0 to ALength - 1 do
    Result := Result + Chr((I * 31 + ASeed * 7 + 5) and $FF);
end;

function EarlyClient(ACreds: TTls13ServerCredentials; AEarlyData: Boolean): TTls13ClientEngine;
var
  Opts: TTls13ClientOptions;
begin
  Opts := TTls13ClientOptions.Create();
  Opts.HostName := 'localhost';
  Opts.VerifyPeer := False;
  NarrowSuites(Opts, 0, AEarlyData);
  Result := TTls13ClientEngine.Create(Opts);
end;

procedure TTls13ServerTests.TestRejectedEarlyData;
var
  Creds: TTls13ServerCredentials;
  C: TTls13ClientEngine;
  S: TTls13ServerEngine;
  SOpts: TTls13ServerOptions;
  Fin: string;
  Raised: Boolean;
begin
  Creds := Self.Ed25519Credentials();
  SOpts := TTls13ServerOptions.Create(Creds);
  { offered: two records skipped, then the Finished }
  C := EarlyClient(Creds, True);
  S := TTls13ServerEngine.Create(SOpts);
  RunToClientFinished(C, S, Fin);
  S.FeedCiphertext(FakeEarlyRecord(100, 1) + FakeEarlyRecord(5000, 2) + Fin);
  AssertTrue('connected after skipping', S.Handshake() = twNone);
  C.Write('after 0-RTT');
  S.FeedCiphertext(C.TakeCiphertext());
  AssertEquals('data under the application key', 'after 0-RTT', S.ReadString());
  { offered, but more than MaxSkippedEarlyData }
  C := EarlyClient(Creds, True);
  S := TTls13ServerEngine.Create(SOpts);
  RunToClientFinished(C, S, Fin);
  S.FeedCiphertext(FakeEarlyRecord(9000, 3) + FakeEarlyRecord(9000, 4) + Fin);
  Raised := False;
  try
    S.Handshake();
  except
    on E: ETlsAlert do
      Raised := True;
  end;
  AssertTrue('over the limit raises', Raised);
  AssertEquals('over the limit', TLS_ALERT_BAD_RECORD_MAC, S.SentAlert);
  { not offered: the first undecryptable record is fatal }
  C := EarlyClient(Creds, False);
  S := TTls13ServerEngine.Create(SOpts);
  RunToClientFinished(C, S, Fin);
  S.FeedCiphertext(FakeEarlyRecord(100, 5) + Fin);
  Raised := False;
  try
    S.Handshake();
  except
    on E: ETlsAlert do
      Raised := True;
  end;
  AssertTrue('not offered raises', Raised);
  AssertEquals('not offered', TLS_ALERT_BAD_RECORD_MAC, S.SentAlert);
end;

{ AData with bit ABit of byte AIndex inverted. }
function FlipAt(const AData: string; AIndex, ABit: Int): string;
begin
  Result := Copy(AData, 0, Length(AData));
  Result[AIndex] := Byte(Byte(Result[AIndex]) xor (1 shl ABit));
end;

procedure TTls13ServerTests.TestTampering;
var
  Creds: TTls13ServerCredentials;
  C: TTls13ClientEngine;
  S: TTls13ServerEngine;
  Flight, Fin: string;
  K: Int;
  Raised: Boolean;
begin
  Creds := Self.Ed25519Credentials();
  { a bit flipped in the encrypted part of the server flight }
  for K := 0 to 2 do
  begin
    C := EarlyClient(Creds, False);
    S := TTls13ServerEngine.Create(TTls13ServerOptions.Create(Creds));
    C.Handshake();
    S.FeedCiphertext(C.TakeCiphertext());
    S.Handshake();
    Flight := S.TakeCiphertext();
    C.FeedCiphertext(FlipAt(Flight, Length(Flight) - 1 - 40 * K, K));
    Raised := False;
    try
      C.Handshake();
    except
      on E: ETlsAlert do
        Raised := True;
    end;
    AssertTrue('flight tamper ' + IntToStr(K) + ' raises', Raised);
    AssertEquals('flight tamper ' + IntToStr(K), TLS_ALERT_BAD_RECORD_MAC, C.SentAlert);
  end;
  { a bit flipped in the client's Finished record }
  C := EarlyClient(Creds, False);
  S := TTls13ServerEngine.Create(TTls13ServerOptions.Create(Creds));
  RunToClientFinished(C, S, Fin);
  S.FeedCiphertext(FlipAt(Fin, Length(Fin) - 3, 0));
  Raised := False;
  try
    S.Handshake();
  except
    on E: ETlsAlert do
      Raised := True;
  end;
  AssertTrue('Finished tamper raises', Raised);
  AssertEquals('Finished tamper', TLS_ALERT_BAD_RECORD_MAC, S.SentAlert);
  AssertTrue('dead', S.Dead);
  { no 0.5-RTT data }
  S := TTls13ServerEngine.Create(TTls13ServerOptions.Create(Creds));
  Raised := False;
  try
    S.Write('too early');
  except
    on E: ETlsStateError do
      Raised := True;
  end;
  AssertTrue('Write before the handshake', Raised);
end;

{ The EPrivateKeyError message creating credentials raises, '' if none. }
function CredsError(AChain: TList<TCertificate>; AKey: TPrivateKeyInfo;
  AMinBits: Int = RSA_MIN_MODULUS_BITS): string;
var
  C: TTls13ServerCredentials;
begin
  Result := '';
  try
    C := TTls13ServerCredentials.Create(AChain, AKey, AMinBits);
    C.Free();
  except
    on E: EPrivateKeyError do
      Result := E.Message;
  end;
end;

function SchemeList(const ASchemes: array of Int): TList<Int>;
var
  I: Int;
begin
  Result := TList<Int>.Create();
  for I := 0 to High(ASchemes) do
    Result.Add(ASchemes[I]);
end;

procedure TTls13ServerTests.TestCredentials;
var
  Rsa, Ed: TTls13ServerCredentials;
  Scheme: Int;
  Dir, CertPath, KeyPath, Msg: string;
begin
  AssertEquals('RSA pair', '', CredsError(ParsePemCertificates(RSA_CERT_PEM),
    ParsePrivateKeyPem(RSA_KEY_PEM)));
  AssertTrue('RSA key, Ed25519 certificate', CredsError(ParsePemCertificates(ED25519_CERT_PEM),
    ParsePrivateKeyPem(RSA_KEY_PEM)) <> '');
  AssertTrue('Ed25519 key, RSA certificate', CredsError(ParsePemCertificates(RSA_CERT_PEM),
    ParsePrivateKeyPem(ED25519_KEY_PEM)) <> '');
  Msg := CredsError(ParsePemCertificates(RSA_CERT_PEM), Rfc8448Key(), 1024);
  AssertTrue('another RSA key: ' + Msg, Pos('does not match', Msg) >= 0);
  Msg := CredsError(Rfc8448Chain(), Rfc8448Key());
  AssertTrue('1024-bit key at the default floor: ' + Msg, Pos('below the minimum', Msg) >= 0);
  AssertEquals('1024-bit key with the floor lowered', '', CredsError(Rfc8448Chain(),
    Rfc8448Key(), 1024));
  AssertTrue('empty chain', CredsError(TList<TCertificate>.Create(),
    ParsePrivateKeyPem(ED25519_KEY_PEM)) <> '');

  Rsa := Self.RsaCredentials();
  Ed := Self.Ed25519Credentials();
  AssertTrue('RSA picks its first candidate', Rsa.SelectScheme(SchemeList([TLS_SIG_ED25519,
    TLS_SIG_RSA_PSS_RSAE_SHA512, TLS_SIG_RSA_PSS_RSAE_SHA256]), Scheme));
  AssertEquals('RSA scheme', TLS_SIG_RSA_PSS_RSAE_SHA256, Scheme);
  AssertTrue('RSA sha384 only', Rsa.SelectScheme(SchemeList([TLS_SIG_RSA_PSS_RSAE_SHA384]), Scheme));
  AssertEquals('RSA sha384', TLS_SIG_RSA_PSS_RSAE_SHA384, Scheme);
  AssertFalse('RSA never PKCS#1 or PSS-PSS', Rsa.SelectScheme(SchemeList([TLS_SIG_RSA_PKCS1_SHA256,
    TLS_SIG_RSA_PSS_PSS_SHA256]), Scheme));
  AssertTrue('Ed25519', Ed.SelectScheme(SchemeList([TLS_SIG_RSA_PSS_RSAE_SHA256,
    TLS_SIG_ED25519]), Scheme));
  AssertEquals('Ed25519 scheme', TLS_SIG_ED25519, Scheme);
  AssertFalse('Ed25519 without ed25519', Ed.SelectScheme(SchemeList([TLS_SIG_RSA_PSS_RSAE_SHA256]),
    Scheme));
  AssertEquals('leaf', 'localhost', Ed.Leaf.Subject.CommonName());
  Rsa := Creds(P256_CERT_PEM, P256_KEY_PEM);
  AssertTrue('P-256', Rsa.SelectScheme(SchemeList([TLS_SIG_ED25519,
    TLS_SIG_ECDSA_SECP384R1_SHA384, TLS_SIG_ECDSA_SECP256R1_SHA256]), Scheme));
  AssertEquals('P-256 scheme', TLS_SIG_ECDSA_SECP256R1_SHA256, Scheme);
  AssertFalse('P-256 needs its scheme', Rsa.SelectScheme(SchemeList([TLS_SIG_ECDSA_SECP384R1_SHA384]),
    Scheme));
  Rsa := Creds(P384_CERT_PEM, P384_KEY_PEM);
  AssertTrue('P-384', Rsa.SelectScheme(SchemeList([TLS_SIG_ECDSA_SECP256R1_SHA256,
    TLS_SIG_ECDSA_SECP384R1_SHA384]), Scheme));
  AssertEquals('P-384 scheme', TLS_SIG_ECDSA_SECP384R1_SHA384, Scheme);
  AssertTrue('P-256 key, P-384 certificate', CredsError(ParsePemCertificates(P384_CERT_PEM),
    ParsePrivateKeyPem(P256_KEY_PEM)) <> '');
  AssertTrue('P-256 key, RSA certificate', CredsError(ParsePemCertificates(RSA_CERT_PEM),
    ParsePrivateKeyPem(P256_KEY_PEM)) <> '');

  { files }
  Dir := ExcludeTrailingPathDelimiter(GetTempDir());
  CertPath := Dir + '/blaise-tls-cred-' + IntToStr(GetProcessID()) + '.crt';
  KeyPath := Dir + '/blaise-tls-cred-' + IntToStr(GetProcessID()) + '.key';
  WriteFile(CertPath, ED25519_CERT_PEM);
  WriteFile(KeyPath, ED25519_KEY_PEM);
  try
    Ed := TTls13ServerCredentials.LoadFromFiles(CertPath, KeyPath);
    AssertTrue('loaded', Ed.Algorithm = pkEd25519);
    WriteFile(KeyPath, RSA_KEY_PEM);
    Msg := '';
    try
      TTls13ServerCredentials.LoadFromFiles(CertPath, KeyPath);
    except
      on E: EPrivateKeyError do
        Msg := E.Message;
    end;
    AssertTrue('a mismatch names the key file: ' + Msg, Pos(KeyPath, Msg) >= 0);
  finally
    DeleteFile(CertPath);
    DeleteFile(KeyPath);
  end;
  Msg := '';
  try
    TTls13ServerCredentials.LoadFromFiles(CertPath, KeyPath);
  except
    on E: EPrivateKeyError do
      Msg := E.Message;
  end;
  AssertTrue('a missing file is named: ' + Msg, Pos(CertPath, Msg) >= 0);
end;

initialization
  RegisterTest(TTls13ServerTests);
end.
