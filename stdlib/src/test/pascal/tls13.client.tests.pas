{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Tls13.Client, the TLS 1.3 client handshake engine.

  TTls13ClientTests runs offline.  RFC 8448's traces replay through the
  engine (section 3, the 1-RTT handshake; section 7, compatibility mode;
  section 5, the HelloRetryRequest for P-256), their ClientHellos supplied
  through the TestClientHello hook because they carry extensions this
  client does not send.  The client Finished, application and close_notify
  records must come out byte for byte.  The negative cases are server
  messages built by hand: plaintext ServerHellos, and for the encrypted
  part of the handshake a small fake server (TFakeServer) that answers the
  engine's own ClientHello and seals what a test asks for under the
  handshake keys; CertificateVerify and Finished faults are RFC 8448's
  flight with one byte changed and resealed.  Each asserts the alert the
  engine raised and sent.

  TTls13ClientInteropTests (Tls13.Client.Interop.Tests) runs against a
  real OpenSSL server. }

unit Tls13.Client.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Generics.Collections, Security.Crypto, Security.Kdf,
  Security.X25519, Security.X509, Security.X509.Verify, Security.X509.Trust,
  Security.Tls13.KeySchedule, Security.Tls13.Record, Security.Tls13.Handshake,
  Security.Tls13.Engine, Security.Tls13.Client, CipherTest.Support, Tls13.Rfc8448;

type
  { A test server: answers a ClientHello with a ServerHello of the test's
    choosing, keeps the transcript, derives the handshake keys and seals
    handshake messages under them. }
  TFakeServer = class
  public
    Suite: TTls13CipherSuite;
    Hash: THashDigestClass;
    Transcript: string;
    ClientHello: string;
    Offer: TTls13Offer;
    ServerWrite: TTls13RecordProtection;
    ClientWrite: TTls13RecordProtection;
    constructor Create(ASuite: TTls13CipherSuite);
    { Takes the engine's first output: the ClientHello record. }
    procedure TakeClientHello(const AOutput: string);
    { A good ServerHello record; the handshake keys are derived. }
    function Accept: string;
    { The handshake bytes sealed into one record. }
    function Seal(const AMessages: string): string;
    { The engine's protected alert record, opened: its description. }
    function OpenAlert(const ARecord: string): Int;
    procedure DeriveKeys(const AShared: string);
  end;

  TTls13ClientTests = class(TTestCase)
  private
    function NewEngine(AOptions: TTls13ClientOptions): TTls13ClientEngine;
    function S3Options: TTls13ClientOptions;
    function TestOptions: TTls13ClientOptions;
    function AlertFrom(E: TTls13ClientEngine; const AData: string): Int;
    function ShAlert(const ABody: string): Int;
    function EncryptedAlert(const AMessages: string; AOptions: TTls13ClientOptions): Int;
    function Rfc8448FlightAlert(const AFlight: string; AOptions: TTls13ClientOptions;
      out E: TTls13ClientEngine): Int;
    procedure CheckRfc8448Section3(AChunking: Int);
  published
    { The production ClientHello carries the design's fields in order. }
    procedure TestClientHello_DesignContents;
    { An IP literal host name is not sent as SNI. }
    procedure TestClientHello_NoSniForIpLiteral;
    { RFC 8448 section 3, replayed whole: keys, Finished, data, close. }
    procedure TestRfc8448_Section3_Replay;
    { The same server bytes fed one byte at a time. }
    procedure TestRfc8448_Section3_ByteAtATime;
    { The same server bytes fed in random pieces. }
    procedure TestRfc8448_Section3_RandomPieces;
    { RFC 8448 section 7: compatibility mode, both change_cipher_spec
      records. }
    procedure TestRfc8448_Section7_CompatibilityMode;
    { A second change_cipher_spec from the server is unexpected. }
    procedure TestChangeCipherSpec_SecondIsUnexpected;
    { RFC 8448 section 5: the server asks for P-256 by HelloRetryRequest,
      which this client cannot do: handshake_failure, in plaintext. }
    procedure TestRfc8448_Section5_HrrForP256;
    { A cookie-only HelloRetryRequest: change_cipher_spec and the second
      ClientHello with the cookie; the message_hash transcript gives keys
      the server agrees with. }
    procedure TestHelloRetryRequest_CookieOnly;
    { HelloRetryRequest faults: a second one, one changing nothing, one
      naming x25519 or an unoffered group, a suite change at ServerHello. }
    procedure TestHelloRetryRequest_Faults;
    { ServerHello faults: TLS 1.2, a 1.2 supported_versions, the downgrade
      sentinel, an unoffered suite, a wrong session id echo, a bad key
      share, missing or unoffered extensions. }
    procedure TestServerHello_Faults;
    { Truncated, over-long and trailing bytes; a message too large. }
    procedure TestServerHello_Malformed;
    { Messages out of order and records of the wrong kind. }
    procedure TestUnexpectedMessages;
    { EncryptedExtensions: an ALPN protocol not offered, ALPN not offered
      at all, a forbidden extension, trailing bytes. }
    procedure TestEncryptedExtensions_Faults;
    { The negotiated ALPN protocol is reported. }
    procedure TestEncryptedExtensions_Alpn;
    { Handshake messages split across records, and several in one. }
    procedure TestHandshakeReassembly;
    { Certificate faults: empty list, unparsable certificate, a record
      that fails its tag. }
    procedure TestCertificate_Faults;
    { CertificateRequest is accepted and answered by an empty
      Certificate (seen as a parse of the client's flight further on). }
    procedure TestCertificateRequest_Accepted;
    { RFC 8448's flight with a bad CertificateVerify: a changed bit, an
      RSA PKCS#1 scheme, a scheme that does not fit the key, a key under
      the RSA floor. }
    procedure TestCertificateVerify_Faults;
    { RFC 8448's flight with one bit of the server Finished changed. }
    procedure TestServerFinished_BadMac;
    { Verification on: an untrusted chain, a host name mismatch, an
      expired certificate. }
    procedure TestPathValidation;
    { KeyUpdate: with update_requested the engine answers with its own and
      both sides change keys; a bad value is illegal_parameter. }
    procedure TestKeyUpdate;
    { After the handshake: a CertificateRequest, a malformed
      NewSessionTicket. }
    procedure TestPostHandshake_Faults;
    { An alert from the server is raised and nothing is sent back; a dead
      engine keeps raising. }
    procedure TestReceivedAlert;
    { The RSA floor starts at 2048 bits and may be raised, but lowering
      it is refused except through the test-only entry point. }
    procedure TestOptions_RsaFloorNotLowerable;
  end;

implementation

const
  { the client private key used with the production ClientHello }
  CLIENT_PRIVATE = '202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f';
  SERVER_PRIVATE = '909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeaf';
  CLIENT_RANDOM = '000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f';
  SESSION_ID = 'e0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff';
  { RFC 8448 section 3's application traffic secrets (not in Tls13.Rfc8448:
    checked here against its keys) }
  S3_CLIENT_AP_SECRET = '9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5';
  S3_SERVER_AP_SECRET = 'a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643';
  { 2020-01-01T00:00:00Z: inside RFC 8448's certificate's validity }
  TIME_2020 = 1577836800;
  TIME_2027 = 1798761600;

function HashOf(AHash: THashDigestClass; const AData: string): string;
var
  D: THashDigest;
begin
  D := AHash.Create();
  D.Update(AData);
  Result := D.Finish();
end;

function Zeros(ACount: Int): string;
var
  I: Int;
begin
  SetLength(Result, ACount);
  for I := 0 to ACount - 1 do
    Result[I] := Chr(0);
end;

function ShBody(const ARandom, ASessionId: string; ASuite: Int; const AExts: string): string;
begin
  Result := TlsU16($0303) + ARandom + TlsVector8(ASessionId) + TlsU16(ASuite) + TlsU8(0) +
    TlsVector16(AExts);
end;

function ExtVersion(AVersion: Int): string;
begin
  Result := TlsExtensionBytes(TLS_EXT_SUPPORTED_VERSIONS, TlsU16(AVersion));
end;

function ExtKeyShare(AGroup: Int; const AShare: string): string;
begin
  Result := TlsExtensionBytes(TLS_EXT_KEY_SHARE, TlsU16(AGroup) + TlsVector16(AShare));
end;

function HsRecord(AType: Int; const ABody: string): string;
begin
  Result := TlsPlaintextRecords(TLS_CT_HANDSHAKE, TlsHandshakeMessage(AType, ABody));
end;

function ServerPublic: string;
begin
  Result := X25519PublicKey(UnHex(SERVER_PRIVATE));
end;

{ The handshake fragments of the plaintext records in AOutput, joined;
  change_cipher_spec records skipped. }
function PlainHandshake(const AOutput: string): string;
var
  Pos: Int;
  Rec: string;
begin
  Result := '';
  Pos := 0;
  while TryTakeRecord(AOutput, Pos, Rec) do
    if Byte(Rec[0]) = TLS_CT_HANDSHAKE then
      Result := Result + Copy(Rec, 5, Length(Rec) - 5);
end;

{ TFakeServer }

constructor TFakeServer.Create(ASuite: TTls13CipherSuite);
begin
  inherited Create();
  Suite := ASuite;
  Hash := TlsCipherSuiteHash(ASuite);
end;

procedure TFakeServer.TakeClientHello(const AOutput: string);
begin
  ClientHello := PlainHandshake(AOutput);
  Offer := ParseClientHelloOffer(ClientHello);
  Transcript := ClientHello;
end;

procedure TFakeServer.DeriveKeys(const AShared: string);
var
  HLen: Int;
  Empty, Early, Derived, Hs, Th: string;
begin
  HLen := Length(HashOf(Hash, ''));
  Empty := HashOf(Hash, '');
  Early := HkdfExtract(Hash, '', Zeros(HLen));
  Derived := Tls13DeriveSecret(Hash, Early, 'derived', Empty);
  Hs := HkdfExtract(Hash, Derived, AShared);
  Th := HashOf(Hash, Transcript);
  ClientWrite := TTls13RecordProtection.Create(Suite, Tls13DeriveSecret(Hash, Hs, 'c hs traffic', Th));
  ServerWrite := TTls13RecordProtection.Create(Suite, Tls13DeriveSecret(Hash, Hs, 's hs traffic', Th));
end;

function TFakeServer.Accept: string;
var
  Msg, Shared: string;
begin
  Msg := TlsHandshakeMessage(TLS_HS_SERVER_HELLO,
    ShBody(UnHex(SESSION_ID), Offer.SessionId, TlsCipherSuiteCode(Suite),
      ExtKeyShare(TLS_GROUP_X25519, ServerPublic()) + ExtVersion(TLS_VERSION_13)));
  Transcript := Transcript + Msg;
  X25519SharedSecret(UnHex(SERVER_PRIVATE), Offer.X25519KeyShare, Shared);
  Self.DeriveKeys(Shared);
  Result := TlsPlaintextRecords(TLS_CT_HANDSHAKE, Msg);
end;

function TFakeServer.Seal(const AMessages: string): string;
begin
  Result := ServerWrite.Seal(TLS_CT_HANDSHAKE, AMessages);
end;

function TFakeServer.OpenAlert(const ARecord: string): Int;
var
  T: Byte;
  Content: string;
begin
  Result := -1;
  if not ClientWrite.Open(ARecord, T, Content) then
    Exit(-2);
  if (T = TLS_CT_ALERT) and (Length(Content) = 2) then
    Result := Byte(Content[1]);
end;

{ TTls13ClientTests helpers }

function TTls13ClientTests.NewEngine(AOptions: TTls13ClientOptions): TTls13ClientEngine;
begin
  Result := TTls13ClientEngine.Create(AOptions);
end;

function TTls13ClientTests.S3Options: TTls13ClientOptions;
begin
  Result := TTls13ClientOptions.Create();
  Result.TestClientHello := UnHex(S3_CLIENT_HELLO);
  Result.TestX25519PrivateKey := UnHex(S3_CLIENT_PRIVATE);
  Result.HostName := 'server';
  Result.VerifyPeer := False;
  Result.LowerRsaFloorForTestsOnly(1024);
end;

function TTls13ClientTests.TestOptions: TTls13ClientOptions;
begin
  Result := TTls13ClientOptions.Create();
  Result.TestClientRandom := UnHex(CLIENT_RANDOM);
  Result.SetTestSessionId(UnHex(SESSION_ID));
  Result.TestX25519PrivateKey := UnHex(CLIENT_PRIVATE);
  Result.HostName := 'www.example.com';
  Result.VerifyPeer := False;
end;

function TTls13ClientTests.AlertFrom(E: TTls13ClientEngine; const AData: string): Int;
begin
  Result := -1;
  E.FeedCiphertext(AData);
  try
    if E.Connected() then
      E.ReadString()
    else
      E.Handshake();
  except
    on X: ETlsAlert do
    begin
      Result := X.Alert;
      AssertTrue('the engine is dead', E.Dead);
    end;
  end;
end;

{ The alert a ServerHello with body ABody draws, checking it went out as a
  plaintext alert record. }
function TTls13ClientTests.ShAlert(const ABody: string): Int;
var
  E: TTls13ClientEngine;
  Outp: string;
begin
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  Result := Self.AlertFrom(E, HsRecord(TLS_HS_SERVER_HELLO, ABody));
  Outp := E.TakeCiphertext();
  if Result >= 0 then
  begin
    AssertEquals('a plaintext fatal alert', '15030300020' + '2' + ToHex(Chr(Result)), ToHex(Outp));
    AssertEquals('SentAlert', Result, E.SentAlert);
  end;
end;

{ The alert the engine sends when a good ServerHello is followed by
  AMessages sealed under the handshake key; checked on the wire. }
function TTls13ClientTests.EncryptedAlert(const AMessages: string;
  AOptions: TTls13ClientOptions): Int;
var
  E: TTls13ClientEngine;
  S: TFakeServer;
begin
  if AOptions = nil then
    AOptions := Self.TestOptions();
  E := Self.NewEngine(AOptions);
  S := TFakeServer.Create(tcsAes128GcmSha256);
  E.Handshake();
  S.TakeClientHello(E.TakeCiphertext());
  Result := Self.AlertFrom(E, S.Accept() + S.Seal(AMessages));
  if Result >= 0 then
    AssertEquals('the alert on the wire', Result, S.OpenAlert(E.TakeCiphertext()));
end;

{ The alert RFC 8448 section 3's ClientHello and ServerHello followed by
  AFlight (EE..Finished handshake bytes, sealed here) draw. }
function TTls13ClientTests.Rfc8448FlightAlert(const AFlight: string;
  AOptions: TTls13ClientOptions; out E: TTls13ClientEngine): Int;
var
  P: TTls13RecordProtection;
begin
  if AOptions = nil then
    AOptions := Self.S3Options();
  E := Self.NewEngine(AOptions);
  E.Handshake();
  E.TakeCiphertext();
  P := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, UnHex(S3_SERVER_HS_KEY),
    UnHex(S3_SERVER_HS_IV));
  Result := Self.AlertFrom(E, UnHex(S3_SH_RECORD) + P.Seal(TLS_CT_HANDSHAKE, AFlight));
end;

{ Offsets of the messages in RFC 8448 section 3's server flight. }
function FlightOffset(const AFlight: string; AType: Int): Int;
var
  Pos, Len: Int;
begin
  Pos := 0;
  while Pos + 4 <= Length(AFlight) do
  begin
    if Byte(AFlight[Pos]) = AType then
      Exit(Pos);
    Len := (Byte(AFlight[Pos + 1]) shl 16) or (Byte(AFlight[Pos + 2]) shl 8) or Byte(AFlight[Pos + 3]);
    Pos := Pos + 4 + Len;
  end;
  Result := -1;
end;

function FlipByte(const S: string; AIndex: Int; AMask: Int): string;
begin
  Result := Copy(S, 0, AIndex) + Chr(Byte(S[AIndex]) xor AMask) +
    Copy(S, AIndex + 1, Length(S) - AIndex - 1);
end;

{ ---- ClientHello ---- }

procedure TTls13ClientTests.TestClientHello_DesignContents;
var
  O: TTls13ClientOptions;
  E: TTls13ClientEngine;
  Outp, Hello, Pub, Expected: string;
begin
  O := Self.TestOptions();
  O.AddAlpn('h2');
  O.AddAlpn('http/1.1');
  E := Self.NewEngine(O);
  AssertTrue('the ClientHello is ready to send', E.Handshake() = twWrite);
  Outp := E.TakeCiphertext();
  AssertTrue('then the engine waits for the server', E.Handshake() = twRead);
  AssertEquals('record header, version 0x0301', '160301', ToHex(Copy(Outp, 0, 3)));
  Hello := Copy(Outp, 5, Length(Outp) - 5);
  Pub := X25519PublicKey(UnHex(CLIENT_PRIVATE));
  Expected :=
    TlsU16($0303) + UnHex(CLIENT_RANDOM) + TlsVector8(UnHex(SESSION_ID)) +
    TlsVector16(UnHex('130313021301')) + TlsVector8(Chr(0)) +
    TlsVector16(
      TlsExtensionBytes(0, TlsVector16(Chr(0) + TlsVector16('www.example.com'))) +
      TlsExtensionBytes(43, UnHex('020304')) +
      TlsExtensionBytes(10, UnHex('0002001d')) +
      TlsExtensionBytes(51, TlsVector16(UnHex('001d') + TlsVector16(Pub))) +
      TlsExtensionBytes(13, UnHex('000e0807080408050806040304010501')) +
      TlsExtensionBytes(16, TlsVector16(TlsVector8('h2') + TlsVector8('http/1.1'))));
  AssertEquals('the ClientHello', ToHex(TlsHandshakeMessage(1, Expected)), ToHex(Hello));
  AssertEquals('record length', Length(Hello), (Byte(Outp[3]) shl 8) or Byte(Outp[4]));
end;

procedure TTls13ClientTests.TestClientHello_NoSniForIpLiteral;
var
  O: TTls13ClientOptions;
  E: TTls13ClientEngine;
  Offer: TTls13Offer;
begin
  O := Self.TestOptions();
  O.HostName := '127.0.0.1';
  E := Self.NewEngine(O);
  E.Handshake();
  Offer := ParseClientHelloOffer(PlainHandshake(E.TakeCiphertext()));
  AssertFalse('no server_name', Offer.SentExtension(TLS_EXT_SERVER_NAME));
  AssertFalse('no ALPN', Offer.SentExtension(TLS_EXT_ALPN));
  AssertEquals('suites', 3, Offer.CipherSuites.Count);
  AssertEquals('ChaCha20 first', TLS_CHACHA20_POLY1305_SHA256, Offer.CipherSuites[0]);
  O.HostName := '::1';
  E := Self.NewEngine(O);
  E.Handshake();
  Offer := ParseClientHelloOffer(PlainHandshake(E.TakeCiphertext()));
  AssertFalse('no server_name for IPv6', Offer.SentExtension(TLS_EXT_SERVER_NAME));
end;

{ ---- RFC 8448 ---- }

procedure TTls13ClientTests.CheckRfc8448Section3(AChunking: Int);
var
  E: TTls13ClientEngine;
  Server, Outp, Got: string;
  I, Next: Int;
  R: TTestBytes;
begin
  E := Self.NewEngine(Self.S3Options());
  AssertTrue('ClientHello to send', E.Handshake() = twWrite);
  AssertEquals('the ClientHello record', S3_CH_RECORD, ToHex(E.TakeCiphertext()));
  AssertTrue('waiting for the server', E.Handshake() = twRead);
  Server := UnHex(S3_SH_RECORD) + UnHex(S3_SERVER_HS_RECORD);
  Outp := '';
  if AChunking = 0 then
  begin
    E.FeedCiphertext(UnHex(S3_SH_RECORD));
    AssertTrue('ServerHello: still reading', E.Handshake() = twRead);
    AssertEquals('server handshake key', S3_SERVER_HS_KEY, ToHex(E.ReadProtection.Key));
    AssertEquals('server handshake iv', S3_SERVER_HS_IV, ToHex(E.ReadProtection.IV));
    AssertEquals('client handshake key', S3_CLIENT_HS_KEY, ToHex(E.WriteProtection.Key));
    AssertEquals('client handshake iv', S3_CLIENT_HS_IV, ToHex(E.WriteProtection.IV));
    AssertTrue('AES-128-GCM', E.NegotiatedCipherSuite() = tcsAes128GcmSha256);
    E.FeedCiphertext(UnHex(S3_SERVER_HS_RECORD));
    AssertTrue('the client Finished to send', E.Handshake() = twWrite);
    Outp := E.TakeCiphertext();
  end
  else
  begin
    R := TTestBytes.Create(UInt64(AChunking));
    I := 0;
    while I < Length(Server) do
    begin
      if AChunking = 1 then
        Next := I + 1
      else
        Next := I + 1 + R.Below(300);
      if Next > Length(Server) then
        Next := Length(Server);
      E.FeedCiphertext(Copy(Server, I, Next - I));
      I := Next;
      E.Handshake();
      Outp := Outp + E.TakeCiphertext();
      if I < Length(Server) then
        AssertFalse('not connected before the last byte', E.Connected());
    end;
  end;
  AssertEquals('the client Finished record, byte for byte', S3_CLIENT_FIN_RECORD, ToHex(Outp));
  AssertTrue('connected', E.Connected());
  AssertTrue('handshake complete', E.Handshake() = twNone);
  AssertEquals('server application key', S3_SERVER_AP_KEY, ToHex(E.ReadProtection.Key));
  AssertEquals('server application iv', S3_SERVER_AP_IV, ToHex(E.ReadProtection.IV));
  AssertEquals('client application key', S3_CLIENT_AP_KEY, ToHex(E.WriteProtection.Key));
  AssertEquals('client application iv', S3_CLIENT_AP_IV, ToHex(E.WriteProtection.IV));
  AssertEquals('no ALPN', '', E.NegotiatedAlpn());
  AssertEquals('one certificate', 1, E.ServerCertificates.Count);
  AssertEquals('CN=rsa', 'rsa', E.ServerCertificates[0].Subject.CommonName());

  { NewSessionTicket and the server's data, one byte at a time when
    chunking }
  Server := UnHex(S3_NST_RECORD) + UnHex(S3_SERVER_APP_RECORD);
  Got := '';
  if AChunking = 0 then
  begin
    E.FeedCiphertext(Server);
    Got := E.ReadString();
  end
  else
    for I := 0 to Length(Server) - 1 do
    begin
      E.FeedCiphertext(Copy(Server, I, 1));
      Got := Got + E.ReadString();
    end;
  AssertEquals('the server''s data', S3_CLIENT_APP_PAYLOAD, ToHex(Got));
  AssertEquals('nothing more', '', E.ReadString());
  AssertTrue('wants more', E.LastWant() = twRead);

  AssertEquals('Write returns the length', 50, E.Write(UnHex(S3_CLIENT_APP_PAYLOAD)));
  AssertEquals('the client data record, byte for byte', S3_CLIENT_APP_RECORD,
    ToHex(E.TakeCiphertext()));

  E.FeedCiphertext(UnHex(S3_SERVER_ALERT_RECORD));
  AssertEquals('end of stream', '', E.ReadString());
  AssertTrue('the peer closed', E.PeerClosed);
  AssertFalse('not an error', E.Dead);
  AssertTrue('no more to read', E.LastWant() = twNone);
  E.Shutdown();
  AssertEquals('the client close_notify, byte for byte', S3_CLIENT_ALERT_RECORD,
    ToHex(E.TakeCiphertext()));
end;

procedure TTls13ClientTests.TestRfc8448_Section3_Replay;
begin
  Self.CheckRfc8448Section3(0);
end;

procedure TTls13ClientTests.TestRfc8448_Section3_ByteAtATime;
begin
  Self.CheckRfc8448Section3(1);
end;

procedure TTls13ClientTests.TestRfc8448_Section3_RandomPieces;
var
  Seed: Int;
begin
  for Seed := 2 to 9 do
    Self.CheckRfc8448Section3(Seed);
end;

procedure TTls13ClientTests.TestRfc8448_Section7_CompatibilityMode;
var
  O: TTls13ClientOptions;
  E: TTls13ClientEngine;
begin
  O := Self.S3Options();
  O.TestClientHello := UnHex(S7_CLIENT_HELLO);
  O.TestX25519PrivateKey := UnHex(S7_CLIENT_PRIVATE);
  E := Self.NewEngine(O);
  E.Handshake();
  AssertEquals('the ClientHello record', S7_CH_RECORD, ToHex(E.TakeCiphertext()));
  E.FeedCiphertext(UnHex(S7_SH_RECORD));
  E.FeedCiphertext(UnHex(S7_SERVER_CCS_RECORD));
  AssertTrue('reading', E.Handshake() = twRead);
  AssertEquals('server handshake key', S7_SERVER_HS_KEY, ToHex(E.ReadProtection.Key));
  AssertEquals('client handshake key', S7_CLIENT_HS_KEY, ToHex(E.WriteProtection.Key));
  E.FeedCiphertext(UnHex(S7_SERVER_HS_RECORD));
  AssertTrue('the second flight', E.Handshake() = twWrite);
  AssertEquals('change_cipher_spec, then Finished, byte for byte',
    S7_CLIENT_CCS_RECORD + S7_CLIENT_FIN_RECORD, ToHex(E.TakeCiphertext()));
  AssertTrue('connected', E.Connected());
  AssertEquals('server application key', S7_SERVER_AP_KEY, ToHex(E.ReadProtection.Key));
  AssertEquals('client application key', S7_CLIENT_AP_KEY, ToHex(E.WriteProtection.Key));
  E.Shutdown();
  AssertEquals('close_notify, byte for byte', S7_CLIENT_ALERT_RECORD, ToHex(E.TakeCiphertext()));
end;

procedure TTls13ClientTests.TestChangeCipherSpec_SecondIsUnexpected;
var
  O: TTls13ClientOptions;
  E: TTls13ClientEngine;
begin
  O := Self.S3Options();
  O.TestClientHello := UnHex(S7_CLIENT_HELLO);
  O.TestX25519PrivateKey := UnHex(S7_CLIENT_PRIVATE);
  E := Self.NewEngine(O);
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('a second change_cipher_spec', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.AlertFrom(E, UnHex(S7_SH_RECORD) + UnHex(S7_SERVER_CCS_RECORD) + UnHex(S7_SERVER_CCS_RECORD)));
  E := Self.NewEngine(O);
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('a change_cipher_spec that is not 1', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.AlertFrom(E, UnHex(S7_SH_RECORD) + UnHex('140303000102')));
end;

procedure TTls13ClientTests.TestRfc8448_Section5_HrrForP256;
var
  O: TTls13ClientOptions;
  E: TTls13ClientEngine;
begin
  O := Self.S3Options();
  O.TestClientHello := UnHex(S5_CLIENT_HELLO1);
  O.TestX25519PrivateKey := UnHex(S5_CLIENT_PRIVATE);
  E := Self.NewEngine(O);
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('P-256 is not supported', TLS_ALERT_HANDSHAKE_FAILURE,
    Self.AlertFrom(E, UnHex(S5_HRR_RECORD)));
  AssertEquals('the alert, in plaintext', '150303000202' + '28', ToHex(E.TakeCiphertext()));
end;

procedure TTls13ClientTests.TestHelloRetryRequest_CookieOnly;
var
  E: TTls13ClientEngine;
  S: TFakeServer;
  Hello1, Hello2, Hrr, Outp, Cookie: string;
  Offer: TTls13Offer;
begin
  E := Self.NewEngine(Self.TestOptions());
  S := TFakeServer.Create(tcsAes256GcmSha384);
  E.Handshake();
  S.TakeClientHello(E.TakeCiphertext());
  Hello1 := S.ClientHello;
  Cookie := 'a stateless server''s cookie';
  Hrr := TlsHandshakeMessage(TLS_HS_SERVER_HELLO,
    ShBody(TlsHelloRetryRandom(), UnHex(SESSION_ID), TLS_AES_256_GCM_SHA384,
      ExtVersion(TLS_VERSION_13) + TlsExtensionBytes(TLS_EXT_COOKIE, TlsVector16(Cookie))));
  E.FeedCiphertext(TlsPlaintextRecords(TLS_CT_HANDSHAKE, Hrr));
  AssertTrue('the second ClientHello to send', E.Handshake() = twWrite);
  AssertTrue('retried', E.HelloRetried);
  Outp := E.TakeCiphertext();
  { the compatibility-mode change_cipher_spec waits for the encrypted
    flight }
  AssertEquals('a handshake record of version 0x0303', '160303', ToHex(Copy(Outp, 0, 3)));
  Hello2 := PlainHandshake(Outp);
  AssertEquals('ClientHello1 with the cookie appended', ToHex(ClientHelloWithCookie(Hello1, Cookie)),
    ToHex(Hello2));
  Offer := ParseClientHelloOffer(Hello2);
  AssertTrue('a cookie extension', Offer.SentExtension(TLS_EXT_COOKIE));
  AssertEquals('same random', CLIENT_RANDOM, ToHex(Offer.Random));
  AssertEquals('same key share', ToHex(X25519PublicKey(UnHex(CLIENT_PRIVATE))), ToHex(Offer.X25519KeyShare));

  { the server's transcript: message_hash(Hash(CH1)), HRR, CH2, SH }
  S.Offer := Offer;
  S.Transcript := TlsHandshakeMessage(TLS_HS_MESSAGE_HASH, HashOf(S.Hash, Hello1)) + Hrr + Hello2;
  Outp := S.Accept();
  E.FeedCiphertext(Outp);
  E.FeedCiphertext(S.Seal(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(''))));
  AssertTrue('reading', E.Handshake() = twRead);
  AssertTrue('the EncryptedExtensions opened under the agreed key',
    E.State = hsWaitCertificateOrRequest);
  AssertTrue('AES-256-GCM', E.NegotiatedCipherSuite() = tcsAes256GcmSha384);
end;

procedure TTls13ClientTests.TestHelloRetryRequest_Faults;
var
  E: TTls13ClientEngine;
  Cookie, Hrr: string;
begin
  Cookie := TlsExtensionBytes(TLS_EXT_COOKIE, TlsVector16('c'));
  Hrr := ShBody(TlsHelloRetryRandom(), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
    ExtVersion(TLS_VERSION_13) + Cookie);
  { a second HelloRetryRequest }
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  E.FeedCiphertext(HsRecord(TLS_HS_SERVER_HELLO, Hrr));
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('a second HelloRetryRequest', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.AlertFrom(E, HsRecord(TLS_HS_SERVER_HELLO, Hrr)));
  { a ServerHello after it with another suite }
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  E.FeedCiphertext(HsRecord(TLS_HS_SERVER_HELLO, Hrr));
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('suite changed after the HelloRetryRequest', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.AlertFrom(E, HsRecord(TLS_HS_SERVER_HELLO,
      ShBody(UnHex(SESSION_ID), UnHex(SESSION_ID), TLS_CHACHA20_POLY1305_SHA256,
        ExtKeyShare(TLS_GROUP_X25519, ServerPublic()) + ExtVersion(TLS_VERSION_13)))));
  AssertEquals('a HelloRetryRequest that changes nothing', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(TlsHelloRetryRandom(), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtVersion(TLS_VERSION_13))));
  AssertEquals('a HelloRetryRequest for x25519, already sent', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(TlsHelloRetryRandom(), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtVersion(TLS_VERSION_13) + TlsExtensionBytes(TLS_EXT_KEY_SHARE, TlsU16(TLS_GROUP_X25519)))));
  AssertEquals('a HelloRetryRequest for P-256, not offered', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(TlsHelloRetryRandom(), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtVersion(TLS_VERSION_13) + TlsExtensionBytes(TLS_EXT_KEY_SHARE, TlsU16(TLS_GROUP_SECP256R1)))));
  AssertEquals('an empty cookie', TLS_ALERT_DECODE_ERROR,
    Self.ShAlert(ShBody(TlsHelloRetryRandom(), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtVersion(TLS_VERSION_13) + TlsExtensionBytes(TLS_EXT_COOKIE, TlsVector16('')))));
  AssertEquals('a HelloRetryRequest with an unoffered extension', TLS_ALERT_UNSUPPORTED_EXTENSION,
    Self.ShAlert(ShBody(TlsHelloRetryRandom(), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtVersion(TLS_VERSION_13) + Cookie + TlsExtensionBytes(1000, ''))));
end;

procedure TTls13ClientTests.TestServerHello_Faults;
var
  Good, Random12: string;
begin
  Good := ExtKeyShare(TLS_GROUP_X25519, ServerPublic()) + ExtVersion(TLS_VERSION_13);
  AssertEquals('TLS 1.2: no supported_versions', TLS_ALERT_PROTOCOL_VERSION,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), $C02F, '')));
  AssertEquals('TLS 1.2 without any extensions block', TLS_ALERT_PROTOCOL_VERSION,
    Self.ShAlert(TlsU16($0303) + UnHex(CLIENT_RANDOM) + TlsVector8(UnHex(SESSION_ID)) +
      TlsU16($C02F) + TlsU8(0)));
  AssertEquals('supported_versions selecting TLS 1.2', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtKeyShare(TLS_GROUP_X25519, ServerPublic()) + ExtVersion(TLS_VERSION_12))));
  Random12 := Copy(UnHex(CLIENT_RANDOM), 0, 24) + TlsDowngradeSentinel(True);
  AssertEquals('the TLS 1.2 downgrade sentinel', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(Random12, UnHex(SESSION_ID), $C02F, '')));
  Random12 := Copy(UnHex(CLIENT_RANDOM), 0, 24) + TlsDowngradeSentinel(False);
  AssertEquals('the TLS 1.1 downgrade sentinel', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(Random12, UnHex(SESSION_ID), $C02F, '')));
  AssertEquals('a suite not offered', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), $1304, Good)));
  AssertEquals('a wrong session id echo', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(CLIENT_RANDOM), TLS_AES_128_GCM_SHA256, Good)));
  AssertEquals('an empty session id echo', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), '', TLS_AES_128_GCM_SHA256, Good)));
  AssertEquals('a compression method', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(TlsU16($0303) + UnHex(CLIENT_RANDOM) + TlsVector8(UnHex(SESSION_ID)) +
      TlsU16(TLS_AES_128_GCM_SHA256) + TlsU8(1) + TlsVector16(Good)));
  AssertEquals('no key_share', TLS_ALERT_MISSING_EXTENSION,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtVersion(TLS_VERSION_13))));
  AssertEquals('a P-256 key share', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtKeyShare(TLS_GROUP_SECP256R1, ServerPublic()) + ExtVersion(TLS_VERSION_13))));
  AssertEquals('a short x25519 share', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtKeyShare(TLS_GROUP_X25519, 'short') + ExtVersion(TLS_VERSION_13))));
  AssertEquals('a small-order x25519 share (zero secret)', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtKeyShare(TLS_GROUP_X25519, Zeros(32)) + ExtVersion(TLS_VERSION_13))));
  AssertEquals('pre_shared_key, not offered', TLS_ALERT_UNSUPPORTED_EXTENSION,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      Good + TlsExtensionBytes(TLS_EXT_PRE_SHARED_KEY, TlsU16(0)))));
  AssertEquals('ALPN in a ServerHello', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      Good + TlsExtensionBytes(TLS_EXT_ALPN, TlsVector16(TlsVector8('h2'))))));
  AssertEquals('an unknown extension', TLS_ALERT_UNSUPPORTED_EXTENSION,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      Good + TlsExtensionBytes($FF01, Chr(0)))));
  AssertEquals('a repeated extension', TLS_ALERT_DECODE_ERROR,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      Good + ExtVersion(TLS_VERSION_13))));
  AssertEquals('a good ServerHello draws no alert', -1,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256, Good)));
end;

procedure TTls13ClientTests.TestServerHello_Malformed;
var
  Good, Body: string;
  E: TTls13ClientEngine;
begin
  Good := ExtKeyShare(TLS_GROUP_X25519, ServerPublic()) + ExtVersion(TLS_VERSION_13);
  Body := ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256, Good);
  AssertEquals('truncated', TLS_ALERT_DECODE_ERROR, Self.ShAlert(Copy(Body, 0, Length(Body) - 1)));
  AssertEquals('truncated in the random', TLS_ALERT_DECODE_ERROR, Self.ShAlert(Copy(Body, 0, 20)));
  AssertEquals('trailing bytes', TLS_ALERT_DECODE_ERROR, Self.ShAlert(Body + Chr(0)));
  AssertEquals('an extension longer than its block', TLS_ALERT_DECODE_ERROR,
    Self.ShAlert(TlsU16($0303) + UnHex(CLIENT_RANDOM) + TlsVector8(UnHex(SESSION_ID)) +
      TlsU16(TLS_AES_128_GCM_SHA256) + TlsU8(0) + TlsU16(Length(Good)) +
      Copy(Good, 0, Length(Good) - 2) + TlsU16(9) + Chr(0)));
  AssertEquals('a session id over 32 bytes', TLS_ALERT_DECODE_ERROR,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID) + 'x', TLS_AES_128_GCM_SHA256, Good)));
  AssertEquals('supported_versions with trailing bytes', TLS_ALERT_DECODE_ERROR,
    Self.ShAlert(ShBody(UnHex(CLIENT_RANDOM), UnHex(SESSION_ID), TLS_AES_128_GCM_SHA256,
      ExtKeyShare(TLS_GROUP_X25519, ServerPublic()) +
      TlsExtensionBytes(TLS_EXT_SUPPORTED_VERSIONS, TlsU16(TLS_VERSION_13) + Chr(0)))));
  { a handshake message announcing more than the limit }
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('a handshake message too large', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.AlertFrom(E, TlsPlaintextRecords(TLS_CT_HANDSHAKE, TlsU8(2) + TlsU24(TLS_MAX_HANDSHAKE_MESSAGE + 1))));
  { an announced length longer than what follows just waits }
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  E.FeedCiphertext(TlsPlaintextRecords(TLS_CT_HANDSHAKE, TlsU8(2) + TlsU24(Length(Body) + 10) + Body));
  AssertTrue('waits for the rest', E.Handshake() = twRead);
  { a plaintext record over 2^14 }
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('a plaintext record over 2^14', TLS_ALERT_RECORD_OVERFLOW,
    Self.AlertFrom(E, TlsRecordHeader(TLS_CT_HANDSHAKE, TLS_MAX_PLAINTEXT + 1)));
end;

procedure TTls13ClientTests.TestUnexpectedMessages;
var
  E: TTls13ClientEngine;
  Ee, Cert, Fin: string;
begin
  Ee := TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(''));
  Cert := TlsHandshakeMessage(TLS_HS_CERTIFICATE, TlsVector8('') + TlsVector24(''));
  Fin := TlsHandshakeMessage(TLS_HS_FINISHED, Zeros(32));
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('EncryptedExtensions in plaintext first', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.AlertFrom(E, TlsPlaintextRecords(TLS_CT_HANDSHAKE, Ee)));
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('application data before keys', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.AlertFrom(E, TlsPlaintextRecords(TLS_CT_APPLICATION_DATA, 'hello')));
  AssertEquals('Certificate before EncryptedExtensions', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.EncryptedAlert(Cert, nil));
  AssertEquals('Finished straight after EncryptedExtensions', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.EncryptedAlert(Ee + Fin, nil));
  AssertEquals('a second ServerHello', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.EncryptedAlert(TlsHandshakeMessage(TLS_HS_SERVER_HELLO, ''), nil));
  AssertEquals('an unknown handshake type', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.EncryptedAlert(TlsHandshakeMessage(99, ''), nil));
  AssertEquals('KeyUpdate during the handshake', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.EncryptedAlert(Ee + BuildKeyUpdate(0), nil));
end;

procedure TTls13ClientTests.TestEncryptedExtensions_Faults;
var
  O: TTls13ClientOptions;
  Alpn: string;
begin
  Alpn := TlsExtensionBytes(TLS_EXT_ALPN, TlsVector16(TlsVector8('http/1.1')));
  O := Self.TestOptions();
  O.AddAlpn('h2');
  AssertEquals('an ALPN protocol not offered', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.EncryptedAlert(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(Alpn)), O));
  AssertEquals('ALPN when none was offered', TLS_ALERT_UNSUPPORTED_EXTENSION,
    Self.EncryptedAlert(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(Alpn)), nil));
  O := Self.TestOptions();
  O.AddAlpn('h2');
  AssertEquals('two ALPN protocols', TLS_ALERT_DECODE_ERROR,
    Self.EncryptedAlert(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(
      TlsExtensionBytes(TLS_EXT_ALPN, TlsVector16(TlsVector8('h2') + TlsVector8('h2'))))), O));
  AssertEquals('key_share in EncryptedExtensions', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.EncryptedAlert(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(
      ExtKeyShare(TLS_GROUP_X25519, ServerPublic()))), nil));
  AssertEquals('server_name with content', TLS_ALERT_DECODE_ERROR,
    Self.EncryptedAlert(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(
      TlsExtensionBytes(TLS_EXT_SERVER_NAME, Chr(0)))), nil));
  AssertEquals('early_data, not offered', TLS_ALERT_UNSUPPORTED_EXTENSION,
    Self.EncryptedAlert(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(
      TlsExtensionBytes(TLS_EXT_EARLY_DATA, ''))), nil));
  AssertEquals('trailing bytes', TLS_ALERT_DECODE_ERROR,
    Self.EncryptedAlert(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16('') + Chr(0)), nil));
  AssertEquals('truncated', TLS_ALERT_DECODE_ERROR,
    Self.EncryptedAlert(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, Chr(0)), nil));
end;

procedure TTls13ClientTests.TestEncryptedExtensions_Alpn;
var
  O: TTls13ClientOptions;
  E: TTls13ClientEngine;
  S: TFakeServer;
begin
  O := Self.TestOptions();
  O.AddAlpn('h2');
  O.AddAlpn('http/1.1');
  E := Self.NewEngine(O);
  S := TFakeServer.Create(tcsChaCha20Poly1305Sha256);
  E.Handshake();
  S.TakeClientHello(E.TakeCiphertext());
  E.FeedCiphertext(S.Accept());
  E.FeedCiphertext(S.Seal(TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(
    TlsExtensionBytes(TLS_EXT_ALPN, TlsVector16(TlsVector8('http/1.1')))))));
  AssertTrue('reading', E.Handshake() = twRead);
  AssertEquals('ALPN', 'http/1.1', E.NegotiatedAlpn());
  AssertTrue('ChaCha20-Poly1305', E.NegotiatedCipherSuite() = tcsChaCha20Poly1305Sha256);
end;

procedure TTls13ClientTests.TestHandshakeReassembly;
var
  E: TTls13ClientEngine;
  S: TFakeServer;
  Ee, Cert, Both: string;
  I: Int;
begin
  Ee := TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(''));
  Cert := TlsHandshakeMessage(TLS_HS_CERTIFICATE, TlsVector8('') + TlsVector24(''));
  Both := Ee + Cert;
  { every split point of the two messages across two records reaches the
    empty Certificate (decode_error), so EncryptedExtensions was whole }
  for I := 1 to Length(Both) - 1 do
  begin
    E := Self.NewEngine(Self.TestOptions());
    S := TFakeServer.Create(tcsAes128GcmSha256);
    E.Handshake();
    S.TakeClientHello(E.TakeCiphertext());
    E.FeedCiphertext(S.Accept() + S.Seal(Copy(Both, 0, I)));
    AssertTrue('split at ' + IntToStr(I) + ': waiting', E.Handshake() = twRead);
    AssertEquals('split at ' + IntToStr(I), TLS_ALERT_DECODE_ERROR,
      Self.AlertFrom(E, S.Seal(Copy(Both, I, Length(Both) - I))));
  end;
  { both in one record }
  AssertEquals('one record', TLS_ALERT_DECODE_ERROR, Self.EncryptedAlert(Both, nil));
  { the ServerHello must end its record: a key change follows it }
  E := Self.NewEngine(Self.TestOptions());
  S := TFakeServer.Create(tcsAes128GcmSha256);
  E.Handshake();
  S.TakeClientHello(E.TakeCiphertext());
  Both := S.Accept();
  Both := TlsPlaintextRecords(TLS_CT_HANDSHAKE, Copy(Both, 5, Length(Both) - 5) + Ee);
  AssertEquals('a message after ServerHello in its record', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.AlertFrom(E, Both));
  { an alert inside a handshake message }
  E := Self.NewEngine(Self.TestOptions());
  S := TFakeServer.Create(tcsAes128GcmSha256);
  E.Handshake();
  S.TakeClientHello(E.TakeCiphertext());
  E.FeedCiphertext(S.Accept() + S.Seal(Copy(Ee, 0, 3)));
  E.Handshake();
  AssertEquals('an alert between fragments', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.AlertFrom(E, S.ServerWrite.Seal(TLS_CT_ALERT, Chr(2) + Chr(40))));
end;

procedure TTls13ClientTests.TestCertificate_Faults;
var
  Ee: string;
  E: TTls13ClientEngine;
  S: TFakeServer;
  Rec, Hello: string;
begin
  Ee := TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(''));
  AssertEquals('an empty certificate list', TLS_ALERT_DECODE_ERROR,
    Self.EncryptedAlert(Ee + TlsHandshakeMessage(TLS_HS_CERTIFICATE, TlsVector8('') + TlsVector24('')), nil));
  AssertEquals('a certificate that does not parse', TLS_ALERT_BAD_CERTIFICATE,
    Self.EncryptedAlert(Ee + TlsHandshakeMessage(TLS_HS_CERTIFICATE,
      TlsVector8('') + TlsVector24(TlsVector24('not DER') + TlsVector16(''))), nil));
  AssertEquals('a request context', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.EncryptedAlert(Ee + TlsHandshakeMessage(TLS_HS_CERTIFICATE,
      TlsVector8('x') + TlsVector24(TlsVector24('not DER') + TlsVector16(''))), nil));
  AssertEquals('an entry extension not offered', TLS_ALERT_UNSUPPORTED_EXTENSION,
    Self.EncryptedAlert(Ee + TlsHandshakeMessage(TLS_HS_CERTIFICATE,
      TlsVector8('') + TlsVector24(TlsVector24('not DER') +
      TlsVector16(TlsExtensionBytes(TLS_EXT_STATUS_REQUEST, '')))), nil));
  AssertEquals('an entry overrunning the list', TLS_ALERT_DECODE_ERROR,
    Self.EncryptedAlert(Ee + TlsHandshakeMessage(TLS_HS_CERTIFICATE,
      TlsVector8('') + TlsVector24(TlsU24(100) + 'abc')), nil));
  { a record whose tag does not verify }
  E := Self.NewEngine(Self.TestOptions());
  S := TFakeServer.Create(tcsAes128GcmSha256);
  E.Handshake();
  S.TakeClientHello(E.TakeCiphertext());
  Hello := S.Accept();
  Rec := S.Seal(Ee);
  Rec := FlipByte(Rec, Length(Rec) - 1, 1);
  AssertEquals('bad_record_mac', TLS_ALERT_BAD_RECORD_MAC, Self.AlertFrom(E, Hello + Rec));
  { a plaintext handshake record once the keys are in }
  E := Self.NewEngine(Self.TestOptions());
  S := TFakeServer.Create(tcsAes128GcmSha256);
  E.Handshake();
  S.TakeClientHello(E.TakeCiphertext());
  AssertEquals('plaintext after the keys', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.AlertFrom(E, S.Accept() + TlsPlaintextRecords(TLS_CT_HANDSHAKE, Ee)));
end;

procedure TTls13ClientTests.TestCertificateRequest_Accepted;
var
  Ee, Req: string;
  E: TTls13ClientEngine;
  S: TFakeServer;
begin
  Ee := TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(''));
  Req := TlsHandshakeMessage(TLS_HS_CERTIFICATE_REQUEST, TlsVector8('') + TlsVector16(
    TlsExtensionBytes(TLS_EXT_SIGNATURE_ALGORITHMS, TlsVector16(TlsU16(TLS_SIG_ED25519))) +
    TlsExtensionBytes(1234, 'ignored')));
  E := Self.NewEngine(Self.TestOptions());
  S := TFakeServer.Create(tcsAes128GcmSha256);
  E.Handshake();
  S.TakeClientHello(E.TakeCiphertext());
  E.FeedCiphertext(S.Accept() + S.Seal(Ee + Req));
  AssertTrue('reading', E.Handshake() = twRead);
  AssertTrue('waiting for the Certificate', E.State = hsWaitCertificate);
  AssertTrue('CertificateRequested', E.CertificateRequested);
  AssertEquals('CertificateRequest without signature_algorithms', TLS_ALERT_MISSING_EXTENSION,
    Self.EncryptedAlert(Ee + TlsHandshakeMessage(TLS_HS_CERTIFICATE_REQUEST,
      TlsVector8('') + TlsVector16('')), nil));
  AssertEquals('CertificateRequest with a context', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.EncryptedAlert(Ee + TlsHandshakeMessage(TLS_HS_CERTIFICATE_REQUEST,
      TlsVector8('c') + TlsVector16(TlsExtensionBytes(TLS_EXT_SIGNATURE_ALGORITHMS,
      TlsVector16(TlsU16(TLS_SIG_ED25519))))), nil));
  AssertEquals('two CertificateRequests', TLS_ALERT_UNEXPECTED_MESSAGE,
    Self.EncryptedAlert(Ee + Req + Req, nil));
end;

function SetScheme(const AFlight: string; ACv, AScheme: Int): string;
begin
  Result := Copy(AFlight, 0, ACv + 4) + TlsU16(AScheme) +
    Copy(AFlight, ACv + 6, Length(AFlight) - ACv - 6);
end;

procedure TTls13ClientTests.TestCertificateVerify_Faults;
var
  Flight, Bad: string;
  P: TTls13RecordProtection;
  T: Byte;
  Cv: Int;
  E: TTls13ClientEngine;
  O: TTls13ClientOptions;
begin
  P := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, UnHex(S3_SERVER_HS_KEY),
    UnHex(S3_SERVER_HS_IV));
  AssertTrue('the flight opens', P.Open(UnHex(S3_SERVER_HS_RECORD), T, Flight));
  AssertEquals('as recorded, it is accepted', -1, Self.Rfc8448FlightAlert(Flight, nil, E));
  AssertTrue('connected', E.Connected());
  Cv := FlightOffset(Flight, TLS_HS_CERTIFICATE_VERIFY);
  AssertTrue('a CertificateVerify', Cv > 0);
  AssertEquals('rsa_pss_rsae_sha256 as recorded', ToHex(TlsU16(TLS_SIG_RSA_PSS_RSAE_SHA256)),
    ToHex(Copy(Flight, Cv + 4, 2)));
  { header 4, scheme 2, length 2, then the signature }
  Bad := FlipByte(Flight, Cv + 4 + 2 + 2 + 10, $01);
  AssertEquals('one bit of the signature', TLS_ALERT_DECRYPT_ERROR, Self.Rfc8448FlightAlert(Bad, nil, E));
  AssertEquals('rsa_pss_rsae_sha384: offered, the signature fails', TLS_ALERT_DECRYPT_ERROR,
    Self.Rfc8448FlightAlert(SetScheme(Flight, Cv, TLS_SIG_RSA_PSS_RSAE_SHA384), nil, E));
  AssertEquals('rsa_pkcs1_sha256: offered, but not for CertificateVerify', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.Rfc8448FlightAlert(SetScheme(Flight, Cv, TLS_SIG_RSA_PKCS1_SHA256), nil, E));
  AssertEquals('ecdsa_secp256r1_sha256 with an RSA key', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.Rfc8448FlightAlert(SetScheme(Flight, Cv, TLS_SIG_ECDSA_SECP256R1_SHA256), nil, E));
  AssertEquals('ecdsa_secp384r1_sha384: offered, not supported', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.Rfc8448FlightAlert(SetScheme(Flight, Cv, TLS_SIG_ECDSA_SECP384R1_SHA384), nil, E));
  AssertEquals('ed25519: not offered by RFC 8448''s client', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.Rfc8448FlightAlert(SetScheme(Flight, Cv, TLS_SIG_ED25519), nil, E));
  AssertEquals('an unknown scheme', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.Rfc8448FlightAlert(SetScheme(Flight, Cv, $0A0A), nil, E));
  Bad := Copy(Flight, 0, Cv) + TlsHandshakeMessage(TLS_HS_CERTIFICATE_VERIFY,
    Copy(Flight, Cv + 4, 132) + Chr(0)) + Copy(Flight, Cv + 4 + 132, Length(Flight) - Cv - 136);
  AssertEquals('trailing bytes', TLS_ALERT_DECODE_ERROR, Self.Rfc8448FlightAlert(Bad, nil, E));
  O := Self.S3Options();
  O.MinRsaBits := 2048;
  AssertEquals('a 1024-bit key under the default floor', TLS_ALERT_BAD_CERTIFICATE,
    Self.Rfc8448FlightAlert(Flight, O, E));
end;

procedure TTls13ClientTests.TestServerFinished_BadMac;
var
  Flight, Bad: string;
  P: TTls13RecordProtection;
  T: Byte;
  Fin: Int;
  E: TTls13ClientEngine;
begin
  P := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, UnHex(S3_SERVER_HS_KEY),
    UnHex(S3_SERVER_HS_IV));
  P.Open(UnHex(S3_SERVER_HS_RECORD), T, Flight);
  Fin := FlightOffset(Flight, TLS_HS_FINISHED);
  Bad := FlipByte(Flight, Length(Flight) - 1, $80);
  AssertEquals('one bit of verify_data', TLS_ALERT_DECRYPT_ERROR, Self.Rfc8448FlightAlert(Bad, nil, E));
  AssertEquals('alert under the client handshake key', ToHex(TlsRecordHeader(23, 19)),
    ToHex(Copy(E.TakeCiphertext(), 0, 5)));
  Bad := Copy(Flight, 0, Fin) + TlsHandshakeMessage(TLS_HS_FINISHED, Copy(Flight, Fin + 4, 31));
  AssertEquals('a short verify_data', TLS_ALERT_DECODE_ERROR, Self.Rfc8448FlightAlert(Bad, nil, E));
end;

procedure TTls13ClientTests.TestPathValidation;
var
  O: TTls13ClientOptions;
  E: TTls13ClientEngine;
  Flight, Der: string;
  P: TTls13RecordProtection;
  T: Byte;
  Store: TTrustStore;
begin
  P := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, UnHex(S3_SERVER_HS_KEY),
    UnHex(S3_SERVER_HS_IV));
  P.Open(UnHex(S3_SERVER_HS_RECORD), T, Flight);
  Self.Rfc8448FlightAlert(Flight, nil, E);
  Der := E.ServerCertificates[0].RawDer;

  O := Self.S3Options();
  O.VerifyPeer := True;
  O.TrustStore := TTrustStore.Create();
  O.VerifyTime := TIME_2020;
  AssertEquals('an untrusted root', TLS_ALERT_UNKNOWN_CA, Self.Rfc8448FlightAlert(Flight, O, E));
  AssertTrue('vrUntrustedRoot', E.VerifyResult = vrUntrustedRoot);

  Store := TTrustStore.Create();
  Store.AddDer(Der);
  O := Self.S3Options();
  O.VerifyPeer := True;
  O.TrustStore := Store;
  O.VerifyTime := TIME_2020;
  O.HostName := 'www.example.com';
  AssertEquals('a host name mismatch', TLS_ALERT_BAD_CERTIFICATE, Self.Rfc8448FlightAlert(Flight, O, E));
  AssertTrue('vrHostnameMismatch', E.VerifyResult = vrHostnameMismatch);

  O.VerifyTime := TIME_2027;
  AssertEquals('expired', TLS_ALERT_CERTIFICATE_EXPIRED, Self.Rfc8448FlightAlert(Flight, O, E));
  AssertTrue('vrExpired', E.VerifyResult = vrExpired);

  O := Self.S3Options();
  O.VerifyPeer := True;
  O.TrustStore := Store;
  O.HostName := '';
  O.VerifyTime := TIME_2020;
  AssertEquals('no host name with verification on', TLS_ALERT_BAD_CERTIFICATE,
    Self.Rfc8448FlightAlert(Flight, O, E));
end;

procedure TTls13ClientTests.TestKeyUpdate;
var
  E: TTls13ClientEngine;
  Server, ClientRx: TTls13RecordProtection;
  T: Byte;
  Content, Outp: string;
  Pos: Int;
  Rec: string;
begin
  { the secrets are RFC 8448's: their keys must be RFC 8448's keys }
  Server := TTls13RecordProtection.Create(tcsAes128GcmSha256, UnHex(S3_SERVER_AP_SECRET));
  AssertEquals('server secret', S3_SERVER_AP_KEY, ToHex(Server.Key));
  ClientRx := TTls13RecordProtection.Create(tcsAes128GcmSha256, UnHex(S3_CLIENT_AP_SECRET));
  AssertEquals('client secret', S3_CLIENT_AP_KEY, ToHex(ClientRx.Key));

  E := Self.NewEngine(Self.S3Options());
  E.Handshake();
  E.TakeCiphertext();
  E.FeedCiphertext(UnHex(S3_SH_RECORD) + UnHex(S3_SERVER_HS_RECORD));
  E.Handshake();
  E.TakeCiphertext();
  AssertTrue('connected', E.Connected());
  Server.SetSequenceNumber(0);
  E.FeedCiphertext(Server.Seal(TLS_CT_HANDSHAKE, BuildKeyUpdate(TLS_KEY_UPDATE_REQUESTED)));
  AssertEquals('no data', '', E.ReadString());
  { the engine's answer: KeyUpdate(update_not_requested) under the old key }
  Outp := E.TakeCiphertext();
  Pos := 0;
  AssertTrue('a record', TryTakeRecord(Outp, Pos, Rec));
  AssertTrue('opens under the old key', ClientRx.Open(Rec, T, Content));
  AssertEquals('KeyUpdate(update_not_requested)', ToHex(BuildKeyUpdate(0)), ToHex(Content));
  AssertEquals('only that', Length(Outp), Pos);
  ClientRx.UpdateTrafficSecret();
  Server.UpdateTrafficSecret();
  AssertEquals('the read key moved on', ToHex(Server.Key), ToHex(E.ReadProtection.Key));
  AssertEquals('the write key moved on', ToHex(ClientRx.Key), ToHex(E.WriteProtection.Key));
  E.Write('after the update');
  AssertTrue('data under the new key', ClientRx.Open(E.TakeCiphertext(), T, Content));
  AssertEquals('data', 'after the update', Content);
  E.FeedCiphertext(Server.Seal(TLS_CT_APPLICATION_DATA, 'server data, new key'));
  AssertEquals('server data under the new key', 'server data, new key', E.ReadString());
  { update_not_requested: no answer }
  E.FeedCiphertext(Server.Seal(TLS_CT_HANDSHAKE, BuildKeyUpdate(TLS_KEY_UPDATE_NOT_REQUESTED)));
  Server.UpdateTrafficSecret();
  E.FeedCiphertext(Server.Seal(TLS_CT_APPLICATION_DATA, 'again'));
  AssertEquals('read after a quiet update', 'again', E.ReadString());
  AssertEquals('nothing sent', '', E.TakeCiphertext());
  { a bad request value }
  AssertEquals('request_update 2', TLS_ALERT_ILLEGAL_PARAMETER,
    Self.AlertFrom(E, Server.Seal(TLS_CT_HANDSHAKE, TlsHandshakeMessage(TLS_HS_KEY_UPDATE, Chr(2)))));
end;

procedure TTls13ClientTests.TestPostHandshake_Faults;
var
  E: TTls13ClientEngine;
  Server: TTls13RecordProtection;
  Failed: Int;
begin
  Server := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, UnHex(S3_SERVER_AP_KEY),
    UnHex(S3_SERVER_AP_IV));
  E := Self.NewEngine(Self.S3Options());
  E.Handshake();
  E.TakeCiphertext();
  E.FeedCiphertext(UnHex(S3_SH_RECORD) + UnHex(S3_SERVER_HS_RECORD));
  E.Handshake();
  E.TakeCiphertext();
  E.FeedCiphertext(Server.Seal(TLS_CT_HANDSHAKE, TlsHandshakeMessage(TLS_HS_CERTIFICATE_REQUEST,
    TlsVector8('x') + TlsVector16(''))));
  Failed := -1;
  try
    E.ReadString();
  except
    on X: ETlsAlert do
      Failed := X.Alert;
  end;
  AssertEquals('a post-handshake CertificateRequest', TLS_ALERT_UNEXPECTED_MESSAGE, Failed);

  E := Self.NewEngine(Self.S3Options());
  E.Handshake();
  E.TakeCiphertext();
  E.FeedCiphertext(UnHex(S3_SH_RECORD) + UnHex(S3_SERVER_HS_RECORD));
  E.Handshake();
  E.TakeCiphertext();
  Server.SetSequenceNumber(0);
  E.FeedCiphertext(Server.Seal(TLS_CT_HANDSHAKE, TlsHandshakeMessage(TLS_HS_NEW_SESSION_TICKET,
    UnHex('0000001e00000000'))));
  Failed := -1;
  try
    E.ReadString();
  except
    on X: ETlsAlert do
      Failed := X.Alert;
  end;
  AssertEquals('a truncated NewSessionTicket', TLS_ALERT_DECODE_ERROR, Failed);
  AssertEquals('sent', TLS_ALERT_DECODE_ERROR, E.SentAlert);
end;

procedure TTls13ClientTests.TestReceivedAlert;
var
  E: TTls13ClientEngine;
  Failed: Int;
  Received: Boolean;
begin
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  E.FeedCiphertext(TlsPlaintextRecords(TLS_CT_ALERT, Chr(2) + Chr(TLS_ALERT_HANDSHAKE_FAILURE)));
  Received := False;
  Failed := -1;
  try
    E.Handshake();
  except
    on X: ETlsAlertReceived do
    begin
      Received := True;
      Failed := X.Alert;
    end;
  end;
  AssertTrue('ETlsAlertReceived', Received);
  AssertEquals('the alert', TLS_ALERT_HANDSHAKE_FAILURE, Failed);
  AssertEquals('ReceivedAlert', TLS_ALERT_HANDSHAKE_FAILURE, E.ReceivedAlert);
  AssertEquals('nothing sent back', '', E.TakeCiphertext());
  AssertEquals('no alert sent', -1, E.SentAlert);
  Received := False;
  try
    E.Handshake();
  except
    on X: ETlsAlert do
      Received := True;
  end;
  AssertTrue('still dead', Received);
  { close_notify during the handshake is an error, not end of stream }
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('close_notify during the handshake', TLS_ALERT_CLOSE_NOTIFY,
    Self.AlertFrom(E, TlsPlaintextRecords(TLS_CT_ALERT, Chr(1) + Chr(0))));
  E := Self.NewEngine(Self.TestOptions());
  E.Handshake();
  E.TakeCiphertext();
  AssertEquals('a malformed alert', TLS_ALERT_DECODE_ERROR,
    Self.AlertFrom(E, TlsPlaintextRecords(TLS_CT_ALERT, Chr(2) + Chr(40) + Chr(0))));
end;

procedure TTls13ClientTests.TestOptions_RsaFloorNotLowerable;
var
  O: TTls13ClientOptions;
  Refused: Boolean;
begin
  O := TTls13ClientOptions.Create();
  AssertEquals('the default floor', 2048, O.MinRsaBits);
  Refused := False;
  try
    O.MinRsaBits := 1024;
  except
    on X: ERangeError do
      Refused := True;
  end;
  AssertTrue('lowering the floor is refused', Refused);
  AssertEquals('the floor is unchanged', 2048, O.MinRsaBits);
  O.MinRsaBits := 3072;
  AssertEquals('raising the floor', 3072, O.MinRsaBits);
  O.LowerRsaFloorForTestsOnly(1024);
  AssertEquals('the test-only entry point', 1024, O.MinRsaBits);
end;

initialization
  RegisterTest(TTls13ClientTests);

end.
