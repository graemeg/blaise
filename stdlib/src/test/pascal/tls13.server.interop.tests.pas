{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Interoperability tests for Security.Tls13.Server against real OpenSSL 3
  and curl clients over loopback.

  For each test the openssl command-line tool makes a fresh test PKI
  (Tls13.Client.Interop.Tests' MakePki: an RSA CA and RSA, P-256 and
  Ed25519 leaves for localhost, plus a P-384 leaf made here), removed
  afterwards.  The test listens on a free loopback port, starts the client
  as a child process, accepts its connection and pumps a
  TTls13ServerEngine over the blocking socket with credentials loaded from
  the PKI files.  'openssl s_client -tls1_3 -verify_return_error' checks
  the chain against the test CA, the host name and the CertificateVerify;
  data goes both ways over its stdin and stdout, 'K' drives a KeyUpdate
  with update_requested and 'Q' its close_notify.  '-groups P-256:X25519'
  makes it send a P-256 share only, so the server answers with a
  HelloRetryRequest.  curl fetches a page from a minimal HTTP/1.1
  responder on the engine, with and without ALPN.

  Every test is ignored, not failed, when no OpenSSL 3 binary (or, for the
  curl tests, no curl) is found. }

unit Tls13.Server.Interop.Tests;

interface

{ Security.Rsa only for LoadFromFiles' default AMinRsaBits, which the
  compiler resolves at the call site (BUG-20261214-default-param-caller-scope) }
uses
  blaise.testing, SysUtils, StrUtils, Generics.Collections, IO.Process, Net.Sockets,
  Security.Tls13.Record, Security.Tls13.Handshake, Security.Tls13.Engine,
  Security.Rsa, Security.Tls13.Server, Tls13.Client.Interop.Tests;

type
  TTls13ServerInteropTests = class(TTestCase)
  private
    FClient: TSubprocess;
    FClientOut: string;
    FListen: Int;
    FFd: Int;
    FPort: UInt16;
    FEngine: TTls13ServerEngine;
    FPkiDir: string;
    function NeedOpenSsl: Boolean;
    function Options(const ALeaf: string): TTls13ServerOptions;
    procedure Listen;
    procedure StartSClient(const AExtra: array of string);
    procedure StartCurl(const ACurl: string; const AExtra: array of string);
    procedure StopClient;
    procedure PollClient(ATimeoutMs: Int);
    procedure WaitClientOutput(const AText: string);
    procedure AcceptAndHandshake(AOptions: TTls13ServerOptions);
    procedure Flush;
    function ReadUntil(const AText: string): string;
    procedure CheckSClient(const ALeaf: string; const AExtra: array of string;
      const AExpectCipher: string);
    procedure CheckCurl(AWithAlpn: Boolean; const ALeaf: string);
  protected
    procedure TearDown; override;
  published
    procedure TestSClient_Aes128Gcm;
    procedure TestSClient_Aes256Gcm;
    procedure TestSClient_ChaCha20Poly1305;
    { RSA key: rsa_pss_rsae_sha256, and _sha512 when the client asks for
      only that. }
    procedure TestSClient_RsaKey;
    procedure TestSClient_EcdsaP256Key;
    procedure TestSClient_EcdsaP384Key;
    procedure TestSClient_Ed25519Key;
    { a P-256 share only: HelloRetryRequest, then the handshake verifies }
    procedure TestSClient_HelloRetryRequest;
    procedure TestSClient_Alpn;
    { 'K': the client's KeyUpdate with update_requested, data both ways
      after it; 'Q': close_notify }
    procedure TestSClient_KeyUpdateAndClose;
    { curl fetches a page over HTTP/1.1, with an RSA and a P-256 key,
      with ALPN http/1.1 and without ALPN }
    procedure TestCurl_Rsa;
    procedure TestCurl_EcdsaP256;
  end;

implementation

const
  CURL_CANDIDATES: array[0..4] of string = ('/opt/homebrew/opt/curl/bin/curl',
    '/usr/local/opt/curl/bin/curl', '/usr/bin/curl', '/usr/local/bin/curl', '/bin/curl');
  EXTRA_FILES: array[0..1] of string = ('p384.key', 'p384.pem');
  HTTP_BODY = 'Hello from the Blaise TLS 1.3 server';

function FindCurl: string;
var
  I: Int;
  R: TProcessOutput;
begin
  Result := '';
  for I := 0 to Length(CURL_CANDIDATES) - 1 do
  begin
    if not FileExists(CURL_CANDIDATES[I]) then
      Continue;
    try
      R := RunProcess(CURL_CANDIDATES[I], ['-V'], '');
    except
      on E: Exception do
        Continue;
    end;
    if (R.ExitCode = 0) and (Pos(' SSL', R.Output) >= 0) then
      Exit(CURL_CANDIDATES[I]);
  end;
end;

{ TTls13ServerInteropTests }

function TTls13ServerInteropTests.NeedOpenSsl: Boolean;
begin
  if OpenSsl3Tool() = '' then
  begin
    Self.Ignore('no OpenSSL 3 command-line tool found');
    Exit(False);
  end;
  FPkiDir := MakePki();
  MakePkiLeaf(FPkiDir, 'p384', ['-newkey', 'ec', '-pkeyopt', 'ec_paramgen_curve:P-384'], []);
  Result := True;
end;

procedure TTls13ServerInteropTests.TearDown;
var
  I: Int;
begin
  if FFd > 0 then
  begin
    Close(FFd);
    FFd := 0;
  end;
  if FListen > 0 then
  begin
    Close(FListen);
    FListen := 0;
  end;
  Self.StopClient();
  FEngine := nil;
  if FPkiDir <> '' then
    for I := 0 to Length(EXTRA_FILES) - 1 do
      if FileExists(FPkiDir + '/' + EXTRA_FILES[I]) then
        DeleteFile(FPkiDir + '/' + EXTRA_FILES[I]);
  RemovePki(FPkiDir);
  FPkiDir := '';
end;

function TTls13ServerInteropTests.Options(const ALeaf: string): TTls13ServerOptions;
begin
  Result := TTls13ServerOptions.Create(TTls13ServerCredentials.LoadFromFiles(
    FPkiDir + '/' + ALeaf + '.pem', FPkiDir + '/' + ALeaf + '.key'));
end;

procedure TTls13ServerInteropTests.Listen;
begin
  FListen := TcpListenEphemeral(IPv4(127, 0, 0, 1), 4, FPort);
  AssertTrue('listening on a free port', FListen > 0);
end;

procedure TTls13ServerInteropTests.PollClient(ATimeoutMs: Int);
var
  O, E: string;
begin
  if FClient = nil then
    Exit;
  if FClient.Read(ATimeoutMs, O, E) then
    FClientOut := FClientOut + O + E;
end;

procedure TTls13ServerInteropTests.WaitClientOutput(const AText: string);
var
  I: Int;
begin
  for I := 0 to 150 do
  begin
    if Pos(AText, FClientOut) >= 0 then
      Exit;
    Self.PollClient(100);
  end;
  Self.Fail('the client did not print "' + AText + '"; it printed: ' + FClientOut);
end;

procedure TTls13ServerInteropTests.StartSClient(const AExtra: array of string);
var
  I: Int;
begin
  FClient := TSubprocess.Create(OpenSsl3Tool());
  FClient.WorkingDirectory := FPkiDir;
  FClient.Args.Add('s_client');
  FClient.Args.Add('-tls1_3');
  FClient.Args.Add('-connect');
  FClient.Args.Add('127.0.0.1:' + IntToStr(FPort));
  FClient.Args.Add('-servername');
  FClient.Args.Add('localhost');
  FClient.Args.Add('-verify_hostname');
  FClient.Args.Add('localhost');
  FClient.Args.Add('-CAfile');
  FClient.Args.Add('ca.pem');
  FClient.Args.Add('-verify_return_error');
  for I := 0 to Length(AExtra) - 1 do
    FClient.Args.Add(AExtra[I]);
  FClientOut := '';
  FClient.Start();
end;

procedure TTls13ServerInteropTests.StartCurl(const ACurl: string; const AExtra: array of string);
var
  I: Int;
begin
  FClient := TSubprocess.Create(ACurl);
  FClient.WorkingDirectory := FPkiDir;
  FClient.Args.Add('--silent');
  FClient.Args.Add('--show-error');
  { at least TLS 1.2: the server speaks only 1.3, so a page fetched is a
    TLS 1.3 connection ('--tlsv1.3' is refused by macOS's curl, which
    negotiates 1.3 all the same) }
  FClient.Args.Add('--tlsv1.2');
  FClient.Args.Add('--max-time');
  FClient.Args.Add('20');
  FClient.Args.Add('--cacert');
  FClient.Args.Add('ca.pem');
  FClient.Args.Add('--resolve');
  FClient.Args.Add('localhost:' + IntToStr(FPort) + ':127.0.0.1');
  for I := 0 to Length(AExtra) - 1 do
    FClient.Args.Add(AExtra[I]);
  FClient.Args.Add('https://localhost:' + IntToStr(FPort) + '/');
  FClientOut := '';
  FClient.Start();
end;

procedure TTls13ServerInteropTests.StopClient;
var
  O, E: string;
begin
  if FClient = nil then
    Exit;
  if FClient.Running() then
    FClient.Kill();
  FClient.ReadToEnd(O, E);
  FClientOut := FClientOut + O + E;
  FClient.WaitForExit();
  FClient := nil;
end;

procedure TTls13ServerInteropTests.Flush;
var
  Data: string;
begin
  Data := FEngine.TakeCiphertext();
  if Data <> '' then
    AssertTrue('send', SendAll(FFd, Data));
end;

procedure TTls13ServerInteropTests.AcceptAndHandshake(AOptions: TTls13ServerOptions);
var
  Want: TTlsWant;
  Data: string;
  Rounds: Int;
begin
  if WaitFd(FListen, False, 15000) <= 0 then
  begin
    Self.PollClient(200);
    Self.Fail('the client did not connect; it printed: ' + FClientOut);
  end;
  FFd := AcceptConn(FListen);
  AssertTrue('accepted', FFd > 0);
  FEngine := TTls13ServerEngine.Create(AOptions);
  Rounds := 0;
  repeat
    try
      Want := FEngine.Handshake();
    except
      on E: ETlsAlert do
      begin
        Self.Flush();
        Self.PollClient(500);
        Self.Fail('the server handshake failed: ' + E.Message + '; the client printed: ' +
          FClientOut);
      end;
    end;
    Self.Flush();
    if Want = twRead then
    begin
      if WaitFd(FFd, False, 15000) <= 0 then
        Self.Fail('timed out in the handshake; the client printed: ' + FClientOut);
      Data := RecvString(FFd, 65536);
      if Data = '' then
      begin
        Self.PollClient(500);
        Self.Fail('the client closed the connection in the handshake: ' + FClientOut);
      end;
      FEngine.FeedCiphertext(Data);
    end;
    Rounds := Rounds + 1;
  until (Want = twNone) or (Rounds > 1000);
  AssertTrue('the handshake completed', FEngine.Connected());
end;

{ Application data from the client until it holds AText. }
function TTls13ServerInteropTests.ReadUntil(const AText: string): string;
var
  Data: string;
  I: Int;
begin
  Result := '';
  for I := 0 to 300 do
  begin
    Result := Result + FEngine.ReadString();
    Self.Flush();
    if Pos(AText, Result) >= 0 then
      Exit;
    if FEngine.PeerClosed then
      Break;
    if WaitFd(FFd, False, 15000) <= 0 then
      Self.Fail('timed out reading "' + AText + '"; got "' + Result + '"; the client printed: ' +
        FClientOut);
    Data := RecvString(FFd, 65536);
    if Data = '' then
      Break;
    FEngine.FeedCiphertext(Data);
  end;
  Result := Result + FEngine.ReadString();
  AssertTrue('the server read "' + AText + '" (got "' + Result + '")', Pos(AText, Result) >= 0);
end;

{ s_client against the engine with ALeaf's credentials: the chain
  verifies, the cipher is AExpectCipher (unless empty), data goes both
  ways. }
procedure TTls13ServerInteropTests.CheckSClient(const ALeaf: string;
  const AExtra: array of string; const AExpectCipher: string);
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.Listen();
  Self.StartSClient(AExtra);
  Self.AcceptAndHandshake(Self.Options(ALeaf));
  FEngine.Write('hello from blaise' + Chr(10));
  Self.Flush();
  Self.WaitClientOutput('hello from blaise');
  AssertTrue('the client verified the chain: ' + FClientOut,
    Pos('Verify return code: 0 (ok)', FClientOut) >= 0);
  if AExpectCipher <> '' then
  begin
    AssertTrue('cipher ' + AExpectCipher + ': ' + FClientOut, Pos(AExpectCipher, FClientOut) >= 0);
    AssertEquals('server cipher', AExpectCipher, TlsCipherSuiteName(FEngine.NegotiatedCipherSuite()));
  end;
  FClient.WriteInput('hello from openssl' + Chr(10));
  Self.ReadUntil('hello from openssl');
end;

procedure TTls13ServerInteropTests.TestSClient_Aes128Gcm;
begin
  CheckSClient('ed25519', ['-ciphersuites', 'TLS_AES_128_GCM_SHA256'], 'TLS_AES_128_GCM_SHA256');
end;

procedure TTls13ServerInteropTests.TestSClient_Aes256Gcm;
begin
  CheckSClient('ed25519', ['-ciphersuites', 'TLS_AES_256_GCM_SHA384'], 'TLS_AES_256_GCM_SHA384');
end;

procedure TTls13ServerInteropTests.TestSClient_ChaCha20Poly1305;
begin
  CheckSClient('ed25519', ['-ciphersuites', 'TLS_CHACHA20_POLY1305_SHA256'],
    'TLS_CHACHA20_POLY1305_SHA256');
end;

procedure TTls13ServerInteropTests.TestSClient_RsaKey;
begin
  CheckSClient('rsa', [], '');
  AssertEquals('rsa_pss_rsae_sha256', TLS_SIG_RSA_PSS_RSAE_SHA256, FEngine.NegotiatedSignatureScheme);
  Self.TearDown();
  CheckSClient('rsa', ['-sigalgs', 'rsa_pss_rsae_sha512'], '');
  AssertEquals('rsa_pss_rsae_sha512', TLS_SIG_RSA_PSS_RSAE_SHA512, FEngine.NegotiatedSignatureScheme);
end;

procedure TTls13ServerInteropTests.TestSClient_EcdsaP256Key;
begin
  CheckSClient('ec', [], '');
  AssertEquals('ecdsa_secp256r1_sha256', TLS_SIG_ECDSA_SECP256R1_SHA256,
    FEngine.NegotiatedSignatureScheme);
end;

procedure TTls13ServerInteropTests.TestSClient_EcdsaP384Key;
begin
  CheckSClient('p384', [], '');
  AssertEquals('ecdsa_secp384r1_sha384', TLS_SIG_ECDSA_SECP384R1_SHA384,
    FEngine.NegotiatedSignatureScheme);
end;

procedure TTls13ServerInteropTests.TestSClient_Ed25519Key;
begin
  CheckSClient('ed25519', [], '');
  AssertEquals('ed25519', TLS_SIG_ED25519, FEngine.NegotiatedSignatureScheme);
end;

procedure TTls13ServerInteropTests.TestSClient_HelloRetryRequest;
begin
  CheckSClient('rsa', ['-groups', 'P-256:X25519'], '');
  AssertTrue('a HelloRetryRequest was sent', FEngine.HelloRetried);
end;

procedure TTls13ServerInteropTests.TestSClient_Alpn;
var
  Opts: TTls13ServerOptions;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.Listen();
  Self.StartSClient(['-alpn', 'imap,blaise-db/1']);
  Opts := Self.Options('ec');
  Opts.AddAlpn('blaise-db/1');
  Self.AcceptAndHandshake(Opts);
  AssertEquals('server ALPN', 'blaise-db/1', FEngine.NegotiatedAlpn());
  FEngine.Write('alpn ok' + Chr(10));
  Self.Flush();
  Self.WaitClientOutput('alpn ok');
  AssertTrue('the client saw the protocol: ' + FClientOut,
    Pos('ALPN protocol: blaise-db/1', FClientOut) >= 0);
end;

procedure TTls13ServerInteropTests.TestSClient_KeyUpdateAndClose;
var
  I: Int;
  Data: string;
begin
  CheckSClient('ed25519', [], '');
  { s_client takes a whole stdin read as the command, so the data line
    goes only once the KeyUpdate has arrived }
  FClient.WriteInput('K' + Chr(10));
  for I := 0 to 100 do
  begin
    FEngine.ReadString();
    Self.Flush();
    if FEngine.KeyUpdatesReceived > 0 then
      Break;
    if WaitFd(FFd, False, 10000) <= 0 then
      Break;
    Data := RecvString(FFd, 65536);
    if Data = '' then
      Break;
    FEngine.FeedCiphertext(Data);
  end;
  AssertEquals('one KeyUpdate received', 1, FEngine.KeyUpdatesReceived);
  FClient.WriteInput('after the update' + Chr(10));
  Self.ReadUntil('after the update');
  FEngine.Write('server data after the update' + Chr(10));
  Self.Flush();
  Self.WaitClientOutput('server data after the update');
  FClient.WriteInput('Q' + Chr(10));
  for I := 0 to 100 do
  begin
    FEngine.ReadString();
    if FEngine.PeerClosed then
      Break;
    if WaitFd(FFd, False, 10000) <= 0 then
      Break;
    Data := RecvString(FFd, 65536);
    if Data = '' then
      Break;
    FEngine.FeedCiphertext(Data);
  end;
  AssertTrue('the client''s close_notify', FEngine.PeerClosed);
end;

{ curl against a minimal HTTP/1.1 responder on the engine. }
procedure TTls13ServerInteropTests.CheckCurl(AWithAlpn: Boolean; const ALeaf: string);
var
  Curl, Request, Response: string;
  Opts: TTls13ServerOptions;
  I: Int;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Curl := FindCurl();
  if Curl = '' then
  begin
    Self.Ignore('no curl with TLS found');
    Exit;
  end;
  Self.Listen();
  if AWithAlpn then
    Self.StartCurl(Curl, ['--http1.1'])
  else
    Self.StartCurl(Curl, ['--no-alpn']);
  Opts := Self.Options(ALeaf);
  if AWithAlpn then
    Opts.AddAlpn('http/1.1');
  Self.AcceptAndHandshake(Opts);
  if AWithAlpn then
    AssertEquals('ALPN', 'http/1.1', FEngine.NegotiatedAlpn())
  else
    AssertEquals('no ALPN', '', FEngine.NegotiatedAlpn());
  Request := Self.ReadUntil(Chr(13) + Chr(10) + Chr(13) + Chr(10));
  AssertTrue('a GET: ' + Request, StartsStr('GET / HTTP/1.1', Request));
  Response := 'HTTP/1.1 200 OK' + Chr(13) + Chr(10) + 'Content-Type: text/plain' + Chr(13) +
    Chr(10) + 'Content-Length: ' + IntToStr(Length(HTTP_BODY)) + Chr(13) + Chr(10) +
    'Connection: close' + Chr(13) + Chr(10) + Chr(13) + Chr(10) + HTTP_BODY;
  FEngine.Write(Response);
  FEngine.Shutdown();
  Self.Flush();
  for I := 0 to 200 do
  begin
    if not FClient.Running() then
      Break;
    Self.PollClient(100);
  end;
  Self.StopClient();
  AssertTrue('curl printed the page: ' + FClientOut, Pos(HTTP_BODY, FClientOut) >= 0);
end;

procedure TTls13ServerInteropTests.TestCurl_Rsa;
begin
  CheckCurl(True, 'rsa');
  Self.TearDown();
  CheckCurl(False, 'rsa');
end;

procedure TTls13ServerInteropTests.TestCurl_EcdsaP256;
begin
  CheckCurl(True, 'ec');
end;

initialization
  RegisterTest(TTls13ServerInteropTests);
end.
