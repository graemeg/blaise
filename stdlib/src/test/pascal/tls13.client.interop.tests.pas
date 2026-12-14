{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Interoperability tests for Security.Tls13.Client against a real OpenSSL 3
  server over loopback.

  For each test the openssl command-line tool makes a fresh test PKI in a
  temporary directory, removed afterwards (an RSA CA, and leaves with an RSA key signed with RSASSA-PSS, a P-256
  key and an Ed25519 key, each for localhost and 127.0.0.1), then runs
  's_server -tls1_3' as a child process on a free port.  The engine is
  pumped over a plain blocking TCP socket; the trust store holds only the
  test CA and verification is on.  Data goes both ways: what the client
  writes appears on the server's stdout, what is written to the server's
  stdin arrives at the client.  s_server's single-letter commands drive a
  KeyUpdate with update_requested ('K') and the server's close_notify
  ('q'); '-stateless' forces a cookie-only HelloRetryRequest and '-verify'
  a CertificateRequest.

  Every test is ignored, not failed, when no OpenSSL 3 binary is found. }

unit Tls13.Client.Interop.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Generics.Collections, IO.Process, Net.Sockets,
  Security.X509, Security.X509.Trust, Security.Tls13.Record, Security.Tls13.Engine, Security.Tls13.Client;

type
  TTls13ClientInteropTests = class(TTestCase)
  private
    FServer: TSubprocess;
    FServerOut: string;
    FFd: Int;
    FEngine: TTls13ClientEngine;
    FPkiDir: string;
    function NeedOpenSsl: Boolean;
    procedure StartServer(const ACert: string; const AExtra: array of string);
    procedure StopServer;
    procedure PollServer(ATimeoutMs: Int);
    procedure WaitServerOutput(const AText: string);
    function Options(const AHost: string): TTls13ClientOptions;
    procedure Connect(AOptions: TTls13ClientOptions);
    procedure Flush;
    procedure ReadClientUntil(const AText: string; var AGot: string);
    procedure Exchange(const ATag: string);
    function ReadToEnd: string;
    function ConnectFails(AOptions: TTls13ClientOptions): Int;
    procedure CheckSuite(const AName: string; ASuite: TTls13CipherSuite);
  protected
    procedure TearDown; override;
  published
    procedure TestSuite_Aes128Gcm;
    procedure TestSuite_Aes256Gcm;
    procedure TestSuite_ChaCha20Poly1305;
    { RSA key, certificate signed with RSASSA-PSS: rsa_pss_rsae
      CertificateVerify. }
    procedure TestRsaPssCertificate;
    procedure TestEcdsaP256Certificate;
    procedure TestEd25519Certificate;
    { s_server -stateless: a cookie-only HelloRetryRequest. }
    procedure TestHelloRetryRequest;
    procedure TestAlpn;
    { the server's KeyUpdate with update_requested, then data both ways }
    procedure TestKeyUpdate;
    { the server asks for a client certificate; the empty Certificate is
      accepted }
    procedure TestCertificateRequest;
    { the server's close_notify is a clean end of stream }
    procedure TestServerCloseNotify;
    { an untrusted CA and a wrong host name fail with verification on }
    procedure TestVerificationFailures;
  end;

{ The OpenSSL 3 command-line tool, '' when there is none (probed once). }
function OpenSsl3Tool: string;

{ A fresh test PKI in a new temporary directory, returned: ca.pem/ca.key
  (an RSA CA) and the leaves rsa, ec and ed25519 (.pem/.key) for localhost
  and 127.0.0.1.  Needs OpenSsl3Tool. }
function MakePki: string;

{ Removes a directory MakePki made. }
procedure RemovePki(const ADir: string);

{ One more leaf in a MakePki directory: AName.pem and AName.key for
  localhost and 127.0.0.1, the key made by AKeyArgs (req's arguments),
  signed by the test CA with ASigOpts.  The caller removes the files. }
procedure MakePkiLeaf(const ADir, AName: string; const AKeyArgs, ASigOpts: array of string);

implementation

const
  OPENSSL_CANDIDATES: array[0..5] of string = ('/opt/homebrew/opt/openssl@3/bin/openssl',
    '/usr/local/opt/openssl@3/bin/openssl', '/opt/homebrew/bin/openssl', '/usr/local/bin/openssl',
    '/usr/bin/openssl', '/bin/openssl');
  PKI_FILES: array[0..7] of string = ('ca.key', 'ca.pem', 'rsa.key', 'rsa.pem', 'ec.key', 'ec.pem',
    'ed25519.key', 'ed25519.pem');

var
  GProbed: Boolean;
  GOpenSsl: string;
  GPkiCount: Int;

function FindOpenSsl: string;
var
  I: Int;
  R: TProcessOutput;
begin
  Result := '';
  for I := 0 to Length(OPENSSL_CANDIDATES) - 1 do
  begin
    if not FileExists(OPENSSL_CANDIDATES[I]) then
      Continue;
    try
      R := RunProcess(OPENSSL_CANDIDATES[I], ['version'], '');
    except
      on E: Exception do
        Continue;
    end;
    { OpenSSL 3 or later: LibreSSL and OpenSSL 1.1 lack 'req -x509 -CA' }
    if (R.ExitCode = 0) and StartsStr('OpenSSL ', R.Output) and
       (Length(R.Output) > 9) and (Byte(R.Output[8]) >= Ord('3')) and
       (Byte(R.Output[9]) = Ord('.')) then
      Exit(OPENSSL_CANDIDATES[I]);
  end;
end;

procedure Ossl(const ADir: string; const AArgs: array of string);
var
  R: TProcessOutput;
begin
  R := RunProcess(GOpenSsl, AArgs, ADir);
  if R.ExitCode <> 0 then
    raise Exception.Create('openssl ' + AArgs[0] + ' failed: ' + R.Error);
end;

{ The leaf ANAME, its key made by AKeyArgs, signed by the CA with ASigOpts. }
procedure MakeLeaf(const ADir, AName: string; const AKeyArgs, ASigOpts: array of string);
var
  Args: TList<string>;
  I: Int;
  A: array of string;
begin
  Args := TList<string>.Create();
  Args.Add('req');
  Args.Add('-x509');
  for I := 0 to Length(AKeyArgs) - 1 do
    Args.Add(AKeyArgs[I]);
  for I := 0 to Length(ASigOpts) - 1 do
    Args.Add(ASigOpts[I]);
  Args.Add('-nodes');
  Args.Add('-keyout');
  Args.Add(AName + '.key');
  Args.Add('-out');
  Args.Add(AName + '.pem');
  Args.Add('-subj');
  Args.Add('/CN=localhost');
  Args.Add('-days');
  Args.Add('3');
  Args.Add('-CA');
  Args.Add('ca.pem');
  Args.Add('-CAkey');
  Args.Add('ca.key');
  Args.Add('-addext');
  Args.Add('subjectAltName=DNS:localhost,IP:127.0.0.1');
  Args.Add('-addext');
  Args.Add('keyUsage=critical,digitalSignature');
  Args.Add('-addext');
  Args.Add('extendedKeyUsage=serverAuth');
  Args.Add('-addext');
  Args.Add('basicConstraints=critical,CA:FALSE');
  SetLength(A, Args.Count);
  for I := 0 to Args.Count - 1 do
    A[I] := Args[I];
  Ossl(ADir, A);
end;

{ A fresh test PKI in a new directory, returned. }
function MakePki: string;
var
  Dir: string;
begin
  GPkiCount := GPkiCount + 1;
  Dir := ExcludeTrailingPathDelimiter(GetTempDir()) + '/blaise-tls13-interop-' +
    IntToStr(GetProcessID()) + '-' + IntToStr(GPkiCount);
  ForceDirectories(Dir);
  Result := Dir;
  Ossl(Dir, ['req', '-x509', '-newkey', 'rsa:2048', '-nodes', '-keyout', 'ca.key', '-out', 'ca.pem',
    '-subj', '/CN=Blaise TLS 1.3 Test CA', '-days', '3',
    '-addext', 'basicConstraints=critical,CA:TRUE',
    '-addext', 'keyUsage=critical,keyCertSign,cRLSign']);
  MakeLeaf(Dir, 'rsa', ['-newkey', 'rsa:2048'],
    ['-sigopt', 'rsa_padding_mode:pss', '-sigopt', 'rsa_pss_saltlen:32']);
  MakeLeaf(Dir, 'ec', ['-newkey', 'ec', '-pkeyopt', 'ec_paramgen_curve:P-256'], []);
  MakeLeaf(Dir, 'ed25519', ['-newkey', 'ed25519'], []);
end;

procedure MakePkiLeaf(const ADir, AName: string; const AKeyArgs, ASigOpts: array of string);
begin
  MakeLeaf(ADir, AName, AKeyArgs, ASigOpts);
end;

procedure RemovePki(const ADir: string);
var
  I: Int;
begin
  if ADir = '' then
    Exit;
  for I := 0 to Length(PKI_FILES) - 1 do
    if FileExists(ADir + '/' + PKI_FILES[I]) then
      DeleteFile(ADir + '/' + PKI_FILES[I]);
  RemoveDir(ADir);
end;

function OpenSsl3Tool: string;
begin
  if not GProbed then
  begin
    GProbed := True;
    GOpenSsl := FindOpenSsl();
  end;
  Result := GOpenSsl;
end;

{ TTls13ClientInteropTests }

{ Finds the openssl tool (once) and makes this test's PKI; False, with
  the test ignored, when there is no OpenSSL 3. }
function TTls13ClientInteropTests.NeedOpenSsl: Boolean;
begin
  if OpenSsl3Tool() = '' then
  begin
    Self.Ignore('no OpenSSL 3 command-line tool found');
    Exit(False);
  end;
  FPkiDir := MakePki();
  Result := True;
end;

procedure TTls13ClientInteropTests.TearDown;
begin
  if FFd > 0 then
  begin
    Close(FFd);
    FFd := 0;
  end;
  Self.StopServer();
  FEngine := nil;
  { the test PKI goes with the test: unit finalization does not run under
    the runner's Halt (BUG-20261214-halt-skips-finalization) }
  RemovePki(FPkiDir);
  FPkiDir := '';
end;

procedure TTls13ClientInteropTests.PollServer(ATimeoutMs: Int);
var
  O, E: string;
begin
  if FServer = nil then
    Exit;
  if FServer.Read(ATimeoutMs, O, E) then
    FServerOut := FServerOut + O + E;
end;

procedure TTls13ClientInteropTests.WaitServerOutput(const AText: string);
var
  I: Int;
begin
  for I := 0 to 100 do
  begin
    if Pos(AText, FServerOut) >= 0 then
      Exit;
    Self.PollServer(100);
  end;
  Self.Fail('the server did not print "' + AText + '"; it printed: ' + FServerOut);
end;

procedure TTls13ClientInteropTests.StartServer(const ACert: string; const AExtra: array of string);
var
  Port: UInt16;
  L, I: Int;
begin
  L := TcpListenEphemeral(IPv4(127, 0, 0, 1), 1, Port);
  AssertTrue('a free port', L > 0);
  Close(L);
  FServer := TSubprocess.Create(GOpenSsl);
  FServer.WorkingDirectory := FPkiDir;
  FServer.Args.Add('s_server');
  FServer.Args.Add('-tls1_3');
  FServer.Args.Add('-naccept');
  FServer.Args.Add('1');
  FServer.Args.Add('-accept');
  FServer.Args.Add('127.0.0.1:' + IntToStr(Port));
  FServer.Args.Add('-cert');
  FServer.Args.Add(ACert + '.pem');
  FServer.Args.Add('-key');
  FServer.Args.Add(ACert + '.key');
  for I := 0 to Length(AExtra) - 1 do
    FServer.Args.Add(AExtra[I]);
  FServerOut := '';
  FServer.Start();
  Self.WaitServerOutput('ACCEPT');
  FFd := TcpConnectLocal(Port);
  AssertTrue('connected to s_server', FFd > 0);
end;

procedure TTls13ClientInteropTests.StopServer;
var
  O, E: string;
begin
  if FServer = nil then
    Exit;
  if FServer.Running() then
    FServer.Kill();
  FServer.ReadToEnd(O, E);
  FServer.WaitForExit();
  FServer := nil;
end;

function TTls13ClientInteropTests.Options(const AHost: string): TTls13ClientOptions;
var
  Store: TTrustStore;
begin
  Store := TTrustStore.Create();
  Store.AddFile(FPkiDir + '/ca.pem');
  Result := TTls13ClientOptions.Create();
  Result.HostName := AHost;
  Result.TrustStore := Store;
end;

procedure TTls13ClientInteropTests.Flush;
var
  Data: string;
begin
  Data := FEngine.TakeCiphertext();
  if Data <> '' then
    AssertTrue('send', SendAll(FFd, Data));
end;

{ Pumps the handshake to completion over the socket. }
procedure TTls13ClientInteropTests.Connect(AOptions: TTls13ClientOptions);
var
  Want: TTlsWant;
  Data: string;
  Rounds: Int;
begin
  FEngine := TTls13ClientEngine.Create(AOptions);
  Rounds := 0;
  repeat
    try
      Want := FEngine.Handshake();
    finally
      Self.Flush();
    end;
    if Want = twRead then
    begin
      if WaitFd(FFd, False, 10000) <= 0 then
        Self.Fail('timed out in the handshake; the server printed: ' + FServerOut);
      Data := RecvString(FFd, 65536);
      if Data = '' then
      begin
        Self.PollServer(200);
        Self.Fail('the server closed the connection in the handshake: ' + FServerOut);
      end;
      FEngine.FeedCiphertext(Data);
    end;
    Rounds := Rounds + 1;
  until (Want = twNone) or (Rounds > 1000);
  AssertTrue('the handshake completed', FEngine.Connected());
end;

{ Reads application data until AGot holds AText. }
procedure TTls13ClientInteropTests.ReadClientUntil(const AText: string; var AGot: string);
var
  Data: string;
  I: Int;
begin
  for I := 0 to 200 do
  begin
    AGot := AGot + FEngine.ReadString();
    Self.Flush();
    if Pos(AText, AGot) >= 0 then
      Exit;
    if FEngine.PeerClosed then
      Break;
    if WaitFd(FFd, False, 10000) <= 0 then
      Self.Fail('timed out reading "' + AText + '"; got "' + AGot + '"');
    Data := RecvString(FFd, 65536);
    if Data = '' then
      Break;
    FEngine.FeedCiphertext(Data);
  end;
  AGot := AGot + FEngine.ReadString();
  AssertTrue('the client read "' + AText + '" (got "' + AGot + '")', Pos(AText, AGot) >= 0);
end;

{ Reads application data until the peer's close_notify or the end of the
  TCP stream. }
function TTls13ClientInteropTests.ReadToEnd: string;
var
  Data: string;
  I: Int;
begin
  Result := '';
  for I := 0 to 1000 do
  begin
    Result := Result + FEngine.ReadString();
    if FEngine.PeerClosed then
      Exit;
    if WaitFd(FFd, False, 10000) <= 0 then
      Self.Fail('timed out reading to the end; got "' + Result + '"');
    Data := RecvString(FFd, 65536);
    if Data = '' then
      Exit;
    FEngine.FeedCiphertext(Data);
  end;
end;

procedure TTls13ClientInteropTests.Exchange(const ATag: string);
var
  Got: string;
begin
  FEngine.Write('from blaise ' + ATag + Chr(10));
  Self.Flush();
  Self.WaitServerOutput('from blaise ' + ATag);
  AssertTrue('stdin', FServer.WriteInput('from openssl ' + ATag + Chr(10)));
  Got := '';
  Self.ReadClientUntil('from openssl ' + ATag, Got);
end;

function TTls13ClientInteropTests.ConnectFails(AOptions: TTls13ClientOptions): Int;
begin
  Result := -1;
  try
    Self.Connect(AOptions);
  except
    on E: ETlsAlert do
      Result := E.Alert;
  end;
end;

procedure TTls13ClientInteropTests.CheckSuite(const AName: string; ASuite: TTls13CipherSuite);
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.StartServer('rsa', ['-ciphersuites', AName]);
  Self.Connect(Self.Options('localhost'));
  AssertEquals('the suite', TlsCipherSuiteName(ASuite), TlsCipherSuiteName(FEngine.NegotiatedCipherSuite()));
  Self.Exchange(AName);
  FEngine.Shutdown();
  Self.Flush();
end;

procedure TTls13ClientInteropTests.TestSuite_Aes128Gcm;
begin
  Self.CheckSuite('TLS_AES_128_GCM_SHA256', tcsAes128GcmSha256);
end;

procedure TTls13ClientInteropTests.TestSuite_Aes256Gcm;
begin
  Self.CheckSuite('TLS_AES_256_GCM_SHA384', tcsAes256GcmSha384);
end;

procedure TTls13ClientInteropTests.TestSuite_ChaCha20Poly1305;
begin
  Self.CheckSuite('TLS_CHACHA20_POLY1305_SHA256', tcsChaCha20Poly1305Sha256);
end;

procedure TTls13ClientInteropTests.TestRsaPssCertificate;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.StartServer('rsa', []);
  Self.Connect(Self.Options('localhost'));
  AssertEquals('RSA key', Ord(pkRsa), Ord(FEngine.ServerCertificates[0].PublicKey.Algorithm));
  AssertEquals('signed with RSASSA-PSS', Ord(saRsaPss),
    Ord(FEngine.ServerCertificates[0].SignatureAlgorithm.Kind));
  Self.Exchange('rsa');
end;

procedure TTls13ClientInteropTests.TestEcdsaP256Certificate;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.StartServer('ec', []);
  Self.Connect(Self.Options('localhost'));
  AssertEquals('P-256 key', Ord(ecP256), Ord(FEngine.ServerCertificates[0].PublicKey.Curve));
  Self.Exchange('p256');
end;

procedure TTls13ClientInteropTests.TestEd25519Certificate;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.StartServer('ed25519', []);
  Self.Connect(Self.Options('127.0.0.1'));
  AssertEquals('Ed25519 key', Ord(pkEd25519), Ord(FEngine.ServerCertificates[0].PublicKey.Algorithm));
  Self.Exchange('ed25519');
end;

procedure TTls13ClientInteropTests.TestHelloRetryRequest;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.StartServer('rsa', ['-stateless']);
  Self.Connect(Self.Options('localhost'));
  AssertTrue('the server retried', FEngine.HelloRetried);
  Self.Exchange('hrr');
end;

procedure TTls13ClientInteropTests.TestAlpn;
var
  O: TTls13ClientOptions;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.StartServer('ec', ['-alpn', 'http/1.1']);
  O := Self.Options('localhost');
  O.AddAlpn('h2');
  O.AddAlpn('http/1.1');
  Self.Connect(O);
  AssertEquals('ALPN', 'http/1.1', FEngine.NegotiatedAlpn());
  Self.Exchange('alpn');
end;

procedure TTls13ClientInteropTests.TestKeyUpdate;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.StartServer('rsa', ['-ciphersuites', 'TLS_AES_128_GCM_SHA256']);
  Self.Connect(Self.Options('localhost'));
  Self.Exchange('before');
  AssertTrue('stdin', FServer.WriteInput('K' + Chr(10)));
  { the server's KeyUpdate(update_requested) arrives before this data;
    the server reads our data after it only if we updated our key too }
  Self.Exchange('after');
  AssertEquals('one KeyUpdate received', 1, FEngine.KeyUpdatesReceived);
  Self.Exchange('again');
end;

procedure TTls13ClientInteropTests.TestCertificateRequest;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.StartServer('rsa', ['-verify', '1']);
  Self.Connect(Self.Options('localhost'));
  AssertTrue('the server asked for a certificate', FEngine.CertificateRequested);
  Self.Exchange('certreq');
end;

procedure TTls13ClientInteropTests.TestServerCloseNotify;
var
  Got: string;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  { -www answers one HTTP request and closes with close_notify }
  Self.StartServer('rsa', ['-www']);
  Self.Connect(Self.Options('localhost'));
  FEngine.Write('GET / HTTP/1.0' + Chr(13) + Chr(10) + Chr(13) + Chr(10));
  Self.Flush();
  Got := Self.ReadToEnd();
  AssertTrue('an HTTP response', StartsStr('HTTP/1.0 200 ok', Got));
  AssertTrue('the whole page', Pos('</HTML>', Got) >= 0);
  AssertTrue('close_notify is the end of the stream', FEngine.PeerClosed);
  AssertFalse('not an error', FEngine.Dead);
  FEngine.Shutdown();
  Self.Flush();
end;

procedure TTls13ClientInteropTests.TestVerificationFailures;
var
  O: TTls13ClientOptions;
begin
  if not Self.NeedOpenSsl() then
    Exit;
  Self.StartServer('ec', []);
  O := Self.Options('localhost');
  O.TrustStore := TTrustStore.Create();
  AssertEquals('an untrusted CA', TLS_ALERT_UNKNOWN_CA, Self.ConnectFails(O));
  Self.WaitServerOutput('unknown ca');
  Close(FFd);
  FFd := 0;
  Self.StopServer();
  Self.StartServer('ec', []);
  AssertEquals('a wrong host name', TLS_ALERT_BAD_CERTIFICATE,
    Self.ConnectFails(Self.Options('www.example.com')));
  Self.WaitServerOutput('bad certificate');
end;

initialization
  RegisterTest(TTls13ClientInteropTests);

end.
