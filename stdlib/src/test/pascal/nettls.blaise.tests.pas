{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Net.Tls.Blaise, the pure-Blaise TLS provider, and for the
  Net.Tls.Provider port it shares with the OpenSSL provider.

  TBlaiseTlsProviderTests needs no network: client and server contexts,
  trust files, refused credentials, TTlsServer's bind address, the RSA
  floor of the connections it makes.

  TTlsPortInteropTests runs the L5 components (TTlsClient, TTlsStream,
  THttpClient through Net.Http.Client.Tls) and the TTlsConn port against
  the openssl command-line tool's s_server over loopback, with a fresh test
  PKI (Tls13.Client.Interop.Tests' MakePki) and verification on.  It is
  abstract: TOpenSSLPortInteropTests runs it over TOpenSSLProvider and
  TBlaiseTlsPortInteropTests over TBlaiseTlsProvider, so both providers
  pass the same tests, failure cases included.  The TTlsServer tests run
  the provider's server side too: against its own client, and against
  openssl s_client.  Tests are ignored when the openssl tool (or, for the
  OpenSSL provider, libssl) is missing.

  TTlsPublicHostsTests connects to public HTTPS servers through the system
  trust store; it needs the network, so it runs only when the environment
  variable BLAISE_NET_TESTS is 1, and is ignored otherwise. }

unit NetTls.Blaise.Tests;

interface

uses
  SysUtils, StrUtils, Generics.Collections, blaise.testing, IO.Process, IO.Files,
  async.fibers, async.io, Net.Sockets, Net.Tcp, Net.Tls.Provider, Net.Tls, Net.Tls.Blaise,
  Net.Http.Client, Net.Http.Client.Tls, Security.X509, Security.X509.Trust,
  Security.Tls13.Record, Security.Tls13.Engine, Security.Tls13.Client, X509.Fixtures,
  Tls13.Client.Interop.Tests;

type
  TBlaiseTlsProviderTests = class(TTestCase)
  private
    FSaved: TTlsProvider;
  protected
    procedure SetUp; override;
    procedure TearDown; override;
  published
    procedure TestInstall_OnlyWhenNoneInstalled;
    procedure TestClientContext_VerifiesWithSystemStore;
    procedure TestClientContext_VerifyOff;
    procedure TestTrustCertFile_AddsToACopy;
    procedure TestTrustCertFile_MissingOrEmpty;
    { a server context loads the certificate chain and the key, and makes
      server-side connections }
    procedure TestServerContext_LoadsCredentials;
    { a missing file or a key that does not match: no context, and
      LastServerError says why }
    procedure TestServerContext_BadFiles;
    procedure TestTlsServer_BadCredentials_StartFails;
    { TTlsServer binds 127.0.0.1 unless told otherwise; an address that is
      not numeric IPv4 fails Start }
    procedure TestTlsServer_BindAddress;
    procedure TestServerContext_FromServerProvider;
    { the provider's connections keep the engine's 2048-bit RSA floor }
    procedure TestConn_RsaFloorUnchanged;
    procedure TestConn_SniAndAlpn;
  end;

  TTlsPortInteropTests = class(TTestCase)
  private
    FSaved: TTlsProvider;
    FServer: TSubprocess;
    FServerOut: string;
    FPkiDir: string;
    FPort: UInt16;
    FFd: Int;
    function NeedServer: Boolean;
    procedure StartServer(const ACert: string; const AExtra: array of string);
    procedure StopServer;
    procedure PollServer(ATimeoutMs: Int);
    procedure WaitServerOutput(const AText: string);
    function Dial(const ASni: string; AVerify: Boolean; const ACaFile: string): TTlsStream;
    procedure Echo(AStream: TTlsStream; const ATag: string);
    function RawConn(const ASni: string): TTlsConn;
  protected
    { The provider under test; nil when it cannot run here (the test is
      then ignored with AWhy). }
    function MakeProvider(out AWhy: string): TTlsProvider; virtual; abstract;
    procedure SetUp; override;
    procedure TearDown; override;
  published
    procedure TestConnect_RsaVerified;
    procedure TestConnect_EcdsaVerified;
    procedure TestConnect_UntrustedCa_Refused;
    procedure TestConnect_WrongHost_Refused;
    procedure TestConnect_VerifyOff_Accepted;
    { the server's close_notify is the clean end of the stream }
    procedure TestConn_CloseNotify_CleanEnd;
    { a TCP EOF without close_notify is a truncation }
    procedure TestConn_TcpEof_Truncated;
    procedure TestHttpsGet;
    { TTlsServer and TTlsClient in fibers under the scheduler }
    procedure TestTlsServerEcho_InFibers;
    { TTlsServer, bound to an explicit address, against openssl s_client
      with verification on }
    procedure TestTlsServer_OpenSslClient;
  end;

  TOpenSSLPortInteropTests = class(TTlsPortInteropTests)
  protected
    function MakeProvider(out AWhy: string): TTlsProvider; override;
  end;

  TBlaiseTlsPortInteropTests = class(TTlsPortInteropTests)
  protected
    function MakeProvider(out AWhy: string): TTlsProvider; override;
  end;

  TTlsPublicHostsTests = class(TTestCase)
  private
    FSaved: TTlsProvider;
    procedure CheckHost(const AHost: string; AOfferH2: Boolean = True);
  protected
    procedure SetUp; override;
    procedure TearDown; override;
  published
    procedure TestCloudflare;
    procedure TestGoogle;
    procedure TestLetsEncrypt;
    { HTTP/1.1 over servers with RSA certificates (rsa_pss_rsae
      CertificateVerify) }
    procedure TestMicrosoft;
    procedure TestWikipedia;
    procedure TestGithub;
    procedure TestHttpsGet_Cloudflare;
  end;

implementation

const
  { a self-signed CN=localhost P-256 certificate and its key
    (stdlib/src/test/resources/privatekey/make-fixtures.sh) }
  SERVER_CERT_PEM = {$EMBEDSTR '../resources/privatekey/p256-cert.pem'};
  SERVER_KEY_PEM = {$EMBEDSTR '../resources/privatekey/p256-pkcs8.pem'};
  OTHER_KEY_PEM = {$EMBEDSTR '../resources/privatekey/ed25519-pkcs8.pem'};

function TempPath(const AName: string): string;
begin
  Result := ExcludeTrailingPathDelimiter(GetTempDir()) + '/blaise-nettls-' +
    IntToStr(GetProcessID()) + '-' + AName;
end;

{ ---------------------------------------------------------------------------
  TBlaiseTlsProviderTests
  --------------------------------------------------------------------------- }

procedure TBlaiseTlsProviderTests.SetUp;
begin
  FSaved := GTlsProvider;
end;

procedure TBlaiseTlsProviderTests.TearDown;
begin
  GTlsProvider := FSaved;
end;

procedure TBlaiseTlsProviderTests.TestInstall_OnlyWhenNoneInstalled;
var
  Other: TTlsProvider;
begin
  GTlsProvider := nil;
  InstallBlaiseTlsProvider();
  AssertTrue('installed', GTlsProvider is TBlaiseTlsProvider);
  Other := TOpenSSLProvider.Create();
  GTlsProvider := Other;
  InstallBlaiseTlsProvider();
  AssertTrue('an installed provider is kept', GTlsProvider = Other);
end;

procedure TBlaiseTlsProviderTests.TestClientContext_VerifiesWithSystemStore;
var
  P: TBlaiseTlsProvider;
  Ctx: TTlsContext;
  B: TBlaiseTlsContext;
begin
  P := TBlaiseTlsProvider.Create();
  Ctx := P.CreateClientContext(True);
  AssertTrue('a Blaise context', Ctx is TBlaiseTlsContext);
  B := TBlaiseTlsContext(Ctx);
  AssertFalse('a client context', B.IsServer);
  AssertTrue('verification on', B.Verify);
  AssertTrue('the system store', B.TrustStore <> nil);
  AssertTrue('with anchors', B.TrustStore.Count() > 50);
  { loaded once per provider }
  AssertTrue('shared', TBlaiseTlsContext(P.CreateClientContext(True)).TrustStore = B.TrustStore);
end;

procedure TBlaiseTlsProviderTests.TestClientContext_VerifyOff;
var
  P: TBlaiseTlsProvider;
  B: TBlaiseTlsContext;
  Conn: TBlaiseTlsConn;
begin
  P := TBlaiseTlsProvider.Create();
  B := TBlaiseTlsContext(P.CreateClientContext(False));
  AssertFalse('verification off', B.Verify);
  Conn := TBlaiseTlsConn(B.NewConn(-1, 'example.com'));
  AssertFalse('the engine does not verify', Conn.Options.VerifyPeer);
end;

procedure TBlaiseTlsProviderTests.TestTrustCertFile_AddsToACopy;
var
  P: TBlaiseTlsProvider;
  B: TBlaiseTlsContext;
  Sys: TTrustStore;
  N: Int;
  Path: string;
begin
  Path := TempPath('ca.pem');
  WriteFile(Path, PEM_INT_RSA);
  try
    P := TBlaiseTlsProvider.Create();
    B := TBlaiseTlsContext(P.CreateClientContext(True));
    Sys := B.TrustStore;
    N := Sys.Count();
    AssertTrue('trusted', B.TrustCertFile(Path));
    AssertEquals('one more anchor', N + 1, B.TrustStore.Count());
    AssertEquals('the system store is not changed', N, Sys.Count());
    AssertTrue('the next context has the system store',
      TBlaiseTlsContext(P.CreateClientContext(True)).TrustStore = Sys);
  finally
    DeleteFile(Path);
  end;
end;

procedure TBlaiseTlsProviderTests.TestTrustCertFile_MissingOrEmpty;
var
  P: TBlaiseTlsProvider;
  B: TBlaiseTlsContext;
  Path: string;
begin
  P := TBlaiseTlsProvider.Create();
  B := TBlaiseTlsContext(P.CreateClientContext(False));
  AssertFalse('a missing file', B.TrustCertFile(TempPath('no-such.pem')));
  Path := TempPath('empty.pem');
  WriteFile(Path, 'no certificates here' + Chr(10));
  try
    AssertFalse('a file with no certificate', B.TrustCertFile(Path));
  finally
    DeleteFile(Path);
  end;
  WriteFile(Path, PEM_INT_RSA);
  try
    AssertTrue('verification off still takes anchors', B.TrustCertFile(Path));
    AssertEquals('one anchor', 1, B.TrustStore.Count());
  finally
    DeleteFile(Path);
  end;
end;

procedure TBlaiseTlsProviderTests.TestServerContext_LoadsCredentials;
var
  P: TBlaiseTlsProvider;
  Ctx: TTlsContext;
  Conn: TBlaiseTlsConn;
  CertPath, KeyPath: string;
begin
  CertPath := TempPath('server.pem');
  KeyPath := TempPath('server.key');
  WriteFile(CertPath, SERVER_CERT_PEM);
  WriteFile(KeyPath, SERVER_KEY_PEM);
  try
    P := TBlaiseTlsProvider.Create();
    Ctx := P.CreateServerContext(CertPath, KeyPath);
    AssertTrue('a context: ' + P.LastServerError, Ctx <> nil);
    AssertTrue('a Blaise server context', Ctx is TBlaiseTlsServerContext);
    AssertTrue('a server context', Ctx.IsServer);
    AssertEquals('the P-256 key', Ord(pkEc),
      Ord(TBlaiseTlsServerContext(Ctx).Options.Credentials.Algorithm));
    AssertFalse('no client authentication, so no anchors', Ctx.TrustCertFile(CertPath));
    Conn := TBlaiseTlsConn(Ctx.NewConn(-1, ''));
    AssertTrue('a server connection', Conn.IsServer);
    AssertTrue('a server engine', Conn.ServerEngine <> nil);
    AssertTrue('no client engine', Conn.ClientEngine = nil);
    AssertTrue('no client options', Conn.Options = nil);
    AssertFalse('not connected yet', Conn.Engine.Connected());
  finally
    DeleteFile(CertPath);
    DeleteFile(KeyPath);
  end;
end;

procedure TBlaiseTlsProviderTests.TestServerContext_BadFiles;
var
  P: TBlaiseTlsProvider;
  CertPath, KeyPath: string;
begin
  CertPath := TempPath('server.pem');
  KeyPath := TempPath('server.key');
  P := TBlaiseTlsProvider.Create();
  AssertTrue('no context for missing files', P.CreateServerContext(CertPath, KeyPath) = nil);
  AssertTrue('names the file: ' + P.LastServerError, Pos(CertPath, P.LastServerError) >= 0);
  WriteFile(CertPath, SERVER_CERT_PEM);
  WriteFile(KeyPath, OTHER_KEY_PEM);
  try
    AssertTrue('no context for a key of another certificate',
      P.CreateServerContext(CertPath, KeyPath) = nil);
    AssertTrue('says why: ' + P.LastServerError, P.LastServerError <> '');
    WriteFile(KeyPath, SERVER_KEY_PEM);
    AssertTrue('a context once the key matches', P.CreateServerContext(CertPath, KeyPath) <> nil);
    AssertEquals('the error is cleared', '', P.LastServerError);
  finally
    DeleteFile(CertPath);
    DeleteFile(KeyPath);
  end;
end;

procedure TBlaiseTlsProviderTests.TestTlsServer_BadCredentials_StartFails;
var
  Server: TTlsServer;
begin
  GTlsProvider := TBlaiseTlsProvider.Create();
  Server := TTlsServer.Create(0, TempPath('missing.pem'), TempPath('missing.key'));
  AssertFalse('Start fails without credentials', Server.Start());
end;

procedure TBlaiseTlsProviderTests.TestTlsServer_BindAddress;
var
  Server: TTlsServer;
  CertPath, KeyPath: string;
begin
  CertPath := TempPath('server.pem');
  KeyPath := TempPath('server.key');
  WriteFile(CertPath, SERVER_CERT_PEM);
  WriteFile(KeyPath, SERVER_KEY_PEM);
  try
    GTlsProvider := TBlaiseTlsProvider.Create();
    Server := TTlsServer.Create(0, CertPath, KeyPath);
    AssertEquals('loopback by default', '127.0.0.1', Server.BindAddress);
    Server := TTlsServer.Create(0, CertPath, KeyPath, 'localhost');
    AssertEquals('kept as given', 'localhost', Server.BindAddress);
    AssertFalse('a name is not a numeric address', Server.Start());
    Server := TTlsServer.Create(0, CertPath, KeyPath, '127.0.0.256');
    AssertFalse('nor is an octet out of range', Server.Start());
  finally
    DeleteFile(CertPath);
    DeleteFile(KeyPath);
  end;
end;

type
  { Records the server context request it is given. }
  TStubServerProvider = class(TTlsProvider)
  public
    Cert, Key: string;
    function CreateClientContext(const AVerify: Boolean): TTlsContext; override;
    function CreateServerContext(const ACertPemPath, AKeyPemPath: string): TTlsContext; override;
  end;

function TStubServerProvider.CreateClientContext(const AVerify: Boolean): TTlsContext;
begin
  Result := nil;
end;

function TStubServerProvider.CreateServerContext(const ACertPemPath, AKeyPemPath: string): TTlsContext;
begin
  Cert := ACertPemPath;
  Key := AKeyPemPath;
  Result := nil;
end;

procedure TBlaiseTlsProviderTests.TestServerContext_FromServerProvider;
var
  Stub: TStubServerProvider;
  P: TBlaiseTlsProvider;
begin
  Stub := TStubServerProvider.Create();
  P := TBlaiseTlsProvider.CreateWithServerProvider(Stub);
  AssertTrue('the stub''s answer', P.CreateServerContext('c.pem', 'k.pem') = nil);
  AssertEquals('the certificate passed on', 'c.pem', Stub.Cert);
  AssertEquals('the key passed on', 'k.pem', Stub.Key);
  AssertTrue('clients stay pure Blaise', P.CreateClientContext(False) is TBlaiseTlsContext);
end;

procedure TBlaiseTlsProviderTests.TestConn_RsaFloorUnchanged;
var
  P: TBlaiseTlsProvider;
  Conn: TBlaiseTlsConn;
begin
  P := TBlaiseTlsProvider.Create();
  Conn := TBlaiseTlsConn(P.CreateClientContext(True).NewConn(-1, 'example.com'));
  AssertEquals('2048-bit floor', 2048, Conn.Options.MinRsaBits);
  AssertTrue('verifies', Conn.Options.VerifyPeer);
end;

procedure TBlaiseTlsProviderTests.TestConn_SniAndAlpn;
var
  P: TBlaiseTlsProvider;
  B: TBlaiseTlsContext;
  Conn: TBlaiseTlsConn;
begin
  P := TBlaiseTlsProvider.Create();
  B := TBlaiseTlsContext(P.CreateClientContext(True));
  B.AddAlpn('h2');
  B.AddAlpn('http/1.1');
  Conn := TBlaiseTlsConn(B.NewConn(-1, 'www.example.com'));
  AssertEquals('the host name', 'www.example.com', Conn.Options.HostName);
  AssertEquals('two ALPN protocols', 2, Conn.Options.Alpn.Count);
  AssertEquals('in order', 'h2', Conn.Options.Alpn[0]);
  AssertFalse('not closed before use', Conn.Closed);
end;

{ ---------------------------------------------------------------------------
  TTlsPortInteropTests
  --------------------------------------------------------------------------- }

procedure TTlsPortInteropTests.SetUp;
begin
  FSaved := GTlsProvider;
  FServer := nil;
  FServerOut := '';
  FPkiDir := '';
  FFd := -1;
end;

procedure TTlsPortInteropTests.TearDown;
begin
  if FFd >= 0 then
  begin
    Close(FFd);
    FFd := -1;
  end;
  Self.StopServer();
  RemovePki(FPkiDir);
  FPkiDir := '';
  GTlsProvider := FSaved;
end;

{ Installs the provider and makes the PKI; False, the test ignored, when
  either cannot be had. }
function TTlsPortInteropTests.NeedServer: Boolean;
var
  Why: string;
  P: TTlsProvider;
begin
  Result := False;
  if OpenSsl3Tool() = '' then
  begin
    Self.Ignore('no OpenSSL 3 command-line tool found');
    Exit;
  end;
  P := Self.MakeProvider(Why);
  if P = nil then
  begin
    Self.Ignore(Why);
    Exit;
  end;
  GTlsProvider := P;
  FPkiDir := MakePki();
  Result := True;
end;

procedure TTlsPortInteropTests.PollServer(ATimeoutMs: Int);
var
  O, E: string;
begin
  if FServer = nil then
    Exit;
  if FServer.Read(ATimeoutMs, O, E) then
    FServerOut := FServerOut + O + E;
end;

procedure TTlsPortInteropTests.WaitServerOutput(const AText: string);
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

procedure TTlsPortInteropTests.StartServer(const ACert: string; const AExtra: array of string);
var
  L, I: Int;
begin
  L := TcpListenEphemeral(IPv4(127, 0, 0, 1), 1, FPort);
  AssertTrue('a free port', L > 0);
  Close(L);
  FServer := TSubprocess.Create(OpenSsl3Tool());
  FServer.WorkingDirectory := FPkiDir;
  FServer.Args.Add('s_server');
  FServer.Args.Add('-tls1_3');
  FServer.Args.Add('-naccept');
  FServer.Args.Add('1');
  FServer.Args.Add('-accept');
  FServer.Args.Add('127.0.0.1:' + IntToStr(FPort));
  FServer.Args.Add('-cert');
  FServer.Args.Add(ACert + '.pem');
  FServer.Args.Add('-key');
  FServer.Args.Add(ACert + '.key');
  for I := 0 to Length(AExtra) - 1 do
    FServer.Args.Add(AExtra[I]);
  FServerOut := '';
  FServer.Start();
  Self.WaitServerOutput('ACCEPT');
end;

procedure TTlsPortInteropTests.StopServer;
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

function TTlsPortInteropTests.Dial(const ASni: string; AVerify: Boolean;
  const ACaFile: string): TTlsStream;
var
  Cli: TTlsClient;
begin
  Cli := TTlsClient.Create();
  Result := Cli.Connect('127.0.0.1', FPort, ASni, AVerify, ACaFile, 10000, 10000);
end;

{ Data both ways: what we write appears on the server's stdout, what is
  written to its stdin arrives here. }
procedure TTlsPortInteropTests.Echo(AStream: TTlsStream; const ATag: string);
var
  Got, Chunk: string;
  I: Int;
begin
  AssertTrue('write', AStream.Write('from blaise ' + ATag + Chr(10)));
  Self.WaitServerOutput('from blaise ' + ATag);
  AssertTrue('stdin', FServer.WriteInput('from openssl ' + ATag + Chr(10)));
  Got := '';
  for I := 0 to 50 do
  begin
    Chunk := AStream.Read(4096);
    Got := Got + Chunk;
    if (Pos('from openssl ' + ATag, Got) >= 0) or (Chunk = '') then
      Break;
  end;
  AssertTrue('read "from openssl ' + ATag + '" (got "' + Got + '")',
    Pos('from openssl ' + ATag, Got) >= 0);
end;

{ A port-level connection over a fresh socket to the server, handshaken. }
function TTlsPortInteropTests.RawConn(const ASni: string): TTlsConn;
var
  Ctx: TTlsContext;
begin
  FFd := TcpConnectLocal(FPort);
  AssertTrue('connected', FFd >= 0);
  SetNonBlocking(FFd);
  Ctx := GTlsProvider.CreateClientContext(True);
  AssertTrue('trust the test CA', Ctx.TrustCertFile(FPkiDir + '/ca.pem'));
  Result := Ctx.NewConn(FFd, ASni);
  Result.IoTimeoutMs := 10000;
  AssertTrue('handshake: ' + Result.LastError, Result.Handshake());
end;

procedure TTlsPortInteropTests.TestConnect_RsaVerified;
var
  S: TTlsStream;
begin
  if not Self.NeedServer() then
    Exit;
  Self.StartServer('rsa', []);
  S := Self.Dial('localhost', True, FPkiDir + '/ca.pem');
  AssertTrue('connected and verified: ' + FServerOut, S <> nil);
  Self.Echo(S, 'rsa');
  S.Close();
end;

procedure TTlsPortInteropTests.TestConnect_EcdsaVerified;
var
  S: TTlsStream;
begin
  if not Self.NeedServer() then
    Exit;
  Self.StartServer('ec', []);
  S := Self.Dial('localhost', True, FPkiDir + '/ca.pem');
  AssertTrue('connected and verified: ' + FServerOut, S <> nil);
  Self.Echo(S, 'p256');
  S.Close();
end;

procedure TTlsPortInteropTests.TestConnect_UntrustedCa_Refused;
var
  S: TTlsStream;
begin
  if not Self.NeedServer() then
    Exit;
  Self.StartServer('rsa', []);
  S := Self.Dial('localhost', True, '');
  AssertTrue('a certificate from an unknown CA is refused', S = nil);
end;

procedure TTlsPortInteropTests.TestConnect_WrongHost_Refused;
var
  S: TTlsStream;
begin
  if not Self.NeedServer() then
    Exit;
  Self.StartServer('rsa', []);
  S := Self.Dial('www.example.com', True, FPkiDir + '/ca.pem');
  AssertTrue('a certificate for another host is refused', S = nil);
end;

procedure TTlsPortInteropTests.TestConnect_VerifyOff_Accepted;
var
  S: TTlsStream;
begin
  if not Self.NeedServer() then
    Exit;
  Self.StartServer('rsa', []);
  S := Self.Dial('www.example.com', False, '');
  AssertTrue('verification off accepts any certificate', S <> nil);
  Self.Echo(S, 'insecure');
  S.Close();
end;

procedure TTlsPortInteropTests.TestConn_CloseNotify_CleanEnd;
var
  C: TTlsConn;
  Got, Chunk: string;
  I: Int;
begin
  if not Self.NeedServer() then
    Exit;
  { -www answers one request and ends with close_notify }
  Self.StartServer('rsa', ['-www']);
  C := Self.RawConn('localhost');
  AssertTrue('request', C.Write('GET / HTTP/1.0' + Chr(13) + Chr(10) + Chr(13) + Chr(10)));
  Got := '';
  for I := 0 to 1000 do
  begin
    Chunk := C.Read(4096);
    if Chunk = '' then
      Break;
    Got := Got + Chunk;
  end;
  AssertTrue('an HTTP response', StartsStr('HTTP/1.0 200 ok', Got));
  AssertTrue('the whole page', Pos('</HTML>', Got) >= 0);
  AssertTrue('closed', C.Closed);
  AssertFalse('not truncated', C.Truncated);
  AssertEquals('no error', '', C.LastError);
  AssertFalse('no more writes', C.Write('more'));
  C.Close();
end;

procedure TTlsPortInteropTests.TestConn_TcpEof_Truncated;
var
  C: TTlsConn;
  Got, Chunk: string;
  I: Int;
begin
  if not Self.NeedServer() then
    Exit;
  Self.StartServer('rsa', []);
  C := Self.RawConn('localhost');
  AssertTrue('write', C.Write('hello' + Chr(10)));
  Self.WaitServerOutput('hello');
  { the server dies: its socket closes with no close_notify }
  Self.StopServer();
  Got := '';
  for I := 0 to 100 do
  begin
    Chunk := C.Read(4096);
    if Chunk = '' then
      Break;
    Got := Got + Chunk;
  end;
  AssertTrue('closed', C.Closed);
  AssertTrue('truncated', C.Truncated);
  AssertTrue('says so: ' + C.LastError, Pos('close_notify', C.LastError) >= 0);
  C.Close();
end;

var
  GHttpUrl: string;
  GHttpCa: string;
  GHttpStatus: Int;
  GHttpBody: string;

procedure HttpsGetFiber(AArg: Pointer);
var
  Client: THttpClient;
  Resp: THttpClientResponse;
begin
  Client := THttpClient.Create();
  Client.TrustCaFile := GHttpCa;
  Client.ConnectTimeoutMs := 10000;
  Client.ReadTimeoutMs := 10000;
  Resp := Client.Get(GHttpUrl);
  if Resp <> nil then
  begin
    GHttpStatus := Resp.Status;
    GHttpBody := Resp.Body;
  end;
end;

procedure TTlsPortInteropTests.TestHttpsGet;
begin
  if not Self.NeedServer() then
    Exit;
  WriteFile(FPkiDir + '/hello.txt', 'hello-https');
  try
    { -WWW serves files from its directory as HTTP/1.0, ending with
      close_notify: the body runs to the end of the stream }
    Self.StartServer('ec', ['-WWW']);
    GHttpUrl := 'https://127.0.0.1:' + IntToStr(FPort) + '/hello.txt';
    GHttpCa := FPkiDir + '/ca.pem';
    GHttpStatus := 0;
    GHttpBody := '';
    SpawnFiber(@HttpsGetFiber, nil);
    RunScheduler();
    AssertEquals('status: ' + FServerOut, 200, GHttpStatus);
    AssertEquals('body', 'hello-https', GHttpBody);
  finally
    DeleteFile(FPkiDir + '/hello.txt');
  end;
end;

type
  TEchoHandler = class(ITlsConnHandler)
    procedure Handle(AStream: TTlsStream);
  end;

procedure TEchoHandler.Handle(AStream: TTlsStream);
var
  Msg: string;
begin
  Msg := AStream.Read(256);
  AStream.Write('echo:' + Msg);
end;

var
  GTlsServer: TTlsServer;
  GTlsHandler: ITlsConnHandler;
  GTlsCa: string;
  GTlsEcho: string;

procedure TlsServerFiber(AArg: Pointer);
begin
  GTlsServer.Serve(GTlsHandler);
end;

procedure TlsClientFiber(AArg: Pointer);
var
  Cli: TTlsClient;
  Stream: TTlsStream;
begin
  FiberSleep(3);
  Cli := TTlsClient.Create();
  Stream := Cli.Connect('127.0.0.1', GTlsServer.Port, 'localhost', True, GTlsCa, 10000, 10000);
  if Stream = nil then
    GTlsEcho := '<connect-failed>'
  else
  begin
    Stream.Write('hello-net-tls');
    GTlsEcho := Stream.Read(256);
    Stream.Close();
  end;
  GTlsServer.Stop();
end;

procedure TTlsPortInteropTests.TestTlsServerEcho_InFibers;
var
  L: Int;
begin
  if not Self.NeedServer() then
    Exit;
  L := TcpListenEphemeral(IPv4(127, 0, 0, 1), 1, FPort);
  AssertTrue('a free port', L > 0);
  Close(L);
  GTlsServer := TTlsServer.Create(FPort, FPkiDir + '/rsa.pem', FPkiDir + '/rsa.key');
  AssertTrue('server start', GTlsServer.Start());
  GTlsHandler := TEchoHandler.Create();
  GTlsCa := FPkiDir + '/ca.pem';
  GTlsEcho := '';
  SpawnFiber(@TlsServerFiber, nil);
  SpawnFiber(@TlsClientFiber, nil);
  RunScheduler();
  GTlsServer := nil;
  GTlsHandler := nil;
  AssertEquals('the echo', 'echo:hello-net-tls', GTlsEcho);
end;

var
  GSClient: TSubprocess;
  GSClientOut: string;

{ One connection: a line from s_client, echoed back, then close_notify. }
type
  TLineEchoHandler = class(ITlsConnHandler)
    procedure Handle(AStream: TTlsStream);
  end;

procedure TLineEchoHandler.Handle(AStream: TTlsStream);
var
  Msg: string;
  I: Int;
begin
  Msg := '';
  for I := 0 to 100 do
  begin
    Msg := Msg + AStream.Read(256);
    if (Pos(Chr(10), Msg) >= 0) or AStream.Closed then
      Break;
  end;
  AStream.Write('echo:' + Msg);
  GTlsServer.Stop();
end;

procedure SClientServerFiber(AArg: Pointer);
begin
  GTlsServer.Serve(GTlsHandler);
end;

procedure TTlsPortInteropTests.TestTlsServer_OpenSslClient;
var
  L, I: Int;
  O, E: string;
begin
  if not Self.NeedServer() then
    Exit;
  L := TcpListenEphemeral(IPv4(127, 0, 0, 1), 1, FPort);
  AssertTrue('a free port', L > 0);
  Close(L);
  GTlsServer := TTlsServer.Create(FPort, FPkiDir + '/ec.pem', FPkiDir + '/ec.key', '127.0.0.1');
  AssertTrue('server start', GTlsServer.Start());
  GTlsHandler := TLineEchoHandler.Create();
  { the listen socket is up, so the client's connection waits in the
    backlog until the scheduler runs the accept loop }
  GSClient := TSubprocess.Create(OpenSsl3Tool());
  GSClient.WorkingDirectory := FPkiDir;
  GSClient.Args.Add('s_client');
  GSClient.Args.Add('-tls1_3');
  GSClient.Args.Add('-connect');
  GSClient.Args.Add('127.0.0.1:' + IntToStr(FPort));
  GSClient.Args.Add('-servername');
  GSClient.Args.Add('localhost');
  GSClient.Args.Add('-verify_hostname');
  GSClient.Args.Add('localhost');
  GSClient.Args.Add('-CAfile');
  GSClient.Args.Add('ca.pem');
  GSClient.Args.Add('-verify_return_error');
  GSClient.Start();
  GSClient.WriteInput('hello-s_client' + Chr(10));
  SpawnFiber(@SClientServerFiber, nil);
  RunScheduler();
  GSClientOut := '';
  for I := 0 to 100 do
  begin
    if GSClient.Read(100, O, E) then
      GSClientOut := GSClientOut + O + E;
    if Pos('echo:hello-s_client', GSClientOut) >= 0 then
      Break;
  end;
  if GSClient.Running() then
    GSClient.Kill();
  GSClient.ReadToEnd(O, E);
  GSClientOut := GSClientOut + O + E;
  GSClient.WaitForExit();
  GSClient := nil;
  GTlsServer := nil;
  GTlsHandler := nil;
  AssertTrue('verified: ' + GSClientOut, Pos('Verify return code: 0 (ok)', GSClientOut) >= 0);
  AssertTrue('the echo: ' + GSClientOut, Pos('echo:hello-s_client', GSClientOut) >= 0);
end;

{ TOpenSSLPortInteropTests }

function TOpenSSLPortInteropTests.MakeProvider(out AWhy: string): TTlsProvider;
begin
  Result := nil;
  if not TryLoadOpenSSL(AWhy) then
    Exit;
  Result := TOpenSSLProvider.Create();
end;

{ TBlaiseTlsPortInteropTests }

function TBlaiseTlsPortInteropTests.MakeProvider(out AWhy: string): TTlsProvider;
begin
  AWhy := '';
  { pure Blaise on both sides: the TTlsServer tests run its server }
  Result := TBlaiseTlsProvider.Create();
end;

{ ---------------------------------------------------------------------------
  TTlsPublicHostsTests
  --------------------------------------------------------------------------- }

procedure TTlsPublicHostsTests.SetUp;
begin
  FSaved := GTlsProvider;
  GTlsProvider := TBlaiseTlsProvider.Create();
end;

procedure TTlsPublicHostsTests.TearDown;
begin
  GTlsProvider := FSaved;
end;

function KeyName(ACert: TCertificate): string;
begin
  case ACert.PublicKey.Algorithm of
    pkRsa, pkRsaPss:
      Result := 'RSA-' + IntToStr(ACert.PublicKey.KeySizeBits());
    pkEd25519:
      Result := 'Ed25519';
  else
    if ACert.PublicKey.Curve = ecP256 then
      Result := 'ECDSA-P256'
    else
      Result := 'EC-' + IntToStr(ACert.PublicKey.KeySizeBits());
  end;
end;

function NetTestsEnabled(ATest: TTestCase): Boolean;
begin
  Result := GetEnvironmentVariable('BLAISE_NET_TESTS') = '1';
  if not Result then
    ATest.Ignore('set BLAISE_NET_TESTS=1 to run the public-host tests');
end;

{ A verified handshake with AHost:443 over the system trust store, then an
  HTTP/1.1 request; prints what was negotiated. }
procedure TTlsPublicHostsTests.CheckHost(const AHost: string; AOfferH2: Boolean = True);
var
  Tcp: TTcpClient;
  Conn: TTcpConn;
  Ctx: TBlaiseTlsContext;
  Tls: TBlaiseTlsConn;
  Got, Chunk: string;
  I: Int;
begin
  if not NetTestsEnabled(Self) then
    Exit;
  Tcp := TTcpClient.Create();
  Tcp.ConnectTimeoutMs := 10000;
  Conn := Tcp.Connect(AHost, 443);
  AssertTrue('TCP connect to ' + AHost, Conn <> nil);
  try
    Ctx := TBlaiseTlsContext(GTlsProvider.CreateClientContext(True));
    if AOfferH2 then
      Ctx.AddAlpn('h2');
    Ctx.AddAlpn('http/1.1');
    Tls := TBlaiseTlsConn(Ctx.NewConn(Conn.Fd, AHost));
    Tls.IoTimeoutMs := 10000;
    if not Tls.Handshake() then
      Self.Fail(AHost + ': ' + Tls.LastError);
    WriteLn('  ', AHost, ': ', TlsCipherSuiteName(Tls.ClientEngine.NegotiatedCipherSuite()),
      ', ', KeyName(Tls.ClientEngine.ServerCertificates[0]),
      ', chain of ', Tls.ClientEngine.ServerCertificates.Count,
      ', ALPN ', Tls.NegotiatedAlpn());
    if Tls.NegotiatedAlpn() <> 'h2' then
    begin
      AssertTrue('request', Tls.Write('HEAD / HTTP/1.1' + Chr(13) + Chr(10) + 'Host: ' + AHost +
        Chr(13) + Chr(10) + 'Connection: close' + Chr(13) + Chr(10) + Chr(13) + Chr(10)));
      Got := '';
      for I := 0 to 100 do
      begin
        Chunk := Tls.Read(4096);
        if Chunk = '' then
          Break;
        Got := Got + Chunk;
        if Pos(Chr(13) + Chr(10) + Chr(13) + Chr(10), Got) >= 0 then
          Break;
      end;
      AssertTrue(AHost + ' answered HTTP: ' + Copy(Got, 0, 40) + ' ' + Tls.LastError,
        StartsStr('HTTP/1.1 ', Got));
    end;
    Tls.Close();
  finally
    Conn.Free();
  end;
end;

procedure TTlsPublicHostsTests.TestCloudflare;
begin
  Self.CheckHost('cloudflare.com');
end;

procedure TTlsPublicHostsTests.TestGoogle;
begin
  Self.CheckHost('www.google.com');
end;

procedure TTlsPublicHostsTests.TestLetsEncrypt;
begin
  Self.CheckHost('letsencrypt.org');
end;

procedure TTlsPublicHostsTests.TestMicrosoft;
begin
  Self.CheckHost('www.microsoft.com', False);
end;

procedure TTlsPublicHostsTests.TestWikipedia;
begin
  Self.CheckHost('www.wikipedia.org', False);
end;

procedure TTlsPublicHostsTests.TestGithub;
begin
  Self.CheckHost('github.com', False);
end;

procedure TTlsPublicHostsTests.TestHttpsGet_Cloudflare;
var
  Client: THttpClient;
  Resp: THttpClientResponse;
begin
  if not NetTestsEnabled(Self) then
    Exit;
  Client := THttpClient.Create();
  Client.ConnectTimeoutMs := 10000;
  Client.ReadTimeoutMs := 10000;
  Client.MaxRedirects := 0;
  Resp := Client.Get('https://www.cloudflare.com/robots.txt');
  AssertTrue('a response', Resp <> nil);
  WriteLn('  https://www.cloudflare.com/robots.txt: ', Resp.Status, ', ', Length(Resp.Body), ' bytes');
  AssertEquals('status', 200, Resp.Status);
  AssertTrue('a body', Length(Resp.Body) > 0);
end;

initialization
  RegisterTest(TBlaiseTlsProviderTests);
  RegisterTest(TOpenSSLPortInteropTests);
  RegisterTest(TBlaiseTlsPortInteropTests);
  RegisterTest(TTlsPublicHostsTests);

end.
