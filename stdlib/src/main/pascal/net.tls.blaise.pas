{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Net.Tls.Blaise - the pure-Blaise TLS provider: the TLS 1.3 client and
  server engines of Security.Tls13.Client and Security.Tls13.Server behind
  the Net.Tls.Provider port, so Net.Tls (TTlsClient and TTlsServer) and
  Net.Http.Client speak TLS with no OpenSSL at all.

    InstallBlaiseTlsProvider();     // instead of InstallOpenSSLProvider

  Server contexts.  CreateServerContext loads the certificate chain and the
  private key (RSA, ECDSA P-256 or P-384, or Ed25519, unencrypted PEM or
  DER) with TTls13ServerCredentials.LoadFromFiles; when that fails it
  returns nil, as the OpenSSL provider does, so TTlsServer.Start returns
  False, and LastServerError says why.  A server context has no client
  authentication, so TrustCertFile returns False; AddAlpn sets the
  protocols the server accepts, in its order of preference.
  CreateWithServerProvider still hands server contexts to another provider
  instead:

    GTlsProvider := TBlaiseTlsProvider.CreateWithServerProvider(
      TOpenSSLProvider.Create());

  Contexts.  A client context verifies the server by default: the chain
  must end at an anchor of the system trust store
  (Security.X509.Trust.System, loaded once per provider, when the first
  verifying context is made) or of a PEM file given to TrustCertFile, and
  the certificate must name the host passed to NewConn, which is also sent
  as SNI (unless it is an IP literal).  CreateClientContext(False) turns
  verification off: the server's CertificateVerify is still checked
  against its own certificate, but anyone can impersonate it.  The RSA
  floor stays at the engine's default (2048 bits); nothing here lowers it.
  AddAlpn offers ALPN protocols, a provider extra the port has no call for.

  Connections.  TBlaiseTlsConn owns a client or a server engine (a
  TTls13Engine either way) and pumps it over
  the transport fd with async.io's FiberSendT/FiberRecvT, the primitives the
  OpenSSL provider's memory-BIO pump uses: under a scheduler a wait parks
  the fiber, outside one it blocks in poll(2), and IoTimeoutMs bounds each
  wait.  Read returns '' at the end of the stream: after the peer's
  close_notify (the clean end), or after a transport EOF without one, which
  is a truncation: Truncated is set and LastError says so.  A protocol
  failure sends the engine's fatal alert to the peer, closes the connection
  and leaves the alert's text in LastError.  Close sends close_notify and
  leaves the fd open for its owner.

  Thread safety: the system trust store is loaded under a lock; a context
  and its connections belong to one fiber or thread at a time. }

unit Net.Tls.Blaise;

interface

uses
  SysUtils, Classes, Generics.Collections, Net.Tls.Provider, Security.X509, Security.X509.Trust,
  Security.Tls13.Engine, Security.Tls13.Client, Security.Tls13.Server;

type
  { Raised for a TLS feature this provider does not have.  Nothing raises
    it since the server side was added; kept for callers that catch it. }
  ETlsNotSupported = class(ETlsUnavailable);

  { A connection: the engine and the pump. }
  TBlaiseTlsConn = class(TTlsConn)
  private
    FEngine: TTls13Engine;
    FOptions: TTls13ClientOptions;
    FServerOptions: TTls13ServerOptions;
    FShutDown: Boolean;
    procedure Fail(const AMessage: string);
    { Records why the connection will fail before it has started. }
    procedure NoteError(const AMessage: string);
    { Sends whatever ciphertext the engine has queued; False when the
      transport fails or times out. }
    function FlushOut: Boolean;
    { One read from the transport into the engine: >0 bytes fed, 0 EOF, <0
      an error or a timeout. }
    function PumpIn: Int64;
    function GetClientEngine: TTls13ClientEngine;
    function GetServerEngine: TTls13ServerEngine;
  public
    { A client connection. }
    constructor Create(AOptions: TTls13ClientOptions; AFd: Int);
    { A server connection. }
    constructor CreateServer(AOptions: TTls13ServerOptions; AFd: Int);
    destructor Destroy; override;
    function Handshake: Boolean; override;
    function Read(AMaxBytes: Int): string; override;
    function Write(const AData: string): Boolean; override;
    procedure Close; override;
    { The protocol the server chose by ALPN, '' when none. }
    function NegotiatedAlpn: string;
    { The engine, for diagnostics (the suite, the alerts). }
    property Engine: TTls13Engine read FEngine;
    { The engine of a client connection (the server's certificates), nil
      on a server connection. }
    property ClientEngine: TTls13ClientEngine read GetClientEngine;
    { The engine of a server connection (the server name the client asked
      for), nil on a client connection. }
    property ServerEngine: TTls13ServerEngine read GetServerEngine;
    { The options a client connection runs with, nil on a server one. }
    property Options: TTls13ClientOptions read FOptions;
    { The options a server connection runs with, nil on a client one. }
    property ServerOptions: TTls13ServerOptions read FServerOptions;
  end;

  { A client context: verification, trust anchors and ALPN. }
  TBlaiseTlsContext = class(TTlsContext)
  private
    FVerify: Boolean;
    FTrust: TTrustStore;
    FOwnTrust: Boolean;
    FTrustError: string;
    FAlpn: TList<string>;
  public
    { ATrust is the system trust store (shared, never changed here), nil
      when it could not be loaded, ATrustError then saying why. }
    constructor Create(AVerify: Boolean; ATrust: TTrustStore; const ATrustError: string);
    function NewConn(AFd: Int; const AHostName: string): TTlsConn; override;
    { Adds the certificates of the PEM (or DER) file APemPath to this
      context's anchors; False when it holds none or cannot be read. }
    function TrustCertFile(const APemPath: string): Boolean; override;
    { Offers AProtocol by ALPN on the connections made from now on. }
    procedure AddAlpn(const AProtocol: string);
    property Verify: Boolean read FVerify;
    { The anchors connections are verified against; nil when there are
      none. }
    property TrustStore: TTrustStore read FTrust;
  end;

  { A server context: the credentials and the options every connection
    made from it shares.  The credentials' key is wiped when the context
    goes. }
  TBlaiseTlsServerContext = class(TTlsContext)
  private
    FOptions: TTls13ServerOptions;
  public
    constructor Create(AOptions: TTls13ServerOptions);
    destructor Destroy; override;
    function NewConn(AFd: Int; const AHostName: string): TTlsConn; override;
    { False: the server does not ask for client certificates. }
    function TrustCertFile(const APemPath: string): Boolean; override;
    { Accepts AProtocol by ALPN on the connections made from now on, after
      those added before it. }
    procedure AddAlpn(const AProtocol: string);
    property Options: TTls13ServerOptions read FOptions;
  end;

  { The provider. }
  TBlaiseTlsProvider = class(TTlsProvider)
  private
    FServerProvider: TTlsProvider;
    FLock: TCriticalSection;
    FSystemLoaded: Boolean;
    FSystemTrust: TTrustStore;
    FSystemError: string;
    FLastServerError: string;
    procedure LoadSystemTrust;
  public
    constructor Create;
    { The pure-Blaise client, with server contexts made by AServerProvider
      (a TOpenSSLProvider, say). }
    constructor CreateWithServerProvider(AServerProvider: TTlsProvider);
    destructor Destroy; override;
    function CreateClientContext(const AVerify: Boolean): TTlsContext; override;
    { A TBlaiseTlsServerContext for the chain in ACertPemPath and the key
      in AKeyPemPath; nil, with LastServerError saying why, when they
      cannot be loaded or do not match.  Made by the server provider
      instead when one was given. }
    function CreateServerContext(const ACertPemPath, AKeyPemPath: string): TTlsContext; override;
    { Why the last CreateServerContext returned nil; '' after one that
      succeeded. }
    property LastServerError: string read FLastServerError;
  end;

{ Install a TBlaiseTlsProvider as GTlsProvider when none is installed
  (idempotent, as InstallOpenSSLProvider). }
procedure InstallBlaiseTlsProvider;

implementation

uses
  async.io, Net.Sockets, Security.Rsa, Security.X509.Trust.System;

const
  { Ciphertext read from the transport per call. }
  PUMP_CHUNK = 16384;

{ ---------------------------------------------------------------------------
  TBlaiseTlsConn
  --------------------------------------------------------------------------- }

constructor TBlaiseTlsConn.Create(AOptions: TTls13ClientOptions; AFd: Int);
begin
  inherited Create(AFd, False);
  FOptions := AOptions;
  FServerOptions := nil;
  FEngine := TTls13ClientEngine.Create(AOptions);
  FShutDown := False;
end;

constructor TBlaiseTlsConn.CreateServer(AOptions: TTls13ServerOptions; AFd: Int);
begin
  inherited Create(AFd, True);
  FOptions := nil;
  FServerOptions := AOptions;
  FEngine := TTls13ServerEngine.Create(AOptions);
  FShutDown := False;
end;

destructor TBlaiseTlsConn.Destroy;
begin
  Self.Close();
  FEngine := nil;
  FOptions := nil;
  FServerOptions := nil;
  inherited Destroy();
end;

function TBlaiseTlsConn.GetClientEngine: TTls13ClientEngine;
begin
  if FEngine is TTls13ClientEngine then
    Result := TTls13ClientEngine(FEngine)
  else
    Result := nil;
end;

function TBlaiseTlsConn.GetServerEngine: TTls13ServerEngine;
begin
  if FEngine is TTls13ServerEngine then
    Result := TTls13ServerEngine(FEngine)
  else
    Result := nil;
end;

{ The first failure is the one reported.  A dead engine has queued the
  alert that says why: send it so the peer learns too. }
procedure TBlaiseTlsConn.Fail(const AMessage: string);
begin
  if FLastError = '' then
    FLastError := AMessage;
  if not FClosed then
  begin
    FClosed := True;
    Self.FlushOut();
  end;
end;

procedure TBlaiseTlsConn.NoteError(const AMessage: string);
begin
  FLastError := AMessage;
end;

function TBlaiseTlsConn.FlushOut: Boolean;
var
  Data: string;
  P: PChar;
  Off, Total: Int;
  Sent: Int64;
begin
  Result := True;
  Data := FEngine.TakeCiphertext();
  Total := Length(Data);
  if Total = 0 then
    Exit;
  P := PChar(Data);
  Off := 0;
  while Off < Total do
  begin
    Sent := FiberSendT(FFd, P + Off, Total - Off, FIoTimeoutMs);
    if Sent <= 0 then
    begin
      if FLastError = '' then
        FLastError := 'TLS: sending to the peer failed or timed out';
      Exit(False);
    end;
    Off := Off + Int(Sent);
  end;
end;

function TBlaiseTlsConn.PumpIn: Int64;
var
  Buf: Pointer;
begin
  Buf := GetMem(PUMP_CHUNK);
  try
    Result := FiberRecvT(FFd, Buf, PUMP_CHUNK, FIoTimeoutMs);
    if Result > 0 then
      FEngine.FeedCiphertext(BytesToString(Buf, Int(Result)));
  finally
    FreeMem(Buf);
  end;
end;

function TBlaiseTlsConn.Handshake: Boolean;
var
  Want: TTlsWant;
  N: Int64;
begin
  Result := False;
  if FClosed then
    Exit;
  while True do
  begin
    try
      Want := FEngine.Handshake();
    except
      on E: Exception do
      begin
        Self.Fail(E.Message);
        Exit;
      end;
    end;
    if not Self.FlushOut() then
    begin
      FClosed := True;
      Exit;
    end;
    if Want = twNone then
      Exit(True);
    if Want = twRead then
    begin
      N := Self.PumpIn();
      if N <= 0 then
      begin
        if N = 0 then
          Self.Fail('TLS: the peer closed the connection during the handshake')
        else
          Self.Fail('TLS: reading the handshake failed or timed out');
        Exit;
      end;
    end;
  end;
end;

function TBlaiseTlsConn.Read(AMaxBytes: Int): string;
var
  Buf: Pointer;
  N: Int;
  Got: Int64;
begin
  Result := '';
  if (AMaxBytes <= 0) or FClosed then
    Exit;
  Buf := GetMem(AMaxBytes);
  try
    while True do
    begin
      try
        N := FEngine.Read(Buf, AMaxBytes);
      except
        on E: Exception do
        begin
          Self.Fail(E.Message);
          Exit;
        end;
      end;
      { reading can queue records of our own (a KeyUpdate answer) }
      if FEngine.HasPendingCiphertext() and not Self.FlushOut() then
        FClosed := True;
      if N > 0 then
        Exit(BytesToString(Buf, N));
      if FClosed then
        Exit;
      if FEngine.PeerClosed then
      begin
        { close_notify: the clean end of the stream }
        FClosed := True;
        Exit;
      end;
      Got := Self.PumpIn();
      if Got = 0 then
      begin
        FTruncated := True;
        Self.Fail('TLS: the peer closed the connection without close_notify (truncated)');
        Exit;
      end;
      if Got < 0 then
      begin
        Self.Fail('TLS: reading from the peer failed or timed out');
        Exit;
      end;
    end;
  finally
    FreeMem(Buf);
  end;
end;

function TBlaiseTlsConn.Write(const AData: string): Boolean;
begin
  if AData = '' then
    Exit(True);
  if FClosed then
    Exit(False);
  try
    FEngine.Write(AData);
  except
    on E: Exception do
    begin
      Self.Fail(E.Message);
      Exit(False);
    end;
  end;
  if not Self.FlushOut() then
  begin
    FClosed := True;
    Exit(False);
  end;
  Result := True;
end;

procedure TBlaiseTlsConn.Close;
begin
  FClosed := True;
  if FShutDown or (FEngine = nil) then
    Exit;
  FShutDown := True;
  { a peer that has sent its close_notify still gets ours (6.1) }
  if FEngine.Connected() then
  begin
    FEngine.Shutdown();
    Self.FlushOut();
  end;
end;

function TBlaiseTlsConn.NegotiatedAlpn: string;
begin
  Result := FEngine.NegotiatedAlpn();
end;

{ ---------------------------------------------------------------------------
  TBlaiseTlsContext
  --------------------------------------------------------------------------- }

constructor TBlaiseTlsContext.Create(AVerify: Boolean; ATrust: TTrustStore;
  const ATrustError: string);
begin
  inherited Create(False);
  FVerify := AVerify;
  FTrust := ATrust;
  FOwnTrust := False;
  FTrustError := ATrustError;
  FAlpn := TList<string>.Create();
end;

function TBlaiseTlsContext.NewConn(AFd: Int; const AHostName: string): TTlsConn;
var
  O: TTls13ClientOptions;
  I: Int;
  Conn: TBlaiseTlsConn;
begin
  O := TTls13ClientOptions.Create();
  O.HostName := AHostName;
  O.VerifyPeer := FVerify;
  { no anchors at all must not fall back to the engine's own system store
    load: an empty store fails verification, as it should }
  if FTrust <> nil then
    O.TrustStore := FTrust
  else
    O.TrustStore := TTrustStore.Create();
  for I := 0 to FAlpn.Count - 1 do
    O.AddAlpn(FAlpn[I]);
  Conn := TBlaiseTlsConn.Create(O, AFd);
  if FVerify and (FTrust = nil) and (FTrustError <> '') then
    Conn.NoteError('TLS: no trust anchors: ' + FTrustError);
  Result := Conn;
end;

function TBlaiseTlsContext.TrustCertFile(const APemPath: string): Boolean;
var
  Extra, Merged: TTrustStore;
  Anchors: TList<TCertificate>;
  I: Int;
begin
  Result := False;
  Extra := TTrustStore.Create();
  try
    Extra.AddFile(APemPath);
  except
    on E: Exception do
      Exit;
  end;
  if Extra.Count() = 0 then
    Exit;
  { the system store is shared: extend a copy of it }
  if not FOwnTrust then
  begin
    Merged := TTrustStore.Create();
    if FTrust <> nil then
    begin
      Anchors := FTrust.Anchors();
      for I := 0 to Anchors.Count - 1 do
        Merged.Add(Anchors[I]);
      Merged.Source := FTrust.Source;
    end;
    FTrust := Merged;
    FOwnTrust := True;
  end;
  Anchors := Extra.Anchors();
  for I := 0 to Anchors.Count - 1 do
    FTrust.Add(Anchors[I]);
  Result := True;
end;

procedure TBlaiseTlsContext.AddAlpn(const AProtocol: string);
begin
  FAlpn.Add(AProtocol);
end;

{ ---------------------------------------------------------------------------
  TBlaiseTlsServerContext
  --------------------------------------------------------------------------- }

constructor TBlaiseTlsServerContext.Create(AOptions: TTls13ServerOptions);
begin
  inherited Create(True);
  FOptions := AOptions;
end;

destructor TBlaiseTlsServerContext.Destroy;
begin
  { the connections hold the options too, but a context outlives the
    connections made from it (TTlsServer, TTlsStream) }
  if FOptions <> nil then
    FOptions.Credentials.Wipe();
  FOptions := nil;
  inherited Destroy();
end;

function TBlaiseTlsServerContext.NewConn(AFd: Int; const AHostName: string): TTlsConn;
begin
  Result := TBlaiseTlsConn.CreateServer(FOptions, AFd);
end;

function TBlaiseTlsServerContext.TrustCertFile(const APemPath: string): Boolean;
begin
  Result := False;
end;

procedure TBlaiseTlsServerContext.AddAlpn(const AProtocol: string);
begin
  FOptions.AddAlpn(AProtocol);
end;

{ ---------------------------------------------------------------------------
  TBlaiseTlsProvider
  --------------------------------------------------------------------------- }

constructor TBlaiseTlsProvider.Create;
begin
  FServerProvider := nil;
  FLock := TCriticalSection.Create();
  FSystemLoaded := False;
  FSystemTrust := nil;
  FSystemError := '';
end;

constructor TBlaiseTlsProvider.CreateWithServerProvider(AServerProvider: TTlsProvider);
begin
  Self.Create();
  FServerProvider := AServerProvider;
end;

destructor TBlaiseTlsProvider.Destroy;
begin
  FSystemTrust := nil;
  FServerProvider := nil;
  FLock.Free();
  inherited Destroy();
end;

procedure TBlaiseTlsProvider.LoadSystemTrust;
begin
  FLock.Enter();
  try
    if not FSystemLoaded then
    begin
      try
        FSystemTrust := LoadSystemTrustStore();
      except
        on E: Exception do
        begin
          FSystemTrust := nil;
          FSystemError := E.Message;
        end;
      end;
      FSystemLoaded := True;
    end;
  finally
    FLock.Leave();
  end;
end;

function TBlaiseTlsProvider.CreateClientContext(const AVerify: Boolean): TTlsContext;
begin
  if AVerify then
  begin
    Self.LoadSystemTrust();
    Result := TBlaiseTlsContext.Create(True, FSystemTrust, FSystemError);
  end
  else
    Result := TBlaiseTlsContext.Create(False, nil, '');
end;

function TBlaiseTlsProvider.CreateServerContext(const ACertPemPath, AKeyPemPath: string): TTlsContext;
var
  Creds: TTls13ServerCredentials;
begin
  if FServerProvider <> nil then
    Exit(FServerProvider.CreateServerContext(ACertPemPath, AKeyPemPath));
  Result := nil;
  try
    Creds := TTls13ServerCredentials.LoadFromFiles(ACertPemPath, AKeyPemPath,
      RSA_MIN_MODULUS_BITS);
  except
    on E: Exception do
    begin
      FLastServerError := E.Message;
      Exit;
    end;
  end;
  FLastServerError := '';
  Result := TBlaiseTlsServerContext.Create(TTls13ServerOptions.Create(Creds));
end;

procedure InstallBlaiseTlsProvider;
begin
  if GTlsProvider = nil then
    GTlsProvider := TBlaiseTlsProvider.Create();
end;

end.
