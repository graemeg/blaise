{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Tls13.Client - the TLS 1.3 client handshake engine (RFC 8446),
  a state machine with no socket and no fiber awareness.  The memory BIOs,
  the record pump, alerts and KeyUpdate are TTls13Engine's
  (Security.Tls13.Engine), shared with the server engine; this unit holds
  the client's handshake states.

  Memory BIOs.  The caller moves bytes: FeedCiphertext hands the engine
  what it read from the peer, TakeCiphertext returns what the engine wants
  sent.  Handshake advances the state machine as far as the bytes allow and
  answers twWrite (bytes are waiting in the send buffer: take and send
  them, then call again), twRead (the engine needs more bytes from the
  peer) or twNone (the handshake is complete).  After it, Write seals
  application data into the send buffer and Read returns decrypted data:
  0 bytes with LastWant = twRead means more ciphertext is needed, 0 bytes
  with PeerClosed means the peer sent close_notify, a clean end of stream.
  Shutdown queues our close_notify.  The pump loop of a blocking or fiber
  wrapper is: Handshake, send TakeCiphertext, on twRead receive and Feed,
  until twNone.

  The handshake (RFC 8446 2, 4).  The ClientHello offers TLS 1.3 only
  (supported_versions [0x0304]), the cipher suites ChaCha20-Poly1305,
  AES-256-GCM, AES-128-GCM in that order, the x25519 group with its key
  share, the signature schemes of TlsClientSignatureSchemes, SNI and
  ALPN when configured, and a 32-byte legacy_session_id (middlebox
  compatibility mode, D.4: a change_cipher_spec record goes before our
  encrypted flight, also after a HelloRetryRequest, and one unprotected
  change_cipher_spec from the server is dropped).  Then, in order: ServerHello (or one cookie-only
  HelloRetryRequest), EncryptedExtensions, an optional CertificateRequest
  (answered with an empty Certificate), Certificate, CertificateVerify
  (verified over the 4.4.3 content with the leaf's key), path validation
  of the chain against the trust store with the SNI host name when
  verification is on (the default), the server's Finished (compared in
  constant time) and our Finished.  The key schedule of 7.1 runs on a
  running transcript hash whose snapshots are taken at the points the RFC
  names; handshake and application traffic keys are installed into
  TTls13RecordProtection at the key changes.

  After the handshake, NewSessionTicket is checked for framing and
  discarded (no resumption), KeyUpdate updates the read key (and, when the
  peer requests it, we send our own and update the write key), and any
  other handshake message is unexpected_message.  Handshake messages are
  reassembled across records and split out of shared records; a message
  may not straddle a key change (5.1).

  Failure.  Any protocol violation queues the fatal alert that reports it
  into the send buffer (protected under the current write key once there
  is one), marks the engine dead, wipes its secrets and raises ETlsAlert
  with the alert code; the caller should still send TakeCiphertext so the
  peer learns why.  An alert from the peer raises ETlsAlertReceived (an
  ETlsAlert) and nothing is sent back.  Every later call raises again.

  Secrets (the ephemeral private key, the handshake and master secrets, the
  traffic secrets in the record protection) are wiped as soon as they are
  no longer needed, on failure and on destruction.

  Test hooks.  TTls13ClientOptions can fix the client random, the
  legacy_session_id and the x25519 private key, and can replace the whole
  ClientHello with given bytes (TestClientHello) whose offer is read back
  from them: RFC 8448's traces carry extensions this client never sends,
  so they replay through that hook rather than by bending the production
  ClientHello.  The RSA modulus floor (MinRsaBits) can only be raised;
  LowerRsaFloorForTestsOnly lowers it for the tests that use RFC 8448's
  1024-bit certificate. }

unit Security.Tls13.Client;

interface

uses
  SysUtils, Generics.Collections, Security.Crypto, Security.X509, Security.X509.Verify,
  Security.X509.Trust, Security.X25519, Security.Tls13.Record, Security.Tls13.Handshake,
  Security.Tls13.Engine;

type
  TTls13HandshakeState = (hsStart, hsWaitServerHello, hsWaitEncryptedExtensions,
    hsWaitCertificateOrRequest, hsWaitCertificate, hsWaitCertificateVerify,
    hsWaitFinished, hsConnected);

  TTls13ClientOptions = class
  private
    FMinRsaBits: Int;
    procedure SetMinRsaBits(AValue: Int);
  public
    { The server's name: sent as SNI (unless an IP literal) and checked
      against the certificate. }
    HostName: string;
    { ALPN protocols to offer, in preference order; none offers no ALPN. }
    Alpn: TList<string>;
    { Validate the server's certificate chain and host name (default
      True).  Off, CertificateVerify is still checked with the leaf's key,
      but anyone can impersonate the server: for tests only. }
    VerifyPeer: Boolean;
    { The anchors; nil uses the system trust store. }
    TrustStore: TTrustStore;
    { Unix seconds (UTC) to validate the chain at; 0 uses the clock. }
    VerifyTime: Int64;
    { Test hooks: fixed client random (32 bytes), legacy_session_id (with
      TestSessionIdSet, so it may be empty), x25519 private key (32 bytes),
      and the whole ClientHello message. }
    TestClientRandom: string;
    TestSessionId: string;
    TestSessionIdSet: Boolean;
    TestX25519PrivateKey: string;
    TestClientHello: string;
    constructor Create;
    procedure AddAlpn(const AProtocol: string);
    procedure SetTestSessionId(const AId: string);
    { Test hook: sets the RSA floor below RSA_MIN_MODULUS_BITS, for RFC
      8448's 1024-bit certificate.  Never call it outside a test. }
    procedure LowerRsaFloorForTestsOnly(ABits: Int);
    { Smallest RSA modulus accepted, in bits: RSA_MIN_MODULUS_BITS (2048)
      unless raised.  Setting a value below RSA_MIN_MODULUS_BITS raises
      ERangeError: a caller can tighten the floor, never weaken it. }
    property MinRsaBits: Int read FMinRsaBits write SetMinRsaBits;
  end;

  TTls13ClientEngine = class(TTls13Engine)
  private
    FOptions: TTls13ClientOptions;
    FState: TTls13HandshakeState;
    FOffer: TTls13Offer;
    FKeyPair: TX25519KeyPair;
    FClientHello1: string;
    FHrrSeen: Boolean;
    FHrrSuiteCode: Int;
    FClientHsSecret: string;
    FServerHsSecret: string;
    FMasterSecret: string;
    FCertRequested: Boolean;
    FCertRequestContext: string;
    FServerCerts: TList<TCertificate>;
    FVerifyResult: TVerifyResult;

    procedure SendClientHello;
    procedure HandleServerHello(const AMessage, ABody: string);
    procedure HandleHelloRetryRequest(const AMessage: string; ASh: TTls13ServerHello);
    procedure HandleEncryptedExtensions(const AMessage, ABody: string);
    procedure HandleCertificateRequest(const AMessage, ABody: string);
    procedure HandleCertificate(const AMessage, ABody: string);
    procedure HandleCertificateVerify(const AMessage, ABody: string);
    procedure HandleServerFinished(const AMessage, ABody: string);
    procedure ValidateChain;
    procedure CheckServerHelloCommon(ASh: TTls13ServerHello; out AVersion: Int);
    { The 4.2 rules for a server's extensions: one recognised but not
      allowed in this message (AKind as ExtensionAllowedIn) is
      illegal_parameter, one we did not send unsupported_extension. }
    procedure CheckExtensionsAllowed(AExts: TList<TTlsExtension>; const AKind, AWhat: string);
  protected
    procedure WipeSecrets; override;
    procedure BeforeRecords; override;
    procedure HandleHandshakeMessage(const AMessage: string); override;
    procedure HandlePostHandshakeMessage(const AMessage, ABody: string); override;
    function CcsAllowed: Boolean; override;
  public
    { An engine for one connection with AOptions (kept; not to be changed
      while the engine lives).  The memory-BIO API (FeedCiphertext,
      TakeCiphertext, Handshake, Read, Write, Shutdown ...) is
      TTls13Engine's. }
    constructor Create(AOptions: TTls13ClientOptions);
    property State: TTls13HandshakeState read FState;
    { The result of path validation (vrOk until it fails). }
    property VerifyResult: TVerifyResult read FVerifyResult;
    { Whether the server sent a CertificateRequest (answered with an empty
      Certificate). }
    property CertificateRequested: Boolean read FCertRequested;
    { Whether the server sent a HelloRetryRequest. }
    property HelloRetried: Boolean read FHrrSeen;
    { The server's certificates as sent, leaf first. }
    property ServerCertificates: TList<TCertificate> read FServerCerts;
  end;

implementation

uses
  Security.Aes, Security.Kdf, Security.Random, Security.Tls13.KeySchedule,
  Security.X509.Signatures, Security.X509.Trust.System, Security.Rsa;

{ The X.509 signature algorithm a TLS 1.3 SignatureScheme names for
  CertificateVerify; False for one that may not be used there (RSA PKCS#1
  v1.5, 4.4.3) or that this client cannot verify. }
function SchemeAlgorithm(AScheme: Int; out AAlg: TSignatureAlgorithmId): Boolean;
begin
  AAlg.Kind := saUnknown;
  AAlg.Oid := '';
  AAlg.Der := '';
  AAlg.Hash := haNone;
  AAlg.PssMgfHash := haNone;
  AAlg.PssSaltLength := 0;
  Result := True;
  case AScheme of
    TLS_SIG_RSA_PSS_RSAE_SHA256:
      begin
        AAlg.Kind := saRsaPss;
        AAlg.Hash := haSha256;
        AAlg.PssMgfHash := haSha256;
        AAlg.PssSaltLength := 32;
      end;
    TLS_SIG_RSA_PSS_RSAE_SHA384:
      begin
        AAlg.Kind := saRsaPss;
        AAlg.Hash := haSha384;
        AAlg.PssMgfHash := haSha384;
        AAlg.PssSaltLength := 48;
      end;
    TLS_SIG_RSA_PSS_RSAE_SHA512:
      begin
        AAlg.Kind := saRsaPss;
        AAlg.Hash := haSha512;
        AAlg.PssMgfHash := haSha512;
        AAlg.PssSaltLength := 64;
      end;
    TLS_SIG_ECDSA_SECP256R1_SHA256:
      begin
        AAlg.Kind := saEcdsaSha256;
        AAlg.Hash := haSha256;
      end;
    TLS_SIG_ED25519:
      AAlg.Kind := saEd25519;
  else
    Result := False;
  end;
end;

{ Whether AKey is the kind of key AScheme signs with (4.2.3: rsa_pss_rsae
  needs an rsaEncryption key, ecdsa_secp256r1_sha256 a P-256 key). }
function SchemeFitsKey(AScheme: Int; AKey: TPublicKeyInfo): Boolean;
begin
  case AScheme of
    TLS_SIG_RSA_PSS_RSAE_SHA256, TLS_SIG_RSA_PSS_RSAE_SHA384, TLS_SIG_RSA_PSS_RSAE_SHA512:
      Result := AKey.Algorithm = pkRsa;
    TLS_SIG_ECDSA_SECP256R1_SHA256:
      Result := (AKey.Algorithm = pkEc) and (AKey.Curve = ecP256);
    TLS_SIG_ED25519:
      Result := AKey.Algorithm = pkEd25519;
  else
    Result := False;
  end;
end;

{ Whether extension AType may appear in the message (4.2's table; RFC 8449
  for record_size_limit).  AKind: 'SH', 'HRR', 'EE', 'CT', 'CR'.  False
  also for a type this client does not recognise. }
function ExtensionAllowedIn(AType: Int; const AKind: string): Boolean;
begin
  case AType of
    TLS_EXT_SERVER_NAME, TLS_EXT_MAX_FRAGMENT_LENGTH, TLS_EXT_SUPPORTED_GROUPS,
    TLS_EXT_USE_SRTP, TLS_EXT_HEARTBEAT, TLS_EXT_ALPN, TLS_EXT_CLIENT_CERTIFICATE_TYPE,
    TLS_EXT_SERVER_CERTIFICATE_TYPE, TLS_EXT_RECORD_SIZE_LIMIT:
      Result := AKind = 'EE';
    TLS_EXT_STATUS_REQUEST, TLS_EXT_SIGNED_CERTIFICATE_TIMESTAMP:
      Result := (AKind = 'CR') or (AKind = 'CT');
    TLS_EXT_SIGNATURE_ALGORITHMS, TLS_EXT_CERTIFICATE_AUTHORITIES,
    TLS_EXT_SIGNATURE_ALGORITHMS_CERT, TLS_EXT_OID_FILTERS:
      Result := AKind = 'CR';
    TLS_EXT_PRE_SHARED_KEY:
      Result := AKind = 'SH';
    TLS_EXT_EARLY_DATA:
      Result := AKind = 'EE';
    TLS_EXT_SUPPORTED_VERSIONS, TLS_EXT_KEY_SHARE:
      Result := (AKind = 'SH') or (AKind = 'HRR');
    TLS_EXT_COOKIE:
      Result := AKind = 'HRR';
  else
    Result := False;
  end;
end;

function IsRecognisedExtension(AType: Int): Boolean;
begin
  case AType of
    TLS_EXT_SERVER_NAME, TLS_EXT_MAX_FRAGMENT_LENGTH, TLS_EXT_STATUS_REQUEST,
    TLS_EXT_SUPPORTED_GROUPS, TLS_EXT_SIGNATURE_ALGORITHMS, TLS_EXT_USE_SRTP,
    TLS_EXT_HEARTBEAT, TLS_EXT_ALPN, TLS_EXT_SIGNED_CERTIFICATE_TIMESTAMP,
    TLS_EXT_CLIENT_CERTIFICATE_TYPE, TLS_EXT_SERVER_CERTIFICATE_TYPE, TLS_EXT_PADDING,
    TLS_EXT_RECORD_SIZE_LIMIT, TLS_EXT_PRE_SHARED_KEY, TLS_EXT_EARLY_DATA,
    TLS_EXT_SUPPORTED_VERSIONS, TLS_EXT_COOKIE, TLS_EXT_PSK_KEY_EXCHANGE_MODES,
    TLS_EXT_CERTIFICATE_AUTHORITIES, TLS_EXT_OID_FILTERS, TLS_EXT_POST_HANDSHAKE_AUTH,
    TLS_EXT_SIGNATURE_ALGORITHMS_CERT, TLS_EXT_KEY_SHARE:
      Result := True;
  else
    Result := False;
  end;
end;

function ChainAlert(AResult: TVerifyResult): Int;
begin
  case AResult of
    vrUntrustedRoot: Result := TLS_ALERT_UNKNOWN_CA;
    vrExpired, vrNotYetValid: Result := TLS_ALERT_CERTIFICATE_EXPIRED;
    vrUnsupportedSignatureAlgorithm: Result := TLS_ALERT_UNSUPPORTED_CERTIFICATE;
  else
    Result := TLS_ALERT_BAD_CERTIFICATE;
  end;
end;

{ TTls13ClientOptions }

constructor TTls13ClientOptions.Create;
begin
  inherited Create();
  Alpn := TList<string>.Create();
  VerifyPeer := True;
  FMinRsaBits := RSA_MIN_MODULUS_BITS;
end;

procedure TTls13ClientOptions.SetMinRsaBits(AValue: Int);
begin
  if AValue < RSA_MIN_MODULUS_BITS then
    raise ERangeError.Create('TLS: the RSA floor cannot be lowered below ' +
      IntToStr(RSA_MIN_MODULUS_BITS) + ' bits');
  FMinRsaBits := AValue;
end;

procedure TTls13ClientOptions.LowerRsaFloorForTestsOnly(ABits: Int);
begin
  FMinRsaBits := ABits;
end;

procedure TTls13ClientOptions.AddAlpn(const AProtocol: string);
begin
  Alpn.Add(AProtocol);
end;

procedure TTls13ClientOptions.SetTestSessionId(const AId: string);
begin
  TestSessionId := AId;
  TestSessionIdSet := True;
end;

{ TTls13ClientEngine }

constructor TTls13ClientEngine.Create(AOptions: TTls13ClientOptions);
begin
  inherited Create();
  FOptions := AOptions;
  FState := hsStart;
  FServerCerts := TList<TCertificate>.Create();
  FVerifyResult := vrOk;
end;

procedure TTls13ClientEngine.WipeSecrets;
begin
  WipeString(FClientHsSecret);
  WipeString(FServerHsSecret);
  WipeString(FMasterSecret);
  if FKeyPair <> nil then
  begin
    FKeyPair.Free();
    FKeyPair := nil;
  end;
  inherited WipeSecrets();
end;

procedure TTls13ClientEngine.BeforeRecords;
begin
  if FState = hsStart then
    Self.SendClientHello();
end;

function TTls13ClientEngine.CcsAllowed: Boolean;
begin
  { after our first ClientHello and before the server's Finished }
  Result := (FState >= hsWaitServerHello) and (FState <= hsWaitFinished);
end;

{ ---- sending ---- }

procedure TTls13ClientEngine.SendClientHello;
var
  Random, SessionId, Hello: string;
begin
  if FOptions.TestX25519PrivateKey <> '' then
    FKeyPair := TX25519KeyPair.CreateFromPrivateKey(FOptions.TestX25519PrivateKey)
  else
    FKeyPair := TX25519KeyPair.Create();
  if FOptions.TestClientHello <> '' then
  begin
    Hello := FOptions.TestClientHello;
    FOffer := ParseClientHelloOffer(Hello);
  end
  else
  begin
    if FOptions.TestClientRandom <> '' then
      Random := FOptions.TestClientRandom
    else
      Random := RandomBytes(32);
    if FOptions.TestSessionIdSet then
      SessionId := FOptions.TestSessionId
    else
      SessionId := RandomBytes(32);
    if Length(Random) <> 32 then
      TlsFail(TLS_ALERT_INTERNAL_ERROR, 'the client random must be 32 bytes');
    if Length(SessionId) > 32 then
      TlsFail(TLS_ALERT_INTERNAL_ERROR, 'the legacy_session_id is at most 32 bytes');
    FOffer := NewTls13Offer(Random, SessionId, FOptions.HostName, FKeyPair.PublicKey,
      FOptions.Alpn);
    Hello := BuildClientHello(FOffer, '');
  end;
  FCompat := FOffer.SessionId <> '';
  FClientHello1 := Hello;
  { the first ClientHello may carry the record version 0x0301 (5.1) }
  Self.QueueRecord(TlsPlaintextRecords(TLS_CT_HANDSHAKE, Hello, $0301));
  FState := hsWaitServerHello;
end;

{ ---- receiving ---- }

procedure TTls13ClientEngine.HandleHandshakeMessage(const AMessage: string);
var
  MsgType: Int;
  Body: string;
begin
  MsgType := Byte(AMessage[0]);
  Body := Copy(AMessage, TLS_HANDSHAKE_HEADER_SIZE, Length(AMessage) - TLS_HANDSHAKE_HEADER_SIZE);
  case FState of
    hsWaitServerHello:
      if MsgType = TLS_HS_SERVER_HELLO then
        Self.HandleServerHello(AMessage, Body)
      else
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'handshake message ' + IntToStr(MsgType) + ' where ServerHello was due');
    hsWaitEncryptedExtensions:
      if MsgType = TLS_HS_ENCRYPTED_EXTENSIONS then
        Self.HandleEncryptedExtensions(AMessage, Body)
      else
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'handshake message ' + IntToStr(MsgType) + ' where EncryptedExtensions was due');
    hsWaitCertificateOrRequest:
      if MsgType = TLS_HS_CERTIFICATE_REQUEST then
        Self.HandleCertificateRequest(AMessage, Body)
      else if MsgType = TLS_HS_CERTIFICATE then
        Self.HandleCertificate(AMessage, Body)
      else
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'handshake message ' + IntToStr(MsgType) + ' where Certificate was due');
    hsWaitCertificate:
      if MsgType = TLS_HS_CERTIFICATE then
        Self.HandleCertificate(AMessage, Body)
      else
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'handshake message ' + IntToStr(MsgType) + ' where Certificate was due');
    hsWaitCertificateVerify:
      if MsgType = TLS_HS_CERTIFICATE_VERIFY then
        Self.HandleCertificateVerify(AMessage, Body)
      else
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'handshake message ' + IntToStr(MsgType) + ' where CertificateVerify was due');
    hsWaitFinished:
      if MsgType = TLS_HS_FINISHED then
        Self.HandleServerFinished(AMessage, Body)
      else
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'handshake message ' + IntToStr(MsgType) + ' where Finished was due');
  else
    TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'a handshake message before the ClientHello');
  end;
end;

procedure TTls13ClientEngine.CheckServerHelloCommon(ASh: TTls13ServerHello; out AVersion: Int);
var
  Data, Tail: string;
  R: TTlsReader;
begin
  AVersion := 0;
  { supported_versions decides how the rest is read (4.1.3, 4.2.1) }
  if ASh.Find(TLS_EXT_SUPPORTED_VERSIONS, Data) then
  begin
    R := TTlsReader.Create(Data, 'supported_versions');
    AVersion := R.U16();
    R.ExpectEnd();
  end
  else
  begin
    { a TLS 1.2 or older ServerHello: first the downgrade sentinel, then
      the version this client does not speak }
    Tail := Copy(ASh.Random, 24, 8);
    if (Tail = TlsDowngradeSentinel(True)) or (Tail = TlsDowngradeSentinel(False)) then
      TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ServerHello: the downgrade sentinel is set');
    TlsFail(TLS_ALERT_PROTOCOL_VERSION,
      'ServerHello: the server chose version ' + IntToHex(ASh.LegacyVersion, 4) + ', not TLS 1.3');
  end;
  if AVersion <> TLS_VERSION_13 then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'ServerHello: supported_versions selects ' + IntToHex(AVersion, 4) + ', which was not offered');
  if ASh.LegacyVersion <> TLS_VERSION_12 then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ServerHello: legacy_version is not 0x0303');
  if ASh.SessionIdEcho <> FOffer.SessionId then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ServerHello: legacy_session_id_echo does not match');
  if not FOffer.OffersSuite(ASh.CipherSuite) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'ServerHello: cipher suite ' + IntToHex(ASh.CipherSuite, 4) + ' was not offered');
  if ASh.CompressionMethod <> 0 then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ServerHello: legacy_compression_method is not 0');
end;

procedure TTls13ClientEngine.CheckExtensionsAllowed(AExts: TList<TTlsExtension>;
  const AKind, AWhat: string);
var
  I, T: Int;
begin
  for I := 0 to AExts.Count - 1 do
  begin
    T := AExts[I].ExtType;
    if IsRecognisedExtension(T) and not ExtensionAllowedIn(T, AKind) then
      TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
        AWhat + ': extension ' + IntToStr(T) + ' may not appear here');
    { a response to an extension we did not send; the HelloRetryRequest's
      cookie is the one exception (4.2) }
    if not FOffer.SentExtension(T) and not ((AKind = 'HRR') and (T = TLS_EXT_COOKIE)) then
      TlsFail(TLS_ALERT_UNSUPPORTED_EXTENSION,
        AWhat + ': extension ' + IntToStr(T) + ' was not offered');
  end;
end;

procedure TTls13ClientEngine.HandleServerHello(const AMessage, ABody: string);
var
  Sh: TTls13ServerHello;
  Version, Group: Int;
  Data, Share, Shared, EmptyHash, Early, Derived, HsSecret, Th: string;
  R: TTlsReader;
begin
  Sh := ParseServerHello(ABody);
  Self.CheckServerHelloCommon(Sh, Version);
  if Sh.IsHelloRetryRequest then
  begin
    Self.HandleHelloRetryRequest(AMessage, Sh);
    Exit;
  end;
  if FHrrSeen and (Sh.CipherSuite <> FHrrSuiteCode) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'ServerHello: the cipher suite differs from the HelloRetryRequest''s');
  Self.CheckExtensionsAllowed(Sh.Extensions, 'SH', 'ServerHello');
  if not Sh.Find(TLS_EXT_KEY_SHARE, Data) then
    TlsFail(TLS_ALERT_MISSING_EXTENSION, 'ServerHello: no key_share');
  R := TTlsReader.Create(Data, 'ServerHello key_share');
  Group := R.U16();
  Share := R.Vector16();
  R.ExpectEnd();
  if not FOffer.SentKeyShare(Group) or (Group <> TLS_GROUP_X25519) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'ServerHello: key_share group ' + IntToHex(Group, 4) + ' was not offered');
  if Length(Share) <> X25519_KEY_SIZE then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ServerHello: an x25519 key share is 32 bytes');
  if not FKeyPair.SharedSecret(Share, Shared) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ServerHello: the x25519 shared secret is zero');
  FKeyPair.Free();
  FKeyPair := nil;

  TlsCipherSuiteFromCode(Sh.CipherSuite, FSuite);
  if not FHrrSeen then
  begin
    Self.StartTranscript();
    FTranscript.Update(FClientHello1);
  end;
  FTranscript.Update(AMessage);

  { the key schedule of 7.1, with no PSK }
  EmptyHash := FHash.Create().Finish();
  Early := HkdfExtract(FHash, '', TlsZeroBytes(FHashLen));
  Derived := Tls13DeriveSecret(FHash, Early, 'derived', EmptyHash);
  HsSecret := HkdfExtract(FHash, Derived, Shared);
  WipeString(Shared);
  WipeString(Early);
  WipeString(Derived);
  Th := Self.TranscriptHash();
  FClientHsSecret := Tls13DeriveSecret(FHash, HsSecret, 'c hs traffic', Th);
  FServerHsSecret := Tls13DeriveSecret(FHash, HsSecret, 's hs traffic', Th);
  Derived := Tls13DeriveSecret(FHash, HsSecret, 'derived', EmptyHash);
  FMasterSecret := HkdfExtract(FHash, Derived, TlsZeroBytes(FHashLen));
  WipeString(Derived);
  WipeString(HsSecret);

  FReadProt := TTls13RecordProtection.Create(FSuite, FServerHsSecret);
  FWriteProt := TTls13RecordProtection.Create(FSuite, FClientHsSecret);
  FReadKeyChanged := True;
  FState := hsWaitEncryptedExtensions;
end;

procedure TTls13ClientEngine.HandleHelloRetryRequest(const AMessage: string;
  ASh: TTls13ServerHello);
var
  Data, Cookie, Hello, MessageHash: string;
  HasKeyShare, HasCookie: Boolean;
  Group: Int;
  R: TTlsReader;
begin
  if FHrrSeen then
    TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'a second HelloRetryRequest');
  Self.CheckExtensionsAllowed(ASh.Extensions, 'HRR', 'HelloRetryRequest');
  HasKeyShare := ASh.Find(TLS_EXT_KEY_SHARE, Data);
  if HasKeyShare then
  begin
    R := TTlsReader.Create(Data, 'HelloRetryRequest key_share');
    Group := R.U16();
    R.ExpectEnd();
    { 4.2.8: the group must be offered in supported_groups and must not be
      one we already sent a share for }
    if not FOffer.OffersGroup(Group) or FOffer.SentKeyShare(Group) then
      TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
        'HelloRetryRequest: selected_group ' + IntToHex(Group, 4) + ' is not acceptable');
    { a group offered but not implemented here (only a replayed trace
      offers one) cannot be satisfied }
    TlsFail(TLS_ALERT_HANDSHAKE_FAILURE,
      'HelloRetryRequest: group ' + IntToHex(Group, 4) + ' is not supported');
  end;
  HasCookie := ASh.Find(TLS_EXT_COOKIE, Data);
  Cookie := '';
  if HasCookie then
  begin
    R := TTlsReader.Create(Data, 'HelloRetryRequest cookie');
    Cookie := R.Vector16();
    R.ExpectEnd();
    if Cookie = '' then
      TlsFail(TLS_ALERT_DECODE_ERROR, 'HelloRetryRequest: an empty cookie');
  end;
  if not HasCookie then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'HelloRetryRequest: it would not change the ClientHello');

  FHrrSeen := True;
  FHrrSuiteCode := ASh.CipherSuite;
  TlsCipherSuiteFromCode(ASh.CipherSuite, FSuite);
  { the transcript restarts with message_hash(Hash(ClientHello1)) (4.4.1) }
  Self.StartTranscript();
  FTranscript.Update(FClientHello1);
  MessageHash := FTranscript.Finish();
  FTranscript.Update(TlsHandshakeMessage(TLS_HS_MESSAGE_HASH, MessageHash));
  FTranscript.Update(AMessage);
  Hello := ClientHelloWithCookie(FClientHello1, Cookie);
  FTranscript.Update(Hello);
  FOffer.ExtensionTypes.Add(TLS_EXT_COOKIE);
  { the compatibility-mode change_cipher_spec waits for the encrypted
    flight (D.4 allows either place): a stateless server that answered
    with this HelloRetryRequest expects a ClientHello, not a
    change_cipher_spec, as the first record of the retry }
  Self.QueueRecord(TlsPlaintextRecords(TLS_CT_HANDSHAKE, Hello));
  { the server must wait for the second ClientHello: nothing may follow
    the HelloRetryRequest in its record }
  FReadKeyChanged := True;
end;

procedure TTls13ClientEngine.HandleEncryptedExtensions(const AMessage, ABody: string);
var
  Exts: TList<TTlsExtension>;
  I, Limit: Int;
  Proto: string;
  R: TTlsReader;
begin
  Exts := ParseEncryptedExtensions(ABody);
  Self.CheckExtensionsAllowed(Exts, 'EE', 'EncryptedExtensions');
  for I := 0 to Exts.Count - 1 do
    case Exts[I].ExtType of
      TLS_EXT_ALPN:
        begin
          Proto := ParseServerAlpn(Exts[I].Data);
          if not FOffer.OffersAlpn(Proto) then
            TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
              'EncryptedExtensions: ALPN protocol "' + Proto + '" was not offered');
          FAlpn := Proto;
        end;
      TLS_EXT_SERVER_NAME:
        if Exts[I].Data <> '' then
          TlsFail(TLS_ALERT_DECODE_ERROR, 'EncryptedExtensions: server_name is not empty');
      TLS_EXT_RECORD_SIZE_LIMIT:
        begin
          R := TTlsReader.Create(Exts[I].Data, 'record_size_limit');
          Limit := R.U16();
          R.ExpectEnd();
          if Limit < 64 then
            TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'record_size_limit below 64');
          { the limit counts the inner content type in TLS 1.3 (RFC 8449 4) }
          if Limit - 1 < FMaxSendFragment then
            FMaxSendFragment := Limit - 1;
        end;
    end;
  FTranscript.Update(AMessage);
  FState := hsWaitCertificateOrRequest;
end;

procedure TTls13ClientEngine.HandleCertificateRequest(const AMessage, ABody: string);
var
  Req: TTls13CertificateRequest;
  I, T: Int;
  HasSigAlgs: Boolean;
begin
  Req := ParseCertificateRequest(ABody);
  if Req.RequestContext <> '' then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'CertificateRequest: the context must be empty during the handshake');
  HasSigAlgs := False;
  for I := 0 to Req.Extensions.Count - 1 do
  begin
    T := Req.Extensions[I].ExtType;
    if T = TLS_EXT_SIGNATURE_ALGORITHMS then
      HasSigAlgs := True;
    { unrecognised extensions are ignored here (4.3.2) }
    if IsRecognisedExtension(T) and not ExtensionAllowedIn(T, 'CR') then
      TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
        'CertificateRequest: extension ' + IntToStr(T) + ' may not appear here');
  end;
  if not HasSigAlgs then
    TlsFail(TLS_ALERT_MISSING_EXTENSION, 'CertificateRequest: no signature_algorithms');
  FCertRequested := True;
  FCertRequestContext := Req.RequestContext;
  FTranscript.Update(AMessage);
  FState := hsWaitCertificate;
end;

procedure TTls13ClientEngine.HandleCertificate(const AMessage, ABody: string);
var
  Msg: TTls13CertificateMessage;
  I: Int;
  Cert: TCertificate;
begin
  Msg := ParseCertificateMessage(ABody);
  if Msg.RequestContext <> '' then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'Certificate: a server''s request context must be empty');
  if Msg.Certificates.Count = 0 then
    TlsFail(TLS_ALERT_DECODE_ERROR, 'Certificate: the server sent no certificate');
  for I := 0 to Msg.EntryExtensions.Count - 1 do
    Self.CheckExtensionsAllowed(Msg.EntryExtensions[I], 'CT', 'Certificate entry');
  FServerCerts.Clear();
  for I := 0 to Msg.Certificates.Count - 1 do
  begin
    try
      Cert := ParseCertificate(Msg.Certificates[I]);
    except
      on E: Exception do
        TlsFail(TLS_ALERT_BAD_CERTIFICATE,
          'Certificate: certificate ' + IntToStr(I) + ' does not parse: ' + E.Message);
    end;
    FServerCerts.Add(Cert);
  end;
  FTranscript.Update(AMessage);
  FState := hsWaitCertificateVerify;
end;

procedure TTls13ClientEngine.HandleCertificateVerify(const AMessage, ABody: string);
var
  Scheme: Int;
  Signature, Content: string;
  Alg: TSignatureAlgorithmId;
  Leaf: TCertificate;
  Check: TSignatureCheck;
begin
  ParseCertificateVerify(ABody, Scheme, Signature);
  if not FOffer.OffersScheme(Scheme) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'CertificateVerify: signature scheme ' + IntToHex(Scheme, 4) + ' was not offered');
  if not SchemeAlgorithm(Scheme, Alg) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'CertificateVerify: signature scheme ' + IntToHex(Scheme, 4) + ' may not be used here');
  Leaf := FServerCerts[0];
  if not SchemeFitsKey(Scheme, Leaf.PublicKey) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'CertificateVerify: signature scheme ' + IntToHex(Scheme, 4) + ' does not fit the server key');
  { 64 spaces, the context string, a zero byte, Transcript-Hash(CH..Cert)
    (4.4.3) }
  Content := Tls13CertificateVerifyContent(True, Self.TranscriptHash());
  Check := VerifySignature(Alg, Leaf.PublicKey, Content, Signature, FOptions.MinRsaBits);
  if Check = scUnsupported then
    TlsFail(TLS_ALERT_BAD_CERTIFICATE, 'CertificateVerify: the server key is unsupported or too weak');
  if Check <> scValid then
    TlsFail(TLS_ALERT_DECRYPT_ERROR, 'CertificateVerify: the signature does not verify');
  if FOptions.VerifyPeer then
    Self.ValidateChain();
  FTranscript.Update(AMessage);
  FState := hsWaitFinished;
end;

procedure TTls13ClientEngine.ValidateChain;
var
  Trust: TTrustStore;
  Sigs: TCryptoSignatureVerifier;
  Verifier: TChainVerifier;
begin
  Trust := FOptions.TrustStore;
  if Trust = nil then
    Trust := LoadSystemTrustStore();
  Sigs := TCryptoSignatureVerifier.Create();
  Sigs.MinRsaBits := FOptions.MinRsaBits;
  Verifier := TChainVerifier.Create(Trust, Sigs);
  Verifier.MinRsaBits := FOptions.MinRsaBits;
  if FOptions.VerifyTime <> 0 then
    Verifier.SetTime(FOptions.VerifyTime);
  FVerifyResult := Verifier.VerifyChain(FServerCerts, FOptions.HostName);
  if FVerifyResult <> vrOk then
    TlsFail(ChainAlert(FVerifyResult), 'the server certificate is not valid: ' +
      VerifyResultName(FVerifyResult) + ' (' + Verifier.ErrorText + ')');
end;

procedure TTls13ClientEngine.HandleServerFinished(const AMessage, ABody: string);
var
  FinishedKey, Expected, Th, ClientAp, ServerAp: string;
begin
  if Length(ABody) <> FHashLen then
    TlsFail(TLS_ALERT_DECODE_ERROR, 'Finished: verify_data is not ' + IntToStr(FHashLen) + ' bytes');
  FinishedKey := Tls13HkdfExpandLabel(FHash, FServerHsSecret, 'finished', '', FHashLen);
  Expected := Hmac(FHash, FinishedKey, Self.TranscriptHash());
  WipeString(FinishedKey);
  if not ConstantTimeEqual(Expected, ABody) then
    TlsFail(TLS_ALERT_DECRYPT_ERROR, 'Finished: the server''s verify_data is wrong');
  FTranscript.Update(AMessage);

  { application traffic secrets over CH..server Finished }
  Th := Self.TranscriptHash();
  ClientAp := Tls13DeriveSecret(FHash, FMasterSecret, 'c ap traffic', Th);
  ServerAp := Tls13DeriveSecret(FHash, FMasterSecret, 's ap traffic', Th);
  FReadProt.Free();
  FReadProt := TTls13RecordProtection.Create(FSuite, ServerAp);
  FReadKeyChanged := True;

  { our second flight, under the client handshake key }
  Self.QueueChangeCipherSpec();
  if FCertRequested then
  begin
    Expected := BuildEmptyCertificate(FCertRequestContext);
    FTranscript.Update(Expected);
    Self.QueueProtected(TLS_CT_HANDSHAKE, Expected);
  end;
  FinishedKey := Tls13HkdfExpandLabel(FHash, FClientHsSecret, 'finished', '', FHashLen);
  Expected := BuildFinished(Hmac(FHash, FinishedKey, Self.TranscriptHash()));
  WipeString(FinishedKey);
  Self.QueueProtected(TLS_CT_HANDSHAKE, Expected);
  FWriteProt.Free();
  FWriteProt := TTls13RecordProtection.Create(FSuite, ClientAp);

  WipeString(ClientAp);
  WipeString(ServerAp);
  WipeString(FClientHsSecret);
  WipeString(FServerHsSecret);
  WipeString(FMasterSecret);
  FTranscript.Free();
  FTranscript := nil;
  FState := hsConnected;
  FHandshakeDone := True;
end;

procedure TTls13ClientEngine.HandlePostHandshakeMessage(const AMessage, ABody: string);
begin
  if Byte(AMessage[0]) = TLS_HS_NEW_SESSION_TICKET then
    { no resumption: the ticket is checked for framing and dropped }
    ParseNewSessionTicket(ABody)
  else
    inherited HandlePostHandshakeMessage(AMessage, ABody);
end;

end.
