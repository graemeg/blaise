{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Tls13.Server - the TLS 1.3 server handshake engine (RFC 8446),
  a state machine with no socket and no fiber awareness.  The memory BIOs,
  the record pump, alerts, KeyUpdate and close_notify are TTls13Engine's
  (Security.Tls13.Engine), shared with the client; this unit holds the
  server's identity (TTls13ServerCredentials), its options and its
  handshake states.

  The handshake.  The server reads a ClientHello, checks it in the order
  of the design's validation table (decode_error for framing,
  protocol_version unless TLS 1.3 is offered, illegal_parameter for
  compression other than null and a misplaced pre_shared_key,
  missing_extension for supported_groups without key_share or the
  reverse and for no signature_algorithms, illegal_parameter for bad key
  shares, handshake_failure for no common suite, group or signature
  scheme, no_application_protocol for no ALPN overlap) and chooses the
  suite (the client's order unless PreferServerCiphers), x25519, the
  signature scheme the key allows (RSA-PSS for an RSA key, ECDSA for a
  P-256 or P-384 key, ed25519) and the ALPN protocol (the server's
  order).  A client that lists x25519 but sent no x25519 share gets one
  HelloRetryRequest (no cookie) and the transcript restarts with
  message_hash (4.4.1).  Then the whole flight goes out at once:
  ServerHello, a change_cipher_spec when the client is in middlebox
  compatibility mode (a non-empty legacy_session_id, D.4), and under the
  server handshake key EncryptedExtensions (ALPN only), Certificate (the
  chain as loaded), CertificateVerify (signed by the credentials over the
  4.4.3 content) and Finished.  The application write key is installed at
  once (nothing is written under it until the client's Finished is
  checked); the client's Finished is compared in constant time, and then
  the application read key goes in.

  Not offered: PSK and resumption (a pre_shared_key offer is ignored and
  a full handshake follows, 4.2.11), NewSessionTicket, 0-RTT (early_data
  is never accepted; records that fail to open under the client handshake
  key while the client's Finished is awaited are skipped, up to
  MaxSkippedEarlyData bytes, as 4.2.10 prescribes), 0.5-RTT data (Write
  raises until the handshake completes), client certificates and SNI
  certificate selection (the host name is reported as
  RequestedServerName only).

  Failure and secrets as the client: any violation queues the fatal alert
  that reports it, marks the engine dead, wipes the ephemeral key, the
  handshake and master secrets and the record keys, and raises ETlsAlert.

  Test hooks (TTls13ServerOptions): a fixed server random, x25519 private
  key, EncryptedExtensions body and RSA-PSS salt, so that RFC 8448's
  server flights come out byte for byte. }

unit Security.Tls13.Server;

interface

uses
  SysUtils, Generics.Collections, Security.Crypto, Security.X509, Security.X25519,
  Security.Rsa, Security.Ed25519, Security.Ecdsa, Security.PrivateKey, Security.Tls13.Record,
  Security.Tls13.Handshake, Security.Tls13.Engine;

const
  { The default bound on rejected 0-RTT bytes skipped (4.2.10). }
  TLS_DEFAULT_MAX_SKIPPED_EARLY_DATA = 16384;

type
  { The server's identity: a certificate chain and the private key of its
    leaf, checked against each other.  Immutable after creation and
    shared by every connection of a context. }
  TTls13ServerCredentials = class
  private
    FChain: TList<TCertificate>;
    FChainDer: TList<string>;
    FAlgorithm: TPublicKeyAlgorithm;
    FRsa: TRsaPrivateKey;
    FEd25519: TEd25519PrivateKey;
    FEcdsa: TEcdsaPrivateKey;
    function GetLeaf: TCertificate;
    procedure CheckPairwise;
  public
    { The credentials of AChain (leaf first, as sent) and AKey, the leaf's
      private key.  The signer is built from AKey, which is not kept (its
      owner wipes it, as TPrivateKeyInfo does when freed).  Raises
      EPrivateKeyError when the chain is empty, the key does not match the
      leaf, the leaf's keyUsage omits digitalSignature, an RSA modulus is
      below AMinRsaBits, or the key type is not supported. }
    constructor Create(AChain: TList<TCertificate>; AKey: TPrivateKeyInfo;
      AMinRsaBits: Int = RSA_MIN_MODULUS_BITS);
    { Wipes the private key. }
    destructor Destroy; override;
    { The chain in ACertPemPath and the key in AKeyPemPath; errors name the
      file. }
    static function LoadFromFiles(const ACertPemPath, AKeyPemPath: string;
      AMinRsaBits: Int = RSA_MIN_MODULUS_BITS): TTls13ServerCredentials;
    { The scheme this key signs CertificateVerify with, the first of the
      key's candidates (RSA: rsa_pss_rsae_sha256, _sha384, _sha512; P-256:
      ecdsa_secp256r1_sha256; P-384: ecdsa_secp384r1_sha384; Ed25519:
      ed25519) that AOffered lists; False when none is. }
    function SelectScheme(AOffered: TList<Int>; out AScheme: Int): Boolean;
    { The signature of AContent under AScheme.  ATestSalt fixes the
      RSA-PSS salt for known-answer tests; empty draws a random one. }
    function Sign(AScheme: Int; const AContent: string; const ATestSalt: string = ''): string;
    { Zeroes the private key; signing afterwards raises. }
    procedure Wipe;
    property Algorithm: TPublicKeyAlgorithm read FAlgorithm;
    property Chain: TList<TCertificate> read FChain;
    property ChainDer: TList<string> read FChainDer;
    property Leaf: TCertificate read GetLeaf;
  end;

  { Server settings, shared by every engine of a context: not to be
    changed while an engine lives. }
  TTls13ServerOptions = class
  public
    Credentials: TTls13ServerCredentials;
    { ALPN protocols in the server's preference order; empty ignores the
      client's ALPN offer. }
    Alpn: TList<string>;
    { False (the default): the client's suite order decides. }
    PreferServerCiphers: Boolean;
    { Rejected 0-RTT bytes skipped at most (4.2.10). }
    MaxSkippedEarlyData: Int;
    { Test hooks: the server random (32 bytes), the x25519 private key,
      the EncryptedExtensions body (RFC 8448's carries extensions this
      server never sends) and the RSA-PSS salt. }
    TestServerRandom: string;
    TestX25519PrivateKey: string;
    TestEncryptedExtensions: string;
    TestSignatureSalt: string;
    constructor Create(ACredentials: TTls13ServerCredentials);
    procedure AddAlpn(const AProtocol: string);
  end;

  TTls13ServerState = (ssWaitClientHello, ssWaitClientHello2, ssWaitClientFinished,
    ssConnected);

  TTls13ServerEngine = class(TTls13Engine)
  private
    FOptions: TTls13ServerOptions;
    FState: TTls13ServerState;
    FServerName: string;
    FScheme: Int;
    FHrrSent: Boolean;
    FSessionId: string;
    FKeyPair: TX25519KeyPair;
    FExpectedClientFinished: string;
    FClientApSecret: string;
    FSkippedEarlyData: Int;
    FEarlyDataOffered: Boolean;

    procedure HandleClientHello(const AMessage: string);
    procedure HandleClientHello2(const AMessage: string);
    procedure HandleClientFinished(const AMessage, ABody: string);
    { The checks of the validation table in order, and the choices: the
      suite, the scheme, ALPN. }
    procedure ValidateClientHello(ACh: TTls13ClientHello);
    procedure ChooseSuite(ACh: TTls13ClientHello);
    procedure SendHelloRetryRequest(const AMessage: string);
    procedure SendFlight(const AClientShare: string);
    function ServerRandom: string;
  protected
    procedure WipeSecrets; override;
    procedure HandleHandshakeMessage(const AMessage: string); override;
    function CcsAllowed: Boolean; override;
    function SkipUndecryptable(ALength: Int): Boolean; override;
  public
    { An engine for one connection with AOptions (kept; not to be changed
      while the engine lives).  The memory-BIO API is TTls13Engine's. }
    constructor Create(AOptions: TTls13ServerOptions);
    property State: TTls13ServerState read FState;
    { The SNI host name the client sent, '' if none. }
    property RequestedServerName: string read FServerName;
    property NegotiatedSignatureScheme: Int read FScheme;
    property HelloRetried: Boolean read FHrrSent;
  end;

implementation

uses
  Security.Aes, Security.Kdf, Security.Random, Security.Tls13.KeySchedule, Security.BigInt;

{ TTls13ServerCredentials }

constructor TTls13ServerCredentials.Create(AChain: TList<TCertificate>; AKey: TPrivateKeyInfo;
  AMinRsaBits: Int);
var
  I: Int;
  LeafKey: TPublicKeyInfo;
begin
  inherited Create();
  FChain := TList<TCertificate>.Create();
  FChainDer := TList<string>.Create();
  if (AChain = nil) or (AChain.Count = 0) then
    raise EPrivateKeyError.Create('TLS server: the certificate chain is empty');
  if AKey = nil then
    raise EPrivateKeyError.Create('TLS server: no private key');
  for I := 0 to AChain.Count - 1 do
  begin
    FChain.Add(AChain[I]);
    FChainDer.Add(AChain[I].RawDer);
  end;
  LeafKey := AChain[0].PublicKey;
  if AChain[0].HasKeyUsage and not AChain[0].HasKeyUsageBit(KU_DIGITAL_SIGNATURE) then
    raise EPrivateKeyError.Create(
      'TLS server: the certificate''s keyUsage does not allow digitalSignature');
  FAlgorithm := AKey.Algorithm;
  case AKey.Algorithm of
    pkRsa:
      begin
        if LeafKey.Algorithm <> pkRsa then
          raise EPrivateKeyError.Create('TLS server: an RSA key with a non-RSA certificate');
        try
          FRsa := TRsaPrivateKey.Create(AKey.RsaModulus, AKey.RsaPublicExponent, AKey.RsaPrime1,
            AKey.RsaPrime2, AKey.RsaExponent1, AKey.RsaExponent2, AKey.RsaCoefficient,
            AMinRsaBits);
        except
          on E: ECryptoError do
            raise EPrivateKeyError.Create('TLS server: ' + E.Message);
        end;
        if (FRsa.PublicKey.Modulus <> StripLeadingZeros(LeafKey.RsaModulus)) or
          (FRsa.PublicKey.Exponent <> StripLeadingZeros(LeafKey.RsaExponent)) then
        begin
          Self.Wipe();
          raise EPrivateKeyError.Create('TLS server: the private key does not match the certificate');
        end;
      end;
    pkEd25519:
      begin
        if LeafKey.Algorithm <> pkEd25519 then
          raise EPrivateKeyError.Create('TLS server: an Ed25519 key with a non-Ed25519 certificate');
        FEd25519 := TEd25519PrivateKey.Create(AKey.Ed25519Seed);
        if FEd25519.PublicKey <> LeafKey.Ed25519Key then
        begin
          Self.Wipe();
          raise EPrivateKeyError.Create('TLS server: the private key does not match the certificate');
        end;
      end;
    pkEc:
      begin
        if (LeafKey.Algorithm <> pkEc) or (LeafKey.Curve <> AKey.Curve) then
          raise EPrivateKeyError.Create('TLS server: an EC key with a certificate for another curve');
        try
          if AKey.Curve = ecP256 then
            FEcdsa := TEcdsaPrivateKey.Create(EcCurveP256(), AKey.EcPrivateKey, AKey.EcPublicPoint)
          else if AKey.Curve = ecP384 then
            FEcdsa := TEcdsaPrivateKey.Create(EcCurveP384(), AKey.EcPrivateKey, AKey.EcPublicPoint)
          else
            raise EPrivateKeyError.Create('TLS server: only P-256 and P-384 EC keys are supported');
        except
          on E: ECryptoError do
            raise EPrivateKeyError.Create('TLS server: ' + E.Message);
        end;
        if FEcdsa.PublicPoint <> LeafKey.EcPoint then
        begin
          Self.Wipe();
          raise EPrivateKeyError.Create('TLS server: the private key does not match the certificate');
        end;
      end;
  else
    raise EPrivateKeyError.Create('TLS server: this private key type is not supported');
  end;
  Self.CheckPairwise();
end;

destructor TTls13ServerCredentials.Destroy;
begin
  Self.Wipe();
  inherited Destroy();
end;

procedure TTls13ServerCredentials.Wipe;
begin
  if FRsa <> nil then
    FRsa.Wipe();
  if FEd25519 <> nil then
    FEd25519.Wipe();
  if FEcdsa <> nil then
    FEcdsa.Wipe();
end;

function TTls13ServerCredentials.GetLeaf: TCertificate;
begin
  Result := FChain[0];
end;

{ One signature over a fixed string, verified with the certificate's key. }
procedure TTls13ServerCredentials.CheckPairwise;
const
  PROBE = 'Blaise TLS 1.3 server key check';
var
  Sig: string;
  Pub: TRsaPublicKey;
  EcPub: TEcdsaPublicKey;
  Ok: Boolean;
begin
  Ok := False;
  if FRsa <> nil then
  begin
    Sig := FRsa.SignPss(PROBE, TSha256Digest);
    Pub := TRsaPublicKey.Create(Self.Leaf.PublicKey.RsaModulus, Self.Leaf.PublicKey.RsaExponent,
      FRsa.ModulusBits());
    Ok := Pub.VerifyPss(PROBE, Sig, TSha256Digest);
    Pub.Free();
  end
  else if FEd25519 <> nil then
    Ok := Ed25519Verify(Self.Leaf.PublicKey.Ed25519Key, PROBE, FEd25519.Sign(PROBE))
  else if FEcdsa <> nil then
  begin
    EcPub := TEcdsaPublicKey.Create(FEcdsa.Curve, Self.Leaf.PublicKey.EcPoint);
    Ok := EcPub.Verify(PROBE, FEcdsa.Sign(PROBE, TSha256Digest), TSha256Digest);
    EcPub.Free();
  end;
  if not Ok then
  begin
    Self.Wipe();
    raise EPrivateKeyError.Create('TLS server: a test signature does not verify with the certificate');
  end;
end;

static function TTls13ServerCredentials.LoadFromFiles(const ACertPemPath, AKeyPemPath: string;
  AMinRsaBits: Int): TTls13ServerCredentials;
var
  Chain: TList<TCertificate>;
  Key: TPrivateKeyInfo;
begin
  try
    Chain := LoadCertificatesFromFile(ACertPemPath);
  except
    on E: Exception do
      raise EPrivateKeyError.Create(E.Message + ' (in ' + ACertPemPath + ')');
  end;
  if Chain.Count = 0 then
    raise EPrivateKeyError.Create('TLS server: no certificate (in ' + ACertPemPath + ')');
  Key := LoadPrivateKeyFromFile(AKeyPemPath);
  try
    try
      Result := TTls13ServerCredentials.Create(Chain, Key, AMinRsaBits);
    except
      on E: EPrivateKeyError do
        raise EPrivateKeyError.Create(E.Message + ' (in ' + AKeyPemPath + ')');
    end;
  finally
    Key.Wipe();
  end;
end;

function TTls13ServerCredentials.SelectScheme(AOffered: TList<Int>; out AScheme: Int): Boolean;
const
  RsaSchemes: array[0..2] of Int = (TLS_SIG_RSA_PSS_RSAE_SHA256, TLS_SIG_RSA_PSS_RSAE_SHA384,
    TLS_SIG_RSA_PSS_RSAE_SHA512);
var
  I: Int;
begin
  AScheme := 0;
  Result := False;
  if FRsa <> nil then
  begin
    for I := 0 to 2 do
      if AOffered.IndexOf(RsaSchemes[I]) >= 0 then
      begin
        AScheme := RsaSchemes[I];
        Exit(True);
      end;
  end
  else if FEd25519 <> nil then
    AScheme := TLS_SIG_ED25519
  else if FEcdsa <> nil then
  begin
    if FEcdsa.Curve = EcCurveP256() then
      AScheme := TLS_SIG_ECDSA_SECP256R1_SHA256
    else
      AScheme := TLS_SIG_ECDSA_SECP384R1_SHA384;
  end;
  Result := (AScheme <> 0) and (AOffered.IndexOf(AScheme) >= 0);
  if not Result then
    AScheme := 0;
end;

function TTls13ServerCredentials.Sign(AScheme: Int; const AContent: string;
  const ATestSalt: string): string;
var
  Hash: THashDigestClass;
begin
  case AScheme of
    TLS_SIG_RSA_PSS_RSAE_SHA256, TLS_SIG_RSA_PSS_RSAE_SHA384, TLS_SIG_RSA_PSS_RSAE_SHA512:
      begin
        if FRsa = nil then
          raise ECryptoError.Create('TLS server: an RSA scheme without an RSA key');
        if AScheme = TLS_SIG_RSA_PSS_RSAE_SHA256 then
          Hash := TSha256Digest
        else if AScheme = TLS_SIG_RSA_PSS_RSAE_SHA384 then
          Hash := TSha384Digest
        else
          Hash := TSha512Digest;
        if ATestSalt <> '' then
          Result := FRsa.SignPssWithSalt(AContent, ATestSalt, Hash)
        else
          Result := FRsa.SignPss(AContent, Hash);
      end;
    TLS_SIG_ED25519:
      begin
        if FEd25519 = nil then
          raise ECryptoError.Create('TLS server: ed25519 without an Ed25519 key');
        Result := FEd25519.Sign(AContent);
      end;
    TLS_SIG_ECDSA_SECP256R1_SHA256, TLS_SIG_ECDSA_SECP384R1_SHA384:
      begin
        if FEcdsa = nil then
          raise ECryptoError.Create('TLS server: an ECDSA scheme without an EC key');
        if AScheme = TLS_SIG_ECDSA_SECP256R1_SHA256 then
          Result := FEcdsa.Sign(AContent, TSha256Digest)
        else
          Result := FEcdsa.Sign(AContent, TSha384Digest);
      end;
  else
    raise ECryptoError.Create('TLS server: signature scheme ' + IntToHex(AScheme, 4) +
      ' is not supported');
  end;
end;

{ TTls13ServerOptions }

constructor TTls13ServerOptions.Create(ACredentials: TTls13ServerCredentials);
begin
  inherited Create();
  Credentials := ACredentials;
  Alpn := TList<string>.Create();
  MaxSkippedEarlyData := TLS_DEFAULT_MAX_SKIPPED_EARLY_DATA;
end;

procedure TTls13ServerOptions.AddAlpn(const AProtocol: string);
begin
  if (Length(AProtocol) < 1) or (Length(AProtocol) > 255) then
    raise ERangeError.Create('TLS: an ALPN protocol name must be 1 to 255 bytes');
  Alpn.Add(AProtocol);
end;

{ TTls13ServerEngine }

constructor TTls13ServerEngine.Create(AOptions: TTls13ServerOptions);
begin
  inherited Create();
  if (AOptions = nil) or (AOptions.Credentials = nil) then
    raise ETlsStateError.Create('TLS server: options with credentials are required');
  FOptions := AOptions;
  FState := ssWaitClientHello;
end;

procedure TTls13ServerEngine.WipeSecrets;
begin
  WipeString(FExpectedClientFinished);
  WipeString(FClientApSecret);
  if FKeyPair <> nil then
  begin
    FKeyPair.Free();
    FKeyPair := nil;
  end;
  inherited WipeSecrets();
end;

function TTls13ServerEngine.CcsAllowed: Boolean;
begin
  { after the first ClientHello and before the client's Finished }
  Result := (FState = ssWaitClientHello2) or (FState = ssWaitClientFinished);
end;

function TTls13ServerEngine.SkipUndecryptable(ALength: Int): Boolean;
begin
  { rejected 0-RTT data, only while the client's Finished is awaited and
    only when the client offered early data (4.2.10) }
  Result := False;
  if (FState = ssWaitClientFinished) and FEarlyDataOffered and
    (FSkippedEarlyData + ALength <= FOptions.MaxSkippedEarlyData) then
  begin
    FSkippedEarlyData := FSkippedEarlyData + ALength;
    Result := True;
  end;
end;

procedure TTls13ServerEngine.HandleHandshakeMessage(const AMessage: string);
var
  MsgType: Int;
  Body: string;
begin
  MsgType := Byte(AMessage[0]);
  Body := Copy(AMessage, TLS_HANDSHAKE_HEADER_SIZE, Length(AMessage) - TLS_HANDSHAKE_HEADER_SIZE);
  case FState of
    ssWaitClientHello:
      if MsgType = TLS_HS_CLIENT_HELLO then
        Self.HandleClientHello(AMessage)
      else
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'handshake message ' + IntToStr(MsgType) + ' where ClientHello was due');
    ssWaitClientHello2:
      if MsgType = TLS_HS_CLIENT_HELLO then
        Self.HandleClientHello2(AMessage)
      else
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'handshake message ' + IntToStr(MsgType) + ' where the second ClientHello was due');
    ssWaitClientFinished:
      if MsgType = TLS_HS_FINISHED then
        Self.HandleClientFinished(AMessage, Body)
      else
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'handshake message ' + IntToStr(MsgType) + ' where Finished was due');
  else
    TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'an unexpected handshake message');
  end;
end;

procedure TTls13ServerEngine.ChooseSuite(ACh: TTls13ClientHello);
const
  ServerOrder: array[0..2] of Int = (TLS_AES_128_GCM_SHA256, TLS_AES_256_GCM_SHA384,
    TLS_CHACHA20_POLY1305_SHA256);
var
  I: Int;
  Suite: TTls13CipherSuite;
begin
  if FOptions.PreferServerCiphers then
  begin
    for I := 0 to 2 do
      if ACh.OffersSuite(ServerOrder[I]) then
      begin
        TlsCipherSuiteFromCode(ServerOrder[I], FSuite);
        Exit;
      end;
  end
  else
  begin
    for I := 0 to ACh.CipherSuites.Count - 1 do
      if TlsCipherSuiteFromCode(ACh.CipherSuites[I], Suite) then
      begin
        FSuite := Suite;
        Exit;
      end;
  end;
  TlsFail(TLS_ALERT_HANDSHAKE_FAILURE, 'ClientHello: no cipher suite in common');
end;

procedure TTls13ServerEngine.ValidateClientHello(ACh: TTls13ClientHello);
var
  I, J: Int;
  Share: string;
begin
  { the rows of the design's validation table, in order }
  if (ACh.LegacyVersion < TLS_VERSION_12) or not ACh.HasSupportedVersions or
    not ACh.OffersVersion(TLS_VERSION_13) then
    TlsFail(TLS_ALERT_PROTOCOL_VERSION, 'ClientHello: TLS 1.3 is not offered');
  if ACh.CompressionMethods <> Chr(0) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'ClientHello: legacy_compression_methods is not exactly null');
  if ACh.HasPreSharedKey and not ACh.PskIsLast then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ClientHello: pre_shared_key is not the last extension');
  if ACh.HasSupportedGroups <> ACh.HasKeyShare then
    TlsFail(TLS_ALERT_MISSING_EXTENSION,
      'ClientHello: supported_groups and key_share must come together');
  if not ACh.HasSupportedGroups then
    TlsFail(TLS_ALERT_MISSING_EXTENSION, 'ClientHello: no supported_groups and key_share');
  if not ACh.HasSignatureAlgorithms then
    TlsFail(TLS_ALERT_MISSING_EXTENSION, 'ClientHello: no signature_algorithms');
  for I := 0 to ACh.KeyShareGroups.Count - 1 do
  begin
    if not ACh.OffersGroup(ACh.KeyShareGroups[I]) then
      TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ClientHello: a key share for group ' +
        IntToHex(ACh.KeyShareGroups[I], 4) + ', which supported_groups does not list');
    for J := 0 to I - 1 do
      if ACh.KeyShareGroups[J] = ACh.KeyShareGroups[I] then
        TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ClientHello: two key shares for one group');
  end;
  if ACh.FindKeyShare(TLS_GROUP_X25519, Share) and (Length(Share) <> X25519_KEY_SIZE) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ClientHello: an x25519 key share is 32 bytes');
  Self.ChooseSuite(ACh);
  if not ACh.OffersGroup(TLS_GROUP_X25519) then
    TlsFail(TLS_ALERT_HANDSHAKE_FAILURE, 'ClientHello: x25519 is not offered');
  if not FOptions.Credentials.SelectScheme(ACh.SignatureSchemes, FScheme) then
    TlsFail(TLS_ALERT_HANDSHAKE_FAILURE,
      'ClientHello: no offered signature scheme fits the server key');
  FAlpn := '';
  if (FOptions.Alpn.Count > 0) and ACh.HasAlpn then
  begin
    for I := 0 to FOptions.Alpn.Count - 1 do
      if ACh.OffersAlpn(FOptions.Alpn[I]) then
      begin
        FAlpn := FOptions.Alpn[I];
        Break;
      end;
    if FAlpn = '' then
      TlsFail(TLS_ALERT_NO_APPLICATION_PROTOCOL, 'ClientHello: no ALPN protocol in common');
  end;
end;

procedure TTls13ServerEngine.HandleClientHello(const AMessage: string);
var
  Ch: TTls13ClientHello;
  Share: string;
begin
  Ch := ParseClientHello(AMessage);
  Self.ValidateClientHello(Ch);
  FServerName := Ch.ServerName;
  FSessionId := Ch.SessionId;
  FCompat := Ch.SessionId <> '';
  FEarlyDataOffered := Ch.OffersEarlyData;
  { nothing may follow the ClientHello in its record: the next record
    comes after our reply }
  FReadKeyChanged := True;
  if not Ch.FindKeyShare(TLS_GROUP_X25519, Share) then
  begin
    Self.SendHelloRetryRequest(AMessage);
    Exit;
  end;
  Self.StartTranscript();
  FTranscript.Update(AMessage);
  Self.SendFlight(Share);
end;

procedure TTls13ServerEngine.SendHelloRetryRequest(const AMessage: string);
var
  MessageHash, Hrr: string;
begin
  { the transcript restarts with message_hash(Hash(ClientHello1)) (4.4.1) }
  Self.StartTranscript();
  FTranscript.Update(AMessage);
  MessageHash := FTranscript.Finish();
  FTranscript.Update(TlsHandshakeMessage(TLS_HS_MESSAGE_HASH, MessageHash));
  Hrr := BuildHelloRetryRequest(FSessionId, TlsCipherSuiteCode(FSuite), TLS_GROUP_X25519);
  FTranscript.Update(Hrr);
  Self.QueueRecord(TlsPlaintextRecords(TLS_CT_HANDSHAKE, Hrr));
  { compatibility mode: the change_cipher_spec follows our first
    handshake message (D.4) }
  Self.QueueChangeCipherSpec();
  FHrrSent := True;
  FState := ssWaitClientHello2;
end;

procedure TTls13ServerEngine.HandleClientHello2(const AMessage: string);
var
  Ch: TTls13ClientHello;
  Share: string;
  Scheme: Int;
  Alpn: string;
  Suite: TTls13CipherSuite;
begin
  Ch := ParseClientHello(AMessage);
  Suite := FSuite;
  Scheme := FScheme;
  Alpn := FAlpn;
  Self.ValidateClientHello(Ch);
  { 4.1.2: the second ClientHello repeats the first but for the key share;
    the choices made for the HelloRetryRequest stand }
  if not Ch.OffersSuite(TlsCipherSuiteCode(Suite)) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'second ClientHello: the suite of the HelloRetryRequest is not offered');
  FSuite := Suite;
  FScheme := Scheme;
  if FAlpn <> Alpn then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'second ClientHello: the ALPN offer changed');
  if Ch.SessionId <> FSessionId then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'second ClientHello: legacy_session_id changed');
  if (Ch.KeyShareGroups.Count <> 1) or not Ch.FindKeyShare(TLS_GROUP_X25519, Share) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER,
      'second ClientHello: exactly one key share, for x25519, is required');
  if Ch.OffersEarlyData then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'second ClientHello: early_data after a HelloRetryRequest');
  if Ch.HasCookie then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'second ClientHello: a cookie this server never sent');
  FServerName := Ch.ServerName;
  FReadKeyChanged := True;
  FTranscript.Update(AMessage);
  Self.SendFlight(Share);
end;

function TTls13ServerEngine.ServerRandom: string;
var
  Tail: string;
begin
  if FOptions.TestServerRandom <> '' then
    Exit(FOptions.TestServerRandom);
  { never a downgrade sentinel (4.1.3): this server does not negotiate
    below TLS 1.3, so a random that looks like one is drawn again }
  repeat
    Result := RandomBytes(32);
    Tail := Copy(Result, 24, 8);
  until (Tail <> TlsDowngradeSentinel(True)) and (Tail <> TlsDowngradeSentinel(False));
end;

procedure TTls13ServerEngine.SendFlight(const AClientShare: string);
var
  Shared, Sh, EmptyHash, Early, Derived, HsSecret, Th, ClientHs, ServerHs, MasterSecret: string;
  Flight, Msg, FinishedKey, Content, Signature, ServerAp: string;
begin
  if FOptions.TestX25519PrivateKey <> '' then
    FKeyPair := TX25519KeyPair.CreateFromPrivateKey(FOptions.TestX25519PrivateKey)
  else
    FKeyPair := TX25519KeyPair.Create();
  if not FKeyPair.SharedSecret(AClientShare, Shared) then
    TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'ClientHello: the x25519 shared secret is zero');

  Sh := BuildServerHello(Self.ServerRandom(), FSessionId, TlsCipherSuiteCode(FSuite),
    FKeyPair.PublicKey);
  FKeyPair.Free();
  FKeyPair := nil;
  FTranscript.Update(Sh);
  Self.QueueRecord(TlsPlaintextRecords(TLS_CT_HANDSHAKE, Sh));
  { after a HelloRetryRequest the change_cipher_spec has gone already }
  Self.QueueChangeCipherSpec();

  { the key schedule of 7.1, with no PSK }
  EmptyHash := FHash.Create().Finish();
  Early := HkdfExtract(FHash, '', TlsZeroBytes(FHashLen));
  Derived := Tls13DeriveSecret(FHash, Early, 'derived', EmptyHash);
  HsSecret := HkdfExtract(FHash, Derived, Shared);
  WipeString(Shared);
  WipeString(Early);
  WipeString(Derived);
  Th := Self.TranscriptHash();
  ClientHs := Tls13DeriveSecret(FHash, HsSecret, 'c hs traffic', Th);
  ServerHs := Tls13DeriveSecret(FHash, HsSecret, 's hs traffic', Th);
  Derived := Tls13DeriveSecret(FHash, HsSecret, 'derived', EmptyHash);
  MasterSecret := HkdfExtract(FHash, Derived, TlsZeroBytes(FHashLen));
  WipeString(Derived);
  WipeString(HsSecret);
  FWriteProt := TTls13RecordProtection.Create(FSuite, ServerHs);
  FReadProt := TTls13RecordProtection.Create(FSuite, ClientHs);

  { EncryptedExtensions, Certificate, CertificateVerify, Finished }
  if FOptions.TestEncryptedExtensions <> '' then
    Msg := TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, FOptions.TestEncryptedExtensions)
  else
    Msg := BuildEncryptedExtensions(FAlpn);
  FTranscript.Update(Msg);
  Flight := Msg;
  Msg := BuildCertificate(FOptions.Credentials.ChainDer);
  FTranscript.Update(Msg);
  Flight := Flight + Msg;
  Content := Tls13CertificateVerifyContent(True, Self.TranscriptHash());
  Signature := FOptions.Credentials.Sign(FScheme, Content, FOptions.TestSignatureSalt);
  Msg := BuildCertificateVerify(FScheme, Signature);
  FTranscript.Update(Msg);
  Flight := Flight + Msg;
  FinishedKey := Tls13HkdfExpandLabel(FHash, ServerHs, 'finished', '', FHashLen);
  Msg := BuildFinished(Hmac(FHash, FinishedKey, Self.TranscriptHash()));
  WipeString(FinishedKey);
  FTranscript.Update(Msg);
  Flight := Flight + Msg;
  Self.QueueProtected(TLS_CT_HANDSHAKE, Flight);

  { application secrets over CH..server Finished; the client's Finished
    covers the same transcript }
  Th := Self.TranscriptHash();
  FClientApSecret := Tls13DeriveSecret(FHash, MasterSecret, 'c ap traffic', Th);
  ServerAp := Tls13DeriveSecret(FHash, MasterSecret, 's ap traffic', Th);
  FinishedKey := Tls13HkdfExpandLabel(FHash, ClientHs, 'finished', '', FHashLen);
  FExpectedClientFinished := Hmac(FHash, FinishedKey, Th);
  WipeString(FinishedKey);
  FWriteProt.Free();
  FWriteProt := TTls13RecordProtection.Create(FSuite, ServerAp);
  WipeString(ServerAp);
  WipeString(ClientHs);
  WipeString(ServerHs);
  WipeString(MasterSecret);
  FTranscript.Free();
  FTranscript := nil;
  FReadKeyChanged := True;
  FState := ssWaitClientFinished;
end;

procedure TTls13ServerEngine.HandleClientFinished(const AMessage, ABody: string);
begin
  if Length(ABody) <> FHashLen then
    TlsFail(TLS_ALERT_DECODE_ERROR, 'Finished: verify_data is not ' + IntToStr(FHashLen) + ' bytes');
  if not ConstantTimeEqual(FExpectedClientFinished, ABody) then
    TlsFail(TLS_ALERT_DECRYPT_ERROR, 'Finished: the client''s verify_data is wrong');
  WipeString(FExpectedClientFinished);
  FReadProt.Free();
  FReadProt := TTls13RecordProtection.Create(FSuite, FClientApSecret);
  WipeString(FClientApSecret);
  FReadKeyChanged := True;
  FState := ssConnected;
  FHandshakeDone := True;
end;

end.
