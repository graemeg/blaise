{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Tls13.Handshake - the TLS 1.3 handshake messages a client sends
  and receives (RFC 8446 section 4), as byte strings: the bounds-checked
  reader every parser goes through, the builders of the client's messages
  and the parsers of the server's.  The state machine that orders them is
  Security.Tls13.Client; nothing here keeps connection state.

  Reading.  TTlsReader walks a byte string with a cursor.  Every read checks
  the bytes are there, every length-prefixed vector is read whole, and
  ExpectEnd refuses trailing bytes; any failure raises ETlsAlert with
  decode_error, so a malformed message can never be half-accepted.

  Writing.  A handshake message is its type, a 24-bit length and the body
  (4); vectors carry a 1, 2 or 3-byte big-endian length (3).

  The offer.  TTls13Offer records what the client's ClientHello offered:
  the session id, the cipher suites, the extensions sent, the signature
  schemes, the groups and key shares, the ALPN protocols.  The client
  checks the server's choices against it (a cipher suite or extension the
  client did not offer is refused).  BuildClientHello makes the ClientHello
  of an offer; ParseClientHelloOffer recovers the offer from a ClientHello
  given as bytes, which is how a test replays a recorded trace such as RFC
  8448's, whose ClientHello carries extensions this client never sends.

  Server messages.  ParseServerHello, ParseEncryptedExtensions,
  ParseCertificateRequest, ParseCertificateMessage and the small parsers
  check the wire structure only; the protocol rules that need the offer or
  the connection state are applied by the client. }

unit Security.Tls13.Handshake;

interface

uses
  SysUtils, Generics.Collections, Security.Tls13.Record;

const
  { HandshakeType (RFC 8446 4) }
  TLS_HS_CLIENT_HELLO = 1;
  TLS_HS_SERVER_HELLO = 2;
  TLS_HS_NEW_SESSION_TICKET = 4;
  TLS_HS_END_OF_EARLY_DATA = 5;
  TLS_HS_ENCRYPTED_EXTENSIONS = 8;
  TLS_HS_CERTIFICATE = 11;
  TLS_HS_CERTIFICATE_REQUEST = 13;
  TLS_HS_CERTIFICATE_VERIFY = 15;
  TLS_HS_FINISHED = 20;
  TLS_HS_KEY_UPDATE = 24;
  TLS_HS_MESSAGE_HASH = 254;

  TLS_HANDSHAKE_HEADER_SIZE = 4;

  { ExtensionType (RFC 8446 4.2, RFC 8449 for record_size_limit) }
  TLS_EXT_SERVER_NAME = 0;
  TLS_EXT_MAX_FRAGMENT_LENGTH = 1;
  TLS_EXT_STATUS_REQUEST = 5;
  TLS_EXT_SUPPORTED_GROUPS = 10;
  TLS_EXT_SIGNATURE_ALGORITHMS = 13;
  TLS_EXT_USE_SRTP = 14;
  TLS_EXT_HEARTBEAT = 15;
  TLS_EXT_ALPN = 16;
  TLS_EXT_SIGNED_CERTIFICATE_TIMESTAMP = 18;
  TLS_EXT_CLIENT_CERTIFICATE_TYPE = 19;
  TLS_EXT_SERVER_CERTIFICATE_TYPE = 20;
  TLS_EXT_PADDING = 21;
  TLS_EXT_RECORD_SIZE_LIMIT = 28;
  TLS_EXT_PRE_SHARED_KEY = 41;
  TLS_EXT_EARLY_DATA = 42;
  TLS_EXT_SUPPORTED_VERSIONS = 43;
  TLS_EXT_COOKIE = 44;
  TLS_EXT_PSK_KEY_EXCHANGE_MODES = 45;
  TLS_EXT_CERTIFICATE_AUTHORITIES = 47;
  TLS_EXT_OID_FILTERS = 48;
  TLS_EXT_POST_HANDSHAKE_AUTH = 49;
  TLS_EXT_SIGNATURE_ALGORITHMS_CERT = 50;
  TLS_EXT_KEY_SHARE = 51;

  { ProtocolVersion }
  TLS_VERSION_12 = $0303;
  TLS_VERSION_13 = $0304;

  { NamedGroup (4.2.7) }
  TLS_GROUP_SECP256R1 = $0017;
  TLS_GROUP_SECP384R1 = $0018;
  TLS_GROUP_X25519 = $001D;

  { SignatureScheme (4.2.3) }
  TLS_SIG_RSA_PKCS1_SHA256 = $0401;
  TLS_SIG_RSA_PKCS1_SHA384 = $0501;
  TLS_SIG_RSA_PKCS1_SHA512 = $0601;
  TLS_SIG_ECDSA_SECP256R1_SHA256 = $0403;
  TLS_SIG_ECDSA_SECP384R1_SHA384 = $0503;
  TLS_SIG_RSA_PSS_RSAE_SHA256 = $0804;
  TLS_SIG_RSA_PSS_RSAE_SHA384 = $0805;
  TLS_SIG_RSA_PSS_RSAE_SHA512 = $0806;
  TLS_SIG_ED25519 = $0807;
  TLS_SIG_RSA_PSS_PSS_SHA256 = $0809;

  { KeyUpdateRequest (4.6.3) }
  TLS_KEY_UPDATE_NOT_REQUESTED = 0;
  TLS_KEY_UPDATE_REQUESTED = 1;

  { The largest handshake message accepted: a certificate chain is the only
    big one, and 256 KiB is far beyond any real chain. }
  TLS_MAX_HANDSHAKE_MESSAGE = 262144;

type
  { A bounds-checked cursor over a byte string.  Every failure raises
    ETlsAlert(decode_error) naming AWhat. }
  TTlsReader = class
  private
    FData: string;
    FPos: Int;
    FWhat: string;
    procedure Need(ACount: Int);
  public
    constructor Create(const AData, AWhat: string);
    function Remaining: Int;
    function AtEnd: Boolean;
    function U8: Int;
    function U16: Int;
    function U24: Int;
    function U32: Int64;
    function Bytes(ACount: Int): string;
    { opaque vectors with a 1, 2 or 3-byte length }
    function Vector8: string;
    function Vector16: string;
    function Vector24: string;
    { Raises decode_error when bytes are left over. }
    procedure ExpectEnd;
    property What: string read FWhat;
  end;

  TTlsExtension = record
    ExtType: Int;
    Data: string;
  end;

  { What a ClientHello offered. }
  TTls13Offer = class
  public
    Random: string;
    SessionId: string;
    CipherSuites: TList<Int>;
    { the extension types sent, in order }
    ExtensionTypes: TList<Int>;
    SignatureSchemes: TList<Int>;
    { supported_groups, and the groups of the key shares sent }
    Groups: TList<Int>;
    KeyShareGroups: TList<Int>;
    { the x25519 key share's public key, '' when none was sent }
    X25519KeyShare: string;
    Alpn: TList<string>;
    { the SNI host name, '' when none was sent }
    HostName: string;
    constructor Create;
    function OffersSuite(ACode: Int): Boolean;
    function SentExtension(AType: Int): Boolean;
    function OffersScheme(AScheme: Int): Boolean;
    function OffersGroup(AGroup: Int): Boolean;
    function SentKeyShare(AGroup: Int): Boolean;
    function OffersAlpn(const AProtocol: string): Boolean;
  end;

  { A ServerHello or HelloRetryRequest, as received. }
  TTls13ServerHello = class
  public
    LegacyVersion: Int;
    Random: string;
    SessionIdEcho: string;
    CipherSuite: Int;
    CompressionMethod: Int;
    { the Random is the HelloRetryRequest value (4.1.3) }
    IsHelloRetryRequest: Boolean;
    { the message had an extensions block at all (a TLS 1.2 one may not) }
    HasExtensions: Boolean;
    Extensions: TList<TTlsExtension>;
    constructor Create;
    function Find(AType: Int; out AData: string): Boolean;
  end;

  { A Certificate message (4.4.2): the request context and each entry's
    certificate (DER) and extensions block. }
  TTls13CertificateMessage = class
  public
    RequestContext: string;
    Certificates: TList<string>;
    EntryExtensions: TList<TList<TTlsExtension>>;
    constructor Create;
  end;

  { A CertificateRequest (4.3.2). }
  TTls13CertificateRequest = class
  public
    RequestContext: string;
    Extensions: TList<TTlsExtension>;
    SignatureSchemes: TList<Int>;
    constructor Create;
  end;

  { A ClientHello as a server receives it (4.1.2), framing checked by
    ParseClientHello; the server applies the policy rules.  The Has...
    flags say whether an extension was sent at all. }
  TTls13ClientHello = class
  public
    LegacyVersion: Int;
    Random: string;
    SessionId: string;
    CipherSuites: TList<Int>;
    CompressionMethods: string;
    { every extension in order, data unparsed }
    Extensions: TList<TTlsExtension>;
    HasSupportedVersions: Boolean;
    SupportedVersions: TList<Int>;
    HasSupportedGroups: Boolean;
    Groups: TList<Int>;
    HasKeyShare: Boolean;
    { the key shares in order: group and key_exchange bytes }
    KeyShareGroups: TList<Int>;
    KeyShares: TList<string>;
    HasSignatureAlgorithms: Boolean;
    SignatureSchemes: TList<Int>;
    HasAlpn: Boolean;
    Alpn: TList<string>;
    { the SNI host name, '' when none was sent }
    ServerName: string;
    OffersEarlyData: Boolean;
    HasCookie: Boolean;
    HasPreSharedKey: Boolean;
    { pre_shared_key, when sent, is the last extension (4.2.11) }
    PskIsLast: Boolean;
    constructor Create;
    function OffersSuite(ACode: Int): Boolean;
    function OffersVersion(AVersion: Int): Boolean;
    function OffersGroup(AGroup: Int): Boolean;
    function OffersScheme(AScheme: Int): Boolean;
    function OffersAlpn(const AProtocol: string): Boolean;
    { The key share for AGroup: True with its bytes when one was sent. }
    function FindKeyShare(AGroup: Int; out AData: string): Boolean;
  end;

{ Byte-string writers: big-endian integers and length-prefixed vectors.
  The vector writers raise ETlsAlert(internal_error) when the content does
  not fit the length prefix. }
function TlsU8(AValue: Int): string;
function TlsU16(AValue: Int): string;
function TlsU24(AValue: Int): string;
function TlsVector8(const AData: string): string;
function TlsVector16(const AData: string): string;
function TlsVector24(const AData: string): string;
function TlsExtensionBytes(AType: Int; const AData: string): string;

{ A handshake message: type, 24-bit length, body. }
function TlsHandshakeMessage(AType: Int; const ABody: string): string;

{ The HelloRetryRequest Random: SHA-256 of "HelloRetryRequest" (4.1.3). }
function TlsHelloRetryRandom: string;
{ The last 8 bytes a TLS 1.3 server puts in its Random when it negotiates
  TLS 1.2 (ATls12 True) or TLS 1.1 and below (4.1.3). }
function TlsDowngradeSentinel(ATls12: Boolean): string;

{ The extensions block at R (a 2-byte length and the extensions), each
  extension's data unparsed.  A repeated extension type is decode_error
  (4.2). }
function ReadTlsExtensions(R: TTlsReader): TList<TTlsExtension>;

{ The design's offer for this client: random and session id given (the
  session id may be empty for a test), the three suites with
  ChaCha20-Poly1305 first, x25519 only, the signature schemes listed in
  TlsClientSignatureSchemes, SNI unless AHostName is empty or an IP
  literal, ALPN when AAlpn has entries.  AX25519Public is the key share. }
function NewTls13Offer(const ARandom, ASessionId, AHostName, AX25519Public: string;
  AAlpn: TList<string>): TTls13Offer;

{ ed25519, rsa_pss_rsae_sha256/384/512, ecdsa_secp256r1_sha256,
  rsa_pkcs1_sha256/384: the design's signature_algorithms, in order. }
function TlsClientSignatureSchemes: TList<Int>;

{ The ClientHello message of AOffer, with ACookie (empty: none) echoed in
  a cookie extension.  Fills AOffer.ExtensionTypes with what it sent. }
function BuildClientHello(AOffer: TTls13Offer; const ACookie: string): string;

{ The offer a ClientHello message makes, read back from its bytes. }
function ParseClientHelloOffer(const AMessage: string): TTls13Offer;

{ AClientHello (a whole message) with a cookie extension carrying ACookie
  appended to its extensions: the second ClientHello after a cookie-only
  HelloRetryRequest (4.1.2), which is otherwise the first unchanged. }
function ClientHelloWithCookie(const AClientHello, ACookie: string): string;

{ The body of a ServerHello (or HelloRetryRequest). }
function ParseServerHello(const ABody: string): TTls13ServerHello;
function ParseEncryptedExtensions(const ABody: string): TList<TTlsExtension>;
function ParseCertificateRequest(const ABody: string): TTls13CertificateRequest;
function ParseCertificateMessage(const ABody: string): TTls13CertificateMessage;
{ CertificateVerify: the scheme and the signature. }
procedure ParseCertificateVerify(const ABody: string; out AScheme: Int; out ASignature: string);
{ NewSessionTicket, checked for framing only (4.6.1). }
procedure ParseNewSessionTicket(const ABody: string);
{ KeyUpdate: 0 or 1; another value is illegal_parameter (4.6.3). }
function ParseKeyUpdate(const ABody: string): Int;

{ The list of SignatureScheme values in a signature_algorithms extension's
  data. }
function ParseSignatureSchemeList(const AData: string): TList<Int>;

{ The single protocol of a server's ALPN extension data (RFC 7301 3.1). }
function ParseServerAlpn(const AData: string): string;

{ The client's empty Certificate (4.4.2) answering a CertificateRequest
  with AContext. }
function BuildEmptyCertificate(const AContext: string): string;
function BuildFinished(const AVerifyData: string): string;
function BuildKeyUpdate(ARequest: Int): string;

{ Whether AHost is an IPv4 or IPv6 literal (SNI never carries one, RFC
  6066 3). }
function TlsIsIpLiteral(const AHost: string): Boolean;

const
  { The largest ClientHello a server accepts: real ones, post-quantum key
    shares included, are under 2 KiB. }
  TLS_MAX_CLIENT_HELLO = 65536;

{ The ClientHello message AMessage (header and body) for a server: raises
  ETlsAlert(decode_error) for truncated or over-long fields, trailing
  bytes, a repeated extension, a malformed extension this server reads
  (supported_versions, supported_groups, key_share, signature_algorithms,
  ALPN, server_name, early_data, pre_shared_key's position aside) or a
  message over TLS_MAX_CLIENT_HELLO bytes. }
function ParseClientHello(const AMessage: string): TTls13ClientHello;

{ ServerHello (4.1.3): legacy_version 0x0303, ARandom, the echoed session
  id, the suite, compression 0, then a key_share with the x25519
  AX25519Public and supported_versions 0x0304 (the order of RFC 8448). }
function BuildServerHello(const ARandom, ASessionIdEcho: string; ASuiteCode: Int;
  const AX25519Public: string): string;
{ HelloRetryRequest (4.1.4): a ServerHello with the special random, the
  suite, then a key_share naming AGroup and supported_versions 0x0304. }
function BuildHelloRetryRequest(const ASessionIdEcho: string; ASuiteCode, AGroup: Int): string;
{ EncryptedExtensions (4.3.1) with ALPN (RFC 7301 3.1) when AAlpn is not
  empty, else with no extensions. }
function BuildEncryptedExtensions(const AAlpn: string): string;
{ Certificate (4.4.2): an empty request context and the DER certificates
  of AChainDer, leaf first, each with an empty extensions block. }
function BuildCertificate(AChainDer: TList<string>): string;
{ CertificateVerify (4.4.3): the scheme and the signature. }
function BuildCertificateVerify(AScheme: Int; const ASignature: string): string;

implementation

procedure DecodeError(const AWhat, AText: string);
begin
  raise ETlsAlert.CreateAlert(TLS_ALERT_DECODE_ERROR, AWhat + ': ' + AText);
end;

{ TTlsReader }

constructor TTlsReader.Create(const AData, AWhat: string);
begin
  inherited Create();
  FData := AData;
  FPos := 0;
  FWhat := AWhat;
end;

procedure TTlsReader.Need(ACount: Int);
begin
  if (ACount < 0) or (Length(FData) - FPos < ACount) then
    DecodeError(FWhat, 'truncated');
end;

function TTlsReader.Remaining: Int;
begin
  Result := Length(FData) - FPos;
end;

function TTlsReader.AtEnd: Boolean;
begin
  Result := FPos >= Length(FData);
end;

function TTlsReader.U8: Int;
begin
  Self.Need(1);
  Result := Byte(FData[FPos]);
  FPos := FPos + 1;
end;

function TTlsReader.U16: Int;
begin
  Self.Need(2);
  Result := (Byte(FData[FPos]) shl 8) or Byte(FData[FPos + 1]);
  FPos := FPos + 2;
end;

function TTlsReader.U24: Int;
begin
  Self.Need(3);
  Result := (Byte(FData[FPos]) shl 16) or (Byte(FData[FPos + 1]) shl 8) or Byte(FData[FPos + 2]);
  FPos := FPos + 3;
end;

function TTlsReader.U32: Int64;
begin
  Self.Need(4);
  Result := (Int64(Byte(FData[FPos])) shl 24) or (Int64(Byte(FData[FPos + 1])) shl 16) or
    (Int64(Byte(FData[FPos + 2])) shl 8) or Int64(Byte(FData[FPos + 3]));
  FPos := FPos + 4;
end;

function TTlsReader.Bytes(ACount: Int): string;
begin
  Self.Need(ACount);
  Result := Copy(FData, FPos, ACount);
  FPos := FPos + ACount;
end;

function TTlsReader.Vector8: string;
begin
  Result := Self.Bytes(Self.U8());
end;

function TTlsReader.Vector16: string;
begin
  Result := Self.Bytes(Self.U16());
end;

function TTlsReader.Vector24: string;
begin
  Result := Self.Bytes(Self.U24());
end;

procedure TTlsReader.ExpectEnd;
begin
  if FPos <> Length(FData) then
    DecodeError(FWhat, IntToStr(Length(FData) - FPos) + ' trailing bytes');
end;

{ TTls13Offer }

constructor TTls13Offer.Create;
begin
  inherited Create();
  CipherSuites := TList<Int>.Create();
  ExtensionTypes := TList<Int>.Create();
  SignatureSchemes := TList<Int>.Create();
  Groups := TList<Int>.Create();
  KeyShareGroups := TList<Int>.Create();
  Alpn := TList<string>.Create();
end;

function TTls13Offer.OffersSuite(ACode: Int): Boolean;
begin
  Result := CipherSuites.IndexOf(ACode) >= 0;
end;

function TTls13Offer.SentExtension(AType: Int): Boolean;
begin
  Result := ExtensionTypes.IndexOf(AType) >= 0;
end;

function TTls13Offer.OffersScheme(AScheme: Int): Boolean;
begin
  Result := SignatureSchemes.IndexOf(AScheme) >= 0;
end;

function TTls13Offer.OffersGroup(AGroup: Int): Boolean;
begin
  Result := Groups.IndexOf(AGroup) >= 0;
end;

function TTls13Offer.SentKeyShare(AGroup: Int): Boolean;
begin
  Result := KeyShareGroups.IndexOf(AGroup) >= 0;
end;

function TTls13Offer.OffersAlpn(const AProtocol: string): Boolean;
begin
  Result := Alpn.IndexOf(AProtocol) >= 0;
end;

{ TTls13ServerHello }

constructor TTls13ServerHello.Create;
begin
  inherited Create();
  Extensions := TList<TTlsExtension>.Create();
end;

function TTls13ServerHello.Find(AType: Int; out AData: string): Boolean;
var
  I: Int;
begin
  AData := '';
  for I := 0 to Extensions.Count - 1 do
    if Extensions[I].ExtType = AType then
    begin
      AData := Extensions[I].Data;
      Exit(True);
    end;
  Result := False;
end;

constructor TTls13CertificateMessage.Create;
begin
  inherited Create();
  Certificates := TList<string>.Create();
  EntryExtensions := TList<TList<TTlsExtension>>.Create();
end;

constructor TTls13CertificateRequest.Create;
begin
  inherited Create();
  Extensions := TList<TTlsExtension>.Create();
  SignatureSchemes := TList<Int>.Create();
end;

{ writers }

function TlsU8(AValue: Int): string;
begin
  Result := Chr(AValue and $FF);
end;

function TlsU16(AValue: Int): string;
begin
  Result := Chr((AValue shr 8) and $FF) + Chr(AValue and $FF);
end;

function TlsU24(AValue: Int): string;
begin
  Result := Chr((AValue shr 16) and $FF) + Chr((AValue shr 8) and $FF) + Chr(AValue and $FF);
end;

procedure CheckFits(const AData: string; AMax: Int);
begin
  if Length(AData) > AMax then
    raise ETlsAlert.CreateAlert(TLS_ALERT_INTERNAL_ERROR,
      'a vector of ' + IntToStr(Length(AData)) + ' bytes does not fit its length prefix');
end;

function TlsVector8(const AData: string): string;
begin
  CheckFits(AData, $FF);
  Result := TlsU8(Length(AData)) + AData;
end;

function TlsVector16(const AData: string): string;
begin
  CheckFits(AData, $FFFF);
  Result := TlsU16(Length(AData)) + AData;
end;

function TlsVector24(const AData: string): string;
begin
  CheckFits(AData, $FFFFFF);
  Result := TlsU24(Length(AData)) + AData;
end;

function TlsExtensionBytes(AType: Int; const AData: string): string;
begin
  Result := TlsU16(AType) + TlsVector16(AData);
end;

function TlsHandshakeMessage(AType: Int; const ABody: string): string;
begin
  CheckFits(ABody, $FFFFFF);
  Result := TlsU8(AType) + TlsU24(Length(ABody)) + ABody;
end;

function HexBytes(const AHex: string): string;
var
  I, Hi, Lo: Int;

  function Nibble(C: Int): Int;
  begin
    if (C >= Ord('0')) and (C <= Ord('9')) then
      Result := C - Ord('0')
    else
      Result := C - Ord('a') + 10;
  end;

begin
  SetLength(Result, Length(AHex) div 2);
  for I := 0 to Length(AHex) div 2 - 1 do
  begin
    Hi := Nibble(Byte(AHex[2 * I]));
    Lo := Nibble(Byte(AHex[2 * I + 1]));
    Result[I] := Chr((Hi shl 4) or Lo);
  end;
end;

function TlsHelloRetryRandom: string;
begin
  Result := HexBytes('cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c');
end;

function TlsDowngradeSentinel(ATls12: Boolean): string;
begin
  if ATls12 then
    Result := HexBytes('444f574e47524401')
  else
    Result := HexBytes('444f574e47524400');
end;

function ReadTlsExtensions(R: TTlsReader): TList<TTlsExtension>;
var
  Block: TTlsReader;
  E: TTlsExtension;
  I: Int;
begin
  Result := TList<TTlsExtension>.Create();
  Block := TTlsReader.Create(R.Vector16(), R.What + ' extensions');
  while not Block.AtEnd() do
  begin
    E.ExtType := Block.U16();
    E.Data := Block.Vector16();
    for I := 0 to Result.Count - 1 do
      if Result[I].ExtType = E.ExtType then
        DecodeError(R.What, 'extension ' + IntToStr(E.ExtType) + ' appears twice');
    Result.Add(E);
  end;
end;

function TlsClientSignatureSchemes: TList<Int>;
begin
  Result := TList<Int>.Create();
  Result.Add(TLS_SIG_ED25519);
  Result.Add(TLS_SIG_RSA_PSS_RSAE_SHA256);
  Result.Add(TLS_SIG_RSA_PSS_RSAE_SHA384);
  Result.Add(TLS_SIG_RSA_PSS_RSAE_SHA512);
  Result.Add(TLS_SIG_ECDSA_SECP256R1_SHA256);
  Result.Add(TLS_SIG_RSA_PKCS1_SHA256);
  Result.Add(TLS_SIG_RSA_PKCS1_SHA384);
end;

function TlsIsIpLiteral(const AHost: string): Boolean;
var
  I, C, Dots: Int;
  AllDigits: Boolean;
begin
  if AHost = '' then
    Exit(False);
  { an IPv6 literal has a colon, which a host name never does }
  for I := 0 to Length(AHost) - 1 do
    if Byte(AHost[I]) = Ord(':') then
      Exit(True);
  Dots := 0;
  AllDigits := True;
  for I := 0 to Length(AHost) - 1 do
  begin
    C := Byte(AHost[I]);
    if C = Ord('.') then
      Dots := Dots + 1
    else if (C < Ord('0')) or (C > Ord('9')) then
      AllDigits := False;
  end;
  Result := AllDigits and (Dots = 3);
end;

function NewTls13Offer(const ARandom, ASessionId, AHostName, AX25519Public: string;
  AAlpn: TList<string>): TTls13Offer;
var
  I: Int;
begin
  Result := TTls13Offer.Create();
  Result.Random := ARandom;
  Result.SessionId := ASessionId;
  Result.CipherSuites.Add(TLS_CHACHA20_POLY1305_SHA256);
  Result.CipherSuites.Add(TLS_AES_256_GCM_SHA384);
  Result.CipherSuites.Add(TLS_AES_128_GCM_SHA256);
  Result.SignatureSchemes := TlsClientSignatureSchemes();
  Result.Groups.Add(TLS_GROUP_X25519);
  Result.KeyShareGroups.Add(TLS_GROUP_X25519);
  Result.X25519KeyShare := AX25519Public;
  if not TlsIsIpLiteral(AHostName) then
    Result.HostName := AHostName;
  if AAlpn <> nil then
    for I := 0 to AAlpn.Count - 1 do
      Result.Alpn.Add(AAlpn[I]);
end;

function BuildClientHello(AOffer: TTls13Offer; const ACookie: string): string;
var
  Exts, Body, Suites, List: string;
  I: Int;

  procedure AddExt(AType: Int; const AData: string);
  begin
    Exts := Exts + TlsExtensionBytes(AType, AData);
    AOffer.ExtensionTypes.Add(AType);
  end;

begin
  AOffer.ExtensionTypes.Clear();
  Exts := '';
  if AOffer.HostName <> '' then
    { ServerNameList with one host_name(0) entry (RFC 6066 3) }
    AddExt(TLS_EXT_SERVER_NAME, TlsVector16(TlsU8(0) + TlsVector16(AOffer.HostName)));
  AddExt(TLS_EXT_SUPPORTED_VERSIONS, TlsVector8(TlsU16(TLS_VERSION_13)));
  List := '';
  for I := 0 to AOffer.Groups.Count - 1 do
    List := List + TlsU16(AOffer.Groups[I]);
  AddExt(TLS_EXT_SUPPORTED_GROUPS, TlsVector16(List));
  AddExt(TLS_EXT_KEY_SHARE,
    TlsVector16(TlsU16(TLS_GROUP_X25519) + TlsVector16(AOffer.X25519KeyShare)));
  List := '';
  for I := 0 to AOffer.SignatureSchemes.Count - 1 do
    List := List + TlsU16(AOffer.SignatureSchemes[I]);
  AddExt(TLS_EXT_SIGNATURE_ALGORITHMS, TlsVector16(List));
  if AOffer.Alpn.Count > 0 then
  begin
    List := '';
    for I := 0 to AOffer.Alpn.Count - 1 do
    begin
      if (Length(AOffer.Alpn[I]) < 1) or (Length(AOffer.Alpn[I]) > 255) then
        raise ETlsAlert.CreateAlert(TLS_ALERT_INTERNAL_ERROR,
          'an ALPN protocol name must be 1 to 255 bytes');
      List := List + TlsVector8(AOffer.Alpn[I]);
    end;
    AddExt(TLS_EXT_ALPN, TlsVector16(List));
  end;
  if ACookie <> '' then
    AddExt(TLS_EXT_COOKIE, TlsVector16(ACookie));
  Suites := '';
  for I := 0 to AOffer.CipherSuites.Count - 1 do
    Suites := Suites + TlsU16(AOffer.CipherSuites[I]);
  { legacy_version, random, legacy_session_id, cipher_suites,
    legacy_compression_methods = [null], extensions }
  Body := TlsU16(TLS_VERSION_12) + AOffer.Random + TlsVector8(AOffer.SessionId) +
    TlsVector16(Suites) + TlsVector8(TlsU8(0)) + TlsVector16(Exts);
  Result := TlsHandshakeMessage(TLS_HS_CLIENT_HELLO, Body);
end;

function ParseClientHelloOffer(const AMessage: string): TTls13Offer;
var
  R, S, L: TTlsReader;
  Exts: TList<TTlsExtension>;
  I, Group, Kind: Int;
  Share: string;
begin
  R := TTlsReader.Create(AMessage, 'ClientHello');
  if R.U8() <> TLS_HS_CLIENT_HELLO then
    DecodeError('ClientHello', 'not a ClientHello');
  R := TTlsReader.Create(R.Vector24(), 'ClientHello');
  Result := TTls13Offer.Create();
  R.U16();
  Result.Random := R.Bytes(32);
  Result.SessionId := R.Vector8();
  S := TTlsReader.Create(R.Vector16(), 'ClientHello cipher_suites');
  while not S.AtEnd() do
    Result.CipherSuites.Add(S.U16());
  R.Vector8();
  Exts := ReadTlsExtensions(R);
  R.ExpectEnd();
  for I := 0 to Exts.Count - 1 do
  begin
    Result.ExtensionTypes.Add(Exts[I].ExtType);
    case Exts[I].ExtType of
      TLS_EXT_SERVER_NAME:
        begin
          L := TTlsReader.Create(Exts[I].Data, 'server_name');
          S := TTlsReader.Create(L.Vector16(), 'server_name');
          while not S.AtEnd() do
          begin
            Kind := S.U8();
            Share := S.Vector16();
            if Kind = 0 then
              Result.HostName := Share;
          end;
        end;
      TLS_EXT_SUPPORTED_GROUPS:
        begin
          L := TTlsReader.Create(Exts[I].Data, 'supported_groups');
          S := TTlsReader.Create(L.Vector16(), 'supported_groups');
          while not S.AtEnd() do
            Result.Groups.Add(S.U16());
        end;
      TLS_EXT_KEY_SHARE:
        begin
          L := TTlsReader.Create(Exts[I].Data, 'key_share');
          S := TTlsReader.Create(L.Vector16(), 'key_share');
          while not S.AtEnd() do
          begin
            Group := S.U16();
            Share := S.Vector16();
            Result.KeyShareGroups.Add(Group);
            if Group = TLS_GROUP_X25519 then
              Result.X25519KeyShare := Share;
          end;
        end;
      TLS_EXT_SIGNATURE_ALGORITHMS:
        Result.SignatureSchemes := ParseSignatureSchemeList(Exts[I].Data);
      TLS_EXT_ALPN:
        begin
          L := TTlsReader.Create(Exts[I].Data, 'ALPN');
          S := TTlsReader.Create(L.Vector16(), 'ALPN');
          while not S.AtEnd() do
            Result.Alpn.Add(S.Vector8());
        end;
    end;
  end;
end;

function ClientHelloWithCookie(const AClientHello, ACookie: string): string;
var
  R: TTlsReader;
  Head, Exts: string;
begin
  R := TTlsReader.Create(AClientHello, 'ClientHello');
  if R.U8() <> TLS_HS_CLIENT_HELLO then
    DecodeError('ClientHello', 'not a ClientHello');
  R := TTlsReader.Create(R.Vector24(), 'ClientHello');
  Head := R.Bytes(2 + 32);
  Head := Head + TlsVector8(R.Vector8());
  Head := Head + TlsVector16(R.Vector16());
  Head := Head + TlsVector8(R.Vector8());
  Exts := R.Vector16();
  R.ExpectEnd();
  Exts := Exts + TlsExtensionBytes(TLS_EXT_COOKIE, TlsVector16(ACookie));
  Result := TlsHandshakeMessage(TLS_HS_CLIENT_HELLO, Head + TlsVector16(Exts));
end;

function ParseServerHello(const ABody: string): TTls13ServerHello;
var
  R: TTlsReader;
begin
  R := TTlsReader.Create(ABody, 'ServerHello');
  Result := TTls13ServerHello.Create();
  Result.LegacyVersion := R.U16();
  Result.Random := R.Bytes(32);
  Result.IsHelloRetryRequest := Result.Random = TlsHelloRetryRandom();
  Result.SessionIdEcho := R.Vector8();
  if Length(Result.SessionIdEcho) > 32 then
    DecodeError('ServerHello', 'a legacy_session_id_echo over 32 bytes');
  Result.CipherSuite := R.U16();
  Result.CompressionMethod := R.U8();
  { a TLS 1.2 or older ServerHello may end here, without extensions }
  Result.HasExtensions := not R.AtEnd();
  if Result.HasExtensions then
    Result.Extensions := ReadTlsExtensions(R);
  R.ExpectEnd();
end;

function ParseEncryptedExtensions(const ABody: string): TList<TTlsExtension>;
var
  R: TTlsReader;
begin
  R := TTlsReader.Create(ABody, 'EncryptedExtensions');
  Result := ReadTlsExtensions(R);
  R.ExpectEnd();
end;

function ParseSignatureSchemeList(const AData: string): TList<Int>;
var
  L, S: TTlsReader;
begin
  Result := TList<Int>.Create();
  L := TTlsReader.Create(AData, 'signature_algorithms');
  S := TTlsReader.Create(L.Vector16(), 'signature_algorithms');
  L.ExpectEnd();
  if (S.Remaining() = 0) or (S.Remaining() mod 2 <> 0) then
    DecodeError('signature_algorithms', 'a malformed list');
  while not S.AtEnd() do
    Result.Add(S.U16());
end;

function ParseCertificateRequest(const ABody: string): TTls13CertificateRequest;
var
  R: TTlsReader;
  I: Int;
begin
  R := TTlsReader.Create(ABody, 'CertificateRequest');
  Result := TTls13CertificateRequest.Create();
  Result.RequestContext := R.Vector8();
  Result.Extensions := ReadTlsExtensions(R);
  R.ExpectEnd();
  for I := 0 to Result.Extensions.Count - 1 do
    if Result.Extensions[I].ExtType = TLS_EXT_SIGNATURE_ALGORITHMS then
      Result.SignatureSchemes := ParseSignatureSchemeList(Result.Extensions[I].Data);
end;

function ParseCertificateMessage(const ABody: string): TTls13CertificateMessage;
var
  R, L: TTlsReader;
  Der: string;
begin
  R := TTlsReader.Create(ABody, 'Certificate');
  Result := TTls13CertificateMessage.Create();
  Result.RequestContext := R.Vector8();
  L := TTlsReader.Create(R.Vector24(), 'Certificate certificate_list');
  R.ExpectEnd();
  while not L.AtEnd() do
  begin
    Der := L.Vector24();
    if Der = '' then
      DecodeError('Certificate', 'an empty cert_data');
    Result.Certificates.Add(Der);
    Result.EntryExtensions.Add(ReadTlsExtensions(L));
  end;
end;

procedure ParseCertificateVerify(const ABody: string; out AScheme: Int; out ASignature: string);
var
  R: TTlsReader;
begin
  R := TTlsReader.Create(ABody, 'CertificateVerify');
  AScheme := R.U16();
  ASignature := R.Vector16();
  R.ExpectEnd();
  if ASignature = '' then
    DecodeError('CertificateVerify', 'an empty signature');
end;

procedure ParseNewSessionTicket(const ABody: string);
var
  R: TTlsReader;
begin
  R := TTlsReader.Create(ABody, 'NewSessionTicket');
  R.U32();
  R.U32();
  R.Vector8();
  if R.Vector16() = '' then
    DecodeError('NewSessionTicket', 'an empty ticket');
  ReadTlsExtensions(R);
  R.ExpectEnd();
end;

function ParseKeyUpdate(const ABody: string): Int;
var
  R: TTlsReader;
begin
  R := TTlsReader.Create(ABody, 'KeyUpdate');
  Result := R.U8();
  R.ExpectEnd();
  if (Result <> TLS_KEY_UPDATE_NOT_REQUESTED) and (Result <> TLS_KEY_UPDATE_REQUESTED) then
    raise ETlsAlert.CreateAlert(TLS_ALERT_ILLEGAL_PARAMETER,
      'KeyUpdate: request_update ' + IntToStr(Result) + ' is neither 0 nor 1');
end;

function ParseServerAlpn(const AData: string): string;
var
  L, S: TTlsReader;
begin
  L := TTlsReader.Create(AData, 'ALPN');
  S := TTlsReader.Create(L.Vector16(), 'ALPN');
  L.ExpectEnd();
  Result := S.Vector8();
  S.ExpectEnd();
  if Result = '' then
    DecodeError('ALPN', 'an empty protocol name');
end;

function BuildEmptyCertificate(const AContext: string): string;
begin
  Result := TlsHandshakeMessage(TLS_HS_CERTIFICATE, TlsVector8(AContext) + TlsVector24(''));
end;

{ TTls13ClientHello }

constructor TTls13ClientHello.Create;
begin
  inherited Create();
  CipherSuites := TList<Int>.Create();
  Extensions := TList<TTlsExtension>.Create();
  SupportedVersions := TList<Int>.Create();
  Groups := TList<Int>.Create();
  KeyShareGroups := TList<Int>.Create();
  KeyShares := TList<string>.Create();
  SignatureSchemes := TList<Int>.Create();
  Alpn := TList<string>.Create();
end;

function TTls13ClientHello.OffersSuite(ACode: Int): Boolean;
begin
  Result := CipherSuites.IndexOf(ACode) >= 0;
end;

function TTls13ClientHello.OffersVersion(AVersion: Int): Boolean;
begin
  Result := SupportedVersions.IndexOf(AVersion) >= 0;
end;

function TTls13ClientHello.OffersGroup(AGroup: Int): Boolean;
begin
  Result := Groups.IndexOf(AGroup) >= 0;
end;

function TTls13ClientHello.OffersScheme(AScheme: Int): Boolean;
begin
  Result := SignatureSchemes.IndexOf(AScheme) >= 0;
end;

function TTls13ClientHello.OffersAlpn(const AProtocol: string): Boolean;
var
  I: Int;
begin
  Result := False;
  for I := 0 to Alpn.Count - 1 do
    if Alpn[I] = AProtocol then
      Exit(True);
end;

function TTls13ClientHello.FindKeyShare(AGroup: Int; out AData: string): Boolean;
var
  I: Int;
begin
  AData := '';
  Result := False;
  for I := 0 to KeyShareGroups.Count - 1 do
    if KeyShareGroups[I] = AGroup then
    begin
      AData := KeyShares[I];
      Exit(True);
    end;
end;

{ A list of 16-bit values in a vector with an AHeader-byte length: even,
  and not empty. }
procedure ReadU16List(const AData: string; AHeader: Int; const AWhat: string; AList: TList<Int>);
var
  L, S: TTlsReader;
begin
  L := TTlsReader.Create(AData, AWhat);
  if AHeader = 1 then
    S := TTlsReader.Create(L.Vector8(), AWhat)
  else
    S := TTlsReader.Create(L.Vector16(), AWhat);
  L.ExpectEnd();
  if (S.Remaining() = 0) or (S.Remaining() mod 2 <> 0) then
    DecodeError(AWhat, 'a malformed list');
  while not S.AtEnd() do
    AList.Add(S.U16());
end;

function ParseClientHello(const AMessage: string): TTls13ClientHello;
var
  R, S, L: TTlsReader;
  I, Kind: Int;
  Name: string;
  HasHostName: Boolean;
begin
  if Length(AMessage) > TLS_MAX_CLIENT_HELLO then
    DecodeError('ClientHello', 'larger than ' + IntToStr(TLS_MAX_CLIENT_HELLO) + ' bytes');
  R := TTlsReader.Create(AMessage, 'ClientHello');
  if R.U8() <> TLS_HS_CLIENT_HELLO then
    DecodeError('ClientHello', 'not a ClientHello');
  R := TTlsReader.Create(R.Vector24(), 'ClientHello');
  Result := TTls13ClientHello.Create();
  Result.LegacyVersion := R.U16();
  Result.Random := R.Bytes(32);
  Result.SessionId := R.Vector8();
  if Length(Result.SessionId) > 32 then
    DecodeError('ClientHello', 'a legacy_session_id over 32 bytes');
  S := TTlsReader.Create(R.Vector16(), 'ClientHello cipher_suites');
  if (S.Remaining() = 0) or (S.Remaining() mod 2 <> 0) then
    DecodeError('ClientHello', 'a malformed cipher_suites list');
  while not S.AtEnd() do
    Result.CipherSuites.Add(S.U16());
  Result.CompressionMethods := R.Vector8();
  if Result.CompressionMethods = '' then
    DecodeError('ClientHello', 'no legacy_compression_methods');
  { a ClientHello without extensions is a TLS 1.2 one: the version check
    then refuses it }
  if not R.AtEnd() then
    Result.Extensions := ReadTlsExtensions(R);
  R.ExpectEnd();
  for I := 0 to Result.Extensions.Count - 1 do
  begin
    case Result.Extensions[I].ExtType of
      TLS_EXT_SUPPORTED_VERSIONS:
        begin
          Result.HasSupportedVersions := True;
          ReadU16List(Result.Extensions[I].Data, 1, 'supported_versions',
            Result.SupportedVersions);
        end;
      TLS_EXT_SUPPORTED_GROUPS:
        begin
          Result.HasSupportedGroups := True;
          ReadU16List(Result.Extensions[I].Data, 2, 'supported_groups', Result.Groups);
        end;
      TLS_EXT_KEY_SHARE:
        begin
          Result.HasKeyShare := True;
          L := TTlsReader.Create(Result.Extensions[I].Data, 'key_share');
          S := TTlsReader.Create(L.Vector16(), 'key_share');
          L.ExpectEnd();
          while not S.AtEnd() do
          begin
            Result.KeyShareGroups.Add(S.U16());
            Name := S.Vector16();
            if Name = '' then
              DecodeError('key_share', 'an empty key_exchange');
            Result.KeyShares.Add(Name);
          end;
        end;
      TLS_EXT_SIGNATURE_ALGORITHMS:
        begin
          Result.HasSignatureAlgorithms := True;
          Result.SignatureSchemes := ParseSignatureSchemeList(Result.Extensions[I].Data);
        end;
      TLS_EXT_ALPN:
        begin
          Result.HasAlpn := True;
          L := TTlsReader.Create(Result.Extensions[I].Data, 'ALPN');
          S := TTlsReader.Create(L.Vector16(), 'ALPN');
          L.ExpectEnd();
          if S.AtEnd() then
            DecodeError('ALPN', 'an empty protocol list');
          while not S.AtEnd() do
          begin
            Name := S.Vector8();
            if Name = '' then
              DecodeError('ALPN', 'an empty protocol name');
            Result.Alpn.Add(Name);
          end;
        end;
      TLS_EXT_SERVER_NAME:
        begin
          { ServerNameList (RFC 6066 3): not empty, at most one host_name,
            which is not empty }
          L := TTlsReader.Create(Result.Extensions[I].Data, 'server_name');
          S := TTlsReader.Create(L.Vector16(), 'server_name');
          L.ExpectEnd();
          if S.AtEnd() then
            DecodeError('server_name', 'an empty server name list');
          HasHostName := False;
          while not S.AtEnd() do
          begin
            Kind := S.U8();
            Name := S.Vector16();
            if Kind = 0 then
            begin
              if HasHostName then
                DecodeError('server_name', 'two host names');
              if Name = '' then
                DecodeError('server_name', 'an empty host name');
              if Pos(Chr(0), Name) >= 0 then
                DecodeError('server_name', 'a host name with a zero byte');
              HasHostName := True;
              Result.ServerName := Name;
            end;
          end;
        end;
      TLS_EXT_EARLY_DATA:
        begin
          if Result.Extensions[I].Data <> '' then
            DecodeError('early_data', 'not empty in a ClientHello');
          Result.OffersEarlyData := True;
        end;
      TLS_EXT_COOKIE:
        Result.HasCookie := True;
      TLS_EXT_PRE_SHARED_KEY:
        begin
          Result.HasPreSharedKey := True;
          Result.PskIsLast := I = Result.Extensions.Count - 1;
        end;
    end;
  end;
end;

{ The ServerHello layout shared by ServerHello and HelloRetryRequest. }
function ServerHelloLike(const ARandom, ASessionIdEcho: string; ASuiteCode: Int;
  const AKeyShare: string): string;
var
  Exts: string;
begin
  Exts := TlsExtensionBytes(TLS_EXT_KEY_SHARE, AKeyShare) +
    TlsExtensionBytes(TLS_EXT_SUPPORTED_VERSIONS, TlsU16(TLS_VERSION_13));
  Result := TlsHandshakeMessage(TLS_HS_SERVER_HELLO, TlsU16(TLS_VERSION_12) + ARandom +
    TlsVector8(ASessionIdEcho) + TlsU16(ASuiteCode) + TlsU8(0) + TlsVector16(Exts));
end;

function BuildServerHello(const ARandom, ASessionIdEcho: string; ASuiteCode: Int;
  const AX25519Public: string): string;
begin
  if Length(ARandom) <> 32 then
    raise ETlsAlert.CreateAlert(TLS_ALERT_INTERNAL_ERROR, 'the server random must be 32 bytes');
  Result := ServerHelloLike(ARandom, ASessionIdEcho, ASuiteCode,
    TlsU16(TLS_GROUP_X25519) + TlsVector16(AX25519Public));
end;

function BuildHelloRetryRequest(const ASessionIdEcho: string; ASuiteCode, AGroup: Int): string;
begin
  Result := ServerHelloLike(TlsHelloRetryRandom(), ASessionIdEcho, ASuiteCode, TlsU16(AGroup));
end;

function BuildEncryptedExtensions(const AAlpn: string): string;
var
  Exts: string;
begin
  Exts := '';
  if AAlpn <> '' then
    Exts := TlsExtensionBytes(TLS_EXT_ALPN, TlsVector16(TlsVector8(AAlpn)));
  Result := TlsHandshakeMessage(TLS_HS_ENCRYPTED_EXTENSIONS, TlsVector16(Exts));
end;

function BuildCertificate(AChainDer: TList<string>): string;
var
  List: string;
  I: Int;
begin
  List := '';
  for I := 0 to AChainDer.Count - 1 do
    List := List + TlsVector24(AChainDer[I]) + TlsVector16('');
  Result := TlsHandshakeMessage(TLS_HS_CERTIFICATE, TlsVector8('') + TlsVector24(List));
end;

function BuildCertificateVerify(AScheme: Int; const ASignature: string): string;
begin
  Result := TlsHandshakeMessage(TLS_HS_CERTIFICATE_VERIFY, TlsU16(AScheme) +
    TlsVector16(ASignature));
end;

function BuildFinished(const AVerifyData: string): string;
begin
  Result := TlsHandshakeMessage(TLS_HS_FINISHED, AVerifyData);
end;

function BuildKeyUpdate(ARequest: Int): string;
begin
  Result := TlsHandshakeMessage(TLS_HS_KEY_UPDATE, TlsU8(ARequest));
end;

end.
