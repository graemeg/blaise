{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Tls13.Record - the TLS 1.3 record layer (RFC 8446 section 5):
  framing, record protection with the three AEAD cipher suites, and the
  key update of one direction's traffic secret.

  Framing (5.1).  A record is a 5-byte header, the content type, the
  legacy record version 0x0303 (0x0301 on the first ClientHello) and a
  big-endian 16-bit length, followed by the fragment.  TryTakeRecord cuts
  one record off the front of a buffer of received bytes, or says that more
  are needed; a length over 2^14 + 256 is a record_overflow alert before
  any of the fragment arrives.  The legacy version is not checked, as RFC
  8446 5.1 says.

  Protection (5.2, 5.3).  TTls13RecordProtection is one direction's state:
  the AEAD key and the 12-byte static IV derived from the traffic secret
  (7.3), and the 64-bit sequence number.  The nonce of each record is the
  IV with the sequence number, big-endian, XORed into its last 8 bytes;
  the sequence number then goes up by one, so no nonce repeats under a
  key.  The additional data is the record's own header, outer type
  application_data.  The plaintext is TLSInnerPlaintext: the content, the
  real content type and zero padding; Open strips the padding and reports
  the type, and a plaintext with no non-zero byte is unexpected_message.
  A plaintext over 2^14 + 1 bytes (content and type) is record_overflow.
  A tag that does not verify makes Open return False (the caller sends
  bad_record_mac); the tag is compared in constant time by Security.Gcm and
  Security.ChaCha, and no plaintext is released before it is checked.

  Sequence numbers do not wrap (5.3): once 2^64 - 1 has been used, Seal and
  Open raise ETlsAlert, and the caller must have updated the key long
  before that.

  Key update (4.6.3).  UpdateTrafficSecret replaces the traffic secret with
  HKDF-Expand-Label(secret, "traffic upd", "", Hash.length), derives the
  new key and IV, and resets the sequence number to 0.

  Cipher suites: TLS_AES_128_GCM_SHA256 (0x1301), TLS_AES_256_GCM_SHA384
  (0x1302) and TLS_CHACHA20_POLY1305_SHA256 (0x1303).

  Secrets are wiped: the traffic secret, the key and the IV when they are
  replaced and when the object is freed (the AEAD objects wipe their own
  key schedules). }

unit Security.Tls13.Record;

interface

uses
  SysUtils, Security.Crypto;

const
  { ContentType (RFC 8446 5.1) }
  TLS_CT_CHANGE_CIPHER_SPEC = 20;
  TLS_CT_ALERT = 21;
  TLS_CT_HANDSHAKE = 22;
  TLS_CT_APPLICATION_DATA = 23;

  TLS_RECORD_HEADER_SIZE = 5;
  { the largest TLSPlaintext fragment and TLSInnerPlaintext content: 2^14 }
  TLS_MAX_PLAINTEXT = 16384;
  { the largest TLSCiphertext fragment: 2^14 + 256 }
  TLS_MAX_CIPHERTEXT = 16640;
  TLS_AEAD_TAG_SIZE = 16;
  TLS_AEAD_NONCE_SIZE = 12;

  { CipherSuite (RFC 8446 B.4) }
  TLS_AES_128_GCM_SHA256 = $1301;
  TLS_AES_256_GCM_SHA384 = $1302;
  TLS_CHACHA20_POLY1305_SHA256 = $1303;

  { AlertDescription (RFC 8446 6) }
  TLS_ALERT_CLOSE_NOTIFY = 0;
  TLS_ALERT_UNEXPECTED_MESSAGE = 10;
  TLS_ALERT_BAD_RECORD_MAC = 20;
  TLS_ALERT_RECORD_OVERFLOW = 22;
  TLS_ALERT_HANDSHAKE_FAILURE = 40;
  TLS_ALERT_BAD_CERTIFICATE = 42;
  TLS_ALERT_UNSUPPORTED_CERTIFICATE = 43;
  TLS_ALERT_CERTIFICATE_REVOKED = 44;
  TLS_ALERT_CERTIFICATE_EXPIRED = 45;
  TLS_ALERT_CERTIFICATE_UNKNOWN = 46;
  TLS_ALERT_ILLEGAL_PARAMETER = 47;
  TLS_ALERT_UNKNOWN_CA = 48;
  TLS_ALERT_ACCESS_DENIED = 49;
  TLS_ALERT_DECODE_ERROR = 50;
  TLS_ALERT_DECRYPT_ERROR = 51;
  TLS_ALERT_PROTOCOL_VERSION = 70;
  TLS_ALERT_INSUFFICIENT_SECURITY = 71;
  TLS_ALERT_INTERNAL_ERROR = 80;
  TLS_ALERT_INAPPROPRIATE_FALLBACK = 86;
  TLS_ALERT_USER_CANCELED = 90;
  TLS_ALERT_MISSING_EXTENSION = 109;
  TLS_ALERT_UNSUPPORTED_EXTENSION = 110;
  TLS_ALERT_UNRECOGNIZED_NAME = 112;
  TLS_ALERT_BAD_CERTIFICATE_STATUS_RESPONSE = 113;
  TLS_ALERT_UNKNOWN_PSK_IDENTITY = 115;
  TLS_ALERT_CERTIFICATE_REQUIRED = 116;
  TLS_ALERT_NO_APPLICATION_PROTOCOL = 120;

  { AlertLevel }
  TLS_ALERT_LEVEL_WARNING = 1;
  TLS_ALERT_LEVEL_FATAL = 2;

type
  TTls13CipherSuite = (tcsAes128GcmSha256, tcsAes256GcmSha384, tcsChaCha20Poly1305Sha256);

  { A TLS failure, carrying the alert that reports it to the peer (or, for
    an alert the peer sent, the alert received). }
  ETlsAlert = class(Exception)
  public
    Alert: Byte;
    constructor CreateAlert(AAlert: Byte; const AMessage: string);
  end;

  { One direction's record protection: key, IV, sequence number. }
  TTls13RecordProtection = class
  private
    FSuite: TTls13CipherSuite;
    FSecret: string;
    FKey: string;
    FIV: string;
    FSeq: UInt64;
    FExhausted: Boolean;
    FAead: TObject;
    procedure Install(const AKey, AIV: string);
    procedure DropKeys;
    procedure Advance;
    function AeadSeal(const ANonce, AAad, APlain: string): string;
    function AeadOpen(const ANonce, AAad, ASealed: string; out APlain: string): Boolean;
  public
    { The protection keyed from ATrafficSecret (copied): key and IV by
      HKDF-Expand-Label (RFC 8446 7.3), sequence number 0. }
    constructor Create(ASuite: TTls13CipherSuite; const ATrafficSecret: string);
    { The protection with the given key and IV (copied) and no traffic
      secret, for test vectors; UpdateTrafficSecret then raises. }
    constructor CreateFromKey(ASuite: TTls13CipherSuite; const AKey, AIV: string);
    { Wipes the secret, the key and the IV. }
    destructor Destroy; override;
    { The nonce of the next record: the IV XOR the sequence number. }
    function Nonce: string;
    { The whole record (header and ciphertext) protecting AContent as
      AContentType with APadding zero bytes of padding; the sequence number
      goes up.  Raises ETlsAlert when AContent is over 2^14 bytes, the
      padding would take the record past its limit, or the sequence number
      is exhausted. }
    function Seal(AContentType: Byte; const AContent: string; APadding: Int = 0): string;
    { Opens ARecord (header and fragment, as TryTakeRecord gives it): True
      with the real content type and content, or False when the tag does
      not verify.  Raises ETlsAlert for an outer type other than
      application_data, a fragment too short for a tag, an inner plaintext
      over 2^14 + 1 bytes (record_overflow), one with no content type
      (unexpected_message), or an exhausted sequence number.  The sequence
      number goes up whatever the outcome. }
    function Open(const ARecord: string; out AContentType: Byte; out AContent: string): Boolean;
    { The key update of RFC 8446 4.6.3: the next traffic secret, its key and
      IV, sequence number 0. }
    procedure UpdateTrafficSecret;
    { For tests: continue from sequence number ASeq. }
    procedure SetSequenceNumber(ASeq: UInt64);
    property Suite: TTls13CipherSuite read FSuite;
    property SequenceNumber: UInt64 read FSeq;
    { True once the last sequence number, 2^64 - 1, has been used. }
    property Exhausted: Boolean read FExhausted;
    property TrafficSecret: string read FSecret;
    property Key: string read FKey;
    property IV: string read FIV;
  end;

{ The cipher suite with the wire code ACode, if it is one of the three. }
function TlsCipherSuiteFromCode(ACode: Int; out ASuite: TTls13CipherSuite): Boolean;
function TlsCipherSuiteCode(ASuite: TTls13CipherSuite): Int;
function TlsCipherSuiteName(ASuite: TTls13CipherSuite): string;
{ The suite's hash: TSha256Digest, or TSha384Digest for AES-256-GCM. }
function TlsCipherSuiteHash(ASuite: TTls13CipherSuite): THashDigestClass;
{ The suite's AEAD key length in bytes: 16 or 32. }
function TlsCipherSuiteKeyLength(ASuite: TTls13CipherSuite): Int;
{ 'handshake_failure' for 40, and so on; 'alert_<n>' for an unknown one. }
function TlsAlertName(AAlert: Int): string;

{ A record header: type, legacy version, length. }
function TlsRecordHeader(AType: Byte; ALength: Int; ALegacyVersion: Int = $0303): string;

{ AData as unprotected records of AType of at most 2^14 bytes each. }
function TlsPlaintextRecords(AType: Byte; const AData: string; ALegacyVersion: Int = $0303): string;

{ Cuts the first whole record (header and fragment) from ABuffer at
  APosition into ARecord and moves APosition past it; False, with
  APosition unchanged, when the record has not arrived whole.  Raises
  ETlsAlert (record_overflow) when the header announces a fragment over
  AMaxFragment bytes (2^14 + 256 unless given), and (decode_error) for a
  zero-length fragment. }
function TryTakeRecord(const ABuffer: string; var APosition: Int; out ARecord: string;
  AMaxFragment: Int = TLS_MAX_CIPHERTEXT): Boolean;

{ A private copy of S, so wiping one cannot touch the other. }
function TlsCloneBytes(const S: string): string;

implementation

uses
  StrUtils, Security.Aes, Security.Gcm, Security.ChaCha, Security.Tls13.KeySchedule;

type
  PByte = ^Byte;

constructor ETlsAlert.CreateAlert(AAlert: Byte; const AMessage: string);
begin
  inherited Create(AMessage);
  Alert := AAlert;
end;

function TlsCloneBytes(const S: string): string;
begin
  Result := '';
  if Length(S) = 0 then
    Exit;
  SetLength(Result, Length(S));
  Move(PByte(Pointer(S))^, PByte(Pointer(Result))^, Length(S));
end;

function TlsCipherSuiteFromCode(ACode: Int; out ASuite: TTls13CipherSuite): Boolean;
begin
  Result := True;
  case ACode of
    TLS_AES_128_GCM_SHA256: ASuite := tcsAes128GcmSha256;
    TLS_AES_256_GCM_SHA384: ASuite := tcsAes256GcmSha384;
    TLS_CHACHA20_POLY1305_SHA256: ASuite := tcsChaCha20Poly1305Sha256;
  else
    begin
      ASuite := tcsAes128GcmSha256;
      Result := False;
    end;
  end;
end;

function TlsCipherSuiteCode(ASuite: TTls13CipherSuite): Int;
begin
  case ASuite of
    tcsAes128GcmSha256: Result := TLS_AES_128_GCM_SHA256;
    tcsAes256GcmSha384: Result := TLS_AES_256_GCM_SHA384;
  else
    Result := TLS_CHACHA20_POLY1305_SHA256;
  end;
end;

function TlsCipherSuiteName(ASuite: TTls13CipherSuite): string;
begin
  case ASuite of
    tcsAes128GcmSha256: Result := 'TLS_AES_128_GCM_SHA256';
    tcsAes256GcmSha384: Result := 'TLS_AES_256_GCM_SHA384';
  else
    Result := 'TLS_CHACHA20_POLY1305_SHA256';
  end;
end;

function TlsCipherSuiteHash(ASuite: TTls13CipherSuite): THashDigestClass;
begin
  if ASuite = tcsAes256GcmSha384 then
    Result := TSha384Digest
  else
    Result := TSha256Digest;
end;

function TlsCipherSuiteKeyLength(ASuite: TTls13CipherSuite): Int;
begin
  if ASuite = tcsAes128GcmSha256 then
    Result := 16
  else
    Result := 32;
end;

function TlsAlertName(AAlert: Int): string;
begin
  case AAlert of
    TLS_ALERT_CLOSE_NOTIFY: Result := 'close_notify';
    TLS_ALERT_UNEXPECTED_MESSAGE: Result := 'unexpected_message';
    TLS_ALERT_BAD_RECORD_MAC: Result := 'bad_record_mac';
    TLS_ALERT_RECORD_OVERFLOW: Result := 'record_overflow';
    TLS_ALERT_HANDSHAKE_FAILURE: Result := 'handshake_failure';
    TLS_ALERT_BAD_CERTIFICATE: Result := 'bad_certificate';
    TLS_ALERT_UNSUPPORTED_CERTIFICATE: Result := 'unsupported_certificate';
    TLS_ALERT_CERTIFICATE_REVOKED: Result := 'certificate_revoked';
    TLS_ALERT_CERTIFICATE_EXPIRED: Result := 'certificate_expired';
    TLS_ALERT_CERTIFICATE_UNKNOWN: Result := 'certificate_unknown';
    TLS_ALERT_ILLEGAL_PARAMETER: Result := 'illegal_parameter';
    TLS_ALERT_UNKNOWN_CA: Result := 'unknown_ca';
    TLS_ALERT_ACCESS_DENIED: Result := 'access_denied';
    TLS_ALERT_DECODE_ERROR: Result := 'decode_error';
    TLS_ALERT_DECRYPT_ERROR: Result := 'decrypt_error';
    TLS_ALERT_PROTOCOL_VERSION: Result := 'protocol_version';
    TLS_ALERT_INSUFFICIENT_SECURITY: Result := 'insufficient_security';
    TLS_ALERT_INTERNAL_ERROR: Result := 'internal_error';
    TLS_ALERT_INAPPROPRIATE_FALLBACK: Result := 'inappropriate_fallback';
    TLS_ALERT_USER_CANCELED: Result := 'user_canceled';
    TLS_ALERT_MISSING_EXTENSION: Result := 'missing_extension';
    TLS_ALERT_UNSUPPORTED_EXTENSION: Result := 'unsupported_extension';
    TLS_ALERT_UNRECOGNIZED_NAME: Result := 'unrecognized_name';
    TLS_ALERT_BAD_CERTIFICATE_STATUS_RESPONSE: Result := 'bad_certificate_status_response';
    TLS_ALERT_UNKNOWN_PSK_IDENTITY: Result := 'unknown_psk_identity';
    TLS_ALERT_CERTIFICATE_REQUIRED: Result := 'certificate_required';
    TLS_ALERT_NO_APPLICATION_PROTOCOL: Result := 'no_application_protocol';
  else
    Result := 'alert_' + IntToStr(AAlert);
  end;
end;

function TlsRecordHeader(AType: Byte; ALength: Int; ALegacyVersion: Int = $0303): string;
begin
  SetLength(Result, TLS_RECORD_HEADER_SIZE);
  Result[0] := Chr(AType);
  Result[1] := Chr((ALegacyVersion shr 8) and $FF);
  Result[2] := Chr(ALegacyVersion and $FF);
  Result[3] := Chr((ALength shr 8) and $FF);
  Result[4] := Chr(ALength and $FF);
end;

function TlsPlaintextRecords(AType: Byte; const AData: string; ALegacyVersion: Int = $0303): string;
var
  Off, N: Int;
  Sb: TStringBuilder;
begin
  Sb := TStringBuilder.Create();
  try
    Off := 0;
    while Off < Length(AData) do
    begin
      N := Length(AData) - Off;
      if N > TLS_MAX_PLAINTEXT then
        N := TLS_MAX_PLAINTEXT;
      Sb.Append(TlsRecordHeader(AType, N, ALegacyVersion));
      Sb.Append(Copy(AData, Off, N));
      Off := Off + N;
    end;
    Result := Sb.ToString();
  finally
    Sb.Free();
  end;
end;

function TryTakeRecord(const ABuffer: string; var APosition: Int; out ARecord: string;
  AMaxFragment: Int = TLS_MAX_CIPHERTEXT): Boolean;
var
  Len: Int;
begin
  ARecord := '';
  if Length(ABuffer) - APosition < TLS_RECORD_HEADER_SIZE then
    Exit(False);
  Len := (Byte(ABuffer[APosition + 3]) shl 8) or Byte(ABuffer[APosition + 4]);
  if Len > AMaxFragment then
    raise ETlsAlert.CreateAlert(TLS_ALERT_RECORD_OVERFLOW,
      'a record of ' + IntToStr(Len) + ' bytes is over the limit of ' + IntToStr(AMaxFragment));
  if Len = 0 then
    raise ETlsAlert.CreateAlert(TLS_ALERT_DECODE_ERROR, 'a record with an empty fragment');
  if Length(ABuffer) - APosition < TLS_RECORD_HEADER_SIZE + Len then
    Exit(False);
  ARecord := Copy(ABuffer, APosition, TLS_RECORD_HEADER_SIZE + Len);
  APosition := APosition + TLS_RECORD_HEADER_SIZE + Len;
  Result := True;
end;

{ TTls13RecordProtection }

constructor TTls13RecordProtection.Create(ASuite: TTls13CipherSuite; const ATrafficSecret: string);
var
  Hash: THashDigestClass;
  K, V: string;
begin
  inherited Create();
  FSuite := ASuite;
  FSecret := TlsCloneBytes(ATrafficSecret);
  Hash := TlsCipherSuiteHash(ASuite);
  K := Tls13HkdfExpandLabel(Hash, FSecret, 'key', '', TlsCipherSuiteKeyLength(ASuite));
  V := Tls13HkdfExpandLabel(Hash, FSecret, 'iv', '', TLS_AEAD_NONCE_SIZE);
  Self.Install(K, V);
  WipeString(K);
  WipeString(V);
end;

constructor TTls13RecordProtection.CreateFromKey(ASuite: TTls13CipherSuite; const AKey, AIV: string);
begin
  inherited Create();
  FSuite := ASuite;
  FSecret := '';
  if Length(AKey) <> TlsCipherSuiteKeyLength(ASuite) then
    raise ECryptoError.Create(TlsCipherSuiteName(ASuite) + ' needs a key of ' +
      IntToStr(TlsCipherSuiteKeyLength(ASuite)) + ' bytes');
  if Length(AIV) <> TLS_AEAD_NONCE_SIZE then
    raise ECryptoError.Create('a TLS 1.3 record IV is 12 bytes');
  Self.Install(AKey, AIV);
end;

destructor TTls13RecordProtection.Destroy;
begin
  Self.DropKeys();
  WipeString(FSecret);
  inherited Destroy();
end;

procedure TTls13RecordProtection.DropKeys;
begin
  WipeString(FKey);
  WipeString(FIV);
  if FAead <> nil then
  begin
    FAead.Free();
    FAead := nil;
  end;
end;

procedure TTls13RecordProtection.Install(const AKey, AIV: string);
begin
  Self.DropKeys();
  FKey := TlsCloneBytes(AKey);
  FIV := TlsCloneBytes(AIV);
  if FSuite = tcsChaCha20Poly1305Sha256 then
    FAead := TChaCha20Poly1305.Create(FKey)
  else
    FAead := TAesGcm.Create(FKey);
  FSeq := 0;
  FExhausted := False;
end;

function TTls13RecordProtection.Nonce: string;
var
  I: Int;
  S: UInt64;
begin
  Result := TlsCloneBytes(FIV);
  S := FSeq;
  for I := 0 to 7 do
  begin
    Result[11 - I] := Chr(Byte(Result[11 - I]) xor Byte(S and $FF));
    S := S shr 8;
  end;
end;

procedure TTls13RecordProtection.Advance;
begin
  if FSeq = High(UInt64) then
    FExhausted := True
  else
    FSeq := FSeq + 1;
end;

procedure TTls13RecordProtection.SetSequenceNumber(ASeq: UInt64);
begin
  FSeq := ASeq;
  FExhausted := False;
end;

function TTls13RecordProtection.AeadSeal(const ANonce, AAad, APlain: string): string;
begin
  if FAead is TChaCha20Poly1305 then
    Result := TChaCha20Poly1305(FAead).Seal(ANonce, AAad, APlain)
  else
    Result := TAesGcm(FAead).Seal(ANonce, AAad, APlain);
end;

function TTls13RecordProtection.AeadOpen(const ANonce, AAad, ASealed: string;
  out APlain: string): Boolean;
begin
  if FAead is TChaCha20Poly1305 then
    Result := TChaCha20Poly1305(FAead).Open(ANonce, AAad, ASealed, APlain)
  else
    Result := TAesGcm(FAead).Open(ANonce, AAad, ASealed, APlain);
end;

function TTls13RecordProtection.Seal(AContentType: Byte; const AContent: string;
  APadding: Int = 0): string;
var
  Inner, Header: string;
  N: Int;
begin
  if FExhausted then
    raise ETlsAlert.CreateAlert(TLS_ALERT_INTERNAL_ERROR,
      'the write sequence number is exhausted; the key must be updated');
  if Length(AContent) > TLS_MAX_PLAINTEXT then
    raise ETlsAlert.CreateAlert(TLS_ALERT_INTERNAL_ERROR,
      'a record of ' + IntToStr(Length(AContent)) + ' bytes is over 2^14');
  if APadding < 0 then
    APadding := 0;
  N := Length(AContent) + 1 + APadding;
  if N > TLS_MAX_PLAINTEXT + 1 then
    raise ETlsAlert.CreateAlert(TLS_ALERT_INTERNAL_ERROR, 'record padding is over the limit');
  SetLength(Inner, N);
  if Length(AContent) > 0 then
    Move(PByte(Pointer(AContent))^, PByte(Pointer(Inner))^, Length(AContent));
  Inner[Length(AContent)] := Chr(AContentType);
  if APadding > 0 then
    FillByte((PByte(Pointer(Inner)) + Length(AContent) + 1)^, APadding, 0);
  Header := TlsRecordHeader(TLS_CT_APPLICATION_DATA, N + TLS_AEAD_TAG_SIZE);
  Result := Header + Self.AeadSeal(Self.Nonce(), Header, Inner);
  WipeString(Inner);
  Self.Advance();
end;

function TTls13RecordProtection.Open(const ARecord: string; out AContentType: Byte;
  out AContent: string): Boolean;
var
  Header, Plain, Nonce: string;
  I: Int;
begin
  AContentType := 0;
  AContent := '';
  if FExhausted then
    raise ETlsAlert.CreateAlert(TLS_ALERT_INTERNAL_ERROR,
      'the read sequence number is exhausted; the peer did not update its key');
  if Length(ARecord) < TLS_RECORD_HEADER_SIZE then
    raise ETlsAlert.CreateAlert(TLS_ALERT_DECODE_ERROR, 'a truncated record');
  if Byte(ARecord[0]) <> TLS_CT_APPLICATION_DATA then
    raise ETlsAlert.CreateAlert(TLS_ALERT_UNEXPECTED_MESSAGE,
      'a record of type ' + IntToStr(Byte(ARecord[0])) + ' where a protected record was due');
  if Length(ARecord) - TLS_RECORD_HEADER_SIZE > TLS_MAX_CIPHERTEXT then
    raise ETlsAlert.CreateAlert(TLS_ALERT_RECORD_OVERFLOW, 'a protected record over 2^14 + 256 bytes');
  if Length(ARecord) - TLS_RECORD_HEADER_SIZE < TLS_AEAD_TAG_SIZE + 1 then
  begin
    { too short to hold a tag and a content type: it cannot authenticate }
    Self.Advance();
    Exit(False);
  end;
  Header := Copy(ARecord, 0, TLS_RECORD_HEADER_SIZE);
  Nonce := Self.Nonce();
  Self.Advance();
  if not Self.AeadOpen(Nonce, Header,
     Copy(ARecord, TLS_RECORD_HEADER_SIZE, Length(ARecord) - TLS_RECORD_HEADER_SIZE), Plain) then
    Exit(False);
  if Length(Plain) > TLS_MAX_PLAINTEXT + 1 then
  begin
    WipeString(Plain);
    raise ETlsAlert.CreateAlert(TLS_ALERT_RECORD_OVERFLOW, 'a record plaintext over 2^14 + 1 bytes');
  end;
  { the content type is the last non-zero byte; the zeros after it are
    padding (5.4) }
  I := Length(Plain) - 1;
  while (I >= 0) and (Byte(Plain[I]) = 0) do
    I := I - 1;
  if I < 0 then
  begin
    WipeString(Plain);
    raise ETlsAlert.CreateAlert(TLS_ALERT_UNEXPECTED_MESSAGE, 'a record with no content type');
  end;
  AContentType := Byte(Plain[I]);
  AContent := Copy(Plain, 0, I);
  WipeString(Plain);
  Result := True;
end;

procedure TTls13RecordProtection.UpdateTrafficSecret;
var
  Hash: THashDigestClass;
  Next, K, V: string;
begin
  if FSecret = '' then
    raise ECryptoError.Create('record protection made from a key has no traffic secret to update');
  Hash := TlsCipherSuiteHash(FSuite);
  Next := Tls13HkdfExpandLabel(Hash, FSecret, 'traffic upd', '', Length(FSecret));
  WipeString(FSecret);
  FSecret := Next;
  K := Tls13HkdfExpandLabel(Hash, FSecret, 'key', '', TlsCipherSuiteKeyLength(FSuite));
  V := Tls13HkdfExpandLabel(Hash, FSecret, 'iv', '', TLS_AEAD_NONCE_SIZE);
  Self.Install(K, V);
  WipeString(K);
  WipeString(V);
end;

end.
