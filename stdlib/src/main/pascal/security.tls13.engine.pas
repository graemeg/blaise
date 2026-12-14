{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Tls13.Engine - what the TLS 1.3 client and server engines
  share (RFC 8446): the memory BIOs, the record layer pump, alerts,
  change_cipher_spec handling, handshake message reassembly, KeyUpdate,
  application data and close_notify.  Security.Tls13.Client and
  Security.Tls13.Server derive from TTls13Engine and supply the handshake
  states (Template Method: the base takes records apart and calls
  HandleHandshakeMessage for each whole handshake message).

  Memory BIOs.  The caller moves bytes: FeedCiphertext hands the engine
  what it read from the peer, TakeCiphertext returns what the engine wants
  sent.  Handshake advances the state machine as far as the bytes allow and
  answers twWrite (bytes are waiting in the send buffer: take and send
  them, then call again), twRead (the engine needs more bytes from the
  peer) or twNone (the handshake is complete).  After it, Write seals
  application data into the send buffer and Read returns decrypted data:
  0 bytes with LastWant = twRead means more ciphertext is needed, 0 bytes
  with PeerClosed means the peer sent close_notify, a clean end of stream.
  Shutdown queues our close_notify.

  Failure.  Any protocol violation queues the fatal alert that reports it
  into the send buffer (protected under the current write key once there
  is one), marks the engine dead, wipes its secrets and raises ETlsAlert
  with the alert code; the caller should still send TakeCiphertext so the
  peer learns why.  An alert from the peer raises ETlsAlertReceived (an
  ETlsAlert) and nothing is sent back.  Every later call raises again.

  After the handshake KeyUpdate updates the read key (and, when the peer
  requests it, we send our own and update the write key); other
  post-handshake messages are the role's (HandlePostHandshakeMessage).
  Handshake messages are reassembled across records and split out of
  shared records; a message may not straddle a key change (5.1). }

unit Security.Tls13.Engine;

interface

uses
  SysUtils, Security.Crypto, Security.Tls13.Record, Security.Tls13.Handshake;

type
  TTlsWant = (twNone, twRead, twWrite);

  { An alert the peer sent. }
  ETlsAlertReceived = class(ETlsAlert);

  { The engine was used out of order (Write before the handshake, after
    Shutdown). }
  ETlsStateError = class(Exception);

  { The role-neutral part of a TLS 1.3 engine.  Not used on its own. }
  TTls13Engine = class
  protected
    FRecvBuf: string;
    FRecvPos: Int;
    FSendBuf: string;
    FAppIn: string;
    FAppPos: Int;
    FHsBuf: string;
    FSuite: TTls13CipherSuite;
    FHash: THashDigestClass;
    FHashLen: Int;
    FTranscript: THashDigest;
    FCcsReceived: Boolean;
    FCcsSent: Boolean;
    FCompat: Boolean;
    FReadProt: TTls13RecordProtection;
    FWriteProt: TTls13RecordProtection;
    FAlpn: string;
    FMaxSendFragment: Int;
    FReadKeyChanged: Boolean;
    FHandshakeDone: Boolean;
    FPeerClosed: Boolean;
    FCloseSent: Boolean;
    FDead: Boolean;
    FDeadAlert: Int;
    FDeadMessage: string;
    FSentAlert: Int;
    FReceivedAlert: Int;
    FLastWant: TTlsWant;
    FKeyUpdatesReceived: Int;

    procedure Pump;
    procedure Fatal(AAlert: Int; const AMessage: string);
    procedure CheckAlive;
    procedure QueueRecord(const ARecord: string);
    procedure QueueProtected(AType: Byte; const AData: string);
    procedure QueueChangeCipherSpec;
    function TranscriptHash: string;
    procedure StartTranscript;
    procedure ProcessRecords;
    procedure HandleRecordContent(AType: Byte; const AContent: string; AProtected: Boolean);
    procedure HandleHandshakeBytes(const AContent: string);
    procedure HandleAlert(const AContent: string);
    procedure HandlePostHandshake(const AMessage, ABody: string);
    procedure SendKeyUpdate(ARequest: Int);

    { --- what a role supplies --- }

    { Wipes the role's secrets; overrides call inherited, which frees the
      transcript and the record protection. }
    procedure WipeSecrets; virtual;
    { Runs before records are processed on every pump (the client sends
      its ClientHello from here). }
    procedure BeforeRecords; virtual;
    { One whole handshake message (header and body) during the handshake. }
    procedure HandleHandshakeMessage(const AMessage: string); virtual; abstract;
    { A post-handshake message other than KeyUpdate. }
    procedure HandlePostHandshakeMessage(const AMessage, ABody: string); virtual;
    { Whether an unprotected change_cipher_spec may arrive now (5, D.4). }
    function CcsAllowed: Boolean; virtual; abstract;
    { A protected record of ALength bytes did not authenticate: True to
      drop it (a server skipping rejected 0-RTT data, 4.2.10), False for
      bad_record_mac. }
    function SkipUndecryptable(ALength: Int): Boolean; virtual;
  public
    constructor Create;
    { Wipes every secret. }
    destructor Destroy; override;
    { Ciphertext read from the peer. }
    procedure FeedCiphertext(const AData: string);
    { Ciphertext to send to the peer, '' when there is none; the buffer is
      emptied. }
    function TakeCiphertext: string;
    { Whether ciphertext is waiting in the send buffer. }
    function HasPendingCiphertext: Boolean;
    { Advances the handshake: twWrite when ciphertext is waiting to be
      sent, twRead when more is needed from the peer, twNone once the
      handshake is complete.  Raises ETlsAlert on failure. }
    function Handshake: TTlsWant;
    { Up to ACount bytes of application data into ABuf; 0 when none is
      ready (LastWant = twRead) or the peer has closed (PeerClosed).  Drives
      the handshake first when it is not complete. }
    function Read(ABuf: Pointer; ACount: Int): Int;
    { All the application data ready now ('' as Read's 0). }
    function ReadString: string;
    { Seals AData as application data into the send buffer; returns its
      length.  Raises ETlsStateError before the handshake completes or
      after Shutdown. }
    function Write(const AData: string): Int;
    { Queues close_notify; nothing more can be written. }
    procedure Shutdown;
    { Sends a KeyUpdate (4.6.3) and moves our write key on; with
      ARequestPeer the peer is asked to update its write key too.  Raises
      ETlsStateError before the handshake completes or after Shutdown. }
    procedure UpdateKeys(ARequestPeer: Boolean);
    function LastWant: TTlsWant;
    function Connected: Boolean;
    { The protocol chosen by ALPN, '' when none. }
    function NegotiatedAlpn: string;
    { The negotiated suite; only meaningful once the ServerHello has been
      sent or processed. }
    function NegotiatedCipherSuite: TTls13CipherSuite;
    { The peer sent close_notify: the clean end of its data. }
    property PeerClosed: Boolean read FPeerClosed;
    property Dead: Boolean read FDead;
    { The alert we sent when we failed, -1 for none. }
    property SentAlert: Int read FSentAlert;
    { The alert the peer sent, -1 for none. }
    property ReceivedAlert: Int read FReceivedAlert;
    { How many KeyUpdate messages the peer has sent. }
    property KeyUpdatesReceived: Int read FKeyUpdatesReceived;
    { The current record protection of each direction, nil before keys:
      for tests and diagnostics. }
    property ReadProtection: TTls13RecordProtection read FReadProt;
    property WriteProtection: TTls13RecordProtection read FWriteProt;
  end;

{ Raises ETlsAlert with AAlert and AText. }
procedure TlsFail(AAlert: Int; const AText: string);

{ ACount zero bytes. }
function TlsZeroBytes(ACount: Int): string;

{ The content a CertificateVerify signs (4.4.3): 64 spaces, the server's
  or the client's context string, a zero byte and ATranscriptHash. }
function Tls13CertificateVerifyContent(AServer: Boolean; const ATranscriptHash: string): string;

implementation

uses
  Security.Aes;

type
  PByte = ^Byte;

const
  { records are kept well clear of the AES-GCM limit of 2^24.5 records
    per key (5.5) by a key update every 2^24 }
  TLS_WRITE_KEY_UPDATE_AFTER = 16777216;

procedure TlsFail(AAlert: Int; const AText: string);
begin
  raise ETlsAlert.CreateAlert(AAlert, AText);
end;

function TlsZeroBytes(ACount: Int): string;
var
  I: Int;
begin
  SetLength(Result, ACount);
  for I := 0 to ACount - 1 do
    Result[I] := Chr(0);
end;

function Tls13CertificateVerifyContent(AServer: Boolean; const ATranscriptHash: string): string;
var
  I: Int;
begin
  SetLength(Result, 64);
  for I := 0 to 63 do
    Result[I] := Chr($20);
  if AServer then
    Result := Result + 'TLS 1.3, server CertificateVerify'
  else
    Result := Result + 'TLS 1.3, client CertificateVerify';
  Result := Result + Chr(0) + ATranscriptHash;
end;

{ TTls13Engine }

constructor TTls13Engine.Create;
begin
  inherited Create();
  FMaxSendFragment := TLS_MAX_PLAINTEXT;
  FSentAlert := -1;
  FReceivedAlert := -1;
  FDeadAlert := -1;
  FLastWant := twRead;
end;

destructor TTls13Engine.Destroy;
begin
  Self.WipeSecrets();
  inherited Destroy();
end;

procedure TTls13Engine.WipeSecrets;
begin
  if FTranscript <> nil then
  begin
    FTranscript.Free();
    FTranscript := nil;
  end;
  if FReadProt <> nil then
  begin
    FReadProt.Free();
    FReadProt := nil;
  end;
  if FWriteProt <> nil then
  begin
    FWriteProt.Free();
    FWriteProt := nil;
  end;
end;

procedure TTls13Engine.BeforeRecords;
begin
end;

function TTls13Engine.SkipUndecryptable(ALength: Int): Boolean;
begin
  Result := False;
end;

procedure TTls13Engine.HandlePostHandshakeMessage(const AMessage, ABody: string);
begin
  TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
    'handshake message ' + IntToStr(Byte(AMessage[0])) + ' after the handshake');
end;

procedure TTls13Engine.FeedCiphertext(const AData: string);
begin
  if AData = '' then
    Exit;
  if FRecvPos > 0 then
  begin
    FRecvBuf := Copy(FRecvBuf, FRecvPos, Length(FRecvBuf) - FRecvPos);
    FRecvPos := 0;
  end;
  FRecvBuf := FRecvBuf + AData;
end;

function TTls13Engine.TakeCiphertext: string;
begin
  Result := FSendBuf;
  FSendBuf := '';
end;

function TTls13Engine.HasPendingCiphertext: Boolean;
begin
  Result := FSendBuf <> '';
end;

function TTls13Engine.LastWant: TTlsWant;
begin
  Result := FLastWant;
end;

function TTls13Engine.Connected: Boolean;
begin
  Result := FHandshakeDone and not FDead;
end;

function TTls13Engine.NegotiatedAlpn: string;
begin
  Result := FAlpn;
end;

function TTls13Engine.NegotiatedCipherSuite: TTls13CipherSuite;
begin
  Result := FSuite;
end;

procedure TTls13Engine.CheckAlive;
begin
  if FDead then
  begin
    if FReceivedAlert >= 0 then
      raise ETlsAlertReceived.CreateAlert(FDeadAlert, FDeadMessage)
    else
      raise ETlsAlert.CreateAlert(FDeadAlert, FDeadMessage);
  end;
end;

procedure TTls13Engine.QueueRecord(const ARecord: string);
begin
  FSendBuf := FSendBuf + ARecord;
end;

procedure TTls13Engine.QueueProtected(AType: Byte; const AData: string);
var
  Off, N: Int;
begin
  Off := 0;
  repeat
    N := Length(AData) - Off;
    if N > FMaxSendFragment then
      N := FMaxSendFragment;
    Self.QueueRecord(FWriteProt.Seal(AType, Copy(AData, Off, N)));
    Off := Off + N;
  until Off >= Length(AData);
end;

procedure TTls13Engine.QueueChangeCipherSpec;
begin
  if FCompat and not FCcsSent then
  begin
    Self.QueueRecord(TlsPlaintextRecords(TLS_CT_CHANGE_CIPHER_SPEC, Chr(1)));
    FCcsSent := True;
  end;
end;

procedure TTls13Engine.Fatal(AAlert: Int; const AMessage: string);
var
  Content: string;
begin
  if FDead then
    Exit;
  Content := Chr(TLS_ALERT_LEVEL_FATAL) + Chr(AAlert and $FF);
  try
    if FWriteProt <> nil then
      Self.QueueProtected(TLS_CT_ALERT, Content)
    else
      Self.QueueRecord(TlsPlaintextRecords(TLS_CT_ALERT, Content));
  except
    on E: Exception do
      Content := '';
  end;
  FSentAlert := AAlert;
  FDeadAlert := AAlert;
  FDeadMessage := AMessage;
  FDead := True;
  Self.WipeSecrets();
end;

procedure TTls13Engine.Pump;
begin
  try
    Self.BeforeRecords();
    Self.ProcessRecords();
  except
    on E: ETlsAlertReceived do
      raise;
    on E: ETlsAlert do
    begin
      Self.Fatal(E.Alert, E.Message);
      raise;
    end;
    on E: Exception do
    begin
      Self.Fatal(TLS_ALERT_INTERNAL_ERROR, E.Message);
      raise ETlsAlert.CreateAlert(TLS_ALERT_INTERNAL_ERROR, E.Message);
    end;
  end;
end;

function TTls13Engine.Handshake: TTlsWant;
begin
  Self.CheckAlive();
  if not FHandshakeDone then
    Self.Pump();
  if FSendBuf <> '' then
    Result := twWrite
  else if FHandshakeDone then
    Result := twNone
  else
    Result := twRead;
  FLastWant := Result;
end;

function TTls13Engine.ReadString: string;
begin
  Self.CheckAlive();
  if not FHandshakeDone then
  begin
    Self.Handshake();
    if not FHandshakeDone then
      Exit('');
  end;
  if FAppPos >= Length(FAppIn) then
    Self.Pump();
  Result := Copy(FAppIn, FAppPos, Length(FAppIn) - FAppPos);
  FAppIn := '';
  FAppPos := 0;
  if Result <> '' then
    FLastWant := twNone
  else if FPeerClosed then
    FLastWant := twNone
  else
    FLastWant := twRead;
end;

function TTls13Engine.Read(ABuf: Pointer; ACount: Int): Int;
var
  P: PByte;
  I: Int;
begin
  Result := 0;
  Self.CheckAlive();
  if not FHandshakeDone then
  begin
    Self.Handshake();
    if not FHandshakeDone then
      Exit(0);
  end;
  if FAppPos >= Length(FAppIn) then
  begin
    FAppIn := '';
    FAppPos := 0;
    Self.Pump();
  end;
  Result := Length(FAppIn) - FAppPos;
  if Result > ACount then
    Result := ACount;
  P := ABuf;
  for I := 0 to Result - 1 do
  begin
    P^ := Byte(FAppIn[FAppPos + I]);
    P := P + 1;
  end;
  FAppPos := FAppPos + Result;
  if Result > 0 then
    FLastWant := twNone
  else if FPeerClosed then
    FLastWant := twNone
  else
    FLastWant := twRead;
end;

function TTls13Engine.Write(const AData: string): Int;
begin
  Self.CheckAlive();
  if not FHandshakeDone then
    raise ETlsStateError.Create('TLS: Write before the handshake is complete');
  if FCloseSent then
    raise ETlsStateError.Create('TLS: Write after Shutdown');
  Result := Length(AData);
  if AData = '' then
    Exit;
  try
    if FWriteProt.SequenceNumber >= TLS_WRITE_KEY_UPDATE_AFTER then
      Self.SendKeyUpdate(TLS_KEY_UPDATE_NOT_REQUESTED);
    Self.QueueProtected(TLS_CT_APPLICATION_DATA, AData);
  except
    on E: ETlsAlert do
    begin
      Self.Fatal(E.Alert, E.Message);
      raise;
    end;
  end;
  FLastWant := twWrite;
end;

procedure TTls13Engine.Shutdown;
var
  Content: string;
begin
  if FDead or FCloseSent then
    Exit;
  Content := Chr(TLS_ALERT_LEVEL_WARNING) + Chr(TLS_ALERT_CLOSE_NOTIFY);
  if FWriteProt <> nil then
    Self.QueueProtected(TLS_CT_ALERT, Content)
  else
    Self.QueueRecord(TlsPlaintextRecords(TLS_CT_ALERT, Content));
  FCloseSent := True;
  FLastWant := twWrite;
end;

procedure TTls13Engine.UpdateKeys(ARequestPeer: Boolean);
begin
  Self.CheckAlive();
  if not FHandshakeDone then
    raise ETlsStateError.Create('TLS: UpdateKeys before the handshake is complete');
  if FCloseSent then
    raise ETlsStateError.Create('TLS: UpdateKeys after Shutdown');
  if ARequestPeer then
    Self.SendKeyUpdate(TLS_KEY_UPDATE_REQUESTED)
  else
    Self.SendKeyUpdate(TLS_KEY_UPDATE_NOT_REQUESTED);
  FLastWant := twWrite;
end;

function TTls13Engine.TranscriptHash: string;
var
  D: THashDigest;
begin
  D := FHash.Create();
  D.Assign(FTranscript);
  Result := D.Finish();
  D.Free();
end;

procedure TTls13Engine.StartTranscript;
begin
  if FTranscript <> nil then
    FTranscript.Free();
  FHash := TlsCipherSuiteHash(FSuite);
  FTranscript := FHash.Create();
  FHashLen := FTranscript.DigestSize();
end;

procedure TTls13Engine.SendKeyUpdate(ARequest: Int);
begin
  if FCloseSent then
    Exit;
  Self.QueueProtected(TLS_CT_HANDSHAKE, BuildKeyUpdate(ARequest));
  FWriteProt.UpdateTrafficSecret();
end;

procedure TTls13Engine.ProcessRecords;
var
  Rec, Content: string;
  T, InnerType: Byte;
  MaxFragment: Int;
begin
  while not FDead and not FPeerClosed do
  begin
    if FReadProt = nil then
      MaxFragment := TLS_MAX_PLAINTEXT
    else
      MaxFragment := TLS_MAX_CIPHERTEXT;
    if not TryTakeRecord(FRecvBuf, FRecvPos, Rec, MaxFragment) then
      Break;
    T := Byte(Rec[0]);
    Content := Copy(Rec, TLS_RECORD_HEADER_SIZE, Length(Rec) - TLS_RECORD_HEADER_SIZE);
    if T = TLS_CT_CHANGE_CIPHER_SPEC then
    begin
      { one unprotected change_cipher_spec may arrive during the
        handshake, and is dropped (5, D.4) }
      if not Self.CcsAllowed() or FCcsReceived then
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'an unexpected change_cipher_spec record');
      if (Length(Content) <> 1) or (Byte(Content[0]) <> 1) then
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'a change_cipher_spec record that is not 0x01');
      if FHsBuf <> '' then
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'a change_cipher_spec inside a handshake message');
      FCcsReceived := True;
    end
    else if FReadProt = nil then
    begin
      if (T <> TLS_CT_HANDSHAKE) and (T <> TLS_CT_ALERT) then
        TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE,
          'an unprotected record of type ' + IntToStr(T) + ' before the handshake keys');
      Self.HandleRecordContent(T, Content, False);
    end
    else
    begin
      if not FReadProt.Open(Rec, InnerType, Content) then
      begin
        if not Self.SkipUndecryptable(Length(Rec)) then
          TlsFail(TLS_ALERT_BAD_RECORD_MAC, 'a record that does not authenticate');
        { a skipped record does not use up a sequence number }
        FReadProt.SetSequenceNumber(FReadProt.SequenceNumber - 1);
      end
      else
      begin
        if InnerType = TLS_CT_CHANGE_CIPHER_SPEC then
          TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'a protected change_cipher_spec');
        Self.HandleRecordContent(InnerType, Content, True);
      end;
    end;
  end;
  if FRecvPos > 0 then
  begin
    FRecvBuf := Copy(FRecvBuf, FRecvPos, Length(FRecvBuf) - FRecvPos);
    FRecvPos := 0;
  end;
end;

procedure TTls13Engine.HandleRecordContent(AType: Byte; const AContent: string;
  AProtected: Boolean);
begin
  case AType of
    TLS_CT_HANDSHAKE:
      begin
        if AContent = '' then
          TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'a zero-length handshake fragment');
        Self.HandleHandshakeBytes(AContent);
      end;
    TLS_CT_ALERT:
      begin
        if FHsBuf <> '' then
          TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'an alert inside a handshake message');
        Self.HandleAlert(AContent);
      end;
    TLS_CT_APPLICATION_DATA:
      begin
        if not FHandshakeDone then
          TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'application data before the handshake completed');
        if FHsBuf <> '' then
          TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'application data inside a handshake message');
        FAppIn := FAppIn + AContent;
      end;
  else
    TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'a record of unknown content type ' + IntToStr(AType));
  end;
end;

procedure TTls13Engine.HandleHandshakeBytes(const AContent: string);
var
  Len, Pos: Int;
  Msg, Body: string;
begin
  FHsBuf := FHsBuf + AContent;
  Pos := 0;
  while (Length(FHsBuf) - Pos >= TLS_HANDSHAKE_HEADER_SIZE) and not FDead do
  begin
    Len := (Byte(FHsBuf[Pos + 1]) shl 16) or (Byte(FHsBuf[Pos + 2]) shl 8) or Byte(FHsBuf[Pos + 3]);
    if Len > TLS_MAX_HANDSHAKE_MESSAGE then
      TlsFail(TLS_ALERT_ILLEGAL_PARAMETER, 'a handshake message of ' + IntToStr(Len) + ' bytes');
    if Length(FHsBuf) - Pos < TLS_HANDSHAKE_HEADER_SIZE + Len then
      Break;
    Msg := Copy(FHsBuf, Pos, TLS_HANDSHAKE_HEADER_SIZE + Len);
    Pos := Pos + TLS_HANDSHAKE_HEADER_SIZE + Len;
    FReadKeyChanged := False;
    if FHandshakeDone then
    begin
      Body := Copy(Msg, TLS_HANDSHAKE_HEADER_SIZE, Length(Msg) - TLS_HANDSHAKE_HEADER_SIZE);
      Self.HandlePostHandshake(Msg, Body);
    end
    else
      Self.HandleHandshakeMessage(Msg);
    { a message before a key change must end its record (5.1) }
    if FReadKeyChanged and (Pos < Length(FHsBuf)) then
      TlsFail(TLS_ALERT_UNEXPECTED_MESSAGE, 'a handshake message straddles a key change');
  end;
  FHsBuf := Copy(FHsBuf, Pos, Length(FHsBuf) - Pos);
end;

procedure TTls13Engine.HandleAlert(const AContent: string);
var
  Desc: Int;
begin
  if Length(AContent) <> 2 then
    TlsFail(TLS_ALERT_DECODE_ERROR, 'an alert record that is not 2 bytes');
  Desc := Byte(AContent[1]);
  if Desc = TLS_ALERT_USER_CANCELED then
    Exit;
  if (Desc = TLS_ALERT_CLOSE_NOTIFY) and FHandshakeDone then
  begin
    { the clean end of the peer's data; anything after it is ignored (6.1) }
    FPeerClosed := True;
    FReceivedAlert := Desc;
    Exit;
  end;
  FReceivedAlert := Desc;
  FDeadAlert := Desc;
  FDeadMessage := 'TLS: the peer sent ' + TlsAlertName(Desc);
  FDead := True;
  Self.WipeSecrets();
  raise ETlsAlertReceived.CreateAlert(Desc, FDeadMessage);
end;

procedure TTls13Engine.HandlePostHandshake(const AMessage, ABody: string);
begin
  if Byte(AMessage[0]) = TLS_HS_KEY_UPDATE then
  begin
    FKeyUpdatesReceived := FKeyUpdatesReceived + 1;
    if ParseKeyUpdate(ABody) = TLS_KEY_UPDATE_REQUESTED then
      Self.SendKeyUpdate(TLS_KEY_UPDATE_NOT_REQUESTED);
    FReadProt.UpdateTrafficSecret();
    FReadKeyChanged := True;
  end
  else
    Self.HandlePostHandshakeMessage(AMessage, ABody);
end;

end.
