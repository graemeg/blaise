{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Tls13.Record: the per-record nonce (RFC 8446 5.3),
  TLSInnerPlaintext with its content type and padding (5.2, 5.4), the three
  AEAD suites, the record size limits, sequence number exhaustion, the key
  update (4.6.3) and the framing of a byte stream received in pieces.  The
  record vectors are RFC 8448 section 3's (Tls13.Rfc8448).  Self-registers
  via the initialization section. }

unit Tls13.Record.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Generics.Collections, Security.Crypto,
  Security.Aes, Security.Gcm, Security.ChaCha, Security.Tls13.KeySchedule,
  Security.Tls13.Record, CipherTest.Support, Tls13.Rfc8448;

type
  TTls13RecordTests = class(TTestCase)
  published
    { The nonce is the IV with the 64-bit sequence number XORed,
      big-endian, into its last 8 bytes. }
    procedure TestNonce_IvXorSequenceNumber;
    { The traffic secret gives the key and IV of RFC 8446 7.3: RFC 8448
      section 3's client handshake traffic secret gives its key and IV. }
    procedure TestTrafficSecret_DerivesKeyAndIv;
    { RFC 8448 section 3: the server's encrypted handshake flight opens to
      EncryptedExtensions .. Finished as handshake content. }
    procedure TestRfc8448_ServerHandshakeRecordOpens;
    { RFC 8448 sections 3 and 7: the client's Finished record is sealed
      byte for byte. }
    procedure TestRfc8448_ClientFinishedRecordSeals;
    { RFC 8448 section 3: application traffic, sequence numbers 0, 1, 2 on
      the server side (NewSessionTicket, data, close_notify) and 0, 1 on
      the client side (data, close_notify). }
    procedure TestRfc8448_ApplicationRecords;
    { Every suite: seal and open with and without padding; the record is
      header + content + type + padding + tag. }
    procedure TestRoundTrip_EverySuite;
    { A changed byte anywhere (header, ciphertext, tag), or the wrong
      sequence number, fails the tag. }
    procedure TestTampering_FailsTag;
    { The limits of 5.1 and 5.2: content over 2^14 is refused on sending,
      an inner plaintext over 2^14 + 1 is record_overflow, a fragment over
      2^14 + 256 is record_overflow before it arrives. }
    procedure TestRecordSizeLimits;
    { An inner plaintext of zeros only is unexpected_message; a protected
      record must arrive with outer type application_data. }
    procedure TestInnerPlaintextChecks;
    { The last sequence number, 2^64 - 1, is used once; then Seal and Open
      raise rather than wrap. }
    procedure TestSequenceNumberExhaustion;
    { The key update: secret = Expand-Label(secret, "traffic upd", "",
      Hash.length), new key and IV, sequence number 0, the old secret
      wiped; sender and receiver stay in step across updates. }
    procedure TestKeyUpdate;
    { A stream of records split at every byte, and in random pieces, is
      cut back into the same records. }
    procedure TestFraming_ChunkedInput;
    { Unprotected records: 2^14-byte fragments, and the 0x0301 version of
      the first ClientHello (RFC 8448's record). }
    procedure TestPlaintextRecords;
  end;

implementation

function Prot(ASuite: TTls13CipherSuite; const AKeyHex, AIvHex: string): TTls13RecordProtection;
begin
  Result := TTls13RecordProtection.CreateFromKey(ASuite, UnHex(AKeyHex), UnHex(AIvHex));
end;

function AlertOf(E: Exception): Int;
begin
  if E is ETlsAlert then
    Result := ETlsAlert(E).Alert
  else
    Result := -1;
end;

procedure TTls13RecordTests.TestNonce_IvXorSequenceNumber;
var
  P: TTls13RecordProtection;
begin
  P := Prot(tcsAes128GcmSha256, '00112233445566778899aabbccddeeff', '0102030405060708090a0b0c');
  AssertEquals('sequence 0', '0102030405060708090a0b0c', ToHex(P.Nonce()));
  P.SetSequenceNumber(1);
  AssertEquals('sequence 1', '0102030405060708090a0b0d', ToHex(P.Nonce()));
  P.SetSequenceNumber($0102030405060708);
  AssertEquals('all eight bytes, big-endian', '010203040404040c0c0c0c04', ToHex(P.Nonce()));
  P.SetSequenceNumber(High(UInt64));
  AssertEquals('2^64 - 1', '01020304faf9f8f7f6f5f4f3', ToHex(P.Nonce()));
end;

procedure TTls13RecordTests.TestTrafficSecret_DerivesKeyAndIv;
var
  P: TTls13RecordProtection;
begin
  P := TTls13RecordProtection.Create(tcsAes128GcmSha256,
    UnHex('b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21'));
  AssertEquals('key', S3_CLIENT_HS_KEY, ToHex(P.Key));
  AssertEquals('iv', S3_CLIENT_HS_IV, ToHex(P.IV));
  AssertTrue('sequence 0', P.SequenceNumber = 0);
end;

procedure TTls13RecordTests.TestRfc8448_ServerHandshakeRecordOpens;
var
  P: TTls13RecordProtection;
  T: Byte;
  Content: string;
begin
  P := Prot(tcsAes128GcmSha256, S3_SERVER_HS_KEY, S3_SERVER_HS_IV);
  AssertTrue('opens', P.Open(UnHex(S3_SERVER_HS_RECORD), T, Content));
  AssertEquals('handshake', TLS_CT_HANDSHAKE, T);
  AssertEquals('EE .. Finished', S3_SERVER_HS_PAYLOAD, ToHex(Content));
  AssertTrue('sequence 1', P.SequenceNumber = 1);
  P := Prot(tcsAes128GcmSha256, S7_SERVER_HS_KEY, S7_SERVER_HS_IV);
  AssertTrue('section 7 opens', P.Open(UnHex(S7_SERVER_HS_RECORD), T, Content));
  AssertEquals('section 7 EE .. Finished', S7_SERVER_HS_PAYLOAD, ToHex(Content));
end;

procedure TTls13RecordTests.TestRfc8448_ClientFinishedRecordSeals;
var
  P: TTls13RecordProtection;
begin
  P := Prot(tcsAes128GcmSha256, S3_CLIENT_HS_KEY, S3_CLIENT_HS_IV);
  AssertEquals('section 3', S3_CLIENT_FIN_RECORD,
    ToHex(P.Seal(TLS_CT_HANDSHAKE, UnHex(S3_CLIENT_FIN_PAYLOAD))));
  P := Prot(tcsAes128GcmSha256, S7_CLIENT_HS_KEY, S7_CLIENT_HS_IV);
  AssertEquals('section 7', S7_CLIENT_FIN_RECORD,
    ToHex(P.Seal(TLS_CT_HANDSHAKE, UnHex(S7_CLIENT_FIN_PAYLOAD))));
end;

procedure TTls13RecordTests.TestRfc8448_ApplicationRecords;
var
  C, S: TTls13RecordProtection;
  T: Byte;
  Content: string;
begin
  C := Prot(tcsAes128GcmSha256, S3_CLIENT_AP_KEY, S3_CLIENT_AP_IV);
  AssertEquals('client data, sequence 0', S3_CLIENT_APP_RECORD,
    ToHex(C.Seal(TLS_CT_APPLICATION_DATA, UnHex(S3_CLIENT_APP_PAYLOAD))));
  AssertEquals('client close_notify, sequence 1', S3_CLIENT_ALERT_RECORD,
    ToHex(C.Seal(TLS_CT_ALERT, Chr(1) + Chr(0))));
  S := Prot(tcsAes128GcmSha256, S3_SERVER_AP_KEY, S3_SERVER_AP_IV);
  AssertTrue('NewSessionTicket opens', S.Open(UnHex(S3_NST_RECORD), T, Content));
  AssertEquals('NewSessionTicket type', TLS_CT_HANDSHAKE, T);
  AssertEquals('NewSessionTicket', S3_NST_PAYLOAD, ToHex(Content));
  AssertTrue('server data opens', S.Open(UnHex(S3_SERVER_APP_RECORD), T, Content));
  AssertEquals('server data type', TLS_CT_APPLICATION_DATA, T);
  AssertEquals('server data', S3_CLIENT_APP_PAYLOAD, ToHex(Content));
  AssertTrue('server close_notify opens', S.Open(UnHex(S3_SERVER_ALERT_RECORD), T, Content));
  AssertEquals('alert type', TLS_CT_ALERT, T);
  AssertEquals('close_notify', '0100', ToHex(Content));
  { the client's record opened with the server's keys fails }
  C := Prot(tcsAes128GcmSha256, S3_SERVER_AP_KEY, S3_SERVER_AP_IV);
  AssertFalse('wrong direction', C.Open(UnHex(S3_CLIENT_APP_RECORD), T, Content));
end;

procedure TTls13RecordTests.TestRoundTrip_EverySuite;
var
  Suite: TTls13CipherSuite;
  R: TTestBytes;
  Key, IV, Data, Rec, Got: string;
  Tx, Rx: TTls13RecordProtection;
  Pad, I: Int;
  T: Byte;
begin
  R := TTestBytes.Create(84481);
  for Suite := Low(TTls13CipherSuite) to High(TTls13CipherSuite) do
  begin
    Key := R.Bytes(TlsCipherSuiteKeyLength(Suite));
    IV := R.Bytes(12);
    Tx := TTls13RecordProtection.CreateFromKey(Suite, Key, IV);
    Rx := TTls13RecordProtection.CreateFromKey(Suite, Key, IV);
    for I := 0 to 5 do
    begin
      case I of
        0: Data := '';
        1: Data := 'x';
        2: Data := R.Bytes(100);
        3: Data := R.Bytes(TLS_MAX_PLAINTEXT);
        4: Data := R.Bytes(1000) + DupeString(Chr(0), 7);
      else
        Data := R.Bytes(333);
      end;
      Pad := 0;
      if I = 2 then
        Pad := 17;
      if I = 5 then
        Pad := TLS_MAX_PLAINTEXT - 333;
      Rec := Tx.Seal(TLS_CT_APPLICATION_DATA, Data, Pad);
      AssertEquals(TlsCipherSuiteName(Suite) + ' length ' + IntToStr(I),
        5 + Length(Data) + 1 + Pad + 16, Length(Rec));
      AssertEquals('outer type', TLS_CT_APPLICATION_DATA, Byte(Rec[0]));
      AssertEquals('legacy version', '0303', ToHex(Copy(Rec, 1, 2)));
      AssertTrue(TlsCipherSuiteName(Suite) + ' opens ' + IntToStr(I), Rx.Open(Rec, T, Got));
      AssertEquals('type', TLS_CT_APPLICATION_DATA, T);
      AssertEquals(TlsCipherSuiteName(Suite) + ' content ' + IntToStr(I), ToHex(Data), ToHex(Got));
    end;
    AssertTrue('in step', Tx.SequenceNumber = Rx.SequenceNumber);
  end;
end;

procedure TTls13RecordTests.TestTampering_FailsTag;
var
  Suite: TTls13CipherSuite;
  Key, IV, Rec, Bad, Got: string;
  Tx, Rx: TTls13RecordProtection;
  I: Int;
  T: Byte;
begin
  for Suite := Low(TTls13CipherSuite) to High(TTls13CipherSuite) do
  begin
    Key := DupeString(Chr(7), TlsCipherSuiteKeyLength(Suite));
    IV := DupeString(Chr(9), 12);
    Tx := TTls13RecordProtection.CreateFromKey(Suite, Key, IV);
    Rec := Tx.Seal(TLS_CT_APPLICATION_DATA, 'attack at dawn');
    { bytes 3 and 4 are the length, which framing checks first; byte 0 the
      type; every other byte is covered by the tag }
    for I := 1 to Length(Rec) - 1 do
    begin
      if (I = 3) or (I = 4) then
        Continue;
      Bad := Rec;
      Bad[I] := Chr(Byte(Bad[I]) xor $01);
      Rx := TTls13RecordProtection.CreateFromKey(Suite, Key, IV);
      AssertFalse(TlsCipherSuiteName(Suite) + ' byte ' + IntToStr(I), Rx.Open(Bad, T, Got));
      AssertEquals('no content released', '', Got);
    end;
    Rx := TTls13RecordProtection.CreateFromKey(Suite, Key, IV);
    Rx.SetSequenceNumber(1);
    AssertFalse('wrong sequence number', Rx.Open(Rec, T, Got));
    Rx := TTls13RecordProtection.CreateFromKey(Suite, Key, IV);
    AssertFalse('truncated to the header and a short tag',
      Rx.Open(TlsRecordHeader(TLS_CT_APPLICATION_DATA, 16) + Copy(Rec, 5, 16), T, Got));
  end;
end;

procedure TTls13RecordTests.TestRecordSizeLimits;
var
  Tx, Rx: TTls13RecordProtection;
  Gcm: TAesGcm;
  Key, IV, Rec, Got, Inner, Header: string;
  Pos, Alert: Int;
  T: Byte;
begin
  Key := DupeString(Chr(1), 16);
  IV := DupeString(Chr(2), 12);
  Tx := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, Key, IV);
  Alert := -1;
  try
    Tx.Seal(TLS_CT_APPLICATION_DATA, DupeString('a', TLS_MAX_PLAINTEXT + 1));
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('content over 2^14 refused', TLS_ALERT_INTERNAL_ERROR, Alert);
  Alert := -1;
  try
    Tx.Seal(TLS_CT_APPLICATION_DATA, DupeString('a', 100), TLS_MAX_PLAINTEXT);
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('padding past 2^14 + 1 refused', TLS_ALERT_INTERNAL_ERROR, Alert);
  { a peer's record whose inner plaintext is 2^14 + 2 bytes }
  Inner := DupeString('b', TLS_MAX_PLAINTEXT + 1) + Chr(TLS_CT_APPLICATION_DATA);
  Header := TlsRecordHeader(TLS_CT_APPLICATION_DATA, Length(Inner) + 16);
  Gcm := TAesGcm.Create(Key);
  Rec := Header + Gcm.Seal(IV, Header, Inner);
  Rx := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, Key, IV);
  Alert := -1;
  try
    Rx.Open(Rec, T, Got);
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('inner plaintext over 2^14 + 1', TLS_ALERT_RECORD_OVERFLOW, Alert);
  { exactly 2^14 + 1 is fine }
  Inner := DupeString('b', TLS_MAX_PLAINTEXT) + Chr(TLS_CT_APPLICATION_DATA);
  Header := TlsRecordHeader(TLS_CT_APPLICATION_DATA, Length(Inner) + 16);
  Rec := Header + Gcm.Seal(IV, Header, Inner);
  Rx := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, Key, IV);
  AssertTrue('2^14 + 1 opens', Rx.Open(Rec, T, Got));
  AssertEquals('2^14 bytes', TLS_MAX_PLAINTEXT, Length(Got));
  { framing: the limit is checked from the header alone }
  Pos := 0;
  Alert := -1;
  try
    TryTakeRecord(TlsRecordHeader(TLS_CT_APPLICATION_DATA, TLS_MAX_CIPHERTEXT + 1), Pos, Got);
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('fragment over 2^14 + 256', TLS_ALERT_RECORD_OVERFLOW, Alert);
  Pos := 0;
  AssertFalse('2^14 + 256 waits for its fragment',
    TryTakeRecord(TlsRecordHeader(TLS_CT_APPLICATION_DATA, TLS_MAX_CIPHERTEXT), Pos, Got));
  Alert := -1;
  try
    TryTakeRecord(TlsRecordHeader(TLS_CT_HANDSHAKE, TLS_MAX_PLAINTEXT + 1), Pos, Got,
      TLS_MAX_PLAINTEXT);
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('unprotected fragment over 2^14', TLS_ALERT_RECORD_OVERFLOW, Alert);
  Alert := -1;
  try
    TryTakeRecord(TlsRecordHeader(TLS_CT_HANDSHAKE, 0), Pos, Got);
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('empty fragment', TLS_ALERT_DECODE_ERROR, Alert);
end;

procedure TTls13RecordTests.TestInnerPlaintextChecks;
var
  Rx: TTls13RecordProtection;
  C: TChaCha20Poly1305;
  Key, IV, Rec, Got, Header: string;
  Alert: Int;
  T: Byte;
begin
  Key := DupeString(Chr(3), 32);
  IV := DupeString(Chr(4), 12);
  C := TChaCha20Poly1305.Create(Key);
  Header := TlsRecordHeader(TLS_CT_APPLICATION_DATA, 10 + 16);
  Rec := Header + C.Seal(IV, Header, DupeString(Chr(0), 10));
  Rx := TTls13RecordProtection.CreateFromKey(tcsChaCha20Poly1305Sha256, Key, IV);
  Alert := -1;
  try
    Rx.Open(Rec, T, Got);
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('zeros only', TLS_ALERT_UNEXPECTED_MESSAGE, Alert);
  { padding stripped, the type is the last non-zero byte }
  Rec := Header + C.Seal(IV, Header, 'abc' + Chr(TLS_CT_HANDSHAKE) + DupeString(Chr(0), 6));
  Rx := TTls13RecordProtection.CreateFromKey(tcsChaCha20Poly1305Sha256, Key, IV);
  AssertTrue('padded', Rx.Open(Rec, T, Got));
  AssertEquals('type', TLS_CT_HANDSHAKE, T);
  AssertEquals('content', 'abc', Got);
  Rec[0] := Chr(TLS_CT_HANDSHAKE);
  Rx := TTls13RecordProtection.CreateFromKey(tcsChaCha20Poly1305Sha256, Key, IV);
  Alert := -1;
  try
    Rx.Open(Rec, T, Got);
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('outer type handshake', TLS_ALERT_UNEXPECTED_MESSAGE, Alert);
end;

procedure TTls13RecordTests.TestSequenceNumberExhaustion;
var
  Tx, Rx: TTls13RecordProtection;
  Key, IV, Rec, Got: string;
  Alert: Int;
  T: Byte;
begin
  Key := DupeString(Chr(5), 16);
  IV := DupeString(Chr(6), 12);
  Tx := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, Key, IV);
  Rx := TTls13RecordProtection.CreateFromKey(tcsAes128GcmSha256, Key, IV);
  Tx.SetSequenceNumber(High(UInt64) - 1);
  Rx.SetSequenceNumber(High(UInt64) - 1);
  AssertTrue('2^64 - 2', Rx.Open(Tx.Seal(TLS_CT_APPLICATION_DATA, 'a'), T, Got));
  AssertFalse('not yet exhausted', Tx.Exhausted);
  Rec := Tx.Seal(TLS_CT_APPLICATION_DATA, 'b');
  AssertTrue('the last sequence number', Rx.Open(Rec, T, Got));
  AssertEquals('b', 'b', Got);
  AssertTrue('sender exhausted', Tx.Exhausted);
  AssertTrue('receiver exhausted', Rx.Exhausted);
  Alert := -1;
  try
    Tx.Seal(TLS_CT_APPLICATION_DATA, 'c');
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('no wrap on sending', TLS_ALERT_INTERNAL_ERROR, Alert);
  Alert := -1;
  try
    Rx.Open(Rec, T, Got);
  except
    on E: Exception do
      Alert := AlertOf(E);
  end;
  AssertEquals('no wrap on receiving', TLS_ALERT_INTERNAL_ERROR, Alert);
end;

procedure TTls13RecordTests.TestKeyUpdate;
var
  Suite: TTls13CipherSuite;
  Secret, Next, Old, Got: string;
  Hash: THashDigestClass;
  Tx, Rx: TTls13RecordProtection;
  I, J: Int;
  T: Byte;
begin
  for Suite := Low(TTls13CipherSuite) to High(TTls13CipherSuite) do
  begin
    Hash := TlsCipherSuiteHash(Suite);
    if Suite = tcsAes256GcmSha384 then
      Secret := DupeString(Chr($5A), 48)
    else
      Secret := DupeString(Chr($5A), 32);
    Tx := TTls13RecordProtection.Create(Suite, Secret);
    Rx := TTls13RecordProtection.Create(Suite, Secret);
    Tx.Seal(TLS_CT_APPLICATION_DATA, 'x');
    Rx.SetSequenceNumber(1);
    Next := Tls13HkdfExpandLabel(Hash, Secret, 'traffic upd', '', Length(Secret));
    Old := Tx.TrafficSecret;
    Tx.UpdateTrafficSecret();
    AssertEquals(TlsCipherSuiteName(Suite) + ' next secret', ToHex(Next), ToHex(Tx.TrafficSecret));
    AssertEquals('next key', ToHex(Tls13HkdfExpandLabel(Hash, Next, 'key', '',
      TlsCipherSuiteKeyLength(Suite))), ToHex(Tx.Key));
    AssertEquals('next iv', ToHex(Tls13HkdfExpandLabel(Hash, Next, 'iv', '', 12)), ToHex(Tx.IV));
    AssertTrue('sequence reset', Tx.SequenceNumber = 0);
    AssertEquals('the old secret wiped', DupeString('00', Length(Secret)), ToHex(Old));
    Rx.UpdateTrafficSecret();
    for J := 0 to 2 do
    begin
      for I := 0 to 3 do
      begin
        AssertTrue('after update ' + IntToStr(J),
          Rx.Open(Tx.Seal(TLS_CT_APPLICATION_DATA, 'msg' + IntToStr(I)), T, Got));
        AssertEquals('msg' + IntToStr(I), Got);
      end;
      Tx.UpdateTrafficSecret();
      Rx.UpdateTrafficSecret();
    end;
  end;
end;

procedure TTls13RecordTests.TestFraming_ChunkedInput;
var
  Records: TList<string>;
  Stream, Buf, Rec: string;
  Pos, I, N, Next: Int;
  Taken: TList<string>;
  R: TTestBytes;
begin
  Records := TList<string>.Create();
  Records.Add(UnHex(S3_SH_RECORD));
  Records.Add(UnHex(S3_SERVER_HS_RECORD));
  Records.Add(UnHex(S3_NST_RECORD));
  Records.Add(UnHex(S3_SERVER_APP_RECORD));
  Records.Add(UnHex(S3_SERVER_ALERT_RECORD));
  Stream := '';
  for I := 0 to Records.Count - 1 do
    Stream := Stream + Records[I];
  { one byte at a time }
  Taken := TList<string>.Create();
  Buf := '';
  Pos := 0;
  for I := 0 to Length(Stream) - 1 do
  begin
    Buf := Buf + Copy(Stream, I, 1);
    while TryTakeRecord(Buf, Pos, Rec) do
      Taken.Add(Rec);
  end;
  AssertEquals('byte by byte: all records', Records.Count, Taken.Count);
  for I := 0 to Records.Count - 1 do
    AssertEquals('record ' + IntToStr(I), ToHex(Records[I]), ToHex(Taken[I]));
  AssertEquals('nothing left', Length(Buf), Pos);
  { random pieces }
  R := TTestBytes.Create(5);
  for N := 0 to 19 do
  begin
    Taken := TList<string>.Create();
    Buf := '';
    Pos := 0;
    I := 0;
    while I < Length(Stream) do
    begin
      Next := I + 1 + R.Below(400);
      if Next > Length(Stream) then
        Next := Length(Stream);
      Buf := Buf + Copy(Stream, I, Next - I);
      I := Next;
      while TryTakeRecord(Buf, Pos, Rec) do
        Taken.Add(Rec);
    end;
    AssertEquals('pieces: all records', Records.Count, Taken.Count);
    for I := 0 to Records.Count - 1 do
      AssertEquals('pieces, record ' + IntToStr(I), ToHex(Records[I]), ToHex(Taken[I]));
  end;
end;

procedure TTls13RecordTests.TestPlaintextRecords;
var
  Data, Recs: string;
begin
  AssertEquals('RFC 8448 ClientHello record', S3_CH_RECORD,
    ToHex(TlsPlaintextRecords(TLS_CT_HANDSHAKE, UnHex(S3_CLIENT_HELLO), $0301)));
  Data := DupeString('z', 40000);
  Recs := TlsPlaintextRecords(TLS_CT_HANDSHAKE, Data);
  AssertEquals('three records', 40000 + 15, Length(Recs));
  AssertEquals('first header', '1603034000', ToHex(Copy(Recs, 0, 5)));
  AssertEquals('second header', '1603034000', ToHex(Copy(Recs, 5 + 16384, 5)));
  AssertEquals('third header', '1603031c40', ToHex(Copy(Recs, 10 + 32768, 5)));
end;

initialization
  RegisterTest(TTls13RecordTests);

end.
