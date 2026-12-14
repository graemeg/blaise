{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.Asn1, the strict DER decoder: hand-built TLV fixtures
  for every type X.509 uses (X.690 section 8 and the DER rules of section
  10 and 11), the RFC 5280 section 4.1.2.5 time profile, and hostile input:
  every truncation of a real certificate, seeded random corruptions, length
  overflows and a nesting bomb.  Self-registers via the initialization
  section. }

unit Asn1.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Security.Asn1;

type
  TAsn1Tests = class(TTestCase)
  published
    procedure TestShortAndLongFormLengths;
    procedure TestRejectsIndefiniteLength;
    procedure TestRejectsNonMinimalLength;
    procedure TestRejectsLengthBeyondData;
    procedure TestRejectsOversizedLengthField;
    procedure TestRejectsHighTagNumber;
    procedure TestRejectsTrailingData;
    procedure TestBooleanIsDerStrict;
    procedure TestIntegerMinimalEncoding;
    procedure TestSmallIntRange;
    procedure TestBitStringUnusedBits;
    procedure TestNull;
    procedure TestOidDecode;
    procedure TestOidRejectsMalformed;
    procedure TestUtcTime;
    procedure TestGeneralizedTime;
    procedure TestTimeRejectsMalformed;
    procedure TestNestedSequenceAndSet;
    procedure TestExplicitAndImplicitTags;
    procedure TestOptionalContextTag;
    procedure TestNestingDepthLimit;
    procedure TestStringTypes;
  end;

  TAsn1FuzzTests = class(TTestCase)
  published
    procedure TestEveryTruncationOfACertificateIsRejected;
    procedure TestRandomCorruptionsFailClosed;
    procedure TestLengthOverflowsAreRejected;
  end;

{ The bytes a hex string spells; spaces are ignored. }
function Unhex(const AHex: string): string;

implementation

const
  LEAF_DER = {$EMBEDSTR '../resources/x509/leaf-rsa.der'};

function Unhex(const AHex: string): string;
var
  I, N, V, Acc: Int;
  C: Int;
begin
  Result := '';
  N := 0;
  Acc := 0;
  for I := 0 to Length(AHex) - 1 do
  begin
    C := Byte(AHex[I]);
    if (C >= Ord('0')) and (C <= Ord('9')) then
      V := C - Ord('0')
    else if (C >= Ord('a')) and (C <= Ord('f')) then
      V := C - Ord('a') + 10
    else if (C >= Ord('A')) and (C <= Ord('F')) then
      V := C - Ord('A') + 10
    else
      Continue;
    Acc := Acc * 16 + V;
    N := N + 1;
    if N = 2 then
    begin
      Result := Result + Chr(Acc);
      N := 0;
      Acc := 0;
    end;
  end;
end;

{ True when reading the single TLV in AHex with AProc raises EAsn1Error. }
type
  TReadProc = procedure(R: TAsn1Reader);

function Rejects(const AHex: string; AProc: TReadProc): Boolean;
var
  R: TAsn1Reader;
begin
  Result := False;
  try
    R := TAsn1Reader.Create(Unhex(AHex));
    AProc(R);
    R.ExpectEnd();
  except
    on E: EAsn1Error do
      Result := True;
  end;
end;

procedure DoNode(R: TAsn1Reader);
begin
  R.ReadNode();
end;

procedure DoBoolean(R: TAsn1Reader);
begin
  R.ReadBoolean();
end;

procedure DoInteger(R: TAsn1Reader);
begin
  R.ReadIntegerBytes();
end;

procedure DoSmallInt(R: TAsn1Reader);
begin
  R.ReadSmallInt();
end;

procedure DoBitString(R: TAsn1Reader);
var
  Unused: Int;
begin
  R.ReadBitString(Unused);
end;

procedure DoNull(R: TAsn1Reader);
begin
  R.ReadNull();
end;

procedure DoOid(R: TAsn1Reader);
begin
  R.ReadOid();
end;

procedure DoTime(R: TAsn1Reader);
begin
  R.ReadTime();
end;

procedure DoString(R: TAsn1Reader);
begin
  R.ReadString();
end;

procedure DoSequence(R: TAsn1Reader);
var
  S: TAsn1Reader;
begin
  S := R.ReadSequence();
  while not S.AtEnd() do
    S.ReadNode();
end;

{ TAsn1Tests }

procedure TAsn1Tests.TestShortAndLongFormLengths;
var
  R: TAsn1Reader;
  N: TAsn1Node;
  Long: string;
  I: Int;
begin
  R := TAsn1Reader.Create(Unhex('04 03 61 62 63'));
  N := R.ReadNode();
  AssertEquals('tag', ASN1_OCTET_STRING, N.Tag);
  AssertEquals('header', 2, N.HeaderLen);
  AssertEquals('content offset', 2, N.ContentOff);
  AssertEquals('content length', 3, N.ContentLen);
  AssertEquals('content', 'abc', R.Content(N));
  AssertTrue('consumed', R.AtEnd());

  { 200 bytes need the one-byte long form 81 C8 }
  Long := '';
  for I := 0 to 199 do
    Long := Long + 'x';
  R := TAsn1Reader.Create(Unhex('04 81 C8') + Long);
  AssertEquals('long form content', Long, R.ReadOctetString());

  { 300 bytes need two length bytes 82 01 2C }
  Long := Long + Copy(Long, 0, 100);
  R := TAsn1Reader.Create(Unhex('04 82 01 2C') + Long);
  N := R.ReadNode();
  AssertEquals('two-byte header', 4, N.HeaderLen);
  AssertEquals('two-byte length', 300, N.ContentLen);
  AssertEquals('TLV bytes', 304, Length(R.NodeBytes(N)));
end;

procedure TAsn1Tests.TestRejectsIndefiniteLength;
begin
  AssertTrue('indefinite length (X.690 8.1.3.6) is not DER',
    Rejects('30 80 05 00 00 00', @DoNode));
end;

procedure TAsn1Tests.TestRejectsNonMinimalLength;
begin
  AssertTrue('81 05: a length under 128 in long form',
    Rejects('04 81 05 61 62 63 64 65', @DoNode));
  AssertTrue('82 00 80: a leading zero length octet',
    Rejects('04 82 00 80' + DupeString('0', 256), @DoNode));
  AssertTrue('81 00: zero in long form', Rejects('05 81 00', @DoNode));
end;

procedure TAsn1Tests.TestRejectsLengthBeyondData;
begin
  AssertTrue('content shorter than the length', Rejects('04 05 61 62', @DoNode));
  AssertTrue('no length octet', Rejects('04', @DoNode));
  AssertTrue('long form cut short', Rejects('04 82 01', @DoNode));
  AssertTrue('empty input', Rejects('', @DoNode));
end;

procedure TAsn1Tests.TestRejectsOversizedLengthField;
begin
  AssertTrue('five length octets', Rejects('04 85 01 00 00 00 00', @DoNode));
  AssertTrue('the reserved FF length octet', Rejects('04 FF', @DoNode));
  AssertTrue('a 4 GiB length', Rejects('04 84 FF FF FF FF 00', @DoNode));
end;

procedure TAsn1Tests.TestRejectsHighTagNumber;
begin
  AssertTrue('high tag number form (X.690 8.1.2.4) is not used by X.509',
    Rejects('1F 81 00 00', @DoNode));
  AssertTrue('context high tag', Rejects('BF 20 00', @DoNode));
end;

procedure TAsn1Tests.TestRejectsTrailingData;
var
  Raised: Boolean;
begin
  AssertTrue('a byte after the outer TLV', Rejects('30 00 00', @DoSequence));
  Raised := False;
  try
    DerTopLevel(Unhex('30 03 02 01 05 FF'));
  except
    on E: EAsn1Error do
      Raised := True;
  end;
  AssertTrue('DerTopLevel rejects trailing data', Raised);
  AssertEquals('DerTopLevel accepts an exact TLV', 5,
    DerTopLevel(Unhex('30 03 02 01 05')).TotalLen());
  AssertTrue('a SEQUENCE whose content has a partial TLV',
    Rejects('30 03 02 02 05', @DoSequence));
end;

procedure TAsn1Tests.TestBooleanIsDerStrict;
var
  R: TAsn1Reader;
begin
  R := TAsn1Reader.Create(Unhex('01 01 FF 01 01 00'));
  AssertTrue('FF is TRUE', R.ReadBoolean());
  AssertFalse('00 is FALSE', R.ReadBoolean());
  AssertTrue('01 is BER TRUE, not DER (X.690 11.1)', Rejects('01 01 01', @DoBoolean));
  AssertTrue('two content octets', Rejects('01 02 00 00', @DoBoolean));
  AssertTrue('no content octet', Rejects('01 00', @DoBoolean));
  AssertTrue('wrong tag', Rejects('02 01 00', @DoBoolean));
  AssertTrue('constructed BOOLEAN', Rejects('21 03 01 01 FF', @DoBoolean));
end;

procedure TAsn1Tests.TestIntegerMinimalEncoding;
var
  R: TAsn1Reader;
begin
  R := TAsn1Reader.Create(Unhex('02 01 00 02 02 00 80 02 01 FF 02 02 FF 7F'));
  AssertEquals('zero', Unhex('00'), R.ReadIntegerBytes());
  AssertEquals('128 keeps its sign octet', Unhex('00 80'), R.ReadIntegerBytes());
  AssertEquals('-1', Unhex('FF'), R.ReadIntegerBytes());
  AssertEquals('-129', Unhex('FF 7F'), R.ReadIntegerBytes());
  AssertTrue('00 7F is not minimal (X.690 8.3.2)', Rejects('02 02 00 7F', @DoInteger));
  AssertTrue('FF 80 is not minimal', Rejects('02 02 FF 80', @DoInteger));
  AssertTrue('empty INTEGER', Rejects('02 00', @DoInteger));
end;

procedure TAsn1Tests.TestSmallIntRange;
var
  R: TAsn1Reader;
begin
  R := TAsn1Reader.Create(Unhex('02 01 05 02 02 00 FF 02 01 80 ' +
    '02 08 7F FF FF FF FF FF FF FF 02 08 80 00 00 00 00 00 00 00'));
  AssertEquals('5', Int64(5), R.ReadSmallInt());
  AssertEquals('255', Int64(255), R.ReadSmallInt());
  AssertEquals('-128', Int64(-128), R.ReadSmallInt());
  AssertEquals('High(Int64)', High(Int64), R.ReadSmallInt());
  AssertEquals('Low(Int64)', Low(Int64), R.ReadSmallInt());
  AssertTrue('nine octets do not fit', Rejects('02 09 01 00 00 00 00 00 00 00 00', @DoSmallInt));
end;

procedure TAsn1Tests.TestBitStringUnusedBits;
var
  R: TAsn1Reader;
  Unused: Int;
begin
  R := TAsn1Reader.Create(Unhex('03 01 00 03 02 07 80 03 03 00 AB CD'));
  AssertEquals('empty', '', R.ReadBitString(Unused));
  AssertEquals('empty unused', 0, Unused);
  AssertEquals('one bit', Unhex('80'), R.ReadBitString(Unused));
  AssertEquals('seven unused', 7, Unused);
  AssertEquals('whole octets', Unhex('AB CD'), R.ReadBitStringBytes());
  AssertTrue('unused bits must be zero in DER (X.690 11.2.1)', Rejects('03 02 07 81', @DoBitString));
  AssertTrue('unused bits with no octets', Rejects('03 01 01', @DoBitString));
  AssertTrue('eight unused bits', Rejects('03 02 08 00', @DoBitString));
  AssertTrue('no initial octet', Rejects('03 00', @DoBitString));
  R := TAsn1Reader.Create(Unhex('03 02 04 F0'));
  try
    R.ReadBitStringBytes();
    Fail('ReadBitStringBytes accepted a partial octet');
  except
    on E: EAsn1Error do
      ;
  end;
end;

procedure TAsn1Tests.TestNull;
begin
  AssertFalse('05 00', Rejects('05 00', @DoNull));
  AssertTrue('NULL with content', Rejects('05 01 00', @DoNull));
end;

procedure TAsn1Tests.TestOidDecode;
var
  R: TAsn1Reader;
begin
  R := TAsn1Reader.Create(Unhex('06 09 2A 86 48 86 F7 0D 01 01 0B ' +
    '06 03 55 1D 13 06 02 88 37 06 01 00 06 08 2B 06 01 05 05 07 03 01 ' +
    '06 09 0A FF FF FF FF FF FF FF 7F'));
  AssertEquals('sha256WithRSAEncryption', '1.2.840.113549.1.1.11', R.ReadOid());
  AssertEquals('basicConstraints', '2.5.29.19', R.ReadOid());
  AssertEquals('2.999 (X.690 8.19.5 example)', '2.999', R.ReadOid());
  AssertEquals('0.0', '0.0', R.ReadOid());
  AssertEquals('id-kp-serverAuth', '1.3.6.1.5.5.7.3.1', R.ReadOid());
  AssertEquals('a 56-bit arc', '0.10.72057594037927935', R.ReadOid());
end;

procedure TAsn1Tests.TestOidRejectsMalformed;
begin
  AssertTrue('empty OID', Rejects('06 00', @DoOid));
  AssertTrue('last octet has the continuation bit', Rejects('06 02 2A 86', @DoOid));
  AssertTrue('leading 80 octet (X.690 8.19.2)', Rejects('06 03 2A 80 01', @DoOid));
  AssertTrue('an arc beyond 63 bits',
    Rejects('06 0B 2A 81 80 80 80 80 80 80 80 80 00', @DoOid));
end;

procedure TAsn1Tests.TestUtcTime;
var
  R: TAsn1Reader;
begin
  R := TAsn1Reader.Create(Unhex('17 0D') + '250101000000Z' + Unhex('17 0D') +
    '500101000000Z' + Unhex('17 0D') + '491231235959Z' + Unhex('17 0D') +
    '000229123456Z');
  AssertEquals('2025-01-01', Int64(1735689600), R.ReadTime());
  AssertEquals('YY 50 is 1950 (RFC 5280 4.1.2.5.1)', Int64(-631152000), R.ReadTime());
  AssertEquals('YY 49 is 2049', Int64(2524607999), R.ReadTime());
  AssertEquals('2000 is a leap year', Int64(951827696), R.ReadTime());
end;

procedure TAsn1Tests.TestGeneralizedTime;
var
  R: TAsn1Reader;
begin
  R := TAsn1Reader.Create(Unhex('18 0F') + '20550101000000Z' + Unhex('18 0F') +
    '99991231235959Z' + Unhex('18 0F') + '19691231235959Z');
  AssertEquals('2055-01-01', Int64(2682374400), R.ReadTime());
  AssertEquals('9999-12-31', Int64(253402300799), R.ReadTime());
  AssertEquals('before the epoch', Int64(-1), R.ReadTime());
  AssertEquals('UnixFromCivil', Int64(-62135596800), UnixFromCivil(1, 1, 1, 0, 0, 0));
end;

procedure TAsn1Tests.TestTimeRejectsMalformed;
begin
  AssertTrue('UTCTime without seconds', Rejects('17 0B 32 35 30 31 30 31 30 30 30 30 5A', @DoTime));
  AssertTrue('UTCTime with an offset',
    Rejects('17 11' + '3235303130313030303030302B30313030', @DoTime));
  AssertTrue('month 13', Rejects('17 0D' + '3235313330313030303030305A', @DoTime));
  AssertTrue('30 February', Rejects('17 0D' + '3235303233303030303030305A', @DoTime));
  AssertTrue('29 February 2025', Rejects('17 0D' + '3235303232393030303030305A', @DoTime));
  AssertTrue('hour 24', Rejects('17 0D' + '3235303130313234303030305A', @DoTime));
  AssertTrue('second 60', Rejects('17 0D' + '3235303130313030303036305A', @DoTime));
  AssertTrue('day 0', Rejects('17 0D' + '3235303130303030303030305A', @DoTime));
  AssertTrue('a non-digit', Rejects('17 0D' + '32353031303130303030302D5A', @DoTime));
  AssertTrue('GeneralizedTime with a fraction',
    Rejects('18 11' + '32303535303130313030303030302E355A', @DoTime));
  AssertTrue('GeneralizedTime without Z',
    Rejects('18 0E' + '3230353530313031303030303030', @DoTime));
  AssertTrue('not a time', Rejects('04 0D' + '3235303130313030303030305A', @DoTime));
end;

procedure TAsn1Tests.TestNestedSequenceAndSet;
var
  R, S, T: TAsn1Reader;
begin
  (* SEQUENCE { INTEGER 1, SET { OID 2.5.4.3 }, SEQUENCE {} } *)
  R := TAsn1Reader.Create(Unhex('30 0C 02 01 01 31 05 06 03 55 04 03 30 00'));
  S := R.ReadSequence();
  R.ExpectEnd();
  AssertEquals('first', Int64(1), S.ReadSmallInt());
  AssertEquals('peek SET', ASN1_SET, S.PeekTag());
  T := S.ReadSet();
  AssertEquals('in the SET', '2.5.4.3', T.ReadOid());
  T.ExpectEnd();
  T := S.ReadSequence();
  AssertTrue('empty SEQUENCE', T.AtEnd());
  AssertTrue('done', S.AtEnd());
  AssertEquals('no more', -1, S.PeekTag());
  AssertTrue('a primitive cannot be entered', Rejects('04 00', @DoSequence));
end;

procedure TAsn1Tests.TestExplicitAndImplicitTags;
var
  R, E: TAsn1Reader;
  N: TAsn1Node;
begin
  { [0] EXPLICIT INTEGER 2, then [0] IMPLICIT OCTET STRING, then [7] }
  R := TAsn1Reader.Create(Unhex('A0 03 02 01 02 80 02 AB CD 87 04 7F 00 00 01'));
  E := R.ReadExplicit(0);
  AssertEquals('explicit content', Int64(2), E.ReadSmallInt());
  E.ExpectEnd();
  N := R.ReadTagged(Asn1Context(0, False));
  AssertEquals('implicit content', Unhex('AB CD'), R.Content(N));
  N := R.ReadTagged(Asn1Context(7, False));
  AssertEquals('[7] content', Unhex('7F 00 00 01'), R.Content(N));
  AssertEquals('constructed context tag', $A3, Asn1Context(3, True));
end;

procedure TAsn1Tests.TestOptionalContextTag;
var
  R, E: TAsn1Reader;
begin
  R := TAsn1Reader.Create(Unhex('A3 03 02 01 07 02 01 09'));
  AssertTrue('[3] present', R.TryReadExplicit(3, E));
  AssertEquals('[3] content', Int64(7), E.ReadSmallInt());
  AssertFalse('[3] absent the second time', R.TryReadExplicit(3, E));
  AssertEquals('the INTEGER is still there', Int64(9), R.ReadSmallInt());
  AssertFalse('nothing at the end', R.TryReadExplicit(0, E));
end;

{ Recursively walks every node, entering constructed ones. }
procedure Walk(R: TAsn1Reader);
var
  N: TAsn1Node;
begin
  while not R.AtEnd() do
  begin
    N := R.ReadNode();
    if N.Constructed() then
      Walk(R.Enter(N));
  end;
end;

function Nested(ADepth: Int): string;
var
  I: Int;
begin
  Result := Unhex('05 00');
  for I := 1 to ADepth do
    Result := Chr($30) + Chr(Length(Result)) + Result;
end;

procedure TAsn1Tests.TestNestingDepthLimit;
var
  Raised: Boolean;
begin
  Walk(TAsn1Reader.Create(Nested(ASN1_MAX_DEPTH)));
  Raised := False;
  try
    Walk(TAsn1Reader.Create(Nested(ASN1_MAX_DEPTH + 1)));
  except
    on E: EAsn1Error do
      Raised := True;
  end;
  AssertTrue('nesting deeper than ASN1_MAX_DEPTH is rejected', Raised);
end;

procedure TAsn1Tests.TestStringTypes;
var
  R: TAsn1Reader;
begin
  { UTF8String, PrintableString, IA5String, BMPString 'Hi' }
  R := TAsn1Reader.Create(Unhex('0C 02 C3 A9 13 02 41 42 16 01 7A 1E 04 00 48 00 69'));
  AssertEquals('UTF8String', Unhex('C3 A9'), R.ReadString());
  AssertEquals('PrintableString', 'AB', R.ReadString());
  AssertEquals('IA5String', 'z', R.ReadString());
  AssertEquals('BMPString as UTF-8', 'Hi', R.ReadString());
  AssertTrue('PrintableString with @', Rejects('13 01 40', @DoString));
  R := TAsn1Reader.Create(Unhex('16 01 80'));
  try
    R.ReadString();
    Fail('IA5String with a byte over 127');
  except
    on E: EAsn1Error do
      ;
  end;
end;

{ TAsn1FuzzTests }

{ Walk the one TLV AData must be; True when it parsed, False when EAsn1Error was raised.  Any
  other exception escapes and fails the test. }
function Survives(const AData: string): Boolean;
var
  R: TAsn1Reader;
  N: TAsn1Node;
begin
  Result := True;
  try
    R := TAsn1Reader.Create(AData);
    N := R.ReadNode();
    R.ExpectEnd();
    if N.Constructed() then
      Walk(R.Enter(N));
  except
    on E: EAsn1Error do
      Result := False;
  end;
end;

procedure TAsn1FuzzTests.TestEveryTruncationOfACertificateIsRejected;
var
  L: Int;
begin
  AssertTrue('the whole certificate parses', Survives(LEAF_DER));
  for L := 0 to Length(LEAF_DER) - 1 do
    if Survives(Copy(LEAF_DER, 0, L)) then
      Fail(Format('a certificate cut to %d bytes parsed', [L]));
end;

procedure TAsn1FuzzTests.TestRandomCorruptionsFailClosed;
var
  Seed: UInt64;
  I, K, Pos, Parsed: Int;
  Data: string;

  function Next: Int;
  begin
    { xorshift64*, seeded: a reproducible corruption sequence }
    Seed := Seed xor (Seed shr 12);
    Seed := Seed xor (Seed shl 25);
    Seed := Seed xor (Seed shr 27);
    Result := Int((Seed * UInt64($2545F4914F6CDD1D)) shr 33);
  end;

begin
  Seed := UInt64($9E3779B97F4A7C15);
  Parsed := 0;
  for I := 0 to 1999 do
  begin
    Data := LEAF_DER;
    for K := 0 to Next() mod 4 do
    begin
      Pos := Next() mod Length(Data);
      Data[Pos] := Chr(Next() mod 256);
    end;
    if Survives(Data) then
      Parsed := Parsed + 1;
  end;
  { Most corruptions land in key or signature bytes and still parse as DER;
    the point is that none crashed or raised anything but EAsn1Error. }
  AssertTrue('some corruptions still parse', Parsed > 0);
end;

procedure TAsn1FuzzTests.TestLengthOverflowsAreRejected;
begin
  AssertFalse('length 7FFFFFFF', Survives(Unhex('30 84 7F FF FF FF 05 00')));
  AssertFalse('length FFFFFFFF', Survives(Unhex('30 84 FF FF FF FF 05 00')));
  AssertFalse('inner length past the outer', Survives(Unhex('30 04 04 10 00 00')));
  AssertFalse('inner long form past the outer', Survives(Unhex('30 06 04 82 FF FF 00 00')));
end;

initialization
  RegisterTest(TAsn1Tests);
  RegisterTest(TAsn1FuzzTests);
end.
