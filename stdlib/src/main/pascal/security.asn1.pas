{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Asn1 - a strict decoder for DER (ITU-T X.690, the Distinguished
  Encoding Rules), the encoding of X.509 certificates.  It only reads, and
  only the types certificates use.

  A DER value is a TLV: an identifier (tag) octet, a length, and that many
  content octets.  TAsn1Reader is a cursor over a region of a byte string;
  a node records where a TLV lies (offsets into the original bytes, 0-based)
  without copying it, and Enter gives a reader over a constructed node's
  content:

    R := TAsn1Reader.Create(Der);
    Cert := R.ReadSequence();            // Certificate ::= SEQUENCE {
    R.ExpectEnd();                       //   nothing may follow it
    Tbs := Cert.ReadSequence();          //   tbsCertificate ...
    if Tbs.TryReadExplicit(0, V) then    //   version [0] EXPLICIT INTEGER
      Version := V.ReadSmallInt();

  Every read is bounds-checked, and anything that is not DER raises
  EAsn1Error: the input is attacker-controlled (a server's certificate
  chain), so the decoder fails closed:

    * definite lengths only (no indefinite form), in the fewest octets
      (X.690 10.1), at most four of them;
    * a length never reaches past the enclosing value; ExpectEnd and
      DerTopLevel reject trailing bytes;
    * low tag numbers only (X.509 never uses the high tag number form);
    * BOOLEAN is 00 or FF (X.690 11.1); INTEGER in the fewest octets (8.3.2);
      BIT STRING unused bits 0..7 and zero (11.2.1); NULL empty;
      OBJECT IDENTIFIER arcs minimal and at most 63 bits;
    * times as RFC 5280 4.1.2.5 profiles them: UTCTime YYMMDDHHMMSSZ (YY
      under 50 is 20YY) and GeneralizedTime YYYYMMDDHHMMSSZ, seconds
      present, no fraction, always Z, every field in range;
    * nesting deeper than ASN1_MAX_DEPTH is refused.  Parsing is linear
      in the input, so the number of nodes is bounded by its length.

  Times are returned as Unix seconds (UTC, signed Int64), the unit the
  certificate validator compares in. }

unit Security.Asn1;

interface

uses
  SysUtils;

type
  { Raised for anything that is not valid DER, or not the type expected. }
  EAsn1Error = class(Exception);

const
  { Universal tags, as their identifier octets (constructed ones include
    the $20 bit). }
  ASN1_BOOLEAN = $01;
  ASN1_INTEGER = $02;
  ASN1_BIT_STRING = $03;
  ASN1_OCTET_STRING = $04;
  ASN1_NULL = $05;
  ASN1_OID = $06;
  ASN1_ENUMERATED = $0A;
  ASN1_UTF8_STRING = $0C;
  ASN1_NUMERIC_STRING = $12;
  ASN1_PRINTABLE_STRING = $13;
  ASN1_TELETEX_STRING = $14;
  ASN1_IA5_STRING = $16;
  ASN1_UTC_TIME = $17;
  ASN1_GENERALIZED_TIME = $18;
  ASN1_VISIBLE_STRING = $1A;
  ASN1_UNIVERSAL_STRING = $1C;
  ASN1_BMP_STRING = $1E;
  ASN1_SEQUENCE = $30;
  ASN1_SET = $31;

  { Identifier octet bits }
  ASN1_CONSTRUCTED = $20;
  ASN1_CONTEXT_SPECIFIC = $80;

  { The deepest nesting a reader accepts.  A certificate needs about 10. }
  ASN1_MAX_DEPTH = 32;

type
  { Where one TLV lies in the bytes a reader was created over. }
  TAsn1Node = record
    Tag: Int;          { the identifier octet }
    Offset: Int;       { of the identifier octet }
    HeaderLen: Int;    { identifier plus length octets }
    ContentOff: Int;   { of the first content octet }
    ContentLen: Int;
    function Constructed: Boolean;
    function TotalLen: Int;
  end;

  TAsn1Reader = class
  private
    FData: string;
    FPos: Int;
    FEnd: Int;
    FDepth: Int;
    procedure Error(const AMsg: string);
    function TagName(ATag: Int): string;
  public
    { A reader over all of AData, at depth 0. }
    constructor Create(const AData: string);
    { A reader over AData[AOffset .. AOffset + ALength - 1], at ADepth. }
    constructor CreateRegion(const AData: string; AOffset, ALength, ADepth: Int);

    function AtEnd: Boolean;
    { The next identifier octet, or -1 at the end. }
    function PeekTag: Int;
    { Raises unless every byte has been read. }
    procedure ExpectEnd;

    { The next TLV, whatever its tag. }
    function ReadNode: TAsn1Node;
    { The next TLV; raises unless its identifier octet is ATag. }
    function ReadTagged(ATag: Int): TAsn1Node;
    { A reader over a constructed node's content, one level deeper. }
    function Enter(const ANode: TAsn1Node): TAsn1Reader;
    function ReadSequence: TAsn1Reader;
    function ReadSet: TAsn1Reader;
    { [ANumber] EXPLICIT: a reader over the tagged value. }
    function ReadExplicit(ANumber: Int): TAsn1Reader;
    { The same, when the next tag is [ANumber] constructed; False (and
      nothing read) otherwise. }
    function TryReadExplicit(ANumber: Int; out AReader: TAsn1Reader): Boolean;

    function ReadBoolean: Boolean;
    { The INTEGER's two's-complement content octets, minimal. }
    function ReadIntegerBytes: string;
    { An INTEGER that fits in an Int64. }
    function ReadSmallInt: Int64;
    { A BIT STRING's octets, and how many bits of the last are unused. }
    function ReadBitString(out AUnusedBits: Int): string;
    { A BIT STRING that must be whole octets (keys, signatures). }
    function ReadBitStringBytes: string;
    function ReadOctetString: string;
    procedure ReadNull;
    { An OBJECT IDENTIFIER in dotted form, e.g. '2.5.29.19'. }
    function ReadOid: string;
    { A UTCTime or GeneralizedTime, as Unix seconds. }
    function ReadTime: Int64;
    { Any of the character string types, as UTF-8 (BMPString and
      UniversalString converted, TeletexString passed through). }
    function ReadString: string;

    { The content octets, and the whole TLV, of a node read from this
      reader (or any reader over the same bytes). }
    function Content(const ANode: TAsn1Node): string;
    function NodeBytes(const ANode: TAsn1Node): string;

    property Data: string read FData;
    property Position: Int read FPos;
    property Depth: Int read FDepth;
  end;

{ The single TLV that AData consists of; raises if it is not exactly one. }
function DerTopLevel(const AData: string): TAsn1Node;

{ The identifier octet of context-specific tag [ANumber] (0..30). }
function Asn1Context(ANumber: Int; AConstructed: Boolean): Int;

{ Content decoders, for implicitly tagged values and for re-use. }
function DecodeBooleanContent(const AContent: string): Boolean;
procedure CheckIntegerContent(const AContent: string);
function DecodeSmallIntContent(const AContent: string): Int64;
function DecodeOidContent(const AContent: string): string;
function DecodeBitStringContent(const AContent: string; out AUnusedBits: Int): string;
function DecodeUtcTime(const AContent: string): Int64;
function DecodeGeneralizedTime(const AContent: string): Int64;

{ Seconds since 1970-01-01T00:00:00Z of a proleptic Gregorian UTC time. }
function UnixFromCivil(AYear, AMonth, ADay, AHour, AMinute, ASecond: Int): Int64;

implementation

{ TAsn1Node }

function TAsn1Node.Constructed: Boolean;
begin
  Result := (Tag and ASN1_CONSTRUCTED) <> 0;
end;

function TAsn1Node.TotalLen: Int;
begin
  Result := HeaderLen + ContentLen;
end;

{ Helpers }

procedure Fail(const AMsg: string);
begin
  raise EAsn1Error.Create('DER: ' + AMsg);
end;

function Asn1Context(ANumber: Int; AConstructed: Boolean): Int;
begin
  if (ANumber < 0) or (ANumber > 30) then
    Fail(Format('context tag [%d] is out of range', [ANumber]));
  Result := ASN1_CONTEXT_SPECIFIC or ANumber;
  if AConstructed then
    Result := Result or ASN1_CONSTRUCTED;
end;

function DecodeBooleanContent(const AContent: string): Boolean;
begin
  if Length(AContent) <> 1 then
    Fail('a BOOLEAN must have one content octet');
  case Byte(AContent[0]) of
    $00: Result := False;
    $FF: Result := True;
  else
    Fail('a DER BOOLEAN is 00 or FF');
  end;
end;

procedure CheckIntegerContent(const AContent: string);
var
  B0, B1: Int;
begin
  if Length(AContent) = 0 then
    Fail('an INTEGER must have content');
  if Length(AContent) > 1 then
  begin
    B0 := Byte(AContent[0]);
    B1 := Byte(AContent[1]);
    if ((B0 = $00) and (B1 < $80)) or ((B0 = $FF) and (B1 >= $80)) then
      Fail('an INTEGER is not in its minimal encoding');
  end;
end;

function DecodeSmallIntContent(const AContent: string): Int64;
var
  I: Int;
begin
  CheckIntegerContent(AContent);
  if Length(AContent) > 8 then
    Fail('an INTEGER is too large');
  if Byte(AContent[0]) >= $80 then
    Result := -1
  else
    Result := 0;
  for I := 0 to Length(AContent) - 1 do
    Result := (Result shl 8) or Int64(Byte(AContent[I]));
end;

function DecodeOidContent(const AContent: string): string;
var
  I, B: Int;
  V: Int64;
  First: Boolean;
  Start: Boolean;
begin
  if Length(AContent) = 0 then
    Fail('an OBJECT IDENTIFIER must have content');
  Result := '';
  V := 0;
  First := True;
  Start := True;
  for I := 0 to Length(AContent) - 1 do
  begin
    B := Byte(AContent[I]);
    if Start and (B = $80) then
      Fail('an OBJECT IDENTIFIER arc is not minimal');
    Start := False;
    if V > (High(Int64) shr 7) then
      Fail('an OBJECT IDENTIFIER arc is too large');
    V := (V shl 7) or Int64(B and $7F);
    if (B and $80) = 0 then
    begin
      if First then
      begin
        if V < 40 then
          Result := '0.' + IntToStr(V)
        else if V < 80 then
          Result := '1.' + IntToStr(V - 40)
        else
          Result := '2.' + IntToStr(V - 80);
        First := False;
      end
      else
        Result := Result + '.' + IntToStr(V);
      V := 0;
      Start := True;
    end;
  end;
  if not Start then
    Fail('an OBJECT IDENTIFIER ends inside an arc');
end;

function DecodeBitStringContent(const AContent: string; out AUnusedBits: Int): string;
var
  Last: Int;
begin
  if Length(AContent) = 0 then
    Fail('a BIT STRING must have its initial octet');
  AUnusedBits := Byte(AContent[0]);
  if AUnusedBits > 7 then
    Fail('a BIT STRING has more than 7 unused bits');
  if (Length(AContent) = 1) and (AUnusedBits <> 0) then
    Fail('an empty BIT STRING has unused bits');
  if AUnusedBits > 0 then
  begin
    Last := Byte(AContent[Length(AContent) - 1]);
    if (Last and ((1 shl AUnusedBits) - 1)) <> 0 then
      Fail('a BIT STRING''s unused bits are not zero');
  end;
  Result := Copy(AContent, 1, Length(AContent) - 1);
end;

function UnixFromCivil(AYear, AMonth, ADay, AHour, AMinute, ASecond: Int): Int64;
var
  Y, Era, Yoe, Doy, Doe, Mp: Int64;
begin
  { days_from_civil, H. Hinnant, "chrono-Compatible Low-Level Date
    Algorithms" }
  Y := AYear;
  if AMonth <= 2 then
    Y := Y - 1;
  if Y >= 0 then
    Era := Y div 400
  else
    Era := (Y - 399) div 400;
  Yoe := Y - Era * 400;
  if AMonth > 2 then
    Mp := AMonth - 3
  else
    Mp := AMonth + 9;
  Doy := (153 * Mp + 2) div 5 + ADay - 1;
  Doe := Yoe * 365 + Yoe div 4 - Yoe div 100 + Doy;
  Result := (Era * 146097 + Doe - 719468) * 86400 +
    Int64(AHour) * 3600 + Int64(AMinute) * 60 + ASecond;
end;

function Digits(const S: string; AFrom, ACount: Int): Int;
var
  I, C: Int;
begin
  Result := 0;
  for I := AFrom to AFrom + ACount - 1 do
  begin
    C := Byte(S[I]);
    if (C < Ord('0')) or (C > Ord('9')) then
      Fail('a time has a non-digit');
    Result := Result * 10 + (C - Ord('0'));
  end;
end;

function DaysIn(AYear, AMonth: Int): Int;
begin
  case AMonth of
    1, 3, 5, 7, 8, 10, 12: Result := 31;
    4, 6, 9, 11: Result := 30;
  else
    if ((AYear mod 4 = 0) and (AYear mod 100 <> 0)) or (AYear mod 400 = 0) then
      Result := 29
    else
      Result := 28;
  end;
end;

{ MMDDHHMMSSZ from AFrom on, with the year already read. }
function DecodeTimeTail(const S: string; AFrom, AYear: Int): Int64;
var
  Mon, Day, H, M, Sec: Int;
begin
  if Byte(S[Length(S) - 1]) <> Ord('Z') then
    Fail('a time must end in Z (UTC)');
  Mon := Digits(S, AFrom, 2);
  Day := Digits(S, AFrom + 2, 2);
  H := Digits(S, AFrom + 4, 2);
  M := Digits(S, AFrom + 6, 2);
  Sec := Digits(S, AFrom + 8, 2);
  if (Mon < 1) or (Mon > 12) then
    Fail('a time has month ' + IntToStr(Mon));
  if (Day < 1) or (Day > DaysIn(AYear, Mon)) then
    Fail('a time has day ' + IntToStr(Day));
  if (H > 23) or (M > 59) or (Sec > 59) then
    Fail('a time of day is out of range');
  Result := UnixFromCivil(AYear, Mon, Day, H, M, Sec);
end;

function DecodeUtcTime(const AContent: string): Int64;
var
  Y: Int;
begin
  if Length(AContent) <> 13 then
    Fail('a UTCTime must be YYMMDDHHMMSSZ');
  Y := Digits(AContent, 0, 2);
  if Y >= 50 then
    Y := Y + 1900
  else
    Y := Y + 2000;
  Result := DecodeTimeTail(AContent, 2, Y);
end;

function DecodeGeneralizedTime(const AContent: string): Int64;
begin
  if Length(AContent) <> 15 then
    Fail('a GeneralizedTime must be YYYYMMDDHHMMSSZ');
  Result := DecodeTimeTail(AContent, 4, Digits(AContent, 0, 4));
end;

{ Appends code point ACp to AText as UTF-8. }
procedure AppendUtf8(var AText: string; ACp: Int);
begin
  if (ACp >= $D800) and (ACp <= $DFFF) then
    Fail('a string has a surrogate code point');
  if ACp < $80 then
    AText := AText + Chr(ACp)
  else if ACp < $800 then
    AText := AText + Chr($C0 or (ACp shr 6)) + Chr($80 or (ACp and $3F))
  else if ACp < $10000 then
    AText := AText + Chr($E0 or (ACp shr 12)) + Chr($80 or ((ACp shr 6) and $3F)) +
      Chr($80 or (ACp and $3F))
  else if ACp <= $10FFFF then
    AText := AText + Chr($F0 or (ACp shr 18)) + Chr($80 or ((ACp shr 12) and $3F)) +
      Chr($80 or ((ACp shr 6) and $3F)) + Chr($80 or (ACp and $3F))
  else
    Fail('a string has a code point beyond U+10FFFF');
end;

function IsPrintableChar(C: Int): Boolean;
begin
  { X.680 41.4: A-Z a-z 0-9 space ' ( ) + , - . / : = ? }
  Result := ((C >= Ord('A')) and (C <= Ord('Z'))) or
    ((C >= Ord('a')) and (C <= Ord('z'))) or
    ((C >= Ord('0')) and (C <= Ord('9'))) or
    (C = 32) or (C = 39) or (C = 40) or (C = 41) or (C = 43) or (C = 44) or
    (C = 45) or (C = 46) or (C = 47) or (C = 58) or (C = 61) or (C = 63);
end;

function DecodeStringContent(ATag: Int; const AContent: string): string;
var
  I, C, N: Int;
begin
  N := Length(AContent);
  case ATag of
    ASN1_UTF8_STRING, ASN1_TELETEX_STRING:
      Result := AContent;
    ASN1_PRINTABLE_STRING:
      begin
        for I := 0 to N - 1 do
          if not IsPrintableChar(Byte(AContent[I])) then
            Fail('a PrintableString has a character outside its set');
        Result := AContent;
      end;
    ASN1_NUMERIC_STRING:
      begin
        for I := 0 to N - 1 do
        begin
          C := Byte(AContent[I]);
          if ((C < Ord('0')) or (C > Ord('9'))) and (C <> 32) then
            Fail('a NumericString has a non-digit');
        end;
        Result := AContent;
      end;
    ASN1_IA5_STRING, ASN1_VISIBLE_STRING:
      begin
        for I := 0 to N - 1 do
          if Byte(AContent[I]) > 127 then
            Fail('an IA5String or VisibleString has a byte over 127');
        Result := AContent;
      end;
    ASN1_BMP_STRING:
      begin
        if N mod 2 <> 0 then
          Fail('a BMPString has an odd length');
        Result := '';
        I := 0;
        while I < N do
        begin
          AppendUtf8(Result, Byte(AContent[I]) * 256 + Byte(AContent[I + 1]));
          I := I + 2;
        end;
      end;
    ASN1_UNIVERSAL_STRING:
      begin
        if N mod 4 <> 0 then
          Fail('a UniversalString length is not a multiple of 4');
        Result := '';
        I := 0;
        while I < N do
        begin
          if Byte(AContent[I]) <> 0 then
            Fail('a UniversalString has a code point beyond U+10FFFF');
          AppendUtf8(Result, (Byte(AContent[I + 1]) shl 16) or
            (Byte(AContent[I + 2]) shl 8) or Byte(AContent[I + 3]));
          I := I + 4;
        end;
      end;
  else
    Fail('tag $' + IntToHex(ATag, 2) + ' is not a character string');
  end;
end;

function DerTopLevel(const AData: string): TAsn1Node;
var
  R: TAsn1Reader;
begin
  R := TAsn1Reader.Create(AData);
  Result := R.ReadNode();
  R.ExpectEnd();
end;

{ TAsn1Reader }

constructor TAsn1Reader.Create(const AData: string);
begin
  FData := AData;
  FPos := 0;
  FEnd := Length(AData);
  FDepth := 0;
end;

constructor TAsn1Reader.CreateRegion(const AData: string; AOffset, ALength, ADepth: Int);
begin
  FData := AData;
  if (AOffset < 0) or (ALength < 0) or (AOffset > Length(AData) - ALength) then
    Fail('a region lies outside the data');
  if ADepth > ASN1_MAX_DEPTH then
    Fail(Format('nesting is deeper than %d', [ASN1_MAX_DEPTH]));
  FPos := AOffset;
  FEnd := AOffset + ALength;
  FDepth := ADepth;
end;

procedure TAsn1Reader.Error(const AMsg: string);
begin
  Fail(Format('%s (at offset %d)', [AMsg, FPos]));
end;

function TAsn1Reader.TagName(ATag: Int): string;
begin
  Result := '$' + IntToHex(ATag, 2);
end;

function TAsn1Reader.AtEnd: Boolean;
begin
  Result := FPos >= FEnd;
end;

function TAsn1Reader.PeekTag: Int;
begin
  if FPos >= FEnd then
    Result := -1
  else
    Result := Byte(FData[FPos]);
end;

procedure TAsn1Reader.ExpectEnd;
begin
  if FPos < FEnd then
    Self.Error(Format('%d unexpected trailing bytes', [FEnd - FPos]));
end;

function TAsn1Reader.ReadNode: TAsn1Node;
var
  P, L, N, I, B: Int;
  Len: Int64;
begin
  if FPos >= FEnd then
    Self.Error('unexpected end of data');
  Result.Tag := Byte(FData[FPos]);
  Result.Offset := FPos;
  if (Result.Tag and $1F) = $1F then
    Self.Error('the high tag number form is not supported');
  P := FPos + 1;
  if P >= FEnd then
    Self.Error('a length is missing');
  L := Byte(FData[P]);
  P := P + 1;
  if L < $80 then
    Len := L
  else if L = $80 then
  begin
    Self.Error('indefinite length is not DER');
    Len := 0;
  end
  else
  begin
    N := L and $7F;
    if N > 4 then
      Self.Error('a length has more than 4 octets');
    if N > FEnd - P then
      Self.Error('a length is cut short');
    Len := 0;
    for I := 0 to N - 1 do
    begin
      B := Byte(FData[P + I]);
      if (I = 0) and (B = 0) then
        Self.Error('a length has a leading zero octet');
      Len := (Len shl 8) or Int64(B);
    end;
    if Len < $80 then
      Self.Error('a length under 128 is in the long form');
    P := P + N;
  end;
  if Len > Int64(FEnd - P) then
    Self.Error('a length of ' + IntToStr(Len) + ' reaches past the data');
  Result.HeaderLen := P - FPos;
  Result.ContentOff := P;
  Result.ContentLen := Int(Len);
  FPos := P + Int(Len);
end;

function TAsn1Reader.ReadTagged(ATag: Int): TAsn1Node;
var
  T: Int;
begin
  T := Self.PeekTag();
  if T <> ATag then
  begin
    if T < 0 then
      Self.Error('expected tag ' + Self.TagName(ATag) + ', found the end')
    else
      Self.Error('expected tag ' + Self.TagName(ATag) + ', found ' + Self.TagName(T));
  end;
  Result := Self.ReadNode();
end;

function TAsn1Reader.Enter(const ANode: TAsn1Node): TAsn1Reader;
begin
  if not ANode.Constructed() then
    Self.Error('a primitive value cannot be entered');
  if FDepth + 1 > ASN1_MAX_DEPTH then
    Self.Error(Format('nesting is deeper than %d', [ASN1_MAX_DEPTH]));
  Result := TAsn1Reader.CreateRegion(FData, ANode.ContentOff, ANode.ContentLen, FDepth + 1);
end;

function TAsn1Reader.ReadSequence: TAsn1Reader;
begin
  Result := Self.Enter(Self.ReadTagged(ASN1_SEQUENCE));
end;

function TAsn1Reader.ReadSet: TAsn1Reader;
begin
  Result := Self.Enter(Self.ReadTagged(ASN1_SET));
end;

function TAsn1Reader.ReadExplicit(ANumber: Int): TAsn1Reader;
begin
  Result := Self.Enter(Self.ReadTagged(Asn1Context(ANumber, True)));
end;

function TAsn1Reader.TryReadExplicit(ANumber: Int; out AReader: TAsn1Reader): Boolean;
begin
  AReader := nil;
  Result := Self.PeekTag() = Asn1Context(ANumber, True);
  if Result then
    AReader := Self.ReadExplicit(ANumber);
end;

function TAsn1Reader.Content(const ANode: TAsn1Node): string;
begin
  Result := Copy(FData, ANode.ContentOff, ANode.ContentLen);
end;

function TAsn1Reader.NodeBytes(const ANode: TAsn1Node): string;
begin
  Result := Copy(FData, ANode.Offset, ANode.HeaderLen + ANode.ContentLen);
end;

function TAsn1Reader.ReadBoolean: Boolean;
begin
  Result := DecodeBooleanContent(Self.Content(Self.ReadTagged(ASN1_BOOLEAN)));
end;

function TAsn1Reader.ReadIntegerBytes: string;
begin
  Result := Self.Content(Self.ReadTagged(ASN1_INTEGER));
  CheckIntegerContent(Result);
end;

function TAsn1Reader.ReadSmallInt: Int64;
begin
  Result := DecodeSmallIntContent(Self.Content(Self.ReadTagged(ASN1_INTEGER)));
end;

function TAsn1Reader.ReadBitString(out AUnusedBits: Int): string;
begin
  Result := DecodeBitStringContent(Self.Content(Self.ReadTagged(ASN1_BIT_STRING)),
    AUnusedBits);
end;

function TAsn1Reader.ReadBitStringBytes: string;
var
  Unused: Int;
begin
  Result := Self.ReadBitString(Unused);
  if Unused <> 0 then
    Self.Error('a BIT STRING is not a whole number of octets');
end;

function TAsn1Reader.ReadOctetString: string;
begin
  Result := Self.Content(Self.ReadTagged(ASN1_OCTET_STRING));
end;

procedure TAsn1Reader.ReadNull;
begin
  if Self.ReadTagged(ASN1_NULL).ContentLen <> 0 then
    Self.Error('a NULL has content');
end;

function TAsn1Reader.ReadOid: string;
begin
  Result := DecodeOidContent(Self.Content(Self.ReadTagged(ASN1_OID)));
end;

function TAsn1Reader.ReadTime: Int64;
var
  N: TAsn1Node;
begin
  N := Self.ReadNode();
  if N.Tag = ASN1_UTC_TIME then
    Result := DecodeUtcTime(Self.Content(N))
  else if N.Tag = ASN1_GENERALIZED_TIME then
    Result := DecodeGeneralizedTime(Self.Content(N))
  else
  begin
    Self.Error('expected a UTCTime or GeneralizedTime, found ' + Self.TagName(N.Tag));
    Result := 0;
  end;
end;

function TAsn1Reader.ReadString: string;
var
  N: TAsn1Node;
begin
  N := Self.ReadNode();
  Result := DecodeStringContent(N.Tag, Self.Content(N));
end;

end.
