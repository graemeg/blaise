{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Security.SaslPrep: the RFC 4013 section 3 examples, malformed
  UTF-8, and the generated vectors of SaslPrep.Vectors (NFKC, SASLprep and
  PostgreSQL's pg_saslprep as Python's Unicode 3.2.0 database computes
  them).  Self-registers via the initialization section. }

unit SaslPrep.Tests;

interface

uses
  blaise.testing, SysUtils, StrUtils, Generics.Collections, Security.SaslPrep,
  SaslPrep.Vectors;

type
  TSaslPrepTests = class(TTestCase)
  published
    procedure TestRfc4013Examples;
    procedure TestAsciiUnchanged;
    procedure TestEmptyString;
    procedure TestRejectsMalformedUtf8;
    procedure TestPostgresDeviations;
    procedure TestGeneratedVectors;
  end;

implementation

function HexValue(const AHex: string): Int;
var
  I, C: Int;
begin
  Result := 0;
  for I := 0 to Length(AHex) - 1 do
  begin
    C := Byte(AHex[I]);
    if C <= Ord('9') then
      Result := Result * 16 + C - Ord('0')
    else
      Result := Result * 16 + C - Ord('A') + 10;
  end;
end;

{ The UTF-8 string of a list of upper-case hex code points separated by
  spaces. }
function Cps(const AHex: string): string;
var
  Parts: TList<String>;
  I: Int;
begin
  Result := '';
  Parts := SplitChar(AHex, 32);
  for I := 0 to Parts.Count - 1 do
    if Parts[I] <> '' then
      Result := Result + CodePointToString(HexValue(Parts[I]));
end;

{ 'ok:' and the output as upper-case hex code points, or 'fail'. }
function Shown(AOk: Boolean; const AOutput: string): string;
var
  I: Int;
begin
  if not AOk then
    Exit('fail');
  Result := 'ok:';
  for I := 0 to CodePointLength(AOutput) - 1 do
  begin
    if I > 0 then
      Result := Result + ' ';
    Result := Result + IntToHex(Int64(CodePointAt(AOutput, I)), 1);
  end;
end;

function Prep(const AInput: string): string;
var
  Output: string;
  Ok: Boolean;
begin
  Ok := SaslPrep(AInput, Output);
  Result := Shown(Ok, Output);
end;

function PrepPg(const AInput: string): string;
var
  Output: string;
  Ok: Boolean;
begin
  Ok := SaslPrepPostgres(AInput, Output);
  Result := Shown(Ok, Output);
end;

procedure TSaslPrepTests.TestRfc4013Examples;
begin
  { RFC 4013 section 3, the seven examples. }
  AssertEquals('1 soft hyphen mapped to nothing', 'ok:49 58',
    Prep('I' + Cps('AD') + 'X'));
  AssertEquals('2 no transformation', 'ok:75 73 65 72', Prep('user'));
  AssertEquals('3 case preserved', 'ok:55 53 45 52', Prep('USER'));
  AssertEquals('4 output is NFKC, input in ISO 8859-1', 'ok:61', Prep(Cps('AA')));
  AssertEquals('5 output is NFKC, will match 1', 'ok:49 58', Prep(Cps('2168')));
  AssertEquals('6 prohibited character', 'fail', Prep(Cps('7')));
  AssertEquals('7 bidirectional check', 'fail', Prep(Cps('627 31')));
end;

procedure TSaslPrepTests.TestAsciiUnchanged;
var
  Output: string;
begin
  AssertTrue('printable ASCII passes',
    SaslPrep('pencil !"#$%&''()*+,-./0123456789:;<=>?@[\]^_`|~', Output));
  AssertEquals('printable ASCII unchanged',
    'pencil !"#$%&''()*+,-./0123456789:;<=>?@[\]^_`|~', Output);
  AssertFalse('DEL is prohibited', SaslPrep('a' + Chr($7F), Output));
  AssertEquals('output empty on failure', '', Output);
  AssertFalse('NUL is prohibited', SaslPrep('a' + Chr(0) + 'b', Output));
  AssertEquals('non-ASCII space becomes U+0020', 'ok:61 20 62',
    Prep('a' + Cps('3000') + 'b'));
  AssertEquals('U+200B is both B.1 and C.1.2: space wins', 'ok:61 20 62',
    Prep('a' + Cps('200B') + 'b'));
end;

procedure TSaslPrepTests.TestEmptyString;
var
  Output: string;
begin
  AssertEquals('empty passes RFC 4013', 'ok:', Prep(''));
  AssertEquals('mapped to empty passes RFC 4013', 'ok:', Prep(Cps('AD 200C')));
  (* pg_saslprep: "if (input_size == 0) goto prohibited" after mapping *)
  AssertEquals('empty fails pg_saslprep', 'fail', PrepPg(''));
  AssertEquals('mapped to empty fails pg_saslprep', 'fail', PrepPg(Cps('AD')));
  AssertTrue('NFKC of empty', NormalizeNfkc32('', Output));
  AssertEquals('NFKC of empty is empty', '', Output);
end;

procedure TSaslPrepTests.TestRejectsMalformedUtf8;
var
  Output: string;

  procedure Bad(const AWhat, ABytes: string);
  begin
    AssertFalse(AWhat + ': SaslPrep', SaslPrep(ABytes, Output));
    AssertFalse(AWhat + ': SaslPrepPostgres', SaslPrepPostgres(ABytes, Output));
    AssertFalse(AWhat + ': NormalizeNfkc32', NormalizeNfkc32(ABytes, Output));
  end;

begin
  Bad('stray continuation byte', 'a' + Chr($80));
  Bad('overlong NUL', Chr($C0) + Chr($80));
  Bad('overlong slash', Chr($E0) + Chr($80) + Chr($AF));
  Bad('overlong four-byte', Chr($F0) + Chr($8F) + Chr($BF) + Chr($BF));
  Bad('surrogate U+D800', Chr($ED) + Chr($A0) + Chr($80));
  Bad('above U+10FFFF', Chr($F4) + Chr($90) + Chr($80) + Chr($80));
  Bad('truncated three-byte', 'x' + Chr($E2) + Chr($82));
  Bad('truncated at the end', Chr($C3));
  Bad('lead byte F8', Chr($F8) + Chr($88) + Chr($80) + Chr($80) + Chr($80));
  Bad('lead byte FF', Chr($FF));
  AssertTrue('U+10FFFF is well-formed', NormalizeNfkc32(Cps('10FFFF'), Output));
  AssertFalse('but unassigned, so SaslPrep fails', SaslPrep(Cps('10FFFF'), Output));
end;

procedure TSaslPrepTests.TestPostgresDeviations;
begin
  { pg_saslprep checks the mapped string, before NFKC: U+0340 is
    prohibited (C.8) though it normalises to U+0300, and U+FB1D normalises
    to a string ending in a combining mark that fails RFC 3454's bidi rule
    only after normalisation. }
  AssertEquals('U+0340 RFC 4013', 'ok:300', Prep(Cps('340')));
  AssertEquals('U+0340 pg_saslprep', 'fail', PrepPg(Cps('340')));
  AssertEquals('U+FB1D RFC 4013', 'fail', Prep(Cps('FB1D')));
  AssertEquals('U+FB1D pg_saslprep', 'ok:5D9 5B4', PrepPg(Cps('FB1D')));
  { Unicode Corrigendum #4: Unicode 3.2 maps U+2F868 to U+2136A, current
    Unicode (PostgreSQL) to U+36FC. }
  AssertEquals('U+2F868 RFC 4013', 'ok:2136A', Prep(Cps('2F868')));
  AssertEquals('U+2F868 pg_saslprep', 'ok:36FC', PrepPg(Cps('2F868')));
end;

procedure TSaslPrepTests.TestGeneratedVectors;
var
  Lines, Fields: TList<String>;
  I, Count: Int;
  Input, Output, Expected: string;
  Ok: Boolean;
begin
  Lines := SplitLines(Vectors);
  Count := 0;
  for I := 0 to Lines.Count - 1 do
  begin
    if Lines[I] = '' then
      Continue;
    Fields := SplitChar(Lines[I], Ord('>'));
    AssertEquals('fields in line ' + IntToStr(I), 4, Fields.Count);
    Input := Cps(Fields[0]);

    if Fields[1] <> '*' then
    begin
      Ok := NormalizeNfkc32(Input, Output);
      AssertEquals('NFKC of ' + Fields[0], 'ok:' + Fields[1], Shown(Ok, Output));
    end;

    if Fields[2] = '!' then
      Expected := 'fail'
    else
      Expected := 'ok:' + Fields[2];
    AssertEquals('SASLprep of ' + Fields[0], Expected, Prep(Input));

    if Fields[3] = '!' then
      Expected := 'fail'
    else
      Expected := 'ok:' + Fields[3];
    AssertEquals('pg_saslprep of ' + Fields[0], Expected, PrepPg(Input));
    Count := Count + 1;
  end;
  AssertTrue('vectors read: ' + IntToStr(Count), Count > 3000);
end;

initialization
  RegisterTest(TSaslPrepTests);

end.
