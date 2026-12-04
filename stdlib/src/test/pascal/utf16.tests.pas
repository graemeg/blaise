{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Encoding.Utf16.  Self-registers via the initialization section. }

unit Utf16.Tests;

interface

uses
  blaise.testing, Encoding.Utf16;

type
  TUtf16Tests = class(TTestCase)
  published
    procedure TestDecode_Ascii;
    procedure TestDecode_Empty;
    procedure TestDecode_TwoAndThreeByteUtf8;
    procedure TestDecode_SurrogatePair;
    procedure TestDecode_UnpairedSurrogates_Replaced;
    procedure TestEncode_KnownVectors;
    procedure TestEncode_MalformedUtf8_Replaced;
    procedure TestRoundTrip;
  end;

implementation

{ A string of raw bytes.  A #N literal is a Unicode code point, UTF-8
  encoded, so #$E9 is two bytes; Chr(N) is the one byte N. }
function Bytes(const A: array of Int): string;
var
  I: Int;
begin
  Result := '';
  for I := 0 to High(A) do
    Result := Result + Chr(A[I]);
end;

{ Decode the UTF-16LE bytes held in a string }
function FromLE(const ABytes: string): string;
begin
  Result := Utf16Decode(Pointer(ABytes), Length(ABytes) div 2);
end;

procedure TUtf16Tests.TestDecode_Ascii;
begin
  AssertEquals('Hi', 'Hi', FromLE(Bytes([72, 0, 105, 0])));
end;

procedure TUtf16Tests.TestDecode_Empty;
begin
  AssertEquals('no units', '', Utf16Decode(nil, 0));
end;

procedure TUtf16Tests.TestDecode_TwoAndThreeByteUtf8;
begin
  { U+00E9 e-acute, U+20AC euro sign }
  AssertEquals('e-acute', Bytes([$C3, $A9]), FromLE(Bytes([$E9, $00])));
  AssertEquals('euro', Bytes([$E2, $82, $AC]), FromLE(Bytes([$AC, $20])));
end;

procedure TUtf16Tests.TestDecode_SurrogatePair;
begin
  { U+1F600 is D83D DE00 }
  AssertEquals('U+1F600', Bytes([$F0, $9F, $98, $80]), FromLE(Bytes([$3D, $D8, $00, $DE])));
end;

procedure TUtf16Tests.TestDecode_UnpairedSurrogates_Replaced;
begin
  { a lone high surrogate before 'A', and a lone low surrogate }
  AssertEquals('lone high', Bytes([$EF, $BF, $BD, 65]), FromLE(Bytes([$3D, $D8, 65, 0])));
  AssertEquals('lone low', Bytes([65, $EF, $BF, $BD]), FromLE(Bytes([65, 0, $00, $DE])));
  AssertEquals('high at end', Bytes([$EF, $BF, $BD]), FromLE(Bytes([$3D, $D8])));
end;

procedure TUtf16Tests.TestEncode_KnownVectors;
begin
  AssertEquals('ascii', Bytes([72, 0, 105, 0]), Utf16Encode('Hi'));
  AssertEquals('euro', Bytes([$AC, $20]), Utf16Encode(Bytes([$E2, $82, $AC])));
  AssertEquals('U+1F600', Bytes([$3D, $D8, $00, $DE]), Utf16Encode(Bytes([$F0, $9F, $98, $80])));
  AssertEquals('empty', '', Utf16Encode(''));
end;

procedure TUtf16Tests.TestEncode_MalformedUtf8_Replaced;
begin
  { a stray continuation byte, and a truncated two-byte sequence }
  AssertEquals('stray', Bytes([$FD, $FF, 65, 0]), Utf16Encode(Bytes([$80, 65])));
  AssertEquals('truncated', Bytes([$FD, $FF]), Utf16Encode(Bytes([$C3])));
end;

procedure TUtf16Tests.TestRoundTrip;
const
  { #N is a Unicode code point, so this is UTF-8 }
  S = 'caf'#$E9' '#$20AC'5 '#$1F600;
begin
  AssertEquals('round trip', S, FromLE(Utf16Encode(S)));
end;

initialization
  RegisterTest(TUtf16Tests);

end.
