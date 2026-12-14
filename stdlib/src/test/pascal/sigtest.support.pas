{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Helpers shared by the signature tests (Rsa.Tests, Ed25519.Tests,
  Ecdsa.Tests): reading the Wycheproof case strings of the Wycheproof.*
  units, and flipping a bit for negative tests. }

unit SigTest.Support;

interface

uses
  SysUtils, CipherTest.Support;

type
  { One Wycheproof case: 'group:tcId:result:msg:sig'. }
  TWycheproofCase = record
    Group: Int;
    TcId: Int;
    { 'v' valid, 'i' invalid, 'a' acceptable (either outcome) }
    Outcome: string;
    Msg: string;
    Sig: string;
  end;

{ Splits ACase (see Wycheproof.Rsa) into its fields, msg and sig as bytes. }
function ParseWycheproofCase(const ACase: string): TWycheproofCase;

{ The text of AText before (APart = 0) or after (APart = 1) its first ':'. }
function SplitColon(const AText: string; APart: Int): string;

{ S with bit ABit (0 = least significant bit of byte 0) inverted. }
function FlipBit(const S: string; ABit: Int): string;

implementation

function SplitColon(const AText: string; APart: Int): string;
var
  P: Int;
begin
  P := Pos(':', AText);
  if P < 0 then
    raise Exception.Create('no colon in ' + AText);
  if APart = 0 then
    Result := Copy(AText, 0, P)
  else
    Result := Copy(AText, P + 1, Length(AText) - P - 1);
end;

function ParseWycheproofCase(const ACase: string): TWycheproofCase;
var
  Rest: string;
begin
  Rest := ACase;
  Result.Group := StrToInt(SplitColon(Rest, 0));
  Rest := SplitColon(Rest, 1);
  Result.TcId := StrToInt(SplitColon(Rest, 0));
  Rest := SplitColon(Rest, 1);
  Result.Outcome := SplitColon(Rest, 0);
  Rest := SplitColon(Rest, 1);
  Result.Msg := UnHex(SplitColon(Rest, 0));
  Result.Sig := UnHex(SplitColon(Rest, 1));
end;

function FlipBit(const S: string; ABit: Int): string;
var
  I: Int;
begin
  Result := Copy(S, 0, Length(S));
  I := ABit div 8;
  Result[I] := Byte(Byte(Result[I]) xor (1 shl (ABit mod 8)));
end;

end.
