{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Blaise stdlib - UTF-16 conversion.

  Blaise strings are UTF-8, and the language has no UTF-16 string type.  UTF-16
  still appears at boundaries: the wide-character APIs of Windows, file
  formats, and the memory of programs written in languages whose strings are
  UTF-16 (a debugger reading an FPC UnicodeString, for one).  These routines
  convert at that boundary, in little-endian byte order, the order of every
  target Blaise supports.

  Malformed input is replaced, never rejected: an unpaired surrogate (decode)
  or an invalid UTF-8 sequence (encode) becomes U+FFFD, the Unicode
  replacement character, so a conversion of damaged data still shows where the
  damage is. }

unit Encoding.Utf16;

interface

{ Decode AUnitCount little-endian UTF-16 code units at AData to a UTF-8
  string.  Surrogate pairs combine into one code point. }
function Utf16Decode(AData: Pointer; AUnitCount: Int): string;

{ Encode the UTF-8 string S as little-endian UTF-16; the result holds two
  bytes per code unit. }
function Utf16Encode(const S: string): string;

implementation

uses
  StrUtils;

const
  REPLACEMENT_CHAR = $FFFD;

function Utf16Decode(AData: Pointer; AUnitCount: Int): string;
var
  P: PChar;
  SB: TStringBuilder;
  I: Int;
  U, Lo: Int;

  function UnitAt(AIdx: Int): Int;
  begin
    Result := P[AIdx * 2] or (P[AIdx * 2 + 1] shl 8);
  end;

begin
  Result := '';
  if (AData = nil) or (AUnitCount <= 0) then
    Exit;
  P := PChar(AData);
  SB := TStringBuilder.Create();
  I := 0;
  while I < AUnitCount do
  begin
    U := UnitAt(I);
    Inc(I);
    if (U >= $D800) and (U <= $DBFF) then
    begin
      { a high surrogate needs a low one next; otherwise it stands alone }
      if I < AUnitCount then
        Lo := UnitAt(I)
      else
        Lo := 0;
      if (Lo >= $DC00) and (Lo <= $DFFF) then
      begin
        Inc(I);
        U := $10000 + ((U - $D800) shl 10) + (Lo - $DC00);
      end
      else
        U := REPLACEMENT_CHAR;
    end
    else if (U >= $DC00) and (U <= $DFFF) then
      U := REPLACEMENT_CHAR;
    SB.Append(CodePointToString(U));
  end;
  Result := SB.ToString();
end;

procedure AppendUnit(SB: TStringBuilder; AUnit: Int);
begin
  SB.AppendByte(AUnit and $FF);
  SB.AppendByte((AUnit shr 8) and $FF);
end;

{ The code point of the UTF-8 sequence at S[AIdx], advancing AIdx past it.
  A malformed sequence yields U+FFFD and advances one byte. }
function NextCodePoint(const S: string; var AIdx: Int): Int;
var
  B, Need, I, C: Int;
begin
  B := S[AIdx];
  if B < $80 then
  begin
    Inc(AIdx);
    Exit(B);
  end;
  if (B and $E0) = $C0 then
  begin
    Need := 1;
    Result := B and $1F;
  end
  else if (B and $F0) = $E0 then
  begin
    Need := 2;
    Result := B and $0F;
  end
  else if (B and $F8) = $F0 then
  begin
    Need := 3;
    Result := B and $07;
  end
  else
  begin
    Inc(AIdx);
    Exit(REPLACEMENT_CHAR);
  end;
  { a sequence cut short by the end of the string }
  if AIdx + Need > Length(S) - 1 then
  begin
    Inc(AIdx);
    Exit(REPLACEMENT_CHAR);
  end;
  for I := 1 to Need do
  begin
    C := S[AIdx + I];
    if (C and $C0) <> $80 then
    begin
      Inc(AIdx);
      Exit(REPLACEMENT_CHAR);
    end;
    Result := (Result shl 6) or (C and $3F);
  end;
  Inc(AIdx, Need + 1);
  { overlong forms, surrogates and values past U+10FFFF are not code points }
  if ((Need = 1) and (Result < $80)) or ((Need = 2) and (Result < $800)) or
     ((Need = 3) and (Result < $10000)) or
     ((Result >= $D800) and (Result <= $DFFF)) or (Result > $10FFFF) then
    Result := REPLACEMENT_CHAR;
end;

function Utf16Encode(const S: string): string;
var
  SB: TStringBuilder;
  I, CP: Int;
begin
  SB := TStringBuilder.Create();
  I := 0;
  while I < Length(S) do
  begin
    CP := NextCodePoint(S, I);
    if CP >= $10000 then
    begin
      CP := CP - $10000;
      AppendUnit(SB, $D800 + (CP shr 10));
      AppendUnit(SB, $DC00 + (CP and $3FF));
    end
    else
      AppendUnit(SB, CP);
  end;
  Result := SB.ToString();
end;

end.
