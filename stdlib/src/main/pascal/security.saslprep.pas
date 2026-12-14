{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.SaslPrep - SASLprep (RFC 4013), the stringprep (RFC 3454) profile
  that SCRAM (RFC 5802) and other SASL mechanisms apply to user names and
  passwords, so that two spellings of the same text derive the same key.

  SASLprep works on UTF-8 text in four steps:

    1. Map: the non-ASCII spaces of RFC 3454 table C.1.2 become U+0020 and
       the characters of table B.1 ("commonly mapped to nothing", such as
       the soft hyphen U+00AD) are removed.  U+200B is in both tables; the
       space mapping wins, as in PostgreSQL.
    2. Normalise to Unicode normalisation form KC.
    3. Prohibit: fail on the characters of tables C.1.2, C.2.1, C.2.2 and
       C.3 to C.9 (control, private-use, non-character, surrogate,
       tagging characters and the like), and on the code points table A.1
       lists as unassigned in Unicode 3.2 (the rule for stored strings,
       which RFC 5802 asks for).
    4. Bidi (RFC 3454 section 6): a string holding a right-to-left
       character (table D.1) must hold no left-to-right one (table D.2),
       and must begin and end with a right-to-left character.

  Stringprep fixes the Unicode version at 3.2, so the normalisation here is
  NFKC over the Unicode 3.2.0 database (Security.SaslPrep.Tables, generated
  by tools/unicode/gen-saslprep-tables.py), not over current Unicode.

  SaslPrepPostgres reproduces PostgreSQL's pg_saslprep (src/common/
  saslprep.c), which libpq and the server use for SCRAM passwords, and which
  departs from RFC 4013 in three ways: it checks steps 3 and 4 on the mapped
  string before it is normalised, not on the result; it fails when mapping
  leaves nothing; and it normalises with current Unicode data, which differs
  from 3.2 for the five CJK compatibility ideographs Unicode Corrigendum #4
  corrected (U+2F868, U+2F874, U+2F91F, U+2F95F, U+2F9BF).  The two agree on
  every string except the few dozen characters those rules separate
  (compatibility ideographs and presentation forms that normalise to a
  combining mark, U+0340 and U+0341).  Security.Scram uses it so that
  verifiers and proofs match PostgreSQL's. }

unit Security.SaslPrep;

interface

{ SASLprep (RFC 4013) of the UTF-8 string AInput, with unassigned code points
  prohibited (stored strings).  Returns False, leaving AOutput empty, when
  AInput is not well-formed UTF-8 or SASLprep rejects it. }
function SaslPrep(const AInput: string; out AOutput: string): Boolean;

{ SASLprep as PostgreSQL's pg_saslprep computes it; see the unit header.
  Returns False, leaving AOutput empty, when AInput is not well-formed UTF-8,
  is empty after mapping, or is rejected. }
function SaslPrepPostgres(const AInput: string; out AOutput: string): Boolean;

{ Unicode normalisation form KC of the UTF-8 string AInput over the Unicode
  3.2.0 database.  Returns False, leaving AOutput empty, when AInput is not
  well-formed UTF-8. }
function NormalizeNfkc32(const AInput: string; out AOutput: string): Boolean;

implementation

uses
  SysUtils, Security.SaslPrep.Tables;

type
  TCodePoints = array of Int;

const
  HangulSBase = $AC00;
  HangulLBase = $1100;
  HangulVBase = $1161;
  HangulTBase = $11A7;
  HangulLCount = 19;
  HangulVCount = 21;
  HangulTCount = 28;
  HangulNCount = 588;      { VCount * TCount }
  HangulSCount = 11172;    { LCount * NCount }

{ ------------------------------------------------------------------ }
{ Table lookups                                                       }
{ ------------------------------------------------------------------ }

{ True when ACp lies in one of the ranges of ATable, a sorted list of
  lo, hi pairs. }
function InRanges(const ATable: array of UInt32; ACp: Int): Boolean;
var
  Lo, Hi, Mid: Int;
begin
  Lo := 0;
  Hi := Length(ATable) div 2 - 1;
  while Lo <= Hi do
  begin
    Mid := (Lo + Hi) div 2;
    if ACp < Int(ATable[2 * Mid]) then
      Hi := Mid - 1
    else if ACp > Int(ATable[2 * Mid + 1]) then
      Lo := Mid + 1
    else
      Exit(True);
  end;
  Result := False;
end;

function CombiningClassOf(ACp: Int): Int;
var
  Lo, Hi, Mid, Key: Int;
begin
  Lo := 0;
  Hi := High(CombiningClass);
  while Lo <= Hi do
  begin
    Mid := (Lo + Hi) div 2;
    Key := Int(CombiningClass[Mid] shr 8);
    if ACp < Key then
      Hi := Mid - 1
    else if ACp > Key then
      Lo := Mid + 1
    else
      Exit(Int(CombiningClass[Mid] and $FF));
  end;
  Result := 0;
end;

{ The index of ACp's entry in Decomposition, or -1. }
function DecompositionIndex(ACp: Int): Int;
var
  Lo, Hi, Mid, Key: Int;
begin
  Lo := 0;
  Hi := High(Decomposition);
  while Lo <= Hi do
  begin
    Mid := (Lo + Hi) div 2;
    Key := Int(Decomposition[Mid] shr 24);
    if ACp < Key then
      Hi := Mid - 1
    else if ACp > Key then
      Lo := Mid + 1
    else
      Exit(Mid);
  end;
  Result := -1;
end;

{ The primary composite of AFirst followed by ASecond, or -1. }
function Compose(AFirst, ASecond: Int): Int;
var
  Lo, Hi, Mid: Int;
  Key, Probe: Int64;
  SIndex: Int;
begin
  { Hangul L + V and LV + T compose algorithmically (Unicode 3.2 section
    3.12). }
  if (AFirst >= HangulLBase) and (AFirst < HangulLBase + HangulLCount) and
    (ASecond >= HangulVBase) and (ASecond < HangulVBase + HangulVCount) then
    Exit(HangulSBase + ((AFirst - HangulLBase) * HangulVCount +
      (ASecond - HangulVBase)) * HangulTCount);
  SIndex := AFirst - HangulSBase;
  if (SIndex >= 0) and (SIndex < HangulSCount) and
    (SIndex mod HangulTCount = 0) and (ASecond > HangulTBase) and
    (ASecond < HangulTBase + HangulTCount) then
    Exit(AFirst + ASecond - HangulTBase);
  Key := (Int64(AFirst) shl 21) or Int64(ASecond);
  Lo := 0;
  Hi := High(CompositionPair);
  while Lo <= Hi do
  begin
    Mid := (Lo + Hi) div 2;
    Probe := CompositionPair[Mid];
    if Key < Probe then
      Hi := Mid - 1
    else if Key > Probe then
      Lo := Mid + 1
    else
      Exit(Int(CompositionResult[Mid]));
  end;
  Result := -1;
end;

{ ------------------------------------------------------------------ }
{ UTF-8                                                               }
{ ------------------------------------------------------------------ }

{ Decodes AInput into ACps (ACount code points).  False when AInput is not
  well-formed UTF-8 (Unicode 3.2 table 3-1B): no overlong forms, no
  surrogates, nothing above U+10FFFF, no truncated or stray bytes. }
function DecodeUtf8(const AInput: string; var ACps: TCodePoints;
  var ACount: Int): Boolean;
var
  I, N, B, Need, Cp, Min, K, C: Int;
begin
  N := Length(AInput);
  SetLength(ACps, N);
  ACount := 0;
  I := 0;
  while I < N do
  begin
    B := Byte(AInput[I]);
    if B < $80 then
    begin
      Need := 0;
      Cp := B;
      Min := 0;
    end
    else if (B and $E0) = $C0 then
    begin
      Need := 1;
      Cp := B and $1F;
      Min := $80;
    end
    else if (B and $F0) = $E0 then
    begin
      Need := 2;
      Cp := B and $0F;
      Min := $800;
    end
    else if (B and $F8) = $F0 then
    begin
      Need := 3;
      Cp := B and $07;
      Min := $10000;
    end
    else
      Exit(False);
    if I + Need > N - 1 then
      Exit(False);
    for K := 1 to Need do
    begin
      C := Byte(AInput[I + K]);
      if (C and $C0) <> $80 then
        Exit(False);
      Cp := (Cp shl 6) or (C and $3F);
    end;
    if (Cp < Min) or (Cp > $10FFFF) or ((Cp >= $D800) and (Cp <= $DFFF)) then
      Exit(False);
    ACps[ACount] := Cp;
    ACount := ACount + 1;
    I := I + Need + 1;
  end;
  Result := True;
end;

function EncodeUtf8(const ACps: TCodePoints; ACount: Int): string;
var
  I, Len, P, Cp: Int;
begin
  Len := 0;
  for I := 0 to ACount - 1 do
  begin
    Cp := ACps[I];
    if Cp < $80 then
      Len := Len + 1
    else if Cp < $800 then
      Len := Len + 2
    else if Cp < $10000 then
      Len := Len + 3
    else
      Len := Len + 4;
  end;
  SetLength(Result, Len);
  P := 0;
  for I := 0 to ACount - 1 do
  begin
    Cp := ACps[I];
    if Cp < $80 then
    begin
      Result[P] := Chr(Cp);
      P := P + 1;
    end
    else if Cp < $800 then
    begin
      Result[P] := Chr($C0 or (Cp shr 6));
      Result[P + 1] := Chr($80 or (Cp and $3F));
      P := P + 2;
    end
    else if Cp < $10000 then
    begin
      Result[P] := Chr($E0 or (Cp shr 12));
      Result[P + 1] := Chr($80 or ((Cp shr 6) and $3F));
      Result[P + 2] := Chr($80 or (Cp and $3F));
      P := P + 3;
    end
    else
    begin
      Result[P] := Chr($F0 or (Cp shr 18));
      Result[P + 1] := Chr($80 or ((Cp shr 12) and $3F));
      Result[P + 2] := Chr($80 or ((Cp shr 6) and $3F));
      Result[P + 3] := Chr($80 or (Cp and $3F));
      P := P + 4;
    end;
  end;
end;

{ ------------------------------------------------------------------ }
{ NFKC over Unicode 3.2                                               }
{ ------------------------------------------------------------------ }

{ Zeroes the code points of a password before its array is released. }
procedure Wipe(var ACps: TCodePoints);
var
  I: Int;
begin
  for I := 0 to Length(ACps) - 1 do
    ACps[I] := 0;
end;

procedure Append(var ACps: TCodePoints; var ACount: Int; ACp: Int);
var
  Grown: TCodePoints;
  I: Int;
begin
  if ACount >= Length(ACps) then
  begin
    { grow by copying, so the old array can be wiped }
    SetLength(Grown, 2 * ACount + 8);
    for I := 0 to ACount - 1 do
      Grown[I] := ACps[I];
    Wipe(ACps);
    ACps := Grown;
  end;
  ACps[ACount] := ACp;
  ACount := ACount + 1;
end;

{ NFKC of ACps[0..ACount-1], in place (Unicode Standard Annex #15):
  full compatibility decomposition, canonical ordering, then canonical
  composition. }
procedure Nfkc(var ACps: TCodePoints; var ACount: Int);
var
  D: TCodePoints;
  N, I, J, Cp, Idx, Off, Len, SIndex, T, Cc: Int;
  StarterPos, Target, LastClass, Composite: Int;
begin
  { Decompose }
  SetLength(D, ACount + 8);
  N := 0;
  for I := 0 to ACount - 1 do
  begin
    Cp := ACps[I];
    SIndex := Cp - HangulSBase;
    if (SIndex >= 0) and (SIndex < HangulSCount) then
    begin
      Append(D, N, HangulLBase + SIndex div HangulNCount);
      Append(D, N, HangulVBase + (SIndex mod HangulNCount) div HangulTCount);
      T := HangulTBase + SIndex mod HangulTCount;
      if T <> HangulTBase then
        Append(D, N, T);
    end
    else
    begin
      Idx := DecompositionIndex(Cp);
      if Idx < 0 then
        Append(D, N, Cp)
      else
      begin
        Off := Int((Decomposition[Idx] shr 5) and $7FFFF);
        Len := Int(Decomposition[Idx] and $1F);
        for J := 0 to Len - 1 do
          Append(D, N, Int(DecompositionData[Off + J]));
      end;
    end;
  end;

  { Canonical ordering: a stable sort of each run of non-starters by
    combining class. }
  for I := 1 to N - 1 do
  begin
    Cp := D[I];
    Cc := CombiningClassOf(Cp);
    if Cc <> 0 then
    begin
      J := I;
      while (J > 0) and (CombiningClassOf(D[J - 1]) > Cc) do
      begin
        D[J] := D[J - 1];
        J := J - 1;
      end;
      D[J] := Cp;
    end;
  end;

  { Canonical composition }
  if N > 0 then
  begin
    StarterPos := 0;
    LastClass := CombiningClassOf(D[0]);
    if LastClass <> 0 then
      LastClass := 256;   { a leading non-starter blocks composition }
    Target := 1;
    for I := 1 to N - 1 do
    begin
      Cp := D[I];
      Cc := CombiningClassOf(Cp);
      Composite := Compose(D[StarterPos], Cp);
      if (Composite >= 0) and ((LastClass < Cc) or (LastClass = 0)) then
      begin
        D[StarterPos] := Composite;
        Continue;
      end;
      if Cc = 0 then
        StarterPos := Target;
      LastClass := Cc;
      D[Target] := Cp;
      Target := Target + 1;
    end;
    N := Target;
  end;
  Wipe(ACps);
  ACps := D;
  ACount := N;
end;

function NormalizeNfkc32(const AInput: string; out AOutput: string): Boolean;
var
  Cps: TCodePoints;
  N: Int;
begin
  AOutput := '';
  N := 0;
  if not DecodeUtf8(AInput, Cps, N) then
  begin
    Wipe(Cps);
    Exit(False);
  end;
  Nfkc(Cps, N);
  AOutput := EncodeUtf8(Cps, N);
  Wipe(Cps);
  Result := True;
end;

{ ------------------------------------------------------------------ }
{ SASLprep                                                            }
{ ------------------------------------------------------------------ }

{ Step 1, in place. }
procedure MapChars(var ACps: TCodePoints; var ACount: Int);
var
  I, N, Cp: Int;
begin
  N := 0;
  for I := 0 to ACount - 1 do
  begin
    Cp := ACps[I];
    if InRanges(NonAsciiSpace, Cp) then
    begin
      ACps[N] := $20;
      N := N + 1;
    end
    else if not InRanges(MappedToNothing, Cp) then
    begin
      ACps[N] := Cp;
      N := N + 1;
    end;
  end;
  ACount := N;
end;

{ Steps 3 and 4: True when ACps passes the prohibition, unassigned and
  bidi checks. }
function PassesChecks(const ACps: TCodePoints; ACount: Int): Boolean;
var
  I, Cp: Int;
  HasRandAL, HasL: Boolean;
begin
  HasRandAL := False;
  HasL := False;
  for I := 0 to ACount - 1 do
  begin
    Cp := ACps[I];
    if InRanges(ProhibitedOutput, Cp) or InRanges(Unassigned, Cp) then
      Exit(False);
    if InRanges(RandALCat, Cp) then
      HasRandAL := True;
    if InRanges(LCat, Cp) then
      HasL := True;
  end;
  if HasRandAL then
  begin
    if HasL then
      Exit(False);
    if not InRanges(RandALCat, ACps[0]) or
      not InRanges(RandALCat, ACps[ACount - 1]) then
      Exit(False);
  end;
  Result := True;
end;

function SaslPrep(const AInput: string; out AOutput: string): Boolean;
var
  Cps: TCodePoints;
  N: Int;
begin
  AOutput := '';
  N := 0;
  if not DecodeUtf8(AInput, Cps, N) then
  begin
    Wipe(Cps);
    Exit(False);
  end;
  try
    MapChars(Cps, N);
    Nfkc(Cps, N);
    if not PassesChecks(Cps, N) then
      Exit(False);
    AOutput := EncodeUtf8(Cps, N);
    Result := True;
  finally
    Wipe(Cps);
  end;
end;

{ The five decompositions Unicode Corrigendum #4 corrected after 3.2, as
  current Unicode data (which PostgreSQL normalises with) has them. }
function Corrigendum4(ACp: Int): Int;
begin
  case ACp of
    $2F868: Result := $36FC;
    $2F874: Result := $5F53;
    $2F91F: Result := $243AB;
    $2F95F: Result := $7AEE;
    $2F9BF: Result := $45D7;
  else
    Result := ACp;
  end;
end;

function SaslPrepPostgres(const AInput: string; out AOutput: string): Boolean;
var
  Cps: TCodePoints;
  N, I: Int;
begin
  AOutput := '';
  N := 0;
  if not DecodeUtf8(AInput, Cps, N) then
  begin
    Wipe(Cps);
    Exit(False);
  end;
  try
    MapChars(Cps, N);
    if N = 0 then
      Exit(False);
    if not PassesChecks(Cps, N) then
      Exit(False);
    for I := 0 to N - 1 do
      Cps[I] := Corrigendum4(Cps[I]);
    Nfkc(Cps, N);
    AOutput := EncodeUtf8(Cps, N);
    Result := True;
  finally
    Wipe(Cps);
  end;
end;

end.
