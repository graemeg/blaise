{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Migration.Tokens;

{ A source as the rules see it: its significant tokens (identifiers,
  keywords, numbers, strings and symbols) with their position and byte
  offset, its compiler directives in a list of their own, its uses clauses,
  and the names it declares.

  The tokens come from the compiler's uPasTokeniser, which evaluates no
  conditional directive: code in every IFDEF branch is seen. }

interface

uses
  SysUtils, Generics.Collections, uPasTokeniser, Migration.Findings;

type
  TSrcToken = class
  public
    Kind: TFpgPasTokenKind;
    Text: string;
    Upper: string;
    Line: Int;
    Col: Int;
    { 0-based byte offset into the source }
    Offset: Int;
    Len: Int;
    function EndOffset: Int;
    { an identifier or a keyword }
    function IsWord: Boolean;
    { a symbol written AText: ';', ':=', '(' }
    function IsSym(const AText: string): Boolean;
    { For a directive: its name in upper case (MODE, IFDEF, I, H) and the
      text after the name, trimmed ('objfpc', '+', '%FPCTARGETOS%'). }
    function DirectiveName: string;
    function DirectiveArg: string;
  end;

  TUsesItem = class
  public
    Name: string;
    Upper: string;
    { code-token indices; LastTok includes an "in 'file'" clause }
    FirstTok: Int;
    LastTok: Int;
  end;

  TUsesClause = class
  public
    UsesTok: Int;
    { the closing ';', or -1 for an unterminated clause }
    SemiTok: Int;
    Items: TList<TUsesItem>;
    constructor Create;
  end;

  TSourceTokens = class
  private
    FSource: string;
    FCode: TList<TSrcToken>;
    FDirectives: TList<TSrcToken>;
    FEof: TSrcToken;
    FDeclared: TDictionary<string, Boolean>;
    FUses: TList<TUsesClause>;
    procedure Tokenise;
    procedure FindUsesClauses;
    procedure FindDeclarations;
    procedure Declare(I: Int);
    function GetTok(I: Int): TSrcToken;
    function IsBlank(AByte: Int): Boolean;
  public
    constructor Create(const ASource: string);
    { the number of code tokens; Tokens[I] past either end is an EOF token }
    function Count: Int;
    property Tokens[I: Int]: TSrcToken read GetTok; default;
    function DirectiveCount: Int;
    function Directive(I: Int): TSrcToken;
    { True when the source declares AUpper as a variable, parameter, field,
      constant, type, enumeration member or routine. }
    function Declares(const AUpper: string): Boolean;
    { True when a uses clause names AName (case-insensitive). }
    function HasUnit(const AName: string): Boolean;
    { True when code token I lies inside a uses clause. }
    function InUses(I: Int): Boolean;
    { The index of the bracket closing the '(' or '[' at I, or -1. }
    function MatchClose(I: Int): Int;
    { The source from the start of token AFirst to the end of token ALast. }
    function SourceText(AFirst, ALast: Int): string;
    { The number of directives starting in [AStart, AEnd). }
    function DirectivesIn(AStart, AEnd: Int): Int;
    { Add to AFinding an edit deleting bytes [AStart, AEnd), with the spaces
      before it (or, when there are none, after it); a line left blank goes
      with its line ending. }
    procedure DeleteSpan(AFinding: TMigrationFinding; AStart, AEnd: Int);
    { Add an edit deleting exactly [AStart, AEnd), and the line too when
      nothing else is left on it. }
    procedure DeleteRaw(AFinding: TMigrationFinding; AStart, AEnd: Int);
    { Add an edit replacing token I with AText. }
    procedure ReplaceTok(AFinding: TMigrationFinding; I: Int;
      const AText: string);
    property Source: string read FSource;
    property UsesClauses: TList<TUsesClause> read FUses;
  end;

implementation

{ ---- TSrcToken ---- }

function TSrcToken.EndOffset: Int;
begin
  Result := Offset + Len;
end;

function TSrcToken.IsWord: Boolean;
begin
  Result := Kind in [fptkIdentifier, fptkKeyword];
end;

function TSrcToken.IsSym(const AText: string): Boolean;
begin
  Result := (Kind = fptkSymbol) and (Text = AText);
end;

(* The text between the directive's opening and its closing brace or paren-star. *)
function DirectiveInner(const AText: string): string;
begin
  if (Length(AText) >= 4) and (OrdAt(AText, 0) = 40) then
    Result := Copy(AText, 3, Length(AText) - 5)
  else if Length(AText) >= 3 then
    Result := Copy(AText, 2, Length(AText) - 3)
  else
    Result := '';
end;

function IsNameByte(B: Int): Boolean;
begin
  Result := ((B >= 65) and (B <= 90)) or ((B >= 97) and (B <= 122)) or
    ((B >= 48) and (B <= 57)) or (B = 95);
end;

function TSrcToken.DirectiveName: string;
var
  Inner: string;
  I: Int;
begin
  Inner := DirectiveInner(Text);
  I := 0;
  while (I < Length(Inner)) and IsNameByte(OrdAt(Inner, I)) do
    Inc(I);
  Result := UpperCase(Copy(Inner, 0, I));
end;

function TSrcToken.DirectiveArg: string;
var
  Inner: string;
  I: Int;
begin
  Inner := DirectiveInner(Text);
  I := 0;
  while (I < Length(Inner)) and IsNameByte(OrdAt(Inner, I)) do
    Inc(I);
  Result := Trim(Copy(Inner, I, Length(Inner) - I));
end;

{ ---- TUsesClause ---- }

constructor TUsesClause.Create;
begin
  inherited Create();
  Items := TList<TUsesItem>.Create();
  SemiTok := -1;
end;

{ ---- TSourceTokens ---- }

constructor TSourceTokens.Create(const ASource: string);
begin
  inherited Create();
  FSource := ASource;
  FCode := TList<TSrcToken>.Create();
  FDirectives := TList<TSrcToken>.Create();
  FDeclared := TDictionary<string, Boolean>.Create();
  FUses := TList<TUsesClause>.Create();
  Self.Tokenise();
  Self.FindUsesClauses();
  Self.FindDeclarations();
end;

procedure TSourceTokens.Tokenise;
var
  Tok: TFpgPascalTokeniser;
  T: TFpgPasToken;
  S: TSrcToken;
begin
  Tok := TFpgPascalTokeniser.Create();
  Tok.SetSource(FSource);
  while True do
  begin
    T := Tok.NextToken();
    if T.Kind = fptkEOF then
      Break;
    if T.Kind in [fptkWhitespace, fptkLineEnding, fptkComment] then
      Continue;
    S := TSrcToken.Create();
    S.Kind := T.Kind;
    S.Text := Tok.TokenText();
    S.Upper := Tok.TokenTextUpper();
    S.Line := T.Line;
    S.Col := T.Column;
    S.Offset := T.TextStart - 1;
    S.Len := T.Len;
    if T.Kind = fptkDirective then
      FDirectives.Add(S)
    else
      FCode.Add(S);
  end;
  FEof := TSrcToken.Create();
  FEof.Kind := fptkEOF;
  FEof.Text := '';
  FEof.Upper := '';
  FEof.Offset := Length(FSource);
  FEof.Len := 0;
end;

function TSourceTokens.GetTok(I: Int): TSrcToken;
begin
  if (I < 0) or (I >= FCode.Count) then
    Result := FEof
  else
    Result := FCode[I];
end;

function TSourceTokens.Count: Int;
begin
  Result := FCode.Count;
end;

function TSourceTokens.DirectiveCount: Int;
begin
  Result := FDirectives.Count;
end;

function TSourceTokens.Directive(I: Int): TSrcToken;
begin
  Result := FDirectives[I];
end;

procedure TSourceTokens.FindUsesClauses;
var
  I, J: Int;
  C: TUsesClause;
  Item: TUsesItem;
begin
  I := 0;
  while I < FCode.Count do
  begin
    if (FCode[I].Upper = 'USES') and FCode[I].IsWord() then
    begin
      C := TUsesClause.Create();
      C.UsesTok := I;
      J := I + 1;
      while GetTok(J).IsWord() do
      begin
        Item := TUsesItem.Create();
        Item.FirstTok := J;
        Item.Name := GetTok(J).Text;
        while GetTok(J + 1).IsSym('.') and GetTok(J + 2).IsWord() do
        begin
          Item.Name := Item.Name + '.' + GetTok(J + 2).Text;
          J := J + 2;
        end;
        if (GetTok(J + 1).Upper = 'IN') and
           (GetTok(J + 2).Kind = fptkString) then
          J := J + 2;
        Item.LastTok := J;
        Item.Upper := UpperCase(Item.Name);
        C.Items.Add(Item);
        Inc(J);
        if GetTok(J).IsSym(',') then
          Inc(J)
        else
          Break;
      end;
      if GetTok(J).IsSym(';') then
        C.SemiTok := J;
      FUses.Add(C);
      I := J;
    end;
    Inc(I);
  end;
end;

procedure TSourceTokens.Declare(I: Int);
begin
  if GetTok(I).IsWord() then
    FDeclared[GetTok(I).Upper] := True;
end;

procedure TSourceTokens.FindDeclarations;
var
  I, J: Int;
  Prev: string;
begin
  for I := 0 to FCode.Count - 1 do
  begin
    if not FCode[I].IsWord() then
      Continue;
    Prev := GetTok(I - 1).Upper;
    if GetTok(I + 1).IsSym(':') then
      Self.Declare(I)
    else if GetTok(I + 1).IsSym(',') then
    begin
      { A, B, C: T -- a declaration list ends in ':' }
      J := I;
      while GetTok(J).IsWord() and GetTok(J + 1).IsSym(',') do
        J := J + 2;
      if GetTok(J).IsWord() and GetTok(J + 1).IsSym(':') then
        Self.Declare(I);
    end;
    if (Prev = 'PROCEDURE') or (Prev = 'FUNCTION') or
       (Prev = 'CONSTRUCTOR') or (Prev = 'DESTRUCTOR') or
       (Prev = 'PROPERTY') then
    begin
      if GetTok(I + 1).IsSym('.') then
        Self.Declare(I + 2)
      else
        Self.Declare(I);
    end;
    { const X = ...; type T = ... }
    if GetTok(I + 1).IsSym('=') and ((Prev = 'CONST') or (Prev = 'TYPE') or
       GetTok(I - 1).IsSym(';')) then
      Self.Declare(I);
    { an enumeration: = (A, B, C) }
    if GetTok(I - 1).IsSym('(') and GetTok(I - 2).IsSym('=') then
    begin
      J := I;
      while GetTok(J).IsWord() and GetTok(J + 1).IsSym(',') do
        J := J + 2;
      if GetTok(J).IsWord() and GetTok(J + 1).IsSym(')') then
      begin
        J := I;
        while GetTok(J).IsWord() do
        begin
          Self.Declare(J);
          J := J + 2;
        end;
      end;
    end;
  end;
end;

function TSourceTokens.Declares(const AUpper: string): Boolean;
begin
  Result := FDeclared.ContainsKey(AUpper);
end;

function TSourceTokens.HasUnit(const AName: string): Boolean;
var
  I, J: Int;
  U: string;
begin
  U := UpperCase(AName);
  for I := 0 to FUses.Count - 1 do
    for J := 0 to FUses[I].Items.Count - 1 do
      if FUses[I].Items[J].Upper = U then
        Exit(True);
  Result := False;
end;

function TSourceTokens.InUses(I: Int): Boolean;
var
  K, Last: Int;
begin
  for K := 0 to FUses.Count - 1 do
  begin
    Last := FUses[K].SemiTok;
    if Last < 0 then
      Last := FCode.Count;
    if (I >= FUses[K].UsesTok) and (I <= Last) then
      Exit(True);
  end;
  Result := False;
end;

function TSourceTokens.MatchClose(I: Int): Int;
var
  Depth, J: Int;
begin
  if not (GetTok(I).IsSym('(') or GetTok(I).IsSym('[')) then
    Exit(-1);
  Depth := 0;
  for J := I to FCode.Count - 1 do
  begin
    if FCode[J].IsSym('(') or FCode[J].IsSym('[') then
      Inc(Depth)
    else if FCode[J].IsSym(')') or FCode[J].IsSym(']') then
    begin
      Dec(Depth);
      if Depth = 0 then
        Exit(J);
    end;
  end;
  Result := -1;
end;

function TSourceTokens.SourceText(AFirst, ALast: Int): string;
var
  A, B: Int;
begin
  A := GetTok(AFirst).Offset;
  B := GetTok(ALast).EndOffset();
  if B <= A then
    Result := ''
  else
    Result := Copy(FSource, A, B - A);
end;

function TSourceTokens.DirectivesIn(AStart, AEnd: Int): Int;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to FDirectives.Count - 1 do
    if (FDirectives[I].Offset >= AStart) and
       (FDirectives[I].Offset < AEnd) then
      Inc(Result);
end;

function TSourceTokens.IsBlank(AByte: Int): Boolean;
begin
  Result := (AByte = 32) or (AByte = 9);
end;

procedure TSourceTokens.DeleteRaw(AFinding: TMigrationFinding;
  AStart, AEnd: Int);
var
  A, B: Int;
begin
  A := AStart;
  while (A > 0) and IsBlank(OrdAt(FSource, A - 1)) do
    Dec(A);
  B := AEnd;
  while (B < Length(FSource)) and IsBlank(OrdAt(FSource, B)) do
    Inc(B);
  if ((A = 0) or (OrdAt(FSource, A - 1) = 10)) and
     ((B >= Length(FSource)) or (OrdAt(FSource, B) = 10) or
      (OrdAt(FSource, B) = 13)) then
  begin
    { nothing else on the line: the line goes, with its line ending }
    if (B < Length(FSource)) and (OrdAt(FSource, B) = 13) then
      Inc(B);
    if (B < Length(FSource)) and (OrdAt(FSource, B) = 10) then
      Inc(B);
    AFinding.AddEdit(A, B - A, '');
  end
  else
    AFinding.AddEdit(AStart, AEnd - AStart, '');
end;

procedure TSourceTokens.DeleteSpan(AFinding: TMigrationFinding;
  AStart, AEnd: Int);
var
  A, B, LineA, LineB: Int;
begin
  LineA := AStart;
  while (LineA > 0) and IsBlank(OrdAt(FSource, LineA - 1)) do
    Dec(LineA);
  LineB := AEnd;
  while (LineB < Length(FSource)) and IsBlank(OrdAt(FSource, LineB)) do
    Inc(LineB);
  if ((LineA = 0) or (OrdAt(FSource, LineA - 1) = 10)) and
     ((LineB >= Length(FSource)) or (OrdAt(FSource, LineB) = 10) or
      (OrdAt(FSource, LineB) = 13)) then
  begin
    Self.DeleteRaw(AFinding, AStart, AEnd);
    Exit;
  end;
  A := AStart;
  B := AEnd;
  if LineA < AStart then
    { the spaces before: "P; register;" loses " register;" }
    A := LineA
  else if (LineB > AEnd) and (OrdAt(FSource, LineB) <> 10) and
          (OrdAt(FSource, LineB) <> 13) then
    { none before: "(specialize T" loses "specialize " }
    B := LineB;
  AFinding.AddEdit(A, B - A, '');
end;

procedure TSourceTokens.ReplaceTok(AFinding: TMigrationFinding; I: Int;
  const AText: string);
begin
  AFinding.AddEdit(GetTok(I).Offset, GetTok(I).Len, AText);
end;

end.
