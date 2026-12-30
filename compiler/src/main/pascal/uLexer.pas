{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit uLexer;

{ Compiler lexer — wraps uPasTokeniser and converts its flat token stream
  into the compiler's specific token kinds. Skips whitespace, line endings,
  comments, and compiler directives. Unescapes string literal values. }

interface

uses
  SysUtils, Classes, Contnrs,   { Contnrs — TObjectList (the FPending queue) }
  streams, uPasTokeniser, uStrCompat, uBuildInputs;

type
  TTokenKind = (
    tkEOF,
    { Literals }
    tkIntLit,
    tkFloatLit,
    tkStringLit,
    tkInitialization,
    tkFinalization,
    { Keywords }
    tkProgram,
    tkUses,
    tkType,
    tkRecord,
    tkPacked,        { 'packed' — record-layout qualifier (only legal before
                       'record'; affects field offsets + tail padding) }
    tkClass,
    tkProcedure,
    tkFunction,
    tkVar,
    tkThreadVar,
    tkBegin,
    tkEnd,
    tkIf,
    tkThen,
    tkElse,
    tkWhile,
    tkDo,
    tkFor,
    tkTo,
    tkDownto,
    tkRepeat,
    tkUntil,
    tkTry,
    tkFinally,
    tkExcept,
    tkRaise,
    tkNil,
    tkUnit,
    tkIntf,
    tkImplementation,
    tkVirtual,
    tkOverride,
    tkExternal,
    tkIs,
    tkAs,
    tkAnd,
    tkOr,
    tkNot,
    tkExit,
    tkBreak,
    tkContinue,
    tkInherited,
    tkCase,
    tkOf,
    tkArray,
    tkSet,    { 'set' keyword — set type declaration }
    tkIn,     { 'in'  keyword — set membership test operator }
    tkShl,    { 'shl' keyword — shift left }
    tkShr,    { 'shr' keyword — logical shift right (zero-fill) }
    tkSar,    { 'sar' keyword — arithmetic shift right (sign-preserving) }
    tkXor,    { 'xor' keyword — bitwise exclusive-or }
    tkConst,
    tkOut,
    tkConstructor,
    tkDestructor,
    { Identifier }
    tkIdent,
    { Arithmetic operators }
    tkPlus,
    tkMinus,
    tkStar,
    tkSlash,    { '/' — future: float division }
    tkDiv,      { 'div' keyword — integer division }
    tkMod,      { 'mod' keyword — integer modulo }
    { Assignment and equality }
    tkAssign,        { := }
    tkEquals,        { =  — type declarations and equality comparison }
    tkNotEquals,     { <> }
    tkLessThan,      { <  }
    tkGreaterThan,   { >  }
    tkLessEqual,     { <= }
    tkGreaterEqual,  { >= }
    tkArrow,         { -> — terse lambda (ArrowLambda) }
    tkColon,         { :  }
    { Grouping and punctuation }
    tkLParen,
    tkRParen,
    tkLBracket,      { [  — attribute list / future array indexing }
    tkRBracket,      { ]  — attribute list / future array indexing }
    tkComma,
    tkSemicolon,
    tkDot,
    tkDotDot,        { .. — array bounds separator and case range }
    tkCaret,         { ^ — pointer dereference / pointer type prefix }
    tkAt,            { @ — address-of operator }
    tkAsmBlock       { whole 'asm' ... 'end' block; Value holds the verbatim
                       assembly text (the front end never tokenises it).
                       Appended at the enum's END so adding it shifts no
                       existing ordinal (set-of-TTokenKind literals elsewhere
                       depend on stable ordinals). }
  );

  TToken = record
    Kind:  TTokenKind;
    Value: string;   { parsed value: ident text, int digits, unescaped string }
    Line:  Int;
    Col:   Int;
  end;

  { One synthetic token queued by an EMBED/EMBEDSTR expansion.  A class
    rather than the TToken record so the queue can be a TObjectList that
    owns and frees its entries. }
  TPendingToken = class
  public
    Kind:  TTokenKind;
    Value: string;
    Line:  Int;
    Col:   Int;
  end;

  TLexer = class
  private
    FTok:  TFpgPascalTokeniser;
    FFilename: string;
    FDefines:  TStringList;   { conditional-compilation symbols, case-insensitive }
    { Pending synthetic tokens produced by an EMBED/EMBEDSTR expansion.
      Next() drains this queue before pulling from the tokeniser, so an
      embedded file reaches the parser as the tokens a hand-written
      initialiser would have produced. }
    FPending:      TObjectList;
    FPendingIdx:   Int;
    { Files embedded while lexing this unit, in encounter order.  Folded
      into the unit's source hash so editing an asset invalidates the
      cached .o exactly as editing the source does. }
    FEmbedded:     TStringList;
    FDiscoverEmbedsOnly: Boolean;
    { Outcome of every IFDEF/IFNDEF evaluated while lexing, in order, as
      'SYM=1;' or 'SYM=0;'.  See ConditionalTrace. }
    FCondTrace:    string;
    function MapKeyword(const AUpper: string): TTokenKind;
    function CodepointToUtf8(ACodepoint: Int32): string;
    function UnescapeString(const ARaw: string): string;
    function ProcessTextBlock(const ARaw: string): string;
    function DirectiveName(const AText: string): string;
    function DirectiveArg(const AText: string): string;
    function DirectiveRawArg(const AText: string): string;
    function ResolveEmbedPath(const APath: string): string;
    function ReadEmbedFile(const APath: string; ALine, ACol: Int;
                           const ADirective: string): string;
    procedure QueueToken(AKind: TTokenKind; const AValue: string;
                         ALine, ACol: Int);
    procedure ExpandEmbed(const AText: string; ALine, ACol: Int);
    procedure ExpandEmbedStr(const AText: string; ALine, ACol: Int);
    function IsDefined(const ASym: string): Boolean;
    function TestCondition(const ASym: string): Boolean;
    procedure DefineSymbol(const ASym: string);
    procedure UndefSymbol(const ASym: string);
    procedure SeedPredefines;
    procedure SkipToElseOrEndif;
    procedure SkipToEndif;
    procedure RejectUnsupportedDirective(const AName: string; ALine, ACol: Int);
    { The effect of directive AName, whose token is AText, on what is read
      next: a condition that fails skips the source up to its ELSE or ENDIF. }
    procedure ApplyDirective(const AName, AText: string; ALine, ACol: Int);
    function ReadAsmBody: string;
  public
    constructor Create(const ASource: string; const AFilename: string = '');
    destructor Destroy; override;
    property Filename: string read FFilename;
    { Absolute paths of files pulled in by EMBED/EMBEDSTR while lexing.
      Read after a full lex to extend the unit-cache staleness key. }
    property EmbeddedFiles: TStringList read FEmbedded;
    { Discovery mode, for the unit-cache staleness key: EMBED and EMBEDSTR
      record the resolved file in EmbeddedFiles and produce no tokens,
      without reading the file (the key reads it once, itself).  Expanding
      a large asset into one token per byte just to learn its name made the
      check dominate no-change builds.  The token stream is then not
      parseable; use it only to walk the unit to its end. }
    property DiscoverEmbedsOnly: Boolean read FDiscoverEmbedsOnly write FDiscoverEmbedsOnly;
    { The outcome of each IFDEF/IFNDEF test evaluated while lexing, in
      encounter order ('SYM=1;SYM=0;...'), read after a full lex.  Two lexes
      of the same text with the same trace take the same branches and so
      yield the same tokens, whatever else the define sets hold, which makes
      the trace exactly the part of the define set that belongs in the
      unit-cache staleness key (BUG-20261216-unit-cache-defines).  Empty for
      a unit with no conditionals. }
    property ConditionalTrace: string read FCondTrace;
    { Define a conditional-compilation symbol before lexing (e.g. from the
      -d command-line flag).  Case-insensitive. }
    procedure AddDefine(const ASym: string);
    { Apply a whole -d/--define set, dropping the host-seeded OS/CPU symbols
      first when the set carries its own (so a cross-target's OS wins).

      This is THE way to hand a define set to a lexer: every caller that lexes
      a unit must apply the same symbols, or the branches taken here diverge
      from the branches taken by the real compile.  That matters beyond IFDEF
      itself -- the unit-cache staleness hash discovers EMBED directives by
      lexing, so a define-blind lex silently misses a define-gated asset and
      the cached .o never invalidates when that asset changes. }
    procedure ApplyDefines(ADefines: TStringList);
    { Drop the host OS predefines so a cross-target's OS symbol replaces them. }
    procedure ClearOSDefines;
    procedure ClearCPUDefines;
    function Next: TToken;
  end;

function TokenKindName(AKind: TTokenKind): string;

implementation

constructor TLexer.Create(const ASource: string; const AFilename: string = '');
begin
  inherited Create();
  FTok := TFpgPascalTokeniser.Create();
  FTok.SetSource(ASource);
  FFilename := AFilename;
  FDefines := TStringList.Create();
  FDefines.CaseSensitive := False;   { conditional symbols are case-insensitive }
  FPending := TObjectList.Create(True);   { owns the queued tokens }
  FPendingIdx := 0;
  FEmbedded := TStringList.Create();
  Self.SeedPredefines();
end;

destructor TLexer.Destroy;
begin
  FEmbedded.Free();
  FPending.Free();
  FDefines.Free();
  FTok.Free();
  inherited Destroy();
end;

{ Seed the always-on predefined conditional symbols.  BLAISE identifies this
  compiler (the headline use case: cross-compiler IFDEF BLAISE / ELSE / ENDIF);
  the CPU/OS symbols mirror the FPC family so portable source compiles unchanged.
  The OS symbols follow the HOST this compiler was built for, via compile-time
  conditional compilation, so a FreeBSD-built blaise seeds FREEBSD (matching
  HostTarget), which is what makes it default to producing FreeBSD binaries.
  A cross-target does not re-seed these; source that switches on the target OS
  is rare and the RTL selects per-target units structurally (BuildRTLUnitList),
  not via conditional compilation. }
procedure TLexer.SeedPredefines;
begin
  Self.DefineSymbol('BLAISE');
  { CPU seed must track the host this binary was BUILT for, exactly like the
    OS seed below — a macOS build is arm64, everything else we target is
    x86-64.  Hardcoding CPUX86_64 made a macos-arm64-built compiler seed
    itself as x86-64 (2026-07-23 on-device bring-up). }
{$IFDEF DARWIN}
  Self.DefineSymbol('CPUARM64');
  Self.DefineSymbol('CPUAARCH64');  { FPC's alias for the same CPU }
{$ELSE}
  Self.DefineSymbol('CPUX86_64');
  Self.DefineSymbol('CPUAMD64');   { FPC's alias for the same target }
{$ENDIF}
{$IFDEF FREEBSD}
  Self.DefineSymbol('FREEBSD');
  Self.DefineSymbol('UNIX');
{$ELSE}
  {$IFDEF DARWIN}
  Self.DefineSymbol('DARWIN');
  Self.DefineSymbol('UNIX');
  {$ELSE}
  {$IFDEF WINDOWS}
  Self.DefineSymbol('WINDOWS');
  {$ELSE}
  Self.DefineSymbol('LINUX');
  Self.DefineSymbol('UNIX');
  {$ENDIF}
  {$ENDIF}
{$ENDIF}
end;

function TLexer.IsDefined(const ASym: string): Boolean;
begin
  Result := FDefines.IndexOf(ASym) >= 0;
end;

{ IsDefined for an IFDEF/IFNDEF the lexer is evaluating: the answer is
  recorded in the conditional trace. }
function TLexer.TestCondition(const ASym: string): Boolean;
begin
  Result := Self.IsDefined(ASym);
  if Result then
    FCondTrace := FCondTrace + ASym + '=1;'
  else
    FCondTrace := FCondTrace + ASym + '=0;';
end;

procedure TLexer.DefineSymbol(const ASym: string);
begin
  if (ASym <> '') and (FDefines.IndexOf(ASym) < 0) then
    FDefines.Add(ASym);
end;

procedure TLexer.UndefSymbol(const ASym: string);
var
  Idx: Int;
begin
  Idx := FDefines.IndexOf(ASym);
  if Idx >= 0 then
    FDefines.Delete(Idx);
end;

{ Remove all OS predefines seeded for the host, so a cross --target's OS symbol
  can take their place (the driver calls this before applying target defines). }
procedure TLexer.ClearOSDefines;
begin
  Self.UndefSymbol('LINUX');
  Self.UndefSymbol('FREEBSD');
  Self.UndefSymbol('WINDOWS');
  Self.UndefSymbol('DARWIN');
  Self.UndefSymbol('UNIX');
end;

{ CPU twin of ClearOSDefines: a cross --target's CPU symbol replaces the
  host-seeded ones so IFDEF CPUX86_64 guards reflect the target CPU. }
procedure TLexer.ClearCPUDefines;
begin
  Self.UndefSymbol('CPUX86_64');
  Self.UndefSymbol('CPUAMD64');
  Self.UndefSymbol('CPUARM64');
  Self.UndefSymbol('CPUAARCH64');
end;

procedure TLexer.AddDefine(const ASym: string);
begin
  Self.DefineSymbol(UpperCase(ASym));
end;

{ True if ASym names one of the OS / CPU conditional symbols.  A target's own
  symbol (injected by the driver) must replace the host-seeded ones rather
  than sit alongside them, or a cross-compile would satisfy both. }
function DefineNamesOS(const ASym: string): Boolean;
begin
  Result := SameText(ASym, 'LINUX')   or SameText(ASym, 'FREEBSD') or
            SameText(ASym, 'WINDOWS') or SameText(ASym, 'DARWIN')  or
            SameText(ASym, 'UNIX');
end;

function DefineNamesCPU(const ASym: string): Boolean;
begin
  Result := SameText(ASym, 'CPUX86_64') or SameText(ASym, 'CPUAMD64') or
            SameText(ASym, 'CPUARM64')  or SameText(ASym, 'CPUAARCH64');
end;

procedure TLexer.ApplyDefines(ADefines: TStringList);
var
  I:      Int;
  HasOS:  Boolean;
  HasCPU: Boolean;
begin
  if ADefines = nil then Exit;
  HasOS  := False;
  HasCPU := False;
  for I := 0 to ADefines.Count - 1 do
  begin
    if DefineNamesOS(ADefines.Strings[I])  then HasOS  := True;
    if DefineNamesCPU(ADefines.Strings[I]) then HasCPU := True;
  end;
  if HasOS then
    Self.ClearOSDefines();
  if HasCPU then
    Self.ClearCPUDefines();
  for I := 0 to ADefines.Count - 1 do
    Self.AddDefine(ADefines.Strings[I]);
end;

function TLexer.MapKeyword(const AUpper: string): TTokenKind;
begin
  if AUpper = 'PROGRAM' then Result := tkProgram
  else if AUpper = 'USES'    then Result := tkUses
  else if AUpper = 'VAR'     then Result := tkVar
  else if AUpper = 'THREADVAR' then Result := tkThreadVar
  else if AUpper = 'BEGIN'   then Result := tkBegin
  else if AUpper = 'END'     then Result := tkEnd
  else if AUpper = 'ASM'     then Result := tkAsmBlock
  else if AUpper = 'TYPE'    then Result := tkType
  else if AUpper = 'RECORD'  then Result := tkRecord
  else if AUpper = 'PACKED'  then Result := tkPacked
  else if AUpper = 'CLASS'     then Result := tkClass
  else if AUpper = 'PROCEDURE' then Result := tkProcedure
  else if AUpper = 'FUNCTION'  then Result := tkFunction
  else if AUpper = 'DIV'       then Result := tkDiv
  else if AUpper = 'MOD'       then Result := tkMod
  else if AUpper = 'IF'        then Result := tkIf
  else if AUpper = 'THEN'      then Result := tkThen
  else if AUpper = 'ELSE'      then Result := tkElse
  else if AUpper = 'WHILE'     then Result := tkWhile
  else if AUpper = 'DO'        then Result := tkDo
  else if AUpper = 'FOR'       then Result := tkFor
  else if AUpper = 'TO'        then Result := tkTo
  else if AUpper = 'DOWNTO'   then Result := tkDownto
  else if AUpper = 'REPEAT'   then Result := tkRepeat
  else if AUpper = 'UNTIL'    then Result := tkUntil
  else if AUpper = 'TRY'       then Result := tkTry
  else if AUpper = 'FINALLY'   then Result := tkFinally
  else if AUpper = 'EXCEPT'    then Result := tkExcept
  else if AUpper = 'RAISE'     then Result := tkRaise
  else if AUpper = 'NIL'            then Result := tkNil
  else if AUpper = 'UNIT'           then Result := tkUnit
  else if AUpper = 'INTERFACE'      then Result := tkIntf
  else if AUpper = 'IMPLEMENTATION' then Result := tkImplementation
  else if AUpper = 'VIRTUAL'        then Result := tkVirtual
  else if AUpper = 'OVERRIDE'       then Result := tkOverride
  else if AUpper = 'IS'             then Result := tkIs
  else if AUpper = 'AS'             then Result := tkAs
  else if AUpper = 'AND'            then Result := tkAnd
  else if AUpper = 'OR'             then Result := tkOr
  else if AUpper = 'NOT'            then Result := tkNot
  else if AUpper = 'EXIT'           then Result := tkExit
  else if AUpper = 'BREAK'          then Result := tkBreak
  else if AUpper = 'CONTINUE'       then Result := tkContinue
  else if AUpper = 'CASE'           then Result := tkCase
  else if AUpper = 'OF'             then Result := tkOf
  else if AUpper = 'ARRAY'          then Result := tkArray
  else if AUpper = 'SET'            then Result := tkSet
  else if AUpper = 'IN'             then Result := tkIn
  else if AUpper = 'SHL'            then Result := tkShl
  else if AUpper = 'SHR'            then Result := tkShr
  else if AUpper = 'SAR'            then Result := tkSar
  else if AUpper = 'XOR'            then Result := tkXor
  else if AUpper = 'CONST'          then Result := tkConst
  else if AUpper = 'OUT'         then Result := tkOut
  else if AUpper = 'CONSTRUCTOR' then Result := tkConstructor
  else if AUpper = 'DESTRUCTOR'  then Result := tkDestructor
  else if AUpper = 'INHERITED'     then Result := tkInherited
  else if AUpper = 'INITIALIZATION' then Result := tkInitialization
  else if AUpper = 'FINALIZATION'   then Result := tkFinalization
  else
    Result := tkIdent;  { keyword outside Phase 1 grammar treated as ident }
end;

function TLexer.CodepointToUtf8(ACodepoint: Int32): string;
{ Encode a Unicode scalar value as its UTF-8 byte sequence.  A `#nnnn` / `#$hhhh`
  literal denotes a codepoint (NOT a raw byte), so the string it contributes is
  that codepoint's UTF-8 encoding: #65 -> 'A' (1 byte), #$20AC -> 3 bytes,
  #$1F600 -> 4 bytes.  Rejects values outside 0..U+10FFFF and the surrogate
  range U+D800..U+DFFF, which are not valid scalar values. }
var
  N: Int;
begin
  N := ACodepoint;
  if (N < 0) or (N > $10FFFF) or ((N >= $D800) and (N <= $DFFF)) then
    raise Exception.Create(Format(
      'Invalid Unicode codepoint in character literal: %d (must be 0..$10FFFF, '
      + 'excluding surrogates $D800..$DFFF)', [N]));
  if N <= $7F then
    Result := Chr(N)
  else if N <= $7FF then
    Result := Chr($C0 or (N shr 6))
           + Chr($80 or (N and $3F))
  else if N <= $FFFF then
    Result := Chr($E0 or (N shr 12))
           + Chr($80 or ((N shr 6) and $3F))
           + Chr($80 or (N and $3F))
  else
    Result := Chr($F0 or (N shr 18))
           + Chr($80 or ((N shr 12) and $3F))
           + Chr($80 or ((N shr 6) and $3F))
           + Chr($80 or (N and $3F));
end;

function TLexer.UnescapeString(const ARaw: string): string;
{ ARaw is the full source span. Handles: 'text' with '' → ' escaping,
  #nnnn / #$hhhh Unicode-codepoint literals (decimal or hex, UTF-8 encoded),
  and concatenated runs like 'abc'#13#10'def'. Uses OrdAt (0-based) so the body
  parses under both FPC and the self-hosted Blaise compiler. }
var
  I, Len, N, C: Int;
  Digits:       string;
begin
  Result := '';
  Len := Length(ARaw);
  I := 0;
  while I < Len do
  begin
    C := OrdAt(ARaw, I);
    if C = 39 then  { single quote }
    begin
      I := I + 1;
      while I < Len do
      begin
        C := OrdAt(ARaw, I);
        if C = 39 then
        begin
          if (I + 1 < Len) and (OrdAt(ARaw, I + 1) = 39) then
          begin
            Result := Result + '''';
            I := I + 2;
          end
          else
          begin
            I := I + 1;
            Break;
          end;
        end
        else
        begin
          Result := Result + Chr(C);
          I := I + 1;
        end;
      end;
    end
    else if C = 35 then  { '#' — a Unicode codepoint, decimal #nnnn or hex #$hhhh }
    begin
      I := I + 1;
      N := 0;
      { N stops growing once past U+10FFFF, so no digit run can wrap it
        back into range (#4294967361 once lexed as 'A'); Digits keeps the
        literal as written for the message. }
      Digits := '';
      if (I < Len) and (OrdAt(ARaw, I) = 36) then  { '$' -> hexadecimal }
      begin
        Digits := '$';
        I := I + 1;
        while I < Len do
        begin
          C := OrdAt(ARaw, I);
          if (C >= 48) and (C <= 57) then        N := N * 16 + (C - 48)
          else if (C >= 65) and (C <= 70) then   N := N * 16 + (C - 55)  { A-F }
          else if (C >= 97) and (C <= 102) then  N := N * 16 + (C - 87)  { a-f }
          else Break;
          if N > $10FFFF then N := $110000;
          Digits := Digits + Chr(C);
          I := I + 1;
        end;
      end
      else
      begin
        while I < Len do
        begin
          C := OrdAt(ARaw, I);
          if (C < 48) or (C > 57) then Break;
          N := N * 10 + (C - 48);
          if N > $10FFFF then N := $110000;
          Digits := Digits + Chr(C);
          I := I + 1;
        end;
      end;
      if N > $10FFFF then
        raise Exception.Create(Format(
          'Invalid Unicode codepoint in character literal: #%s (must be ' +
          '0..$10FFFF, excluding surrogates $D800..$DFFF)', [Digits]));
      Result := Result + CodepointToUtf8(Int32(N));
    end
    else
      I := I + 1;
  end;
end;

function TLexer.ProcessTextBlock(const ARaw: string): string;
var
  Len, I, C, Margin, Skip: Int;
  Body: string;
begin
  Len := Length(ARaw);
  I := 3;  { 0-based: skip opening 3-char delimiter }
  if (I < Len) and (OrdAt(ARaw, I) = 13) then
    I := I + 1;
  if (I < Len) and (OrdAt(ARaw, I) = 10) then
    I := I + 1;
  Body := StrCopyFrom(ARaw, I, Len - 3 - I);

  Margin := 0;
  I := Len - 4;  { 0-based: last char before 3-char closing delimiter }
  while (I >= 0) and (OrdAt(ARaw, I) = 32) do
  begin
    Margin := Margin + 1;
    I := I - 1;
  end;

  if Margin = 0 then
  begin
    Result := '';
    Len := Length(Body);
    I := 0;
    while I < Len do
    begin
      C := OrdAt(Body, I);
      if C = 13 then
      begin
        Result := Result + #10;
        I := I + 1;
        if (I < Len) and (OrdAt(Body, I) = 10) then
          I := I + 1;
      end
      else if C = 10 then
      begin
        Result := Result + #10;
        I := I + 1;
      end
      else
      begin
        Result := Result + Chr(C);
        I := I + 1;
      end;
    end;
    Exit;
  end;

  Result := '';
  Len := Length(Body);
  I := 0;
  while I < Len do
  begin
    Skip := Margin;
    while (Skip > 0) and (I < Len) and (OrdAt(Body, I) = 32) do
    begin
      I := I + 1;
      Skip := Skip - 1;
    end;
    while I < Len do
    begin
      C := OrdAt(Body, I);
      if C = 13 then
      begin
        Result := Result + #10;
        I := I + 1;
        if (I < Len) and (OrdAt(Body, I) = 10) then
          I := I + 1;
        Break;
      end
      else if C = 10 then
      begin
        Result := Result + #10;
        I := I + 1;
        Break;
      end
      else
      begin
        Result := Result + Chr(C);
        I := I + 1;
      end;
    end;
  end;
end;

// Returns the directive keyword (uppercase) from a raw directive token text.
// e.g. '($IFDEF FPC)' -> 'IFDEF', '($ENDIF)' -> 'ENDIF'
// (angle brackets used in comment to avoid premature brace-comment closure)
function TLexer.DirectiveName(const AText: string): string;
var
  I, C: Int;
begin
  Result := '';
  I := 2;  // 0-based: skip opening '{$' at indices 0 and 1
  while I < Length(AText) do
  begin
    C := OrdAt(AText, I);
    if (C = Ord('}')) or (C = Ord(' ')) then Break;
    Result := Result + UpCase(Chr(C));
    I := I + 1;
  end;
end;

{ The argument after the directive name, upper-cased: for an IFDEF Foo directive
  returns 'FOO'.  Skips the name and any spaces, stops at the closing brace or
  whitespace.  Returns '' when there is no argument. }
function TLexer.DirectiveArg(const AText: string): string;
var
  I, C: Int;
begin
  Result := '';
  I := 2;  { skip '{$' }
  { skip the directive name }
  while I < Length(AText) do
  begin
    C := OrdAt(AText, I);
    if (C = Ord('}')) or (C = Ord(' ')) then Break;
    I := I + 1;
  end;
  { skip spaces between name and argument }
  while (I < Length(AText)) and (OrdAt(AText, I) = Ord(' ')) do
    I := I + 1;
  { read the argument up to the closing brace or whitespace }
  while I < Length(AText) do
  begin
    C := OrdAt(AText, I);
    if (C = Ord('}')) or (C = Ord(' ')) then Break;
    Result := Result + UpCase(Chr(C));
    I := I + 1;
  end;
end;

{ The directive argument with case PRESERVED and surrounding single quotes
  stripped.  DirectiveArg upper-cases (right for IFDEF FOO, fatal for a path
  on a case-sensitive filesystem) and stops at the first space, so it cannot
  carry a quoted path containing spaces.  This reads the raw text after the
  directive name up to the closing brace, trims it, and removes one layer of
  single quotes if present. }
function TLexer.DirectiveRawArg(const AText: string): string;
var
  I, C, Last: Int;
begin
  Result := '';
  I := 2;  { skip the opening brace and the dollar }
  { skip the directive name }
  while I < Length(AText) do
  begin
    C := OrdAt(AText, I);
    if (C = Ord('}')) or (C = Ord(' ')) then Break;
    I := I + 1;
  end;
  { skip spaces between name and argument }
  while (I < Length(AText)) and (OrdAt(AText, I) = Ord(' ')) do
    I := I + 1;
  { read to the closing brace, preserving case and interior spaces }
  while I < Length(AText) do
  begin
    C := OrdAt(AText, I);
    if C = Ord('}') then Break;
    Result := Result + Chr(C);
    I := I + 1;
  end;
  Result := Trim(Result);
  { strip one layer of single quotes }
  Last := Length(Result) - 1;
  if (Length(Result) >= 2) and (OrdAt(Result, 0) = Ord(''''))
     and (OrdAt(Result, Last) = Ord('''')) then
    Result := Copy(Result, 1, Length(Result) - 2);
end;

{ Resolve an embed path against the directory of the source file being lexed,
  mirroring Rust's include_bytes! and Go's //go:embed.  Resolving against the
  process CWD instead would break the moment a unit is compiled from anywhere
  but its own directory, and would make a unit non-relocatable.  An absolute
  path is taken as written.  The unit loader may hand us a search-path-relative
  filename, so the anchor is expanded first. }
function TLexer.ResolveEmbedPath(const APath: string): string;
var
  Dir: string;
begin
  if IsAbsolutePath(APath) then
  begin
    Result := APath;
    Exit;
  end;
  if FFilename = '' then
  begin
    { No source anchor (in-memory lex, e.g. a unit test) -- fall back to CWD. }
    Result := APath;
    Exit;
  end;
  Dir := ExtractFilePath(ExpandFileName(FFilename));
  Result := Dir + APath;
end;

{ Read an embedded file whole, as raw bytes.  Deliberately NOT via
  TStringList, which would normalise line endings and drop a trailing
  newline -- an embedded asset must arrive byte-for-byte. }
function TLexer.ReadEmbedFile(const APath: string; ALine, ACol: Int;
                              const ADirective: string): string;
var
  Full:  string;
  FIn:   TFileInputStream;
  N:     Int;
  Got:   Int;
  Chunk: Int;
begin
  Result := '';
  Full := Self.ResolveEmbedPath(APath);
  if not FileExists(Full) then
    raise Exception.Create(Format(
      '%s: file not found ''%s'' (resolved to ''%s'') at line %d col %d in %s',
      [ADirective, APath, Full, ALine, ACol, FFilename]));
  try
    FIn := TFileInputStream.Create(Full);
    try
      N := Int(FIn.Size());
      SetLength(Result, N);
      { Read until N: a single read(2) may legally return fewer bytes than
        asked for, and ignoring that would silently zero-fill the tail of the
        embedded asset. }
      Got := 0;
      while Got < N do
      begin
        Chunk := FIn.Read(PChar(Result) + Got, N - Got);
        if Chunk <= 0 then Break;
        Got := Got + Chunk;
      end;
      if Got < N then
        raise Exception.Create(Format(
          '%s: short read on ''%s'' (%d of %d bytes) at line %d col %d in %s',
          [ADirective, Full, Got, N, ALine, ACol, FFilename]));
    finally
      FIn.Free();
    end;
  except
    on E: Exception do
      { Keep the underlying reason -- an EACCES and an EIO read very
        differently to whoever has to fix the build. }
      raise Exception.Create(Format(
        '%s: cannot read ''%s'' at line %d col %d in %s: %s',
        [ADirective, Full, ALine, ACol, FFilename, E.Message]));
  end;
  RecordInput(Full, Result);
  { Record the resolved path so the unit's cache key can cover it. }
  if FEmbedded.IndexOf(Full) < 0 then
    FEmbedded.Add(Full);
end;

{ Append one synthetic token to the pending queue. }
procedure TLexer.QueueToken(AKind: TTokenKind; const AValue: string;
                            ALine, ACol: Int);
var
  PT: TPendingToken;
begin
  PT := TPendingToken.Create();
  PT.Kind  := AKind;
  PT.Value := AValue;
  PT.Line  := ALine;
  PT.Col   := ACol;
  FPending.Add(PT);
end;

{ Expand EMBED into the parenthesised element list a hand-written array
  initialiser would have produced:

      ( b0 , b1 , ... )

  which is exactly what ParseConstArrayGroup consumes, so the parser needs
  no new value-position rule.  The declaration is written `array of Byte`
  without bounds; the parser derives them from the element count (see
  ParseConstArrayType's unbounded form).

  Bytes are emitted unsigned (0..255).  Masking matters: a high byte that
  round-trips through a signed path is the classic way this expansion turns
  200 into -56. }
procedure TLexer.ExpandEmbed(const AText: string; ALine, ACol: Int);
var
  Data: string;
  I, N: Int;
begin
  Data := Self.ReadEmbedFile(DirectiveRawArg(AText), ALine, ACol, 'EMBED');
  N := Length(Data);
  Self.QueueToken(tkLParen, '(', ALine, ACol);
  for I := 0 to N - 1 do
  begin
    if I > 0 then
      Self.QueueToken(tkComma, ',', ALine, ACol);
    Self.QueueToken(tkIntLit, IntToStr(OrdAt(Data, I) and 255), ALine, ACol);
  end;
  Self.QueueToken(tkRParen, ')', ALine, ACol);
end;

{ Expand EMBEDSTR into a single string literal carrying the file's bytes
  verbatim -- no encoding conversion, no newline translation, no BOM
  stripping.  Blaise strings are length-counted, so a NUL byte survives. }
procedure TLexer.ExpandEmbedStr(const AText: string; ALine, ACol: Int);
var
  Data: string;
begin
  Data := Self.ReadEmbedFile(DirectiveRawArg(AText), ALine, ACol, 'EMBEDSTR');
  Self.QueueToken(tkStringLit, Data, ALine, ACol);
end;

// Directives that open and close a conditional block.  A skipped branch counts
// every form, including the $IF and $IFOPT that Blaise does not evaluate, so
// that code for another compiler nested in it (a $IF ... $ENDIF inside an
// IFDEF FPC branch) does not end the skip at its own ENDIF.
function IsConditionalOpen(const AName: string): Boolean;
begin
  Result := (AName = 'IFDEF') or (AName = 'IFNDEF') or (AName = 'IF') or
    (AName = 'IFOPT');
end;

function IsConditionalClose(const AName: string): Boolean;
begin
  Result := (AName = 'ENDIF') or (AName = 'IFEND');
end;

// Skip tokens from inside a FALSE conditional block until the matching
// ELSE or ENDIF at depth 1 (handles nesting). Stops after consuming the token.
procedure TLexer.SkipToElseOrEndif;
var
  raw:   TFpgPasToken;
  depth: Int;
  dname: string;
begin
  depth := 1;
  while depth > 0 do
  begin
    raw := FTok.NextToken();
    if raw.Kind = fptkEOF then Break;
    if raw.Kind = fptkDirective then
    begin
      dname := DirectiveName(FTok.TokenText());
      if IsConditionalOpen(dname) then
        Inc(depth)
      else if IsConditionalClose(dname) then
      begin
        Dec(depth);
      end
      else if (dname = 'ELSE') and (depth = 1) then
        Break;  // consumed the ELSE — caller continues in the true branch
    end;
  end;
end;

// Skip tokens from inside a TRUE conditional block (at ELSE) until
// the matching ENDIF at depth 1. Consumes the ENDIF.
procedure TLexer.SkipToEndif;
var
  raw:   TFpgPasToken;
  depth: Int;
  dname: string;
begin
  depth := 1;
  while depth > 0 do
  begin
    raw := FTok.NextToken();
    if raw.Kind = fptkEOF then Break;
    if raw.Kind = fptkDirective then
    begin
      dname := DirectiveName(FTok.TokenText());
      if IsConditionalOpen(dname) then
        Inc(depth)
      else if IsConditionalClose(dname) then
        Dec(depth);
    end;
  end;
end;

{ Called immediately after the 'asm' keyword token was produced (FTok.Token is
  that keyword).  Drives the tokeniser forward to the matching 'end' keyword and
  returns the verbatim source text between the two — assembly is not Pascal, so
  nothing in the block is re-interpreted but the directives, which choose its
  text as they choose Pascal code (ADR-0115).  Only a standalone 'end' KEYWORD token
  terminates the block (an 'end' inside an asm '#' line comment is a comment
  token, never a keyword, so it is ignored).  The terminating 'end' token is
  consumed; normal tokenising resumes after it. }
function TLexer.ReadAsmBody: string;
var
  raw:        TFpgPasToken;
  dname:      string;
  BlockStart: Int;   { 1-based source index of the first char not yet copied }
  EndStart:   Int;   { 1-based source index of the terminating 'end' }
  I:          Int;
begin
  Result := '';
  { FTok.Token is the 'asm' keyword; the body begins right after it. }
  BlockStart := FTok.Token.TextStart + FTok.Token.Len;
  EndStart := -1;
  while True do
  begin
    raw := FTok.NextToken();
    if raw.Kind = fptkEOF then
    begin
      { Unterminated block: capture to end of source. }
      EndStart := Length(FTok.Source) + 1;
      Break;
    end;
    if (raw.Kind = fptkKeyword) and (FTok.TokenTextUpper() = 'END') then
    begin
      EndStart := FTok.Token.TextStart;
      Break;
    end;
    if raw.Kind <> fptkDirective then Continue;
    dname := DirectiveName(FTok.TokenText());
    { embedded data is no assembly text: left to the assembler to refuse }
    if (dname = 'EMBED') or (dname = 'EMBEDSTR') then Continue;
    EndStart := FTok.Token.TextStart;
    Result := Result + Copy(FTok.Source, BlockStart - 1, EndStart - BlockStart);
    Self.ApplyDirective(dname, FTok.TokenText(), raw.Line, raw.Column);
    { what follows keeps its line within the block }
    BlockStart := FTok.Token.TextStart + FTok.Token.Len;
    for I := EndStart - 1 to BlockStart - 2 do
      if (I < Length(FTok.Source)) and (OrdAt(FTok.Source, I) = 10) then
        Result := Result + #10;
  end;
  { Slice [BlockStart, EndStart) — Copy is 0-based, so subtract 1 from the
    1-based start; length is EndStart - BlockStart. }
  Result := Result + Copy(FTok.Source, BlockStart - 1, EndStart - BlockStart);
end;

{ A directive that would change which code is compiled, and that Blaise does
  not support, is an error where it would take effect.  Ignoring it, as every
  other unknown directive is, compiled the wrong branch of an $IF and silently
  dropped the code of an include file (docs/adr, "Conditional Compilation" and
  "FPC and Delphi Constructs Blaise Omits").  In a skipped branch none of these
  is read, so code kept for another compiler still builds. }
procedure TLexer.RejectUnsupportedDirective(const AName: string;
  ALine, ACol: Int);
var
  Advice: string;
begin
  if (AName = 'IF') or (AName = 'IFOPT') then
    Advice := 'conditional compilation tests only whether a symbol is ' +
      'defined: write {$IFDEF symbol} or {$IFNDEF symbol}, and {$DEFINE} a ' +
      'symbol to name a condition'
  else if AName = 'ELSEIF' then
    Advice := 'conditional compilation tests only whether a symbol is ' +
      'defined: nest an {$IFDEF symbol} inside the {$ELSE} branch'
  else if AName = 'IFEND' then
    Advice := 'close a conditional with {$ENDIF}'
  else if (AName = 'I') or (AName = 'INCLUDE') then
    Advice := 'Blaise has no include files: move the code into a unit and ' +
      'name the unit in the uses clause'
  else
    Exit;
  raise Exception.Create(Format(
    '''{$%s}'' is not supported in Blaise: %s at line %d col %d in %s',
    [AName, Advice, ALine, ACol, FFilename]));
end;

procedure TLexer.ApplyDirective(const AName, AText: string;
  ALine, ACol: Int);
begin
  if AName = 'DEFINE' then
    Self.DefineSymbol(DirectiveArg(AText))
  else if AName = 'UNDEF' then
    Self.UndefSymbol(DirectiveArg(AText))
  else if AName = 'IFDEF' then
  begin
    { Keep the body when the symbol is defined; otherwise skip to the
      matching ELSE/ENDIF. }
    if not Self.TestCondition(DirectiveArg(AText)) then
      SkipToElseOrEndif();
  end
  else if AName = 'IFNDEF' then
  begin
    { Keep the body when the symbol is NOT defined. }
    if Self.TestCondition(DirectiveArg(AText)) then
      SkipToElseOrEndif();
  end
  else if AName = 'ELSE' then
    { Reaching an ELSE in normal token flow means the preceding IFDEF/IFNDEF
      branch was taken (we only get here from inside an active branch), so
      skip the else body to the matching ENDIF. }
    SkipToEndif()
  else
    Self.RejectUnsupportedDirective(AName, ALine, ACol);
end;

function TLexer.Next: TToken;
var
  raw:  TFpgPasToken;
  text: string;
  dname: string;
  PT:   TPendingToken;
begin
  { Drain any tokens queued by an EMBED/EMBEDSTR expansion first.  The queue
    is emptied and reset once exhausted so a later directive starts clean. }
  if FPendingIdx < FPending.Count then
  begin
    PT := TPendingToken(FPending.Items[FPendingIdx]);
    FPendingIdx := FPendingIdx + 1;
    Result.Kind  := PT.Kind;
    Result.Value := PT.Value;
    Result.Line  := PT.Line;
    Result.Col   := PT.Col;
    if FPendingIdx >= FPending.Count then
    begin
      FPending.Clear();
      FPendingIdx := 0;
    end;
    Exit;
  end;
  while True do
  begin
    raw := FTok.NextToken();
    if raw.Kind in [fptkWhitespace, fptkLineEnding, fptkComment] then
      Continue;
    if raw.Kind = fptkDirective then
    begin
      text  := FTok.TokenText();
      dname := DirectiveName(text);
      if ((dname = 'EMBED') or (dname = 'EMBEDSTR')) and FDiscoverEmbedsOnly then
      begin
        text := Self.ResolveEmbedPath(DirectiveRawArg(text));
        if FEmbedded.IndexOf(text) < 0 then
          FEmbedded.Add(text);
        Continue;
      end;
      if (dname = 'EMBED') or (dname = 'EMBEDSTR') then
      begin
        { These directives PRODUCE tokens rather than gating them, so they
          cannot be silently consumed like the rest.  Expand, then re-enter
          Next() to serve the first queued token. }
        if dname = 'EMBED' then
          Self.ExpandEmbed(text, raw.Line, raw.Column)
        else
          Self.ExpandEmbedStr(text, raw.Line, raw.Column);
        Result := Self.Next();
        Exit;
      end
      else
        Self.ApplyDirective(dname, text, raw.Line, raw.Column);
      { ENDIF and all other directives (e.g. H+, mode ...): silently
        consumed. }
      Continue;
    end;
    Break;
  end;

  Result.Line := raw.Line;
  Result.Col  := raw.Column;

  { The tokeniser takes the rest of the line (of the source, for a text
    block) as the string; compiling that would accept the mistake. }
  if raw.Unterminated then
    raise Exception.Create(Format(
      'Unterminated string literal: the closing quote is missing at line %d col %d in %s',
      [raw.Line, raw.Column, FFilename]));

  case raw.Kind of
    fptkEOF:
      begin
        Result.Kind  := tkEOF;
        Result.Value := '';
      end;

    fptkKeyword:
      begin
        text := FTok.TokenTextUpper();
        Result.Kind  := MapKeyword(text);
        if Result.Kind = tkAsmBlock then
          { Capture the whole 'asm' ... 'end' block as verbatim text — its
            content is GNU/AT&T assembly, not Pascal, so it must not be
            tokenised.  ReadAsmBody drives the tokeniser to the matching
            'end' and slices the raw source. }
          Result.Value := Self.ReadAsmBody()
        else
          Result.Value := FTok.TokenText();
      end;

    fptkIdentifier:
      begin
        text := FTok.TokenTextUpper();
        if      text = 'VIRTUAL'  then Result.Kind := tkVirtual
        else if text = 'OVERRIDE' then Result.Kind := tkOverride
        else if text = 'EXTERNAL' then Result.Kind := tkExternal
        else if text = 'EXIT'           then Result.Kind := tkExit
        else if text = 'BREAK'          then Result.Kind := tkBreak
        else if text = 'CONTINUE'       then Result.Kind := tkContinue
        else if text = 'INITIALIZATION' then Result.Kind := tkInitialization
        else if text = 'FINALIZATION'   then Result.Kind := tkFinalization
        else if text = 'CASE'     then Result.Kind := tkCase
        else if text = 'OF'       then Result.Kind := tkOf
        else if text = 'CONST'    then Result.Kind := tkConst
        else if text = 'OUT'      then Result.Kind := tkOut
        else                           Result.Kind := tkIdent;
        Result.Value := FTok.TokenText();
      end;

    fptkNumber:
      begin
        { Float only if it is a plain decimal literal (no $ % & prefix) and
          contains a decimal point or exponent marker.  Hex digits A-F and
          underscore groups like $FF_EC must not be misclassified as floats. }
        if (StrAt(FTok.TokenText(), 0) <> Ord('$')) and
           (StrAt(FTok.TokenText(), 0) <> Ord('%')) and
           (StrAt(FTok.TokenText(), 0) <> Ord('&')) and
           ((StrPos('.', FTok.TokenText()) >= 0) or
            (StrPos('e', FTok.TokenText()) >= 0) or
            (StrPos('E', FTok.TokenText()) >= 0)) then
          Result.Kind := tkFloatLit
        else
          Result.Kind := tkIntLit;
        Result.Value := FTok.TokenText();
      end;

    fptkString:
      begin
        Result.Kind  := tkStringLit;
        Result.Value := UnescapeString(FTok.TokenText());
      end;

    fptkTextBlock:
      begin
        Result.Kind  := tkStringLit;
        Result.Value := ProcessTextBlock(FTok.TokenText());
      end;

    fptkSymbol:
      begin
        text := FTok.TokenText();
        if      text = ':=' then Result.Kind := tkAssign
        else if text = '='  then Result.Kind := tkEquals
        else if text = '<>' then Result.Kind := tkNotEquals
        else if text = '<=' then Result.Kind := tkLessEqual
        else if text = '>=' then Result.Kind := tkGreaterEqual
        else if text = '<'  then Result.Kind := tkLessThan
        else if text = '>'  then Result.Kind := tkGreaterThan
        else if text = ':'  then Result.Kind := tkColon
        else if text = '('  then Result.Kind := tkLParen
        else if text = ')'  then Result.Kind := tkRParen
        else if text = '['  then Result.Kind := tkLBracket
        else if text = ']'  then Result.Kind := tkRBracket
        else if text = ','  then Result.Kind := tkComma
        else if text = ';'  then Result.Kind := tkSemicolon
        else if text = '..' then Result.Kind := tkDotDot
        else if text = '.'  then Result.Kind := tkDot
        else if text = '+'  then Result.Kind := tkPlus
        else if text = '->' then Result.Kind := tkArrow
        else if text = '-'  then Result.Kind := tkMinus
        else if text = '*'  then Result.Kind := tkStar
        else if text = '/'  then Result.Kind := tkSlash
        else if text = '^'  then Result.Kind := tkCaret
        else if text = '@'  then Result.Kind := tkAt
        else
          raise Exception.Create(Format(
            'Unexpected symbol ''%s'' at line %d col %d',
            [text, raw.Line, raw.Column]));
        Result.Value := text;
      end;

  else
    raise Exception.Create(Format(
      'Unexpected token kind %d at line %d col %d',
      [Ord(raw.Kind), raw.Line, raw.Column]));
  end;
end;

function TokenKindName(AKind: TTokenKind): string;
begin
  case AKind of
    tkEOF:            Result := '<eof>';
    tkIntLit:         Result := 'integer literal';
    tkFloatLit:       Result := 'float literal';
    tkStringLit:      Result := 'string literal';
    tkInitialization: Result := 'initialization';
    tkFinalization:   Result := 'finalization';
    tkProgram:        Result := 'program';
    tkUses:           Result := 'uses';
    tkType:           Result := 'type';
    tkRecord:         Result := 'record';
    tkPacked:         Result := 'packed';
    tkClass:          Result := 'class';
    tkProcedure:      Result := 'procedure';
    tkFunction:       Result := 'function';
    tkVar:            Result := 'var';
    tkThreadVar:      Result := 'threadvar';
    tkBegin:          Result := 'begin';
    tkEnd:            Result := 'end';
    tkIf:             Result := 'if';
    tkThen:           Result := 'then';
    tkElse:           Result := 'else';
    tkWhile:          Result := 'while';
    tkDo:             Result := 'do';
    tkFor:            Result := 'for';
    tkTo:             Result := 'to';
    tkDownto:         Result := 'downto';
    tkRepeat:         Result := 'repeat';
    tkUntil:          Result := 'until';
    tkTry:            Result := 'try';
    tkFinally:        Result := 'finally';
    tkExcept:         Result := 'except';
    tkRaise:          Result := 'raise';
    tkNil:            Result := 'nil';
    tkUnit:           Result := 'unit';
    tkIntf:           Result := 'interface';
    tkImplementation: Result := 'implementation';
    tkVirtual:        Result := 'virtual';
    tkOverride:       Result := 'override';
    tkExternal:       Result := 'external';
    tkIs:             Result := 'is';
    tkAs:             Result := 'as';
    tkAnd:            Result := 'and';
    tkOr:             Result := 'or';
    tkNot:            Result := 'not';
    tkExit:           Result := 'exit';
    tkBreak:          Result := 'break';
    tkContinue:       Result := 'continue';
    tkInherited:      Result := 'inherited';
    tkCase:           Result := 'case';
    tkOf:             Result := 'of';
    tkArray:          Result := 'array';
    tkSet:            Result := 'set';
    tkIn:             Result := 'in';
    tkShl:            Result := 'shl';
    tkShr:            Result := 'shr';
    tkSar:            Result := 'sar';
    tkXor:            Result := 'xor';
    tkConst:          Result := 'const';
    tkOut:            Result := 'out';
    tkConstructor:    Result := 'constructor';
    tkDestructor:     Result := 'destructor';
    tkAsmBlock:       Result := 'asm block';
    tkIdent:          Result := 'identifier';
    tkPlus:           Result := '+';
    tkMinus:          Result := '-';
    tkStar:           Result := '*';
    tkSlash:          Result := '/';
    tkDiv:            Result := 'div';
    tkMod:            Result := 'mod';
    tkAssign:         Result := ':=';
    tkArrow:          Result := '->';
    tkEquals:         Result := '=';
    tkNotEquals:      Result := '<>';
    tkLessThan:       Result := '<';
    tkGreaterThan:    Result := '>';
    tkLessEqual:      Result := '<=';
    tkGreaterEqual:   Result := '>=';
    tkColon:          Result := ':';
    tkLParen:         Result := '(';
    tkRParen:         Result := ')';
    tkLBracket:       Result := '[';
    tkRBracket:       Result := ']';
    tkComma:          Result := ',';
    tkSemicolon:      Result := ';';
    tkDot:            Result := '.';
    tkDotDot:         Result := '..';
    tkCaret:          Result := '^';
    tkAt:             Result := '@';
  else
    Result := '<unknown(' + IntToStr(Ord(AKind)) + ')>';
  end;
end;

end.
