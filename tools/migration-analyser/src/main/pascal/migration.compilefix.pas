{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Migration.CompileFix;

{ blaise-migrate compile-fix: the changes that need the compiler's knowledge.
  The program is compiled; the first error is read; if its message names a
  mechanical fix (a bare call needing (), a method needing 'overload', a
  unit missing from uses), the fix is applied and the program compiled
  again, until it compiles or an error has no mechanical fix.

  The compiler's diagnostic is the fix suggestion: it names the identifier
  and its position, and the token stream places the edit exactly. }

interface

uses
  SysUtils, StrUtils, Generics.Collections, IO.Files, IO.Process,
  uPasTokeniser, Migration.Tokens;

type
  TCompileFixKind = (cfNone, cfParens, cfOverload, cfUses);

  TCompileDiagnostic = class
  public
    Kind: TCompileFixKind;
    { the identifier to call, or the method needing overload }
    Name: string;
    { the type declaring the method (cfOverload) }
    TypeName: string;
    { the unit to add (cfUses) }
    UnitName: string;
    Line: Int;
    Col: Int;
    { a file path (parse errors) or a unit name (semantic errors) }
    FileRef: string;
    { the error line as printed }
    Text: string;
  end;

{ The first error in a compiler's output, and the fix it names. }
function ParseDiagnostic(const AOutput: string): TCompileDiagnostic;

{ Insert () after the reference to AName (its last dotted part) reported at
  ALine, ACol.  False when there is no such reference without (). }
function ApplyParens(const ASource: string; ALine, ACol: Int;
  const AName: string; out ANew: string): Boolean;

{ Add 'overload;' to every declaration of AMethod in type ATypeName that
  lacks it. }
function ApplyOverload(const ASource, ATypeName, AMethod: string;
  out ANew: string): Boolean;

{ Add AUnit to the first uses clause. }
function ApplyUses(const ASource, AUnit: string; out ANew: string): Boolean;

{ The compile-fix command: ParamStr(2) onwards.  Returns the exit code. }
function RunCompileFix: Int;

implementation

{ The text between the first "'" after AFrom in S and the next "'". }
function QuotedAfter(const S, AFrom: string): string;
var
  P, Q: Int;
begin
  Result := '';
  P := Pos(AFrom, S);
  if P < 0 then
    Exit;
  P := P + Length(AFrom);
  if (P < Length(S)) and (OrdAt(S, P) = 39) then
    Inc(P);
  Q := PosEx('''', S, P);
  if Q < 0 then
    Exit;
  Result := Copy(S, P, Q - P);
end;

{ The stdlib unit declaring AName, for names Blaise keeps in a different
  unit from Free Pascal or Delphi (TrimLeft is in StrUtils, FindFiles in
  IO.Files).  The compiler names the unit itself only when it is already
  loaded; '' when unknown. }
function StdlibUnitOf(const AName: string): string;
const
  StrUtilsNames: array[0..27] of string = ('STARTSSTR', 'ENDSSTR',
    'STARTSTEXT', 'ENDSTEXT', 'CONTAINSSTR', 'CONTAINSTEXT', 'LEFTSTR',
    'RIGHTSTR', 'MIDSTR', 'INDEXSTR', 'INDEXTEXT', 'REPLACE', 'REPLACEALL',
    'DUPESTRING', 'REVERSESTRING', 'STUFFSTRING', 'TRIMLEFT', 'TRIMRIGHT',
    'PADLEFT', 'PADRIGHT', 'COUNTOCCURRENCES', 'REMOVEPREFIX',
    'REMOVESUFFIX', 'ISEMPTYORWHITESPACE', 'JOINSTR', 'SPLITCHAR',
    'SPLITLINES', 'JOINLIST');
  FileNames: array[0..11] of string = ('FINDFILES', 'MATCHGLOB',
    'LISTDIRECTORY', 'ISWRITABLE', 'ISREADABLE', 'ISEXECUTABLE', 'COPYFILE',
    'COPYTREE', 'MOVEPATH', 'DELETETREE', 'DELETEDIRECTORY', 'GETFILEKIND');
  CollectionNames: array[0..6] of string = ('TLIST', 'TDICTIONARY',
    'TSTACK', 'TQUEUE', 'TSET', 'TORDEREDDICTIONARY', 'IMAP');
var
  U: string;
  I: Int;
begin
  U := UpperCase(AName);
  if Pos('<', U) >= 0 then
    U := Copy(U, 0, Pos('<', U));
  for I := 0 to High(StrUtilsNames) do
    if StrUtilsNames[I] = U then
      Exit('StrUtils');
  for I := 0 to High(FileNames) do
    if FileNames[I] = U then
      Exit('IO.Files');
  for I := 0 to High(CollectionNames) do
    if CollectionNames[I] = U then
      Exit('Generics.Collections');
  Result := '';
end;

function ParseDiagnostic(const AOutput: string): TCompileDiagnostic;
var
  Lines: TList<string>;
  I, P, Q: Int;
  L, Rest, Num: string;
begin
  Result := TCompileDiagnostic.Create();
  Result.Kind := cfNone;
  Lines := SplitLines(AOutput);
  L := '';
  for I := 0 to Lines.Count - 1 do
    if (Pos('error', LowerCase(Lines[I])) >= 0) and
       not StartsStr('note:', Lines[I]) then
    begin
      L := Lines[I];
      Break;
    end;
  if L = '' then
    Exit;
  Result.Text := L;
  { the position: " at line N col M in REF" }
  P := Pos(' at line ', L);
  if P < 0 then
    Exit;
  Rest := Copy(L, P + 9, Length(L) - P - 9);
  Q := Pos(' col ', Rest);
  if Q < 0 then
    Exit;
  Result.Line := StrToIntDef(Copy(Rest, 0, Q), 0);
  Rest := Copy(Rest, Q + 5, Length(Rest) - Q - 5);
  Q := Pos(' in ', Rest);
  if Q < 0 then
    Exit;
  Num := Copy(Rest, 0, Q);
  Result.Col := StrToIntDef(Num, 0);
  Rest := Copy(Rest, Q + 4, Length(Rest) - Q - 4);
  Q := 0;
  while (Q < Length(Rest)) and (OrdAt(Rest, Q) <> 32) and
        (OrdAt(Rest, Q) <> 41) do
    Inc(Q);
  Result.FileRef := Copy(Rest, 0, Q);
  if Pos('which is not in the uses clause', L) >= 0 then
  begin
    Result.Kind := cfUses;
    Result.UnitName := QuotedAfter(L, 'is declared in unit ');
  end
  else if Pos('Bare reference to ''', L) >= 0 then
  begin
    Result.Kind := cfParens;
    Result.Name := QuotedAfter(L, 'Bare reference to ');
  end
  else if Pos('Unknown class method ''', L) >= 0 then
  begin
    Result.Kind := cfParens;
    Result.Name := QuotedAfter(L, 'Unknown class method ');
  end
  else if Pos('Unknown static member ''', L) >= 0 then
  begin
    Result.Kind := cfParens;
    Result.Name := QuotedAfter(L, 'Unknown static member ');
  end
  else if (StartsText('Semantic error: Undeclared ', L) or
           StartsText('Semantic error: Unknown type ', L)) and
          (StdlibUnitOf(QuotedAfter(L, '''')) <> '') then
  begin
    { the unit is not loaded, so the compiler cannot name it }
    Result.Kind := cfUses;
    Result.UnitName := StdlibUnitOf(QuotedAfter(L, ''''));
  end
  else if Pos('(missing ''overload'' directive?)', L) >= 0 then
  begin
    Result.Kind := cfOverload;
    Rest := QuotedAfter(L, 'Duplicate method ');
    P := Pos('.', Rest);
    if P >= 0 then
    begin
      Result.TypeName := Copy(Rest, 0, P);
      Result.Name := Copy(Rest, P + 1, Length(Rest) - P - 1);
    end
    else
      Result.Kind := cfNone;
  end;
end;

function LastPart(const AName: string): string;
var
  I: Int;
begin
  Result := AName;
  for I := Length(AName) - 1 downto 0 do
    if OrdAt(AName, I) = 46 then
      Exit(Copy(AName, I + 1, Length(AName) - I - 1));
end;

function InsertAt(const S: string; AOffset: Int; const AText: string): string;
begin
  Result := Copy(S, 0, AOffset) + AText +
    Copy(S, AOffset, Length(S) - AOffset);
end;

function ApplyParens(const ASource: string; ALine, ACol: Int;
  const AName: string; out ANew: string): Boolean;
var
  T: TSourceTokens;
  I, Best, Before: Int;
  U: string;
begin
  ANew := ASource;
  T := TSourceTokens.Create(ASource);
  U := UpperCase(LastPart(AName));
  Best := -1;
  Before := -1;
  for I := 0 to T.Count() - 1 do
    if (T[I].Line = ALine) and (T[I].Upper = U) then
    begin
      if (T[I].Col >= ACol) and (Best < 0) then
        Best := I
      else if T[I].Col < ACol then
        Before := I;
    end;
  if Best < 0 then
    Best := Before;
  if Best < 0 then
    { an expression continued from the line before: its last reference }
    for I := 0 to T.Count() - 1 do
      if (T[I].Line = ALine - 1) and (T[I].Upper = U) and
         not T[I + 1].IsSym('(') then
        Best := I;
  if (Best < 0) or T[Best + 1].IsSym('(') then
    Exit(False);
  ANew := InsertAt(ASource, T[Best].EndOffset(), '()');
  Result := True;
end;

function IsDirectiveWord(const AUpper: string): Boolean;
begin
  Result := (AUpper = 'OVERLOAD') or (AUpper = 'VIRTUAL') or
    (AUpper = 'OVERRIDE') or (AUpper = 'ABSTRACT') or
    (AUpper = 'REINTRODUCE') or (AUpper = 'FINAL') or
    (AUpper = 'STATIC') or (AUpper = 'INLINE') or (AUpper = 'CDECL') or
    (AUpper = 'DEPRECATED') or (AUpper = 'DYNAMIC') or
    (AUpper = 'MESSAGE');
end;

function ApplyOverload(const ASource, ATypeName, AMethod: string;
  out ANew: string): Boolean;
var
  T: TSourceTokens;
  I, J, Depth, Body: Int;
  U, M: string;
  HasOverload: Boolean;
  Inserts: TList<Int>;
begin
  ANew := ASource;
  Result := False;
  T := TSourceTokens.Create(ASource);
  U := UpperCase(ATypeName);
  M := UpperCase(AMethod);
  Body := -1;
  for I := 0 to T.Count() - 1 do
    if (T[I].Upper = U) and T[I + 1].IsSym('=') and
       ((T[I + 2].Upper = 'CLASS') or (T[I + 2].Upper = 'RECORD') or
        (T[I + 2].Upper = 'INTERFACE')) and not T[I + 3].IsSym(';') then
    begin
      Body := I + 3;
      Break;
    end;
  if Body < 0 then
    Exit;
  Inserts := TList<Int>.Create();
  Depth := 0;
  I := Body;
  while (I < T.Count()) and not ((Depth = 0) and (T[I].Upper = 'END')) do
  begin
    if (T[I].Upper = 'RECORD') or ((T[I].Upper = 'CLASS') and
       T[I - 1].IsSym('=')) then
      Inc(Depth)
    else if T[I].Upper = 'END' then
      Dec(Depth)
    else if (Depth = 0) and ((T[I].Upper = 'PROCEDURE') or
            (T[I].Upper = 'FUNCTION') or (T[I].Upper = 'CONSTRUCTOR') or
            (T[I].Upper = 'DESTRUCTOR')) and (T[I + 1].Upper = M) then
    begin
      { the header's closing ';', outside parentheses }
      J := I + 2;
      Depth := 0;
      while J < T.Count() do
      begin
        if T[J].IsSym('(') then
          Inc(Depth)
        else if T[J].IsSym(')') then
          Dec(Depth)
        else if (Depth = 0) and T[J].IsSym(';') then
          Break;
        Inc(J);
      end;
      Depth := 0;
      { its directives }
      HasOverload := False;
      I := J + 1;
      while T[I].IsWord() and IsDirectiveWord(T[I].Upper) do
      begin
        if T[I].Upper = 'OVERLOAD' then
          HasOverload := True;
        while (I < T.Count()) and not T[I].IsSym(';') do
          Inc(I);
        Inc(I);
      end;
      if not HasOverload then
        Inserts.Add(T[J].EndOffset());
      Continue;
    end;
    Inc(I);
  end;
  for I := Inserts.Count - 1 downto 0 do
    ANew := InsertAt(ANew, Inserts[I], ' overload;');
  Result := Inserts.Count > 0;
end;

function ApplyUses(const ASource, AUnit: string; out ANew: string): Boolean;
var
  T: TSourceTokens;
  C: TUsesClause;
  I: Int;
begin
  ANew := ASource;
  T := TSourceTokens.Create(ASource);
  if T.HasUnit(AUnit) then
    Exit(False);
  if T.UsesClauses.Count > 0 then
  begin
    C := T.UsesClauses[0];
    if C.SemiTok < 0 then
      Exit(False);
    ANew := InsertAt(ASource, T[C.SemiTok].Offset, ', ' + AUnit);
    Exit(True);
  end;
  for I := 0 to T.Count() - 1 do
    if ((T[I].Upper = 'INTERFACE') and T[I - 1].IsSym(';')) or
       ((I = 2) and (T[0].Upper = 'PROGRAM') and T[I].IsSym(';')) then
    begin
      ANew := InsertAt(ASource, T[I].EndOffset(), #10#10 + 'uses' + #10 +
        '  ' + AUnit + ';');
      Exit(True);
    end;
  Result := False;
end;

{ ---- the command ---- }

{ The file a diagnostic refers to: a path, or a unit name looked up beside
  the program and on the unit paths; the program itself as a last resort. }
function ResolveFile(const ARef, AProgram: string;
  AUnitPaths: TList<string>): string;
var
  Dirs: TList<string>;
  I, J: Int;
  Exts: array[0..3] of string;
  Base: string;
begin
  if FileExists(ARef) then
    Exit(ARef);
  Exts[0] := '.pas';
  Exts[1] := '.pp';
  Exts[2] := '.lpr';
  Exts[3] := '.dpr';
  Dirs := TList<string>.Create();
  Dirs.Add(ExtractFilePath(AProgram));
  for I := 0 to AUnitPaths.Count - 1 do
    Dirs.Add(IncludeTrailingPathDelimiter(AUnitPaths[I]));
  Base := LowerCase(ARef);
  for I := 0 to Dirs.Count - 1 do
    for J := 0 to 3 do
      if FileExists(Dirs[I] + Base + Exts[J]) then
        Exit(Dirs[I] + Base + Exts[J]);
  Result := AProgram;
end;

function TempOutput: string;
var
  Dir: string;
begin
  Dir := GetEnvironmentVariable('TMPDIR');
  if Dir = '' then
    Dir := GetEnvironmentVariable('TEMP');
  if Dir = '' then
    Dir := '/tmp';
  Result := IncludeTrailingPathDelimiter(Dir) + 'blaise-migrate-compile-fix';
end;

function RunCompileFix: Int;
var
  Compiler, ProgramPath, Arg, OutText, Path, Source, NewSource, What, Last: string;
  UnitPaths: TList<string>;
  Args: array of string;
  I, Round, MaxRounds, Changes: Int;
  R: TProcessOutput;
  D: TCompileDiagnostic;
  Ok: Boolean;
begin
  Compiler := 'blaise';
  ProgramPath := '';
  MaxRounds := 500;
  UnitPaths := TList<string>.Create();
  I := 2;
  while I <= ParamCount() do
  begin
    Arg := ParamStr(I);
    if (Arg = '--compiler') and (I < ParamCount()) then
    begin
      Inc(I);
      Compiler := ParamStr(I);
    end
    else if (Arg = '--unit-path') and (I < ParamCount()) then
    begin
      Inc(I);
      UnitPaths.Add(ParamStr(I));
    end
    else if (Arg = '--max') and (I < ParamCount()) then
    begin
      Inc(I);
      MaxRounds := StrToIntDef(ParamStr(I), 500);
    end
    else if StartsStr('--', Arg) or (ProgramPath <> '') then
    begin
      WriteLn(StdErr, 'blaise-migrate compile-fix: unexpected argument ', Arg);
      Exit(2);
    end
    else
      ProgramPath := Arg;
    Inc(I);
  end;
  if ProgramPath = '' then
  begin
    WriteLn(StdErr, 'usage: blaise-migrate compile-fix [--compiler PATH] ' +
      '[--unit-path DIR]... [--max N] <program.pas>');
    Exit(2);
  end;
  SetLength(Args, 4 + 2 * UnitPaths.Count);
  Args[0] := '--source';
  Args[1] := ProgramPath;
  Args[2] := '--output';
  Args[3] := TempOutput();
  for I := 0 to UnitPaths.Count - 1 do
  begin
    Args[4 + 2 * I] := '--unit-path';
    Args[5 + 2 * I] := UnitPaths[I];
  end;
  Changes := 0;
  Last := '';
  for Round := 1 to MaxRounds do
  begin
    R := RunProcess(Compiler, Args, '');
    OutText := R.Output + R.Error;
    D := ParseDiagnostic(OutText);
    if (R.ExitCode = 0) and (D.Text = '') then
    begin
      WriteLn(Format('compiled after %d change(s)', [Changes]));
      Exit(0);
    end;
    if D.Kind = cfNone then
    begin
      WriteLn(Format('%d change(s); no mechanical fix for:', [Changes]));
      if D.Text <> '' then
        WriteLn(D.Text)
      else
        Write(OutText);
      Exit(1);
    end;
    if D.Text = Last then
    begin
      WriteLn('stuck: the same error after its fix:');
      WriteLn(D.Text);
      Exit(1);
    end;
    Last := D.Text;
    Path := ResolveFile(D.FileRef, ProgramPath, UnitPaths);
    Source := ReadFile(Path);
    case D.Kind of
      cfParens:
        begin
          Ok := ApplyParens(Source, D.Line, D.Col, D.Name, NewSource);
          What := D.Name + '()';
        end;
      cfOverload:
        begin
          Ok := ApplyOverload(Source, D.TypeName, D.Name, NewSource);
          What := D.TypeName + '.' + D.Name + ' overload';
        end;
    else
      begin
        Ok := ApplyUses(Source, D.UnitName, NewSource);
        What := 'uses ' + D.UnitName;
      end;
    end;
    if not Ok then
    begin
      WriteLn(Format('%d change(s); cannot place the fix for:', [Changes]));
      WriteLn(D.Text);
      Exit(1);
    end;
    WriteFile(Path, NewSource);
    Inc(Changes);
    WriteLn(Format('%s:%d: %s', [Path, D.Line, What]));
  end;
  WriteLn(Format('stopped after %d round(s) (--max)', [MaxRounds]));
  Result := 1;
end;

end.
