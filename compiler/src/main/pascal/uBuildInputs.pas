{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit uBuildInputs;

{ What a compilation read, looked for and wrote: --emit-deps <file>.  A build
  tool keeps the list and need not run the compiler again while everything on
  it is unchanged.

  Whatever reads a file, a directory or an environment variable that can
  change the result records it here.  One that does not is a build that is
  wrongly thought to be up to date.

  A unit's worker thread reads its source again for the interface it writes,
  so recording an input is locked. }

interface

uses
  Classes;

const
  { The hash of a directory, file or variable that is not there. }
  AbsentHash = '-';

  { The environment variables that can change the result.  Those that only
    say where a cache is, or log, are left out. }
  BuildEnvironment: array[0..9] of string = (
    'BLAISE_BACKEND', 'BLAISE_RTL_SRC', 'BLAISE_PROMO_LIMIT',
    'BLAISE_PROMO_ONLY', 'BLAISE_INLINE_LIMIT', 'HOME', 'LD_LIBRARY_PATH',
    'LIBRARY_PATH', 'SDKROOT', 'SystemRoot');

{ FNV-1a 64 of AContent, as 16 hexadecimal digits.  Tells content apart; no
  protection against someone who wants two to agree. }
function HashBytes(const AContent: string): string;

{ The hash of the names in ADir a unit search can find: those ending in .pas
  or .o, in any case.  It is the sum (modulo 2^64) of the names' hashes, so
  their order does not matter. }
function HashOfUnitNames(const ADir: string): string;

{ Start recording, with nothing recorded.  Nothing is recorded before. }
procedure StartBuildInputs;
procedure StopBuildInputs;
function RecordingBuildInputs: Boolean;

{ APath was read and held ABytes. }
procedure RecordInput(const APath, ABytes: string);
{ APath was read; AHash is the HashBytes of what it held. }
procedure RecordInputHash(const APath, AHash: string);
{ APath was looked for and is not there. }
procedure RecordAbsent(const APath: string);
{ Units are searched for in ADir.  Its names are taken now or, for a
  directory this compilation writes to, when the list is written. }
procedure RecordUnitDir(const ADir: string; AWrittenTo: Boolean);
{ This compilation wrote APath.  What was in it before is no input. }
procedure RecordOutput(const APath: string);

{ The list, one entry a line and tab-separated: kind, hash, path or name. }
function BuildInputsText: string;

implementation

uses
  SysUtils, Generics.Collections;

var
  GLock: TCriticalSection;
  GRecording: Boolean;
  { path -> hash, in the order they were first recorded }
  GInputs: TStringList;
  GInputHash: TDictionary<string, string>;
  GAbsent: TStringList;
  GDirs: TStringList;
  GDirHash: TDictionary<string, string>;
  GOutputs: TStringList;

function Fnv1a64(const AContent: string): UInt64;
var
  B: Byte;
  Prime: UInt64;
begin
  Result := (UInt64($cbf29ce4) shl 32) or UInt64($84222325);
  Prime := (UInt64($00000100) shl 32) or UInt64($000001b3);
  for B in AContent do
  begin
    Result := Result xor UInt64(B);
    Result := Result * Prime;
  end;
end;

function HexOf(AValue: UInt64): string;
var
  I, Digit: Int;
begin
  Result := '';
  for I := 15 downto 0 do
  begin
    Digit := Int((AValue shr (I * 4)) and $f);
    if Digit < 10 then
      Result := Result + Chr(Ord('0') + Digit)
    else
      Result := Result + Chr(Ord('a') + Digit - 10);
  end;
end;

function HashBytes(const AContent: string): string;
begin
  Result := HexOf(Fnv1a64(AContent));
end;

function HashOfUnitNames(const ADir: string): string;
var
  Names: TStringList;
  I: Int;
  Ext: string;
  Sum: UInt64;
begin
  if not DirectoryExists(ADir) then
    Exit(AbsentHash);
  Sum := 0;
  Names := TStringList.Create();
  Names.Text := ListDir(ADir);
  for I := 0 to Names.Count - 1 do
  begin
    Ext := LowerCase(ExtractFileExt(Names.Strings[I]));
    if (Ext = '.pas') or (Ext = '.o') then
      Sum := Sum + Fnv1a64(Names.Strings[I]);
  end;
  Result := HexOf(Sum);
end;

function FullPath(const APath: string): string;
begin
  Result := ExcludeTrailingPathDelimiter(ExpandFileName(APath));
end;

procedure StartBuildInputs;
begin
  GLock := TCriticalSection.Create();
  GInputs := TStringList.Create();
  GInputHash := TDictionary<string, string>.Create();
  GAbsent := TStringList.Create();
  GAbsent.CaseSensitive := True;
  GDirs := TStringList.Create();
  GDirHash := TDictionary<string, string>.Create();
  GOutputs := TStringList.Create();
  GOutputs.CaseSensitive := True;
  GRecording := True;
end;

procedure StopBuildInputs;
begin
  GRecording := False;
end;

function RecordingBuildInputs: Boolean;
begin
  Result := GRecording;
end;

procedure RecordInput(const APath, ABytes: string);
begin
  if GRecording then
    RecordInputHash(APath, HashBytes(ABytes));
end;

procedure RecordInputHash(const APath, AHash: string);
var
  Path, Before: string;
begin
  if not GRecording then
    Exit;
  Path := FullPath(APath);
  GLock.Enter();
  try
    if not GInputHash.TryGetValue(Path, Before) then
    begin
      GInputs.Add(Path);
      GInputHash[Path] := AHash;
    end
    else if Before <> AHash then
      { It changed while this compilation ran, which may have used either.
        A hash no content has makes the list out of date from the start. }
      GInputHash[Path] := 'changed';
  finally
    GLock.Leave();
  end;
end;

procedure RecordAbsent(const APath: string);
var
  Path: string;
begin
  if not GRecording then
    Exit;
  Path := FullPath(APath);
  if GAbsent.IndexOf(Path) < 0 then
    GAbsent.Add(Path);
end;

procedure RecordUnitDir(const ADir: string; AWrittenTo: Boolean);
var
  Dir: string;
begin
  if not GRecording then
    Exit;
  Dir := FullPath(ADir);
  if not GDirHash.ContainsKey(Dir) then
    GDirs.Add(Dir);
  if AWrittenTo then
    GDirHash[Dir] := ''
  else if not GDirHash.ContainsKey(Dir) then
    GDirHash[Dir] := HashOfUnitNames(Dir);
end;

procedure RecordOutput(const APath: string);
var
  Path: string;
begin
  if not GRecording then
    Exit;
  Path := FullPath(APath);
  if GOutputs.IndexOf(Path) < 0 then
    GOutputs.Add(Path);
end;

function BuildInputsText: string;
var
  Lines: TStringList;
  I: Int;
  Hash, Value: string;
begin
  Lines := TStringList.Create();
  for I := 0 to GInputs.Count - 1 do
    if GOutputs.IndexOf(GInputs.Strings[I]) < 0 then
      Lines.Add('in'#9 + GInputHash[GInputs.Strings[I]] + #9 + GInputs.Strings[I]);
  for I := 0 to GAbsent.Count - 1 do
    Lines.Add('absent'#9 + AbsentHash + #9 + GAbsent.Strings[I]);
  for I := 0 to GDirs.Count - 1 do
  begin
    Hash := GDirHash[GDirs.Strings[I]];
    if Hash = '' then
      Hash := HashOfUnitNames(GDirs.Strings[I]);
    Lines.Add('dir'#9 + Hash + #9 + GDirs.Strings[I]);
  end;
  for I := Low(BuildEnvironment) to High(BuildEnvironment) do
  begin
    Value := GetEnvironmentVariable(BuildEnvironment[I]);
    if Value = '' then
      Hash := AbsentHash
    else
      Hash := HashBytes(Value);
    Lines.Add('env'#9 + Hash + #9 + BuildEnvironment[I]);
  end;
  for I := 0 to GOutputs.Count - 1 do
    Lines.Add('out'#9 + AbsentHash + #9 + GOutputs.Strings[I]);
  Result := Lines.Text;
end;

end.
