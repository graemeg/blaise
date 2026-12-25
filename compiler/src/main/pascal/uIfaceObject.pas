{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  uIfaceObject.pas author: Andrew Haines
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ uIfaceObject — embed / extract TUnitInterface (.bif) blobs inside
  object files.

  Why: keep .bif and .o in lock-step.  When the iface lives as its
  own file next to the .o, a build-system glitch or stale copy can
  produce a mismatch where the compiler trusts an interface for
  symbols that the object file no longer exports.  Embedding the
  bytes inside the .o makes the artefacts inseparable — copying
  the .o brings the iface along, and a regenerated .o can't carry
  an older iface by accident.

  Implementation: direct ELF section read/append via uElfObject —
  no objcopy / binutils dependency.  The section is marked
  SHF_EXCLUDE so GNU ld drops it from the final executable but
  preserves it through `ar` archives and `ld -r` partial links.

  Format abstraction:
    * ELF (Linux): section '.blaise.iface'.
    * PE/COFF (Windows): section name is shortened to '.bliface'
      (8 chars).  Not implemented yet but the section-name
      constant + format-dispatch shape leaves room. }

unit uIfaceObject;

interface

uses
  Classes, SysUtils, streams, uElfObject, blaise.machoreader;

type
  TObjectFormat = (ofELF, ofMachO);

const
  IFACE_SECTION_ELF    = '.blaise.iface';
  IFACE_SECTION_PECOFF = '.bliface';
  { Mach-O names sections as (segment, section), both capped at 16 chars.  The
    linker already drops this pair (blaise.linker.macho.pas). }
  IFACE_SEGMENT_MACHO  = '__BLAISE';
  IFACE_SECTION_MACHO  = '__blaise_iface';

{ Sniff an object file's container format from its magic.  Unknown or
  unreadable falls back to ofELF, which is the historical assumption. }
function DetectObjectFormat(const APath: string): TObjectFormat;

{ Read a .bif (or any) file as a byte string; '' when unreadable.  Named
  distinctly from blaise.elfreader's ReadWholeFile, which is also in scope. }
function ReadBifBytes(const APath: string): string;

{ Embed ABifFile bytes into AObjectFile under a non-loaded metadata section.
  Returns True on success.

  ELF only.  Mach-O objects get their iface section from the WRITER, before the
  object is serialised (TArm64Assembler.IfacePayload) — inserting a section into
  a FINISHED Mach-O would mean shifting every file offset in its load commands,
  and we own the writer, so there is no reason to.  Reading below handles both. }
function EmbedBifInObject(const AObjectFile, ABifFile: string;
                          AFormat: TObjectFormat): Boolean;

{ Extract the embedded iface bytes into a fresh path and return
  it.  Returns '' on absence or any failure.  Caller deletes. }
function ExtractBifFromObject(const AObjectFile: string;
                              AFormat: TObjectFormat): string;

{ Convenience: extract and load as a string.  Empty on absence. }
function LoadEmbeddedBifString(const AObjectFile: string;
                               AFormat: TObjectFormat): string;

{ False when AData, the bytes of an object file, ends before a part that its
  own headers name: a copy or a write was interrupted.  The interface section
  may still be complete then, so its presence says nothing about the rest. }
function ObjectIsWhole(const AData: string): Boolean;

implementation

{ The ACount-byte little-endian number at AOff; -1 when it lies outside. }
function NumberAt(const AData: string; AOff: Int64; ACount: Int): Int64;
var
  I: Int;
begin
  if (AOff < 0) or (AOff + ACount > Length(AData)) then
    Exit(-1);
  Result := 0;
  for I := ACount - 1 downto 0 do
    Result := (Result shl 8) or OrdAt(AData, Int(AOff) + I);
end;

{ An ELF64 object: the section headers and what each describes. }
function ElfIsWhole(const AData: string): Boolean;
const
  NoBits = 8;
var
  Table, Hdr, HdrSize, Count, I: Int64;
begin
  Table := NumberAt(AData, 40, 8);
  HdrSize := NumberAt(AData, 58, 2);
  Count := NumberAt(AData, 60, 2);
  if (Table < 0) or (HdrSize < 0) or (Count < 0) or
     (Table + HdrSize * Count > Length(AData)) then
    Exit(False);
  for I := 0 to Count - 1 do
  begin
    Hdr := Table + I * HdrSize;
    if (NumberAt(AData, Hdr + 4, 4) <> NoBits) and
       (NumberAt(AData, Hdr + 24, 8) + NumberAt(AData, Hdr + 32, 8) >
        Length(AData)) then
      Exit(False);
  end;
  Result := True;
end;

{ A 64-bit Mach-O object: the load commands, and the segments, relocations and
  symbols they describe. }
function MachOIsWhole(const AData: string): Boolean;
const
  LcSymtab = 2;
  LcSegment64 = $19;
var
  Cmd, Size, Sec, I, J: Int64;

  function Fits(AOff, ASize: Int64): Boolean;
  begin
    Result := AOff + ASize <= Length(AData);
  end;

begin
  Result := False;
  Cmd := 32;
  for I := 1 to NumberAt(AData, 16, 4) do
  begin
    Size := NumberAt(AData, Cmd + 4, 4);
    if (Size < 8) or not Fits(Cmd, Size) then Exit;
    case NumberAt(AData, Cmd, 4) of
      LcSegment64:
        begin
          if not Fits(NumberAt(AData, Cmd + 40, 8),
                      NumberAt(AData, Cmd + 48, 8)) then Exit;
          for J := 0 to NumberAt(AData, Cmd + 64, 4) - 1 do
          begin
            Sec := Cmd + 72 + J * 80;
            if not Fits(NumberAt(AData, Sec + 56, 4),
                        8 * NumberAt(AData, Sec + 60, 4)) then Exit;
          end;
        end;
      LcSymtab:
        if not Fits(NumberAt(AData, Cmd + 8, 4),
                    16 * NumberAt(AData, Cmd + 12, 4)) or
           not Fits(NumberAt(AData, Cmd + 16, 4),
                    NumberAt(AData, Cmd + 20, 4)) then Exit;
    end;
    Cmd := Cmd + Size;
  end;
  Result := NumberAt(AData, 16, 4) >= 0;
end;

function ObjectIsWhole(const AData: string): Boolean;
begin
  case NumberAt(AData, 0, 4) of
    $464C457F: Result := ElfIsWhole(AData);
    $FEEDFACF: Result := MachOIsWhole(AData);
  else
    Result := Length(AData) >= 4;
  end;
end;

function SectionName(AFormat: TObjectFormat): string;
begin
  { Mach-O never reaches here — its (segment, section) pair needs two names, so
    every Mach-O path is routed before this point. }
  if AFormat = ofELF then
    Result := IFACE_SECTION_ELF
  else if AFormat = ofMachO then
    Result := IFACE_SECTION_MACHO
  else
    Result := IFACE_SECTION_PECOFF;
end;

function ReadFileAsString(const APath: string): string;
var
  FIn: TFileInputStream;
begin
  Result := '';
  FIn := TFileInputStream.Create(APath);
  try
    SetLength(Result, Int(FIn.Size()));
    if Length(Result) > 0 then
      FIn.Read(PChar(Result), Length(Result));
  finally
    FIn.Free();
  end;
end;

function DetectObjectFormat(const APath: string): TObjectFormat;
var
  Head: string;
  FIn:  TFileInputStream;
begin
  Result := ofELF;
  Head := '';
  try
    FIn := TFileInputStream.Create(APath);
    try
      if FIn.Size() < 4 then Exit;
      SetLength(Head, 4);
      FIn.Read(PChar(Head), 4);
    finally
      FIn.Free();
    end;
  except
    on E: Exception do Exit;
  end;
  { Mach-O 64-bit little-endian: CF FA ED FE.  ELF: 7F 'E' 'L' 'F'. }
  if (OrdAt(Head, 0) = $CF) and (OrdAt(Head, 1) = $FA) and
     (OrdAt(Head, 2) = $ED) and (OrdAt(Head, 3) = $FE) then
    Result := ofMachO;
end;

function ReadBifBytes(const APath: string): string;
begin
  Result := '';
  try
    Result := ReadFileAsString(APath);
  except
    on E: Exception do Result := '';
  end;
end;

{ The Mach-O read arm: parse the object and hand back the iface section's
  bytes.  '' when the object carries no such section. }
function ReadMachOIface(const AObjectFile: string): string;
var
  Bytes: string;
  F:     TMachOFile;
  Sec:   TMoSection;
begin
  Result := '';
  Bytes := ReadBifBytes(AObjectFile);
  if Bytes = '' then Exit;
  try
    F := ParseMachO(Bytes, AObjectFile);
  except
    on E: Exception do Exit;
  end;
  try
    Sec := F.FindSection(IFACE_SEGMENT_MACHO, IFACE_SECTION_MACHO);
    if Sec <> nil then
      Result := Sec.Data;
  finally
    F.Free();
  end;
end;

function EmbedBifInObject(const AObjectFile, ABifFile: string;
                          AFormat: TObjectFormat): Boolean;
var
  Bytes: string;
begin
  Result := False;
  try
    Bytes := ReadFileAsString(ABifFile);
    AppendSection(AObjectFile, SectionName(AFormat), Bytes);
    Result := True;
  except
    on E: EElfObject do
      WriteLn(StdErr, 'embed iface failed: ', Exception(E).Message);
    on E: Exception do
      WriteLn(StdErr, 'embed iface failed: ', Exception(E).Message);
  end;
end;

function ExtractBifFromObject(const AObjectFile: string;
                              AFormat: TObjectFormat): string;
var
  Data:    string;
  TmpPath: string;
  FOut:    TFileOutputStream;
begin
  Result := '';
  if AFormat = ofMachO then
  begin
    Data := ReadMachOIface(AObjectFile);
    if Data = '' then Exit;
  end
  else
  try
    if not ReadSection(AObjectFile, SectionName(AFormat), Data) then
      Exit;
    if Data = '' then
      Exit;
  except
    on E: EElfObject do
    begin
      Exit;
    end;
  end;
  TmpPath := AObjectFile + '.bifx.tmp';
  try
    FOut := TFileOutputStream.Create(TmpPath);
    try
      if Length(Data) > 0 then
        FOut.Write(PChar(Data), Length(Data));
    finally
      FOut.Close();
      FOut.Free();
    end;
    Result := TmpPath;
  except
    on E: Exception do
    begin
      if FileExists(TmpPath) then DeleteFile(TmpPath);
    end;
  end;
end;

function LoadEmbeddedBifString(const AObjectFile: string;
                               AFormat: TObjectFormat): string;
begin
  Result := '';
  if AFormat = ofMachO then
  begin
    Result := ReadMachOIface(AObjectFile);
    Exit;
  end;
  try
    ReadSection(AObjectFile, SectionName(AFormat), Result);
  except
    on E: EElfObject do
      Result := '';
  end;
end;

end.
