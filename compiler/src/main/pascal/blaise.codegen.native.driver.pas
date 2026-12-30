{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit blaise.codegen.native.driver;

{ TBackendDriver subclass for the native backend.

  Shape of the driver:

    * The "IR" the native codegen emits IS the target .s assembly text,
      so IRFileExt is '.s' and no lowering tool runs before the link.

    * Linking honours --assembler: external (default) feeds the .s to
      the cc driver; internal assembles in-process via AssembleToObject
      and only shells out for the final link.

    * SupportsIncremental / SupportsWarmCache are True: the native pipeline
      writes a self-contained per-unit .o (its assembly, assembled to an object,
      with the .bif iface embedded) so the --incremental worker pool runs on the
      native backend directly.  Unit objects are compiled in separate-compilation
      mode (FSeparateCompile) — they omit the once-per-program TObject/
      TCustomAttribute system defs (the program object provides the single
      global definition) and carry their own file-local string literals.

  Architecture follows Andrew Haines' unify_backend_interface proposal.

  Pull this unit into Blaise.pas's uses clause; the initialization block
  registers the singleton driver. }

interface

uses
  Classes,
  blaise.codegen,
  blaise.codegen.native,
  blaise.codegen.target,
  blaise.codegen.driver;

{ True when ASymbol is a symbol the COMPILER or its RTL defines, not one the C
  world could ever supply (uRtlNames: typeinfo.TFoo, _StringRelease,
  runtime.str.WriteDecimal).  Such a name
  turning up unresolved at link is a codegen defect, never a missing libc
  binding — see the pre-link probe in LinkViaInternalLinker. }
function IsCompilerEmittedSymbol(const ASymbol: string): Boolean;

type
  TNativeBackendDriver = class(TBackendDriver)
  public
    function Kind: TBackendKind; override;
    function Name: string; override;
    function IRFileExt: string; override;
    function CreateCodeGen(AOpts: TBackendOpts): ICodeGen; override;
    function CreateUnitCodeGen(AOpts: TBackendOpts): ICodeGen; override;
    function LinkProgram(const AIRFile, AOutputFile: string;
      AOpts: TBackendOpts; AExtraObjects: TStringList): string; override;
    function LowerToObject(const AIRFile, AObjFile: string;
      AOpts: TBackendOpts; const AIfaceBytes: string): string; override;

    { Per-unit parallel compilation + warm cache: native emits a self-contained
      object per unit (.s assembled to .o, plus an embedded .bif), which the
      --incremental worker pool and the warm unit cache rely on. }
    function SupportsIncremental: Boolean; override;
    function SupportsWarmCache: Boolean; override;
    function SupportsLibrary(const ATarget: TTargetDesc): Boolean; override;

    { --- Option contract: owns --assembler/--linker internal|external --- }
    function AcceptOption(const AFlag, ANextArg: string;
      AOpts: TBackendOpts): TOptionAccept; override;
    procedure DescribeOptions(ALines: TStringList); override;
    function ValidateOptions(AOpts: TBackendOpts): string; override;

  private
    function LinkViaMachOLinker(const AObjFile, AOutputFile: string;
      AOpts: TBackendOpts; AExtraObjects: TStringList): string;
    { The PE image (Windows): the program, the RTL and any extra objects,
      ELF relocatables all, linked by blaise.linker.pe. }
    function LinkViaPeLinker(const AObjFile, AOutputFile: string;
      AOpts: TBackendOpts; AExtraObjects: TStringList): string;
    function LinkViaInternalLinker(const AObjFile, AOutputFile: string;
      AOpts: TBackendOpts; AExtraObjects: TStringList): string;
    { EnsureRTLObjects is inherited from TBackendDriver — both the native
      internal linker and the cc link line build the RTL the same way. }
  end;

implementation

uses
  SysUtils, Classes,
  uStrCompat,
  uBuildInputs,
  uRtlNames,
  uToolchain,
  blaise.codegen.toolkit,
  blaise.codegen.target,
  blaise.assembler.x86_64,
  blaise.assembler.arm64,
  blaise.elfreader,
  blaise.linker.elf,
  blaise.linker.macho,
  blaise.linker.macho.dylib,
  blaise.linker.pe,
  blaise.entitlements;

{ In-process assembly, keyed on the target CPU: x86-64 text goes to the
  ELF-emitting assembler, arm64 text to the Mach-O-emitting one.  Each
  raises its own exception class; callers catch plain Exception. }
procedure AssembleForTarget(const AAsmText, AObjFile: string;
  const ATarget: TTargetDesc; const AIfaceBytes: string);
begin
  { AIfaceBytes is Mach-O only — see TBackendOpts.IfaceBytes.  The x86-64/ELF
    path embeds the .bif post-hoc through uElfObject and is handed '' here. }
  if ATarget.CPU = cpuArm64 then
    AssembleArm64ToObject(AAsmText, AObjFile, AIfaceBytes)
  else
    AssembleToObject(AAsmText, AObjFile);
end;

function TNativeBackendDriver.Kind: TBackendKind;
begin
  Result := bkNative;
end;

function TNativeBackendDriver.Name: string;
begin
  Result := 'native';
end;

function TNativeBackendDriver.IRFileExt: string;
begin
  Result := '.s';
end;

function TNativeBackendDriver.CreateCodeGen(AOpts: TBackendOpts): ICodeGen;
var
  CG: TCodeGenNative;
begin
  CG := TCodeGenNative.Create();
  CG.SetTarget(AOpts.Target);
  CG.SetDebugMode(AOpts.DebugMode);
  CG.SetOpdfMode(AOpts.OPDFEnabled);
  Result := CG;
end;

function TNativeBackendDriver.CreateUnitCodeGen(AOpts: TBackendOpts): ICodeGen;
var
  CG: TCodeGenNative;
begin
  { Same as CreateCodeGen; the native backend already emits unit globals,
    methods, vtables and typeinfo with global (.globl) visibility, so sibling
    units in the link resolve this unit's symbols without an extra export knob. }
  CG := TCodeGenNative.Create();
  CG.SetTarget(AOpts.Target);
  CG.SetDebugMode(AOpts.DebugMode);
  CG.SetOpdfMode(AOpts.OPDFEnabled);
  CG.SetSeparateCompile(True);   { suppress per-unit system defs (link collision) }
  Result := CG;
end;

function TNativeBackendDriver.SupportsIncremental: Boolean;
begin
  Result := True;
end;

function TNativeBackendDriver.SupportsWarmCache: Boolean;
begin
  Result := True;
end;

function TNativeBackendDriver.SupportsLibrary(const ATarget: TTargetDesc): Boolean;
begin
  { Shared-object emission is ELF-only: the internal linker writes ET_DYN with
    .init_array load constructors and .dynsym exports.  A Mach-O target needs
    __mod_init_func and LC_DYLD_INFO exports instead, which are not written
    yet — refuse rather than emit an ELF object for a Darwin target. }
  Result := TargetImageIsElf(ATarget);
end;

function TNativeBackendDriver.LowerToObject(const AIRFile, AObjFile: string;
  AOpts: TBackendOpts; const AIfaceBytes: string): string;
var
  Args:     TStringList;
  AsmText:  TStringList;
  Msg:      string;
  ExitCode: Int;
begin
  Result := '';
  { For the native backend the "IR file" already IS the x86-64 assembly the
    unit codegen emitted.  Assemble it to a relocatable
    object: in-process when --assembler internal, else via the toolchain's
    `cc -c`. }
  if AOpts.UseInternalAsm then
  begin
    AsmText := TStringList.Create();
    try
      try
        AsmText.LoadFromFile(AIRFile);
        AssembleForTarget(AsmText.Text, AObjFile, AOpts.Target,
          AIfaceBytes);
      except
        on E: EAssembler do
          Exit('Internal assembler error: ' + Exception(E).Message);
        on E: Exception do
          Exit('Internal assembler error [' + Exception(E).ClassName + ']: ' +
            Exception(E).Message);
      end;
    finally
      AsmText.Free();
    end;
    Exit;
  end;
  Args := TStringList.Create();
  try
    Args.Add('-c');
    { Force assembler language: the worker writes the IR to a name like
      '<unit>.o.s.tmp', whose extension cc would not recognise as assembly. }
    Args.Add('-x');
    Args.Add('assembler');
    Args.Add('-o');
    Args.Add(AObjFile);
    Args.Add(AIRFile);
    ExitCode := RunProcess(ResolveLinker(AOpts.Target).Path, Args, Msg);
  finally
    Args.Free();
  end;
  if ExitCode <> 0 then
    Result := 'cc -c error (exit ' + IntToStr(ExitCode) + '): ' + Msg;
end;

{ The external cc linker resolves `-l<name>` to lib<name>.so at link time and
  the resulting binary carries the library's real SONAME; the internal linker
  writes DT_NEEDED itself, so it must name the versioned SONAME directly.  The
  per-target soname table is TTargetToolkit.LibraryImageName. }

{ ------------------------------------------------------------------------
  Shared-library resolution for the internal linker (GH #188).

  The external cc/ld linker resolves `-l<name>` itself: it searches the lib
  dirs, follows the `lib<name>.so` dev symlink to the versioned `.so.N`, reads
  its DT_SONAME for the DT_NEEDED entry, and expands GNU ld linker scripts
  (`INPUT(...)`/`GROUP(...)`) that stand in for a real `.so`.  The internal
  linker previously did NONE of this — it string-guessed `lib<name>.so` and
  wrote that verbatim as DT_NEEDED.  On distros where `lib<name>.so` is a
  linker script (Debian/Ubuntu ncurses: a 31-byte `INPUT(libncurses.so.6
  -ltinfo)`) the loader then tries to mmap the 31-byte text file as a shared
  object and dies with "file too short".

  These helpers replicate what ld does: find the file, and either read its
  DT_SONAME (real ELF ET_DYN) or parse the linker script and resolve the libs
  it names.  The resolved SONAMEs are appended to ANeeded (deduped).  On any
  miss the caller falls back to the old string guess so behaviour is never
  worse than before.
  ------------------------------------------------------------------------ }

{ Little-endian byte readers over a raw byte string (0-based offsets).  Local
  to this unit so they do not collide with the private RdU* in blaise.elfreader
  / blaise.machoreader.  StrAt(S, I) is the 0-based ordinal byte accessor. }
function DrvU16(const ABuf: string; AOff: Int): Int;
begin
  Result := (StrAt(ABuf, AOff) and $FF)
         or ((StrAt(ABuf, AOff + 1) and $FF) shl 8);
end;

function DrvU32(const ABuf: string; AOff: Int): Int;
begin
  Result := (StrAt(ABuf, AOff) and $FF)
         or ((StrAt(ABuf, AOff + 1) and $FF) shl 8)
         or ((StrAt(ABuf, AOff + 2) and $FF) shl 16)
         or ((StrAt(ABuf, AOff + 3) and $FF) shl 24);
end;

function DrvU64(const ABuf: string; AOff: Int): Int64;
var Lo, Hi: Int64;
begin
  Lo := Int64(DrvU32(ABuf, AOff)) and $FFFFFFFF;
  Hi := Int64(DrvU32(ABuf, AOff + 4)) and $FFFFFFFF;
  Result := Lo or (Hi shl 32);
end;

{ NUL-terminated string at a 0-based offset. }
function DrvStrZ(const ABuf: string; AOff: Int): string;
var P, N: Int;
begin
  Result := '';
  P := AOff;
  N := Length(ABuf);
  while (P < N) and (StrAt(ABuf, P) <> 0) do
  begin
    Result := Result + Chr(StrAt(ABuf, P));
    P := P + 1;
  end;
end;

{ Default ELF shared-library search directories, plus any from LibPaths /
  LD_LIBRARY_PATH / LIBRARY_PATH.  A --lib-path entry (AExtra) takes
  precedence.  The defaults are per-target, supplied by the toolkit
  (AddSystemLibDirs): Linux uses the Debian/Ubuntu multiarch layout, while
  FreeBSD has no multiarch split. }
procedure BuildLibSearchDirs(AExtra: TStringList; AOut: TStringList;
  AToolkit: TTargetToolkit);
  procedure AddColonList(const AList: string);
  var Seg: string; K, N, B: Int;
  begin
    if AList = '' then Exit;
    Seg := '';
    N := Length(AList);
    K := 0;                     { string bytes are 0-based here (Blaise) }
    while K < N do
    begin
      B := StrAt(AList, K);
      if B = Ord(':') then
      begin
        if (Seg <> '') and (AOut.IndexOf(Seg) < 0) then AOut.Add(Seg);
        Seg := '';
      end
      else
        Seg := Seg + Chr(B);
      K := K + 1;
    end;
    if (Seg <> '') and (AOut.IndexOf(Seg) < 0) then AOut.Add(Seg);
  end;
var
  I: Int;
begin
  if AExtra <> nil then
    for I := 0 to AExtra.Count - 1 do
      if (AExtra.Strings[I] <> '') and (AOut.IndexOf(AExtra.Strings[I]) < 0) then
        AOut.Add(AExtra.Strings[I]);
  AddColonList(GetEnvironmentVariable('LD_LIBRARY_PATH'));
  AddColonList(GetEnvironmentVariable('LIBRARY_PATH'));
  AToolkit.AddSystemLibDirs(AOut);
end;

{ Read DT_SONAME from an ET_DYN ELF image.  Returns '' if the bytes are not a
  little-endian ELFCLASS64 shared object or carry no DT_SONAME. }
function ReadElfSoname(const ABytes: string): string;
var
  EType, PhEntSize, PhNum, I: Int;
  PhOff, EntOff, DynOff, DynSz, StrTabVaddr, StrTabOff, DEnt, DTag, DVal: Int64;
  PType: Int;
  StrLoad: Int64;
  SonameOff: Int64;
begin
  Result := '';
  { ELF header: magic 7F 45 4C 46, ELFCLASS64=2, ELFDATA2LSB=1. }
  if Length(ABytes) < 64 then Exit;
  if DrvU32(ABytes, 0) <> $464C457F then Exit;   { 7F 'E' 'L' 'F' LE }
  if DrvU16(ABytes, 4) and $FF <> 2 then Exit;   { EI_CLASS = ELFCLASS64 }
  EType := DrvU16(ABytes, 16);
  if (EType <> 3) then Exit;                     { ET_DYN }
  PhOff := DrvU64(ABytes, 32);
  PhEntSize := DrvU16(ABytes, 54);
  PhNum := DrvU16(ABytes, 56);
  if (PhOff <= 0) or (PhNum <= 0) or (PhEntSize < 56) then Exit;
  { Locate PT_DYNAMIC (p_type=2): p_type@0, p_offset@8, p_filesz@32. }
  DynOff := 0; DynSz := 0;
  for I := 0 to PhNum - 1 do
  begin
    EntOff := PhOff + Int64(I) * PhEntSize;
    if EntOff + 56 > Length(ABytes) then Exit;
    PType := DrvU32(ABytes, EntOff);
    if PType = 2 then
    begin
      DynOff := DrvU64(ABytes, EntOff + 8);
      DynSz := DrvU64(ABytes, EntOff + 32);
      Break;
    end;
  end;
  if (DynOff <= 0) or (DynSz <= 0) then Exit;
  { First pass: find DT_STRTAB (tag 5) vaddr and DT_SONAME (tag 14) offset.
    Each Elf64_Dyn entry is 16 bytes: d_tag (i64) then d_val/d_ptr (u64). }
  StrTabVaddr := -1; SonameOff := -1;
  DEnt := DynOff;
  while DEnt + 16 <= DynOff + DynSz do
  begin
    if DEnt + 16 > Length(ABytes) then Break;
    DTag := DrvU64(ABytes, DEnt);
    DVal := DrvU64(ABytes, DEnt + 8);
    if DTag = 0 then Break;                       { DT_NULL }
    if DTag = 5 then StrTabVaddr := DVal          { DT_STRTAB }
    else if DTag = 14 then SonameOff := DVal;     { DT_SONAME }
    DEnt := DEnt + 16;
  end;
  if (StrTabVaddr < 0) or (SonameOff < 0) then Exit;
  { Translate the DT_STRTAB vaddr to a file offset via the PT_LOAD segment
    that contains it (p_vaddr@16, p_offset@8, p_filesz@32). }
  StrTabOff := -1;
  for I := 0 to PhNum - 1 do
  begin
    EntOff := PhOff + Int64(I) * PhEntSize;
    if DrvU32(ABytes, EntOff) <> 1 then Continue;  { PT_LOAD }
    StrLoad := DrvU64(ABytes, EntOff + 16);        { p_vaddr }
    DynSz := DrvU64(ABytes, EntOff + 32);          { reuse: p_filesz }
    if (StrTabVaddr >= StrLoad) and (StrTabVaddr < StrLoad + DynSz) then
    begin
      StrTabOff := DrvU64(ABytes, EntOff + 8) + (StrTabVaddr - StrLoad);
      Break;
    end;
  end;
  if StrTabOff < 0 then Exit;
  if StrTabOff + SonameOff >= Length(ABytes) then Exit;
  Result := DrvStrZ(ABytes, StrTabOff + SonameOff);
end;

{ True if the file text is a GNU ld script (not an ELF binary) that names input
  libraries.  Extracts the INPUT(...)/GROUP(...) tokens into ATokens: bare
  `-lNAME` become NAME (re-resolved as a library) and explicit `libX.so[.N]`
  filenames are kept verbatim. }
function ParseLinkerScript(const AText: string; ATokens: TStringList): Boolean;
var
  I, N, B: Int;
  Tok: string;
  InParen: Boolean;
begin
  Result := False;
  ATokens.Clear();
  { An ELF object starts with the 0x7F 'E' 'L' 'F' magic; a linker script is
    plain text.  Bail out fast on binaries.  StrPos is 0-based and returns -1
    when the substring is absent. }
  if (Length(AText) >= 4) and (DrvU32(AText, 0) = $464C457F) then Exit;
  if (StrPos('INPUT', AText) < 0) and (StrPos('GROUP', AText) < 0) then Exit;
  N := Length(AText);
  I := 0;                       { string bytes are 0-based here (Blaise) }
  InParen := False;
  Tok := '';
  while I < N do
  begin
    B := StrAt(AText, I);
    if B = Ord('(') then
    begin
      InParen := True; Tok := '';
    end
    else if B = Ord(')') then
    begin
      if Tok <> '' then ATokens.Add(Tok);
      Tok := ''; InParen := False;
    end
    else if InParen then
    begin
      if (B = Ord(' ')) or (B = 9) or (B = 10) or (B = 13) or (B = Ord(',')) then
      begin
        if Tok <> '' then ATokens.Add(Tok);
        Tok := '';
      end
      else
        Tok := Tok + Chr(B);
    end;
    I := I + 1;
  end;
  Result := ATokens.Count > 0;
end;

{ Find lib<AName>.so on the search path; also probe the versioned dev names.
  Returns the resolved path or '' if not found. }
function FindLibFile(const AName: string; ADirs: TStringList;
  AToolkit: TTargetToolkit): string;
var
  I: Int;
  Cand: string;
begin
  Result := '';
  for I := 0 to ADirs.Count - 1 do
  begin
    Cand := ADirs.Strings[I] + '/lib' + AName + '.so';
    if FileExists(Cand) then Exit(Cand);
    RecordAbsent(Cand);
  end;
  { Fallback: a bare .so may be absent but .so.N present (no dev package).  The
    version digit is per-OS (glibc's libc.so.6 vs FreeBSD's libc.so.7), so ask
    the target's soname table rather than assuming glibc's. }
  for I := 0 to ADirs.Count - 1 do
  begin
    Cand := ADirs.Strings[I] + '/' + AToolkit.LibraryImageName(AName);
    if FileExists(Cand) then Exit(Cand);
    RecordAbsent(Cand);
  end;
end;

{ Resolve one -l<name> library into DT_NEEDED soname(s), appending to ANeeded
  (deduped).  Follows linker scripts recursively.  AVisited guards against
  cyclic INPUT() references.  Falls back to the string guess on any miss.

  Probing the filesystem is only meaningful when the libraries on this host ARE
  the target's libraries.  On a CROSS link they are not — reading the host's
  /usr/lib/libm.so during a Linux-hosted freebsd-x86_64 link would stamp glibc's
  libm.so.6 into a FreeBSD binary — so the per-target soname table is used
  directly and the host's files are left alone. }
procedure ResolveLibNeeded(const AName: string; ADirs, ANeeded,
  AVisited: TStringList; const ATarget: TTargetDesc; AToolkit: TTargetToolkit);
var
  Path, Bytes, Soname, Tok: string;
  Scr: TStringList;
  J: Int;
begin
  if AVisited.IndexOf(AName) >= 0 then Exit;
  AVisited.Add(AName);
  if ATarget.OS <> HostTarget().OS then
  begin
    Soname := AToolkit.LibraryImageName(AName);
    if ANeeded.IndexOf(Soname) < 0 then ANeeded.Add(Soname);
    Exit;
  end;
  Path := FindLibFile(AName, ADirs, AToolkit);
  if Path = '' then
  begin
    { Not found on the path — keep the historical guess so previously-working
      links (e.g. a lib present only at runtime) are unaffected. }
    Soname := AToolkit.LibraryImageName(AName);
    if ANeeded.IndexOf(Soname) < 0 then ANeeded.Add(Soname);
    Exit;
  end;
  Bytes := ReadWholeFile(Path);
  RecordInput(Path, Bytes);
  Soname := ReadElfSoname(Bytes);
  if Soname <> '' then
  begin
    if ANeeded.IndexOf(Soname) < 0 then ANeeded.Add(Soname);
    Exit;
  end;
  { Not a readable ELF ET_DYN — try a linker script. }
  Scr := TStringList.Create();
  try
    if ParseLinkerScript(Bytes, Scr) then
    begin
      for J := 0 to Scr.Count - 1 do
      begin
        Tok := Scr.Strings[J];
        { String helpers here are 0-based: StrPos returns -1 when absent,
          StrAt indexes bytes, StrCopyFrom(S, From, Count) copies. }
        if (Length(Tok) >= 2) and (StrAt(Tok, 0) = Ord('-'))
           and (StrAt(Tok, 1) = Ord('l')) then
          { A bare -lNAME reference — resolve it as its own library. }
          ResolveLibNeeded(StrCopyTail(Tok, 2), ADirs, ANeeded, AVisited,
            ATarget, AToolkit)
        else
        begin
          { A file token — possibly an absolute path (a GROUP() script names
            /lib/.../libm.so.6) or a keyword (AS_NEEDED, OUTPUT_FORMAT).  Take
            the basename and act on it only if it is a libX.so[.N]. }
          Tok := ExtractFileName(Tok);
          if (StrPos('lib', Tok) = 0) and (StrPos('.so', Tok) >= 0) then
          begin
            if StrPos('.so.', Tok) >= 0 then
            begin
              { Already a versioned SONAME — use it directly. }
              if ANeeded.IndexOf(Tok) < 0 then ANeeded.Add(Tok);
            end
            else
              { An unversioned libX.so (another dev symlink / script) — recurse
                on its base name so its own SONAME / script is resolved. }
              ResolveLibNeeded(StrCopyFrom(Tok, 3, StrPos('.so', Tok) - 3),
                ADirs, ANeeded, AVisited, ATarget, AToolkit);
          end;
        end;
      end;
    end
    else
    begin
      { Neither ELF nor a recognisable script — fall back. }
      Soname := AToolkit.LibraryImageName(AName);
      if ANeeded.IndexOf(Soname) < 0 then ANeeded.Add(Soname);
    end;
  finally
    Scr.Free();
  end;
end;

{ Comma-join a string list for diagnostics ('ssl, crypto'). }
function JoinNames(AList: TStringList): string;
var
  I: Int;
begin
  Result := '';
  if AList = nil then Exit;
  for I := 0 to AList.Count - 1 do
  begin
    if Result <> '' then Result := Result + ', ';
    Result := Result + AList.Strings[I];
  end;
end;

{ This guards the INTERNAL linker path only, which is where a dangling symbol
  of ours could pass silently (the probe's dynamic fallback would swallow it).
  A build linked through external cc reports an undefined symbol loudly on
  its own, so both paths end up diagnosed — just by different means. }
function IsCompilerEmittedSymbol(const ASymbol: string): Boolean;
begin
  Result := IsCompilerLabel(ASymbol) or IsRtlSymbol(ASymbol);
end;

{ Appends to ADest the symbols of AList that the compiler itself emits, but for
  those in ABound (may be nil): an external routine of the program's binds
  them, so it is for a library to define them.  A name with a dot is always
  the compiler's.  Returns True when any was found. }
function SplitCompilerSymbols(AList, ADest, ABound: TStringList): Boolean;
var
  I: Int;
begin
  Result := False;
  if (AList = nil) or (ADest = nil) then Exit;
  for I := 0 to AList.Count - 1 do
    if IsCompilerEmittedSymbol(AList.Strings[I]) and
       ((ABound = nil) or (ABound.IndexOf(AList.Strings[I]) < 0) or
        (Pos('.', AList.Strings[I]) >= 0)) then
    begin
      ADest.Add(AList.Strings[I]);
      Result := True;
    end;
end;

function TNativeBackendDriver.LinkViaMachOLinker(
  const AObjFile, AOutputFile: string;
  AOpts: TBackendOpts; AExtraObjects: TStringList): string;
var
  Lk: TMachOLinker;
  RTLObjs: TStringList;
  LibDirs, Seen: TStringList;
  LibName, Entitlements: string;
  I: Int;
begin
  { macOS has no freestanding mode: libSystem is the only stable kernel ABI
    Apple offers, so lmAuto silently resolves to dynamic and an explicit
    --static is an error rather than a silent lie. }
  if AOpts.LinkMode = lmStatic then
    Exit('--static: macOS binaries are always dynamic against libSystem '
      + '(Apple offers no stable freestanding syscall ABI)');
  Result := '';
  RTLObjs := TStringList.Create();
  try
    { same implicit-RTL machinery as the ELF path: the darwin unit list
      (BuildRTLUnitList) has no start unit — LC_MAIN enters _main.  macOS
      binaries are ALWAYS dynamic against libSystem, so the static RTL
      profile never applies here. }
    Result := Self.EnsureRTLObjects(AOpts, True, False, AExtraObjects, RTLObjs);
    if Result <> '' then Exit;
    Lk := TMachOLinker.Create();
    try
      { entitlements: the file --entitlements names, else get-task-allow for
        an --debug-opdf build -- the target's consent to being debugged, as
        Xcode signs a Debug build.  Needed only under the hardened runtime,
        which Blaise does not enable yet. }
      try
        if AOpts.EntitlementsFile <> '' then
        begin
          Entitlements := ReadFile(AOpts.EntitlementsFile);
          RecordInput(AOpts.EntitlementsFile, Entitlements);
          Lk.SetEntitlements(Entitlements);
        end
        else if AOpts.OPDFEnabled then
          Lk.SetEntitlements(DebugEntitlementsPlist());
      except
        on E: Exception do
          Exit('--entitlements ' + AOpts.EntitlementsFile + ': '
            + Exception(E).Message);
      end;
      try
        { the C libraries the program binds (external 'z', 'ssl', ...),
          beyond libSystem: one LC_LOAD_DYLIB each, imports bound to the
          library that exports them.  They were never loaded at all -- every
          such import was bound to libSystem and dyld aborted at launch. }
        LibDirs := TStringList.Create();
        Seen := TStringList.Create();
        try
          BuildMachOLibSearchDirs(AOpts.LibPaths, LibDirs);
          { libSystem's real exports, from the SDK stub, so an import nobody
            exports fails the link rather than dyld at launch }
          Lk.SetLibSystemSearchDirs(LibDirs);
          if AOpts.LinkLibs <> nil then
            for I := 0 to AOpts.LinkLibs.Count - 1 do
            begin
              LibName := AOpts.LinkLibs.Strings[I];
              if IsLibSystemLib(LibName) or
                 (Seen.IndexOf(LowerCase(LibName)) >= 0) then
                Continue;
              Seen.Add(LowerCase(LibName));
              Lk.AddDylib(ResolveMachODylib(LibName, LibDirs));
            end;
        finally
          Seen.Free();
          LibDirs.Free();
        end;
        Lk.AddObjectFile(AObjFile);
        if AExtraObjects <> nil then
          for I := 0 to AExtraObjects.Count - 1 do
            Lk.AddObjectFile(AExtraObjects.Strings[I]);
        for I := 0 to RTLObjs.Count - 1 do
          Lk.AddObjectFile(RTLObjs.Strings[I]);
        Lk.LinkToFile('_main', AOutputFile);
        MakeFileExecutable(AOutputFile);
      except
        on E: Exception do
          Result := 'macho linker error [' + Exception(E).ClassName
            + ']: ' + Exception(E).Message;
      end;
    finally
      Lk.Free();
    end;
  finally
    RTLObjs.Free();
  end;
end;

function TNativeBackendDriver.LinkViaPeLinker(
  const AObjFile, AOutputFile: string;
  AOpts: TBackendOpts; AExtraObjects: TStringList): string;
var
  Lk: TPeLinker;
  Toolkit: TTargetToolkit;
  RTLObjs: TStringList;
  PeLibDirs: TStringList;
  I: Int;
begin
  Toolkit := ResolveToolkit(AOpts.Target);
  { A PE image binds the system DLLs (kernel32 at least); there is no
    freestanding Windows. }
  if AOpts.LinkMode = lmStatic then
    Exit('--static: a Windows executable always binds the system DLLs; ' +
      'drop --static');
  Result := '';
  RTLObjs := TStringList.Create();
  try
    Result := Self.EnsureRTLObjects(AOpts, True, False, AExtraObjects, RTLObjs);
    if Result <> '' then Exit;
    Lk := TPeLinker.Create();
    PeLibDirs := TStringList.Create();
    try
      try
        Lk.DllNameOf := @Toolkit.LibraryImageName;
        { the export check's DLL directories: --lib-path, then the system
          directory on a native Windows host }
        if AOpts.LibPaths <> nil then
          for I := 0 to AOpts.LibPaths.Count - 1 do
            if AOpts.LibPaths.Strings[I] <> '' then
              PeLibDirs.Add(AOpts.LibPaths.Strings[I]);
        Toolkit.AddSystemLibDirs(PeLibDirs);
        Lk.LibDirs := PeLibDirs;
        Lk.AddObjectFile(AObjFile);
        if AExtraObjects <> nil then
          for I := 0 to AExtraObjects.Count - 1 do
            Lk.AddObjectFile(AExtraObjects.Strings[I]);
        for I := 0 to RTLObjs.Count - 1 do
          Lk.AddObjectFile(RTLObjs.Strings[I]);
        Lk.LinkToFile('_start', AOutputFile);
      except
        on E: Exception do
          Result := 'pe linker error [' + Exception(E).ClassName + ']: ' +
            Exception(E).Message;
      end;
    finally
      Lk.Free();
      PeLibDirs.Free();
    end;
  finally
    RTLObjs.Free();
  end;
end;

function TNativeBackendDriver.LinkViaInternalLinker(
  const AObjFile, AOutputFile: string;
  AOpts: TBackendOpts; AExtraObjects: TStringList): string;
var
  Lk: TLinker;
  Obj: TElfObjectFile;
  Toolkit: TTargetToolkit;
  LinkTarget: TLinkTarget;
  RTLObjs: TStringList;
  LibDirs, Needed, Visited: TStringList;
  Unresolved: TStringList;
  RtlName: string;
  OurSyms:    TStringList;
  I: Int;
  EffDynamic: Boolean;
  HasUserLibs: Boolean;
  Attempt: Int;
  Done: Boolean;
begin
  Result := '';

  { Build the linker with the resolved target's TLinkTarget so the emitted ELF
    carries the right EI_OSABI / machine / load base for AOpts.Target — without
    this the internal linker always produced a Linux-shaped ELF regardless of
    --target.  The toolkit is the single source of per-target link facts
    (docs/native-target-architecture.adoc). }
  Toolkit := ResolveToolkit(AOpts.Target);
  if Toolkit = nil then
    Exit('internal linker: no toolkit registered for target ' +
      TargetName(AOpts.Target));
  { The toolkit names the image container; each container has its own
    linker (same RTL-object machinery).  Only the ELF image is linked below. }
  if Toolkit.ImageFormat() = ifMachO then
    Exit(Self.LinkViaMachOLinker(AObjFile, AOutputFile, AOpts,
      AExtraObjects));
  if Toolkit.ImageFormat() = ifPe then
    Exit(Self.LinkViaPeLinker(AObjFile, AOutputFile, AOpts, AExtraObjects));
  LinkTarget := Toolkit.MakeLinkTarget();
  if LinkTarget = nil then
    Exit('internal linker: toolkit ' + Toolkit.Name() +
      ' has an ELF image but no ELF link target');

  { ---------------- resolve the link mode (lmAuto policy) ----------------
    Freestanding when the program binds no C libraries and every external
    symbol resolves from the static RTL; dynamic+libc otherwise, with a
    note naming what forced it.  --static / --dynamic force the mode.  RTL-
    origin lib demands (runtime.* binding 'pthread') never force dynamic:
    the freestanding kernel leaf replaces them.  Full rationale and the
    per-target matrix: docs/toolchain-independence.adoc. }
  HasUserLibs := (AOpts.UserLinkLibs <> nil) and (AOpts.UserLinkLibs.Count > 0);
  EffDynamic := False;
  case AOpts.LinkMode of
    lmStatic:
      begin
        if HasUserLibs then
        begin
          LinkTarget.Free();
          Exit('--static: the program binds external C libraries ('
            + JoinNames(AOpts.UserLinkLibs)
            + '), which need the dynamic loader; drop --static or the '
            + 'external ''<lib>'' bindings');
        end;
        EffDynamic := False;
      end;
    lmDynamic:
      EffDynamic := True;
  else
    { lmAuto }
    if AOpts.DebugMode then
    begin
      { --debug registers the leak reporter through __cxa_atexit
        (runtime.arc._LeakTrackerInit), which only exists in libc.  A
        freestanding link therefore produced a binary that tracked leaks and
        then silently never printed the report -- the feature looked broken
        rather than unavailable.  Treat --debug as a libc demand, exactly as
        binding an external C library is. }
      EffDynamic := True;
      WriteLn(StdErr, 'note: linking dynamically against libc: --debug needs '
        + '__cxa_atexit to run the leak report at exit');
    end
    else if HasUserLibs then
    begin
      EffDynamic := True;
      WriteLn(StdErr, 'note: linking dynamically against libc: the program '
        + 'binds external C libraries (' + JoinNames(AOpts.UserLinkLibs) + ')');
    end
    else
      { candidate freestanding; the probe below may fall back to dynamic }
      EffDynamic := False;
  end;

  { Build the implicit RTL objects from source (cached beside the compiler)
    and drive the link.  The attempt loop exists for ONE case: an lmAuto
    freestanding candidate whose objects still reference C symbols the
    static RTL does not define (a bare `external name 'getenv'`-style libc
    binding).  The pre-link probe detects that, notes the symbols, and the
    second attempt relinks dynamically against libc.  Every other mode runs
    exactly one attempt. }
  RTLObjs := TStringList.Create();
  try
    Attempt := 0;
    Done := False;
    while (not Done) and (Attempt < 2) do
    begin
      Attempt := Attempt + 1;
      RTLObjs.Clear();
      Result := Self.EnsureRTLObjects(AOpts, True, not EffDynamic,
        AExtraObjects, RTLObjs);
      if Result <> '' then Exit;

      Lk := TLinker.Create(LinkTarget);
      try
        try
          Lk.SetDynamic(EffDynamic);

          { Demand-driven shared-library dependencies: one DT_NEEDED per
            bound lib, mapped to its real SONAME (GH #188).  Only a dynamic
            binary has them; the freestanding image defines everything
            in-process via the kernel leaf. }
          if Lk.IsDynamic() and (AOpts.LinkLibs <> nil) then
          begin
            LibDirs := TStringList.Create();
            Needed := TStringList.Create();
            Visited := TStringList.Create();
            try
              BuildLibSearchDirs(AOpts.LibPaths, LibDirs, Toolkit);
              for I := 0 to AOpts.LinkLibs.Count - 1 do
                ResolveLibNeeded(AOpts.LinkLibs.Strings[I], LibDirs, Needed,
                  Visited, AOpts.Target, Toolkit);
              for I := 0 to Needed.Count - 1 do
                Lk.AddNeededLib(Needed.Strings[I]);
            finally
              Visited.Free();
              Needed.Free();
              LibDirs.Free();
            end;
          end;

          Obj := ReadElfObjectFile(AObjFile);
          Lk.AddOwnedObject(Obj);

          if AExtraObjects <> nil then
            for I := 0 to AExtraObjects.Count - 1 do
            begin
              Obj := ReadElfObjectFile(AExtraObjects.Strings[I]);
              Lk.AddOwnedObject(Obj);
            end;

          { The RTL objects - including the entry point (_start) and the
            implicit runtime symbols - built from source above. }
          for I := 0 to RTLObjs.Count - 1 do
          begin
            Obj := ReadElfObjectFile(RTLObjs.Strings[I]);
            Lk.AddOwnedObject(Obj);
          end;

          { Pre-link probe: every strong undefined symbol must resolve.

            The compiler-emitted check runs in EVERY link mode.  A
            typeinfo./vtable./itab./... symbol can never be supplied by libc,
            so going dynamic cannot fix it — it only HIDES it: the reference
            binds to a garbage address and the defect reappears as wrong
            behaviour at runtime (a Supports() that answers False for an
            interface the class implements), while the binary silently
            acquires a libc dependency it never needed.  That is exactly how
            a dangling generic-interface typeinfo turned a freestanding
            FreeBSD binary into a dynamic one requiring FreeBSD 14's
            __libc_start1 — a link-mode demotion nobody could see, found only
            because the binary would not start on 13.1 (fixed in 9579f1e3).
            Checking only the freestanding arm would have missed it in a
            program that goes dynamic for a legitimate reason.

            The remaining C-symbol handling is freestanding-only: under lmAuto
            a miss falls back to a dynamic+libc relink (second attempt); under
            lmStatic it is a hard error — either way the diagnostic names the
            symbols instead of surfacing as a bare `undefined reference`
            mid-link. }
          Unresolved := TStringList.Create();
          OurSyms := TStringList.Create();
          try
            if Lk.CollectUnresolvedExternals(Unresolved) > 0 then
            begin
              if SplitCompilerSymbols(Unresolved, OurSyms,
                   AOpts.BoundNames) then
                Exit('internal error: the compiler emitted references to '
                  + 'symbols it never defined (' + JoinNames(OurSyms)
                  + ') - this is a codegen bug, not a missing C library. '
                  + 'Please report it with the source that triggered it');
              { A name the RTL defines under its unit's prefix is no C
                library's: the program would link and fail to start.  Unless a
                library is named for it, or it is a system library's. }
              for I := 0 to Unresolved.Count - 1 do
              begin
                if IsReservedSymbol(Unresolved.Strings[I]) or
                   ((AOpts.BoundNames <> nil) and
                    (AOpts.BoundNames.IndexOf(Unresolved.Strings[I]) >= 0)) then
                  Continue;
                RtlName := Lk.RtlDefinitionOf(Unresolved.Strings[I]);
                if RtlName <> '' then
                  Exit('undefined symbol ''' + Unresolved.Strings[I]
                    + ''': the RTL''s routine of that name has the symbol '''
                    + RtlName + '''');
              end;
              if not EffDynamic then
              begin
                if AOpts.LinkMode = lmStatic then
                  Exit('--static: unresolved C symbols ('
                    + JoinNames(Unresolved)
                    + ') - a freestanding binary must resolve every '
                    + 'external from the RTL');
                WriteLn(StdErr, 'note: linking dynamically against libc: '
                  + 'unresolved C symbols (' + JoinNames(Unresolved) + ')');
                EffDynamic := True;
                Continue;   { second attempt: dynamic RTL + dynamic link }
              end;
            end;
          finally
            OurSyms.Free();
            Unresolved.Free();
          end;

          Lk.Link('_start', AOutputFile);
          Done := True;
        except
          on E: Exception do
          begin
            Result := 'internal linker error [' + Exception(E).ClassName
              + ']: ' + Exception(E).Message;
            Done := True;
          end;
        end;
      finally
        Lk.Free();
      end;
    end;
  finally
    RTLObjs.Free();
    LinkTarget.Free();
  end;
end;

function TNativeBackendDriver.LinkProgram(const AIRFile, AOutputFile: string;
  AOpts: TBackendOpts; AExtraObjects: TStringList): string;
var
  ObjFile: string;
  AsmText: TStringList;
begin
  if AOpts.UseInternalAsm then
  begin
    { --assembler internal: assemble the .s text in-process, then drive
      only the final link.  The IR file IS the assembly the top-program
      codegen emitted. }
    ObjFile := ChangeFileExt(AOutputFile, '.o');
    AsmText := TStringList.Create();
    try
      try
        AsmText.LoadFromFile(AIRFile);
        AssembleForTarget(AsmText.Text, ObjFile, AOpts.Target, '');
      except
        on E: EAssembler do
          Exit('Internal assembler error: ' + Exception(E).Message);
        on E: Exception do
          Exit('Internal assembler error [' + Exception(E).ClassName + ']: ' +
            Exception(E).Message);
      end;
    finally
      AsmText.Free();
    end;
    if AOpts.UseInternalLinker then
      Result := Self.LinkViaInternalLinker(ObjFile, AOutputFile, AOpts,
        AExtraObjects)
    else
      Result := Self.LinkViaToolchain(ObjFile, AOutputFile, AOpts, AExtraObjects);
    if Result = '' then
      DeleteFile(ObjFile);
  end
  else if AOpts.UseInternalLinker then
  begin
    { External assembler + internal linker: assemble to .o via cc -c,
      then link with the internal linker. }
    ObjFile := ChangeFileExt(AOutputFile, '.o');
    Result := Self.LowerToObject(AIRFile, ObjFile, AOpts, '');
    if Result <> '' then Exit;
    Result := Self.LinkViaInternalLinker(ObjFile, AOutputFile, AOpts,
      AExtraObjects);
    if Result = '' then
      DeleteFile(ObjFile);
  end
  else
    { External assembler + external linker: the cc driver assembles and
      links the .s in one invocation.  The IR file is owned by the
      caller — no cleanup here. }
    Result := Self.LinkViaToolchain(AIRFile, AOutputFile, AOpts, AExtraObjects);
end;

function TNativeBackendDriver.AcceptOption(const AFlag, ANextArg: string;
  AOpts: TBackendOpts): TOptionAccept;
begin
  if AFlag = '--assembler' then
  begin
    AOpts.UseInternalAsm := (ANextArg = 'internal');
    AOpts.AssemblerExplicit := True;
    AOpts.AssemblerChoiceBad :=
      (ANextArg <> 'internal') and (ANextArg <> 'external');
    Result := oaConsumedValue;
  end
  else if AFlag = '--linker' then
  begin
    AOpts.UseInternalLinker := (ANextArg = 'internal');
    AOpts.LinkerExplicit := True;
    AOpts.LinkerChoiceBad :=
      (ANextArg <> 'internal') and (ANextArg <> 'external');
    Result := oaConsumedValue;
  end
  else
    Result := oaUnknown;
end;

procedure TNativeBackendDriver.DescribeOptions(ALines: TStringList);
begin
  ALines.Add(FormatFlagLine('--assembler <id>',
    'internal | external (default: internal)'));
  ALines.Add(FormatFlagLine('--linker <id>',
    'internal | external (default: internal)'));
end;

function TNativeBackendDriver.ValidateOptions(AOpts: TBackendOpts): string;
begin
  Result := '';
  if AOpts.AssemblerChoiceBad then
    Result := '--assembler must be ''internal'' or ''external'''
  else if AOpts.LinkerChoiceBad then
    Result := '--linker must be ''internal'' or ''external''';

  if not AOpts.AssemblerExplicit then
    AOpts.UseInternalAsm := True;
  if not AOpts.LinkerExplicit then
    AOpts.UseInternalLinker := True;
  { A PE image has no external toolchain path (design decision D2): the
    emitted assembly uses ELF directives a COFF assembler rejects, and only
    blaise.linker.pe writes the image. }
  if (Result = '') and (ResolveToolkit(AOpts.Target) <> nil) and
     (ResolveToolkit(AOpts.Target).ImageFormat() = ifPe) and
     ((not AOpts.UseInternalAsm) or (not AOpts.UseInternalLinker)) then
    Result := '--assembler external and --linker external are not ' +
      'available for ' + TargetName(AOpts.Target) + ': only the internal ' +
      'assembler and linker produce a Windows image';
  { entitlements are written by the internal Mach-O signer only }
  if (Result = '') and (AOpts.EntitlementsFile <> '') then
  begin
    if AOpts.Target.OS <> osMacOS then
      Result := '--entitlements applies to macOS targets only'
    else if not AOpts.UseInternalLinker then
      Result := '--entitlements needs the internal linker (the external ' +
        'link is signed by the system linker; re-sign it with codesign)'
    else if not FileExists(AOpts.EntitlementsFile) then
      Result := '--entitlements: file not found: ' + AOpts.EntitlementsFile;
  end;
end;

initialization
  RegisterDriver(TNativeBackendDriver.Create());

end.
