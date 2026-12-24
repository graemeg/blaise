{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit blaise.linker.macho;

// The Mach-O executable linker for macos-arm64 (Phase 5 of the macOS
// bring-up).  Merges MH_OBJECT inputs (parsed by blaise.machoreader),
// resolves every arm64 relocation, and hands the resolved payloads plus
// the rebase/bind facts to TMachOExecWriter, which serialises the
// MH_EXECUTE image (LC_MAIN entry, /usr/lib/dyld, libSystem.B.dylib).
//
// The UNDERSCORE RULE lives in the BACKEND, not here: TArm64Backend.DarwinSym
// gives every emitted name exactly one leading '_' on a Darwin target —
// Pascal routines, the metadata families, AND `external name` literals alike.
// So `external name 'open'` is emitted as _open, which is precisely libSystem's
// export, with no per-symbol import table anywhere in the RTL.  An external
// symbol still undefined after all objects merge is a libSystem import and is
// bound under the name AS EMITTED; BindNameOf is the identity.
//
// It used to be applied here instead, with the backend leaving external names
// bare.  That could not be made correct: the linker sees only a string and
// cannot tell libSystem's 'open' from the RTL's own Pascal '_StringAddRef', so
// the rule had to skip already-underscored names, which left the RTL spelled
// _StringAddRef while QBE — whose Apple target always prefixed — emitted
// __StringAddRef.  The two object worlds then could not link on macOS.  The
// backend knows the target and needs no such classification, so the prefix
// belongs there and is now uniform with QBE.
//
//   * a BRANCH26 to an import gets a synthesised STUB (adrp/ldr/br
//     through a GOT slot appended to __data; the slot is dyld-BOUND) —
//     non-lazy binding, no lazy-stub machinery;
//   * an UNSIGNED (absolute pointer) site referencing an import becomes
//     a direct dyld BIND at that address;
//   * an UNSIGNED site referencing an internal symbol gets the final
//     address written plus a dyld REBASE (the image is PIE);
//   * TLV descriptors (__thread_vars) are special-cased: the storage
//     field holds the OFFSET of the variable inside the contiguous TLV
//     content region (__thread_data..__thread_bss), not an address, and
//     the thunk field binds to __tlv_bootstrap like any data import.
//
// Absolute pointers are only legal in writable sections: a .quad in
// __TEXT,__const would need a rebase in a read-only segment, which dyld
// cannot slide — the linker rejects it loudly so the codegen keeps
// pointer-carrying tables in .data.

interface

uses
  SysUtils, Classes, Generics.Collections,
  blaise.machoreader, blaise.machowriter, blaise.linker.macho.dylib;

type
  EMachOLinker = class(Exception);

  TMachOLinker = class
  private
    FObjs: TList<TMachOFile>;          { owned }
    { merged output streams (indices into these are pre-layout offsets) }
    FText, FConst, FData, FTvars, FTdata: string;
    FOpdf: string;                     { merged __opdf debug payload }
    { merged __blaise_unw unwind blocks: appended to __data after every
      input's data, bracketed by the section$start$/section$end$ symbols
      (FUnwindFlat = first such input section, -1 when there is none) }
    FUnwind: string;
    FUnwindBase: Int64;
    FUnwindFlat: Int;
    FTbssSize, FBssSize: Int64;
    { per input section (flat, in FSecFirst[obj]+sectIdx order):
      which stream (-1 = dropped) and the base offset inside it }
    FSecStream: TList<Int>;
    FSecBase: TList<Int64>;
    FSecFirst: TList<Int>;         { first flat index per object }
    { defined external symbols: name -> (flat section index, offset) }
    FDefNames: TList<string>;
    FDefSec: TList<Int>;           { flat section index }
    FDefOff: TList<Int64>;             { offset within that section }
    FDefWeak: TList<Boolean>;
    FDefIndex: TDictionary<string, Int>;
    { imports (undefined after merge): name -> got slot ordinal or -1 }
    FImpNames: TList<string>;
    FImpGot: TList<Int>;           { got slot index; -1 = data-only }
    FImpIndex: TDictionary<string, Int>;
    FNumGot: Int;
    FStubBase: Int64;                  { offset of stub 0 within FText }
    FGotBase: Int64;                   { offset of got slot 0 within FData }
    FWriter: TMachOExecWriter;
    FLayout: TMachOExecLayout;
    FDylibs: TList<TMachODylib>;       { owned; ordinals 2.. in this order }
    FFlatFallback: Boolean;            { a dylib whose exports are unread }
    FLibSystem: TMachODylib;           { owned; nil = no SDK stub to check against }
    FLibSystemDirs: TStringList;       { owned; where to find it, read on first need }
    procedure MergeSections;
    procedure CollectSymbols;
    procedure DefineUnwindBounds;
    procedure CollectImports;
    procedure SynthesiseStubs;
    procedure ApplyFixups;
    function StreamOfSection(ASect: TMoSection): Int;
    function SectionVm(AFlat: Int): Int64;
    function StreamVm(AStream: Int): Int64;
    function DefinedVm(AIdx: Int): Int64;
    function ImportOf(const AName: string): Int;
    function BindNameOf(const AName: string): string;
    function BindOrdinalOf(const AName: string): Int;
    procedure PatchStream(AStream: Int; AOff: Int64; ASize: Int;
      AValue: Int64);
    { The address of symbol ASym of object AObj in the image; AIsImport when no
      object defines it.  AOwnText: a routine this object defines means its own
      copy, whichever copy of a weak one the image uses. }
    function TargetOf(AObj: Int; ASym: TMoSymbol; AOwnText: Boolean;
      out AIsImport: Boolean): Int64;
    function ReadStream(AStream: Int; AOff: Int64;
      ASize: Int): Int64;
  public
    constructor Create;
    destructor Destroy; override;
    { Takes ownership of AObj. }
    procedure AddObject(AObj: TMachOFile);
    procedure AddObjectFile(const APath: string);
    { Bind against ADylib (takes ownership): one LC_LOAD_DYLIB, and every
      import it exports bound to its ordinal.  Call before Link. }
    procedure AddDylib(ADylib: TMachODylib);
    { Where to find the SDK's libSystem.tbd (LoadLibSystemExports).  It is
      read only when an import falls outside the RTL's known libSystem
      surface; with it, an import nobody exports is a link error instead of
      a dyld abort at launch.  Call before Link. }
    procedure SetLibSystemSearchDirs(ADirs: TStringList);
    { Link everything into an MH_EXECUTE image.  AEntrySym must resolve
      (the backend's program entry is '_main' — the LC_MAIN contract). }
    function Link(const AEntrySym: string): string;
    procedure LinkToFile(const AEntrySym, AOutPath: string);
    { Sign the executable with the entitlements in the XML plist
      APlistXml (TMachOExecWriter.SetEntitlements). }
    procedure SetEntitlements(const APlistXml: string);
  end;

implementation

uses
  streams;

const
  smText = 0;
  smConst = 1;
  smData = 2;
  smTvars = 3;
  smTdata = 4;
  smTbss = 5;
  smBss = 6;
  smOpdf = 7;       { OPDF debug payload: own read-only segment, never rebased }
  smUnwind = 8;     { unwind blocks: gathered, then folded into smData }
  smDropped = -1;

  STUB_SIZE = 12;   { adrp x16 / ldr x16 / br x16 }

function AlignUp(AVal: Int64; AAlign: Int64): Int64;
var
  Rem: Int64;
begin
  if AAlign <= 1 then Exit(AVal);
  Rem := AVal mod AAlign;
  if Rem = 0 then Result := AVal else Result := AVal + (AAlign - Rem);
end;

procedure PadStream(var S: string; AAlign: Int);
begin
  while (Length(S) mod AAlign) <> 0 do
    S := S + Chr(0);
end;

constructor TMachOLinker.Create;
begin
  inherited Create();
  FObjs := TList<TMachOFile>.Create();
  FSecStream := TList<Int>.Create();
  FSecBase := TList<Int64>.Create();
  FUnwindFlat := -1;
  FSecFirst := TList<Int>.Create();
  FDefNames := TList<string>.Create();
  FDefSec := TList<Int>.Create();
  FDefOff := TList<Int64>.Create();
  FDefWeak := TList<Boolean>.Create();
  FDefIndex := TDictionary<string, Int>.Create();
  FImpNames := TList<string>.Create();
  FImpGot := TList<Int>.Create();
  FImpIndex := TDictionary<string, Int>.Create();
  FWriter := TMachOExecWriter.Create();
  FDylibs := TList<TMachODylib>.Create();
end;

destructor TMachOLinker.Destroy;
var
  I: Int;
begin
  for I := 0 to FObjs.Count - 1 do
    FObjs.Get(I).Free();
  FObjs.Free();
  FSecStream.Free();
  FSecBase.Free();
  FSecFirst.Free();
  FDefNames.Free();
  FDefSec.Free();
  FDefOff.Free();
  FDefWeak.Free();
  FDefIndex.Free();
  FImpNames.Free();
  FImpGot.Free();
  FImpIndex.Free();
  FWriter.Free();
  for I := 0 to FDylibs.Count - 1 do
    FDylibs.Get(I).Free();
  FDylibs.Free();
  FLibSystem.Free();
  FLibSystemDirs.Free();
  inherited Destroy();
end;

procedure TMachOLinker.SetLibSystemSearchDirs(ADirs: TStringList);
var
  I: Int;
begin
  FLibSystemDirs.Free();
  FLibSystemDirs := TStringList.Create();
  for I := 0 to ADirs.Count - 1 do
    FLibSystemDirs.Add(ADirs.Strings[I]);
end;

procedure TMachOLinker.AddDylib(ADylib: TMachODylib);
begin
  FDylibs.Add(ADylib);
  FWriter.AddDylib(ADylib.InstallName);
  if not ADylib.ExportsKnown then
    FFlatFallback := True;
end;

procedure TMachOLinker.AddObject(AObj: TMachOFile);
begin
  FObjs.Add(AObj);
end;

procedure TMachOLinker.AddObjectFile(const APath: string);
var
  FIn: TFileInputStream;
  Bytes: string;
begin
  FIn := TFileInputStream.Create(APath);
  try
    SetLength(Bytes, FIn.Size());
    if Length(Bytes) > 0 then
      FIn.Read(PChar(Bytes), Length(Bytes));
  finally
    FIn.Free();
  end;
  AddObject(ParseMachO(Bytes, APath));
end;

function TMachOLinker.StreamOfSection(ASect: TMoSection): Int;
begin
  if (ASect.SegName = '__TEXT') and (ASect.SectName = '__text') then
    Exit(smText);
  if (ASect.SegName = '__TEXT') and (ASect.SectName = '__const') then
    Exit(smConst);
  if (ASect.SegName = '__DATA') and (ASect.SectName = '__data') then
    Exit(smData);
  if (ASect.SegName = '__DATA') and (ASect.SectName = '__thread_vars') then
    Exit(smTvars);
  if (ASect.SegName = '__DATA') and (ASect.SectName = '__thread_data') then
    Exit(smTdata);
  if (ASect.SegName = '__DATA') and (ASect.SectName = '__thread_bss') then
    Exit(smTbss);
  if (ASect.SegName = '__DATA') and (ASect.SectName = '__bss') then
    Exit(smBss);
  if (ASect.SegName = '__DATA') and (ASect.SectName = '__blaise_unw') then
    Exit(smUnwind);
  { OPDF debug payload (--debug-opdf): kept, in an __OPDF segment of its
    own, so the debugger finds it inside the executable the way it finds the
    ELF .opdf section }
  if ASect.SectName = '__opdf' then
    Exit(smOpdf);
  { metadata an executable does not carry (the embedded unit interface) is
    dropped; anything else is a hard error so a new section kind cannot
    silently vanish }
  if (ASect.SectName = '__blaise_iface') or (ASect.SegName = '__BLAISE') then
    Exit(smDropped);
  raise EMachOLinker.Create('macho linker: unmapped input section ' +
    ASect.SegName + ',' + ASect.SectName);
end;

procedure TMachOLinker.MergeSections;
var
  I, J, Strm: Int;
  Obj: TMachOFile;
  Sec: TMoSection;
  Align: Int;
begin
  for I := 0 to FObjs.Count - 1 do
  begin
    Obj := FObjs.Get(I);
    FSecFirst.Add(FSecStream.Count);
    for J := 0 to Obj.Sections.Count - 1 do
    begin
      Sec := Obj.Sections.Get(J);
      Strm := StreamOfSection(Sec);
      Align := 1 shl Sec.Align;
      if Align < 1 then Align := 1;
      case Strm of
        smText:
        begin
          PadStream(FText, Align);
          FSecBase.Add(Length(FText));
          FText := FText + Sec.Data;
        end;
        smConst:
        begin
          PadStream(FConst, Align);
          FSecBase.Add(Length(FConst));
          FConst := FConst + Sec.Data;
        end;
        smData:
        begin
          PadStream(FData, Align);
          FSecBase.Add(Length(FData));
          FData := FData + Sec.Data;
        end;
        smTvars:
        begin
          PadStream(FTvars, Align);
          FSecBase.Add(Length(FTvars));
          FTvars := FTvars + Sec.Data;
        end;
        smTdata:
        begin
          PadStream(FTdata, Align);
          FSecBase.Add(Length(FTdata));
          FTdata := FTdata + Sec.Data;
        end;
        smTbss:
        begin
          FTbssSize := AlignUp(FTbssSize, Align);
          FSecBase.Add(FTbssSize);
          FTbssSize := FTbssSize + Sec.Size;
        end;
        smBss:
        begin
          FBssSize := AlignUp(FBssSize, Align);
          FSecBase.Add(FBssSize);
          FBssSize := FBssSize + Sec.Size;
        end;
        smOpdf:
        begin
          { each unit's block is a self-contained, magic-headed OPDF stream
            the reader walks byte by byte: concatenate with no padding }
          FSecBase.Add(Length(FOpdf));
          FOpdf := FOpdf + Sec.Data;
        end;
        smUnwind:
        begin
          if FUnwindFlat < 0 then FUnwindFlat := FSecStream.Count;
          PadStream(FUnwind, Align);
          FSecBase.Add(Length(FUnwind));
          FUnwind := FUnwind + Sec.Data;
        end;
      else
        FSecBase.Add(0);
      end;
      FSecStream.Add(Strm);
    end;
  end;
  { The unwind blocks become one contiguous run at the end of __data, so
    their relocations and rebases are ordinary __data ones and the image
    needs no section of its own; the bounds are defined in CollectSymbols. }
  if FUnwindFlat >= 0 then
  begin
    PadStream(FData, 8);
    FUnwindBase := Length(FData);
    FData := FData + FUnwind;
    for I := 0 to FSecStream.Count - 1 do
      if FSecStream.Get(I) = smUnwind then
      begin
        FSecStream.SetItem(I, smData);
        FSecBase.SetItem(I, FSecBase.Get(I) + FUnwindBase);
      end;
  end;
end;

{ The linker-defined bounds of the merged unwind blocks, under ld64's names,
  so generated code links the same with the internal linker and with ld64.
  Defined only when some input carries the section. }
procedure TMachOLinker.DefineUnwindBounds;

  procedure Def(const AName: string; AOff: Int64);
  begin
    if FDefIndex.ContainsKey(AName) then
      raise EMachOLinker.Create('macho linker: ' + AName +
        ' is linker-defined and must not be defined by an input');
    FDefIndex.Add(AName, FDefNames.Count);
    FDefNames.Add(AName);
    FDefSec.Add(FUnwindFlat);
    FDefOff.Add(AOff);
    FDefWeak.Add(False);
  end;

var
  StartOff: Int64;
begin
  if FUnwindFlat < 0 then Exit;
  StartOff := FUnwindBase - FSecBase.Get(FUnwindFlat);
  Def('section$start$__DATA$__blaise_unw', StartOff);
  Def('section$end$__DATA$__blaise_unw', StartOff + Length(FUnwind));
end;

procedure TMachOLinker.CollectSymbols;
var
  I, J, Flat, Prev: Int;
  Obj: TMachOFile;
  Sym: TMoSymbol;
  Sec: TMoSection;
  IsWeak: Boolean;
begin
  for I := 0 to FObjs.Count - 1 do
  begin
    Obj := FObjs.Get(I);
    for J := 0 to Obj.Symbols.Count - 1 do
    begin
      Sym := Obj.Symbols.Get(J);
      if not Sym.IsExt() then Continue;
      if Sym.Sect = 0 then Continue;   { undefined — import candidates }
      Flat := FSecFirst.Get(I) + (Sym.Sect - 1);
      if FSecStream.Get(Flat) = smDropped then Continue;
      Sec := Obj.Sections.Get(Sym.Sect - 1);
      IsWeak := (Sym.Desc and N_WEAK_DEF) <> 0;
      if FDefIndex.TryGetValue(Sym.Name, Prev) then
      begin
        { duplicate definition: weak copies collapse (any one wins);
          two strong copies are a genuine link error }
        if IsWeak then Continue;
        if FDefWeak.Get(Prev) then
        begin
          FDefSec.SetItem(Prev, Flat);
          FDefOff.SetItem(Prev, Sym.Value - Sec.Addr);
          FDefWeak.SetItem(Prev, False);
          Continue;
        end;
        raise EMachOLinker.Create('macho linker: duplicate symbol ' +
          Sym.Name + ' (in ' + Obj.SourceName + ')');
      end;
      FDefIndex.Add(Sym.Name, FDefNames.Count);
      FDefNames.Add(Sym.Name);
      FDefSec.Add(Flat);
      FDefOff.Add(Sym.Value - Sec.Addr);
      FDefWeak.Add(IsWeak);
    end;
  end;
end;

{ The libSystem surface the RTL legitimately imports, plus the dyld TLV
  thunk.  The FALLBACK check, used only when no SDK libSystem.tbd gives the
  real export set (BindOrdinalOf): NOT an allow-list -- user `external name`
  imports may reference anything -- but an unknown name gets a loud
  build-time NOTE, because a compiler-side wrong symbol otherwise surfaces
  only as a baffling dyld abort at launch (a mis-named RTL routine was once
  silently bound to libSystem as __UpperCase). }
function IsKnownLibSystemImport(const AName: string): Boolean;
const
  KNOWN: array[0..69] of string = (
    'abort', 'chdir', 'chmod', 'clock_gettime', 'close', 'dup2', 'execve',
    'execvp', 'exit', '_exit', 'fdatasync', 'flock', 'fork', 'fstat',
    'fsync', 'ftruncate', 'getcwd', 'getentropy', 'getenv', 'fcntl',
    'getpid', 'gmtime_r', 'kevent', 'kill', 'kqueue', 'localtime_r', 'lseek',
    'lstat', 'memcmp', 'memcpy', 'memmove', 'memset', 'mkdir', 'mkstemp',
    'mmap', 'munmap', 'nanosleep', 'open', 'pipe', 'poll', 'pread',
    'pthread_attr_destroy', 'pthread_attr_init', 'pthread_attr_setstacksize',
    'pthread_create', 'pthread_get_stackaddr_np', 'pthread_get_stacksize_np',
    'pthread_join', 'pthread_self', 'pthread_key_create',
    'pthread_mutex_destroy', 'pthread_mutex_init', 'pthread_mutex_lock',
    'pthread_mutex_trylock', 'pthread_mutex_unlock', 'pthread_setspecific',
    'pwrite', 'read', 'readlink', 'rename', 'rmdir', 'sched_yield',
    'signal', 'stat', 'strlen', 'sysconf',
    'system', 'time', 'unlink', 'waitpid');
var
  I: Int;
begin
  if (AName = '_tlv_bootstrap') or (AName = '_tlv_atexit') or
     (AName = '__cxa_atexit') or
     (AName = '__error') or (AName = 'timegm') or (AName = 'write') or
     (AName = 'getrusage') or (AName = '__getdirentries64') or
     (AName = 'getentropy') or (AName = 'pthread_cond_init') or
     (AName = 'pthread_cond_wait') or (AName = 'pthread_cond_broadcast') or
     (AName = 'pthread_cond_timedwait_relative_np') then
    Exit(True);
  for I := 0 to Length(KNOWN) - 1 do
    if AName = KNOWN[I] then
      Exit(True);
  Result := False;
end;

function TMachOLinker.BindNameOf(const AName: string): string;
begin
  { IDENTITY — see the unit comment.  The backend applies the Darwin '_' prefix
    itself (DarwinSym), to external names as well as Pascal ones, so an import
    already arrives spelled the way dyld exports it: _getpid, ___cxa_atexit,
    __tlv_bootstrap.  Adding another '_' here would double every one of them.
    The diagnostic for an unrecognised name lives in BindOrdinalOf. }
  Result := AName;
end;

{ The two-level dylib ordinal an import binds to (ChooseBindOrdinal).  An
  import that neither libSystem nor any bound library exports is a link
  error: dyld would abort at launch, and a mis-spelt RTL or external symbol
  otherwise surfaces only that way.  Without the SDK's libSystem stub
  (a cross-compile) nothing can be checked, so a name outside the RTL's
  known imports gets a note instead. }
function TMachOLinker.BindOrdinalOf(const AName: string): Int;
var
  CName: string;
  Unverified: Boolean;
  I: Int;
begin
  for I := 0 to FDylibs.Count - 1 do
    if FDylibs.Get(I).ExportSet.Contains(AName) then
      Exit(I + 2);
  CName := AName;
  if (CName <> '') and (Copy(CName, 0, 1) = '_') then
    CName := Copy(CName, 1, Length(CName) - 1);
  { The RTL's own imports are known libSystem exports: bind them without
    reading the ~250 KB stub, which would add ~50 ms to every link. }
  if IsKnownLibSystemImport(CName) then
    Exit(1);
  if (FLibSystem = nil) and (FLibSystemDirs <> nil) then
  begin
    FLibSystem := LoadLibSystemExports(FLibSystemDirs);
    FLibSystemDirs.Free();
    FLibSystemDirs := nil;
  end;
  Result := ChooseBindOrdinal(AName, FDylibs, FLibSystem, FFlatFallback,
    Unverified);
  if Result = MACHO_BIND_UNDEFINED then
    raise EMachOLinker.Create('macho linker: undefined symbol ''' + AName +
      ''' (C name ''' + CName + '''): libSystem does not export it and ' +
      'neither does any library the program binds -- check the name, or ' +
      'declare its library with external ''<lib>''');
  if Unverified then
    WriteLn(StdErr, 'macho linker: note: binding ''', AName,
      ''' from libSystem (C name ''', CName,
      ''') unchecked: no macOS SDK libSystem.tbd was found to check it ' +
      'against.  If libSystem does not export it, dyld will abort at launch');
end;

function TMachOLinker.ImportOf(const AName: string): Int;
begin
  if not FImpIndex.TryGetValue(AName, Result) then
  begin
    Result := FImpNames.Count;
    FImpIndex.Add(AName, Result);
    FImpNames.Add(AName);
    FImpGot.Add(-1);
  end;
end;

procedure TMachOLinker.CollectImports;
var
  I, J, K, Imp: Int;
  Obj: TMachOFile;
  Sec: TMoSection;
  R: TMoReloc;
  Sym: TMoSymbol;
begin
  { classify every reloc target: an extern reloc naming a symbol that no
    object defines is a libSystem import.  BRANCH26 imports additionally
    need a got slot (their stub loads through it). }
  for I := 0 to FObjs.Count - 1 do
  begin
    Obj := FObjs.Get(I);
    for J := 0 to Obj.Sections.Count - 1 do
    begin
      Sec := Obj.Sections.Get(J);
      { debug-info pointers never import: an unresolved one is left zero
        (ApplyFixups), it must not drag a dyld bind into the image }
      if StreamOfSection(Sec) = smOpdf then Continue;
      for K := 0 to Sec.Relocs.Count - 1 do
      begin
        R := Sec.Relocs.Get(K);
        if R.RType = ARM64_RELOC_ADDEND then Continue;
        if not R.IsExtern then
          raise EMachOLinker.Create(
            'macho linker: section-relative relocation in ' +
            Obj.SourceName + ' (only symbol relocations are emitted)');
        Sym := Obj.Symbols.Get(R.SymbolNum);
        if Sym.Sect <> 0 then Continue;              { defined here }
        if FDefIndex.ContainsKey(Sym.Name) then Continue;  { elsewhere }
        Imp := ImportOf(Sym.Name);
        { a branch reaches the import through its stub, and a GOT load
          (the address of a routine in a dylib) reads the slot itself }
        if ((R.RType = ARM64_RELOC_BRANCH26) or
            (R.RType = ARM64_RELOC_GOT_LOAD_PAGE21) or
            (R.RType = ARM64_RELOC_GOT_LOAD_PAGEOFF12)) and
           (FImpGot.Get(Imp) < 0) then
        begin
          FImpGot.SetItem(Imp, FNumGot);
          FNumGot := FNumGot + 1;
        end;
      end;
    end;
  end;
end;

procedure TMachOLinker.SynthesiseStubs;
var
  I: Int;
begin
  { stub area at the end of __text (one 12-byte stub per got-backed
    import, in got order), got slots at the end of __data.  The stub
    instruction words are written AFTER layout in ApplyFixups — the
    adrp/ldr pair needs the final addresses. }
  PadStream(FText, 4);
  FStubBase := Length(FText);
  for I := 1 to FNumGot * STUB_SIZE do
    FText := FText + Chr(0);
  PadStream(FData, 8);
  FGotBase := Length(FData);
  for I := 1 to FNumGot * 8 do
    FData := FData + Chr(0);
end;

function TMachOLinker.StreamVm(AStream: Int): Int64;
begin
  case AStream of
    smText:  Result := FLayout.TextVm;
    smConst: Result := FLayout.ConstVm;
    smData:  Result := FLayout.DataVm;
    smTvars: Result := FLayout.TvarsVm;
    smTdata: Result := FLayout.TdataVm;
    smTbss:  Result := FLayout.TbssVm;
    smBss:   Result := FLayout.BssVm;
    smOpdf:  Result := FLayout.OpdfVm;
  else
    raise EMachOLinker.Create('macho linker: address of dropped section');
  end;
end;

function TMachOLinker.SectionVm(AFlat: Int): Int64;
begin
  Result := StreamVm(FSecStream.Get(AFlat)) + FSecBase.Get(AFlat);
end;

function TMachOLinker.DefinedVm(AIdx: Int): Int64;
begin
  Result := SectionVm(FDefSec.Get(AIdx)) + FDefOff.Get(AIdx);
end;

procedure TMachOLinker.PatchStream(AStream: Int; AOff: Int64;
  ASize: Int; AValue: Int64);

  procedure PutInto(var S: string);
  var
    L: Int;
  begin
    for L := 0 to ASize - 1 do
      S[AOff + L] := Chr((AValue shr (L * 8)) and $FF);
  end;

begin
  case AStream of
    smText:  PutInto(FText);
    smConst: PutInto(FConst);
    smData:  PutInto(FData);
    smTvars: PutInto(FTvars);
    smTdata: PutInto(FTdata);
    smOpdf:  PutInto(FOpdf);
  else
    raise EMachOLinker.Create('macho linker: patch into zerofill section');
  end;
end;

function TMachOLinker.ReadStream(AStream: Int; AOff: Int64;
  ASize: Int): Int64;

  function GetFrom(const S: string): Int64;
  var
    M: Int;
    V: Int64;
  begin
    V := 0;
    for M := 0 to ASize - 1 do
      V := V or (Int64(OrdAt(S, AOff + M) and $FF) shl (M * 8));
    Result := V;
  end;

begin
  case AStream of
    smText:  Result := GetFrom(FText);
    smConst: Result := GetFrom(FConst);
    smData:  Result := GetFrom(FData);
    smTvars: Result := GetFrom(FTvars);
    smTdata: Result := GetFrom(FTdata);
    smOpdf:  Result := GetFrom(FOpdf);
  else
    raise EMachOLinker.Create('macho linker: read from zerofill section');
  end;
end;

function TMachOLinker.TargetOf(AObj: Int; ASym: TMoSymbol;
  AOwnText: Boolean; out AIsImport: Boolean): Int64;
var
  DefIdx: Int;
  Obj: TMachOFile;
  Own: Boolean;
begin
  { An EXTERNAL symbol always binds to the one definition CollectSymbols
    kept, even when this object defines it too: every unit carries its
    own weak copy of e.g. _typeinfo.TObject, and binding to the local
    copy left the program with several distinct "TObject"s -- a class
    declared in a unit then never reached the TObject a handler or `is`
    compared against, so `on E: TObject` matched nothing.  Only a
    non-external (file-local) symbol resolves to its own section.

    Except (AOwnText) for the text an unwind block or a distance is about:
    that is this object's own copy.  Apple's assembler writes a file-local
    label as the symbol before it plus an offset, and that symbol may be a
    weak routine of which another object's copy was kept. }
  Obj := FObjs.Get(AObj);
  AIsImport := False;
  Own := AOwnText and (ASym.Sect <> 0) and
    (StreamOfSection(Obj.Sections.Get(ASym.Sect - 1)) = smText);
  if not Own and ASym.IsExt() and FDefIndex.TryGetValue(ASym.Name, DefIdx) then
    Exit(DefinedVm(DefIdx));
  if ASym.Sect <> 0 then
    Exit(SectionVm(FSecFirst.Get(AObj) + (ASym.Sect - 1))
      + (ASym.Value - Obj.Sections.Get(ASym.Sect - 1).Addr));
  AIsImport := True;
  Result := 0;
end;

procedure TMachOLinker.ApplyFixups;
var
  I, J, K, Strm, Imp: Int;
  Obj: TMachOFile;
  Sec: TMoSection;
  R: TMoReloc;
  Sym: TMoSymbol;
  Flat, DefIdx: Int;
  SiteOff, SiteVm, Target, Addend, Delta, PageDelta: Int64;
  W: Int;
  Scale: Int;
  IsImport, PairImport, Paired: Boolean;
  Pair: TMoReloc;
  Minuend: TMoSymbol;
  StubVm, GotVm: Int64;
begin
  { got binds: each slot binds its import at launch (non-lazy) }
  for I := 0 to FImpNames.Count - 1 do
    if FImpGot.Get(I) >= 0 then
      FWriter.AddBind(FLayout.DataVm + FGotBase + Int64(FImpGot.Get(I)) * 8,
        BindNameOf(FImpNames.Get(I)), BindOrdinalOf(FImpNames.Get(I)));

  { stub bodies: adrp x16, got@page / ldr x16, [x16, got&fff] / br x16 }
  for I := 0 to FImpNames.Count - 1 do
  begin
    if FImpGot.Get(I) < 0 then Continue;
    StubVm := FLayout.TextVm + FStubBase + Int64(FImpGot.Get(I)) * STUB_SIZE;
    GotVm := FLayout.DataVm + FGotBase + Int64(FImpGot.Get(I)) * 8;
    PageDelta := (GotVm shr 12) - (StubVm shr 12);
    W := $90000010
      or ((PageDelta and 3) shl 29)
      or (((PageDelta shr 2) and $7FFFF) shl 5);
    PatchStream(smText, FStubBase + Int64(FImpGot.Get(I)) * STUB_SIZE,
      4, W);
    W := $F9400210 or (((GotVm and $FFF) shr 3) shl 10);
    PatchStream(smText, FStubBase + Int64(FImpGot.Get(I)) * STUB_SIZE + 4,
      4, W);
    PatchStream(smText, FStubBase + Int64(FImpGot.Get(I)) * STUB_SIZE + 8,
      4, $D61F0200);
  end;

  for I := 0 to FObjs.Count - 1 do
  begin
    Obj := FObjs.Get(I);
    for J := 0 to Obj.Sections.Count - 1 do
    begin
      Sec := Obj.Sections.Get(J);
      Flat := FSecFirst.Get(I) + J;
      Strm := FSecStream.Get(Flat);
      if Strm = smDropped then Continue;
      Addend := 0;
      Paired := False;
      for K := 0 to Sec.Relocs.Count - 1 do
      begin
        R := Sec.Relocs.Get(K);
        if Paired then
        begin
          { the second half of a difference, applied with the first }
          Paired := False;
          Continue;
        end;
        if R.RType = ARM64_RELOC_ADDEND then
        begin
          { pseudo-reloc: 24-bit addend for the reloc that follows }
          Addend := R.SymbolNum;
          if (Addend and $800000) <> 0 then
            Addend := Addend - $1000000;
          Continue;
        end;
        Sym := Obj.Symbols.Get(R.SymbolNum);
        SiteOff := FSecBase.Get(Flat) + R.Address;
        SiteVm := StreamVm(Strm) + SiteOff;
        Target := Self.TargetOf(I, Sym,
          (StreamOfSection(Sec) = smUnwind) or
          (R.RType = ARM64_RELOC_SUBTRACTOR), IsImport);

        case R.RType of
          ARM64_RELOC_SUBTRACTOR:
          begin
            { 'A - B': this one names B, and the UNSIGNED one that follows it,
              at the same address, names A.  The field holds a constant to
              add.  A distance does not move with the image: no rebase. }
            if K + 1 >= Sec.Relocs.Count then
              raise EMachOLinker.Create('macho linker: a subtractor ' +
                'relocation without its pair (in ' + Obj.SourceName + ')');
            Pair := Sec.Relocs.Get(K + 1);
            if (Pair.RType <> ARM64_RELOC_UNSIGNED) or
               (Pair.Address <> R.Address) or (Pair.Length_ <> R.Length_) or
               not (R.Length_ in [2, 3]) then
              raise EMachOLinker.Create('macho linker: malformed subtractor ' +
                'relocation pair (in ' + Obj.SourceName + ')');
            Minuend := Obj.Symbols.Get(Pair.SymbolNum);
            Delta := Self.TargetOf(I, Minuend, True, PairImport) - Target;
            if IsImport or PairImport then
              raise EMachOLinker.Create('macho linker: difference of ' +
                Minuend.Name + ' and ' + Sym.Name + ', of which one is not ' +
                'defined (in ' + Obj.SourceName + ')');
            PatchStream(Strm, SiteOff, 1 shl R.Length_,
              Delta + ReadStream(Strm, SiteOff, 1 shl R.Length_));
            Paired := True;
          end;
          ARM64_RELOC_UNSIGNED:
          begin
            if R.Length_ <> 3 then
              raise EMachOLinker.Create(
                'macho linker: non-8-byte absolute relocation');
            if Strm = smOpdf then
            begin
              { debug info: the LINK-TIME address, no rebase -- the debugger
                adds the ASLR slide, exactly as it does for an ELF PIE.  A
                symbol no object defines leaves the field zero (the debugger
                treats it as unknown) rather than failing the build. }
              if IsImport then
              begin
                PatchStream(Strm, SiteOff, 8, 0);
                WriteLn(StdErr, 'macho linker: note: OPDF debug info ',
                  'references undefined symbol ''', Sym.Name,
                  '''; its address is left 0');
              end
              else
                PatchStream(Strm, SiteOff, 8,
                  Target + ReadStream(Strm, SiteOff, 8));
            end
            else if IsImport then
            begin
              { direct data bind at the site (e.g. a TLV descriptor's
                thunk pointer to __tlv_bootstrap) }
              PatchStream(Strm, SiteOff, 8, 0);
              FWriter.AddBind(SiteVm, BindNameOf(Sym.Name),
                BindOrdinalOf(Sym.Name));
            end
            else if (Strm = smTvars) and
                    ((FSecStream.Get(FSecFirst.Get(I) + (Sym.Sect - 1))
                        = smTdata) or
                     (FSecStream.Get(FSecFirst.Get(I) + (Sym.Sect - 1))
                        = smTbss)) then
            begin
              { TLV descriptor storage field: the OFFSET of the variable
                inside the contiguous TLV content region, not an address }
              PatchStream(Strm, SiteOff, 8,
                Target + ReadStream(Strm, SiteOff, 8)
                - FLayout.TdataVm);
            end
            else if (Strm = smText) or (Strm = smConst) then
              raise EMachOLinker.Create(
                'macho linker: absolute pointer to ' + Sym.Name +
                ' in a read-only section (' + Obj.SourceName +
                ') — pointer-carrying tables belong in .data')
            else
            begin
              PatchStream(Strm, SiteOff, 8,
                Target + ReadStream(Strm, SiteOff, 8));
              FWriter.AddRebase(SiteVm);
            end;
          end;
          ARM64_RELOC_BRANCH26:
          begin
            if IsImport then
            begin
              Imp := ImportOf(Sym.Name);
              Target := FLayout.TextVm + FStubBase
                + Int64(FImpGot.Get(Imp)) * STUB_SIZE;
            end;
            Delta := (Target + Addend) - SiteVm;
            if (Delta > $7FFFFFF) or (Delta < -$8000000) then
              raise EMachOLinker.Create('macho linker: branch to ' +
                Sym.Name + ' out of range');
            W := ReadStream(Strm, SiteOff, 4);
            W := W or ((Delta shr 2) and $3FFFFFF);
            PatchStream(Strm, SiteOff, 4, W);
          end;
          ARM64_RELOC_GOT_LOAD_PAGE21:
          begin
            { the page of the import's got slot; a symbol this image
              defines needs no slot, and its PAGEOFF12 half is relaxed to an
              ADD, as Apple's ld does }
            if IsImport then
            begin
              Imp := ImportOf(Sym.Name);
              Target := FLayout.DataVm + FGotBase
                + Int64(FImpGot.Get(Imp)) * 8;
              Addend := 0;
            end;
            PageDelta := ((Target + Addend) shr 12) - (SiteVm shr 12);
            W := ReadStream(Strm, SiteOff, 4);
            W := W or ((PageDelta and 3) shl 29)
              or (((PageDelta shr 2) and $7FFFF) shl 5);
            PatchStream(Strm, SiteOff, 4, W);
          end;
          ARM64_RELOC_GOT_LOAD_PAGEOFF12:
          begin
            W := ReadStream(Strm, SiteOff, 4);
            if (W and $FFC00000) <> $F9400000 then
              raise EMachOLinker.Create('macho linker: a GOT load of ' +
                Sym.Name + ' must be a 64-bit LDR (in ' + Obj.SourceName +
                ')');
            if IsImport then
            begin
              Imp := ImportOf(Sym.Name);
              Target := FLayout.DataVm + FGotBase
                + Int64(FImpGot.Get(Imp)) * 8;
              W := W or (((Target and $FFF) shr 3) shl 10);
            end
            else
              { relaxed: Rn and Rd kept, LDR becomes ADD-immediate of the
                symbol's own page offset }
              W := $91000000 or (W and $3FF)
                or (((Target + Addend) and $FFF) shl 10);
            PatchStream(Strm, SiteOff, 4, W);
          end;
          ARM64_RELOC_PAGE21,
          ARM64_RELOC_TLVP_LOAD_PAGE21:
          begin
            if IsImport then
              raise EMachOLinker.Create('macho linker: page reference to '
                + 'undefined symbol ' + Sym.Name);
            PageDelta := ((Target + Addend) shr 12) - (SiteVm shr 12);
            W := ReadStream(Strm, SiteOff, 4);
            W := W or ((PageDelta and 3) shl 29)
              or (((PageDelta shr 2) and $7FFFF) shl 5);
            PatchStream(Strm, SiteOff, 4, W);
          end;
          ARM64_RELOC_PAGEOFF12,
          ARM64_RELOC_TLVP_LOAD_PAGEOFF12:
          begin
            if IsImport then
              raise EMachOLinker.Create('macho linker: pageoff reference '
                + 'to undefined symbol ' + Sym.Name);
            W := ReadStream(Strm, SiteOff, 4);
            if (R.RType = ARM64_RELOC_TLVP_LOAD_PAGEOFF12)
               and ((W and $3B000000) = $39000000) then
            begin
              { TLV RELAXATION, exactly as Apple's ld performs it.  The
                canonical access sequence LOADS the descriptor's address out of
                a __thread_ptrs slot, because the descriptor may live in another
                image.  For one defined in THIS image no slot is needed — the
                address can be formed directly — so the linker rewrites the LDR
                into an ADD.  We never materialise a slot, so this relaxation is
                mandatory, not an optimisation: without it the LDR would deref
                one level too many and we would call through the thunk's
                CONTENTS (BUG-20260726-arm64-tlv-nonldr-reloc).

                Keep Rn (bits 9:5) and Rd (bits 4:0), swap the LDR opcode for
                ADD-immediate (0xF9400000 -> 0x91000000) and write the RAW
                12-bit offset: an add-immediate is unscaled, whereas the LDR it
                replaces had its immediate scaled by the access size. }
              W := $91000000 or (W and $3FF);
              W := W or (((Target + Addend) and $FFF) shl 10);
            end
            else
            begin
              { scaled load/store class shifts the immediate by its size;
                add-immediate takes the raw low 12 bits }
              if (W and $3B000000) = $39000000 then
                Scale := (W shr 30) and 3
              else
                Scale := 0;
              W := W or ((((Target + Addend) and $FFF) shr Scale)
                shl 10);
            end;
            PatchStream(Strm, SiteOff, 4, W);
          end;
        else
          raise EMachOLinker.Create('macho linker: relocation kind ' +
            IntToStr(R.RType) + ' not supported (in ' + Obj.SourceName
            + ')');
        end;
        Addend := 0;
      end;
    end;
  end;
end;

function TMachOLinker.Link(const AEntrySym: string): string;
var
  I, DefIdx: Int;
begin
  MergeSections();
  CollectSymbols();
  DefineUnwindBounds();
  CollectImports();
  SynthesiseStubs();

  FWriter.SetText(FText);
  FWriter.SetConst(FConst);
  FWriter.SetData(FData);
  FWriter.SetTvars(FTvars);
  FWriter.SetTdata(FTdata);
  FWriter.SetTbssSize(FTbssSize);
  FWriter.SetBssSize(FBssSize);
  FWriter.SetOpdf(FOpdf);
  FLayout := FWriter.ComputeLayout();

  ApplyFixups();

  { payloads changed in place — hand the patched bytes over (same sizes,
    so the layout is unchanged) }
  FWriter.SetText(FText);
  FWriter.SetConst(FConst);
  FWriter.SetData(FData);
  FWriter.SetTvars(FTvars);
  FWriter.SetTdata(FTdata);
  FWriter.SetOpdf(FOpdf);

  for I := 0 to FDefNames.Count - 1 do
    FWriter.AddGlobal(FDefNames.Get(I), DefinedVm(I));

  if not FDefIndex.TryGetValue(AEntrySym, DefIdx) then
    raise EMachOLinker.Create('macho linker: entry symbol ' + AEntrySym +
      ' is not defined by any input');
  FWriter.SetEntryTextOffset(DefinedVm(DefIdx) - FLayout.TextVm);

  Result := FWriter.Finish();
end;

procedure TMachOLinker.SetEntitlements(const APlistXml: string);
begin
  FWriter.SetEntitlements(APlistXml);
end;

procedure TMachOLinker.LinkToFile(const AEntrySym, AOutPath: string);
var
  Bytes: string;
  FOut: TFileOutputStream;
begin
  FWriter.SetIdentifier(ExtractFileName(AOutPath));
  Bytes := Link(AEntrySym);
  { Unlink any existing file at AOutPath before writing, matching
    TLinker.Link's ELF counterpart.  Overwriting an executable IN PLACE
    (same inode) at a path the kernel recently validated/executed makes
    macOS's code-integrity checks kill the NEXT execution outright
    (SIGKILL, exit 137) even though the new file's own signature is valid —
    the kernel is guarding against a binary's bytes changing after being
    mapped for execution.  Deleting first forces a fresh inode, sidestepping
    the check entirely.  Reproduced by: compile -> run -> recompile to the
    SAME --output path -> run again. }
  if FileExists(AOutPath) then
    DeleteFile(AOutPath);
  FOut := TFileOutputStream.Create(AOutPath);
  try
    FOut.Write(PChar(Bytes), Length(Bytes));
    FOut.Flush();
  finally
    FOut.Close();
    FOut.Free();
  end;
end;

end.
