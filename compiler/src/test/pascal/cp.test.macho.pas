{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.macho;

{ Structural tests for the Mach-O container writer (macos-arm64 Phase 1).

  Emit an MH_OBJECT with blaise.machowriter, parse it back with
  blaise.machoreader, and assert the header, section, symbol-ordering and
  relocation shapes.  This is the Linux-CI lane of the macOS target: no
  Mac is needed to pin the container format. }

interface

uses
  SysUtils, Classes, Generics.Collections, blaise.testing, uStrCompat,
  blaise.container.writer,
  blaise.machowriter, blaise.machoreader, blaise.sha256,
  blaise.linker.macho.dylib, blaise.linker.macho, blaise.assembler.arm64;

type
  TMachOWriterTests = class(TTestCase)
  private
    function BuildProbe: TMachOFile;
  published
    procedure TestHeader_MagicCpuFiletype;
    procedure TestWeakSymbolFirst_BytesBeforeIt;
    procedure TestSections_NamesAndOrder_ZerofillLast;
    procedure TestSections_FileOffsetsAndAddrs;
    procedure TestSymbols_OrderedLocalExtdefUndef;
    procedure TestSymbols_ValuesAreSectionRelativeAddrs;
    procedure TestSymbols_WeakDefCarriesDesc;
    { a section is written when a symbol is defined in it, even with no bytes }
    procedure TestSymbols_DefinedInSectionWithoutBytes;
    procedure TestReloc_Branch26_ExternPcRel;
    procedure TestReloc_PagePair_Types;
    procedure TestReloc_AddendPseudo_PrecedesTarget;
    procedure TestReloc_Unsigned_AddendFoldedIntoData;
    procedure TestReloc_SymbolIndexRemappedAfterReorder;
    procedure TestReloc_X86KindRejected;
    procedure TestInterfaceSeam_MachOViaIContainerWriter;
  end;

  { MH_EXECUTE structural tests (Phase 1B): build a tiny resolved image
    with TMachOExecWriter and pin the segment/load-command shape dyld
    checks.  LC_CODE_SIGNATURE is Phase 4, so the image is structurally
    complete but not yet runnable on Apple Silicon. }
  TMachOExecWriterTests = class(TTestCase)
  private
    function BuildExec: TMachOFile;
    function RdU32At(const ABuf: string; AOff: Int): UInt32;
    function RdU64At(const ABuf: string; AOff: Int): Int64;
  published
    procedure TestExecHeader_TypeAndPieFlags;
    procedure TestPageZero_FourGiBUnmapped;
    procedure TestTextSegment_BaseAndPageAlignment;
    procedure TestDataSegment_BssZerofillTail;
    procedure TestLinkEdit_CoversDyldInfoAndSymtab;
    { a 32-bit field at or above 2^31 (a load-command type with
      LC_REQ_DYLD, a section attribute) reads back as its unsigned value }
    procedure TestReader_HighBitFieldsReadUnsigned;
    { __DATA,__blaise_unw blocks from every object are folded into __data,
      bracketed by section$start$/section$end$__DATA$__blaise_unw, with their
      absolute words pointing into __text }
    procedure TestLinker_UnwindSectionBounds;
    { @Routine of a routine in a dylib: the address is read from a dyld-bound
      got slot; for a symbol the image defines the load is relaxed to an
      add of the symbol itself }
    procedure TestLinker_GotLoad_ImportSlotAndLocalRelaxed;
    { 'A - B' as Apple's assembler writes it: a SUBTRACTOR and an UNSIGNED
      relocation, in an unwind block that describes a weak routine another
      object defines as well (BUG-20261224-macho-subtractor) }
    procedure TestLinker_Subtractor_OwnCopyOfAWeakRoutine;
    procedure TestEntry_LCMainNotUnixthread;
    procedure TestDylinkerAndLibSystem;
    procedure TestBuildVersion_PlatformMacOS;
    procedure TestRebaseStream_OpcodesDecode;
    procedure TestBindStream_NamesLibSystemSymbol;
    procedure TestGlobals_InSymtab;
    { a library beyond libSystem gets its own LC_LOAD_DYLIB (ordinal 2),
      the load commands grow by it, and each bind carries its library's
      ordinal -- set in the opcode stream only where it changes; a
      flat-lookup bind uses the special ordinal }
    procedure TestExtraDylib_LoadCommandAndBindOrdinals;
    { AddDylib after a layout query would move __TEXT under code already
      resolved against the old address: refused }
    procedure TestExtraDylib_AfterLayoutRefused;
    { --debug-opdf: the OPDF payload rides in a read-only __OPDF segment of
      its own between __DATA and __LINKEDIT, byte for byte; an image
      without one carries no __OPDF segment at all }
    procedure TestOpdf_OwnReadOnlySegment;
  end;

  { blaise.linker.macho.dylib: what a bound C library exports }
  TMachODylibTests = class(TTestCase)
  published
    procedure TestTbdStub_InstallNameAndSymbols;
    procedure TestTbdStub_ReexportsMarkExportsUnknown;
    procedure TestTbdStub_InlinedReexportsKeepExportsKnown;
    { libSystem's real export set, from the SDK stub; skipped without
      Xcode Command Line Tools }
    procedure TestLibSystemExports_FromSdk;
    procedure TestBindOrdinal_KnownLibSystem;
    procedure TestBindOrdinal_NoLibSystemStub;
    procedure TestExportTrie_EveryTerminalNamed;
    procedure TestDylibImage_FatArm64SliceIdAndTrie;
    procedure TestLibSystemLinkNames;
    { the SDK's text stub resolves -lz to the shared-cache install name;
      skipped without Xcode Command Line Tools }
    procedure TestResolve_SdkLibz;
    procedure TestResolve_MissingLibraryNamesTheSearch;
  end;

  TSha256Tests = class(TTestCase)
  published
    procedure TestFipsVectors;
    procedure TestExecSignature_PageHashesRecompute;
  end;

implementation

{ Build a representative object through the IContainerWriter seam:
    __text:  16 bytes, one local label, one global func, a bl to an
             undefined symbol, an adrp/add pair against the global data
    __const: 8 bytes
    __data:  a pointer-sized slot with an UNSIGNED reloc (addend 16)
    __bss:   reserved zerofill
  Symbol insertion order deliberately interleaves undef/global/local so
  the serialised local->extdef->undef reordering is actually exercised. }
function TMachOWriterTests.BuildProbe: TMachOFile;
var
  W: IContainerWriter;
  UndefIdx, GlobIdx, LocIdx, DataIdx: Int;
  Buf: string;
begin
  W := TMachOObjectWriter.Create();

  { interleave: extern first, then a global, then a local }
  UndefIdx := W.ExternSymbol('_puts');

  W.AlignSection(cskText, 4);
  GlobIdx := W.DefineSymbol('_probe_fn', cskText, 0, 0, csbGlobal, cstFunc);
  W.AppendDWord(cskText, $D503201F);          { nop }
  W.AppendDWord(cskText, $94000000);          { bl 0 (reloc patches) }
  W.AddReloc(cskText, 4, UndefIdx, crkArm64Branch26, 0);
  LocIdx := W.DefineSymbol('Lloc', cskText, 8, 0, csbLocal, cstNone);
  W.AppendDWord(cskText, $90000000);          { adrp x0, _probe_data@PAGE }
  W.AppendDWord(cskText, $91000000);          { add x0, x0, @PAGEOFF }

  W.AlignSection(cskData, 8);
  DataIdx := W.DefineSymbol('_probe_data', cskData, 0, 8, csbGlobal, cstObject);
  W.AppendQWord(cskData, 0);
  W.AddReloc(cskData, 0, GlobIdx, crkArm64Abs64, 16);

  W.AddReloc(cskText, 8, DataIdx, crkArm64Page21, 0);
  W.AddReloc(cskText, 12, DataIdx, crkArm64PageOff12, 0);

  W.AlignSection(cskRodata, 8);
  W.AppendQWord(cskRodata, $1122334455667788);

  W.ReserveBss(cskBss, 32);

  { weak-defined global in __data }
  W.DefineSymbol('_probe_weak', cskData, 8, 0, csbWeak, cstObject);
  W.AppendQWord(cskData, 0);

  Buf := W.Finish();
  Result := ParseMachO(Buf, 'probe.o');
end;

{ ld64 reports a weak symbol at the start of a section as a duplicate when
  another object has one too. }
procedure TMachOWriterTests.TestWeakSymbolFirst_BytesBeforeIt;
var
  W: TMachOObjectWriter;
  F: TMachOFile;
  Buf: string;
begin
  W := TMachOObjectWriter.Create();
  W.AlignSection(cskData, 8);
  W.DefineSymbol('_first_weak', cskData, 0, 0, csbWeak, cstObject);
  W.AppendQWord(cskData, $1122334455667788);
  W.DefineSymbol('_second', cskData, 8, 0, csbGlobal, cstObject);
  W.AppendQWord(cskData, 7);
  Buf := W.Finish();
  F := ParseMachO(Buf, 'weak.o');
  AssertEquals('the section grew', 32, Int(F.FindSection('__DATA', '__data').Size));
  AssertEquals('weak symbol', 16, Int(F.FindSymbol('_first_weak').Value));
  AssertEquals('the one behind it', 24, Int(F.FindSymbol('_second').Value));
end;

procedure TMachOWriterTests.TestHeader_MagicCpuFiletype;
var
  F: TMachOFile;
begin
  F := BuildProbe();
  try
    AssertEquals(CPU_TYPE_ARM64, F.CpuType);
    AssertEquals(CPU_SUBTYPE_ARM64_ALL, F.CpuSubtype);
    AssertEquals(MH_OBJECT, F.FileType);
    { with the flag ld64 may move code the unwind tables describe by offset }
    AssertTrue('MH_SUBSECTIONS_VIA_SYMBOLS not set',
      (F.Flags and MH_SUBSECTIONS_VIA_SYMBOLS) = 0);
    AssertEquals(1, F.Segments.Count);
    AssertEquals('', F.Segments.Get(0).Name);
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestSections_NamesAndOrder_ZerofillLast;
var
  F: TMachOFile;
  I, TextIdx, BssIdx: Int;
begin
  F := BuildProbe();
  try
    AssertTrue('__text present', F.FindSection('__TEXT', '__text') <> nil);
    AssertTrue('__const present', F.FindSection('__TEXT', '__const') <> nil);
    AssertTrue('__data present', F.FindSection('__DATA', '__data') <> nil);
    AssertTrue('__bss present', F.FindSection('__DATA', '__bss') <> nil);
    AssertTrue('__bss is zerofill',
      (F.FindSection('__DATA', '__bss').Flags and $FF) = S_ZEROFILL);
    TextIdx := -1;
    BssIdx := -1;
    for I := 0 to F.Sections.Count - 1 do
    begin
      if F.Sections.Get(I).SectName = '__text' then TextIdx := I;
      if F.Sections.Get(I).SectName = '__bss' then BssIdx := I;
    end;
    AssertTrue('zerofill section serialised after file-backed ones',
      BssIdx > TextIdx);
    AssertEquals('zerofill has no file offset', 0,
      F.FindSection('__DATA', '__bss').Offset);
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestSections_FileOffsetsAndAddrs;
var
  F: TMachOFile;
  T: TMoSection;
begin
  F := BuildProbe();
  try
    T := F.FindSection('__TEXT', '__text');
    AssertEquals(16, Int32(T.Size));
    AssertTrue('text data offset lands after the load commands',
      T.Offset >= 32);
    AssertEquals('text bytes round-trip: nop first',
      $1F, StrAt(T.Data, 0));
    AssertEquals('text addr starts the object vm layout', 0, Int32(T.Addr));
    AssertTrue('data addr follows text/const',
      F.FindSection('__DATA', '__data').Addr >=
      T.Addr + T.Size);
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestSymbols_OrderedLocalExtdefUndef;
var
  F: TMachOFile;
begin
  F := BuildProbe();
  try
    { local (Lloc), extdef (_probe_fn/_probe_data/_probe_weak), undef (_puts) }
    AssertEquals(0, F.ILocalSym);
    AssertEquals(1, F.NLocalSym);
    AssertEquals(1, F.IExtDefSym);
    AssertEquals(3, F.NExtDefSym);
    AssertEquals(4, F.IUndefSym);
    AssertEquals(1, F.NUndefSym);
    AssertEquals('Lloc', F.Symbols.Get(0).Name);
    AssertEquals('_puts', F.Symbols.Get(4).Name);
    AssertTrue('undef symbol shape', F.Symbols.Get(4).IsUndef());
    AssertTrue('undef symbol external', F.Symbols.Get(4).IsExt());
    AssertTrue('local symbol not external', not F.Symbols.Get(0).IsExt());
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestSymbols_ValuesAreSectionRelativeAddrs;
var
  F: TMachOFile;
  S: TMoSymbol;
  D: TMoSection;
begin
  F := BuildProbe();
  try
    S := F.FindSymbol('Lloc');
    AssertTrue(S <> nil);
    AssertEquals('n_value = section addr + offset', 8, Int32(S.Value));
    S := F.FindSymbol('_probe_data');
    D := F.FindSection('__DATA', '__data');
    AssertEquals(Int32(D.Addr), Int32(S.Value));
    AssertEquals('n_sect is the 1-based ordinal of __data',
      3, S.Sect);   { emitted order: __text(1) __const(2) __data(3) }
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestSymbols_WeakDefCarriesDesc;
var
  F: TMachOFile;
  S: TMoSymbol;
begin
  F := BuildProbe();
  try
    S := F.FindSymbol('_probe_weak');
    AssertTrue(S <> nil);
    AssertTrue('weak definition flagged N_WEAK_DEF',
      (S.Desc and N_WEAK_DEF) <> 0);
    AssertTrue('weak definition still external', S.IsExt());
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestSymbols_DefinedInSectionWithoutBytes;
var
  W: TMachOObjectWriter;
  F: TMachOFile;
  S: TMoSymbol;
begin
  W := TMachOObjectWriter.Create();
  W.AppendDWord(cskText, $D65F03C0);          { ret }
  W.AlignSection(cskBss, 8);
  W.DefineSymbol('_g_Empty', cskBss, 0, 0, csbGlobal, cstObject);
  W.AlignSection(cskRodata, 8);               { touched, and left unused }
  F := ParseMachO(W.Finish(), 'empty.o');
  S := F.FindSymbol('_g_Empty');
  AssertTrue('the symbol is there', S <> nil);
  AssertEquals('defined in the second section', 2, S.Sect);
  AssertTrue('its section is there', F.FindSection('__DATA', '__bss') <> nil);
  AssertEquals('an unused section is not', 2,
    F.Sections.Count);
end;

procedure TMachOWriterTests.TestReloc_Branch26_ExternPcRel;
var
  F: TMachOFile;
  T: TMoSection;
  R: TMoReloc;
begin
  F := BuildProbe();
  try
    T := F.FindSection('__TEXT', '__text');
    AssertEquals(3, T.Relocs.Count);   { branch26 + page21 + pageoff12 }
    R := T.Relocs.Get(0);
    AssertEquals(ARM64_RELOC_BRANCH26, R.RType);
    AssertEquals(4, R.Address);
    AssertTrue('branch26 is pc-relative', R.PcRel);
    AssertTrue('branch26 is extern', R.IsExtern);
    AssertEquals('branch26 width 4 bytes', 2, R.Length_);
    AssertEquals('targets _puts',
      '_puts', F.Symbols.Get(R.SymbolNum).Name);
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestReloc_PagePair_Types;
var
  F: TMachOFile;
  T: TMoSection;
begin
  F := BuildProbe();
  try
    T := F.FindSection('__TEXT', '__text');
    AssertEquals(ARM64_RELOC_PAGE21, T.Relocs.Get(1).RType);
    AssertTrue('page21 pc-relative', T.Relocs.Get(1).PcRel);
    AssertEquals(ARM64_RELOC_PAGEOFF12, T.Relocs.Get(2).RType);
    AssertTrue('pageoff12 not pc-relative', not T.Relocs.Get(2).PcRel);
    AssertEquals('page21 targets _probe_data',
      '_probe_data', F.Symbols.Get(T.Relocs.Get(1).SymbolNum).Name);
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestReloc_AddendPseudo_PrecedesTarget;
var
  W: IContainerWriter;
  F: TMachOFile;
  T: TMoSection;
  Idx: Int;
begin
  W := TMachOObjectWriter.Create();
  Idx := W.ExternSymbol('_target');
  W.AppendDWord(cskText, $94000000);
  W.AddReloc(cskText, 0, Idx, crkArm64Branch26, 8);
  F := ParseMachO(W.Finish(), 'addend.o');
  try
    T := F.FindSection('__TEXT', '__text');
    AssertEquals(2, T.Relocs.Count);
    AssertEquals('pseudo first', ARM64_RELOC_ADDEND, T.Relocs.Get(0).RType);
    AssertEquals('addend rides in r_symbolnum', 8, T.Relocs.Get(0).SymbolNum);
    AssertTrue('pseudo is non-extern', not T.Relocs.Get(0).IsExtern);
    AssertEquals('same address as its target reloc',
      T.Relocs.Get(1).Address, T.Relocs.Get(0).Address);
    AssertEquals(ARM64_RELOC_BRANCH26, T.Relocs.Get(1).RType);
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestReloc_Unsigned_AddendFoldedIntoData;
var
  F: TMachOFile;
  D: TMoSection;
  R: TMoReloc;
begin
  F := BuildProbe();
  try
    D := F.FindSection('__DATA', '__data');
    AssertEquals(1, D.Relocs.Count);
    R := D.Relocs.Get(0);
    AssertEquals(ARM64_RELOC_UNSIGNED, R.RType);
    AssertEquals('pointer width 8 bytes', 3, R.Length_);
    AssertTrue('absolute, not pc-relative', not R.PcRel);
    { the addend (16) was folded into the slot bytes, not a pseudo-reloc }
    AssertEquals(16, StrAt(D.Data, 0));
    AssertEquals(0, StrAt(D.Data, 1));
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestReloc_SymbolIndexRemappedAfterReorder;
var
  F: TMachOFile;
  T: TMoSection;
begin
  F := BuildProbe();
  try
    { _puts was inserted FIRST (writer index 0) but serialises LAST
      (undef range).  The branch26 record must reference the serialised
      index — if the remap were missing it would name Lloc instead. }
    T := F.FindSection('__TEXT', '__text');
    AssertEquals(4, T.Relocs.Get(0).SymbolNum);
    AssertEquals('_puts', F.Symbols.Get(T.Relocs.Get(0).SymbolNum).Name);
  finally
    F.Free();
  end;
end;

procedure TMachOWriterTests.TestReloc_X86KindRejected;
var
  W: IContainerWriter;
  Raised: Boolean;
  Buf: string;
begin
  W := TMachOObjectWriter.Create();
  W.AppendDWord(cskText, 0);
  W.AddReloc(cskText, 0, W.ExternSymbol('x'), crkPC32, 0);
  Raised := False;
  try
    Buf := W.Finish();
  except
    on EMachOWriter do
      Raised := True;
  end;
  AssertTrue('x86-64 reloc kind rejected by the arm64 Mach-O writer', Raised);
end;

procedure TMachOWriterTests.TestInterfaceSeam_MachOViaIContainerWriter;
var
  W: IContainerWriter;
  Buf: string;
begin
  { The Bridge in action: the same seam the assembler drives TElfObjectWriter
    through produces a Mach-O object when the concrete writer differs. }
  W := TMachOObjectWriter.Create();
  W.AppendDWord(cskText, $D65F03C0);   { ret }
  W.DefineSymbol('_f', cskText, 0, 0, csbGlobal, cstFunc);
  Buf := W.Finish();
  AssertEquals($CF, StrAt(Buf, 0));
  AssertEquals($FA, StrAt(Buf, 1));
  AssertEquals($ED, StrAt(Buf, 2));
  AssertEquals($FE, StrAt(Buf, 3));
end;

{ ---- TMachOExecWriterTests ---- }

function TMachOExecWriterTests.RdU32At(const ABuf: string; AOff: Int): UInt32;
begin
  Result := StrAt(ABuf, AOff)
         or (StrAt(ABuf, AOff + 1) shl 8)
         or (StrAt(ABuf, AOff + 2) shl 16)
         or (StrAt(ABuf, AOff + 3) shl 24);
end;

function TMachOExecWriterTests.RdU64At(const ABuf: string; AOff: Int): Int64;
begin
  Result := (Int64(RdU32At(ABuf, AOff)) and $FFFFFFFF)
    or (Int64(RdU32At(ABuf, AOff + 4)) shl 32);
end;

function TMachOExecWriterTests.BuildExec: TMachOFile;
var
  W: TMachOExecWriter;
  T, D: string;
  I: Int;
  Buf: string;
begin
  { 8 instructions of nop + ret }
  T := '';
  for I := 0 to 6 do
    T := T + Chr($1F) + Chr($20) + Chr($03) + Chr($D5);   { nop }
  T := T + Chr($C0) + Chr($03) + Chr($5F) + Chr($D6);     { ret }
  D := '';
  for I := 0 to 15 do
    D := D + Chr(0);

  W := TMachOExecWriter.Create();
  try
    W.SetText(T);
    W.SetConst(Chr(1) + Chr(2) + Chr(3) + Chr(4));
    W.SetData(D);
    W.SetBssSize(64);
    W.SetEntryTextOffset(4);
    { __DATA starts at the first 16 KiB page after __TEXT; with this tiny
      payload that is exactly base + one page. }
    W.AddRebase($100000000 + $4000);
    W.AddBind($100000000 + $4000 + 8, '_environ');
    W.AddGlobal('_main', W.TextVmAddr() + 4);
    Buf := W.Finish();
  finally
    W.Free();
  end;
  Result := ParseMachO(Buf, 'probe_exec');
end;

procedure TMachOExecWriterTests.TestLinker_UnwindSectionBounds;
var
  Lk: TMachOLinker;
  Img: string;
  F: TMachOFile;
  SStart, SEnd, SMain: TMoSymbol;
  Data: TMoSection;
  Off: Int64;
begin
  Lk := TMachOLinker.Create();
  try
    Lk.AddObject(ParseMachO(AssembleArm64ToBytes(
      '.text' + LineEnding + '.globl _main' + LineEnding + '_main:' + LineEnding +
      'adrp x0, section$start$__DATA$__blaise_unw@PAGE' + LineEnding +
      'add x0, x0, section$start$__DATA$__blaise_unw@PAGEOFF' + LineEnding +
      'adrp x1, section$end$__DATA$__blaise_unw@PAGE' + LineEnding +
      'add x1, x1, section$end$__DATA$__blaise_unw@PAGEOFF' + LineEnding +
      'ret' + LineEnding +
      '.section __DATA,__blaise_unw' + LineEnding + '.p2align 3' + LineEnding +
      '.quad _main' + LineEnding + '.word 287454020' + LineEnding +
      '.word 7' + LineEnding), 'a.o'));
    Lk.AddObject(ParseMachO(AssembleArm64ToBytes(
      '.data' + LineEnding + '.quad 1' + LineEnding +
      '.section __DATA,__blaise_unw' + LineEnding + '.p2align 3' + LineEnding +
      '.quad 42' + LineEnding), 'b.o'));
    Img := Lk.Link('_main');
  finally
    Lk.Free();
  end;
  F := ParseMachO(Img, 'unw_exec');
  try
    SStart := F.FindSymbol('section$start$__DATA$__blaise_unw');
    SEnd := F.FindSymbol('section$end$__DATA$__blaise_unw');
    SMain := F.FindSymbol('_main');
    AssertTrue('bounds exported', (SStart <> nil) and (SEnd <> nil) and
      (SMain <> nil));
    AssertEquals('both blocks, contiguous', 24, SEnd.Value - SStart.Value);
    Data := F.FindSection('__DATA', '__data');
    AssertTrue('inside __data', (SStart.Value >= Data.Addr) and
      (SEnd.Value <= Data.Addr + Data.Size));
    Off := Data.Offset + (SStart.Value - Data.Addr);
    AssertEquals('anchor points at _main', SMain.Value, RdU64At(Img, Off));
    AssertEquals('first block body', 287454020, Int64(RdU32At(Img, Off + 8)));
    AssertEquals('second block', 42, RdU64At(Img, Off + 16));
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestLinker_Subtractor_OwnCopyOfAWeakRoutine;
const
  Dup = '.text' + LineEnding + '.globl _dup' + LineEnding +
    '.weak_definition _dup' + LineEnding + '_dup:' + LineEnding +
    'nop' + LineEnding + 'ret' + LineEnding;
var
  Lk: TMachOLinker;
  ObjB, F: TMachOFile;
  Img: string;
  SStart, STail: TMoSymbol;
  Data, Unw: TMoSection;
  Off: Int64;

  procedure AddReloc(AType, AAddress, ALength: Int; const ASym: string);
  var
    R: TMoReloc;
    I: Int;
  begin
    R := TMoReloc.Create();
    R.RType := AType;
    R.Address := AAddress;
    R.Length_ := ALength;
    R.IsExtern := True;
    R.SymbolNum := -1;
    for I := 0 to ObjB.Symbols.Count - 1 do
      if ObjB.Symbols.Get(I).Name = ASym then
        R.SymbolNum := I;
    AssertTrue('symbol ' + ASym, R.SymbolNum >= 0);
    Unw.Relocs.Add(R);
  end;

begin
  { The assembler here folds a difference, so the relocations are added to the
    parsed object by hand. }
  ObjB := ParseMachO(AssembleArm64ToBytes(Dup +
    '.globl _tail' + LineEnding + '_tail:' + LineEnding + 'ret' + LineEnding +
    '.section __DATA,__blaise_unw' + LineEnding + '.p2align 3' + LineEnding +
    '.quad 0' + LineEnding + '.quad 0' + LineEnding + '.word 4' + LineEnding +
    '.word 77' + LineEnding), 'b.o');
  Unw := ObjB.FindSection('__DATA', '__blaise_unw');
  AssertTrue('unwind section', Unw <> nil);
  AddReloc(ARM64_RELOC_SUBTRACTOR, 16, 2, '_dup');
  AddReloc(ARM64_RELOC_UNSIGNED, 16, 2, '_tail');
  AddReloc(ARM64_RELOC_SUBTRACTOR, 8, 3, '_tail');
  AddReloc(ARM64_RELOC_UNSIGNED, 8, 3, '_dup');
  AddReloc(ARM64_RELOC_UNSIGNED, 0, 3, '_dup');
  Lk := TMachOLinker.Create();
  try
    Lk.AddObject(ParseMachO(AssembleArm64ToBytes(Dup +
      '.globl _main' + LineEnding + '_main:' + LineEnding + 'bl _dup' +
      LineEnding + 'ret' + LineEnding), 'a.o'));
    Lk.AddObject(ObjB);
    Img := Lk.Link('_main');
  finally
    Lk.Free();
  end;
  F := ParseMachO(Img, 'sub_exec');
  try
    SStart := F.FindSymbol('section$start$__DATA$__blaise_unw');
    STail := F.FindSymbol('_tail');
    AssertTrue('symbols', (SStart <> nil) and (STail <> nil));
    Data := F.FindSection('__DATA', '__data');
    Off := Data.Offset + (SStart.Value - Data.Addr);
    AssertEquals('the anchor is this object''s copy', STail.Value - 8,
      RdU64At(Img, Off));
    AssertEquals('8-byte difference', -8, RdU64At(Img, Off + 8));
    AssertEquals('4-byte difference, plus the 4 stored there', 12,
      Int64(RdU32At(Img, Off + 16)));
    AssertEquals('the next field is untouched', 77,
      Int64(RdU32At(Img, Off + 20)));
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestLinker_GotLoad_ImportSlotAndLocalRelaxed;
var
  Lk: TMachOLinker;
  Img: string;
  F: TMachOFile;
  SMain, SHelper: TMoSymbol;
  Text, Data: TMoSection;
  Off: Int64;
  Adrp, Ldr, Add: Int64;
  Page, Slot: Int64;
begin
  Lk := TMachOLinker.Create();
  try
    Lk.AddObject(ParseMachO(AssembleArm64ToBytes(
      '.text' + LineEnding + '.globl _main' + LineEnding + '_main:' + LineEnding +
      'adrp x0, _strlen@GOTPAGE' + LineEnding +
      'ldr x0, [x0, _strlen@GOTPAGEOFF]' + LineEnding +
      'adrp x1, _helper@GOTPAGE' + LineEnding +
      'ldr x1, [x1, _helper@GOTPAGEOFF]' + LineEnding +
      'ret' + LineEnding +
      '.globl _helper' + LineEnding + '_helper:' + LineEnding +
      'ret' + LineEnding), 'a.o'));
    Img := Lk.Link('_main');
  finally
    Lk.Free();
  end;
  F := ParseMachO(Img, 'got_exec');
  try
    SMain := F.FindSymbol('_main');
    SHelper := F.FindSymbol('_helper');
    AssertTrue('symbols', (SMain <> nil) and (SHelper <> nil));
    Text := F.FindSection('__TEXT', '__text');
    Data := F.FindSection('__DATA', '__data');
    AssertTrue('sections', (Text <> nil) and (Data <> nil));
    Off := Text.Offset + (SMain.Value - Text.Addr);
    { the import: adrp + ldr address a slot inside __data }
    Adrp := RdU32At(Img, Off);
    Ldr := RdU32At(Img, Off + 4);
    AssertEquals('still a 64-bit LDR', $F9400000, Ldr and $FFC00000);
    Page := (SMain.Value and (not Int64($FFF))) +
      (((((Adrp shr 5) and $7FFFF) shl 2) or ((Adrp shr 29) and 3)) shl 12);
    Slot := Page + ((Ldr shr 10) and $FFF) * 8;
    AssertTrue('the slot lies in __data',
      (Slot >= Data.Addr) and (Slot + 8 <= Data.Addr + Data.Size));
    AssertTrue('the slot is bound to _strlen',
      Pos('_strlen', Img) >= 0);
    { the local symbol: the LDR became an ADD of _helper's page offset }
    Add := RdU32At(Img, Off + 12);
    AssertEquals('relaxed to ADD x1, x1', $91000021, Add and $FFC003FF);
    AssertEquals('of _helper''s page offset', SHelper.Value and $FFF,
      (Add shr 10) and $FFF);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestReader_HighBitFieldsReadUnsigned;
var
  F: TMachOFile;
  LC: TMoLoadCmd;
  Sec: TMoSection;
begin
  F := BuildExec();
  try
    LC := F.FindLoadCmd($80000022);
    AssertTrue('LC_DYLD_INFO_ONLY found by its unsigned value', LC <> nil);
    AssertEquals(2147483682, LC.Cmd);
    LC := F.FindLoadCmd($80000028);
    AssertTrue('LC_MAIN found by its unsigned value', LC <> nil);
    Sec := F.FindSection('__TEXT', '__text');
    AssertTrue('__text present', Sec <> nil);
    AssertTrue('S_ATTR_PURE_INSTRUCTIONS read unsigned',
      Sec.Flags >= $80000000);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestExecHeader_TypeAndPieFlags;
var
  F: TMachOFile;
begin
  F := BuildExec();
  try
    AssertEquals(MH_EXECUTE, F.FileType);
    AssertEquals(CPU_TYPE_ARM64, F.CpuType);
    AssertTrue('MH_PIE set', (F.Flags and MH_PIE) <> 0);
    AssertTrue('MH_DYLDLINK set', (F.Flags and MH_DYLDLINK) <> 0);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestPageZero_FourGiBUnmapped;
var
  F: TMachOFile;
  S: TMoSegment;
begin
  F := BuildExec();
  try
    S := F.FindSegment('__PAGEZERO');
    AssertTrue(S <> nil);
    AssertEquals(0, Int32(S.VmAddr));
    AssertTrue('vmsize is 4 GiB', S.VmSize = $100000000);
    AssertEquals(0, Int32(S.FileSize));
    AssertEquals('no access', 0, S.InitProt);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestTextSegment_BaseAndPageAlignment;
var
  F: TMachOFile;
  S: TMoSegment;
  T: TMoSection;
begin
  F := BuildExec();
  try
    S := F.FindSegment('__TEXT');
    AssertTrue(S <> nil);
    AssertTrue('__TEXT at the 4 GiB base', S.VmAddr = $100000000);
    AssertEquals('maps from file offset 0', 0, Int32(S.FileOff));
    AssertEquals('16 KiB-aligned filesize', 0,
      Int32(S.FileSize mod $4000));
    AssertEquals('r-x', 5, S.InitProt);
    T := F.FindSection('__TEXT', '__text');
    AssertTrue(T <> nil);
    AssertTrue('vmaddr = base + fileoff',
      T.Addr = $100000000 + T.Offset);
    AssertEquals('ret rides at the right file spot',
      $D6, StrAt(F.Raw, T.Offset + Int32(T.Size) - 1));
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestDataSegment_BssZerofillTail;
var
  F: TMachOFile;
  S: TMoSegment;
  B: TMoSection;
begin
  F := BuildExec();
  try
    S := F.FindSegment('__DATA');
    AssertTrue(S <> nil);
    AssertEquals('16 KiB-aligned vmaddr', 0, Int32(S.VmAddr mod $4000));
    AssertEquals('rw-', 3, S.InitProt);
    B := F.FindSection('__DATA', '__bss');
    AssertTrue(B <> nil);
    AssertEquals('zerofill', S_ZEROFILL, B.Flags and $FF);
    AssertEquals(64, Int32(B.Size));
    AssertEquals('no file bytes', 0, B.Offset);
    AssertTrue('bss follows data in vm',
      B.Addr = F.FindSection('__DATA', '__data').Addr + 16);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestLinkEdit_CoversDyldInfoAndSymtab;
var
  F: TMachOFile;
  S: TMoSegment;
  LC: TMoLoadCmd;
  RebOff, RebSize, BindOff, BindSize: Int;
begin
  F := BuildExec();
  try
    S := F.FindSegment('__LINKEDIT');
    AssertTrue(S <> nil);
    LC := F.FindLoadCmd(LC_DYLD_INFO_ONLY);
    AssertTrue('LC_DYLD_INFO_ONLY present', LC <> nil);
    RebOff := RdU32At(F.Raw, LC.Offset + 8);
    RebSize := RdU32At(F.Raw, LC.Offset + 12);
    BindOff := RdU32At(F.Raw, LC.Offset + 16);
    BindSize := RdU32At(F.Raw, LC.Offset + 20);
    AssertTrue('rebase stream present', RebSize > 0);
    AssertTrue('bind stream present', BindSize > 0);
    AssertTrue('rebase inside __LINKEDIT',
      (RebOff >= S.FileOff) and (RebOff + RebSize <= S.FileOff + S.FileSize));
    AssertTrue('bind inside __LINKEDIT',
      (BindOff >= S.FileOff) and (BindOff + BindSize <= S.FileOff + S.FileSize));
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestEntry_LCMainNotUnixthread;
var
  F: TMachOFile;
  LC: TMoLoadCmd;
  EntryOff: Int64;
  T: TMoSection;
begin
  F := BuildExec();
  try
    AssertTrue('LC_UNIXTHREAD absent', F.FindLoadCmd(LC_UNIXTHREAD) = nil);
    LC := F.FindLoadCmd(LC_MAIN);
    AssertTrue('LC_MAIN present', LC <> nil);
    EntryOff := RdU64At(F.Raw, LC.Offset + 8);
    T := F.FindSection('__TEXT', '__text');
    AssertTrue('entryoff = __text fileoff + 4',
      EntryOff = T.Offset + 4);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestDylinkerAndLibSystem;
var
  F: TMachOFile;
  LC: TMoLoadCmd;
begin
  F := BuildExec();
  try
    LC := F.FindLoadCmd(LC_LOAD_DYLINKER);
    AssertTrue(LC <> nil);
    AssertTrue('dyld path',
      Pos('/usr/lib/dyld', Copy(F.Raw, LC.Offset, LC.CmdSize)) >= 0);
    LC := F.FindLoadCmd(LC_LOAD_DYLIB);
    AssertTrue(LC <> nil);
    AssertTrue('libSystem path',
      Pos('/usr/lib/libSystem.B.dylib', Copy(F.Raw, LC.Offset, LC.CmdSize)) >= 0);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestBuildVersion_PlatformMacOS;
var
  F: TMachOFile;
  LC: TMoLoadCmd;
begin
  F := BuildExec();
  try
    LC := F.FindLoadCmd(LC_BUILD_VERSION);
    AssertTrue(LC <> nil);
    AssertEquals(PLATFORM_MACOS, RdU32At(F.Raw, LC.Offset + 8));
    AssertEquals('minos 11.0', $000B0000, RdU32At(F.Raw, LC.Offset + 12));
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestRebaseStream_OpcodesDecode;
var
  F: TMachOFile;
  LC: TMoLoadCmd;
  RebOff: Int;
begin
  F := BuildExec();
  try
    LC := F.FindLoadCmd(LC_DYLD_INFO_ONLY);
    RebOff := RdU32At(F.Raw, LC.Offset + 8);
    { SET_TYPE_IMM|POINTER, SET_SEGMENT_AND_OFFSET_ULEB|2, uleb(0),
      DO_REBASE_IMM_TIMES|1, DONE }
    AssertEquals($11, StrAt(F.Raw, RebOff));
    AssertEquals($22, StrAt(F.Raw, RebOff + 1));
    AssertEquals(0, StrAt(F.Raw, RebOff + 2));
    AssertEquals($51, StrAt(F.Raw, RebOff + 3));
    AssertEquals(0, StrAt(F.Raw, RebOff + 4));
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestBindStream_NamesLibSystemSymbol;
var
  F: TMachOFile;
  LC: TMoLoadCmd;
  BindOff, BindSize: Int;
begin
  F := BuildExec();
  try
    LC := F.FindLoadCmd(LC_DYLD_INFO_ONLY);
    BindOff := RdU32At(F.Raw, LC.Offset + 16);
    BindSize := RdU32At(F.Raw, LC.Offset + 20);
    AssertEquals('dylib ordinal 1 first', $11, StrAt(F.Raw, BindOff));
    AssertEquals('bind type pointer', $51, StrAt(F.Raw, BindOff + 1));
    AssertTrue('bound symbol name embedded',
      Pos('_environ', Copy(F.Raw, BindOff, BindSize)) >= 0);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestGlobals_InSymtab;
var
  F: TMachOFile;
  S: TMoSymbol;
  T: TMoSection;
begin
  F := BuildExec();
  try
    S := F.FindSymbol('_main');
    AssertTrue(S <> nil);
    AssertTrue('external', S.IsExt());
    T := F.FindSection('__TEXT', '__text');
    AssertTrue('addr = __text vmaddr + 4', S.Value = T.Addr + 4);
    AssertEquals('n_sect = __text ordinal', 1, S.Sect);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestExtraDylib_LoadCommandAndBindOrdinals;
var
  W: TMachOExecWriter;
  F: TMachOFile;
  LC: TMoLoadCmd;
  Buf, Bind: string;
  Base: Int64;
  I, NDylibs, BindOff, BindSize, PZ, PC: Int;
begin
  W := TMachOExecWriter.Create();
  try
    W.SetText(Chr($C0) + Chr($03) + Chr($5F) + Chr($D6));
    Buf := '';
    for I := 0 to 31 do
      Buf := Buf + Chr(0);
    W.SetData(Buf);
    W.SetEntryTextOffset(0);
    AssertEquals('ordinal of the first extra dylib', 2,
      W.AddDylib('/usr/lib/libz.1.dylib'));
    Base := $100000000 + $4000;
    W.AddBind(Base, '_environ');
    W.AddBind(Base + 8, '_crc32', 2);
    W.AddBind(Base + 16, '_zlibVersion', 2);
    W.AddBind(Base + 24, '_anything', BIND_SPECIAL_DYLIB_FLAT_LOOKUP);
    AssertEquals('load commands grew by the dylib command',
      1176 + 48, W.ExecSizeOfCmds());
    W.AddGlobal('_main', W.TextVmAddr());
    Buf := W.Finish();
  finally
    W.Free();
  end;
  F := ParseMachO(Buf, 'probe_dylib');
  try
    NDylibs := 0;
    for I := 0 to F.LoadCmds.Count - 1 do
    begin
      LC := F.LoadCmds.Get(I);
      if LC.Cmd = LC_LOAD_DYLIB then
      begin
        NDylibs := NDylibs + 1;
        if NDylibs = 2 then
          AssertTrue('second dylib is libz',
            Pos('/usr/lib/libz.1.dylib', Copy(F.Raw, LC.Offset, LC.CmdSize)) >= 0);
      end;
    end;
    AssertEquals('libSystem + libz', 2, NDylibs);
    LC := F.FindLoadCmd(LC_DYLD_INFO_ONLY);
    BindOff := RdU32At(F.Raw, LC.Offset + 16);
    BindSize := RdU32At(F.Raw, LC.Offset + 20);
    Bind := Copy(F.Raw, BindOff, BindSize);
    PC := Pos('_crc32', Bind);
    PZ := Pos('_zlibVersion', Bind);
    AssertTrue('libSystem ordinal before _environ',
      Pos(Chr($11), Copy(Bind, 0, Pos('_environ', Bind))) >= 0);
    AssertTrue('ordinal 2 set before _crc32',
      Pos(Chr($12), Copy(Bind, Pos('_environ', Bind), PC - Pos('_environ', Bind))) >= 0);
    AssertTrue('ordinal not re-set between two libz binds',
      Pos(Chr($12), Copy(Bind, PC, PZ - PC)) < 0);
    AssertTrue('flat lookup before _anything (SET_DYLIB_SPECIAL_IMM -2)',
      Pos(Chr($3E), Copy(Bind, PZ, Pos('_anything', Bind) - PZ)) >= 0);
  finally
    F.Free();
  end;
end;

procedure TMachOExecWriterTests.TestExtraDylib_AfterLayoutRefused;
var
  W: TMachOExecWriter;
  Raised: Boolean;
begin
  W := TMachOExecWriter.Create();
  try
    W.TextVmAddr();
    Raised := False;
    try
      W.AddDylib('/usr/lib/libz.1.dylib');
    except
      on E: EMachOWriter do Raised := True;
    end;
    AssertTrue('refused', Raised);
  finally
    W.Free();
  end;
end;

procedure TMachOExecWriterTests.TestOpdf_OwnReadOnlySegment;
var
  W: TMachOExecWriter;
  F: TMachOFile;
  S, D, LE: TMoSegment;
  O: TMoSection;
  Payload, Buf: string;
  I: Int;
begin
  F := BuildExec();
  try
    AssertTrue('no OPDF, no __OPDF segment', F.FindSegment('__OPDF') = nil);
  finally
    F.Free();
  end;
  Payload := 'OPDF';
  for I := 0 to 99 do
    Payload := Payload + Chr(I);
  W := TMachOExecWriter.Create();
  try
    W.SetText(Chr($C0) + Chr($03) + Chr($5F) + Chr($D6));   { ret }
    W.SetData(Chr(0) + Chr(0) + Chr(0) + Chr(0) + Chr(0) + Chr(0) + Chr(0) + Chr(0));
    W.SetBssSize(64);
    W.SetOpdf(Payload);
    AssertTrue('layout places it', W.ComputeLayout().OpdfVm <> 0);
    Buf := W.Finish();
  finally
    W.Free();
  end;
  F := ParseMachO(Buf, 'probe_opdf');
  try
    S := F.FindSegment('__OPDF');
    D := F.FindSegment('__DATA');
    LE := F.FindSegment('__LINKEDIT');
    AssertTrue('__OPDF segment', S <> nil);
    AssertEquals('r--', 1, S.InitProt);
    AssertEquals('r-- max', 1, S.MaxProt);
    AssertTrue('after __DATA (vm)', S.VmAddr >= D.VmAddr + D.VmSize);
    AssertTrue('before __LINKEDIT (vm)', S.VmAddr + S.VmSize <= LE.VmAddr);
    AssertTrue('before __LINKEDIT (file)', S.FileOff + S.FileSize <= LE.FileOff);
    O := F.FindSection('__OPDF', '__opdf');
    AssertTrue('__opdf section', O <> nil);
    AssertEquals(Length(Payload), Int32(O.Size));
    AssertTrue('vmaddr = segment start', O.Addr = S.VmAddr);
    AssertEquals('payload bytes in the file', Payload,
      Copy(F.Raw, O.Offset, Length(Payload)));
  finally
    F.Free();
  end;
end;

{ ---- TMachODylibTests ---- }

procedure TMachODylibTests.TestTbdStub_InstallNameAndSymbols;
const
  Stub = '--- !tapi-tbd' + #10 +
    'tbd-version:     4' + #10 +
    'targets:         [ x86_64-macos, arm64-macos ]' + #10 +
    'install-name:    ''/usr/lib/libz.1.dylib''' + #10 +
    'exports:' + #10 +
    '  - targets:         [ x86_64-macos, arm64-macos ]' + #10 +
    '    symbols:         [ _adler32, _crc32,' + #10 +
    '                       _zlibVersion ]' + #10 +
    '    weak-symbols:    [ _zWeak ]' + #10 +
    '...' + #10;
var
  D: TMachODylib;
begin
  D := TMachODylib.Create();
  try
    ReadTbdStub(Stub, D);
    AssertEquals('/usr/lib/libz.1.dylib', D.InstallName);
    AssertTrue('exports known', D.ExportsKnown);
    AssertTrue('_crc32', D.ExportSet.Contains('_crc32'));
    AssertTrue('_zlibVersion (continued line)', D.ExportSet.Contains('_zlibVersion'));
    AssertTrue('weak symbol', D.ExportSet.Contains('_zWeak'));
    AssertTrue('not a target name', not D.ExportSet.Contains('arm64-macos'));
  finally
    D.Free();
  end;
end;

procedure TMachODylibTests.TestTbdStub_ReexportsMarkExportsUnknown;
var
  D: TMachODylib;
begin
  D := TMachODylib.Create();
  try
    ReadTbdStub('install-name: ''/usr/lib/libSystem.B.dylib''' + #10 +
      'reexported-libraries:' + #10 + '  - libraries: [ /usr/lib/system/libc.dylib ]' + #10, D);
    AssertEquals('/usr/lib/libSystem.B.dylib', D.InstallName);
    AssertTrue('exports not all read', not D.ExportsKnown);
  finally
    D.Free();
  end;
end;

{ libSystem.B.tbd lists its re-exported children AND carries a document for
  each of them in the same file: the export set is then complete. }
procedure TMachODylibTests.TestTbdStub_InlinedReexportsKeepExportsKnown;
const
  Stub = '--- !tapi-tbd' + #10 +
    'install-name:    ''/usr/lib/libSystem.B.dylib''' + #10 +
    'reexported-libraries:' + #10 +
    '  - targets:         [ arm64e-macos ]' + #10 +
    '    libraries:       [ ''/usr/lib/system/libsystem_kernel.dylib'', ' + #10 +
    '                       ''/usr/lib/system/libsystem_c.dylib'' ]' + #10 +
    'exports:' + #10 +
    '  - targets:         [ arm64e-macos ]' + #10 +
    '    symbols:         [ _mach_init_routine ]' + #10 +
    '--- !tapi-tbd' + #10 +
    'install-name:    ''/usr/lib/system/libsystem_kernel.dylib''' + #10 +
    'exports:' + #10 +
    '  - targets:         [ arm64e-macos ]' + #10 +
    '    symbols:         [ _kevent, _kqueue ]' + #10 +
    '--- !tapi-tbd' + #10 +
    'install-name:    ''/usr/lib/system/libsystem_c.dylib''' + #10 +
    'exports:' + #10 +
    '  - targets:         [ arm64e-macos ]' + #10 +
    '    symbols:         [ _strlen ]' + #10 +
    '...' + #10;
var
  D: TMachODylib;
begin
  D := TMachODylib.Create();
  try
    ReadTbdStub(Stub, D);
    AssertEquals('/usr/lib/libSystem.B.dylib', D.InstallName);
    AssertTrue('every re-export is inlined: exports known', D.ExportsKnown);
    AssertTrue('own symbol', D.ExportSet.Contains('_mach_init_routine'));
    AssertTrue('child symbol', D.ExportSet.Contains('_kevent'));
    AssertTrue('other child symbol', D.ExportSet.Contains('_strlen'));
    AssertTrue('a library path is not a symbol',
      not D.ExportSet.Contains('/usr/lib/system/libsystem_c.dylib'));
  finally
    D.Free();
  end;
end;

procedure TMachODylibTests.TestLibSystemExports_FromSdk;
const
  Sdk = '/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/lib';
var
  Dirs: TStringList;
  D: TMachODylib;
begin
  if not FileExists(Sdk + '/libSystem.tbd') then
  begin
    Ignore('no macOS SDK text stubs');
    Exit;
  end;
  Dirs := TStringList.Create();
  try
    Dirs.Add(Sdk);
    D := LoadLibSystemExports(Dirs);
    AssertNotNull('libSystem stub found', D);
    try
      AssertTrue('complete export set', D.ExportsKnown);
      { real libSystem functions the old hard-coded list did not name }
      AssertTrue('_kevent', D.ExportSet.Contains('_kevent'));
      AssertTrue('_kqueue', D.ExportSet.Contains('_kqueue'));
      AssertTrue('_socketpair', D.ExportSet.Contains('_socketpair'));
      { what the RTL imports }
      AssertTrue('___error', D.ExportSet.Contains('___error'));
      AssertTrue('__tlv_bootstrap', D.ExportSet.Contains('__tlv_bootstrap'));
      AssertTrue('_write', D.ExportSet.Contains('_write'));
      AssertTrue('not a symbol', not D.ExportSet.Contains('_blaise_no_such_fn'));
    finally
      D.Free();
    end;
  finally
    Dirs.Free();
  end;
end;

function DylibWith(const AInstall: string; const ASyms: array of string;
  AKnown: Boolean): TMachODylib;
var
  I: Int;
begin
  Result := TMachODylib.Create();
  Result.InstallName := AInstall;
  Result.ExportsKnown := AKnown;
  for I := 0 to High(ASyms) do
    Result.ExportSet.Include(ASyms[I]);
end;

procedure TMachODylibTests.TestBindOrdinal_KnownLibSystem;
var
  Libs: TList<TMachODylib>;
  Sys: TMachODylib;
  Unverified: Boolean;
begin
  Libs := TList<TMachODylib>.Create();
  Sys := DylibWith('/usr/lib/libSystem.B.dylib', ['_kevent', '_write'], True);
  try
    Libs.Add(DylibWith('/usr/lib/libz.1.dylib', ['_crc32'], True));
    AssertEquals('bound library', 2,
      ChooseBindOrdinal('_crc32', Libs, Sys, False, Unverified));
    AssertEquals('libSystem', 1,
      ChooseBindOrdinal('_kevent', Libs, Sys, False, Unverified));
    AssertTrue('checked against the real exports', not Unverified);
    AssertEquals('exported by nobody', MACHO_BIND_UNDEFINED,
      ChooseBindOrdinal('_blaise_no_such_fn', Libs, Sys, False, Unverified));
    AssertEquals('a re-exporting library: flat lookup instead',
      BIND_SPECIAL_DYLIB_FLAT_LOOKUP,
      ChooseBindOrdinal('_blaise_no_such_fn', Libs, Sys, True, Unverified));
  finally
    Libs.Get(0).Free();
    Libs.Free();
    Sys.Free();
  end;
end;

procedure TMachODylibTests.TestBindOrdinal_NoLibSystemStub;
var
  Libs: TList<TMachODylib>;
  Unverified: Boolean;
begin
  { No SDK (a cross-compile from Linux): nothing can be checked, so an
    unmatched name is bound to libSystem and flagged as unverified. }
  Libs := TList<TMachODylib>.Create();
  try
    AssertEquals('assumed libSystem', 1,
      ChooseBindOrdinal('_kevent', Libs, nil, False, Unverified));
    AssertTrue('unverified', Unverified);
    AssertEquals('flat lookup still wins', BIND_SPECIAL_DYLIB_FLAT_LOOKUP,
      ChooseBindOrdinal('_kevent', Libs, nil, True, Unverified));
  finally
    Libs.Free();
  end;
end;

{ A trie node: <terminal size uleb> [terminal info] <child count> then per
  child <edge NUL> <child offset uleb>. }
function TrieOf(): string;
begin
  { node  0 (bytes 0..4):   not terminal, 1 child '_' -> 5
    node  5 (bytes 5..12):  not terminal, 2 children 'a' -> 13, 'b' -> 17
    node 13 (bytes 13..16): terminal (2 info bytes), 0 children
    node 17 (bytes 17..23): terminal (2 info bytes), 1 child 'c' -> 24
    node 24 (bytes 24..27): terminal (2 info bytes), 0 children }
  Result := Chr(0) + Chr(1) + '_' + Chr(0) + Chr(5) +
    Chr(0) + Chr(2) + 'a' + Chr(0) + Chr(13) + 'b' + Chr(0) + Chr(17) +
    Chr(2) + Chr(0) + Chr(0) + Chr(0) +
    Chr(2) + Chr(0) + Chr(0) + Chr(1) + 'c' + Chr(0) + Chr(24) +
    Chr(2) + Chr(0) + Chr(0) + Chr(0);
end;

procedure TMachODylibTests.TestExportTrie_EveryTerminalNamed;
var
  S: TSet<string>;
  T: string;
begin
  T := TrieOf();
  AssertEquals('trie size', 28, Length(T));
  S := TSet<string>.Create();
  try
    ReadExportTrie('xx' + T, 2, Length(T), S);
    AssertEquals('three symbols', 3, S.Count);
    AssertTrue('_a', S.Contains('_a'));
    AssertTrue('_b', S.Contains('_b'));
    AssertTrue('_bc', S.Contains('_bc'));
    AssertTrue('the bare prefix is not a symbol', not S.Contains('_'));
  finally
    S.Free();
  end;
end;

function Le32(V: Int): string;
begin
  Result := Chr(V and $FF) + Chr((V shr 8) and $FF) + Chr((V shr 16) and $FF) +
    Chr((V shr 24) and $FF);
end;

function Be32Of(V: Int): string;
begin
  Result := Chr((V shr 24) and $FF) + Chr((V shr 16) and $FF) +
    Chr((V shr 8) and $FF) + Chr(V and $FF);
end;

procedure TMachODylibTests.TestDylibImage_FatArm64SliceIdAndTrie;
var
  Thin, Name, Trie, Fat: string;
  IdCmd, TrieCmd: string;
  D: TMachODylib;
  TrieOff: Int;
begin
  Name := '/opt/x/libdemo.1.dylib' + Chr(0);
  while (Length(Name) mod 8) <> 0 do Name := Name + Chr(0);
  IdCmd := Le32($0D) + Le32(24 + Length(Name)) + Le32(24) + Le32(0) +
    Le32($10000) + Le32($10000) + Name;
  Trie := TrieOf();
  TrieOff := 32 + Length(IdCmd) + 16;
  TrieCmd := Le32($80000033) + Le32(16) + Le32(TrieOff) + Le32(Length(Trie));
  Thin := Le32($FEEDFACF) + Le32($0100000C) + Le32(0) + Le32(6) +
    Le32(2) + Le32(Length(IdCmd) + Length(TrieCmd)) + Le32(0) + Le32(0) +
    IdCmd + TrieCmd + Trie;
  { a fat wrapper: an x86_64 entry first (must be skipped), then arm64 }
  Fat := Be32Of($CAFEBABE) + Be32Of(2) +
    Be32Of($01000007) + Be32Of(3) + Be32Of(64) + Be32Of(4) + Be32Of(0) +
    Be32Of($0100000C) + Be32Of(0) + Be32Of(64) + Be32Of(Length(Thin)) + Be32Of(0);
  while Length(Fat) < 64 do Fat := Fat + Chr(0);
  Fat := Fat + Thin;
  D := TMachODylib.Create();
  try
    ReadDylibImage(Fat, D);
    AssertEquals('/opt/x/libdemo.1.dylib', D.InstallName);
    AssertTrue('_bc from the trie', D.ExportSet.Contains('_bc'));
    AssertTrue('exports known', D.ExportsKnown);
  finally
    D.Free();
  end;
end;

procedure TMachODylibTests.TestLibSystemLinkNames;
begin
  AssertTrue('c', IsLibSystemLib('c'));
  AssertTrue('pthread', IsLibSystemLib('pthread'));
  AssertTrue('m', IsLibSystemLib('M'));
  AssertTrue('z is its own library', not IsLibSystemLib('z'));
  AssertTrue('ssl is its own library', not IsLibSystemLib('ssl'));
end;

procedure TMachODylibTests.TestResolve_SdkLibz;
const
  Sdk = '/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/lib';
var
  Dirs: TStringList;
  D: TMachODylib;
begin
  if not FileExists(Sdk + '/libz.tbd') then
  begin
    Ignore('no macOS SDK text stubs');
    Exit;
  end;
  Dirs := TStringList.Create();
  try
    Dirs.Add(Sdk);
    D := ResolveMachODylib('z', Dirs);
    try
      AssertEquals('/usr/lib/libz.1.dylib', D.InstallName);
      AssertTrue('exports _crc32', D.ExportSet.Contains('_crc32'));
    finally
      D.Free();
    end;
  finally
    Dirs.Free();
  end;
end;

procedure TMachODylibTests.TestResolve_MissingLibraryNamesTheSearch;
var
  Dirs: TStringList;
  Msg: string;
begin
  Dirs := TStringList.Create();
  try
    Dirs.Add('/nonexistent-blaise-dir');
    Msg := '';
    try
      ResolveMachODylib('nosuchlib', Dirs).Free();
    except
      on E: EMachODylib do Msg := E.Message;
    end;
    AssertTrue('names the library: ' + Msg, Pos('''nosuchlib''', Msg) >= 0);
    AssertTrue('names the search path: ' + Msg,
      Pos('/nonexistent-blaise-dir', Msg) >= 0);
    AssertTrue('suggests --lib-path: ' + Msg, Pos('--lib-path', Msg) >= 0);
  finally
    Dirs.Free();
  end;
end;

{ ---- TSha256Tests ---- }

procedure TSha256Tests.TestFipsVectors;
begin
  AssertEquals('ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad',
    Sha256Hex('abc'));
  AssertEquals('e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    Sha256Hex(''));
  AssertEquals('248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1',
    Sha256Hex('abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq'));
end;

procedure TSha256Tests.TestExecSignature_PageHashesRecompute;
var
  W: TMachOExecWriter;
  Img, Page, Slot: string;
  SigOff, CdOff, HashOff, CodeLimit: Int;
  NSlots, I, PageLen: Int;

  function BeU32(AOff: Int): UInt32;
  begin
    Result := (StrAt(Img, AOff) shl 24) or (StrAt(Img, AOff + 1) shl 16)
      or (StrAt(Img, AOff + 2) shl 8) or StrAt(Img, AOff + 3);
  end;

  function LeU32(AOff: Int): UInt32;
  begin
    Result := StrAt(Img, AOff) or (StrAt(Img, AOff + 1) shl 8)
      or (StrAt(Img, AOff + 2) shl 16) or (StrAt(Img, AOff + 3) shl 24);
  end;

var
  Off, Cmd, CSz, N: Int;
begin
  { emit a minimal signed executable and re-verify every CodeDirectory
    page hash independently — the structural self-check that runs on
    Linux CI in place of `codesign --verify` }
  W := TMachOExecWriter.Create();
  try
    W.SetText(Chr($C0) + Chr($03) + Chr($5F) + Chr($D6));   { ret }
    W.SetIdentifier('probe');
    W.SetEntryTextOffset(0);
    Img := W.Finish();
  finally
    W.Free();
  end;
  { find LC_CODE_SIGNATURE (cmd $1D) }
  SigOff := 0;
  Off := 32;
  for N := 0 to LeU32(16) - 1 do
  begin
    Cmd := LeU32(Off);
    CSz := LeU32(Off + 4);
    if Cmd = $1D then    { LC_CODE_SIGNATURE }
      SigOff := LeU32(Off + 8);
    Off := Off + CSz;
  end;
  AssertTrue('LC_CODE_SIGNATURE present', SigOff > 0);
  { SuperBlob: magic, length, count=1, type=0, cd offset }
  AssertEquals($FADE0CC0, BeU32(SigOff));
  CdOff := SigOff + BeU32(SigOff + 16);
  AssertEquals($FADE0C02, BeU32(CdOff));
  HashOff := CdOff + BeU32(CdOff + 16);
  NSlots := BeU32(CdOff + 28);
  CodeLimit := BeU32(CdOff + 32);
  AssertEquals('codeLimit is the signature start', SigOff, CodeLimit);
  for I := 0 to NSlots - 1 do
  begin
    PageLen := 4096;
    if I * 4096 + PageLen > CodeLimit then
      PageLen := CodeLimit - I * 4096;
    Page := Copy(Img, I * 4096, PageLen);
    Slot := Copy(Img, HashOff + I * 32, 32);
    AssertEquals('page ' + IntToStr(I) + ' hash matches',
      Sha256(Page), Slot);
  end;
end;

initialization
  RegisterTest(TSha256Tests);
  RegisterTest(TMachOWriterTests);
  RegisterTest(TMachOExecWriterTests);
  RegisterTest(TMachODylibTests);

end.
