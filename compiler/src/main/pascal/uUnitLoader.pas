{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit uUnitLoader;

{ Resolves unit names to source files, parses them, and returns a
  dependency-ordered list (leaves first).  Cycle detection raises
  ECircularDependency; missing units raise EUnitNotFound.

  Built-in FPC RTL unit names (SysUtils, Classes, etc.) are silently
  skipped — their symbols are already registered by TSymbolTable.RegisterBuiltins.
  User-defined units in the search paths are loaded and parsed normally. }

interface

uses
  SysUtils, Classes, contnrs, Generics.Collections,
  uStrCompat,
  uLexer, uParser, uAST, uRtlNames,
  uUnitInterface, uUnitInterfaceIO, uIfaceObject, uCompilerId, uBuildInputs,
  blaise.codegen.target;

type
  EUnitNotFound       = class(Exception);
  ECircularDependency = class(Exception);

  TUnitLoader = class
  public
    constructor Create(const ASearchPaths: TStringList;
                       const ADefines: TStringList = nil);
    destructor Destroy; override;
    { Returns an owned TObjectList of TUnit in dependency order (leaves
      first).  The caller is responsible for freeing the list.

      Auto-discovery: while resolving each dep, the loader looks for
      a pre-built '<unitname>.o' alongside any '<unitname>.pas' on
      the search path.  If the .o is found and carries an embedded
      iface (.blaise.iface section), the dep is materialised as a
      TUnitInterface (added to PrebuiltIfaces with path noted in
      PrebuiltObjectPaths) and the source .pas is *not* parsed.
      Otherwise we fall back to the existing parse+analyse path. }
    function LoadAll(const AUnitNames: TStringList): TObjectList;
    { LoadAll for a unit compiled as the top level (--source unit.pas).  The
      root is already parsed, so it is never loaded from the search path: a
      dependency whose interface uses it back (legal when the root reaches
      that dependency through its implementation section, GH #264) sees it on
      the load stack, exactly as a back-edge into any other unit.  The root
      itself is not in the returned list. }
    function LoadAllForRoot(ARoot: TUnit): TObjectList;

    { Pre-built ifaces discovered during the most recent LoadAll —
      one TUnitInterface per dep that was satisfied via a .o on the
      search path.  Order matches PrebuiltObjectPaths.  Owned by the
      loader; freed in Destroy. }
    property PrebuiltIfaces:      TObjectList read FPrebuiltIfaces;
    { Filesystem paths to the .o files that backed the pre-built
      ifaces.  Caller links against these alongside the main
      program's object. }
    property PrebuiltObjectPaths: TStringList read FPrebuiltObjectPaths;
    { Object paths for impl-only dependencies that must be linked but were
      not semantically imported (and thus are absent from PrebuiltObjectPaths
      and the source-compiled unit set).  Caller links these too. }
    property LinkOnlyObjects:     TStringList read FLinkOnlyObjects;
    { Names of impl-only dependencies that HAVE an initialization section, in
      dependency order (deepest first).  These units are linked but never
      semantically imported, so nothing else registers them — without this the
      caller emits their object yet never calls <Unit>_init, and the unit's
      globals stay nil. }
    property LinkOnlyInitUnits:   TStringList read FLinkOnlyInitUnits;
    { Likewise the ones with something to do at the end of the program. }
    property LinkOnlyFiniUnits:   TStringList read FLinkOnlyFiniUnits;
    { The names (lower case) of all units, each after those it uses, in the
      order a build without any cached unit loads them.  It follows the uses
      clauses only, so it does not depend on which units came from the cache.
      Units start in this order.  Caller owns the list. }
    function UnitOrder(): TStringList;
    { Libraries the impl-only dependencies bind with external 'lib' (their
      .bif LinkLibs), one entry per (library, unit); LinkLibOwners names the
      unit, so the caller can tell user-bound libraries from RTL-owned ones,
      as it does for PrebuiltIfaces.  Without this a warm build that reaches libssl only
      through a cached unit's implementation section links with no libssl
      (BUG-20261128-link-only-dep-loses-link-libs). }
    property LinkOnlyLibs:        TStringList read FLinkOnlyLibs;
    { The BoundNames of the impl-only dependencies that are no RTL units. }
    property LinkOnlyBoundNames: TStringList read FLinkOnlyBoundNames;
    { The unit each LinkOnlyLibs entry came from; parallel to LinkOnlyLibs. }
    property LinkOnlyLibOwners:   TStringList read FLinkOnlyLibOwners;
    { The names of the generics the impl-only deps declare
      (TUnitInterface.GenericNames), and the unit of each; parallel lists. }
    property LinkOnlyGenerics: TStringList read FLinkOnlyGenerics;
    property LinkOnlyGenericUnits: TStringList read FLinkOnlyGenericUnits;
  private
    FSearchPaths:          TStringList;  { not owned }
    FDefines:              TStringList;  { not owned — conditional symbols for each unit's lexer }
    FLoading:              TStringList;  { units currently on the load stack (any edge) — guards re-entry / infinite recursion }
    FIfaceChain:           TStringList;  { units reached along an unbroken chain of interface-section uses — a back-edge into this set is a true circular dependency.  Implementation-section uses do NOT extend this chain (Pascal allows them to point back), so following one starts a fresh chain. }
    FLoadedNames:          TStringList;  { units already fully loaded }
    { Memo of unit-name -> source hash for this run.  SourceHashWithEmbeds
      LEXES the file, so it is far too costly to recompute per query: the
      generic-dependency check below asks for the same unit's hash once per
      dependent.  Every unit's hash is already computed once by ValidateIface
      on the cached path, so memoising makes that work shared rather than
      repeated — this is a net saving even before the new check is counted. }
    FHashMemo:             TStringList;  { Name=Hash, filled on demand }
    FObjHashMemo:          TStringList;  { Name=Hash of the SourceHash a
                                           unit's object on the path carries,
                                           for one with no source; filled on
                                           demand }
    FRootUses:             TStringList;  { what the program (or unit) being
                                           compiled uses, in order }
    FUses:                 TDictionary<string, TStringList>;  { unit -> what it
                                           uses, interface section first; keys
                                           and names in lower case }
    FSourceLoadedNames:    TStringList;  { units taken via the SOURCE-recompile
                                           path (stale cache or no cache).  A
                                           cached unit whose dependency is in
                                           this set must itself be recompiled —
                                           staleness propagates up the uses graph. }
    FResult:               TObjectList;  { the in-progress output list (not owned here) }
    FPrebuiltIfaces:       TObjectList;  { owned TUnitInterface }
    FPrebuiltObjectPaths:  TStringList;
    FLinkOnlyObjects:      TStringList;  { .o paths for impl-only deps that
                                           must be linked but NOT semantically
                                           imported (see CollectLinkOnlyObject) }
    FLinkOnlySeen:         TStringList;  { unit names already visited by the
                                           link-only collector — cycle guard }
    FLinkOnlyInitUnits:    TStringList;  { impl-only deps with an initialization
                                           section }
    FLinkOnlyFiniUnits:    TStringList;  { and with a finalization }
    FLinkOnlyLibs:         TStringList;  { (library, owning unit) pairs of }
    FLinkOnlyBoundNames: TStringList;
    FLinkOnlyLibOwners:    TStringList;  { the impl-only deps; parallel lists }
    FLinkOnlyGenerics: TStringList;  { (generic, owning unit) pairs of the }
    FLinkOnlyGenericUnits: TStringList;  { impl-only deps; parallel lists }
    { Sort FPrebuiltIfaces / FPrebuiltObjectPaths so a unit follows every unit
      it uses from EITHER section, so $main calls the inits in an order where
      a unit's dependencies are already initialised.  See the implementation
      for why this is a post-pass and not a change to the load recursion. }
    procedure OrderPrebuiltForInit;
    { Note what AName uses, however it was loaded, for UnitOrder. }
    procedure NoteUses(const AName: string; AUsed, AImplUsed: TStringList);
    function IsBuiltin(const AName: string): Boolean;
    { Find '<AName><AExt>' on the search paths, matching the file name
      case-INSENSITIVELY (Pascal identifiers are case-insensitive, so the
      spelling in a `uses` clause must not decide whether the file is found
      — GH #194).  An earlier search path wins over a later one; within a
      single directory an exact-case match wins over a differently-cased
      one.  Returns the path, or '' if no entry matches. }
    function LocateWithExt(const AName, AExt: string): string;
    { LocateWithExt from search path AIndex on.  AIndex becomes the index of
      the search path that holds the result. }
    function LocateFrom(const AName, AExt: string; var AIndex: Int): string;
    function Locate(const AName: string): string;
    { The interface of the first '<AName>.o' on the search paths that this
      build can use, and that object's path; nil and '' when there is none.
      An object that cannot be used does not hide a good one further on: an
      installed package's outdated object would hide the one an earlier build
      wrote to --unit-cache, and each build would compile the unit again.
      AReasons receives why each object before it was passed over. }
    function FindUsableIface(const AName: string; out AObjPath: string;
                             AReasons: TStringList): TUnitInterface;
    { FindUsableIface, reporting the reasons when no object can be used. }
    function UsableIface(const AName: string;
                         out AObjPath: string): TUnitInterface;
    { Read the embedded iface section out of an object file and
      reconstitute a TUnitInterface.  Returns nil on failure, with the reason
      added to AReasons. }
    function LoadIfaceFromObject(const APath: string;
                                 AReasons: TStringList): TUnitInterface;
    function LoadOne(const APath: string): TUnit;
    { True if any interface-use dependency of AIface was taken via the
      source-recompile path (is in FSourceLoadedNames). }
    function DependsOnSourceLoaded(AIface: TUnitInterface): Boolean;
    { True if an interface-use dependency of AIface is still on the load
      stack: a back-edge from a unit that reaches AIface through its
      implementation section (GH #264).  That unit is analysed from source
      AFTER every cached iface is imported, so AIface's references to its
      types cannot resolve at import time; AIface must be recompiled from
      source too, so it is analysed in the scheduled order instead. }
    function UsesUnitOnLoadStack(AIface: TUnitInterface): Boolean;
    { True if loading AName would take the source-recompile path rather than
      its cached object.  Answers a dependency's staleness WITHOUT loading it,
      for deciding whether a dependent may keep its own cache. }
    function WouldRecompileFromSource(const AName: string): Boolean;
    { Source hash of AName's .pas on the search path, memoised for this run.
      '' when the unit has no locatable source or cannot be read. }
    function SourceHashOf(const AName: string): string;
    { True when AIface recorded monomorphising a generic from a unit whose
      source has changed since.  See TUnitInterface.GenericDepHashes. }
    function GenericDepChanged(AIface: TUnitInterface): Boolean;
    { The SourceHash AName now has: its source's on the search path, else
      the one recorded in its object on the path; '' when neither is found. }
    function CurrentDepHash(const AName: string): string;
    { True when AIface was compiled against a prebuilt dependency whose
      object has been rebuilt since.  See TUnitInterface.PrebuiltDepHashes. }
    function PrebuiltDepChanged(AIface: TUnitInterface): Boolean;
    procedure LoadTransitive(const AName: string);
    { Collect the .o for an impl-only dependency (and its transitive
      dependencies) for linking, without parsing source or importing its
      iface.  Units already loaded normally are skipped — they are linked
      via FPrebuiltObjectPaths / the source-compiled worker objects. }
    procedure CollectLinkOnlyObject(const AName: string);
    procedure LoadLinkOnlyFromSource(const AName: string);
    { Decide whether to trust a freshly-loaded .bif.  Hash-compares
      against the source .pas if present on the search path; falls
      back to a CompilerId match when source is unavailable.  When the
      answer is no, the reason is added to AReasons. }
    function ValidateIface(AIface: TUnitInterface; const AName: string;
                           AReasons: TStringList): Boolean;
  end;

implementation

function TUnitLoader.IsBuiltin(const AName: string): Boolean;
begin
  Result :=
    SameText(AName, 'System')   or SameText(AName, 'Windows')   or
    SameText(AName, 'Unix')     or SameText(AName, 'BaseUnix')  or
    SameText(AName, 'CThreads') or SameText(AName, 'FGL')       or
    SameText(AName, 'Types');
end;

function TUnitLoader.LocateWithExt(const AName, AExt: string): string;
var
  Index: Int;
begin
  Index := 0;
  Result := LocateFrom(AName, AExt, Index);
end;

function TUnitLoader.LocateFrom(const AName, AExt: string;
                                var AIndex: Int): string;
var
  I:            Int;
  Base, Path:   string;
  Target, Ents: string;
  Ent:          string;
  NL, Start:    Int;
begin
  Result := '';
  if AName = '' then Exit;
  Target := LowerCase(AName + AExt);

  for I := AIndex to FSearchPaths.Count - 1 do
  begin
    AIndex := I;
    Base := IncludeTrailingPathDelimiter(FSearchPaths.Strings[I]);

    { Fast path: the two spellings that cover almost every real lookup — the
      all-lowercase Blaise convention and the name exactly as written.  These
      cost one stat each and skip reading the directory entirely. }
    Path := Base + LowerCase(AName) + AExt;
    if FileExists(Path) then Exit(Path);
    Path := Base + AName + AExt;
    if FileExists(Path) then Exit(Path);

    { Slow path: Pascal identifiers are case-insensitive, so a file whose name
      differs from the uses-clause spelling only in case is still the unit we
      want (GH #194) — e.g. `uses uTeSt2` must find UTest2.pas.  There are
      2^N such spellings, so guessing cannot work: read the directory and
      compare case-insensitively.  Only reached when the two cheap probes
      miss, which on a conventional tree is the not-found case. }
    Ents  := ListDir(ExcludeTrailingPathDelimiter(Base));
    Start := 0;
    while Start <= Length(Ents) - 1 do
    begin
      NL := StrPos(#10, StrCopyTail(Ents, Start));
      if NL < 0 then
      begin
        Ent   := StrCopyTail(Ents, Start);
        Start := Length(Ents)
      end
      else
      begin
        Ent   := StrCopyFrom(Ents, Start, NL);
        Start := Start + NL + 1
      end;
      if (Ent <> '') and (LowerCase(Ent) = Target) then
        Exit(Base + Ent)
    end
  end
end;

function TUnitLoader.Locate(const AName: string): string;
begin
  Result := LocateWithExt(AName, '.pas');
end;

{ The object-container kind a file's magic identifies: 0 = ELF, 1 = Mach-O
  64-bit, 2 = COFF x86-64, -1 = unknown or unreadable. }
function ObjectContainerKind(const APath: string): Int;
var
  S: string;
begin
  Result := -1;
  try
    S := ReadFile(APath);
  except
    Exit;
  end;
  RecordInput(APath, S);
  if Length(S) < 4 then Exit;
  if (StrAt(S, 0) = $7F) and (StrAt(S, 1) = $45) and (StrAt(S, 2) = $4C) and
     (StrAt(S, 3) = $46) then
    Result := 0
  else if (StrAt(S, 0) = $CF) and (StrAt(S, 1) = $FA) and
          (StrAt(S, 2) = $ED) and (StrAt(S, 3) = $FE) then
    Result := 1
  else if (StrAt(S, 0) = $64) and (StrAt(S, 1) = $86) then
    Result := 2;
end;

function TUnitLoader.FindUsableIface(const AName: string;
  out AObjPath: string; AReasons: TStringList): TUnitInterface;
var
  Index, Want, Have: Int;
begin
  Result := nil;
  { Cached objects are not keyed by --target, so a cross-build into a
    directory holding another target's objects found e.g. a Mach-O
    sysutils.o for a linux-x86_64 link ("not an ELF file (bad magic)").  An
    object whose container positively belongs to a DIFFERENT target is not a
    usable cache entry. }
  if TargetObjectIsElf(GTarget) then
    Want := 0
  else
    Want := 1;   { Mach-O, the only non-ELF object format }
  Index := 0;
  while Index < FSearchPaths.Count do
  begin
    AObjPath := LocateFrom(AName, '.o', Index);
    if AObjPath = '' then Exit;
    Have := ObjectContainerKind(AObjPath);
    if (Have >= 0) and (Have <> Want) then
      AReasons.Add('note: ' + AName +
        '.o was built for another target; recompiling from source')
    else
    begin
      Result := LoadIfaceFromObject(AObjPath, AReasons);
      if Result <> nil then
      begin
        if ValidateIface(Result, AName, AReasons) then Exit;
        Result.Free();
        Result := nil;
      end;
    end;
    Index := Index + 1;
  end;
  AObjPath := '';
end;

function TUnitLoader.UsableIface(const AName: string;
  out AObjPath: string): TUnitInterface;
var
  Reasons: TStringList;
  I: Int;
begin
  Reasons := TStringList.Create();
  try
    Result := FindUsableIface(AName, AObjPath, Reasons);
    if Result = nil then
      for I := 0 to Reasons.Count - 1 do
        WriteLn(StdErr, Reasons.Strings[I]);
  finally
    Reasons.Free();
  end;
end;

function TUnitLoader.ValidateIface(AIface: TUnitInterface;
  const AName: string; AReasons: TStringList): Boolean;
var
  SrcPath: string;
  Cur:     string;
begin
  Result := False;
  if AIface = nil then Exit;
  { The object cache is not keyed by --target, and FindUsableIface's container
    check cannot tell a FreeBSD ELF object from a Linux one.  An entry for
    another target is never usable, with or without source. }
  if (AIface.Target <> '') and
     not SameText(AIface.Target, TargetName(GTarget)) then
  begin
    AReasons.Add('note: ' + AName + '.o was built for another target (' +
      AIface.Target + '); recompiling from source');
    Exit;
  end;
  SrcPath := Locate(AName);
  if SrcPath <> '' then
  begin
    { Source available — hash decides.  An empty SourceHash on the
      iface means it was written before this format extension; treat
      as a forced miss so the source-compile path takes over. }
    if AIface.SourceHash = '' then
    begin
      AReasons.Add('note: ' + AName +
        '.o iface has no source hash; recompiling from source');
      Exit;
    end;
    try
      { Must mirror the writer exactly (WriteUnitInterfaceToFile): the hash
        covers the source text AND every file it embeds, so editing an
        embedded asset invalidates this entry.  FDefines is passed because
        discovery lexes the source -- without the same -d set, a
        define-gated embed is missed and never invalidates. }
      Cur := SourceFileHash(SrcPath, FDefines);
    except
      Cur := '';
    end;
    if Cur = '' then Exit;
    if not SameText(Cur, AIface.SourceHash) then
    begin
      AReasons.Add('note: ' + AName +
        '.o iface stale vs source on path; recompiling from source');
      Exit;
    end;
    { This unit's own source is unchanged, but it may hold a monomorphisation
      of a generic whose BODY was edited — invisible to every hash above,
      because that edit does not touch the declaring unit's interface. }
    if GenericDepChanged(AIface) then
    begin
      AReasons.Add('note: ' + AName +
        '.o instantiates a generic whose source changed; recompiling from source');
      Exit;
    end;
    { Or a dependency it took from a prebuilt object -- another module's
      cache, with no source on this path -- was rebuilt since, perhaps with
      a different record layout. }
    if PrebuiltDepChanged(AIface) then
    begin
      AReasons.Add('note: ' + AName +
        '.o was compiled against a dependency that has been rebuilt; recompiling from source');
      Exit;
    end;
    { Source unchanged — but the cached .o must also have been emitted by THIS
      compiler binary, not a previous one with different codegen/layout (BUG-007).
      EffectiveCompilerId carries a hash of the running binary, so a compiler-dev
      rebuild that changed codegen but not the source auto-invalidates the cache
      here (fixpoint-stable: stage-2==stage-3 binaries hash equal). }
    Result := SameText(AIface.CompilerId, EffectiveCompilerId());
    if not Result then
      AReasons.Add('note: ' + AName +
        '.o iface compiled by a different blaise binary; recompiling from source');
    Exit;
  end;
  { No source available — CompilerId match is the only safe signal. }
  if AIface.CompilerId = '' then
  begin
    AReasons.Add('error: ' + AName +
      '.o iface has no compiler id and no source on path; cannot use');
    Exit;
  end;
  Result := SameText(AIface.CompilerId, EffectiveCompilerId());
  if not Result then
    AReasons.Add('error: ' + AName + '.o iface compiled by ''' +
      AIface.CompilerId + ''' (this compiler is ''' + EffectiveCompilerId() +
      '''); source unavailable to rebuild');
end;

function TUnitLoader.LoadIfaceFromObject(const APath: string;
  AReasons: TStringList): TUnitInterface;
var
  Bytes: string;
begin
  Result := nil;
  { A shorter object can still hold its whole interface; the link would fail,
    in every build until the file is deleted. }
  if not ObjectIsWhole(ReadBifBytes(APath)) then
  begin
    AReasons.Add('note: ' + APath + ' is cut short; not used');
    Exit;
  end;
  { the object may be ELF or Mach-O depending on the target that produced it —
    sniff rather than assume, so a macOS .o is probed the same way }
  Bytes := LoadEmbeddedBifString(APath, DetectObjectFormat(APath));
  if Bytes = '' then Exit;
  try
    Result := ReadUnitInterface(Bytes);
  except
    { A malformed iface section is non-fatal — fall back to the
      .pas source.  Surface the error so the user knows to
      regenerate the .o. }
    on E: Exception do
    begin
      AReasons.Add('warning: unreadable iface in ' + APath + ': ' +
        Exception(E).Message);
      Result := nil;
    end;
  end;
end;

function TUnitLoader.LoadOne(const APath: string): TUnit;
var
  SL: TStringList;
  L:  TLexer;
  P:  TParser;
  Text: string;
begin
  SL := TStringList.Create();
  try
    Text := ReadFile(APath);
    RecordInput(APath, Text);
    SL.Text := Text;
    L := TLexer.Create(SL.Text, APath);
    { Apply the same -d/--define symbols the main program got, so IFDEF
      directives resolve consistently across the program and all its units.
      TLexer.ApplyDefines owns the OS/CPU-replacement rule (a cross --target's
      symbol must displace the host-seeded one), so the loader, the driver and
      the cache-staleness hash all go through it and cannot drift. }
    L.ApplyDefines(FDefines);
    try
      P := TParser.Create(L);
      try
        Result := P.ParseUnit();
        Result.SourceFile := APath;
      finally
        P.Free();
      end;
    finally
      L.Free();
    end;
  finally
    SL.Free();
  end;
end;

procedure TUnitLoader.CollectLinkOnlyObject(const AName: string);
var
  ObjPath: string;
  Iface:   TUnitInterface;
  I:       Int;
begin
  if IsBuiltin(AName) then Exit;
  { Already loaded the normal way → its object is already linked. }
  if FLoadedNames.IndexOf(AName) >= 0 then Exit;
  if FLinkOnlySeen.IndexOf(AName) >= 0 then Exit;
  FLinkOnlySeen.Add(AName);

  { A dep whose cached object cannot be used -- none, unreadable, or stale
    against its source -- was simply skipped here, after ValidateIface had
    already announced "recompiling from source": it was neither compiled nor
    linked, so a warm build that edited a unit reached only through
    implementation-section uses failed to link (an undefined vtable./
    _FieldCleanup. of its class).  With source on the path it is now loaded
    the normal way, which compiles and links it.  Without source the cache is
    the only option, as before. }
  Iface := UsableIface(AName, ObjPath);
  if Iface = nil then
  begin
    if Locate(AName) <> '' then
      LoadLinkOnlyFromSource(AName);
    Exit;
  end;
  NoteUses(AName, Iface.UsedUnits, Iface.ImplUsedUnits);
  try
    { Recurse FIRST so this dep's own dependencies are linked — and recorded
      for init — ahead of it.  The recursion is what makes FLinkOnlyInitUnits
      dependency-ordered: a unit is appended only after everything it uses. }
    for I := 0 to Iface.UsedUnits.Count - 1 do
      CollectLinkOnlyObject(Iface.UsedUnits.Strings[I]);
    for I := 0 to Iface.ImplUsedUnits.Count - 1 do
      CollectLinkOnlyObject(Iface.ImplUsedUnits.Strings[I]);
    { Staleness propagation, exactly as LoadTransitive's cached path does: if
      a dependency of this unit had to be recompiled (by the recursion above
      or elsewhere), this unit's cached object may hold code built against the
      old dependency -- a constructor sequence, field offsets, vtable slots, a
      monomorphisation -- so it is recompiled too rather than linked as is. }
    if DependsOnSourceLoaded(Iface) and (Locate(AName) <> '') then
    begin
      LoadLinkOnlyFromSource(AName);
      Exit;
    end;
    if FLinkOnlyObjects.IndexOf(ObjPath) < 0 then
      FLinkOnlyObjects.Add(ObjPath);
    { Its object is linked, so the libraries it binds must be too. }
    for I := 0 to Iface.LinkLibs.Count - 1 do
    begin
      FLinkOnlyLibs.Add(Iface.LinkLibs.Strings[I]);
      FLinkOnlyLibOwners.Add(Iface.Name);
    end;
    if not IsRtlUnitName(AName) then
      FLinkOnlyBoundNames.AddStrings(Iface.BoundNames);
    for I := 0 to Iface.GenericNames.Count - 1 do
    begin
      FLinkOnlyGenerics.Add(Iface.GenericNames.Strings[I]);
      FLinkOnlyGenericUnits.Add(Iface.Name);
    end;
    { An impl-only dep is LINKED but never semantically imported, so no other
      path registers its <Unit>_init.  Record it here or the object ships with
      an initialization section that is never called — the unit's globals stay
      nil and the first use segfaults with no compile- or link-time
      diagnostic.  (This is what broke BlaiseGuard: every rule unit impl-uses
      Guard.Rules, whose initialization creates the GRules list.)
      By its own name: AName has the letter case of the uses clause, which
      its symbols need not have. }
    if Iface.HasInitialization then
      FLinkOnlyInitUnits.Add(Iface.Name);
    { Apart from the above: a unit can have a finalization section, or
      globals to release, and no initialization. }
    if Iface.HasFinalization then
      FLinkOnlyFiniUnits.Add(Iface.Name);
  finally
    Iface.Free();
  end;
end;

{ Loads an implementation-only dependency the normal way, from source, when
  its cached object cannot be linked as is (see CollectLinkOnlyObject).  It is
  reached through implementation-section uses, so it gets a FRESH interface
  chain, as LoadTransitive's own impl-section walk does: a unit's
  implementation may use a unit whose interface uses it back, and that
  back-edge is not a cycle. }
procedure TUnitLoader.LoadLinkOnlyFromSource(const AName: string);
var
  SavedChain: TStringList;
begin
  SavedChain  := FIfaceChain;
  FIfaceChain := TStringList.Create();
  FIfaceChain.CaseSensitive := False;
  try
    LoadTransitive(AName);
  finally
    FIfaceChain.Free();
    FIfaceChain := SavedChain;
  end;
end;

function TUnitLoader.DependsOnSourceLoaded(AIface: TUnitInterface): Boolean;
var
  I: Int;
begin
  Result := True;
  for I := 0 to AIface.UsedUnits.Count - 1 do
    if FSourceLoadedNames.IndexOf(AIface.UsedUnits.Strings[I]) >= 0 then
      Exit;
  { IMPLEMENTATION-section uses count too
    (BUG-20260918-generic-body-edit-skips-consumer-rebuild).  A unit's object
    can physically contain code generated from a dependency's BODY — a generic
    instantiated here is cloned and re-analysed in THIS unit, so the
    monomorphisation lands in this unit's object.  That makes an impl-only
    dependency a real code dependency, not merely a link-time one.

    Scanning only interface uses missed it: editing a generic's body leaves
    the declaring unit's INTERFACE unchanged, so no interface hash can see the
    change, and the consumer silently kept a monomorphisation of the old body.
    The declaring unit was correctly recompiled; only the dependent was not.

    Deliberately unconditional — not narrowed to ifaces that carry generic
    bodies.  Inlining and any future construct that bakes a dependency's code
    into a dependent has the same exposure, and getting that list wrong
    reintroduces silent staleness.  The cost of being conservative here is an
    occasional redundant recompile; the cost of being wrong is a binary that
    runs code the source no longer says.

    Impl-only deps are loaded AFTER this decision (see LoadTransitive), so
    FSourceLoadedNames cannot be consulted for them — the name is not in there
    yet.  WouldRecompileFromSource answers the same question directly, by
    asking whether that dependency's own cached object would survive
    validation. }
  for I := 0 to AIface.ImplUsedUnits.Count - 1 do
    if (FSourceLoadedNames.IndexOf(AIface.ImplUsedUnits.Strings[I]) >= 0) or
       WouldRecompileFromSource(AIface.ImplUsedUnits.Strings[I]) then
      Exit;
  { And units this one relied on WITHOUT a uses clause.  blaise.linker.elf
    declared CollectUnresolvedExternals(ADest: TStringList) with no
    `uses Classes`: after an edit to classes.pas, Classes recompiled while
    the linker kept its cached iface, whose TStringList no longer matched
    the caller's, and the warm build failed with "No matching overload"
    (BUG-20261004-warmcache-overload-lost-after-dep-edit). }
  for I := 0 to AIface.ImplicitDeps.Count - 1 do
    if (FSourceLoadedNames.IndexOf(AIface.ImplicitDeps.Strings[I]) >= 0) or
       WouldRecompileFromSource(AIface.ImplicitDeps.Strings[I]) then
      Exit;
  Result := False;
end;

function TUnitLoader.SourceHashOf(const AName: string): string;
var
  Idx:     Int;
  SrcPath: string;
begin
  for Idx := 0 to FHashMemo.Count - 1 do
    if SameText(DepPairName(FHashMemo.Strings[Idx]), AName) then
      Exit(DepPairHash(FHashMemo.Strings[Idx]));

  Result  := '';
  SrcPath := Locate(AName);
  if SrcPath <> '' then
  begin
    try
      { Must match the writer (WriteUnitInterfaceToFile) exactly — same
        helper, same defines — or the two disagree about which IFDEF
        branches, and so which embedded files, are live. }
      Result := SourceFileHash(SrcPath, FDefines);
    except
      Result := '';
    end;
  end;
  FHashMemo.Add(AName + '=' + Result);
end;

function TUnitLoader.GenericDepChanged(AIface: TUnitInterface): Boolean;
var
  I:       Int;
  DepName: string;
  WasHash: string;
  NowHash: string;
begin
  { A generic's method bodies are cloned and RE-ANALYSED in the consumer, so
    the monomorphisation is emitted into the CONSUMER's object (a weak
    definition there, not an undefined reference).  Editing only the generic's
    BODY leaves the declaring unit's INTERFACE — and hence its iface hash —
    identical, so every other staleness signal reads "unchanged" while this
    unit's object still holds code the source no longer says
    (BUG-20260918-generic-body-edit-skips-consumer-rebuild).

    GenericDepHashes records what each such unit hashed to when this iface was
    written; comparing against the current hash catches the body edit.  A
    dependency with no locatable source cannot be diffed — treat it as
    unchanged, matching ValidateIface, which also falls back to trusting the
    cache when source is unavailable. }
  Result := True;
  for I := 0 to AIface.GenericDepHashes.Count - 1 do
  begin
    DepName := DepPairName(AIface.GenericDepHashes.Strings[I]);
    if DepName = '' then Continue;
    WasHash := DepPairHash(AIface.GenericDepHashes.Strings[I]);
    if WasHash = '' then Continue;
    NowHash := SourceHashOf(DepName);
    if NowHash = '' then Continue;
    if not SameText(NowHash, WasHash) then
      Exit;
  end;
  Result := False;
end;

function TUnitLoader.CurrentDepHash(const AName: string): string;
var
  Idx:     Int;
  ObjPath: string;
  Iface:   TUnitInterface;
  Reasons: TStringList;
begin
  if Locate(AName) <> '' then
    Exit(SourceHashOf(AName));
  for Idx := 0 to FObjHashMemo.Count - 1 do
    if SameText(DepPairName(FObjHashMemo.Strings[Idx]), AName) then
      Exit(DepPairHash(FObjHashMemo.Strings[Idx]));
  Result := '';
  { The object the loader will take; what it passes over it reports itself. }
  Reasons := TStringList.Create();
  try
    Iface := FindUsableIface(AName, ObjPath, Reasons);
    if Iface <> nil then
    begin
      Result := Iface.SourceHash;
      Iface.Free();
    end;
  finally
    Reasons.Free();
  end;
  FObjHashMemo.Add(AName + '=' + Result);
end;

function TUnitLoader.PrebuiltDepChanged(AIface: TUnitInterface): Boolean;
var
  I:       Int;
  DepName: string;
  WasHash: string;
  NowHash: string;
begin
  { A dependency that cannot be found now is left to the loader, which
    reports it when it loads that unit. }
  Result := True;
  for I := 0 to AIface.PrebuiltDepHashes.Count - 1 do
  begin
    DepName := DepPairName(AIface.PrebuiltDepHashes.Strings[I]);
    WasHash := DepPairHash(AIface.PrebuiltDepHashes.Strings[I]);
    if (DepName = '') or (WasHash = '') then Continue;
    NowHash := CurrentDepHash(DepName);
    if NowHash = '' then Continue;
    if not SameText(NowHash, WasHash) then
      Exit;
  end;
  Result := False;
end;

function TUnitLoader.WouldRecompileFromSource(const AName: string): Boolean;
var
  ObjPath: string;
  Iface:   TUnitInterface;
begin
  { True when loading AName now would take the SOURCE path rather than its
    cached object — i.e. it has no usable cache, or the cache is stale against
    the source on the path.  Used to decide a DEPENDENT's staleness before the
    dependency itself has been loaded.

    Deliberately cheap and side-effect free: it reads the candidate object's
    embedded iface and runs the same ValidateIface the real load would, but
    registers nothing and recurses nowhere.  A unit already loaded this run is
    settled, so its recorded outcome is used instead of re-probing. }
  Result := False;
  if IsBuiltin(AName) then Exit;
  if FSourceLoadedNames.IndexOf(AName) >= 0 then Exit(True);
  if FLoadedNames.IndexOf(AName) >= 0 then Exit(False);

  { No source to recompile from — whatever cache exists is the only option,
    exactly as the cached-iface path concludes. }
  if Locate(AName) = '' then Exit(False);

  Iface := UsableIface(AName, ObjPath);
  Result := Iface = nil;
  if Iface <> nil then
    Iface.Free();
end;

procedure TUnitLoader.LoadTransitive(const AName: string);
var
  Path:       string;
  ObjPath:    string;
  Iface:      TUnitInterface;
  U:          TUnit;
  I:          Int;
  SavedChain: TStringList;
begin
  if IsBuiltin(AName) then Exit;
  if FLoadedNames.IndexOf(AName) >= 0 then Exit;  { already in result list }

  if FLoading.IndexOf(AName) >= 0 then
  begin
    { Already on the load stack.  This is a true circular dependency only when
      the back-edge closes a chain of interface-section uses (those cannot be
      satisfied — each unit's interface needs the other's first).  A back-edge
      reached through an implementation-section use is legal in Pascal, so it
      is simply skipped: the unit is already being loaded higher up the stack
      and its interface will be available by the time bodies are compiled. }
    if FIfaceChain.IndexOf(AName) >= 0 then
      raise ECircularDependency.Create(Format(
        'Circular unit dependency: ''%s''', [AName]));
    Exit;
  end;

  { Auto-discovery: prefer a pre-built '<name>.o' on the search path
    when it carries an embedded iface section.  The .o + embedded
    .bif are inseparable, so no mismatch risk.  When found, recurse
    into the iface's UsedUnits (which the .bif carries) instead of
    parsing the .pas. }
  Iface := UsableIface(AName, ObjPath);
  if Iface <> nil then
  begin
    NoteUses(AName, Iface.UsedUnits, Iface.ImplUsedUnits);
    FLoading.Add(AName);
    FIfaceChain.Add(AName);
    try
      { A prebuilt .bif carries only interface-section uses, so these all
        extend the interface chain. }
      for I := 0 to Iface.UsedUnits.Count - 1 do
        LoadTransitive(Iface.UsedUnits.Strings[I]);
      { Staleness propagation: if any interface-use dependency was taken via
        the SOURCE path (its cache was stale, or it has no cache), then THIS
        unit's cached iface may reference types whose definitions are only
        available from that recompiled dependency — and those are imported in
        a later phase than cached ifaces, so resolution would fail with an
        EImportError ("field type X unresolved").  Discard the cached iface
        and recompile this unit from source too, so it lands in the
        source-ordered analysis phase after its dependency.  (Without source
        on the path we cannot recompile, so the cache is the only option —
        keep it when source is not locatable.) }
      if (DependsOnSourceLoaded(Iface) or UsesUnitOnLoadStack(Iface))
         and (Locate(AName) <> '') then
      begin
        Iface.Free();
        Iface := nil;   { fall through to the source-compile path below }
      end
      else
      begin
        FPrebuiltIfaces.Add(Iface);
        FPrebuiltObjectPaths.Add(ObjPath);
        FLoadedNames.Add(AName);
        { Impl-only dependencies are not reachable via the interface uses,
          but their objects must still be linked or the program loses their
          code (an incremental rebuild that loads this unit from its cached
          .bif would otherwise drop them).  They are normally collected for
          LINK ONLY — not semantically imported — because the consuming unit
          never references their symbols, and importing their ifaces early
          would break the dependency-ordered import (impl/interface-use
          cycles, e.g. a backend unit whose interface a peer impl-uses,
          cannot be resolved by the leaf-first iface import).

          EXCEPT when this iface carries GENERIC BODIES.  A generic
          instance's method bodies are cloned and RE-ANALYSED in the
          CONSUMER's symbol table, so every symbol the template body names
          must resolve there — including ones it reaches through the
          declaring unit's own implementation-section uses.  "The consuming
          unit never references their symbols" is exactly the assumption a
          generic body breaks, and as link-only deps those symbols are
          absent: the consumer fails with "Undeclared function 'x' at line 0
          col 0" (BUG-20260906-implonly-extern-lost-on-cached-iface).  Load
          them the normal way so their ifaces are imported too.

          Scoped deliberately to generics: INLINE bodies travel in the .bif
          as well but are re-EMITTED rather than re-analysed, so they need no
          symbol resolution in the consumer and are unaffected (verified).
          Restricting the change to ifaces that actually carry generic bodies
          keeps the leaf-first import order intact for every other unit — the
          impl/interface-cycle hazard above is real, and this must not widen
          into loading every impl-only dep normally.

          NB HasGenericBodies, not GenericBodies.Count: a generic TYPE (the
          case that matters) travels in the TYPE block with IsGeneric set,
          not in GenericBodies, so a count test reads 0 for it. }
        if Iface.HasGenericBodies() then
        begin
          { A FRESH interface chain, exactly as the source path does for its
            own impl-section uses (see LoadOne below): Pascal permits a
            unit's implementation to use a unit whose interface transitively
            uses it back, and that is not a real cycle.  Without the reset,
            AName is still on FIfaceChain here and such a back-edge would be
            misreported as ECircularDependency. }
          SavedChain  := FIfaceChain;
          FIfaceChain := TStringList.Create();
          FIfaceChain.CaseSensitive := False;
          try
            for I := 0 to Iface.ImplUsedUnits.Count - 1 do
              LoadTransitive(Iface.ImplUsedUnits.Strings[I]);
          finally
            FIfaceChain.Free();
            FIfaceChain := SavedChain;
          end;
        end
        else
          for I := 0 to Iface.ImplUsedUnits.Count - 1 do
            CollectLinkOnlyObject(Iface.ImplUsedUnits.Strings[I]);
      end;
    finally
      FLoading.Delete(FLoading.IndexOf(AName));
      FIfaceChain.Delete(FIfaceChain.IndexOf(AName));
    end;
    if Iface <> nil then
      Exit;   { cached path taken — done.  Otherwise fall through to source. }
  end;

  Path := Locate(AName);
  if Path = '' then
    raise EUnitNotFound.Create(Format(
      'Unit ''%s'' not found in search paths', [AName]));

  FLoading.Add(AName);
  FIfaceChain.Add(AName);
  U := nil;
  try
    U := LoadOne(Path);
    NoteUses(AName, U.UsedUnits, U.ImplUsedUnits);
    { Post-order DFS: process dependencies before this unit.  Both interface-
      and implementation-section uses are loaded — the parser splits them into
      separate lists.

      Interface-section uses extend the interface chain, so a loop among them
      is reported as a circular dependency.  Implementation-section uses are
      traversed with a FRESH interface chain: Pascal permits a unit's
      implementation to use a unit whose interface (transitively) uses it
      back, and that is not a real cycle (interfaces compile first, bodies
      after).  A back-edge into a unit still on the load stack is then
      tolerated by the guard at the top of this routine. }
    for I := 0 to U.UsedUnits.Count - 1 do
      LoadTransitive(U.UsedUnits.Strings[I]);
    SavedChain  := FIfaceChain;
    FIfaceChain := TStringList.Create();
    FIfaceChain.CaseSensitive := False;
    try
      for I := 0 to U.ImplUsedUnits.Count - 1 do
        LoadTransitive(U.ImplUsedUnits.Strings[I]);
    finally
      FIfaceChain.Free();
      FIfaceChain := SavedChain;
    end;
    { Append this unit after all its dependencies }
    FResult.Add(U);
    FLoadedNames.Add(AName);
    { Record that this unit was recompiled from source, so any cached unit
      that depends on it (interface-use) propagates the staleness and also
      recompiles — see the staleness-propagation guard in the cached path. }
    if FSourceLoadedNames.IndexOf(AName) < 0 then
      FSourceLoadedNames.Add(AName);
    U := nil;  { ownership transferred to FResult }
  finally
    U.Free();  { no-op if U = nil (success path) or on error }
    FLoading.Delete(FLoading.IndexOf(AName));
    FIfaceChain.Delete(FIfaceChain.IndexOf(AName));
  end;
end;

constructor TUnitLoader.Create(const ASearchPaths: TStringList;
                               const ADefines: TStringList = nil);
begin
  inherited Create();
  FSearchPaths := ASearchPaths;
  FDefines     := ADefines;
  FLoading     := TStringList.Create();
  FLoading.CaseSensitive := False;
  FIfaceChain  := TStringList.Create();
  FIfaceChain.CaseSensitive := False;
  FLoadedNames := TStringList.Create();
  FLoadedNames.CaseSensitive := False;
  FSourceLoadedNames := TStringList.Create();
  FSourceLoadedNames.CaseSensitive := False;
  FHashMemo := TStringList.Create();
  FObjHashMemo := TStringList.Create();
  FHashMemo.CaseSensitive := False;
  FPrebuiltIfaces      := TObjectList.Create(True);
  FPrebuiltObjectPaths := TStringList.Create();
  FPrebuiltObjectPaths.CaseSensitive := False;
  FLinkOnlyObjects     := TStringList.Create();
  FLinkOnlyObjects.CaseSensitive := False;
  FLinkOnlySeen        := TStringList.Create();
  FLinkOnlyInitUnits   := TStringList.Create();
  FLinkOnlyFiniUnits   := TStringList.Create();
  FRootUses := TStringList.Create();
  FUses := TDictionary<string, TStringList>.Create();
  FLinkOnlyLibs        := TStringList.Create();
  FLinkOnlyBoundNames := TStringList.Create();
  FLinkOnlyLibOwners   := TStringList.Create();
  FLinkOnlyGenerics := TStringList.Create();
  FLinkOnlyGenericUnits := TStringList.Create();
  FLinkOnlySeen.CaseSensitive := False;
end;

destructor TUnitLoader.Destroy;
begin
  FLinkOnlySeen.Free();
  FLinkOnlyLibOwners.Free();
  FLinkOnlyGenerics.Free();
  FLinkOnlyGenericUnits.Free();
  FLinkOnlyLibs.Free();
  FLinkOnlyBoundNames.Free();
  FLinkOnlyInitUnits.Free();
  FLinkOnlyObjects.Free();
  FPrebuiltObjectPaths.Free();
  FPrebuiltIfaces.Free();
  FHashMemo.Free();
  FObjHashMemo.Free();
  FSourceLoadedNames.Free();
  FLoadedNames.Free();
  FIfaceChain.Free();
  FLoading.Free();
  inherited Destroy();
end;

procedure TUnitLoader.NoteUses(const AName: string; AUsed, AImplUsed: TStringList);
var
  Names: TStringList;
  Name: string;
begin
  Names := TStringList.Create();
  for Name in AUsed do
    Names.Add(LowerCase(Name));
  for Name in AImplUsed do
    Names.Add(LowerCase(Name));
  FUses[LowerCase(AName)] := Names;
end;

function TUnitLoader.UnitOrder(): TStringList;
var
  Order: TStringList;
  Seen: TDictionary<string, Boolean>;
  Name: string;

  { As LoadTransitive visits the sources: a unit met again on its own chain
    of uses is passed over. }
  procedure Visit(const AName: string);
  var
    Names: TStringList;
    Used: string;
  begin
    if Seen.ContainsKey(AName) then
      Exit;
    Seen[AName] := True;
    if FUses.TryGetValue(AName, Names) then
      for Used in Names do
        Visit(Used);
    Order.Add(AName);
  end;

begin
  Order := TStringList.Create();
  Seen := TDictionary<string, Boolean>.Create();
  for Name in FRootUses do
    Visit(LowerCase(Name));
  Result := Order;
end;

function TUnitLoader.LoadAll(const AUnitNames: TStringList): TObjectList;
var
  I: Int;
begin
  Result  := TObjectList.Create(True);  { owns TUnit items }
  FResult := Result;
  FRootUses.AddStrings(AUnitNames);
  try
    for I := 0 to AUnitNames.Count - 1 do
      LoadTransitive(AUnitNames.Strings[I]);
  except
    FResult := nil;
    Result.Free();
    raise;
  end;
  FResult := nil;
  Self.OrderPrebuiltForInit();
end;

function TUnitLoader.UsesUnitOnLoadStack(AIface: TUnitInterface): Boolean;
var
  I: Int;
begin
  Result := True;
  for I := 0 to AIface.UsedUnits.Count - 1 do
    if (FLoading.IndexOf(AIface.UsedUnits.Strings[I]) >= 0)
       and not SameText(AIface.UsedUnits.Strings[I], AIface.Name) then
      Exit;
  Result := False;
end;

function TUnitLoader.LoadAllForRoot(ARoot: TUnit): TObjectList;
var
  I:          Int;
  SavedChain: TStringList;
begin
  Result  := TObjectList.Create(True);  { owns TUnit items }
  FResult := Result;
  FRootUses.AddStrings(ARoot.UsedUnits);
  FRootUses.AddStrings(ARoot.ImplUsedUnits);
  FLoading.Add(ARoot.Name);
  FIfaceChain.Add(ARoot.Name);
  try
    try
      { Mirrors the source path of LoadTransitive: interface uses extend the
        interface chain, implementation uses start a fresh one. }
      for I := 0 to ARoot.UsedUnits.Count - 1 do
        LoadTransitive(ARoot.UsedUnits.Strings[I]);
      SavedChain  := FIfaceChain;
      FIfaceChain := TStringList.Create();
      FIfaceChain.CaseSensitive := False;
      try
        for I := 0 to ARoot.ImplUsedUnits.Count - 1 do
          LoadTransitive(ARoot.ImplUsedUnits.Strings[I]);
      finally
        FIfaceChain.Free();
        FIfaceChain := SavedChain;
      end;
    except
      FResult := nil;
      Result.Free();
      raise;
    end;
  finally
    FLoading.Delete(FLoading.IndexOf(ARoot.Name));
    FIfaceChain.Delete(FIfaceChain.IndexOf(ARoot.Name));
  end;
  FResult := nil;
  Self.OrderPrebuiltForInit();
end;

{ Reorder FPrebuiltIfaces (and its parallel FPrebuiltObjectPaths) so that a
  unit always follows every unit it USES, counting implementation-section uses
  as well as interface ones.

  Why this is a separate pass rather than a change to LoadTransitive's
  recursion: the load order doubles as the SEMANTIC IMPORT order, and that
  order deliberately follows interface uses only — an impl-use may point back
  into the chain (Pascal allows it), so recursing through impl uses during
  loading would turn a legal impl/interface cycle into an unresolvable import
  (see CollectLinkOnlyObject's note).  Initialization order is a different
  constraint: a unit's `initialization` may touch anything it uses from EITHER
  section, so it must run last.  Sorting afterwards satisfies both.

  The bug this fixes: every BlaiseGuard rule unit has an empty interface uses
  clause and pulls Guard.Rules in its implementation section.  Ordered by
  interface uses alone, Guard.Rules sorted AFTER the rule units, so
  Guard.Rules_init — which creates the GRules list — ran after thirteen
  RegisterRule calls had already tried to Add to a nil list.  The result was a
  segfault at startup with no diagnostic at compile or link time.

  A genuine cycle (mutually impl-using units) cannot be ordered; those units
  are emitted in their existing relative order rather than dropped, which
  reproduces today's behaviour for a case that has no correct answer. }
procedure TUnitLoader.OrderPrebuiltForInit;
var
  Sorted:      TObjectList;
  SortedPaths: TStringList;
  Placed:      TStringList;
  Progress:    Boolean;
  I, J:        Int;
  Iface:       TUnitInterface;
  Ready:       Boolean;
  DepName:     string;

  { True when ADep is one of the units still awaiting placement — i.e. a
    dependency that must be emitted before the unit naming it.  Units outside
    FPrebuiltIfaces (builtins, source-compiled deps) never block. }
  function StillPending(const ADep: string): Boolean;
  var
    K: Int;
  begin
    Result := False;
    for K := 0 to FPrebuiltIfaces.Count - 1 do
      if SameText(TUnitInterface(FPrebuiltIfaces.Items[K]).Name, ADep) and
         (Placed.IndexOf(LowerCase(ADep)) < 0) then
        Exit(True);
  end;

begin
  if FPrebuiltIfaces.Count < 2 then Exit;

  { Create(False) is nominal only — this TObjectList is ARC-based and addrefs
    on Add regardless (FOwnsObjects is not consulted).  That is what we want:
    Sorted holding a reference is exactly what makes the in-place permutation
    below safe, and its Free() balances it. }
  Sorted      := TObjectList.Create(False);
  SortedPaths := TStringList.Create();
  Placed      := TStringList.Create();
  try
    repeat
      Progress := False;
      for I := 0 to FPrebuiltIfaces.Count - 1 do
      begin
        Iface := TUnitInterface(FPrebuiltIfaces.Items[I]);
        if Placed.IndexOf(LowerCase(Iface.Name)) >= 0 then Continue;

        { Ready when no dependency of EITHER section is still pending. }
        Ready := True;
        for J := 0 to Iface.UsedUnits.Count - 1 do
        begin
          DepName := Iface.UsedUnits.Strings[J];
          if not SameText(DepName, Iface.Name) then
            if StillPending(DepName) then
            begin
              Ready := False;
              break;
            end;
        end;
        if Ready then
          for J := 0 to Iface.ImplUsedUnits.Count - 1 do
          begin
            DepName := Iface.ImplUsedUnits.Strings[J];
            if not SameText(DepName, Iface.Name) then
              if StillPending(DepName) then
              begin
                Ready := False;
                break;
              end;
          end;

        if Ready then
        begin
          Sorted.Add(Iface);
          SortedPaths.Add(FPrebuiltObjectPaths.Strings[I]);
          Placed.Add(LowerCase(Iface.Name));
          Progress := True;
        end;
      end;
    until (not Progress) or (Sorted.Count = FPrebuiltIfaces.Count);

    { Cycle (or self-reference): append whatever is left in its original
      relative order.  No ordering is correct for a true cycle, so preserve
      today's behaviour rather than dropping units from the link. }
    if Sorted.Count < FPrebuiltIfaces.Count then
      for I := 0 to FPrebuiltIfaces.Count - 1 do
      begin
        Iface := TUnitInterface(FPrebuiltIfaces.Items[I]);
        if Placed.IndexOf(LowerCase(Iface.Name)) < 0 then
        begin
          Sorted.Add(Iface);
          SortedPaths.Add(FPrebuiltObjectPaths.Strings[I]);
          Placed.Add(LowerCase(Iface.Name));
        end;
      end;

    { Rewrite both lists in the new order.  This is an in-place PERMUTATION,
      not empty-and-refill: TObjectList is ARC-based (contnrs.pas), so
      Extract() removes WITHOUT releasing while Add() addrefs — extracting
      then re-Adding would net +1 refcount per iface and leak every one of
      them.  Put() (the Items setter) addrefs the new entry before releasing
      the old, and `Sorted` holds a reference to every item throughout, so
      each slot can be overwritten safely in any order. }
    for I := 0 to Sorted.Count - 1 do
      FPrebuiltIfaces.Items[I] := TUnitInterface(Sorted.Items[I]);
    FPrebuiltObjectPaths.Clear();
    for I := 0 to SortedPaths.Count - 1 do
      FPrebuiltObjectPaths.Add(SortedPaths.Strings[I]);
  finally
    Sorted.Free();
    SortedPaths.Free();
    Placed.Free();
  end;
end;

end.
