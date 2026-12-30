{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Andrew Haines
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.sepcompile;

{ End-to-end separate-compilation gate.

  Drives the headline feature through the actual blaise binary rather
  than the in-process pipeline used by the other E2E suites:

    1. blaise --source Dep.pas --output Dep.o
         -> ELF .o with .blaise.iface embedded
    2. Dep.pas removed from disk
    3. blaise --source UseDep.pas --output use_dep --unit-path <dir-with-Dep.o>
         -> compiler picks up Dep.o via auto-discovery, reads the iface
            out of the embedded section, links the program
    4. ./use_dep
         -> prints the expected output

  Covers both free routines (where only the call site needs the iface)
  and generic classes (where the consumer instantiates the template
  using bodies carried in the .blaise.iface — no source TUnit
  required). }

interface

uses
  classes, sysutils, process, streams, blaise.testing,
  cp.test.e2e.base, blaise.codegen.target, uStrCompat;

type
  TSepCompileTests = class(TE2ETestCase)
  private
    procedure RunRecordMethodsAndClosuresWarmCache(const ABackend: string);
    procedure RunWarmSetLibProgram(const ATag, AProgSrc, AExpected: string);
    { The unit and its program give AWant compiled together, and with the
      unit read from its compiled interface, its source gone. }
    { AProg writes AWant with the units AUnits, each after those it uses, from
      source and from their cached interfaces. }
    procedure AssertUnitsFromSourceAndCache(const AUnits,
      ASources: array of string; const AProg, AProgSrc, AWant: string);
    procedure AssertFromSourceAndCache(const AUnit, AUnitSrc, AProg, AProgSrc,
      AWant: string;
      const AUnit2: string = ''; const AUnit2Src: string = '');
  protected
    procedure SetUp; override;
  private
    function  BlaisePath(): string;
    function  RunBlaise(const AArgs: array of string;
                        out AStdout: string): Int;
    function  RunBinary(const AExe: string; out AStdout: string): Int;
    { Run an arbitrary tool (ar, cc, nm, …) capturing its stdout. }
    function  RunProc(const AExe: string; const AArgs: array of string;
                      out AStdout: string): Int;
    { Assert ASym is present in nm output ANm but not as a strong (T/D) local
      definition — the GH #174 archive-collision guard. }
    procedure AssertNotStrongDef(const ANm, ASym, AWhere: string);
  published
    { a bound and an index type may name their unit; a declared name hides a
      unit's }
    procedure TestUnitQualifiedArrayBounds;
    { a record declared in a class keeps its 'packed' }
    procedure TestNestedPackedRecord_ColdAndWarm;
    { a generic routine declares types of its own: instantiated from the
      source and from the cached interface }
    procedure TestGenericBodyTypes_ColdAndWarm;
    { Regression (BUG-042 Gap 1): a Linux program using the async reactor must
      link and run under --static.  The reactor binds epoll_create1/epoll_ctl/
      epoll_wait/eventfd via `external name`; on the dynamic path libc provides
      them, but the freestanding static leaf (runtime.syscall.linux) had no
      definitions, so --static died with `undefined reference to epoll_ctl`.
      Linux-only (the static syscall leaf is Linux x86-64). }
    procedure TestStaticAsyncReactor_LinksAndRuns;
    procedure TestFreeRoutine_RoundTrip_WithoutSource;
    procedure TestGenericClass_RoundTrip_WithoutSource;
    { A unit's interface types built on a generic instance -- an alias
      (TContours = TList<TContour>), a subclass (TShapes = class(TList<...>)),
      a generic class with a [Weak] field -- and a set-constant parameter
      default, all used from a program that sees only the unit's object.
      The import raised "Type alias ... base not found", lost the subclass's
      inherited members ("has no field 'Count'") and the field's weakness. }
    procedure TestGenericInstanceTypes_RoundTrip_WithoutSource;
    { BUG-20260919-clonetypedef-generic-record-in-unit: a generic RECORD
      template declared in a unit INTERFACE could not be compiled at all. }
    procedure TestGenericRecord_InUnitInterface_Compiles;
    procedure TestGenericRecord_InUnitInterface_RoundTrip_WithoutSource;
    { Regression (GH #175 Stage 0): a class const's member VISIBILITY must
      survive the .bif round trip.  The const payload carried only
      name/type/value/flags, and the importer registered the symbol with no
      visibility metadata at all — so a strict-private const that a COLD
      build correctly rejected was silently ACCEPTED once the declaring unit
      came from a cached interface.  Cold-vs-warm disagreement on what
      compiles is the worst shape of incremental bug, so both directions are
      asserted here: the private const stays rejected, and the public one
      still resolves. }
    procedure TestClassConstVisibility_SurvivesIfaceRoundTrip;
    { a private or protected nested type is refused outside its unit, as
      a field is (ADR-0132), whether its unit is compiled with the program
      or read from its cached interface; a protected one is reachable
      from a descendant's methods (BUG-20261225-nested-type-visibility) }
    procedure TestNestedTypeVisibility_AcrossUnits;
    { a generic body sees the private members of its own unit when another
      unit instantiates it: it was judged as the instantiating unit's code
      (BUG-20261225-generic-body-private-members) }
    procedure TestGenericBody_PrivateMembersOfItsUnit_Visible;
    { a generic class of a unit with a dotted, lower-case name uses its own
      private fields when a unit and a program instantiate it, as async.sync's
      TChannel<T> does; a generic body does not reach the private field of a
      class of the unit that instantiates it }
    procedure TestGenericClass_OwnPrivateFields_AcrossUnits;
    { a class's hidden nested type as a type argument in its own fields: the
      unit was refused when read back from its cached interface; and a
      record of the unit holding one declared later keeps its layout }
    procedure TestHiddenNestedTypeArgument_FromCache;
    { ... nor by its name, once an instance with inferred type arguments
      exists }
    procedure TestHiddenNestedType_NamedAfterInferred_Rejected;
    { a unit and a program reading it from its cached interface agree on the
      layout of records whose size was asked for while they were declared }
    procedure TestRecordSizes_FromCache;
    { a class whose parent, or a field whose type, is declared later: the
      importer laid it out without the parent's fields and slots }
    procedure TestLaterParents_FromCache;
    { the same of interfaces, plain and generic, with their properties }
    procedure TestInterfaceLaterParents_FromCache;
    { a default is not checked again with the uses of the implementation }
    procedure TestDefaultCheckedWithInterface_FromCache;
    { ... and of the methods of generic records and classes, plain, static and
      generic }
    procedure TestDefaultsOfGenericMembers_FromCache;
    { ... of an overload of the implementation section too, whose name one of
      the interface section has }
    procedure TestDefaultsOfSplitOverloads_FromCache;
    { the default of a generic routine is its unit's, not the caller's }
    procedure TestDefaultOfGenericRoutine_FromCache;
    { ... and here the interface's, though the unit itself calls first }
    procedure TestDefaultsOfInterface_FromCache;
    { a default argument is read with the uses of the section that declares
      it: here the implementation's }
    procedure TestDefaultsOfSections_FromCache;
    { an interface of the implementation section, used in a generic's body,
      has the types that section uses }
    procedure TestPrivateInterfaceInGeneric_FromCache;
    { ... nor do the closures in it see the routine's types }
    procedure TestUnitGenericClosureInRoutine_FromCache;
    { a method of a unit's generic does not see the variables of the routine
      that makes the instance }
    procedure TestUnitGenericInRoutine_FromCache;
    { the elements of an array constant have the size of their own type, not
      of another unit's of the name }
    procedure TestConstArrayOfContestedType_FromCache;
    { an untyped constant keeps the type of a unit that its own unit does not
      use }
    procedure TestConstTypeOfUnusedUnit_FromCache;
    { units that use two units with types of the same names, in opposite
      orders, and a third that has such names in its implementation section:
      each reads its own from the cache }
    procedure TestSameNamedTypesOfTwoUnits_FromCache;
    { a generic's fields have the types that its unit's interface section
      uses, not those of a unit the implementation section uses }
    procedure TestGenericSeesInterfaceUses_FromCache;
    { an indexed property of an interface }
    procedure TestIndexedInterfaceProperty_FromCache;
    { overloads called through an interface that comes from the cache }
    procedure TestOverloadedInterfaceMethods_FromCache;
    { an element written through a list property with a private field, in a
      descendant that has a field of the name }
    procedure TestPrivateListProperty_FromCache;
    { a private field behind a property, and one of its name in a descendant }
    procedure TestPropertyFieldHiddenByDescendant_FromCache;
    { ... from an instance of a generic of the other }
    procedure TestInterfaceParentInstance_FromCache;
    { ... the same with a generic class, record and function type }
    procedure TestGenericClassMadeByCachedUnit_FromCache;
    { ... and the result of a call through it }
    procedure TestInstanceMadeByCachedUnit_ResultType_FromCache;
    { ... an instance in one of the other's generic interface }
    procedure TestInstanceMadeByCachedUnit_FromCache;
    { ... an interface of one deriving from the other's }
    procedure TestInterfaceParentOtherUnit_FromCache;
    { two cached units with a type of one name }
    procedure TestInterfaceTypesTwoUnits_FromCache;
    { a property accessor marked `overload` and `virtual` }
    procedure TestVirtualOverloadAsAccessor_FromCache;
    { overloads that differ in the arguments of a generic only }
    procedure TestInterfaceMethodByGenericOverload_FromCache;
    { an instance's own types are those of the unit of its generic }
    procedure TestInstanceNamesItsGenericsTypes_FromCache;
    { ... nor those of the class that implements it }
    procedure TestInterfaceImplementedFromOtherUnit_FromCache;
    { the types a method names are the interface's unit's, not the caller's }
    procedure TestInterfaceTypesOfItsUnit_FromCache;
    { overloads that implement interface methods, inherited in another unit }
    procedure TestInterfaceMethodByOverload_FromCache;
    { an override of one overload of a virtual method of the unit }
    procedure TestOverrideOfOverload_FromCache;
    { a generic method of the unit }
    procedure TestNestedTypeInGenericMethod_FromCache;
    { the parameter of an anonymous method in a method of the unit }
    procedure TestNestedTypeInClosure_FromCache;
    { a nested type before the unit's of its name, in each member }
    procedure TestNestedTypeHidesUnitType_FromCache;
    { a property of a generic type nothing else in the unit has made: its type
      was lost, and the compiler crashed }
    procedure TestPropertyOfGenericType_FromCache;
    { an alias names what its name meant where it stands: the type of a used
      unit, also where the unit declares its own type of that name later }
    procedure TestAliasBeforeOwnType_FromCache;
    { a class named as its parent in another unit was its own parent }
    procedure TestParentOfSameName_FromCache;
    { GH #175 Stage 3.  A nested type must survive a .bif round trip, or a
      warm (cached-iface) build REJECTS source a cold build accepts.  Both
      halves were real: the enclosing class's own field declared with a
      nested type failed to resolve at all ("field type TEntry unresolved"),
      and a constructor whose parameter was a nested subrange round-tripped
      with an unresolved param, so the call matched no overload. }
    procedure TestNestedType_SurvivesIfaceRoundTrip;
    { A TOP-LEVEL integer subrange exported by a unit must keep its bounds
      across a .bif round trip.  RegisterAlias bound the alias straight to
      the base int, dropping IsSubrange/bounds, so a warm rebuild saw a
      plain Byte: High/Low read 255/0 instead of 5/1, and array[TStd] was
      rejected outright as "not a valid array index type". }
    procedure TestTopLevelSubrange_SurvivesIfaceRoundTrip;
    { Regression (BUG-20260922-enum-subrange-bif-import-fails): the ENUM-MEMBER
      subrange form (TMid = eB..eC) leaves TTypeAliasDef.TypeName EMPTY and
      carries the member NAMES instead, which the .bif alias encoder never
      wrote — so the import saw a blank base and failed outright with
      "Type alias TMid = : base not found". }
    procedure TestTopLevelEnumSubrange_SurvivesIfaceRoundTrip;
    { A procedural type whose parameters and result are generic instances
      (TAction<TChoice>, TList<TChoice>) comes back from a cached interface
      with all its parameters.  The importer looked each type up by name and
      DROPPED a parameter whose instance did not exist yet, so assigning a
      closure to such a property failed with "Type mismatch in field
      assignment: expected 'TPickLoader' but got ''" -- only when the unit
      came precompiled (as under PasBuild), never from source. }
    procedure TestProcTypeWithGenericParams_SurvivesIfaceRoundTrip;
    { Regression (GH #194): Pascal identifiers are case-insensitive, so the
      spelling of a unit name in a `uses` clause must not decide whether its
      file is found.  The loader only tried two spellings — all-lowercase and
      the `uses` text verbatim — so a mixed-case file such as `UTest2.pas`
      resolved only when the clause matched it character-for-character, and
      `uTest2.pas` never resolved at all. }
    procedure TestMixedCaseUnitFile_FoundFromAnyUsesSpelling;
    { Regression (GH #194): the directory holding the program named by
      --source was not a search path, so a unit sitting beside the program
      was not found without an explicit --unit-path. }
    procedure TestUnitBesideProgram_FoundWithoutUnitPath;
    { a variable declared twice in a used unit's interface: the compiler
      reports the duplicate and exits 1 (it crashed with a segfault) }
    procedure TestDuplicateUnitInterfaceVar_ReportedNotCrash;
    { a program declaring an interface and a class with the same names as a
      unit it uses: each side's itabs, as-casts and Supports bind to its own
      types (x86-64 failed to link: typeinfo.<Prog>_IGr undefined) }
    procedure TestProgramNamesakeOfUnitIntf_LinksAndRuns;
    { a program declaring an exception class, an attribute class and a class
      with a property getter under the same names as a unit's: handlers,
      attribute tables, getter calls, constructors, is / as and class
      references each bind to their own side's type -- so the program's
      TagAttribute is not the attribute the unit's TTagged carries (the
      unit's handler and
      attribute typeinfo failed to link; the program's TGauge.Create took the
      unit's vtable slot and crashed) }
    procedure TestProgramNamesakeOfUnitClasses_EachBindsItsOwn;
    { a macos-arm64 program that imports an RTL unit with an initialization
      section (rtl.platform.layout.darwin) links it once: the link-time
      dedupe of RTL objects the program already compiled could not read
      Mach-O objects, so the RTL copy was linked too and its _init clashed }
    procedure TestRtlUnitImportedByProgram_MacOSLinksOnce;
    { macOS: an --debug-opdf build is signed with get-task-allow and an
      --entitlements build with the given plist; codesign verifies each
      signature and reads the entitlements back, and both binaries run.
      (The plist holds real, unrestricted entitlements: macOS kills an
      ad-hoc binary claiming an arbitrary one, whoever signed it.) }
    procedure TestEntitlements_MacOSSignatureCarriesThem;
    { --entitlements is refused for a non-macOS target, a missing file and
      a plist value the signer does not support }
    procedure TestEntitlements_Errors;
    { a unit's initialised variables -- expressions, named constants, a
      float expression, in the interface and the implementation -- start
      with their values (each was 0 unless written as a bare literal) }
    procedure TestUnitVarInitialiserExpressions_HaveTheirValues;
    procedure TestObjectBesideProgram_UsableWithoutSource;
    { Regression (BUG-20260906-openarray-param-bif-roundtrip): a routine taking
      an OPEN ARRAY parameter (`array of T`) became uncallable once its unit
      was loaded from a cached .o instead of source — the importer resolved the
      param's TypeName, which for an open array names the ELEMENT type, and
      stored that as the param type, so the call site's array argument matched
      no overload. }
    procedure TestOpenArrayParam_RoundTrip_WithoutSource;
    { Regression (BUG-20260906-implonly-extern-lost-on-cached-iface): a GENERIC
      whose body calls a routine reached through the declaring unit's
      IMPLEMENTATION-section uses.  The instance's body is re-analysed in the
      CONSUMER's scope, so when the declaring unit loads from its cached .bif
      its impl-only dependency must still be semantically imported — as a
      link-only dep its symbols are absent and the body fails to resolve. }
    procedure TestGenericBodyImplOnlyDep_RoundTrip_WithoutSource;
    procedure TestUninstantiatedGenericFunc_InUnit_Compiles;
    procedure TestDuplicateExternalAcrossUnits_Compiles;
    procedure TestNativeIncremental_MultiUnitClass_Compiles;
    procedure TestNativeNoIncremental_MultiUnitClass_Compiles;
    { Regression (GH #174): a class declared in an UNMANGLED unit (rtl.*/
      runtime.*/System) has BARE typeinfo/vtable/_FieldCleanup symbols, and a
      unit-level global of such a unit has a bare data symbol.  Under
      --no-incremental every object that references the class / inlines the unit
      re-DEFINES those bare symbols; two such objects archived together then
      collide at link with a multiple-definition error.  The fix emits the
      definitions WEAK so the copies collapse.  This test compiles two rtl.*
      leaf units (each using a shared rtl.* base unit) standalone with
      --no-incremental, archives all three, and links a driver that pulls BOTH
      leaves — the link must succeed and the program run. }
    procedure TestNoIncremental_RtlUnitClass_ArchiveLinks;
    { Regression: a class declared in a unit's IMPLEMENTATION section (not its
      interface) was rejected at compile and never had its method bodies /
      typeinfo / vtable / _FieldCleanup emitted — both backends' unit-emission
      loops only walked IntfBlock.TypeDecls.  The fix registers impl-section
      types unit-private, analyses their method bodies, and emits them
      alongside IntfBlock ones. }
    procedure TestNativeImplSectionClass_Compiles;
    { Regression: an IMPLEMENTATION-section class referenced as a METACLASS value
      (class-of / `TFoo` used as a value) in the unit's OWN initialization block.
      Per-unit codegen left DefineOwningUnit pointing at a dependency unit by the
      time the init block was emitted, so the impl-section class symbol was
      suppressed by Lookup's cross-unit-leak guard and the metaclass ref mangled
      to a bare, undefined typeinfo symbol -> link-time garbage -> SIGSEGV.
      Both backends. }
    procedure TestNativeImplSectionMetaclassInInit_Runs;
    { Regression: a class declared in unit A's IMPLEMENTATION section must NOT
      be visible to an unrelated unit B that never `uses` A — it previously
      leaked through the flat global scope. }
    procedure TestImplSectionClass_DoesNotLeakCrossUnit;
    { Regression: compiling a UNIT (unit-mode, top source is a `unit`) that
      USES another unit, with the default incremental path, segfaulted — the
      incremental worker setup read Prog.SymbolTable, but in unit-mode Prog is
      nil (the table comes from the semantic pass).  This is the exact path the
      runtime Makefile drives (every RTL unit is compiled `--source X.pas
      --output X.o`), so it broke `make` in runtime/. }
    procedure TestNativeIncremental_UnitUsesUnit_Compiles;
    { Regression: a Double field read via implicit Self (Result := FFloat
      inside a method) compiled in unit-mode (.o) emitted `movsd FFloat(%rip)`
      — a load from a global symbol named after the field instead of from
      Self+offset — producing an undefined `FFloat` symbol.  The store path was
      already correct; only the read was broken, and only in per-unit codegen
      (whole-program builds resolved it as a field offset). }
    procedure TestNativeIncremental_FloatFieldRead_InUnit;
    { Regression: a unit that USES another unit only in its IMPLEMENTATION
      section.  On a clean build all units are parsed, so the impl-only
      dependency's object is linked.  But on an incremental REBUILD, the
      consuming unit is loaded from its cached .o/.bif — and the .bif only
      recorded the INTERFACE uses, so the impl-only dependency was never
      loaded and its .o was dropped from the link → undefined symbol at
      run time.  This is exactly what broke a second `pasbuild test-compile`
      (the compiler rebuilt itself incrementally into a populated cache and
      lost ~880 KB of impl-only-dependency code). }
    procedure TestIncrementalRebuild_ImplOnlyUses_LinksDependency;
    { Regression (BUG-20261128-link-only-dep-loses-link-libs): a warm build
      must still bind the libraries an impl-only dependency declares with
      external 'lib'.  The dependency is linked but not imported, so its
      .bif LinkLibs were never read: a program reaching libssl through a
      unit's implementation section (PasBuild) linked cold and failed warm. }
    procedure TestIncrementalRebuild_ImplOnlyUses_KeepsLinkLibs;
    { Regression (BUG-20261027-warm-rebuild-arm64-backend-fieldcleanup): the
      impl-only dependency EDITED between builds must be recompiled. }
    procedure TestIncrementalRebuild_ImplOnlyDepEdited_Recompiles;
    { Regression (BUG-20260918-generic-body-edit-skips-consumer-rebuild):
      editing the BODY of a generic reached through a consumer's
      IMPLEMENTATION-section uses must rebuild that consumer, or it keeps a
      monomorphisation of the OLD body and the program silently runs stale
      code. }
    procedure TestIncrementalRebuild_ImplOnlyGenericBodyEdit_Rebuilds;
    { Two units use one generic instance; the first stops using it and the
      second comes from the cache: the second must still carry the instance. }
    procedure TestIncrementalRebuild_SharedGenericInstance_OtherUserDrops;
    { Regression (reported by blaise-canvas-ui): a generic instance created
      while importing a CACHED unit's interface (TList<TPos> from upos) was
      handed to whichever unit was analysed next.  Rebuilding an unrelated
      unit (uother) put TList<TPos> -- and its call to upos's TPos '='
      operator -- into uother's object, so a program using only uother failed
      to link: undefined upos_TPos_Equal. }
    procedure TestIncrementalRebuild_ImportedInstanceStaysOutOfOtherUnits;
    { [Weak] and [Unretained] fields stay non-owning in a class imported from
      a cached interface: declared there, inherited by a class in another
      unit, stored to and cleaned up.  The import dropped both flags, so a
      store from source took no reference while the importer's cleanup
      released one (blaise-canvas-ui: every freed popup released the widget
      focused before it opened, and the third freed a combo box in use). }
    procedure TestWarmRebuild_ImportedWeakAndUnretainedFieldsStayNonOwning;
    { [Weak] globals declared in a unit -- interface, implementation and
      threadvar -- hold no reference and turn nil when their target dies,
      and an [Unretained] one takes no reference, whether the program is
      compiled against the unit's source or its cached interface.  All
      were silently strong: the attribute was never resolved on a unit
      global (BUG-20261219-weak-unit-global). }
    procedure TestWarmRebuild_WeakUnitGlobalsZeroOnTargetDeath;
    { [Weak] static vars of a class, a record and a generic class declared
      in a unit hold no reference and turn nil when their target dies, and
      an [Unretained] one takes no reference -- stored bare inside the
      type's methods and qualified from the program, compiled against the
      unit's source or its cached interface.  All were silently strong
      (BUG-20261219-weak-static-var). }
    procedure TestWarmRebuild_WeakStaticVarsZeroOnTargetDeath;
    { A class with no destructor of its own, whose ancestor (declared in
      another unit) has one: releasing an instance runs the ancestor's
      destructor whether that unit was compiled from source or loaded from
      its cached interface.  The import never marked the ancestor as having
      a Destroy, so a warm rebuild emitted an empty _FieldCleanup and the
      destructor silently never ran (a TThread subclass then was never
      joined). }
    procedure TestWarmRebuild_InheritedDestructorOfImportedClassRuns;
    { An abstract method of a cached unit's class stays abstract: a class
      compiled from source that inherits it without overriding gets the
      abstract-method stub in its vtable, and a descendant's override is
      still dispatched.  The cached interface did not record abstractness,
      so the warm rebuild filled the slot with the abstract method's own
      symbol, which no object defines: the link failed on macOS and the
      program could not start on Linux (GH #280,
      BUG-20261221-cached-abstract-slot-loses-abstract). }
    procedure TestWarmRebuild_InheritedAbstractSlotOfImportedClass;
    { Generic methods (method-level <T>) of a cached unit's ordinary class
      and record -- instance, static, inherited, called from the program --
      instantiate on a warm rebuild.  The .bif carried no template body, so
      every one was "no generic method" once the unit came from the cache
      (BUG-20261106-static-generic-method-call). }
    procedure TestWarmRebuild_GenericMethodsOfImportedTypes;
    { Type-argument inference against a cached unit: its generic function,
      and the generic methods of its class (instance, static, inherited) and
      record, called with no type arguments, build cold and warm.  The
      importer synthesised the methods' signatures without their TypeParams,
      so on a warm rebuild a generic method looked like an ordinary one and
      the inferred call was "No matching overload". }
    procedure TestWarmRebuild_InferredGenericCallsOfImportedUnit;
    { A type alias of a generic instance (TEnvironment = TDictionary<string,
      string>) declared in one unit, compiled while a cached unit exposes the
      same instance: another unit's TryGetValue on the instance was "has no
      method".  Defining the alias stamped its own unit onto the SHARED
      instance descriptor, and method resolution then filtered out the
      instance's methods, which belong to the unit that instantiated it. }
    procedure TestWarmRebuild_AliasOfGenericInstanceKeepsItsMethods;
    { An anonymous method in a generic class's method body, naming a type of
      the generic's own unit (ua.TReport), where the instance (TTask<Int>) is
      exposed by another cached unit's interface and the program uses only
      that unit.  On a warm rebuild the instance is made while the cached
      interfaces are imported, and its lifted closure thunk was analysed at
      the program's top level outside the generic's view: "Unknown type
      'TReport' ... which is not in the uses clause ... at line 0 col 0".  The
      thunk now resolves in the view of the generic it was lifted from, as
      the instance's own methods do. }
    procedure TestWarmRebuild_ClosureInImportedGenericInstanceSeesItsUnit;
    { Regression (reported by blaise-canvas-ui): under --no-incremental every
      module is appended to one assembly buffer, and the typeinfo of a generic
      INTERFACE instance (IMap<string, TFoo>, implemented by the dictionary)
      was defined by each module that carried it: "duplicate label:
      _typeinfo.IMap_string_TFoo".  Only ua comes from the cache. }
    procedure TestNoIncremental_GenericIntfInstanceInTwoModules_Links;
    { Regression (BUG-20260720-unit-iface-static-array-bif-roundtrip): a unit
      INTERFACE var of an anonymous array type — `array[0..2] of string` or
      `array of string` — broke the warm rebuild.  The .bif stored the type as
      `$builtin.array[0..2] of string` and the importer split on the LAST dot
      (the `..` range), mangling the type to `2] of string`; and RegisterVars
      resolved with FindType-only, which cannot instantiate an anonymous array. }
    procedure TestIncrementalRebuild_UnitIfaceAnonArrayVar;
    { Regression: a non-virtual constructor named 'Create' receives an
      implicit vtable slot (metaclass dispatch through a class-of
      reference).  The source-side semantic pass added that slot, but the
      cached-.bif importer (uSemanticImport.RegisterClassMethod) only added
      slots for virtual/override methods — so a descendant class compiled
      against a CACHED base unit built a vtable that omitted the Create slot
      and shifted every later virtual method up.  A Cls.Create call then
      dispatched through the wrong vtable slot (it hit the method that fell
      into Create's old index), so the constructor body never ran and the
      object's fields stayed nil.  This crashed the stdlib JSON test suite
      when its TTestCase base came from target/units. }
    procedure TestIncrementalRebuild_VirtualCtorVtableSlot;
    { Regression (bugs.txt warm --unit-cache): a leaf class inherits a method
      from a GRANDPARENT class that lives in a different cached unit.  On a
      warm rebuild the leaf unit recompiles from source while its ancestors
      load from cached .bif ifaces.  A cross-unit parent is serialised in the
      .bif with its unit qualifier (e.g. `base.TBase`); the importer resolved
      the parent with a bare Lookup that missed the qualified name, leaving the
      intermediate class's Parent pointer nil — so the leaf's inherited-method
      walk dead-ended and reported "Undeclared procedure". }
    procedure TestIncrementalRebuild_QualifiedGrandparentMethod;
    procedure TestInheritedMethodStmtCall_FromCachedUnit_PassesSelf;
    procedure TestUnitCache_MissingDirectory_IsCreated;
    procedure TestCachedObject_FromAnotherTarget_IsRebuilt;
    procedure TestCachedObject_SameContainerOtherOS_IsRebuilt;
    { a unit's object that ends too early is compiled again, wherever it is
      cut; the interface in it may be complete }
    procedure TestRun_UnitObjectCutShort;
    { BUG-20261216-unit-cache-defines: a unit cached without a --define was
      reused after rebuilding with it, so its IFDEF branch never compiled }
    procedure TestCachedObject_OtherDefines_IsRebuilt;
    { an outdated object earlier on the search path hid the build's own good
      one in --unit-cache, so every build compiled the unit again }
    procedure TestCachedObject_BehindOutdatedOne_IsReused;
    { Units start and end in the same order, and the executable is the same,
      whichever of them came from the cache. }
    procedure TestUnitOrder_IsThatOfACleanBuild;
    { A cached unit that only an implementation section uses, by a name in
      other letter case than its own, starts and ends }
    procedure TestImplOnlyUnit_NamedInOtherCase_StartsAndEnds;
    { --no-link: a library's build needs its units' objects only }
    procedure TestNoLink_WritesUnitObjectsOnly;
    procedure TestNoLink_ErrorInUnit_Fails;
    procedure TestNoLink_WithNoIncremental_IsRejected;
    { a program named after a unit in the build -- here one it reaches only
      through another unit -- is rejected: the x86-64 link left every
      program global unresolved }
    procedure TestProgramNamedAfterUnitInBuild_IsRejected;
    { Regression (warm --unit-cache set-of-enum literal): the cached-.bif
      importer registered an enum's members as symbols but never populated the
      analyser's enum-member reverse index (FEnumMemberIndex).  ArgMatchScore
      is the one argument-matching path with no target type in hand: it must
      INFER a bracket literal's base enum from its elements, via
      SetLiteralBaseEnum -> ResolveEnumMember, which reads ONLY that index.
      Warm, the index was empty, so [oA] scored 0 against a `set of TOpt`
      parameter and the call was rejected with "No matching overload".  Cold
      builds passed because the source-visible path does register members. }
    procedure TestIncrementalRebuild_SetLiteralArg_EnumBase;
    procedure TestIncrementalRebuild_SetLiteralArg_OverloadedEnumBase;
    { The other two ArgMatchScore set arms — empty literal and a Byte-based
      set — never consulted the reverse index and passed warm even before the
      fix.  Locked in here so the index fix cannot regress them. }
    procedure TestIncrementalRebuild_SetLiteralArg_EmptyAndByteBase;
    { Two enums in a cached unit sharing a member name.  The source-visible
      path deliberately does NOT define enum members as bare global skConstant
      symbols (so names may be shared and resolved by context); the importer
      used to, which made a warm build hard-error where a cold build compiled. }
    procedure TestIncrementalRebuild_SharedEnumMemberName_Warm;
    { The same asymmetry seen through a BARE member reference rather than a
      set literal.  The importer's global skConstant for a shared name shadowed
      the reverse-index lookup (TryResolveBareEnumIdent bails to a real symbol
      of that name), so a warm build bound `S := cShared` to the FIRST enum's
      member and silently assigned the wrong ordinal — 1 instead of 3.  Wrong
      code, not a diagnostic, which is why this needs an execution check. }
    procedure TestIncrementalRebuild_SharedEnumMemberName_BareRef_Warm;
    { A procedural type with an open-array param, exported from a cached unit.
      The importer (RegisterProcType) resolved each param by its TypeName
      alone, so the warm build saw 'array of Int32' as 'Int32' and
      rejected @Cnt -- the same gap the source path had
      (BUG-20260923-addr-of-openarray-proc). }
    procedure TestIncrementalRebuild_OpenArrayProcType_Warm;
    procedure TestIncrementalRebuild_InterfaceArrayConsts_Warm;
    { Scalar interface constants whose type is not their literal kind -- an
      enum member, an alias, True, an Int64-sized value -- keep that type
      when imported from the cached .bif. }
    procedure TestIncrementalRebuild_InterfaceTypedScalarConsts_Warm;
    { Constructor identity crosses the .bif: `constructor Init` constructs
      and a static factory named Create* is a plain call, from the cache. }
    { An interface type or variable whose array bound is a constant
      expression rebuilds warm: the cached interface carried the source
      spelling (array[0..N - 1] of Byte), the import could not parse it, and
      the second build failed while the stale binary was left in place. }
    procedure TestIncrementalRebuild_ConstExprArrayBound_Warm;
    { A unit's named type for an array indexed by Boolean, an enum, Byte or
      False..True rebuilds warm (GH #240: "Type alias TArr =
      array[@boolean] of integer: base not found" on every second build). }
    procedure TestIncrementalRebuild_TypeIndexedArrayAlias_Warm;
    procedure TestIncrementalRebuild_NestedPointerAlias_Warm;
    { A named array type from a cached unit, used as a generic argument and
      passed to the instance's methods, rebuilds warm (GH #258: the second
      build rejected TDictionary<string, TPcm>.Add with "expected 'array of
      Int16' but got 'array of Int16'" -- the import built a second
      descriptor for the same array type). }
    procedure TestIncrementalRebuild_ArrayAliasAsGenericArg_Warm;
    { A pointer alias from a cached unit used as a generic argument rebuilds
      warm: the import named the pointer '' -- a unit-level and a nested
      alias alike -- and TList<PPt> failed with "Undeclared identifier
      'TList<T>'". }
    procedure TestIncrementalRebuild_PointerAliasAsGenericArg_Warm;
    { Editing a unit rebuilds the cached unit that depends on it.  umid once
      named ubase's TBag without using ubase (the "leaked" dependency); that
      is now rejected (GH #248), so umid uses ubase. }
    procedure TestIncrementalRebuild_LeakedDependencyEdited;
    procedure TestIncrementalRebuild_NoFinalNewline_StaysCached;
    procedure TestIncrementalRebuild_CtorIdentity_Warm;
    { ClassName on a class reference whose type comes from another unit,
      cold and warm (BUG-20261214-metaclass-classname) }
    procedure TestIncrementalRebuild_MetaclassClassName_Warm;
    procedure TestDebugOpdf_PerUnitSection_InDependencyObject;
    { Regression (GH #231): a UNIT passed as --source with --debug-opdf
      segfaulted the compiler.  The top-level OPDF block built a PROGRAM-mode
      emitter from the program node, which is nil in unit mode, so the type
      pass dereferenced nil.  The standalone unit object must carry its own
      OPDF section and still link into a program. }
    procedure TestDebugOpdf_UnitAsSource_Compiles;
    { Regression (GH #253): `uses Classes` with --debug-opdf failed to link on
      x86-64 ("references to symbols it never defined (vtable.StrUtils_
      TList_String ...)") and left zeroed OPDF addresses on arm64.  The OPDF
      emitter prefixed a generic instance's vtable and property accessors
      with the unit that first instantiated it, although the backends emit
      instances bare, and on arm64 spelled a dotted unit's vtable prefix
      with an underscore where the backend keeps the dot. }
    procedure TestDebugOpdf_StdlibGenericsAndDottedUnit_Links;
    { Regression (F1-followup cross-unit static members): a class with `static`
      members — a static var, a static method, and a static const — declared in
      one unit and used through the COMPILED .bif boundary from another unit.
      The wire format already encoded the static facts, but the export clone
      dropped TFieldDecl.IsClassVar/ClassVarEmitName, TMethodDecl.IsStatic and
      TPropertyDecl.IsStatic before encoding; the importer ignored them and the
      decoded ConstDecls; and TRoutineSig carried no IsStatic field at all.  So
      a cross-unit TReg.Next() failed with "is not a static method", a static
      var did not register as a shared global, and TReg.Tag did not resolve.
      Driving through --unit-cache exercises the real .bif write+read path on
      both backends. }
    procedure TestStaticMembers_CrossUnit_Native;
    { Regression (BUG-043 follow-ons, IFACE v13): RECORD methods vanished
      entirely from the cached interface (records never exported/imported
      their method sigs), an imported record method lost the record-receiver
      convention (IsRecordMethod), and a 'reference to' procedural type lost
      its closure flag on import (anon-method args then failed overload
      scoring).  One warm-cache round trip covers all three, per backend. }
    procedure TestRecordMethodsAndClosures_WarmCache_Native;
    { Regression: two units EACH declaring a same-named unit-level `var` (and a
      same-named `threadvar`) must emit DISTINCT global symbols on the native
      backend (ua_GVal / ub_GVal), not one colliding bare `GVal`.  The native
      backend previously emitted and referenced module globals under their BARE
      name, so the internal linker silently merged the two units' slots (a shared-
      storage hazard) and the EXTERNAL linker rejected the build with "multiple
      definition of GVal".  The fix makes native honour the owning unit for module
      globals, mirroring the QBE backend.  Built with `--linker external` so a
      regression re-surfaces as a hard link failure, and the printed values prove
      the two slots are genuinely independent. }
    procedure TestSameNamedModuleVar_AcrossUnits_ExternalLink_Native;
    { Regression (GH #182 follow-up): a unit's INTERFACE-section array/jumbo-set
      const is compiled to its own .o under the (default) incremental model, and
      a consuming program in a SEPARATE .o references its backing data label
      (__bac_N_Name).  Both backends emitted that label WITHOUT .globl/export —
      it only ever worked when whole-program compilation happened to inline both
      sides into one object.  Under real separate compilation the reference was
      always dangling: "undefined reference to `__bac_1_CTargets'" (arm64: same
      gap, no export directive at all).  The fix exports interface-section
      labels and unit-prefixes them (NewArrayConstLabel) so the mangled name
      also stays unique across separate compiler invocations (e.g. the RTL's
      own object cache), while implementation/program-scope array consts keep
      their existing non-exported, bare-mangled form. }
    procedure TestInterfaceArrayConst_AcrossUnits_Native;
    procedure TestUnitInterfaceGlobals_ItabHalf_Native;
    procedure TestInterfaceJumboSetConst_AcrossUnits_Native;
    { Regression (BUGS.md BUG-004): generic-instance symbols were mangled from
      FOUR inconsistent sources — the instantiating unit's prefix (source
      instantiation), bare (instantiated during .bif import), Sym.OwningUnit
      (name-based codegen refs, poisoned to the re-exporting unit by import),
      and forced-bare (desc-based refs).  A consumer unit compiled in a multi-
      unit --unit-cache process could reference a copy under a prefix nobody
      ever emitted (e.g. Xml_Types_TOrderedDictionary_string_string_SetItem in
      the stdlib TestRunner) — the link succeeded lazily and the loader failed
      at run time with an undefined symbol.  The fix mangles ALL generic-
      instance symbols BARE at every site and emits them as WEAK symbols in
      per-unit mode so any number of objects may carry the (identical) copy and
      the linker dedups.  The scenario: uprovider instantiates TReg<Integer> in
      cache1's process; ureexport carries it as an interface field; a second
      process (cache2) compiles two consumers where the first-compiled one
      inherits the pending instance and the second references it through the
      default-property setter (the name-based path that read the poisoned
      OwningUnit). }
    procedure TestGenericInstance_CrossUnitCache_DefaultPropSetter_Runs;
    { Phase 6 (anonymous methods x generics): a generic class whose method
      body contains a closure literal, exported through the .bif generic-body
      template and monomorphised by a consumer that has no access to the
      source.  Covers the TAnonMethodExpr round-trip inside EncodeBlock and
      the per-instantiation thunk/env regeneration at the import site. }
    procedure TestGenericBodyClosure_RoundTrip_WithoutSource;
    { Colliding generic declarations: generic-instance symbols are mangled
      BARE (no unit prefix) and emitted WEAK so the linker folds the copies
      that multiple units materialise of the SAME instance (the BUG-004
      COMDAT model).  The flip side: two DIFFERENT generics with the same
      base name declared in two different units produce byte-identical
      instance symbols (e.g. TBox_Integer) and the linker would silently
      keep one and drop the other.  The front end cannot represent that
      case either (the template registry is keyed by bare base name), so
      it must be REJECTED with a diagnostic naming both units — at source
      analysis and on the cached-.bif import path alike. }
    procedure TestCollidingGenerics_TwoSourceUnits_Rejected;
    procedure TestCollidingGenerics_CachedIface_Rejected;
    { Colliding generic free routines: cached-.bif path and source path }
    procedure TestCollidingGenericRoutines_CachedIface_Rejected;
    procedure TestCollidingGenericRoutines_FromSource_Rejected;
    { BUG-034: generic functions from units compiled from source, called by
      the units themselves and by the program, in every build mode }
    procedure TestGenericFuncFromSourceUnits_EveryBuildMode;
    { A generic free function exported from a cached unit whose signature
      names a generic class over its type parameter (TPtrBox<T>).  The
      importer resolved the signature like a plain routine's, instantiating
      TPtrBox over a literal T, so the warm build failed with "Unknown type
      '^T' for field in 'TPtrBox<T>'" while the cold build succeeded. }
    procedure TestIncrementalRebuild_GenericFuncSigOverTypeParam_Warm;
    { A unit's `class operator`s survive the cached interface: binary,
      mixed-type, comparison and Negative operators on a record, and an
      operator on a class.  The warm build lost them ("Left operand of '*'
      must be numeric") because the operator flags were not serialised
      (BUG-20261028-operators-lost-on-warm-build). }
    procedure TestIncrementalRebuild_ClassOperators_Warm;
    { A stale unit reached only through implementation-section uses of
      cached units (Prog -> Drv impl-uses Tk impl-uses Arm).  The link-only
      collector printed "recompiling from source" for the stale Arm, then
      neither compiled nor linked it, so the warm build failed with an
      undefined __FieldCleanup.Arm_TArmBackend -- and kept Tk's cached code
      even though a dependency had changed. }
    procedure TestIncrementalRebuild_StaleImplOnlyDep_Warm;
    { The same chain with the leaf's cached object deleted: an impl-only dep
      with source but no object was dropped from the link outright. }
    procedure TestIncrementalRebuild_MissingImplOnlyDepObject_Warm;
    { GH #248: a program that names a type of a unit it does not use (only a
      used unit uses it) is rejected, cold and with the units cached; the
      same program with the unit added to its uses compiles and runs. }
    procedure TestUsesVisibility_TransitiveType_ColdAndWarm;
    { A generic body binds the names of its DECLARING unit's uses, not
      same-named declarations of the program that instantiates it.  The
      program's own Hello/Greet silently replaced the unit's in the instance. }
    procedure TestGenericBody_NotCapturedByConsumer_ColdAndWarm;
    { A generic whose body names an implementation-uses unit of its declaring
      unit, instantiated by a program that uses neither, from source and from
      the cached interface. }
    procedure TestGenericBody_ImplUsesOfDeclaringUnit_Warm;
    { An anonymous method inside a generic body names types of its declaring
      unit's implementation uses, and catches a SysUtils exception; the
      generic is instantiated by a unit the program uses, so from the warm
      cache the PROGRAM instantiates it.  Its body was analysed in the
      instantiating scope: "Unknown type" warm, and from source in a unit
      that did not use SysUtils, "Unknown exception type 'Exception'"
      (BUG-20261119-warm-cache-generic-type-uses, Blaise Canvas UI's
      TBackgroundTask<T>). }
    procedure TestGenericBody_ClosureUsesDeclaringUnit_ColdAndWarm;
    { A literal above High(Int64) is unsigned in an importer's copy of a
      default argument and of a generic body, also from the cache
      (BUG-20261224-uint64-to-float). }
    procedure TestUInt64Literal_StaysUnsigned_ColdAndWarm;
    { set constants of an interface, a class and a generic class read the same
      from the cached unit }
    procedure TestSetConstants_ColdAndWarm;
    { BUG-20261224-body-constant-data, BUG-20261224-cached-body-constants:
      the constants of a routine in a generic, or of a record's method, have
      their data, and with its nested routines they survive the unit cache }
    procedure TestGenericBodyConstants_ColdAndWarm;
    procedure TestSizeOfQualifiedType_OfItsUnit;
    procedure TestSubrangeNamedBounds_ColdAndWarm;
    procedure TestNestedTypesOfSiblings_ColdAndWarm;
    { the program and a unit it uses both emit the instance, which names the
      closure in the unit (BUG-20261225-x86-closure-in-shared-instance) }
    procedure TestClosureInGeneric_InstantiatedInUnitAndProgram;
    { set and array constants of one name in two units, as scalar ones
      (BUG-20261225-same-named-set-array-consts) }
    procedure TestSameNamedConstants_LastUnitWins_ColdAndWarm;
    { an unsigned and a signed constant of one name in two units }
    procedure TestQualifiedConstant_TypeOfItsUnit;
    { a generic's body names a constant or variable of one of two units
      (BUG-20261225-generic-body-unit-qualifier) }
    procedure TestGenericBody_KeepsUnitQualifier;
    { The consumer's type argument shares its name with a type the generic's
      declaring unit can see: the instance must use the CONSUMER's type. }
    procedure TestGenericBody_TypeArgShadowsDeclaringUnitName;
    { A whole-program build (--no-incremental) of two units and a program
      that all use TList<string>: each module carries the instance, and all
      of them landed in one assembly file, which rejected the second copy
      ("duplicate label: TList_string_Grow"). }
    procedure TestWholeProgram_GenericInstanceSharedByUnits;
    { A dependency read from ANOTHER cache on the unit path, with no source
      beside it (a PasBuild module's dependency module), is rebuilt there
      with a bigger record.  The dependent unit in this cache -- direct, and
      through a middle unit -- kept its object compiled against the old
      layout, indexing the array with the old element size. }
    procedure TestIncrementalRebuild_DependencyInOtherCache_Rebuilt;
  end;

implementation

procedure TSepCompileTests.SetUp;
begin
  inherited SetUp();
  { BUG-019: every method in this class compiles with '--unit-path FScratch',
    so a dependency unit (.pas/.bif/.o) written by a PRIOR method into the
    SHARED scratch dir could be resolved instead of this test's own — the
    cause of the rare full-run-only failure of
    TestDuplicateExternalAcrossUnits_Compiles. Give each test its OWN scratch
    subdirectory (keyed on the test method name) so unit resolution only ever
    sees files this test wrote. Non-destructive and race-free — no shared
    directory to clean between tests. }
  SetUpScratch('compiler/target/test-e2e-sepcompile/' + TestName)
end;

function TSepCompileTests.BlaisePath(): string;
var
  ProjectRoot: string;
begin
  ProjectRoot := GetEnvironmentVariable('BLAISE_PROJECT_ROOT');
  if ProjectRoot <> '' then
    Result := IncludeTrailingPathDelimiter(ProjectRoot) + 'compiler/target/blaise'
  else
    Result := ExtractFilePath(ParamStr(0)) + 'blaise'
end;

function TSepCompileTests.RunBlaise(const AArgs: array of string;
                                    out AStdout: string): Int;
var
  Proc:  TProcess;
  I:     Int;
  Chunk: string;
begin
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := BlaisePath();
    for I := 0 to High(AArgs) do
      Proc.Parameters.Add(AArgs[I]);
    Proc.Execute();
    AStdout := '';
    repeat
      Chunk := Proc.ReadOutput();
      AStdout := AStdout + Chunk
    until (Chunk = '') and not Proc.Running;
    Proc.WaitOnExit();
    Result := Proc.ExitCode
  finally
    Proc.Free()
  end
end;

function TSepCompileTests.RunBinary(const AExe: string;
                                    out AStdout: string): Int;
var
  Proc:  TProcess;
  Chunk: string;
begin
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := AExe;
    Proc.Execute();
    AStdout := '';
    repeat
      Chunk := Proc.ReadOutput();
      AStdout := AStdout + Chunk
    until (Chunk = '') and not Proc.Running;
    Proc.WaitOnExit();
    Result := Proc.ExitCode
  finally
    Proc.Free()
  end
end;

procedure TSepCompileTests.TestFreeRoutine_RoundTrip_WithoutSource;
const
  DepSrc =
    '''
    unit MyDep;
    interface
    function Triple(N: Int): Int;
    implementation
    function Triple(N: Int): Int;
    var I: Int;
    begin
      Result := 0;
      for I := 1 to 3 do Result := Result + N
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseMyDep;
    uses MyDep;
    begin
      WriteLn('Triple(7) = ', Triple(7))
    end.
    ''';
var
  DepPas, DepObj, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas  := FScratch + '/MyDep.pas';
  DepObj  := FScratch + '/MyDep.o';
  ProgPas := FScratch + '/use_mydep.pas';
  ProgBin := FScratch + '/use_mydep';

  { Step 1: build the dep into an .o with embedded .blaise.iface. }
  WriteFile(DepPas, DepSrc);
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
  AssertEquals('blaise(MyDep) exit code', 0, Rc);
  AssertTrue('MyDep.o exists', FileExists(DepObj));

  { Step 2: hide the source so the consumer cannot reach it. }
  DeleteFile(DepPas);
  AssertFalse('MyDep.pas hidden', FileExists(DepPas));

  { Step 3: compile the consumer.  The loader's auto-discovery walks
    the unit path looking for a sibling <unit>.o with an embedded
    iface; the call site for Triple is resolved from that iface and
    the .o is linked into the final binary. }
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_mydep) exit code', 0, Rc);
  AssertTrue('use_mydep exists', FileExists(ProgBin));

  { Step 4: run the program. }
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_mydep exit code', 0, Rc);
  AssertEquals('use_mydep stdout', 'Triple(7) = 21' + #10, Captured)
end;

{ BUG-20260919-clonetypedef-generic-record-in-unit.

  A generic RECORD template declared in a unit INTERFACE could not be compiled
  at all — not by either backend, and not by any release binary:

      Compiler error [Exception]: CloneTypeDef: unsupported type def
      TGenericRecordDef

  uAST.CloneTypeDef dispatches per type-def class and had arms for every other
  generic form (TGenericTypeDef, TGenericInterfaceDef, TGenericProcDef) but not
  for TGenericRecordDef, so exporting the unit's interface raised.

  A generic record declared in a PROGRAM always worked, which is what made this
  easy to miss — and it meant the form that library code would naturally use
  was the one form that did not work. }
procedure TSepCompileTests.TestGenericRecord_InUnitInterface_Compiles;
const
  DepSrc =
    '''
    unit GRecUnit;
    interface
    type
      TPair<T> = record
        A, B: T;
        function Sum(): T;
      end;
    implementation
    function TPair<T>.Sum(): T;
    begin
      Result := Self.A + Self.B
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseGRec;
    uses GRecUnit;
    var P: TPair<Int>;
    begin
      P.A := 20;
      P.B := 2;
      WriteLn(P.Sum())
    end.
    ''';
var
  Dir, DepPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir := FScratch + '/grec_unit';
  ForceDirectories(Dir);
  DepPas  := Dir + '/grecunit.pas';
  ProgPas := Dir + '/use_grec.pas';
  ProgBin := Dir + '/use_grec';

  WriteFile(DepPas, DepSrc);
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', Dir], Captured);
  AssertEquals('compile exit code (out: ' + Captured + ')', 0, Rc);

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('run exit code', 0, Rc);
  AssertEquals('stdout', '22' + #10, Captured)
end;

{ The same template reached through the unit's CACHED interface, with the
  source hidden — the .bif must carry a generic record template, not just
  compile one from source. }
procedure TSepCompileTests.TestGenericRecord_InUnitInterface_RoundTrip_WithoutSource;
const
  DepSrc =
    '''
    unit GRecCached;
    interface
    type
      TPair<T> = record
        A, B: T;
        function Sum(): T;
      end;
    implementation
    function TPair<T>.Sum(): T;
    begin
      Result := Self.A + Self.B
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseGRecCached;
    uses GRecCached;
    var P: TPair<Int>;
    begin
      P.A := 30;
      P.B := 3;
      WriteLn(P.Sum())
    end.
    ''';
var
  Dir, DepPas, ProgPas, Bin1, Bin2: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir := FScratch + '/grec_cached';
  ForceDirectories(Dir);
  DepPas  := Dir + '/greccached.pas';
  ProgPas := Dir + '/use_greccached.pas';
  Bin1    := Dir + '/use_greccached1';
  Bin2    := Dir + '/use_greccached2';

  WriteFile(DepPas, DepSrc);
  WriteFile(ProgPas, ProgSrc);

  { Cold: compiles the unit from source and leaves greccached.o beside it. }
  Rc := RunBlaise(['--source', ProgPas, '--output', Bin1,
                   '--unit-path', Dir], Captured);
  AssertEquals('cold compile exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('greccached.o written', FileExists(Dir + '/greccached.o'));
  Rc := RunBinary(Bin1, Captured);
  AssertEquals('cold run exit code', 0, Rc);
  AssertEquals('cold stdout', '33' + #10, Captured);

  { Hide the source: the cached iface is now the only way to reach the
    template, so the .bif must round-trip it. }
  DeleteFile(DepPas);
  AssertTrue('source hidden', not FileExists(DepPas));

  Rc := RunBlaise(['--source', ProgPas, '--output', Bin2,
                   '--unit-path', Dir], Captured);
  AssertEquals('warm compile exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Bin2, Captured);
  AssertEquals('warm run exit code', 0, Rc);
  AssertEquals('warm stdout', '33' + #10, Captured)
end;

procedure TSepCompileTests.TestNestedType_SurvivesIfaceRoundTrip;
const
  DepSrc =
    '''
    unit NestDep;
    interface
    type
      TCfg = class
        type
          TEntry = record
            Key: Int;
            Name: String;
          end;
          TLevel = 1..9;
      public
        Data: TEntry;
        constructor Create(ALevel: TLevel);
      end;
    implementation
    constructor TCfg.Create(ALevel: TLevel);
    begin
      Data.Key := ALevel;
      Data.Name := 'warm';
    end;
    end.
    ''';
  OkSrc =
    '''
    program UseNested;
    uses NestDep;
    var
      c: TCfg;
      e: TCfg.TEntry;
    begin
      c := TCfg.Create(7);
      WriteLn(c.Data.Key);
      WriteLn(c.Data.Name);
      e.Key := 11;
      WriteLn(e.Key)
    end.
    ''';
  BareSrc =
    '''
    program UseBare;
    uses NestDep;
    var
      e: TEntry;
    begin
      e.Key := 1
    end.
    ''';
var
  DepPas, DepObj, OkPas, OkBin, BarePas, BareBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas  := FScratch + '/NestDep.pas';
  DepObj  := FScratch + '/NestDep.o';
  OkPas   := FScratch + '/use_nested.pas';
  OkBin   := FScratch + '/use_nested';
  BarePas := FScratch + '/use_bare.pas';
  BareBin := FScratch + '/use_bare';

  { Step 1: build the dep into an .o with embedded .blaise.iface. }
  WriteFile(DepPas, DepSrc);
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
  AssertEquals('blaise(NestDep) exit code', 0, Rc);
  AssertTrue('NestDep.o exists', FileExists(DepObj));

  { Step 2: hide the source, so the consumer MUST read the cached iface. }
  DeleteFile(DepPas);
  AssertFalse('NestDep.pas hidden', FileExists(DepPas));

  { Step 3: qualified access and the nested-subrange ctor param both still
    work through the cached iface. }
  WriteFile(OkPas, OkSrc);
  Rc := RunBlaise(['--source', OkPas, '--output', OkBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_nested) exit code (output: ' + Captured + ')',
               0, Rc);
  Rc := RunBinary(OkBin, Captured);
  AssertEquals('use_nested exit code', 0, Rc);
  AssertEquals('use_nested stdout', '7' + #10 + 'warm' + #10 + '11' + #10,
               Captured);

  { Step 4: the namespace boundary must survive the round trip too — the
    bare name stays invisible to a consumer. }
  WriteFile(BarePas, BareSrc);
  Rc := RunBlaise(['--source', BarePas, '--output', BareBin,
                   '--unit-path', FScratch], Captured);
  AssertTrue('blaise(use_bare) must fail (got rc=' + IntToStr(Rc) +
             ', output: ' + Captured + ')', Rc <> 0)
end;

procedure TSepCompileTests.TestTopLevelSubrange_SurvivesIfaceRoundTrip;
const
  DepSrc =
    '''
    unit SubDep;
    interface
    type
      TStd = 1..5;
    implementation
    end.
    ''';
  UseSrc =
    '''
    program UseSub;
    uses SubDep;
    var
      a: array[TStd] of Int32;
    begin
      WriteLn(Low(TStd), ' ', High(TStd), ' ', SizeOf(a))
    end.
    ''';
var
  DepPas, DepObj, UsePas, UseBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas := FScratch + '/SubDep.pas';
  DepObj := FScratch + '/SubDep.o';
  UsePas := FScratch + '/use_sub.pas';
  UseBin := FScratch + '/use_sub';

  { Step 1: build the dep into an .o carrying the embedded .blaise.iface. }
  WriteFile(DepPas, DepSrc);
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
  AssertEquals('blaise(SubDep) exit code', 0, Rc);
  AssertTrue('SubDep.o exists', FileExists(DepObj));

  { Step 2: hide the source so the consumer MUST read the cached iface. }
  DeleteFile(DepPas);
  AssertFalse('SubDep.pas hidden', FileExists(DepPas));

  { Step 3: the subrange must still BE a subrange — usable as an array
    index type, with its declared bounds, not the base int's. }
  WriteFile(UsePas, UseSrc);
  Rc := RunBlaise(['--source', UsePas, '--output', UseBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_sub) exit code (output: ' + Captured + ')',
               0, Rc);
  Rc := RunBinary(UseBin, Captured);
  AssertEquals('use_sub exit code', 0, Rc);
  { 1 5 20 — bounds 1..5 and a 5-element Integer array (not 0 255 1024). }
  AssertEquals('use_sub stdout', '1 5 20' + #10, Captured)
end;

procedure TSepCompileTests.TestProcTypeWithGenericParams_SurvivesIfaceRoundTrip;
const
  DepSrc =
    '''
    unit PickDep;
    interface
    uses
      functional, generics.collections;
    type
      TChoice = class
      public
        Name: string;
      end;
      TPickLoader = reference to procedure(const AFor: string; ADone: TAction<TChoice>);
      TPickFrom = reference to function(AList: TList<TChoice>): TList<TChoice>;
      TPanel = class
      private
        FPick: TPickLoader;
        FFrom: TPickFrom;
      public
        procedure Go();
        property PickLoader: TPickLoader read FPick write FPick;
        property PickFrom: TPickFrom read FFrom write FFrom;
      end;
    implementation
    procedure TPanel.Go();
    var
      L: TList<TChoice>;
    begin
      FPick('1.21', procedure(AChoice: TChoice) begin WriteLn('chosen ', AChoice.Name); end);
      L := TList<TChoice>.Create();
      L.Add(TChoice.Create());
      WriteLn('kept ', FFrom(L).Count);
    end;
    end.
    ''';
  UseSrc =
    '''
    program UsePick;
    uses functional, generics.collections, PickDep;
    var
      P: TPanel;
    begin
      P := TPanel.Create();
      P.PickLoader := procedure(const AFor: string; ADone: TAction<TChoice>)
        var C: TChoice;
        begin
          C := TChoice.Create();
          C.Name := 'fabric for ' + AFor;
          ADone(C);
        end;
      P.PickFrom := function(AList: TList<TChoice>): TList<TChoice>
        begin
          Result := AList;
        end;
      P.Go()
    end.
    ''';
var
  DepPas, DepObj, UsePas, UseBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas := FScratch + '/PickDep.pas';
  DepObj := FScratch + '/PickDep.o';
  UsePas := FScratch + '/use_pick.pas';
  UseBin := FScratch + '/use_pick';

  { the dep becomes an .o carrying its interface; its source is hidden so
    the program must read that interface }
  WriteFile(DepPas, DepSrc);
  { functional and generics.collections are stdlib units: name the path,
    as the other stdlib-using tests here do, rather than rely on a
    blaise.cfg (the FreeBSD guest has none) }
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                  Captured);
  AssertEquals('blaise(PickDep) exit code (output: ' + Captured + ')', 0, Rc);
  AssertTrue('PickDep.o exists', FileExists(DepObj));
  DeleteFile(DepPas);

  WriteFile(UsePas, UseSrc);
  Rc := RunBlaise(['--source', UsePas, '--output', UseBin,
                   '--unit-path', FScratch,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                  Captured);
  AssertEquals('blaise(use_pick) exit code (output: ' + Captured + ')',
               0, Rc);
  Rc := RunBinary(UseBin, Captured);
  AssertEquals('use_pick exit code', 0, Rc);
  AssertEquals('use_pick stdout', 'chosen fabric for 1.21' + #10 + 'kept 1' + #10,
    Captured)
end;

procedure TSepCompileTests.TestTopLevelEnumSubrange_SurvivesIfaceRoundTrip;
const
  DepSrc =
    '''
    unit ESubDep;
    interface
    type
      TE = (eA, eB, eC, eD);
      TMid = eB..eC;
    implementation
    end.
    ''';
  UseSrc =
    '''
    program UseESub;
    uses ESubDep;
    var
      m: TMid;
      a: array[TMid] of Int32;
    begin
      m := eC;
      WriteLn(Ord(m), ' ', Ord(Low(TMid)), ' ', Ord(High(TMid)), ' ', SizeOf(a))
    end.
    ''';
var
  DepPas, DepObj, UsePas, UseBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas := FScratch + '/ESubDep.pas';
  DepObj := FScratch + '/ESubDep.o';
  UsePas := FScratch + '/use_esub.pas';
  UseBin := FScratch + '/use_esub';

  { Step 1: build the dep into an .o carrying the embedded .blaise.iface. }
  WriteFile(DepPas, DepSrc);
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
  AssertEquals('blaise(ESubDep) exit code', 0, Rc);
  AssertTrue('ESubDep.o exists', FileExists(DepObj));

  { Step 2: hide the source so the consumer MUST read the cached iface. }
  DeleteFile(DepPas);
  AssertFalse('ESubDep.pas hidden', FileExists(DepPas));

  { Step 3: the enum subrange must survive as an enum subrange — assignable
    from a base member, usable as an array index, with its declared ordinal
    bounds.  Before the fix this failed at compile with
    "Type alias TMid = : base not found". }
  WriteFile(UsePas, UseSrc);
  Rc := RunBlaise(['--source', UsePas, '--output', UseBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_esub) exit code (output: ' + Captured + ')',
               0, Rc);
  Rc := RunBinary(UseBin, Captured);
  AssertEquals('use_esub exit code', 0, Rc);
  { eC=2, bounds 1..2, and a 2-element Integer array. }
  AssertEquals('use_esub stdout', '2 1 2 8' + #10, Captured)
end;

procedure TSepCompileTests.TestClassConstVisibility_SurvivesIfaceRoundTrip;
const
  DepSrc =
    '''
    unit VisDep;
    interface
    type
      TLib = class
      strict private
        const Hidden = 99;
        static var Slot: Int;
      private
        static var Count: Int;
      public
        const Shown = 1;
      end;
      TRec = record
        X: Int;
      private
        const Hidden: array[0..1] of Int = (7, 8);
      end;
    function Lib(): TLib;
    implementation
    function Lib(): TLib;
    begin
      Result := TLib.Create()
    end;
    end.
    ''';
  OkSrc =
    '''
    program UseShown;
    uses VisDep;
    begin
      WriteLn(TLib.Shown)
    end.
    ''';
  BadSrc =
    '''
    program UseHidden;
    uses VisDep;
    type
      TSub = class(TLib) end;
    var
      O: TLib;
      S: TSub;
      R: TRec;
    begin
      O := Lib();
    ''';
  { by the type's name, through an instance, through an expression }
  Bad: array[0..10] of string = ('WriteLn(TLib.Hidden)', 'WriteLn(O.Hidden)',
    'WriteLn(Lib().Hidden)', 'WriteLn(TRec.Hidden[0])',
    'WriteLn(R.Hidden[1])', 'TLib.Slot := 1', 'TLib.Count := 1',
    'WriteLn(TLib.Count)', 'WriteLn(TSub.Hidden)', 'WriteLn(S.Hidden)',
    'TSub.Count := 1');
var
  DepPas, DepObj, OkPas, OkBin, BadPas, BadBin: string;
  Captured: string;
  Rc, I: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas := FScratch + '/VisDep.pas';
  DepObj := FScratch + '/VisDep.o';
  OkPas  := FScratch + '/use_shown.pas';
  OkBin  := FScratch + '/use_shown';
  BadPas := FScratch + '/use_hidden.pas';
  BadBin := FScratch + '/use_hidden';

  { Step 1: build the dep into an .o with embedded .blaise.iface. }
  WriteFile(DepPas, DepSrc);
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
  AssertEquals('blaise(VisDep) exit code', 0, Rc);
  AssertTrue('VisDep.o exists', FileExists(DepObj));

  { Step 2: hide the source, so the consumers MUST read the cached iface. }
  DeleteFile(DepPas);
  AssertFalse('VisDep.pas hidden', FileExists(DepPas));

  { Step 3: the public const still resolves through the cached iface. }
  WriteFile(OkPas, OkSrc);
  Rc := RunBlaise(['--source', OkPas, '--output', OkBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_shown) exit code', 0, Rc);
  Rc := RunBinary(OkBin, Captured);
  AssertEquals('use_shown exit code', 0, Rc);
  AssertEquals('use_shown stdout', '1' + #10, Captured);

  { Step 4: the strict-private const must STILL be rejected.  Before the fix
    this compiled cleanly and printed 99. }
  for I := 0 to 10 do
  begin
    WriteFile(BadPas, BadSrc + Bad[I] + #10 + 'end.' + #10);
    Rc := RunBlaise(['--source', BadPas, '--output', BadBin,
                     '--unit-path', FScratch], Captured);
    AssertTrue(Bad[I] + ' must fail (got rc=' + IntToStr(Rc) +
               ', output: ' + Captured + ')', Rc <> 0);
    AssertTrue(Bad[I] + ': error names the inaccessible member (got: ' +
               Captured + ')', Pos('not accessible', Captured) >= 0)
  end
end;

procedure TSepCompileTests.TestGenericBody_PrivateMembersOfItsUnit_Visible;
const
  DepSrc =
    '''
    unit GenPriv;
    interface
    type
      TQ = class
      private
        F: Int;
        const C = 4;
        type
          TP = record A: Int; end;
        procedure Bump();
      end;
      TBox<T> = class
        Held: TQ.TP;
        function Get(X: T): Int;
      end;
    function G<T>(X: T): Int;
    implementation
    procedure TQ.Bump();
    begin
      Self.F := Self.F + 1
    end;
    function TBox<T>.Get(X: T): Int;
    var
      Q: TQ;
    begin
      Q := TQ.Create();
      Q.Bump();
      Self.Held.A := Q.F + TQ.C;
      Result := Self.Held.A
    end;
    function G<T>(X: T): Int;
    var
      Q: TQ;
      W: TQ.TP;
    begin
      Q := TQ.Create();
      Q.F := 2;
      W.A := Q.F + TQ.C;
      Result := W.A
    end;
    end.
    ''';
  AppSrc =
    '''
    program UseGenPriv;
    uses GenPriv;
    begin
      WriteLn(G<Int>(1));
      WriteLn(TBox<string>.Create().Get('a'))
    end.
    ''';
var
  DepPas, DepObj, AppPas, AppBin, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  DepPas := FScratch + '/GenPriv.pas';
  DepObj := FScratch + '/GenPriv.o';
  AppPas := FScratch + '/use_genpriv.pas';
  AppBin := FScratch + '/use_genpriv';
  WriteFile(DepPas, DepSrc);
  WriteFile(AppPas, AppSrc);
  { pass 0 compiles the unit from source with the program; pass 1 reads
    its cached interface, the source hidden }
  for Pass := 0 to 1 do
  begin
    if Pass = 1 then
    begin
      Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
      AssertEquals('blaise(GenPriv) exit code (out: ' + Captured + ')', 0,
        Rc);
      DeleteFile(DepPas);
    end;
    Rc := RunBlaise(['--source', AppPas, '--output', AppBin,
                     '--unit-path', FScratch], Captured);
    AssertEquals(IntToStr(Pass) + ': blaise(use_genpriv) exit code (out: ' +
      Captured + ')', 0, Rc);
    Rc := RunBinary(AppBin, Captured);
    AssertEquals(IntToStr(Pass) + ': use_genpriv stdout', '6' + #10 + '5' +
      #10, Captured);
  end;
end;

procedure TSepCompileTests.TestGenericClass_OwnPrivateFields_AcrossUnits;
const
  DepSrc =
    '''
    unit gen.chan;
    interface
    type
      TChan<T> = class
      private
        FMtx: array[0..3] of Byte;
        FBuf: array of T;
        FCount: Int;
      public
        constructor Create();
        procedure Send(const AValue: T);
        function Last(): T;
        property Count: Int read FCount;
      end;
    function Peek<T>(X: T): Int;
    implementation
    constructor TChan<T>.Create();
    begin
      PByte(@Self.FMtx[0])^ := 7;
      SetLength(Self.FBuf, 4)
    end;
    procedure TChan<T>.Send(const AValue: T);
    begin
      Self.FBuf[FCount] := AValue;
      Inc(FCount, Self.FMtx[0] - 6)
    end;
    function TChan<T>.Last(): T;
    begin
      Result := FBuf[Self.FCount - 1]
    end;
    function Peek<T>(X: T): Int;
    begin
      Result := X.F
    end;
    end.
    ''';
  MidSrc =
    '''
    unit gen.mid;
    interface
    function Mid(): Int64;
    implementation
    uses gen.chan;
    function Mid(): Int64;
    var
      C: TChan<Int64>;
    begin
      C := TChan<Int64>.Create();
      C.Send(5);
      C.Send(6);
      Result := C.Last() * 10 + C.Count
    end;
    end.
    ''';
  AppSrc =
    '''
    program usechan;
    uses gen.chan, gen.mid;
    var
      C: TChan<string>;
    begin
      WriteLn(Mid());
      C := TChan<string>.Create();
      C.Send('a');
      WriteLn(C.Last(), C.Count)
    end.
    ''';
  BadSrc =
    '''
    program badchan;
    uses gen.chan;
    type
      TMine = class
      private
        F: Int;
      end;
    begin
      WriteLn(Peek<TMine>(TMine.Create()))
    end.
    ''';
var
  DepPas, DepObj, MidPas, MidObj, AppPas, BadPas, Bin, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  DepPas := FScratch + '/gen.chan.pas';
  DepObj := FScratch + '/gen.chan.o';
  MidPas := FScratch + '/gen.mid.pas';
  MidObj := FScratch + '/gen.mid.o';
  AppPas := FScratch + '/usechan.pas';
  BadPas := FScratch + '/badchan.pas';
  Bin := FScratch + '/usechan';
  WriteFile(DepPas, DepSrc);
  WriteFile(MidPas, MidSrc);
  WriteFile(AppPas, AppSrc);
  WriteFile(BadPas, BadSrc);
  { pass 0 compiles the units from source with the program; pass 1 reads
    their cached interfaces, the sources hidden }
  for Pass := 0 to 1 do
  begin
    if Pass = 1 then
    begin
      Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
      AssertEquals('blaise(gen.chan) (out: ' + Captured + ')', 0, Rc);
      DeleteFile(DepPas);
      Rc := RunBlaise(['--source', MidPas, '--output', MidObj,
                       '--unit-path', FScratch], Captured);
      AssertEquals('blaise(gen.mid) (out: ' + Captured + ')', 0, Rc);
      DeleteFile(MidPas);
    end;
    Rc := RunBlaise(['--source', AppPas, '--output', Bin,
                     '--unit-path', FScratch], Captured);
    AssertEquals(IntToStr(Pass) + ': blaise(usechan) (out: ' + Captured + ')',
      0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(IntToStr(Pass) + ': usechan stdout', '62' + #10 + 'a1' + #10,
      Captured);
    Rc := RunBlaise(['--source', BadPas, '--output', Bin,
                     '--unit-path', FScratch], Captured);
    AssertTrue(IntToStr(Pass) + ': badchan refused (out: ' + Captured + ')',
      (Rc <> 0) and (Pos('''F'' is not accessible from here', Captured) >= 0));
  end;
end;

procedure TSepCompileTests.TestHiddenNestedType_NamedAfterInferred_Rejected;
const
  DepSrc =
    '''
    unit hidinf;
    interface
    type
      TOwn = class
      private
        type TP = record B: Int; end;
      public
        function Get(): TP;
      end;
    implementation
    function TOwn.Get(): TP;
    begin
      Result.B := 5
    end;
    end.
    ''';
  Head = 'program useinf; uses hidinf; ' +
    'function Same<T>(X: T): T; begin Result := X end; var O: TOwn; ' +
    'begin O := TOwn.Create(); WriteLn(Same(O.Get()).B); ';
var
  AppPas, AppBin, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  AppPas := FScratch + '/useinf.pas';
  AppBin := FScratch + '/useinf';
  WriteFile(FScratch + '/hidinf.pas', DepSrc);
  WriteFile(AppPas, Head + 'end.');
  Rc := RunBlaise(['--source', AppPas, '--output', AppBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('inferred (out: ' + Captured + ')', 0, Rc);
  WriteFile(AppPas, Head + 'WriteLn(Same<TOwn.TP>(O.Get()).B) end.');
  Rc := RunBlaise(['--source', AppPas, '--output', AppBin,
                   '--unit-path', FScratch], Captured);
  AssertTrue('named: refused', Rc <> 0);
  AssertTrue('named: ' + Captured,
    StrPos('''TOwn.TP'' is not accessible from here', Captured) >= 0);
end;

procedure TSepCompileTests.AssertFromSourceAndCache(const AUnit, AUnitSrc,
  AProg, AProgSrc, AWant: string;
  const AUnit2: string; const AUnit2Src: string);
var
  Unit2, UnitPas, UnitObj, ProgPas, ProgBin, Captured, Tag: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  UnitPas := FScratch + '/' + AUnit + '.pas';
  UnitObj := FScratch + '/' + AUnit + '.o';
  ProgPas := FScratch + '/' + AProg + '.pas';
  ProgBin := FScratch + '/' + AProg;
  DeleteFile(UnitObj);
  WriteFile(UnitPas, AUnitSrc);
  WriteFile(ProgPas, AProgSrc);
  { a second unit, which may use the first }
  Unit2 := FScratch + '/' + AUnit2;
  if AUnit2 <> '' then
  begin
    DeleteFile(Unit2 + '.o');
    WriteFile(Unit2 + '.pas', AUnit2Src);
  end;
  { some units use the stdlib: name it, as a host without a configured one
    needs }
  for Pass := 0 to 1 do
  begin
    Tag := AUnit + ' pass ' + IntToStr(Pass);
    if Pass = 1 then
    begin
      Rc := RunBlaise(['--source', UnitPas, '--output', UnitObj,
                       '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
      AssertEquals(Tag + ' unit (out: ' + Captured + ')', 0, Rc);
      if AUnit2 <> '' then
      begin
        Rc := RunBlaise(['--source', Unit2 + '.pas', '--output', Unit2 + '.o',
                         '--unit-path', FScratch,
                         '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
        AssertEquals(Tag + ' second unit (out: ' + Captured + ')', 0, Rc);
        DeleteFile(Unit2 + '.pas');
      end;
      DeleteFile(UnitPas);
    end;
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-path', FScratch,
                     '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
    AssertEquals(Tag + ' (out: ' + Captured + ')', 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Tag, AWant, Captured);
  end;
end;

procedure TSepCompileTests.TestNestedTypeHidesUnitType_FromCache;
const
  UnitSrc =
    '''
    unit ue1;
    interface
    type
      TS = record A: Int8; end;
      TB = Int8;
      TC = class
       public
        type TS = record A, B: Int64; end;
        type TB = 0..300;
        const Z = SizeOf(TS); H = High(TB);
        var F: TS; G: array[0..1] of TS; D: array of TB; E: ^TS; B: TB;
        static var V: TS;
        function P(const X: TS; Y: TB = 5): TS;
        property Q: TS read F write F;
      end;
      TR = record
        type TS = record A, B, C: Int64; end;
        var F: TS;
        function M(X: TS): Int;
      end;
      TD = class(TC)
       public
        var K: TS; L: TB;
        procedure R(out X: TS);
      end;
      TZ = record F: TS; end;
    function Free1(X: TS): Int;
    implementation
    function TC.P(const X: TS; Y: TB): TS; begin Result.A := X.B + Y; Result.B := Z end;
    function TR.M(X: TS): Int; begin Result := SizeOf(X) end;
    procedure TD.R(out X: TS); begin X.A := 1; X.B := 2 end;
    function Free1(X: TS): Int; begin Result := SizeOf(X) end;
    end.
    ''';
  ProgSrc =
    '''
    program ue1p;
    uses ue1;
    type
      TX = class(TD)
        function Go(): Int;
      end;
    function TX.Go(): Int; var V: TS; W: TB; begin P(F); R(V); W := 300; Result := SizeOf(V) * 1000 + V.B + W end;
    var C: TD; S: TC.TS; T: ue1.TS; R: TR; U: TR.TS; Y: TZ;
    begin
      C := TD.Create();
      C.F.B := 4; SetLength(C.D, 1); C.D[0] := 299; C.B := 298;
      S := C.P(C.F); TC.V := S;
      WriteLn(S.A, ' ', S.B, ' ', SizeOf(C.F), ' ', SizeOf(C.G), ' ', SizeOf(C.D[0]), ' ', SizeOf(C.K), ' ', SizeOf(C.L), ' ', SizeOf(TC.V), ' ', TC.Z, ' ', TC.H);
      C.R(S); C.Q := S; WriteLn(C.Q.B, C.F.B, ' ', SizeOf(T), ' ', Free1(T), ' ', SizeOf(R.F), ' ', R.M(U), ' ', SizeOf(Y));
      WriteLn(TX.Create().Go(), ' ', C.D[0], ' ', C.B)
    end.
    ''';
begin
  AssertFromSourceAndCache('ue1', UnitSrc, 'ue1p', ProgSrc,
    '9 16 16 32 2 16 2 16 16 300' + #10 + '22 1 1 24 24 1' + #10 +
    '16302 299 298' + #10);
end;

procedure TSepCompileTests.TestNestedTypeInClosure_FromCache;
const
  UnitSrc =
    '''
    unit k7;
    interface
    type
      TS = record X, Y, Z: Int64; end;
      TBar = class
       public
        type TS = record X: Int64; end;
        procedure Go;
      end;
    implementation
    procedure TBar.Go;
    var P: reference to procedure(A: TS); V: TS;
    begin
      P := procedure(A: TS) begin WriteLn('p ', SizeOf(A)) end;
      P(V);
    end;
    end.
    ''';
  ProgSrc =
    '''
    program k7p;
    uses k7;
    begin
      TBar.Create().Go();
    end.
    ''';
begin
  AssertFromSourceAndCache('k7', UnitSrc, 'k7p', ProgSrc,
    'p 8' + #10);
end;

procedure TSepCompileTests.TestNestedTypeInGenericMethod_FromCache;
const
  UnitSrc =
    '''
    unit k6u;
    interface
    type
      TS = record X, Y, Z: Int64; end;
      TFoo = class
        type TS = record X: Int64; end;
       public
        F: TS;
        procedure Put<T>(V: T);
        procedure Go;
      end;
    implementation
    procedure TFoo.Put<T>(V: T);
    var L: TS;
    begin
      L.X := 7; F := L;
    end;
    procedure TFoo.Go;
    begin
      Put<Int>(1); WriteLn(F.X);
    end;
    end.
    ''';
  ProgSrc =
    '''
    program k6p;
    uses k6u;
    begin
      TFoo.Create().Go();
    end.
    ''';
begin
  AssertFromSourceAndCache('k6u', UnitSrc, 'k6p', ProgSrc,
    '7' + #10);
end;

procedure TSepCompileTests.TestOverrideOfOverload_FromCache;
const
  UnitSrc =
    '''
    unit uo1;
    interface
    type
      TR = record A, B: Int64; end;
      TK = class
        function F(V: Int): Int; overload; virtual;
        function F(V: TR): Int; overload; virtual;
        function F(V: string): Int; overload; virtual;
      end;
    implementation
    function TK.F(V: Int): Int; begin Result := 1 end;
    function TK.F(V: TR): Int; begin Result := 2 end;
    function TK.F(V: string): Int; begin Result := 3 end;
    end.
    ''';
  ProgSrc =
    '''
    program uo1p;
    uses uo1;
    type TL = class(TK) function F(V: string): Int; overload; override; function F(V: TR): Int; overload; override; end;
    function TL.F(V: string): Int; begin Result := 30 end;
    function TL.F(V: TR): Int; begin Result := 20 end;
    var K: TK; R: TR;
    begin K := TL.Create(); WriteLn(K.F(1), ' ', K.F('a'), ' ', K.F(R)) end.
    ''';
begin
  AssertFromSourceAndCache('uo1', UnitSrc, 'uo1p', ProgSrc,
    '1 30 20' + #10);
end;

procedure TSepCompileTests.TestInterfaceMethodByOverload_FromCache;
const
  UnitSrc =
    '''
    unit ui1;
    interface
    type
      TR = record A, B: Int64; end;
      IA = interface
        procedure P(const A: string);
        function F(V: TR; var N: Int): Int;
        procedure O(const A: array of Int);
      end;
      IG<T> = interface function Get(V: T): T; end;
      TK = class(TObject, IA)
        procedure P(const A: string); overload;
        procedure P(A: Int); overload;
        function F(V: Int; var N: Int): Int; overload; virtual;
        function F(V: TR; var N: Int): Int; overload; virtual;
        procedure O(A: Int); overload;
        procedure O(const A: array of Int); overload;
      end;
      TG<T> = class(TObject, IG<T>)
        function Get(V: Pointer): T; overload;
        function Get(V: T): T; overload;
      end;
    implementation
    procedure TK.P(const A: string); begin WriteLn('s', A) end;
    procedure TK.P(A: Int); begin WriteLn('i', A) end;
    function TK.F(V: Int; var N: Int): Int; begin Result := -1 end;
    function TK.F(V: TR; var N: Int): Int; begin Inc(N); Result := V.A + V.B end;
    procedure TK.O(A: Int); begin WriteLn('no') end;
    procedure TK.O(const A: array of Int); begin WriteLn('o', Length(A)) end;
    function TG<T>.Get(V: Pointer): T; begin WriteLn('ptr') end;
    function TG<T>.Get(V: T): T; begin Result := V end;
    end.
    ''';
  ProgSrc =
    '''
    program ui1p;
    uses ui1;
    type
      TL = class(TK) function F(V: TR; var N: Int): Int; overload; override; end;
      TM = class(TK, IA) end;
    function TL.F(V: TR; var N: Int): Int; begin N := N + 10; Result := 100 end;
    procedure Try1(X: IA);
    var R: TR; N: Int;
    begin
      R.A := 3; R.B := 4; N := 0;
      X.P('x'); Write(X.F(R, N), ' '); WriteLn(N); X.O([1, 2, 3])
    end;
    var G: IG<string>; H: IG<TR>; R: TR; K: TK;
    begin
      Try1(TK.Create()); Try1(TL.Create()); Try1(TM.Create());
      K := TL.Create(); Try1(K);
      G := TG<string>.Create(); WriteLn(G.Get('q'));
      R.B := 8; H := TG<TR>.Create(); WriteLn(H.Get(R).B)
    end.
    ''';
begin
  AssertFromSourceAndCache('ui1', UnitSrc, 'ui1p', ProgSrc,
    'sx' + #10 +
    '7 1' + #10 +
    'o3' + #10 +
    'sx' + #10 +
    '100 10' + #10 +
    'o3' + #10 +
    'sx' + #10 +
    '7 1' + #10 +
    'o3' + #10 +
    'sx' + #10 +
    '100 10' + #10 +
    'o3' + #10 +
    'q' + #10 +
    '8' + #10);
end;

procedure TSepCompileTests.TestInterfaceTypesOfItsUnit_FromCache;
const
  UnitSrc =
    '''
    unit ur1;
    interface
    uses Generics.Collections;
    type
      TS = record A, B: Int64; end;
      IGet = interface
        function Rec(A: Int): TS;
        function Lst(): TList<TS>;
        function Sum(const A: array of TS): Int;
      end;
      TGet = class(TObject, IGet)
        function Rec(A: Int): TS;
        function Lst(): TList<TS>;
        function Sum(const A: array of TS): Int;
      end;
    implementation
    function TGet.Rec(A: Int): TS; begin Result.A := A; Result.B := A * 2 end;
    function TGet.Lst(): TList<TS>; begin Result := TList<TS>.Create(); Result.Add(Self.Rec(4)); Result.Add(Self.Rec(5)) end;
    function TGet.Sum(const A: array of TS): Int; var I: Int; begin Result := 0; for I := 0 to High(A) do Result := Result + A[I].B end;
    end.
    ''';
  ProgSrc =
    '''
    program ur1p;
    uses ur1;
    type TS = record Q: Int8; end;
    var X: IGet; Y: ur1.TS; Z: array[0..1] of ur1.TS;
    begin
      X := TGet.Create();
      WriteLn(X.Rec(3).B, ' ', SizeOf(TS));
      Y := X.Rec(6); WriteLn(Y.A, ' ', Y.B);
      WriteLn(X.Lst().Count, ' ', X.Lst()[1].B);
      Z[0] := X.Rec(1); Z[1] := X.Rec(2); WriteLn(X.Sum(Z))
    end.
    ''';
begin
  AssertFromSourceAndCache('ur1', UnitSrc, 'ur1p', ProgSrc,
    '6 1' + #10 +
    '6 12' + #10 +
    '2 10' + #10 +
    '6' + #10);
end;

procedure TSepCompileTests.TestInterfaceImplementedFromOtherUnit_FromCache;
const
  UnitSrc =
    '''
    unit uB3;
    interface
    type
      TS = record X, Y, Z: Int64; end;
      IDo = interface
        function F(A: Int): TS;
        procedure Go;
      end;
    procedure Use(D: IDo);
    implementation
    procedure Use(D: IDo); begin D.Go(); WriteLn(D.F(3).Z) end;
    end.
    ''';
  ProgSrc =
    '''
    program B3p;
    uses uB3;
    type
      TS = record Q: Byte; end;
      TK = class(TObject, IDo)
        function F(A: Int): uB3.TS;
        procedure Go;
      end;
    function TK.F(A: Int): uB3.TS; begin Result.Z := A end;
    procedure TK.Go; begin WriteLn('go') end;
    begin Use(TK.Create()) end.
    ''';
begin
  AssertFromSourceAndCache('uB3', UnitSrc, 'B3p', ProgSrc,
    'go' + #10 +
    '3' + #10);
end;

procedure TSepCompileTests.TestInstanceNamesItsGenericsTypes_FromCache;
const
  UnitSrc =
    '''
    unit uf2;
    interface
    uses Generics.Collections;
    type
      TS = record X, Y, Z: Int64; end;
      IGen<T> = interface
        function F(A: T; B: TS): T;
        function L(A: TList<T>): TList<TS>;
      end;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program f2p;
    uses Generics.Collections, uf2;
    type
      TS = record Q: Byte; end;
      US = uf2.TS;
      TG = class(TObject, IGen<TS>)
        function F(A: TS; B: US): TS;
        function L(A: TList<TS>): TList<US>;
      end;
    function TG.F(A: TS; B: US): TS; begin Result := A end;
    function TG.L(A: TList<TS>): TList<US>; begin Result := nil end;
    begin WriteLn('ok') end.
    ''';
begin
  AssertFromSourceAndCache('uf2', UnitSrc, 'f2p', ProgSrc,
    'ok' + #10);
end;

procedure TSepCompileTests.TestInterfaceMethodByGenericOverload_FromCache;
const
  UnitSrc =
    '''
    unit uT;
    interface
    uses Generics.Collections;
    type
      TS = record X: Byte; end;
      IZ = interface procedure Z(A: TList<TS>); end;
      TRoot = class(TObject, IZ)
       public
        procedure Z(A: TList<TS>); overload;
        procedure Z(A: TList<Int>); overload;
      end;
    procedure Go(X: IZ);
    implementation
    procedure TRoot.Z(A: TList<Int>); begin WriteLn('Int') end;
    procedure TRoot.Z(A: TList<TS>); begin WriteLn('TS') end;
    procedure Go(X: IZ); begin X.Z(nil) end;
    end.
    ''';
  ProgSrc =
    '''
    program S4p;
    uses uT;
    type TQ = class(TRoot) end;
    begin Go(TRoot.Create()); Go(TQ.Create()) end.
    ''';
begin
  AssertFromSourceAndCache('uT', UnitSrc, 'S4p', ProgSrc,
    'TS' + #10 +
    'TS' + #10);
end;

procedure TSepCompileTests.TestVirtualOverloadAsAccessor_FromCache;
const
  UnitSrc =
    '''
    unit uX;
    interface
    type
      TA = class
       public
        function GI(I: Int): Int; overload; virtual;
        property It[I: Int]: Int read GI;
      end;
    implementation
    function TA.GI(I: Int): Int; begin Result := 70 end;
    end.
    ''';
  ProgSrc =
    '''
    program X1p;
    uses uX;
    var A: TA;
    begin A := TA.Create(); WriteLn(A.It[1]) end.
    ''';
begin
  AssertFromSourceAndCache('uX', UnitSrc, 'X1p', ProgSrc,
    '70' + #10);
end;

procedure TSepCompileTests.TestInterfaceTypesTwoUnits_FromCache;
const
  UnitSrc =
    '''
    unit uK1;
    interface
    uses Generics.Collections;
    type
      TS = record X, Y, Z: Int64; end;
      IRoot = interface procedure P(A: TList<TS>); end;
    procedure Go(X: IRoot);
    implementation
    procedure Go(X: IRoot); begin X.P(nil) end;
    end.
    ''';
  Unit2Src =
    '''
    unit uK2;
    interface
    uses Generics.Collections, uK1;
    type
      TS = record B: Byte; end;
      TImp = class(TObject, IRoot)
       public
        procedure P(A: TList<TS>); overload;
        procedure P(A: TList<uK1.TS>); overload;
      end;
    implementation
    procedure TImp.P(A: TList<TS>); begin WriteLn('wrong') end;
    procedure TImp.P(A: TList<uK1.TS>); begin WriteLn('right') end;
    end.
    ''';
  ProgSrc =
    '''
    program K1p;
    uses uK1, uK2;
    type TQ = class(TImp) end;
    begin Go(TImp.Create()); Go(TQ.Create()) end.
    ''';
begin
  AssertFromSourceAndCache('uK1', UnitSrc, 'K1p', ProgSrc,
    'right' + #10 +
    'right' + #10, 'uK2', Unit2Src);
end;

procedure TSepCompileTests.TestInterfaceParentOtherUnit_FromCache;
const
  UnitSrc =
    '''
    unit uj1;
    interface
    type
      TS = record X, Y, Z: Int64; end;
      IRoot = interface function R: TS; procedure P(A: TS); end;
    implementation
    end.
    ''';
  Unit2Src =
    '''
    unit uj2;
    interface
    uses uj1;
    type
      TS = record B: Byte; end;
      IMid = interface(IRoot) function M: TS; end;
      TImp = class(TObject, IMid)
       public
        function R: uj1.TS; procedure P(A: uj1.TS); function M: TS;
      end;
    function Mk: IMid;
    implementation
    function TImp.R: uj1.TS; begin Result.Z := 1 end;
    procedure TImp.P(A: uj1.TS); begin WriteLn('p', A.Z) end;
    function TImp.M: TS; begin Result.B := 2 end;
    function Mk: IMid; begin Result := TImp.Create() end;
    end.
    ''';
  ProgSrc =
    '''
    program uj5p;
    uses uj2, uj1;
    type TQ = class(TObject, IMid) function R: uj1.TS; procedure P(A: uj1.TS); function M: uj2.TS; end;
    function TQ.R: uj1.TS; begin Result.Z := 7 end;
    procedure TQ.P(A: uj1.TS); begin WriteLn('q', A.Z) end;
    function TQ.M: uj2.TS; begin Result.B := 8 end;
    var X: IMid; S: uj1.TS;
    begin X := TQ.Create(); S := X.R(); X.P(S); WriteLn(S.Z) end.
    ''';
begin
  AssertFromSourceAndCache('uj1', UnitSrc, 'uj5p', ProgSrc,
    'q7' + #10 +
    '7' + #10, 'uj2', Unit2Src);
end;

procedure TSepCompileTests.TestInstanceMadeByCachedUnit_FromCache;
const
  UnitSrc =
    '''
    unit wv1;
    interface
    type
      TS = record A, B, C, D: Int64; end;
      IG<T> = interface
        function M: TS;
        procedure P(A: TS);
        procedure Q(A: T);
        procedure O(const A: array of TS);
        procedure OT(const A: array of T);
      end;
    implementation
    end.
    ''';
  Unit2Src =
    '''
    unit wv2;
    interface
    uses wv1;
    type
      TS = record X: Byte; end;
      TK = class(IG<TS>)
        function M: wv1.TS;
        procedure P(A: wv1.TS);
        procedure Q(A: TS);
        procedure O(const A: array of wv1.TS);
        procedure OT(const A: array of TS);
      end;
    implementation
    function TK.M: wv1.TS; begin Result.A := -1; Result.B := -1; Result.C := -1; Result.D := -1 end;
    procedure TK.P(A: wv1.TS); begin WriteLn('P', A.D) end;
    procedure TK.Q(A: TS); begin WriteLn('Q', A.X) end;
    procedure TK.O(const A: array of wv1.TS); begin WriteLn('O', A[0].D) end;
    procedure TK.OT(const A: array of TS); begin WriteLn('OT', A[1].X) end;
    end.
    ''';
  ProgSrc =
    '''
    program wv3p; uses wv1, wv2;
    var S: wv1.TS; T: wv2.TS; G: IG<TS>;
    begin S.D := 5; T.X := 6; G := TK.Create(); G.P(S); G.Q(T); G.O([S]); G.OT([T, T]); WriteLn(G.M().D) end.
    ''';
begin
  AssertFromSourceAndCache('wv1', UnitSrc, 'wv3p', ProgSrc,
    'P5' + #10 +
    'Q6' + #10 +
    'O5' + #10 +
    'OT6' + #10 +
    '-1' + #10, 'wv2', Unit2Src);
end;

procedure TSepCompileTests.TestInstanceMadeByCachedUnit_ResultType_FromCache;
const
  UnitSrc =
    '''
    unit wv1;
    interface
    type
      TS = record A, B, C, D: Int64; end;
      IG<T> = interface
        function M: TS;
        procedure P(A: TS);
        procedure Q(A: T);
        procedure O(const A: array of TS);
        procedure OT(const A: array of T);
      end;
    implementation
    end.
    ''';
  Unit2Src =
    '''
    unit wv2;
    interface
    uses wv1;
    type
      TS = record X: Byte; end;
      TK = class(IG<TS>)
        function M: wv1.TS;
        procedure P(A: wv1.TS);
        procedure Q(A: TS);
        procedure O(const A: array of wv1.TS);
        procedure OT(const A: array of TS);
      end;
    implementation
    function TK.M: wv1.TS; begin Result.A := -1; Result.B := -1; Result.C := -1; Result.D := -1 end;
    procedure TK.P(A: wv1.TS); begin WriteLn('P', A.D) end;
    procedure TK.Q(A: TS); begin WriteLn('Q', A.X) end;
    procedure TK.O(const A: array of wv1.TS); begin WriteLn('O', A[0].D) end;
    procedure TK.OT(const A: array of TS); begin WriteLn('OT', A[1].X) end;
    end.
    ''';
  ProgSrc =
    '''
    program wv4p; uses wv2, wv1;
    var G: IG<wv2.TS>; S: TS;
    begin G := TK.Create(); S := G.M(); WriteLn(S.D); end.
    ''';
begin
  AssertFromSourceAndCache('wv1', UnitSrc, 'wv4p', ProgSrc,
    '-1' + #10, 'wv2', Unit2Src);
end;

procedure TSepCompileTests.TestGenericClassMadeByCachedUnit_FromCache;
const
  UnitSrc =
    '''
    unit wv5;
    interface
    type
      TS = record A, B, C, D: Int64; end;
      TG<T> = class
       public
        F: TS; V: T;
        function M: TS;
        procedure P(A: TS);
      end;
      TR<T> = record F: TS; V: T; end;
      TFn<T> = function(A: T): TS;
    implementation
    function TG<T>.M: TS; begin Result.D := 5; F.D := 6 end;
    procedure TG<T>.P(A: TS); begin WriteLn('P', A.D) end;
    end.
    ''';
  Unit2Src =
    '''
    unit wv6;
    interface
    uses wv5;
    type
      TS = record X: Byte; end;
      TU = class public G: TG<TS>; R: TR<TS>; N: TFn<TS>; end;
    function FF(A: TS): wv5.TS;
    implementation
    function FF(A: TS): wv5.TS; begin Result.D := A.X end;
    end.
    ''';
  ProgSrc =
    '''
    program wv7p; uses wv5, wv6;
    var U: TU; S: wv5.TS; T: wv6.TS;
    begin U := TU.Create(); U.G := TG<TS>.Create(); S := U.G.M(); S.D := S.D + 1; U.G.P(S); U.R.F.D := 9; T.X := 4; U.N := @FF; WriteLn(S.D, ' ', U.G.F.D, ' ', U.R.F.D, ' ', U.N(T).D, ' ', SizeOf(U.R)) end.
    ''';
begin
  AssertFromSourceAndCache('wv5', UnitSrc, 'wv7p', ProgSrc,
    'P6' + #10 +
    '6 6 9 4 40' + #10, 'wv6', Unit2Src);
end;

procedure TSepCompileTests.TestInterfaceParentInstance_FromCache;
const
  UnitSrc =
    '''
    unit uip;
    interface
    uses Generics.Collections;
    type
      TS = record X, Y, Z: Int64; end;
      IG<T> = interface function L(): TList<T>; function M(): TList<TS>; procedure P(A: TList<T>; B: TList<TS>); end;
    implementation
    end.
    ''';
  Unit2Src =
    '''
    unit uip2;
    interface
    uses Generics.Collections, uip;
    type
      TS = record B: Byte; end;
      IP = interface(IG<TS>) procedure Q(); end;
      TI = class(TObject, IP)
       public
        function L(): TList<TS>; function M(): TList<uip.TS>;
        procedure P(A: TList<TS>; B: TList<uip.TS>); procedure Q();
      end;
    implementation
    function TI.L(): TList<TS>; var S: TS; begin S.B := 4; Result := TList<TS>.Create(); Result.Add(S) end;
    function TI.M(): TList<uip.TS>; var S: uip.TS; begin S.Z := 9; Result := TList<uip.TS>.Create(); Result.Add(S) end;
    procedure TI.P(A: TList<TS>; B: TList<uip.TS>); begin WriteLn(A[0].B, ' ', B[0].Z) end;
    procedure TI.Q(); begin WriteLn('q') end;
    end.
    ''';
  ProgSrc =
    '''
    program uipp;
    uses uip2;
    var X: IP;
    begin X := TI.Create(); WriteLn(X.L()[0].B, ' ', X.M()[0].Z); X.P(X.L(), X.M()); X.Q() end.
    ''';
begin
  AssertFromSourceAndCache('uip', UnitSrc, 'uipp', ProgSrc,
    '4 9' + #10 +
    '4 9' + #10 +
    'q' + #10, 'uip2', Unit2Src);
end;

procedure TSepCompileTests.TestPropertyFieldHiddenByDescendant_FromCache;
const
  UnitSrc =
    '''
    unit pf2u;
    interface
    type
      TB = class
       private
        FV: Int;
       public
        property V: Int read FV write FV;
      end;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program pf2;
    uses pf2u;
    type
      TK = class(TB)
       private
        FV: string;
       public
        procedure Go();
      end;
    procedure TK.Go(); begin FV := 'abc'; V := 7; WriteLn(V, FV) end;
    var K: TK;
    begin K := TK.Create(); K.V := 3; WriteLn(K.V); K.Go(); WriteLn(K.V) end.
    ''';
begin
  AssertFromSourceAndCache('pf2u', UnitSrc, 'pf2', ProgSrc,
    '3' + #10 +
    '7abc' + #10 +
    '7' + #10);
end;

procedure TSepCompileTests.TestPrivateListProperty_FromCache;
const
  UnitSrc =
    '''
    unit hu;
    interface
    uses Generics.Collections;
    type
      TB = class private FL: TList<Int>; public constructor Create(); property L: TList<Int> read FL write FL; end;
    implementation
    constructor TB.Create(); begin FL := TList<Int>.Create(); FL.Add(1); end;
    end.
    ''';
  ProgSrc =
    '''
    program hd2;
    uses hu, Generics.Collections;
    type TK = class(TB) private FL: TList<Int>; end;
    var B: TK;
    begin B := TK.Create(); B.L[0] := 5; WriteLn(B.L[0]); end.
    ''';
begin
  AssertFromSourceAndCache('hu', UnitSrc, 'hd2', ProgSrc,
    '5' + #10);
end;

procedure TSepCompileTests.TestOverloadedInterfaceMethods_FromCache;
const
  UnitSrc =
    '''
    unit ovu1;
    interface
    type
      TRec = record A, B, C: Int64; end;
      IBase = interface
        procedure P(const S: string); overload;
        function Inh(A: Int): string; overload;
        function Again(A: Int): string;
      end;
      IFoo = interface(IBase)
        procedure P(I: Int); overload;
        procedure P(I: Int; const S: string); overload;
        procedure P(D: Float64); overload;
        function F(I: Int): string; overload;
        function F(const S: string): Int; overload;
        function F(): Float64; overload;
        function R(I: Int): TRec; overload;
        function R(const S: string): TRec; overload;
        function Self2(I: Int): IFoo; overload;
        function Self2(const S: string): IFoo; overload;
        procedure V(var I: Int); overload;
        procedure V(var S: string); overload;
        function Inh(const S: string): string; overload;
        function Again(A: Int): string;
        procedure Df(A: Int; B: Int = 7); overload;
        procedure Df(const S: string; const T: string = 'dt'); overload;
        procedure OA(const A: array of Int); overload;
        procedure OA(const A: array of string); overload;
      end;
      TFoo = class(IFoo)
        procedure P(const S: string); overload;
        procedure P(I: Int); overload;
        procedure P(I: Int; const S: string); overload;
        procedure P(D: Float64); overload;
        function F(I: Int): string; overload;
        function F(const S: string): Int; overload;
        function F(): Float64; overload;
        function R(I: Int): TRec; overload;
        function R(const S: string): TRec; overload;
        function Self2(I: Int): IFoo; overload;
        function Self2(const S: string): IFoo; overload;
        procedure V(var I: Int); overload;
        procedure V(var S: string); overload;
        function Inh(A: Int): string; overload;
        function Inh(const S: string): string; overload;
        function Again(A: Int): string;
        procedure Df(A: Int; B: Int = 7); overload;
        procedure Df(const S: string; const T: string = 'dt'); overload;
        procedure OA(const A: array of Int); overload;
        procedure OA(const A: array of string); overload;
      end;
      THold = class
        X: IFoo;
        procedure Go();
      end;
      IG<T> = interface
        procedure Put(V: T); overload;
        procedure Put(V: T; N: Int); overload;
        procedure Put(A, B, C: Int); overload;
      end;
      TG<T> = class(IG<T>)
        procedure Put(V: T); overload;
        procedure Put(V: T; N: Int); overload;
        procedure Put(A, B, C: Int); overload;
      end;
    implementation
    procedure TFoo.P(const S: string); begin WriteLn('str ', S); end;
    procedure TFoo.P(I: Int); begin WriteLn('int ', I); end;
    procedure TFoo.P(I: Int; const S: string); begin WriteLn('both ', I, S); end;
    procedure TFoo.P(D: Float64); begin WriteLn('dbl ', Trunc(D * 10.0)); end;
    function TFoo.F(I: Int): string; begin Result := 'three'; end;
    function TFoo.F(const S: string): Int; begin Result := Length(S); end;
    function TFoo.F(): Float64; begin Result := 2.5; end;
    function TFoo.R(I: Int): TRec; begin Result.A := I; Result.C := 1; end;
    function TFoo.R(const S: string): TRec; begin Result.A := Length(S); Result.C := 2; end;
    function TFoo.Self2(I: Int): IFoo; begin WriteLn('self int'); Result := Self; end;
    function TFoo.Self2(const S: string): IFoo; begin WriteLn('self str'); Result := Self; end;
    procedure TFoo.V(var I: Int); begin I := I + 1; end;
    procedure TFoo.V(var S: string); begin S := S + '!'; end;
    function TFoo.Inh(A: Int): string; begin Result := 'inh int'; end;
    function TFoo.Inh(const S: string): string; begin Result := 'inh str'; end;
    function TFoo.Again(A: Int): string; begin Result := 'again'; end;
    procedure TFoo.Df(A: Int; B: Int); begin WriteLn('df ', A, ' ', B); end;
    procedure TFoo.Df(const S: string; const T: string); begin WriteLn('df ', S, ' ', T); end;
    procedure TFoo.OA(const A: array of Int); begin WriteLn('oa int ', Length(A)); end;
    procedure TFoo.OA(const A: array of string); begin WriteLn('oa str ', A[0]); end;
    procedure TG<T>.Put(V: T); begin WriteLn('put 1'); end;
    procedure TG<T>.Put(V: T; N: Int); begin WriteLn('put 2 ', N); end;
    procedure TG<T>.Put(A, B, C: Int); begin WriteLn('put 3 ', C); end;
    procedure THold.Go();
    begin
      X.P('field'); X.P(5); X.P(6, 'x'); X.P(1.5);
    end;
    end.
    ''';
  ProgSrc =
    '''
    program ov5;
    uses ovu1;
    var
      X: IFoo;
      H: THold;
      G: IG<string>;
      Rc: TRec;
      I: Int;
      S: string;
    begin
      X := TFoo.Create();
      X.P('abc'); X.P(4); X.P(4, 'z'); X.P(2.5);
      WriteLn(X.F(3)); WriteLn(X.F('four')); WriteLn(Trunc(X.F() * 10.0));
      Rc := X.R(9); WriteLn(Rc.A, ' ', Rc.C);
      Rc := X.R('hello'); WriteLn(Rc.A, ' ', Rc.C);
      X.R('hello'); X.R(1); X.F(3);
      X.Self2(1).Self2('a').P('chain');
      X.Self2('d');
      I := 1; S := 's'; X.V(I); X.V(S); WriteLn(I, S);
      WriteLn(X.Inh(1), ',', X.Inh('q'), ',', X.Again(3));
      X.Df(1); X.Df(1, 2); X.Df('a'); X.Df('a', 'b');
      X.OA([1, 2, 3]); X.OA(['one']);
      H := THold.Create(); H.X := X; H.Go(); H.X.P('chain2'); H.X.P(8);
      G := TG<string>.Create();
      G.Put('a'); G.Put('a', 5); G.Put(1, 2, 3);
    end.
    ''';
begin
  AssertFromSourceAndCache('ovu1', UnitSrc, 'ov5', ProgSrc,
    'str abc' + #10 +
    'int 4' + #10 +
    'both 4z' + #10 +
    'dbl 25' + #10 +
    'three' + #10 +
    '4' + #10 +
    '25' + #10 +
    '9 1' + #10 +
    '5 2' + #10 +
    'self int' + #10 +
    'self str' + #10 +
    'str chain' + #10 +
    'self str' + #10 +
    '2s!' + #10 +
    'inh int,inh str,again' + #10 +
    'df 1 7' + #10 +
    'df 1 2' + #10 +
    'df a dt' + #10 +
    'df a b' + #10 +
    'oa int 3' + #10 +
    'oa str one' + #10 +
    'str field' + #10 +
    'int 5' + #10 +
    'both 6x' + #10 +
    'dbl 15' + #10 +
    'str chain2' + #10 +
    'int 8' + #10 +
    'put 1' + #10 +
    'put 2 5' + #10 +
    'put 3 3' + #10);
end;

procedure TSepCompileTests.TestIndexedInterfaceProperty_FromCache;
const
  UnitSrc =
    '''
    unit qe;
    interface
    type TNum = Int16;
      IB = interface function GQ(I: TNum): TNum; property Q[I: TNum]: TNum read GQ; end;
      IC = interface(IB) end;
      TI = class(IC) function GQ(I: TNum): TNum; end;
    implementation
    function TI.GQ(I: TNum): TNum; begin Result := I * 2; end;
    end.
    ''';
  ProgSrc =
    '''
    program qep;
    uses qe;
    var B: IB; C: IC;
    begin
      B := TI.Create(); C := TI.Create(); WriteLn(B.Q[4]); WriteLn(C.Q[5]);
    end.
    ''';
begin
  AssertFromSourceAndCache('qe', UnitSrc, 'qep', ProgSrc,
    '8' + #10 +
    '10' + #10);
end;

procedure TSepCompileTests.AssertUnitsFromSourceAndCache(const AUnits,
  ASources: array of string; const AProg, AProgSrc, AWant: string);
var
  Path, Captured, Tag: string;
  I, Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit;
  end;
  for I := 0 to Length(AUnits) - 1 do
  begin
    DeleteFile(FScratch + '/' + AUnits[I] + '.o');
    WriteFile(FScratch + '/' + AUnits[I] + '.pas', ASources[I]);
  end;
  WriteFile(FScratch + '/' + AProg + '.pas', AProgSrc);
  for Pass := 0 to 1 do
  begin
    Tag := AProg + ' pass ' + IntToStr(Pass);
    if Pass = 1 then
    begin
      for I := 0 to Length(AUnits) - 1 do
      begin
        Path := FScratch + '/' + AUnits[I];
        Rc := RunBlaise(['--source', Path + '.pas', '--output', Path + '.o',
                         '--unit-path', FScratch,
                         '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
        AssertEquals(Tag + ' ' + AUnits[I] + ' (out: ' + Captured + ')', 0, Rc);
      end;
      for I := 0 to Length(AUnits) - 1 do
        DeleteFile(FScratch + '/' + AUnits[I] + '.pas');
    end;
    Path := FScratch + '/' + AProg;
    Rc := RunBlaise(['--source', Path + '.pas', '--output', Path,
                     '--unit-path', FScratch,
                     '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
    AssertEquals(Tag + ' (out: ' + Captured + ')', 0, Rc);
    Rc := RunBinary(Path, Captured);
    AssertEquals(Tag, AWant, Captured);
  end;
end;

procedure TSepCompileTests.TestGenericSeesInterfaceUses_FromCache;
const
  SrcQA =
    '''
    unit qa;
    interface
    type
      TItem = record Na: Int; end;
      TEn = (aA, aB, aC);
      TObj = class Oa: Int; end;
      IIt = interface function GA(): string; end;
      TNum = Int16;
    const KV = 11;
    implementation
    end.
    ''';
  SrcQB =
    '''
    unit qb;
    interface
    type
      TItem = record Nb, Nc, Nd: string; end;
      TEn = (bA, bB, bC, bD, bE, bF, bG, bH, bI, bJ);
      TObj = class Ob: string; end;
      IIt = interface function GB(X: Int): string; end;
      TNum = string;
    const KV = 'kvb';
    implementation
    end.
    ''';
  SrcNF =
    '''
    unit nf;
    interface
    uses qa;
    type
      TRG<T> = record F: TItem; V: T; end;
      TCG<T> = class F: TItem; V: T; end;
    var VR: TRG<Int>; VC: TCG<Int>;
    procedure Fill();
    function Sz(): Int;
    implementation
    uses qb;
    procedure Fill(); begin VR.V := 77; VC := TCG<Int>.Create(); VC.V := 88; end;
    function Sz(): Int; begin Result := SizeOf(VR); end;
    end.
    ''';
  SrcNFP =
    '''
    program nfp;
    uses qa, nf;
    begin Fill(); WriteLn(SizeOf(VR), ' ', Sz(), ' ', VR.V, ' ', VC.V); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['qa', 'qb', 'nf'],
    [SrcQA, SrcQB, SrcNF], 'nfp', SrcNFP,
    '16 16 77 88' + #10);
end;

procedure TSepCompileTests.TestSameNamedTypesOfTwoUnits_FromCache;
const
  SrcBUA =
    '''
    unit bua;
    interface
    type
      TItem = class public NA: Int64; end;
      TRc = record RA: Int64; end;
      IThing = interface function GetA(): Int; end;
      TCol = (c1a, c1b);
      TFn = function(X: Int): Int;
      TBase = class public static var Cnt: Int64; public BA: Int64; end;
    implementation
    end.
    ''';
  SrcBUB =
    '''
    unit bub;
    interface
    type
      TItem = class public Pad: Int64; NB: Int64; end;
      TRc = record Pad: Int64; RB: Int64; end;
      IThing = interface function GetB(): Int; end;
      TCol = (c2a, c2b, c2c);
      TFn = function(X: string): Int;
      TBase = class public static var Cnt: Int64; public Pad: Int64; BB: Int64; end;
    implementation
    end.
    ''';
  SrcBUC =
    '''
    unit buc;
    interface
    procedure Hush();
    implementation
    type TItem = record Z: Byte; end; TCol = (zz); TRc = class end; TBase = record Q: Int; end;
    IThing = interface end;
    procedure Hush(); var I: TItem; begin I.Z := 1 end;
    end.
    ''';
  SrcBUX =
    '''
    unit bux;
    interface
    uses bub, bua, Generics.Collections;
    type
      TThingA = class(TObject, IThing) function GetA(): Int; end;
      TPrivA = class(TBase)
        F: TItem; R: TRc; I: IThing; C: TCol; Fn: TFn; P: ^TRc; A: array[0..1] of TRc; D: array of TRc;
        M: TDictionary<string, TItem>; S: set of TCol;
        procedure Keep(); function Kept(): TItem;
        function Mk(const AR: TRc; AI: IThing; AC: TCol = c1b): TItem;
      end;
      TDerA = class(TList<TItem>) end;
      TBoxA<T> = class V: T; W: TItem; function Sz(): Int64; end;
      IConA = interface function Conv(A: TItem): TRc; end;
      TConA = class(TObject, IConA) function Conv(A: TItem): TRc; end;
    var GA: TItem; GRA: TRc;
    function FreeA(A: TItem; const R: TRc): TItem;
    implementation
    procedure TPrivA.Keep(); begin M := TDictionary<string, TItem>.Create(); M.Add('k', F) end;
    function TPrivA.Kept(): TItem; begin Result := M['k'] end;
    function TThingA.GetA(): Int; begin Result := 1 end;
    function TPrivA.Mk(const AR: TRc; AI: IThing; AC: TCol): TItem;
    begin Result := TItem.Create(); Result.NA := AR.RA + AI.GetA() + Ord(AC) * 100 end;
    function TBoxA<T>.Sz(): Int64; begin Result := SizeOf(TRc) + W.NA end;
    function TConA.Conv(A: TItem): TRc; begin Result.RA := A.NA * 2 end;
    function FreeA(A: TItem; const R: TRc): TItem; begin Result := A; A.NA := A.NA + R.RA end;
    end.
    ''';
  SrcBUY =
    '''
    unit buy;
    interface
    uses bua, bub, Generics.Collections;
    type
      TThingB = class(TObject, IThing) function GetB(): Int; end;
      TPrivB = class(TBase)
        F: TItem; R: TRc; I: IThing; C: TCol; Fn: TFn; P: ^TRc; A: array[0..1] of TRc; D: array of TRc;
        M: TDictionary<string, TItem>; S: set of TCol;
        procedure Keep(); function Kept(): TItem;
        function Mk(const AR: TRc; AI: IThing; AC: TCol = c2c): TItem;
      end;
      TDerB = class(TList<TItem>) end;
      TBoxB<T> = class V: T; W: TItem; function Sz(): Int64; end;
      IConB = interface function Conv(A: TItem): TRc; end;
      TConB = class(TObject, IConB) function Conv(A: TItem): TRc; end;
    var GB: TItem; GRB: TRc;
    function FreeB(A: TItem; const R: TRc): TItem;
    implementation
    procedure TPrivB.Keep(); begin M := TDictionary<string, TItem>.Create(); M.Add('k', F) end;
    function TPrivB.Kept(): TItem; begin Result := M['k'] end;
    function TThingB.GetB(): Int; begin Result := 2 end;
    function TPrivB.Mk(const AR: TRc; AI: IThing; AC: TCol): TItem;
    begin Result := TItem.Create(); Result.NB := AR.RB + AI.GetB() + Ord(AC) * 100 end;
    function TBoxB<T>.Sz(): Int64; begin Result := SizeOf(TRc) + W.NB end;
    function TConB.Conv(A: TItem): TRc; begin Result.RB := A.NB * 2 end;
    function FreeB(A: TItem; const R: TRc): TItem; begin Result := A; A.NB := A.NB + R.RB end;
    end.
    ''';
  SrcBUP =
    '''
    program bup;
    uses bux, buy, buc;
    var PA: TPrivA; LA: TDerA; XA: TBoxA<Int>; CA: IConA; PB: TPrivB; LB: TDerB; XB: TBoxB<Int>; CB: IConB;
    begin
      PA := TPrivA.Create(); PA.R.RA := 5; PA.BA := 3; PA.F := PA.Mk(PA.R, TThingA.Create());
      PA.P := @PA.R; PA.A[1].RA := 8; SetLength(PA.D, 2); PA.D[1].RA := 9;
      PA.Keep();
      WriteLn(PA.F.NA, ' ', PA.P^.RA, ' ', PA.A[1].RA, ' ', PA.D[1].RA, ' ', PA.Kept().NA, ' ', PA.BA);
      LA := TDerA.Create(); LA.Add(PA.F); WriteLn(LA[0].NA);
      XA := TBoxA<Int>.Create(); XA.W := PA.F; WriteLn(XA.Sz());
      CA := TConA.Create(); WriteLn(CA.Conv(PA.F).RA);
      GA := PA.F; GRA.RA := 1; WriteLn(FreeA(GA, GRA).NA);
      PB := TPrivB.Create(); PB.R.RB := 5; PB.BB := 3; PB.F := PB.Mk(PB.R, TThingB.Create());
      PB.P := @PB.R; PB.A[1].RB := 8; SetLength(PB.D, 2); PB.D[1].RB := 9;
      PB.Keep();
      WriteLn(PB.F.NB, ' ', PB.P^.RB, ' ', PB.A[1].RB, ' ', PB.D[1].RB, ' ', PB.Kept().NB, ' ', PB.BB);
      LB := TDerB.Create(); LB.Add(PB.F); WriteLn(LB[0].NB);
      XB := TBoxB<Int>.Create(); XB.W := PB.F; WriteLn(XB.Sz());
      CB := TConB.Create(); WriteLn(CB.Conv(PB.F).RB);
      GB := PB.F; GRB.RB := 1; WriteLn(FreeB(GB, GRB).NB);
      TPrivA.Cnt := 4; TPrivB.Cnt := 6; WriteLn(TPrivA.Cnt, TPrivB.Cnt);
      Hush();
    end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['bua', 'bub', 'buc', 'bux', 'buy'],
    [SrcBUA, SrcBUB, SrcBUC, SrcBUX, SrcBUY], 'bup', SrcBUP,
    '106 5 8 9 106 3' + #10 +
    '106' + #10 +
    '114' + #10 +
    '212' + #10 +
    '107' + #10 +
    '207 5 8 9 207 3' + #10 +
    '207' + #10 +
    '223' + #10 +
    '414' + #10 +
    '208' + #10 +
    '46' + #10);
end;

procedure TSepCompileTests.TestConstTypeOfUnusedUnit_FromCache;
const
  SrcKA =
    '''
    unit ka;
    interface
    type TEn = (aA, aB, aC); TCol = record X: Int; end;
    implementation
    end.
    ''';
  SrcKB =
    '''
    unit kb;
    interface
    type TEn = (bA, bB, bC); TCol = record Y: string; end;
    implementation
    end.
    ''';
  SrcKC =
    '''
    unit kc;
    interface
    uses ka;
    const KE = aC;
    type TH = class static const HE = aB; end;
    implementation
    end.
    ''';
  SrcKD =
    '''
    unit kd;
    interface
    uses kc, kb;
    const KE2 = KE;
    type TH2 = class static const HE2 = KE; end;
    implementation
    end.
    ''';
  SrcKQ1 =
    '''
    program kq1;
    uses kb, ka, kc, kd;
    procedure P(E: ka.TEn); begin Write('ka '); end;
    begin P(KE); P(TH.HE); P(KE2); WriteLn(''); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['ka', 'kb', 'kc', 'kd'],
    [SrcKA, SrcKB, SrcKC, SrcKD], 'kq1', SrcKQ1,
    'ka ka ka ' + #10);
end;

procedure TSepCompileTests.TestConstArrayOfContestedType_FromCache;
const
  SrcLA =
    '''
    unit la;
    interface
    type TEn = (aA, aB, aC); TCol = record X, Z: Int; end; TNum = Int16; TSub = 1..5;
    implementation
    end.
    ''';
  SrcLB =
    '''
    unit lb;
    interface
    type TEn = (bA, bB, bC); TCol = record Y: Byte; end; TNum = Int64; TSub = 1..70000;
    implementation
    end.
    ''';
  SrcLC =
    '''
    unit lc;
    interface
    uses la;
    type
      TSR = array[0..1] of TCol; TSE = array[TEn] of TEn; TSN = array[0..2] of TNum; TSS = array[0..2] of TSub; TS2 = array[0..1, 0..1] of TNum;
      TPN = ^TNum; TST = set of TEn; TSNest = array[0..1] of TSN;
    implementation
    end.
    ''';
  SrcLD =
    '''
    unit ld;
    interface
    uses lc, lb;
    const
      KR: TSR = ((X: 3; Z: 4), (X: 5; Z: 6));
      KE: TSE = (aB, aC, aA);
      KN: TSN = (1, 2, 3);
      KSS: TSS = (3, 4, 5);
      K2: TS2 = ((1, 2), (3, 4));
      KST: TST = [aB];
    type
      TH = class F: TSN; G: TSE; static const HN: TSN = (7, 8, 9); static var VN: TSN; end;
      TR = record A: TSN; B: TSR; C: TST; D: TPN; E: array of TSN; end;
    var VN: TSN; V2: TS2; VP: TPN;
    function F(const A: TSN): TSN;
    implementation
    function F(const A: TSN): TSN; begin Result := A; Result[1] := 9; end;
    end.
    ''';
  SrcMA1 =
    '''
    program ma1;
    uses la, lb, lc, ld;
    begin WriteLn(KSS[0], ' ', KSS[1], ' ', KSS[2], ' ', SizeOf(KSS)); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['la', 'lb', 'lc', 'ld'],
    [SrcLA, SrcLB, SrcLC, SrcLD], 'ma1', SrcMA1,
    '3 4 5 3' + #10);
end;

procedure TSepCompileTests.TestUnitGenericInRoutine_FromCache;
const
  SrcUA1 =
    '''
    unit ua1;
    interface
    type TCh<T> = class V: T; G: Int; function C1(): Int; end;
    implementation
    function TCh<T>.C1(): Int; begin G := 7; Result := G; end;
    end.
    ''';
  SrcUA1R =
    '''
    program ua1r;
    uses ua1;
    procedure Run1();
    var G: Int; C: TCh<Int>;
    begin G := 3; C := TCh<Int>.Create(); WriteLn(C.C1(), G, C.G); end;
    begin Run1(); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['ua1'],
    [SrcUA1], 'ua1r', SrcUA1R,
    '737' + #10);
end;

procedure TSepCompileTests.TestUnitGenericClosureInRoutine_FromCache;
const
  SrcEF =
    '''
    unit ef;
    interface
    type TSm = Int64;
      TG<T> = class V: T; function M(): Int; end;
    implementation
    function TG<T>.M(): Int; var F: reference to function(): Int; X: TSm; begin F := function(): Int var Y: TSm; begin Result := SizeOf(Y); end; Result := SizeOf(X) * 10 + F(); end;
    end.
    ''';
  SrcEFP =
    '''
    program efp;
    uses ef;
    procedure Lo(); type TSm = 0..9; begin WriteLn(TG<TSm>.Create().M()); end;
    procedure Lo2(); type TSm = 0..9; begin WriteLn(TG<Int>.Create().M()); end;
    begin Lo(); Lo2(); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['ef'],
    [SrcEF], 'efp', SrcEFP,
    '88' + #10 +
    '88' + #10);
end;

procedure TSepCompileTests.TestPrivateInterfaceInGeneric_FromCache;
const
  SrcDA =
    '''
    unit da;
    interface
    type TItem = record Na: Int; end;
    const KV = 11; KN = 1;
    implementation
    end.
    ''';
  SrcDB =
    '''
    unit db;
    interface
    type TItem = record Nb: string; Nc: Int; end;
    const KV = 'kvb'; KN = 2;
    implementation
    end.
    ''';
  SrcDM =
    '''
    unit dm;
    interface
    uses da;
    type TG<T> = class V: T; function M(): Int; end;
    implementation
    uses db, Generics.Collections;
    type
      IPr = interface function L(): TList<TItem>; end;
      TPr = class(IPr) function L(): TList<TItem>; end;
    function TPr.L(): TList<TItem>; var X: TItem; begin X.Nb := 'b'; X.Nc := 5; Result := TList<TItem>.Create(); Result.Add(X); end;
    function TG<T>.M(): Int; var I: IPr; begin I := TPr.Create(); Result := SizeOf(I.L()[0]); end;
    end.
    ''';
  SrcDMP =
    '''
    program dmp;
    uses dm;
    var G: TG<Int>;
    begin G := TG<Int>.Create(); WriteLn(G.M()); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['da', 'db', 'dm'],
    [SrcDA, SrcDB, SrcDM], 'dmp', SrcDMP,
    '16' + #10);
end;

procedure TSepCompileTests.TestDefaultsOfSections_FromCache;
const
  SrcDA =
    '''
    unit da;
    interface
    type TItem = record Na: Int; end;
    const KV = 11; KN = 1;
    implementation
    end.
    ''';
  SrcDB =
    '''
    unit db;
    interface
    type TItem = record Nb: string; Nc: Int; end;
    const KV = 'kvb'; KN = 2;
    implementation
    end.
    ''';
  SrcDN =
    '''
    unit dn;
    interface
    uses da;
    type TG<T> = class V: T; function M(): Int; end;
    implementation
    uses db;
    type TPr = class N: Int; constructor Create(A: Int = KN; const S: string = KV); end;
    constructor TPr.Create(A: Int; const S: string); begin N := A; end;
    function TG<T>.M(): Int; var P: TPr; begin P := TPr.Create(); Result := P.N; end;
    end.
    ''';
  SrcDNP =
    '''
    program dnp;
    uses dn;
    var G: TG<Int>;
    begin G := TG<Int>.Create(); WriteLn(G.M()); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['da', 'db', 'dn'],
    [SrcDA, SrcDB, SrcDN], 'dnp', SrcDNP,
    '2' + #10);
end;

procedure TSepCompileTests.TestDefaultsOfInterface_FromCache;
const
  SrcDA =
    '''
    unit da;
    interface
    type TItem = record Na: Int; end;
    const KV = 11; KN = 1;
    implementation
    end.
    ''';
  SrcDB =
    '''
    unit db;
    interface
    type TItem = record Nb: string; Nc: Int; end;
    const KV = 'kvb'; KN = 2;
    implementation
    end.
    ''';
  SrcDI =
    '''
    unit di;
    interface
    uses da;
    type
      TG<T> = class function M(A: Int = KN): Int; end;
      TPu = class function Q(A: Int = KN): Int; end;
    function F(A: Int = KN): Int;
    function GF<T>(const X: T; A: Int = KN): Int;
    procedure Own();
    implementation
    uses db;
    function TG<T>.M(A: Int): Int; begin Result := A; end;
    function TPu.Q(A: Int): Int; begin Result := A; end;
    function F(A: Int): Int; begin Result := A; end;
    function GF<T>(const X: T; A: Int): Int; begin Result := A; end;
    procedure Own(); var G: TG<Int>; P: TPu; begin G := TG<Int>.Create(); P := TPu.Create(); WriteLn('own ', G.M(), P.Q(), F(), GF<Int>(1)); end;
    end.
    ''';
  SrcDIP =
    '''
    program dip;
    uses di;
    var G: TG<Int>; H: TG<Byte>; P: TPu;
    begin G := TG<Int>.Create(); H := TG<Byte>.Create(); P := TPu.Create(); WriteLn(G.M(), H.M(), P.Q(), F()); Own(); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['da', 'db', 'di'],
    [SrcDA, SrcDB, SrcDI], 'dip', SrcDIP,
    '1111' + #10 +
    'own 1111' + #10);
end;

procedure TSepCompileTests.TestDefaultOfGenericRoutine_FromCache;
const
  SrcDK =
    '''
    unit dk;
    interface
    const KN = 1;
    type TG<T> = class function M(A: Int = KN): Int; end; TPu = class function GM<U>(const X: U; A: Int = KN): Int; end;
    function GF<T>(const X: T; A: Int = KN): Int;
    implementation
    function TG<T>.M(A: Int): Int; begin Result := A; end;
    function TPu.GM<U>(const X: U; A: Int): Int; begin Result := A; end;
    function GF<T>(const X: T; A: Int): Int; begin Result := A; end;
    end.
    ''';
  SrcDKP =
    '''
    program dkp;
    uses dk;
    const KN = 7;
    var G: TG<Int>; P: TPu;
    begin G := TG<Int>.Create(); P := TPu.Create(); WriteLn(G.M(), P.GM<Int>(1), GF<Int>(1)); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['dk'],
    [SrcDK], 'dkp', SrcDKP,
    '111' + #10);
end;

procedure TSepCompileTests.TestDefaultsOfSplitOverloads_FromCache;
const
  SrcXA =
    '''
    unit xa;
    interface
    type TEn = (a0, a1, a2); const KN = 1; KS = 'a'; KE = a1; KD = 1.5; KT = [a0, a1];
    implementation end.
    ''';
  SrcXB =
    '''
    unit xb;
    interface
    type TEn = (b0, b1, b2, b3); const KN = 2; KS = 'b'; KE = b3; KD = 2.5; KT = [b2];
    implementation end.
    ''';
  SrcXH =
    '''
    unit xh;
    interface
    uses xa;
    function F1(A: Int = KN): Int; overload;
    procedure Own();
    implementation
    uses xb;
    function F1(const S: string; A: Int = KN): Int; overload; begin Result := A; end;
    function F1(A: Int): Int; begin Result := A; end;
    procedure Own(); begin WriteLn(F1(), F1('x')); end;
    end.
    ''';
  SrcXHP =
    '''
    program xhp; uses xh; begin Own(); WriteLn(F1()); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['xa', 'xb', 'xh'],
    [SrcXA, SrcXB, SrcXH], 'xhp', SrcXHP,
    '12' + #10 +
    '1' + #10);
end;

procedure TSepCompileTests.TestDefaultsOfGenericMembers_FromCache;
const
  SrcRA2 =
    '''
    unit ra2;
    interface
    const KN = 1;
    type
      TR<T> = record F: T; function N(A: Int = KN): Int; static function S(A: Int = KN): Int; end;
      TC<T> = class F: T; function N(A: Int = KN): Int; static function S(A: Int = KN): Int; function GM<U>(const X: U; A: Int = KN): Int; constructor Create(A: Int = KN); end;
      TP = record F: Int; function N(A: Int = KN): Int; end;
      IG<T> = interface function N(A: Int = KN): Int; end;
      TIG<T> = class(IG<T>) function N(A: Int = KN): Int; end;
    implementation
    function TR<T>.N(A: Int): Int; begin Result := A; end;
    static function TR<T>.S(A: Int): Int; begin Result := A; end;
    function TC<T>.N(A: Int): Int; begin Result := A; end;
    static function TC<T>.S(A: Int): Int; begin Result := A; end;
    function TC<T>.GM<U>(const X: U; A: Int): Int; begin Result := A; end;
    constructor TC<T>.Create(A: Int); begin Write(A); end;
    function TP.N(A: Int): Int; begin Result := A; end;
    function TIG<T>.N(A: Int): Int; begin Result := A; end;
    end.
    ''';
  SrcRA2P =
    '''
    program ra2p;
    uses ra2;
    const KN = 7;
    var R: TR<Int>; C: TC<Int>; P: TP; I: IG<Int>;
    begin C := TC<Int>.Create(); I := TIG<Int>.Create(); WriteLn(' ', R.N(), ' ', C.N(), TC<Int>.S(), C.GM<Int>(1), ' ', P.N(), I.N()); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['ra2'],
    [SrcRA2], 'ra2p', SrcRA2P,
    '1 1 111 11' + #10);
end;

procedure TSepCompileTests.TestDefaultCheckedWithInterface_FromCache;
const
  SrcXA =
    '''
    unit xa;
    interface
    type TEn = (a0, a1, a2); const KN = 1; KS = 'a'; KE = a1; KD = 1.5; KT = [a0, a1];
    implementation end.
    ''';
  SrcXG =
    '''
    unit xg;
    interface
    const KS = 5;
    implementation end.
    ''';
  SrcXF =
    '''
    unit xf;
    interface
    uses xa;
    function F2(E: string = KS): Int;
    implementation
    uses xg;
    function F2(E: string): Int; begin Result := Length(E); end;
    end.
    ''';
  SrcXFP =
    '''
    program xfp; uses xf; begin WriteLn(F2()); end.
    ''';
begin
  AssertUnitsFromSourceAndCache(['xa', 'xg', 'xf'],
    [SrcXA, SrcXG, SrcXF], 'xfp', SrcXFP,
    '1' + #10);
end;

procedure TSepCompileTests.TestInterfaceLaterParents_FromCache;
const
  UnitSrc =
    '''
    unit ud1;
    interface
    type
      IX = interface(IG<Int>) function X(): Int; property PX: Int read X; end;
      IG<T> = interface(IH<T>) function A(): T; property PA: T read A; end;
      TH = class public type TN = record V: Int; end; end;
      TC = class(TObject, IX) function A(): Int; function B(N: TH.TN): Int; function X(): Int; function H(): Int; end;
      IH<T> = interface(IB) function H(): T; property P: T read H; end;
      IB = interface function B(N: TH.TN): Int; end;
      IK = interface;
      IL = interface(IK) function L(): Int; property P: Int read L; end;
      IK = interface function K(): Int; property P: Int read K; end;
      TL = class(TObject, IL) function L(): Int; function K(): Int; end;
    function Mk(): IX;
    function MkL(): IL;
    implementation
    function TC.A(): Int; begin Result := 1 end;
    function TC.B(N: TH.TN): Int; begin Result := N.V end;
    function TC.X(): Int; begin Result := 3 end;
    function TC.H(): Int; begin Result := 4 end;
    function TL.L(): Int; begin Result := 5 end;
    function TL.K(): Int; begin Result := 6 end;
    function Mk(): IX; begin Result := TC.Create() end;
    function MkL(): IL; begin Result := TL.Create() end;
    end.
    ''';
  ProgSrc =
    '''
    program ud1p;
    uses ud1;
    type IZ = interface(IX) function Z(): Int; end;
      TZ = class(TC, IZ) function A(): Int; function B(N: TH.TN): Int; function X(): Int; function H(): Int; function Z(): Int; end;
    function TZ.A(): Int; begin Result := 1 end;
    function TZ.B(N: TH.TN): Int; begin Result := N.V end;
    function TZ.X(): Int; begin Result := 3 end;
    function TZ.H(): Int; begin Result := 4 end;
    function TZ.Z(): Int; begin Result := 7 end;
    var X: IX; G: IG<Int>; H: IH<Int>; W: IB; N: TH.TN; L: IL; K: IK; Z: IZ;
    begin
      N.V := 2;
      X := Mk(); G := X; H := G; W := H;
      WriteLn(X.A(), X.B(N), X.X(), X.H(), G.A(), G.B(N), H.H(), H.B(N), W.B(N), X.PX, X.PA, X.P, H.P);
      L := MkL(); K := L; WriteLn(L.L(), L.K(), L.P, K.K(), K.P);
      Z := TZ.Create(); X := Z; W := Z; WriteLn(Z.A(), Z.B(N), Z.X(), Z.H(), Z.Z(), Z.PA, X.X(), W.B(N))
    end.
    ''';
begin
  AssertFromSourceAndCache('ud1', UnitSrc, 'ud1p', ProgSrc,
    '1234124223144' + #10 + '56566' + #10 + '12347132' + #10);
end;

procedure TSepCompileTests.TestLaterParents_FromCache;
const
  PlainUnit =
    '''
    unit ur10;
    interface
    type
      TKid = class(TTop) public K, L: Int64; end;
      TTop = class public T: Int64; end;
    function Mk(): TKid;
    implementation
    function Mk(): TKid; begin Result := TKid.Create(); Result.K := 3; Result.L := 4 end;
    end.
    ''';
  PlainProg =
    '''
    program pr10;
    uses ur10;
    var A: TKid;
    begin A := Mk(); WriteLn(A.K, ' ', A.L) end.
    ''';
  LevelsUnit =
    '''
    unit uv9;
    interface
    type
      TKid = class(TMid) public K: Int64; procedure A(); override; end;
      TMid = class(TTop) public M: Int64; procedure B(); virtual; end;
      TTop = class public T: string; procedure A(); virtual; end;
    function Mk(): TKid;
    implementation
    procedure TTop.A(); begin WriteLn('top', T) end;
    procedure TMid.B(); begin WriteLn('mid', M) end;
    procedure TKid.A(); begin inherited A(); WriteLn('kid', K) end;
    function Mk(): TKid; begin Result := TKid.Create(); Result.T := 'a' + IntToStr(5); Result.M := 2; Result.K := 3 end;
    end.
    ''';
  LevelsProg =
    '''
    program pv9b;
    uses uv9;
    var K: TKid; I: Int;
    begin for I := 0 to 2 do begin K := Mk(); K.A(); WriteLn(K.K) end end.
    ''';
  HeirUnit =
    '''
    unit ug7;
    interface
    type
      TOne = class(TTwo) public A: Int64; procedure M(); virtual; end;
      TTwo = class(TBx3<Int64>) public B: Int64; end;
      TBx3<T> = class public V: T; S: string; end;
      TIfc = class(TTwo, IUnk) public C: Int64; function G(): Int; end;
      IUnk = interface function G(): Int; end;
    function Mk(): TOne;
    implementation
    procedure TOne.M(); begin WriteLn(A, B, V, S) end;
    function TIfc.G(): Int; begin Result := 5 end;
    function Mk(): TOne; begin Result := TOne.Create(); Result.A := 1; Result.B := 2; Result.V := 3; Result.S := 's' + IntToStr(4) end;
    end.
    ''';
  HeirProg =
    '''
    program pg7c;
    uses ug7;
    type TS = class(TOne) public Z: Int64; procedure M(); override; end;
    procedure TS.M(); begin inherited M(); WriteLn('z', Z) end;
    var S: TS; O: TOne; begin S := TS.Create(); S.Z := 7; S.A := 6; S.M(); O := S; O.M(); O := nil; S := nil; WriteLn('ok') end.
    ''';
  GenericUnit =
    '''
    unit uv7;
    interface
    type
      TBx<T> = class(TBase) public V: T; end;
      TOwn = class public F: TBx<Int64>; end;
      TD = class(TBase) public W: Int64; end;
      TBase = class public Id: Int64; S: string; procedure Fill(); virtual; end;
    function Mk(): TOwn;
    implementation
    procedure TBase.Fill(); begin Id := 9; S := 'abc' + 'def' end;
    function Mk(): TOwn; begin Result := TOwn.Create(); Result.F := TBx<Int64>.Create(); Result.F.V := 5; Result.F.Fill() end;
    end.
    ''';
  GenericProg =
    '''
    program pv7;
    uses uv7;
    var O: TOwn; B: TBx<Int64>;
    begin O := Mk(); WriteLn(O.F.V); B := TBx<Int64>.Create(); B.V := 6; B.Fill(); WriteLn(B.V) end.
    ''';
  MutualUnit =
    '''
    unit ut2;
    interface
    type
      TBx<T> = class(TBase) public V: T; Kid: TBx<T>; Lst: array of TBx<T>; procedure Hey(); override; function Mk(): TWr<T>; end;
      TWr<T> = class public B: TBx<T>; X: T; function G(): T; end;
      TR = record F: TBx<Int64>; X: Int64; W: TPt<Int64>; end;
      TPt<T> = record A, B: T; C: TBx<T>; function Sum(): T; end;
      TC = class public const Z = SizeOf(TR); type TL = TBx<string>; TP = TPt<Int8>; var F: TL; G: TP; end;
      PS = ^TC.TP;
      TBase = class public Id: Int64; procedure Hey(); virtual; end;
    function MkS(const A: string): TC.TL;
    implementation
    procedure TBase.Hey(); begin WriteLn('base', Id) end;
    procedure TBx<T>.Hey(); begin inherited Hey(); WriteLn('bx', V) end;
    function TBx<T>.Mk(): TWr<T>; begin Result := TWr<T>.Create(); Result.B := Self; Result.X := V end;
    function TWr<T>.G(): T; begin Result := B.V end;
    function TPt<T>.Sum(): T; begin Result := A + B end;
    function MkS(const A: string): TC.TL; begin Result := TBx<string>.Create(); Result.V := A; Result.Id := 3 end;
    end.
    ''';
  MutualProg =
    '''
    program pt3;
    uses ut2;
    var B: TBx<Int64>; W: TWr<Int64>; S: TWr<string>;
    begin B := TBx<Int64>.Create(); B.V := 4; B.Id := 2; W := B.Mk(); WriteLn(W.G()); B.Hey(); S := MkS('z').Mk(); WriteLn(S.G()) end.
    ''';
  FieldsUnit =
    '''
    unit ux1;
    interface
    type
      TKid = class(TTop) public K: TColour; B: TBag<TColour>; R: TRec; S: TSetOf; end;
      TColour = (red, green, blue);
      TBag<T> = class(TTop) public const Sz = SizeOf(TRec); var It: T; end;
      TTop = class public Id: Int64; C: TColour; type TIn = record X: TRec; end; var N: TIn; end;
      TSetOf = set of TColour;
      TRec = record P: Int64; Q: TColour; W: Int64; end;
    function Mk(): TKid;
    implementation
    function Mk(): TKid;
    begin
      Result := TKid.Create(); Result.Id := 1; Result.C := green; Result.N.X.W := 5;
      Result.K := blue; Result.B := TBag<TColour>.Create(); Result.B.It := green;
      Result.B.Id := 6; Result.R.W := 7; Result.S := [red, blue];
    end;
    end.
    ''';
  FieldsProg =
    '''
    program px1;
    uses ux1;
    var A: TKid;
    begin
      A := Mk();
      WriteLn(A.Id, Ord(A.C), A.N.X.W, Ord(A.K), Ord(A.B.It), A.B.Id, A.R.W, ' ',
        blue in A.S, green in A.S, ' ', SizeOf(TRec), ' ', TBag<TColour>.Sz);
    end.
    ''';
  AliasUnit =
    '''
    unit uw11;
    interface
    uses Generics.Collections;
    type
      TKey<T> = record Value: Int64; end;
      TUserId = TKey<TUser>;
      TIds = array of TUserId;
      PId = ^TUserId;
      TUsers = TList<TUser>;
      TPair = array[0..1] of TUserId;
      THold = class public const Z = SizeOf(TUserId); var A: TPair; I: TIds; type TN = TUserId; var N: TN; end;
      TUser = class(TObject) public Id: TUserId; Kids: TUsers; end;
      TDeep = TKey<TKey<TNum>>;
      TNum = TKey<TColour>;
      TColour = (red, green);
    implementation
    end.
    ''';
  AliasProg =
    '''
    program pw11;
    uses uw11, Generics.Collections;
    var U: TUser; L: TList<TUser>; P: PId; H: THold; D: TKey<TKey<TNum>>; E: TDeep; K: TKey<TUser>;
    begin
      U := TUser.Create(); U.Id.Value := 4; U.Kids := TList<TUser>.Create(); L := U.Kids; L.Add(TUser.Create());
      P := @U.Id; H := THold.Create(); H.A[1] := P^; SetLength(H.I, 2); H.I[1] := H.A[1]; H.N := H.I[1]; K := H.N;
      E.Value := 6; D := E;
      WriteLn(L.Count, H.N.Value, K.Value, D.Value, ' ', THold.Z, ' ', SizeOf(TPair));
    end.
    ''';
begin
  AssertFromSourceAndCache('ur10', PlainUnit, 'pr10', PlainProg,
    '3 4' + #10);
  AssertFromSourceAndCache('uv9', LevelsUnit, 'pv9b', LevelsProg,
    'topa5' + #10 + 'kid3' + #10 + '3' + #10 + 'topa5' + #10 + 'kid3' + #10 + '3' + #10 + 'topa5' + #10 + 'kid3' + #10 + '3' + #10);
  AssertFromSourceAndCache('ug7', HeirUnit, 'pg7c', HeirProg,
    '600' + #10 + 'z7' + #10 + '600' + #10 + 'z7' + #10 + 'ok' + #10);
  AssertFromSourceAndCache('uv7', GenericUnit, 'pv7', GenericProg,
    '5' + #10 + '6' + #10);
  AssertFromSourceAndCache('ut2', MutualUnit, 'pt3', MutualProg,
    '4' + #10 + 'base2' + #10 + 'bx4' + #10 + 'z' + #10);
  AssertFromSourceAndCache('ux1', FieldsUnit, 'px1', FieldsProg,
    '1152167 TrueFalse 24 24' + #10);
  AssertFromSourceAndCache('uw11', AliasUnit, 'pw11', AliasProg,
    '1446 8 16' + #10);
end;

procedure TSepCompileTests.TestPropertyOfGenericType_FromCache;
const
  ViewUnit =
    '''
    unit mb1;
    interface
    uses Generics.Collections;
    type
      TOwner = class public Names: TList<string>; end;
      TView = record
        FOwner: TOwner;
        function GetNames(): TList<string>;
        property Names: TList<string> read GetNames;
      end;
    implementation
    function TView.GetNames(): TList<string>; begin Result := FOwner.Names end;
    end.
    ''';
  CountProg =
    '''
    program mb1p;
    uses mb1, Generics.Collections;
    var V: TView;
    begin V.FOwner := TOwner.Create(); V.FOwner.Names := TList<string>.Create(); V.FOwner.Names.Add('a'); WriteLn(V.Names.Count) end.
    ''';
  NodeUnit =
    '''
    unit na2;
    interface
    uses Generics.Collections;
    type
      TNode = class public Kids: TList<TNode>; end;
      TView = record N: TNode; function GetK(): TList<TNode>; procedure SetK(A: TList<TNode>); function At(I: Int): TNode; property Kids: TList<TNode> read GetK write SetK; property Items[I: Int]: TNode read At; default; property Fld: TNode read N write N; end;
      TUse = class public V: TView; function GetV(): TView; property P: TView read V write V; end;
    implementation
    function TView.GetK(): TList<TNode>; begin Result := N.Kids end;
    procedure TView.SetK(A: TList<TNode>); begin N.Kids := A end;
    function TView.At(I: Int): TNode; begin Result := N.Kids[I] end;
    function TUse.GetV(): TView; begin Result := V end;
    end.
    ''';
  LoopProg =
    '''
    program na2p;
    uses na2, Generics.Collections;
    var U: TUse; K: TNode; I: TNode; C: Int;
    begin U := TUse.Create(); K := TNode.Create(); U.V.N := K; U.V.Kids := TList<TNode>.Create(); K.Kids.Add(TNode.Create()); C := 0; for I in U.V.Kids do Inc(C); WriteLn(C, U.P.Fld = K, U.V[0] = nil) end.
    ''';
  StoreProg =
    '''
    program na2q;
    uses na2, Generics.Collections;
    var V: TView; L: TList<TNode>;
    begin V.N := TNode.Create(); L := V.Kids; WriteLn(L = nil); V.Kids := TList<TNode>.Create(); L := V.Kids; WriteLn(L.Count) end.
    ''';
  BareUnit =
    '''
    unit na5;
    interface
    uses Generics.Collections;
    type
      TB = record function GetL(): TList<Int64>; property L: TList<Int64> read GetL; end;
      TC = class public function GetL(): TList<Int64>; property L: TList<Int64> read GetL; end;
    implementation
    function TB.GetL(): TList<Int64>; begin Result := TList<Int64>.Create(); Result.Add(5) end;
    function TC.GetL(): TList<Int64>; begin Result := TList<Int64>.Create(); Result.Add(5) end;
    end.
    ''';
  BareProg =
    '''
    program na5p;
    uses na5, Generics.Collections;
    var B: TB; begin WriteLn(B.L.Count) end.
    ''';
begin
  AssertFromSourceAndCache('mb1', ViewUnit, 'mb1p', CountProg, '1' + #10);
  AssertFromSourceAndCache('na2', NodeUnit, 'na2p', LoopProg, '1TrueFalse' + #10);
  AssertFromSourceAndCache('na2', NodeUnit, 'na2q', StoreProg, 'True' + #10 + '0' + #10);
  AssertFromSourceAndCache('na5', BareUnit, 'na5p', BareProg, '1' + #10);
end;

procedure TSepCompileTests.TestAliasBeforeOwnType_FromCache;
const
  UsedUnit =
    '''
    unit y9;
    interface
    type
      TItem = class public Id: Int64; end;
      TUserId = record Far: Int64; Q: Int64; end;
      TCol = (ya, yb);
      TEl = class public Id: Int64; end;
    implementation
    end.
    ''';
  OwnUnit =
    '''
    unit vi1;
    interface
    uses y9;
    type
      TKey<T> = record Value: Int64; end;
      TArr = array of TItem;
      PIt = ^TItem;
      TFx = array[0..1] of TUserId;
      TAu = TUserId;
      THc = class public A: TArr; P: PIt; F: TFx; U: TAu; end;
      TCbk = procedure(A: TItem; B: TUserId);
      TItem = TKey<Int64>;
      TUserId = set of TCol;
      TCol2 = (qa, qb);
      THo = class public A: TArr; P: PIt; F: TFx; U: TAu; I: TItem; S: TUserId; end;
    function Mk(): THo;
    implementation
    function Mk(): THo; begin Result := THo.Create(); SetLength(Result.A, 1); Result.A[0] := y9.TItem.Create(); Result.A[0].Id := 5; Result.F[1].Q := 6; Result.U.Q := 7; Result.I.Value := 8; Result.S := [ya] end;
    end.
    ''';
  OwnProg =
    '''
    program vi1p;
    uses vi1;
    var H: THo;
    begin H := Mk(); WriteLn(H.I.Value, SizeOf(TFx), SizeOf(TAu), H.A[0].Id, H.F[1].Q, H.U.Q) end.
    ''';
  ArrayUnit =
    '''
    unit vi2;
    interface
    uses y9;
    type
      TKey<T> = record Value: Int64; end;
      TAu = TUserId;
      TFx = array[0..1] of TUserId;
      TUserId = TKey<TLb>;
      TBx = array[0..1] of TUserId;
      TLb = class public A: TFx; B: TBx; C: TAu; D: TUserId; end;
      TEa = (ea, eb); TS1 = set of TEa; TS2 = TS1; TS3 = array[0..1] of TS2;
    function Mk(): TLb;
    implementation
    function Mk(): TLb; begin Result := TLb.Create(); Result.D.Value := 7 end;
    end.
    ''';
  ArrayProg =
    '''
    program vi2q;
    uses vi2;
    var L: TLb;
    begin L := Mk(); WriteLn(L.D.Value, ' ', SizeOf(TFx)) end.
    ''';
  LaterUnit =
    '''
    unit vi3;
    interface
    uses y9;
    type
      TKey<T> = record Value: Int64; end;
      TUserId = TKey<TLb>;
      TBx = array[0..1] of TUserId; PU = ^TUserId; TCb = procedure(A: TUserId); TS9 = array[0..SizeOf(TUserId)] of Byte;
      TLb = class public B: TBx; D: TUserId; P: PU; E: TS9; F: Int64; end;
    function Mk(): TLb;
    implementation
    function Mk(): TLb; begin Result := TLb.Create(); Result.D.Value := 7; Result.F := 9 end;
    end.
    ''';
  LaterProg =
    '''
    program vi3p;
    uses vi3;
    var L: TLb;
    begin L := Mk(); WriteLn(L.D.Value, L.F, ' ', SizeOf(TBx)) end.
    ''';
  PlainUnit =
    '''
    unit vi6;
    interface
    uses y9;
    type
      TKey<T> = record Value: Int64; end;
      TOld = TUserId;
      TUserId = TKey<Int64>;
      THo = class public A: TOld; N: Int64; end;
    function Mk(): THo;
    implementation
    function Mk(): THo; begin Result := THo.Create(); Result.N := 5 end;
    end.
    ''';
  PlainProg =
    '''
    program vi6p;
    uses vi6;
    var H: THo;
    begin H := Mk(); WriteLn(H.N, ' ', SizeOf(TOld)) end.
    ''';
  EnumUnit =
    '''
    unit m5;
    interface
    uses y9;
    type
      TKey<T> = record Value: Int64; end;
      TA = TKey<TShade>;
      TAr = array[ya..yb] of Byte;
      TSr = 0..Ord(yb);
      TIn = class public const C = Ord(yb); end;
      TShade = (pale, dark, ya, green, x, yb);
      TH = class public A: TAr; N: Int64; end;
    function Mk(): TH;
    implementation
    function Mk(): TH; begin Result := TH.Create(); Result.N := High(TSr) end;
    end.
    ''';
  EnumProg =
    '''
    program m5p;
    uses m5;
    var H: TH;
    begin H := Mk(); WriteLn(H.N, SizeOf(H.A), TIn.C) end.
    ''';
  PtrUnit =
    '''
    unit k5u;
    interface
    uses y9;
    type
      TKey<T> = record Value: Int64; end;
      TA = TKey<PN>;
      PN = ^TN;
      TN = array[0..1] of PN;
      PU = ^TUserId;
      TUserId = record Own: Int64; end;
      PR = ^TKey<TItem>;
    implementation
    end.
    ''';
  PtrProg =
    '''
    program k5;
    uses k5u;
    var N: TN; U: PU; V: TUserId; P: PN;
    begin N[0] := @N; P := N[0]; U := @V; U^.Own := 3; WriteLn(N[0] = P, P^[1] = nil, V.Own, SizeOf(U^)) end.
    ''';
  MixedUnit =
    '''
    unit k13u;
    interface
    uses y9;
    type
      TO1 = TUserId;
      TO2 = array[0..1] of TItem;
      TO3 = set of TCol;
      TO4 = yb..yb;
      TUserId = record Own: Int64; end;
      TItem = record A, B, C: Int64; end;
      TCol = (cc, yb, dd);
      TN1 = TUserId;
      TN2 = array[0..1] of TItem;
      TN4 = TCol;
      TH = class public A: TO1; B: TO2; C: TO3; D: TN1; E: TN2; F: TN4; N: Int64; end;
    function Mk(): TH;
    implementation
    function Mk(): TH; begin Result := TH.Create(); Result.N := 5; Result.A.Q := 6; Result.C := [y9.TCol.ya] end;
    end.
    ''';
  MixedProg =
    '''
    program k13;
    uses k13u;
    var H: TH;
    begin H := Mk(); WriteLn(H.N, H.A.Q, ' ', SizeOf(TO1), ' ', SizeOf(TO2), ' ', SizeOf(TO3), ' ', SizeOf(TN1), ' ', SizeOf(TN2), ' ', Ord(High(TN4)), Ord(High(TO4))) end.
    ''';
  ProcUnit =
    '''
    unit kpt;
    interface
    uses y9;
    type
      TF = function(A: TUserId): Int64;
      TF2 = function(A: TItem): Int64;
      TUserId = record Own: Int64; end;
      TItem = array[0..3] of Int64;
    function G(A: TUserId): Int64;
    function G2(A: TItem): Int64;
    implementation
    function G(A: TUserId): Int64; begin Result := A.Own end;
    function G2(A: TItem): Int64; begin Result := A[1] end;
    end.
    ''';
  ProcProg =
    '''
    program kptp;
    uses kpt;
    var F: TF; F2: TF2; U: TUserId; I: TItem;
    begin F := @G; F2 := @G2; U.Own := 4; I[1] := 6; WriteLn(F(U), F2(I)) end.
    ''';
  ForwardUnit =
    '''
    unit fw1;
    interface
    uses y9;
    type
      TItem = class;
      TLink = TItem;
      TItemClass = class of TItem;
      IGo = interface;
      TGo = IGo;
      TItem = class public Pad: Int64; Next: TLink; Id: Int64; end;
      IGo = interface function Go(): Int64; end;
      TDoes = class(TObject, IGo) public function Go(): Int64; end;
    function Mk(): TLink;
    implementation
    function TDoes.Go(): Int64; begin Result := 7 end;
    function Mk(): TLink; begin Result := TItem.Create(); Result.Id := 5 end;
    end.
    ''';
  ForwardProg =
    '''
    program fw1p;
    uses fw1;
    var L: TLink; C: TItemClass; G: TGo;
    begin
      L := Mk(); L.Next := Mk(); C := TItem; G := TDoes.Create();
      WriteLn(L.Next.Id, C.ClassName, G.Go())
    end.
    ''';
  PrivateUnit =
    '''
    unit pv1;
    interface
    uses y9;
    type
      TB<T> = class public X: T; function K(): Int64; end;
    implementation
    type
      TOld = TCol;
      TOldRec = TUserId;
      TOldClass = class of TItem;
      TOlds = set of TCol;
      TCol = (a1, a2, a3);
      TUserId = record Own: Int64; end;
      TItem = class public Own: Int64; end;
    function TB<T>.K(): Int64;
    var S: TOlds; C: TOldClass;
    begin
      S := [y9.TCol.yb]; C := y9.TItem;
      Result := Ord(High(TOld)) * 1000 + SizeOf(TOldRec) * 10 + Ord(High(TCol));
      if (y9.TCol.yb in S) and (C <> nil) then Result := -Result
    end;
    end.
    ''';
  PrivateProg =
    '''
    program pv1p;
    uses pv1, y9;
    var B: TB<Byte>; U: TUserId;
    begin B := TB<Byte>.Create(); U.Q := 3; WriteLn(B.K(), ' ', U.Q, ' ', Ord(High(TCol))) end.
    ''';
  NestedLibUnit =
    '''
    unit nq9;
    interface
    type
      TV<T> = record A: T; B: T; end;
      THas = class public type TN = record A, B, C: Int64; end; end;
      THr = record type TN = record A, B, C: Int64; end; public Z: Int64; end;
      TCol = (n1, n2, n3);
    implementation
    end.
    ''';
  NestedUnit =
    '''
    unit nq1;
    interface
    uses nq9;
    type
      TX = THas.TN;
      TXs = array[0..1] of THas.TN;
      TXv = TV<THas.TN>;
      TY = THr.TN;
      THr = record type TN = record Q: Int64; end; public V: Int64; end;
      TOwn = THr.TN;
      TFull = nq9.THr.TN;
    implementation
    end.
    ''';
  NestedProg =
    '''
    program nq1p;
    uses nq1;
    begin
      WriteLn(SizeOf(TX), ' ', SizeOf(TXs), ' ', SizeOf(TXv), ' ', SizeOf(TY),
        ' ', SizeOf(TOwn), ' ', SizeOf(TFull))
    end.
    ''';
  HostUnit =
    '''
    unit nq2;
    interface
    uses nq9;
    type
      TR = n1..n2;
      TS = set of TCol;
      TA = array[TR] of Int64;
      TCol = (o1, o2);
    implementation
    end.
    ''';
  HostProg =
    '''
    program nq2p;
    uses nq2, nq9;
    var S: TS; A: TA; R: TR; C: nq9.TCol;
    begin
      S := [High(TR)]; C := n2; R := C; A[R] := 7;
      WriteLn(R in S, A[n2], Ord(High(nq2.TCol)))
    end.
    ''';
  SameNestedUnit =
    '''
    unit nq3;
    interface
    uses nq9;
    type
      TXv = TV<THr.TN>;
      PX = ^THr.TN;
      THr = record type TN = record Q: Int64; end; public V: Int64; end;
      TOv = TV<THr.TN>;
      TFv = TV<nq9.THr.TN>;
      THas = class;
      TF = THas.TN;
      TFs = array[0..1] of THas.TN;
      THas = class public type TN = record Q, R: Int64; end; public V: Int64; end;
      TGo = class;
      TG = TGo.TN;
      TGo = class public type TN = record Q: Int64; end; public V: TG; end;
      TCol = (o1, o2, o3, o4);
      TIn = record type TNs = n2..n3; public F: TCol; end;
    implementation
    end.
    ''';
  SameNestedProg =
    '''
    program nq3p;
    uses nq3, nq9;
    var P: PX; X: TXv; N: TIn.TNs; K: nq9.TCol;
    begin
      P := nil; X.B.C := 4; N := n3; K := N;
      WriteLn(SizeOf(TXv), ' ', SizeOf(P^), ' ', SizeOf(TOv), ' ', SizeOf(TFv),
        ' ', SizeOf(TF), ' ', SizeOf(TFs), ' ', SizeOf(TG), ' ', X.B.C, Ord(K))
    end.
    ''';
begin
  WriteFile(FScratch + '/y9.pas', UsedUnit);
  WriteFile(FScratch + '/nq9.pas', NestedLibUnit);
  AssertFromSourceAndCache('vi1', OwnUnit, 'vi1p', OwnProg, '83216567' + #10);
  AssertFromSourceAndCache('vi2', ArrayUnit, 'vi2q', ArrayProg, '7 32' + #10);
  AssertFromSourceAndCache('vi3', LaterUnit, 'vi3p', LaterProg, '79 16' + #10);
  AssertFromSourceAndCache('vi6', PlainUnit, 'vi6p', PlainProg, '5 16' + #10);
  AssertFromSourceAndCache('m5', EnumUnit, 'm5p', EnumProg, '125' + #10);
  AssertFromSourceAndCache('k5u', PtrUnit, 'k5', PtrProg, 'TrueTrue38' + #10);
  AssertFromSourceAndCache('k13u', MixedUnit, 'k13', MixedProg,
    '56 16 16 4 8 48 21' + #10);
  AssertFromSourceAndCache('kpt', ProcUnit, 'kptp', ProcProg, '46' + #10);
  AssertFromSourceAndCache('fw1', ForwardUnit, 'fw1p', ForwardProg, '5TItem7' + #10);
  AssertFromSourceAndCache('pv1', PrivateUnit, 'pv1p', PrivateProg, '-1162 3 1' + #10);
  AssertFromSourceAndCache('nq1', NestedUnit, 'nq1p', NestedProg, '24 48 48 24 8 24' + #10);
  AssertFromSourceAndCache('nq2', HostUnit, 'nq2p', HostProg, 'True71' + #10);
  AssertFromSourceAndCache('nq3', SameNestedUnit, 'nq3p', SameNestedProg, '48 24 16 48 16 32 8 42' + #10);
end;

procedure TSepCompileTests.TestParentOfSameName_FromCache;
const
  HeirUnit =
    '''
    unit un4;
    interface
    uses Contnrs;
    type TObjectList = class(Contnrs.TObjectList) public X: Int64; end;
    implementation
    end.
    ''';
  HeirProg =
    '''
    program n4;
    uses un4;
    var L: TObjectList;
    begin L := TObjectList.Create(True); L.X := 5; L.Add(TObject.Create()); WriteLn(L.X, L.Count) end.
    ''';
begin
  AssertFromSourceAndCache('un4', HeirUnit, 'n4', HeirProg, '51' + #10);
end;

procedure TSepCompileTests.TestRecordSizes_FromCache;
const
  NodeUnit =
    '''
    unit ug2;
    interface
    type
      TNode<T> = class
       public
        const Sz = SizeOf(T);
        var V: T; Next: TNode<T>;
      end;
      TItem = record
        Id: Int64;
        Kids: TNode<TItem>;
      end;
    function Mk(AId: Int64): TItem;
    implementation
    function Mk(AId: Int64): TItem;
    begin Result.Id := AId; Result.Kids := TNode<TItem>.Create(); Result.Kids.V.Id := AId + 1; end;
    end.
    ''';
  NodeProg =
    '''
    program pg2;
    uses ug2;
    var A: array[0..1] of TItem; G: Int64;
    begin
      G := 7; A[0] := Mk(1); A[1] := Mk(5);
      WriteLn(A[0].Id, A[0].Kids.V.Id, A[1].Id, A[1].Kids.V.Id, ' ', G, ' ', SizeOf(TItem));
    end.
    ''';
  LaterUnit =
    '''
    unit ua1;
    interface
    type
      TR = record
        type TE = array[0..1] of TLater;
        var A: Int64; B: TE; C: Int64;
      end;
      TC = class
       public
        const Z = SizeOf(TR);
      end;
      TLater = Int32;
    procedure Fill(var R: TR);
    function Mk(): TR;
    implementation
    procedure Fill(var R: TR);
    begin R.A := 1; R.B[0] := 2; R.B[1] := 3; R.C := 4 end;
    function Mk(): TR;
    begin Fill(Result) end;
    end.
    ''';
  LaterProg =
    '''
    program pa1;
    uses ua1;
    var V: array[0..1] of TR; G: Int64;
    begin
      G := 77;
      Fill(V[0]); Fill(V[1]);
      WriteLn(V[0].A, V[0].B[0], V[0].B[1], V[0].C, V[1].A, V[1].B[0], V[1].B[1], V[1].C, ' ', G, ' ', SizeOf(TR), ' ', TC.Z);
    end.
    ''';
  { an instance made before its parent has its fields }
  EarlyUnit =
    '''
    unit uq8;
    interface
    type
      TBase = class
       public
        Id: Int64; S: string;
        procedure Fill();
      end;
      TBx<T> = class(TBase) public V: T; end;
      TR = record F: TBx<Int64>; X: Int64; end;
      TC = class public const Z = SizeOf(TR); end;
    implementation
    procedure TBase.Fill(); begin Id := 9; S := 'long enough string ' + 'x' end;
    end.
    ''';
  EarlyProg =
    '''
    program pq8;
    uses uq8;
    var B: TBx<Int64>;
    begin B := TBx<Int64>.Create(); B.V := 4; B.Fill(); WriteLn(B.V, B.Id) end.
    ''';
begin
  AssertFromSourceAndCache('ug2', NodeUnit, 'pg2', NodeProg, '1256 7 16' + #10);
  AssertFromSourceAndCache('ua1', LaterUnit, 'pa1', LaterProg,
    '12341234 77 24 24' + #10);
  AssertFromSourceAndCache('uq8', EarlyUnit, 'pq8', EarlyProg, '49' + #10);
end;

procedure TSepCompileTests.TestHiddenNestedTypeArgument_FromCache;
const
  Sections: array[0..3] of string = ('private', 'protected',
    'strict private', 'strict protected');
  DepTail =
    '''
        type
          TSP = record B: Int; end;
        FS: TList<TSP>;
        FN: TList<TList<TSP>>;
      public
        constructor Create();
        function Sum(): Int;
      end;
      TA = record X: TB; Y: Int64; end;
      TB = record P, Q: Int64; end;
    implementation
    constructor TOwn.Create();
    var
      S: TSP;
    begin
      FS := TList<TSP>.Create();
      FN := TList<TList<TSP>>.Create();
      S.B := 5;
      FS.Add(S);
      FN.Add(FS)
    end;
    function TOwn.Sum(): Int;
    begin
      Result := FN[0][0].B + FS.Count
    end;
    end.
    ''';
  AppSrc =
    '''
    program usehid;
    uses hidarg;
    type
      TSub = class(TOwn) end;
    var
      V: TA;
    begin
      V.X.P := 1;
      V.X.Q := 2;
      V.Y := 3;
      WriteLn(TSub.Create().Sum(), ' ', V.X.P, V.X.Q, V.Y)
    end.
    ''';
var
  DepPas, DepObj, AppPas, AppBin, Captured: string;
  Rc, Pass, I: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  DepPas := FScratch + '/hidarg.pas';
  DepObj := FScratch + '/hidarg.o';
  AppPas := FScratch + '/usehid.pas';
  AppBin := FScratch + '/usehid';
  WriteFile(AppPas, AppSrc);
  for I := 0 to High(Sections) do
  begin
    DeleteFile(DepObj);
    WriteFile(DepPas, 'unit hidarg;' + #10 + 'interface' + #10 +
      'uses Generics.Collections;' + #10 + 'type' + #10 + 'TOwn = class' +
      #10 + Sections[I] + #10 + DepTail);
    for Pass := 0 to 1 do
    begin
      if Pass = 1 then
      begin
        { the unit uses Generics.Collections: name the stdlib, as a host
          without a configured one needs }
        Rc := RunBlaise(['--source', DepPas, '--output', DepObj,
                         '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
        AssertEquals('blaise(hidarg) (out: ' + Captured + ')', 0, Rc);
        DeleteFile(DepPas);
      end;
      Rc := RunBlaise(['--source', AppPas, '--output', AppBin,
                       '--unit-path', FScratch,
                       '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
      AssertEquals(Sections[I] + IntToStr(Pass) + ': blaise(usehid) (out: ' +
        Captured + ')', 0, Rc);
      Rc := RunBinary(AppBin, Captured);
      AssertEquals(Sections[I] + IntToStr(Pass), '6 123' + #10, Captured);
    end;
  end;
end;

procedure TSepCompileTests.TestNestedTypeVisibility_AcrossUnits;
const
  DepSrc =
    '''
    unit VisNest;
    interface
    type
      TLib = class
      private
        type
          TPriv = record A: Int; end;
      protected
        type
          TProt = 1..9;
      public
        type
          TPub = record C: Int; end;
        var
          Hold: TPriv;
      end;
      TRec = record
      private
        type
          TRPriv = record D: Int; end;
      public
        X: Int;
      end;
    implementation
    end.
    ''';
  OkSrc =
    '''
    program UseNestOk;
    uses VisNest;
    type
      TSub = class(TLib)
        procedure Go();
      end;
    procedure TSub.Go();
    var
      P: TLib.TProt;
      Q: TProt;
    begin
      P := 4;
      Q := P;
      WriteLn(Q)
    end;
    var
      V: TLib.TPub;
    begin
      V.C := 1;
      WriteLn(V.C);
      TSub.Create().Go()
    end.
    ''';
  Bad: array[0..8] of string = (
    'var V: TLib.TPriv; begin end.',
    'var I: Int; begin I := TLib.TProt(3) end.',
    'function F(): TLib.TPriv; begin end; begin end.',
    'type PP = ^TLib.TPriv; var Q: PP; begin end.',
    'var V: TLib.TProt; begin end.',
    'var V: TRec.TRPriv; begin end.',
    'var I: Int; begin I := SizeOf(TLib.TPriv) end.',
    'procedure Q(A: TLib.TPriv); begin end; begin end.',
    'type TSub = class(TLib) procedure Go(); end; ' +
      'procedure TSub.Go(); var V: TPriv; begin end; begin end.');
var
  DepPas, DepObj, OkPas, OkBin, BadPas, BadBin: string;
  Captured: string;
  Rc, I, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  DepPas := FScratch + '/VisNest.pas';
  DepObj := FScratch + '/VisNest.o';
  OkPas := FScratch + '/use_nest_ok.pas';
  OkBin := FScratch + '/use_nest_ok';
  BadPas := FScratch + '/use_nest_bad.pas';
  BadBin := FScratch + '/use_nest_bad';
  WriteFile(DepPas, DepSrc);
  WriteFile(OkPas, OkSrc);
  { pass 0 compiles the unit from source with each program; pass 1 reads
    its cached interface, the source hidden }
  for Pass := 0 to 1 do
  begin
    if Pass = 1 then
    begin
      Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
      AssertEquals('blaise(VisNest) exit code (out: ' + Captured + ')', 0,
        Rc);
      DeleteFile(DepPas);
    end;
    Rc := RunBlaise(['--source', OkPas, '--output', OkBin,
                     '--unit-path', FScratch], Captured);
    AssertEquals(IntToStr(Pass) + ': blaise(use_nest_ok) exit code (out: ' +
      Captured + ')', 0, Rc);
    Rc := RunBinary(OkBin, Captured);
    AssertEquals(IntToStr(Pass) + ': use_nest_ok stdout', '1' + #10 + '4' +
      #10, Captured);
    for I := 0 to High(Bad) do
    begin
      WriteFile(BadPas, 'program UseNestBad; uses VisNest; ' + Bad[I] + #10);
      Rc := RunBlaise(['--source', BadPas, '--output', BadBin,
                       '--unit-path', FScratch], Captured);
      AssertTrue(IntToStr(Pass) + ': ' + Bad[I] +
        ' is refused as not accessible (rc=' + IntToStr(Rc) + ', out: ' +
        Captured + ')', (Rc <> 0) and (Pos('not accessible', Captured) >= 0));
    end;
  end;
end;

procedure TSepCompileTests.TestGenericClass_RoundTrip_WithoutSource;
const
  DepSrc =
    '''
    unit MyContainers;
    interface
    type
      TBox<T> = class
      private
        FValue: T;
      public
        constructor Create(AValue: T);
        function Get: T;
      end;
    implementation
    constructor TBox<T>.Create(AValue: T);
    begin
      FValue := AValue
    end;
    function TBox<T>.Get: T;
    begin
      Result := FValue
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseBox;
    uses MyContainers;
    var B: TBox<Int>;
    begin
      B := TBox<Int>.Create(42);
      WriteLn('Box = ', B.Get());
      B.Free()
    end.
    ''';
var
  DepPas, DepObj, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas  := FScratch + '/MyContainers.pas';
  DepObj  := FScratch + '/MyContainers.o';
  ProgPas := FScratch + '/use_box.pas';
  ProgBin := FScratch + '/use_box';

  { Step 1: compile the generic-bearing unit to an .o with embedded
    iface.  The .bif must carry enough of the generic template body
    (statements + types) for the consumer to instantiate TBox<Integer>
    without ever reading MyContainers.pas back. }
  WriteFile(DepPas, DepSrc);
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
  AssertEquals('blaise(MyContainers) exit code 0' + #10 + Captured, 0, Rc);
  AssertTrue('MyContainers.o exists', FileExists(DepObj));

  { Step 2: hide the source. }
  DeleteFile(DepPas);
  AssertFalse('MyContainers.pas hidden', FileExists(DepPas));

  { Step 3: instantiate the generic in a consumer with only the .o
    visible.  Codegen has to clone the template body, substitute the
    Integer type argument, and emit a fresh TBox_Integer_* family —
    all sourced from the imported iface, not from the (absent) TUnit. }
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_box) exit code 0' + #10 + Captured, 0, Rc);
  AssertTrue('use_box exists', FileExists(ProgBin));

  { Step 4: run the program. }
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_box exit code', 0, Rc);
  AssertEquals('use_box stdout', 'Box = 42' + #10, Captured)
end;

procedure TSepCompileTests.TestGenericInstanceTypes_RoundTrip_WithoutSource;
const
  DepSrc =
    '''
    unit GenTypes;
    interface
    uses Generics.Collections;
    type
      TContour = record X: Int; end;
      TContours = TList<TContour>;
      TShapes = class(TList<TContour>)
      end;
      TMod = (mShift, mCtrl);
      TMods = set of TMod;
      THolder<T> = class
      public
        [Weak] W: TObject;
        V: T;
      end;
    function MakeContours(): TContours;
    function MakeShapes(): TShapes;
    function Mods(M: TMods = [mCtrl]): Int;
    implementation
    function MakeContours(): TContours;
    var
      C: TContour;
    begin
      Result := TContours.Create();
      C.X := 7;
      Result.Add(C);
    end;
    function MakeShapes(): TShapes;
    var
      C: TContour;
    begin
      Result := TShapes.Create();
      C.X := 8;
      Result.Add(C);
    end;
    function Mods(M: TMods): Int;
    begin
      Result := 0;
      if mShift in M then Result := Result + 1;
      if mCtrl in M then Result := Result + 2;
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseGenTypes;
    uses GenTypes;
    var
      L: TContours;
      S: TShapes;
      H: THolder<Int>;
      R: TObject;
    begin
      L := MakeContours();
      S := MakeShapes();
      WriteLn(L.Count, ' ', L[0].X, ' ', S.Count, ' ', S[0].X, ' ', S.Get(0).X);
      WriteLn(Mods(), ' ', Mods([mShift]));
      H := THolder<Int>.Create();
      R := TObject.Create();
      H.W := R;
      R := nil;
      WriteLn(H.W = nil);
      H.Free();
      S.Free();
      L.Free()
    end.
    ''';
var
  DepPas, DepObj, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas  := FScratch + '/GenTypes.pas';
  DepObj  := FScratch + '/GenTypes.o';
  ProgPas := FScratch + '/use_gentypes.pas';
  ProgBin := FScratch + '/use_gentypes';

  WriteFile(DepPas, DepSrc);
  { the unit uses Generics.Collections: name the stdlib, as a host without a
    blaise.cfg (the FreeBSD CI VM) has no default for it }
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('blaise(GenTypes) exit code 0' + #10 + Captured, 0, Rc);
  DeleteFile(DepPas);
  AssertFalse('GenTypes.pas hidden', FileExists(DepPas));

  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('blaise(use_gentypes) exit code 0' + #10 + Captured, 0, Rc);

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_gentypes exit code', 0, Rc);
  AssertEquals('use_gentypes stdout',
    '1 7 1 8 8' + #10 + '2 1' + #10 + 'True' + #10, Captured)
end;

{ Regression for GH #194.  Pascal identifiers are case-insensitive, so
  `uses uTeSt2` is a legal reference to `unit UTest2` and must resolve to
  UTest2.pas.  The loader used to try only LowerCase(name) and the name as
  written, which made resolution depend on the spelling in the uses clause:
  a lowercase FILE was reachable from any spelling, while a mixed-case file
  was reachable only from an exactly-matching one.

  Each iteration writes the unit under a mixed-case file name and varies only
  the spelling used in the uses clause. }
procedure TSepCompileTests.TestMixedCaseUnitFile_FoundFromAnyUsesSpelling;
const
  Spellings: array[0..3] of string = ('UTest2', 'utest2', 'uTeSt2', 'UTEST2');
  UnitSrc =
    '''
    unit UTest2;
    interface
    function Answer(): Int;
    implementation
    function Answer(): Int;
    begin
      Result := 42
    end;
    end.
    ''';
var
  UnitPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc, I: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  for I := 0 to High(Spellings) do
  begin
    { A fresh subdirectory per spelling: the unit file must be the only
      candidate, with no .o cached by an earlier iteration to mask a
      resolution failure. }
    UnitPas := FScratch + '/case194_' + IntToStr(I);
    ForceDirectories(UnitPas);
    ProgPas := UnitPas + '/use_case.pas';
    ProgBin := UnitPas + '/use_case';
    UnitPas := UnitPas + '/UTest2.pas';

    WriteFile(UnitPas, UnitSrc);
    WriteFile(ProgPas,
              'program UseCase;'#10 +
              'uses ' + Spellings[I] + ';'#10 +
              'begin'#10 +
              '  WriteLn(Answer())'#10 +
              'end.'#10);

    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-path', ExtractFilePath(UnitPas)], Captured);
    AssertEquals('blaise(uses ' + Spellings[I] + ') exit code (out: ' +
                 Captured + ')', 0, Rc);
    AssertTrue('binary built for uses ' + Spellings[I], FileExists(ProgBin));

    Rc := RunBinary(ProgBin, Captured);
    AssertEquals('exit code for uses ' + Spellings[I], 0, Rc);
    AssertEquals('stdout for uses ' + Spellings[I], '42'#10, Captured)
  end
end;

{ Regression for GH #194 (the reporter's literal command line).  A unit
  sitting in the same directory as the program named by --source must be
  found without an explicit --unit-path: the source file's own directory is
  an implicit search path, as it is in every other Pascal compiler. }
procedure TSepCompileTests.TestDuplicateUnitInterfaceVar_ReportedNotCrash;
const
  UnitSrc =
    '''
    unit DupVarDep;
    interface
    var
      X: Int;
      X: Int;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program UseDupVar;
    uses DupVarDep;
    begin
      WriteLn(X)
    end.
    ''';
var
  Dir, ProgPas: string;
  Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/dup_intf_var';
  ForceDirectories(Dir);
  ProgPas := Dir + '/use_dupvar.pas';
  WriteFile(Dir + '/dupvardep.pas', UnitSrc);
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/use_dupvar'],
    Captured);
  AssertEquals('blaise exit code (out: ' + Captured + ')', 1, Rc);
  AssertTrue('duplicate reported: ' + Captured,
    Pos('Duplicate identifier ''X''', Captured) >= 0);
end;

procedure TSepCompileTests.TestProgramNamesakeOfUnitIntf_LinksAndRuns;
const
  UnitSrc =
    '''
    unit NameKU;
    interface
    type
      IGr = interface function Hi(): Int; end;
      TCls = class(TObject, IGr) public function Hi(): Int; end;
    function MakeGr(): IGr;
    function UnitSees(O: TObject): Int;
    implementation
    function TCls.Hi(): Int; begin Result := 7 end;
    function MakeGr(): IGr; begin Result := TCls.Create() end;
    function UnitSees(O: TObject): Int;
    var G: IGr;
    begin
      Result := 0;
      if Supports(O, IGr, G) then
        Result := (O as IGr).Hi() + G.Hi()
    end;
    end.
    ''';
  ProgSrc =
    '''
    program NameKP;
    uses NameKU;
    type
      IGr = interface function Hi(): Int; end;
      TCls = class(TObject, IGr) public function Hi(): Int; end;
    function TCls.Hi(): Int; begin Result := 3 end;
    var
      A: NameKU.IGr;
      B: IGr;
      O: TObject;
    begin
      A := MakeGr();
      B := TCls.Create();
      O := TCls.Create();
      WriteLn(A.Hi(), ' ', B.Hi(), ' ', (O as IGr).Hi(), ' ',
        Supports(O, IGr), ' ', UnitSees(O))
    end.
    ''';
var
  Dir, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir := FScratch + '/intf_namesake';
  ForceDirectories(Dir);
  ProgPas := Dir + '/namekp.pas';
  ProgBin := Dir + '/namekp';
  WriteFile(Dir + '/nameku.pas', UnitSrc);
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin], Captured);
  AssertEquals('blaise exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('namekp exit code', 0, Rc);
  AssertEquals('namekp stdout', '7 3 3 True 0'#10, Captured);
end;

procedure TSepCompileTests.TestProgramNamesakeOfUnitClasses_EachBindsItsOwn;
const
  UnitSrc =
    '''
    unit NameCU;
    interface
    uses SysUtils;
    type
      EMine = class(Exception)
      end;
      TagAttribute = class(TCustomAttribute)
      public
        constructor Create();
      end;
      [Tag]
      TTagged = class
      end;
      TGauge = class
      private
        FV: Int;
        function GetV: Int;
      public
        constructor Create();
        property V: Int read GetV;
      end;
    procedure RunUnit();
    implementation
    constructor TagAttribute.Create();
    begin
    end;
    constructor TGauge.Create();
    begin
      FV := 7;
    end;
    function TGauge.GetV: Int;
    begin
      Result := FV * 10;
    end;
    procedure RunUnit();
    var G: TGauge;
    begin
      try
        raise EMine.Create('unit mine');
      except
        on E: EMine do WriteLn('unit caught ', E.Message);
      end;
      G := TGauge.Create();
      WriteLn('unit gauge ', G.V);
      WriteLn('unit tagged ', HasClassAttribute(TTagged, TagAttribute));
    end;
    end.
    ''';
  ProgSrc =
    '''
    program NameCP;
    uses SysUtils, NameCU;
    type
      EMine = class(Exception)
      end;
      TagAttribute = class(TCustomAttribute)
      public
        constructor Create();
      end;
      TGauge = class
      private
        FX: Int;
        function GetV: Int;
      public
        property V: Int read GetV;
      end;
    constructor TagAttribute.Create();
    begin
    end;
    function TGauge.GetV: Int;
    begin
      Result := -1;
    end;
    var G: TGauge; O: TObject; C: TClass;
    begin
      RunUnit();
      try
        raise EMine.Create('prog mine');
      except
        on E: EMine do WriteLn('prog caught ', E.Message);
      end;
      try
        raise NameCU.EMine.Create('unit kind');
      except
        on E: EMine do WriteLn('wrong handler');
        on E: Exception do WriteLn('prog saw ', E.Message);
      end;
      G := TGauge.Create();
      WriteLn('prog gauge ', G.V);
      WriteLn('prog tagged ', HasClassAttribute(TTagged, TagAttribute));
      O := NameCU.EMine.Create('u');
      WriteLn('is ', O is EMine, ' ', O is Exception, ' ', G is TGauge);
      O.Free();
      O := G;
      WriteLn('as ', (O as TGauge).V);
      C := TGauge;
      WriteLn('ref ', G.ClassType = C, ' ', G.ClassName)
    end.
    ''';
var
  Dir, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir := FScratch + '/class_namesake';
  ForceDirectories(Dir);
  ProgPas := Dir + '/namecp.pas';
  ProgBin := Dir + '/namecp';
  WriteFile(Dir + '/namecu.pas', UnitSrc);
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                  Captured);
  AssertEquals('blaise exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('namecp exit code', 0, Rc);
  AssertEquals('namecp stdout',
    'unit caught unit mine'#10 + 'unit gauge 70'#10 + 'unit tagged True'#10 +
    'prog caught prog mine'#10 + 'prog saw unit kind'#10 + 'prog gauge -1'#10 +
    'prog tagged False'#10 + 'is False True True'#10 + 'as -1'#10 +
    'ref True TGauge'#10, Captured);
end;

procedure TSepCompileTests.TestRtlUnitImportedByProgram_MacOSLinksOnce;
const
  ProgSrc =
    '''
    program RtlOnce;
    uses rtl.platform.layout.darwin;
    var L: TPlatformLayoutDarwinArm64;
    begin
      L := TPlatformLayoutDarwinArm64.Create();
      WriteLn(L.StatBufSize())
    end.
    ''';
var
  Dir, ProgPas, ProgBin, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/rtlonce';
  ForceDirectories(Dir);
  ProgPas := Dir + '/rtlonce.pas';
  ProgBin := Dir + '/rtlonce';
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--target', 'macos-arm64',
                   '--unit-path', ProjectRoot() + 'compiler/src/main/pascal'],
                  Captured);
  AssertEquals('macos-arm64 link exit code (out: ' + Captured + ')', 0, Rc);
  if HostTarget().OS = osMacOS then
  begin
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals('rtlonce exit code', 0, Rc);
    AssertEquals('rtlonce stdout', '144'#10, Captured);
  end;
end;

procedure TSepCompileTests.TestEntitlements_MacOSSignatureCarriesThem;
const
  ProgSrc =
    '''
    program EntP;
    begin
      WriteLn('signed')
    end.
    ''';
  Plist =
    '''
    <?xml version="1.0" encoding="UTF-8"?>
    <plist version="1.0">
    <dict>
      <key>com.apple.security.cs.disable-library-validation</key>
      <true/>
      <key>com.apple.security.get-task-allow</key>
      <true/>
    </dict>
    </plist>
    ''';
var
  Dir, ProgPas, Captured: string;
  Rc: Int;
begin
  if HostTarget().OS <> osMacOS then
  begin
    Ignore('needs macOS codesign to read the signature back');
    Exit
  end;
  Dir := FScratch + '/entitlements';
  ForceDirectories(Dir);
  ProgPas := Dir + '/entp.pas';
  WriteFile(ProgPas, ProgSrc);
  WriteFile(Dir + '/ent.plist', Plist);

  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/entp_dbg',
                   '--debug-opdf'], Captured);
  AssertEquals('--debug-opdf build (out: ' + Captured + ')', 0, Rc);
  AssertEquals('--debug-opdf signature verifies', 0,
    RunProc('/usr/bin/codesign', ['--verify', '--strict', Dir + '/entp_dbg'],
      Captured));
  RunProc('/usr/bin/codesign', ['-d', '--entitlements', '-', '--xml',
    Dir + '/entp_dbg'], Captured);
  AssertTrue('--debug-opdf carries get-task-allow (got: ' + Captured + ')',
    Pos('com.apple.security.get-task-allow', Captured) >= 0);
  AssertEquals('--debug-opdf binary runs', 0,
    RunBinary(Dir + '/entp_dbg', Captured));
  AssertEquals('--debug-opdf output', 'signed'#10, Captured);

  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/entp_ent',
                   '--entitlements', Dir + '/ent.plist'], Captured);
  AssertEquals('--entitlements build (out: ' + Captured + ')', 0, Rc);
  AssertEquals('--entitlements signature verifies', 0,
    RunProc('/usr/bin/codesign', ['--verify', '--strict', Dir + '/entp_ent'],
      Captured));
  RunProc('/usr/bin/codesign', ['-d', '--entitlements', '-', '--xml',
    Dir + '/entp_ent'], Captured);
  AssertTrue('--entitlements carries the plist (got: ' + Captured + ')',
    Pos('com.apple.security.cs.disable-library-validation', Captured) >= 0);
  AssertEquals('--entitlements binary runs', 0,
    RunBinary(Dir + '/entp_ent', Captured));

  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/entp_plain'],
    Captured);
  AssertEquals('plain build', 0, Rc);
  RunProc('/usr/bin/codesign', ['-d', '--entitlements', '-', '--xml',
    Dir + '/entp_plain'], Captured);
  AssertTrue('a plain build carries no entitlements (got: ' + Captured + ')',
    Pos('get-task-allow', Captured) < 0);
end;

procedure TSepCompileTests.TestEntitlements_Errors;
const
  ProgSrc =
    '''
    program EntE;
    begin
    end.
    ''';
var
  Dir, ProgPas, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/entitlements_err';
  ForceDirectories(Dir);
  ProgPas := Dir + '/ente.pas';
  WriteFile(ProgPas, ProgSrc);
  WriteFile(Dir + '/bad.plist',
    '<plist><dict><key>k</key><date>2026-01-01T00:00:00Z</date></dict></plist>');

  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/ente',
                   '--target', 'linux-x86_64',
                   '--entitlements', Dir + '/bad.plist'], Captured);
  AssertTrue('non-macOS target refused', Rc <> 0);
  AssertTrue('non-macOS message (got: ' + Captured + ')',
    Pos('macOS targets only', Captured) >= 0);

  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/ente',
                   '--target', 'macos-arm64',
                   '--entitlements', Dir + '/missing.plist'], Captured);
  AssertTrue('missing file refused', Rc <> 0);
  AssertTrue('missing file message (got: ' + Captured + ')',
    Pos('file not found', Captured) >= 0);

  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/ente',
                   '--target', 'macos-arm64',
                   '--entitlements', Dir + '/bad.plist'], Captured);
  AssertTrue('unsupported plist value refused', Rc <> 0);
  AssertTrue('unsupported value message (got: ' + Captured + ')',
    Pos('<date>', Captured) >= 0);
end;

procedure TSepCompileTests.TestUnitVarInitialiserExpressions_HaveTheirValues;
const
  UnitSrc =
    '''
    unit InitVU;
    interface
    const
      K = 40;
    var
      A: Int32 = 2 + 3;
      B: Int32 = K;
      C: Int32 = K * 2 + 1;
      D: Float64 = 1.5 * 2;
      E: Int32 = 7;
    function Hidden(): Int;
    implementation
    var
      F: Int32 = 1 shl 4;
    function Hidden(): Int; begin Result := F end;
    end.
    ''';
  ProgSrc =
    '''
    program InitVP;
    uses InitVU;
    begin
      WriteLn(A, ' ', B, ' ', C, ' ', D:0:1, ' ', E, ' ', Hidden())
    end.
    ''';
var
  Dir, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir := FScratch + '/unit_var_init';
  ForceDirectories(Dir);
  ProgPas := Dir + '/initvp.pas';
  ProgBin := Dir + '/initvp';
  WriteFile(Dir + '/initvu.pas', UnitSrc);
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin], Captured);
  AssertEquals('blaise exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('initvp exit code', 0, Rc);
  AssertEquals('initvp stdout', '5 40 81 3.0 7 16'#10, Captured);
end;

procedure TSepCompileTests.TestUnitBesideProgram_FoundWithoutUnitPath;
const
  UnitSrc =
    '''
    unit BesideDep;
    interface
    function Beside(): Int;
    implementation
    function Beside(): Int;
    begin
      Result := 7
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseBeside;
    uses BesideDep;
    begin
      WriteLn(Beside())
    end.
    ''';
var
  Dir, UnitPas, ProgPas, ProgBin, ProgBin2: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir := FScratch + '/case194_beside';
  ForceDirectories(Dir);
  UnitPas := Dir + '/besidedep.pas';
  ProgPas := Dir + '/use_beside.pas';
  ProgBin := Dir + '/use_beside';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);

  { No --unit-path: the program's own directory must supply BesideDep. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin], Captured);
  AssertEquals('blaise(use_beside) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_beside exists', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_beside exit code', 0, Rc);
  AssertEquals('use_beside stdout', '7'#10, Captured);

  { Compile a SECOND time into the same directory.  The first compile dropped
    besidedep.o beside the source, so this run reads that object back off the
    implicit search path rather than recompiling from source — the incremental
    cache working as intended.  Covering only the cold compile would leave the
    warm path untested: the implicit directory is the one search path that is
    always populated with the compiler's own output, so a regression that
    breaks reading it back shows up here and nowhere else. }
  AssertTrue('besidedep.o cached beside the source',
             FileExists(Dir + '/besidedep.o'));

  ProgBin2 := Dir + '/use_beside2';
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin2], Captured);
  AssertEquals('second blaise(use_beside) exit code (out: ' + Captured + ')',
               0, Rc);
  AssertTrue('use_beside2 exists', FileExists(ProgBin2));

  Rc := RunBinary(ProgBin2, Captured);
  AssertEquals('use_beside2 exit code', 0, Rc);
  AssertEquals('use_beside2 stdout', '7'#10, Captured)
end;

{ The --source file's own directory supplies pre-built objects, not just
  source.  It is an ordinary search path in every respect — the same as an
  explicit --unit-path.

  This pins the removal of the SOURCE_ONLY_PATH tag.  That tag made the
  implicit directory supply .pas files but never .o files, to sidestep
  BUG-20260906-implonly-extern-lost-on-cached-iface before it was fixed at
  root; with the root fix in place the tag was redundant, and it left the
  implicit directory behaving differently from every other search path.

  Hiding the source after the cold compile is what makes the assertion
  meaningful: with the object ineligible the unit is simply not found, so this
  fails with "Unit 'AsideDep' not found in search paths" if the tag returns. }
procedure TSepCompileTests.TestObjectBesideProgram_UsableWithoutSource;
const
  UnitSrc =
    '''
    unit AsideDep;
    interface
    function Aside(): Int;
    implementation
    function Aside(): Int;
    begin
      Result := 9
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseAside;
    uses AsideDep;
    begin
      WriteLn(Aside())
    end.
    ''';
var
  Dir, UnitPas, ProgPas, Bin1, Bin2: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir := FScratch + '/case194_obj_beside';
  ForceDirectories(Dir);
  UnitPas := Dir + '/asidedep.pas';
  ProgPas := Dir + '/use_aside.pas';
  Bin1    := Dir + '/use_aside1';
  Bin2    := Dir + '/use_aside2';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);

  { Cold: no --unit-path.  AsideDep is found beside the program and compiled
    from source, which also drops asidedep.o into that same directory. }
  Rc := RunBlaise(['--source', ProgPas, '--output', Bin1], Captured);
  AssertEquals('cold compile exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('asidedep.o cached beside the source',
             FileExists(Dir + '/asidedep.o'));

  Rc := RunBinary(Bin1, Captured);
  AssertEquals('cold exit code', 0, Rc);
  AssertEquals('cold stdout', '9'#10, Captured);

  { Hide the source: the object beside the program is now the only way to
    resolve AsideDep. }
  DeleteFile(UnitPas);
  AssertTrue('source hidden', not FileExists(UnitPas));

  Rc := RunBlaise(['--source', ProgPas, '--output', Bin2], Captured);
  AssertEquals('warm compile exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_aside2 exists', FileExists(Bin2));

  Rc := RunBinary(Bin2, Captured);
  AssertEquals('warm exit code', 0, Rc);
  AssertEquals('warm stdout', '9'#10, Captured)
end;

{ Regression for BUG-20260906-openarray-param-bif-roundtrip.  Mirrors the
  free-routine round-trip test above, but the routine takes an OPEN ARRAY.
  The unit is compiled to an .o, its source hidden, and the consumer compiled
  against the cached iface alone — which is the only path that exercises the
  importer's reconstruction of the parameter type. }
procedure TSepCompileTests.TestOpenArrayParam_RoundTrip_WithoutSource;
const
  DepSrc =
    '''
    unit OpenArrDep;
    interface
    function JoinIt(const Sep: string; const Parts: array of string): string;
    implementation
    function JoinIt(const Sep: string; const Parts: array of string): string;
    var I: Int;
    begin
      Result := '';
      for I := 0 to High(Parts) do
      begin
        if I > 0 then Result := Result + Sep;
        Result := Result + Parts[I]
      end
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseOpenArrDep;
    uses OpenArrDep;
    var P: array[0..2] of string;
    begin
      P[0] := 'a'; P[1] := 'b'; P[2] := 'c';
      WriteLn(JoinIt('-', P))
    end.
    ''';
var
  DepPas, DepObj, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas  := FScratch + '/openarrdep.pas';
  DepObj  := FScratch + '/openarrdep.o';
  ProgPas := FScratch + '/use_openarrdep.pas';
  ProgBin := FScratch + '/use_openarrdep';

  WriteFile(DepPas, DepSrc);
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
  AssertEquals('blaise(OpenArrDep) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('openarrdep.o exists', FileExists(DepObj));

  { Hide the source so the cached iface is the ONLY way to see JoinIt. }
  DeleteFile(DepPas);
  AssertFalse('openarrdep.pas hidden', FileExists(DepPas));

  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_openarrdep) exit code (out: ' + Captured + ')',
               0, Rc);
  AssertTrue('use_openarrdep exists', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_openarrdep exit code', 0, Rc);
  AssertEquals('use_openarrdep stdout', 'a-b-c' + #10, Captured)
end;

{ Regression for BUG-20260906-implonly-extern-lost-on-cached-iface.

  Three units.  ExtLeaf declares an `external name` routine in its INTERFACE.
  GenDep declares a GENERIC class whose constructor calls that routine, and
  reaches ExtLeaf through its IMPLEMENTATION-section uses.  The consumer
  instantiates the generic.

  A generic instance's method bodies are cloned and RE-ANALYSED in the
  consumer's symbol table, so every symbol the template body names has to be
  resolvable there.  When GenDep is loaded from its cached .bif, its impl-only
  dep was collected for LINKING only and never semantically imported, so
  ext_strlen was absent and analysis failed with

      Semantic error: Undeclared function 'ext_strlen' at line 0 col 0

  The `line 0 col 0` is the signature of a symbol reached from an iface rather
  than parsed source.  Both compiles below must succeed: the first populates
  the .o cache, the second is the one that reads it back.

  (Inline bodies do NOT have this exposure — they are re-emitted, not
  re-analysed — which is why the fix is scoped to generic bodies.) }
procedure TSepCompileTests.TestGenericBodyImplOnlyDep_RoundTrip_WithoutSource;
const
  LeafSrc =
    '''
    unit ExtLeaf;
    interface
    function ext_strlen(S: PChar): Int64; external name 'strlen';
    implementation
    end.
    ''';
  DepSrc =
    '''
    unit GenDep;
    interface
    type
      TBox<T> = class
        FLen: Int;
        constructor Create(const AName: string);
      end;
    implementation
    uses ExtLeaf;
    constructor TBox<T>.Create(const AName: string);
    begin
      Self.FLen := Int32(ext_strlen(PChar(AName)))
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseGenDep;
    uses GenDep;
    var B: TBox<Int>;
    begin
      B := TBox<Int>.Create('hello');
      WriteLn(B.FLen)
    end.
    ''';
var
  Dir, LeafPas, DepPas, ProgPas, Bin1, Bin2: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  { A directory of its own: the second compile must read back exactly the .o
    files the first one wrote, with nothing else in scope. }
  Dir := FScratch + '/implonly_generic';
  ForceDirectories(Dir);
  LeafPas := Dir + '/extleaf.pas';
  DepPas  := Dir + '/gendep.pas';
  ProgPas := Dir + '/use_gendep.pas';
  Bin1    := Dir + '/use_gendep1';
  Bin2    := Dir + '/use_gendep2';

  WriteFile(LeafPas, LeafSrc);
  WriteFile(DepPas, DepSrc);
  WriteFile(ProgPas, ProgSrc);

  { First compile: no cache yet, everything comes from source. }
  Rc := RunBlaise(['--source', ProgPas, '--output', Bin1,
                   '--unit-path', Dir], Captured);
  AssertEquals('cold compile exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('gendep.o cached', FileExists(Dir + '/gendep.o'));

  Rc := RunBinary(Bin1, Captured);
  AssertEquals('cold exit code', 0, Rc);
  AssertEquals('cold stdout', '5' + #10, Captured);

  { Second compile: GenDep now loads from its cached .bif, and the generic
    body must still resolve ext_strlen through the impl-only dep. }
  Rc := RunBlaise(['--source', ProgPas, '--output', Bin2,
                   '--unit-path', Dir], Captured);
  AssertEquals('warm compile exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_gendep2 exists', FileExists(Bin2));

  Rc := RunBinary(Bin2, Captured);
  AssertEquals('warm exit code', 0, Rc);
  AssertEquals('warm stdout', '5' + #10, Captured)
end;

{ Regression for issue #107: a generic FUNCTION declared in a unit but never
  instantiated was code-generated as a template, whose `T`-typed locals have
  no resolved type — codegen raised "Variable 'MaxValue' has no resolved type
  — semantic pass required".  EmitStandaloneDefs skipped templates, but the
  unit-emission path (GenerateUnit/AppendUnit → EmitFuncDef) did not.  The
  unit must compile to an .o even when nothing uses the generic. }
procedure TSepCompileTests.TestUninstantiatedGenericFunc_InUnit_Compiles;
const
  DepSrc =
    '''
    unit MyMaxUnit;
    interface
    function Doubled(N: Int): Int;
    function FindMaxValue<T>(arr: array of T): T;
    implementation
    function Doubled(N: Int): Int;
    begin
      Result := N * 2
    end;
    function FindMaxValue<T>(arr: array of T): T;
    var
      MaxValue: T;
      x: UInt64;
    begin
      x := Low(arr);
      MaxValue := arr[0];
      while x <= High(arr) do
      begin
        if arr[x] > MaxValue then
          MaxValue := arr[x];
        Inc(x)
      end;
      Result := MaxValue
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseMyMax;
    uses MyMaxUnit;
    begin
      { Use only the non-generic routine — the generic stays uninstantiated. }
      WriteLn('Doubled(21) = ', Doubled(21))
    end.
    ''';
var
  DepPas, DepObj, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas  := FScratch + '/MyMaxUnit.pas';
  DepObj  := FScratch + '/MyMaxUnit.o';
  ProgPas := FScratch + '/use_mymax.pas';
  ProgBin := FScratch + '/use_mymax';

  { Step 1: compile the unit.  The uninstantiated generic template must be
    skipped by codegen — this is the step that previously crashed. }
  WriteFile(DepPas, DepSrc);
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
  AssertEquals('blaise(MyMaxUnit) exit code 0' + #10 + Captured, 0, Rc);
  AssertTrue('MyMaxUnit.o exists', FileExists(DepObj));

  { Step 2: a consumer that never instantiates the generic links and runs. }
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_mymax) exit code 0' + #10 + Captured, 0, Rc);
  AssertTrue('use_mymax exists', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_mymax exit code', 0, Rc);
  AssertEquals('use_mymax stdout', 'Doubled(21) = 42' + #10, Captured)
end;

{ Two units that each privately declare the SAME C function via
  `external name '...'` must both resolve calls to it.  Regression for a
  cross-unit clash in impl-only proc matching: the per-unit forward-decl
  fallback (FProcIndex.IndexOf) ignored unit ownership, so the second unit's
  external matched the FIRST unit's already-indexed decl and was never defined
  into its own scope -> "Undeclared function" at the call site. }
procedure TSepCompileTests.TestDuplicateExternalAcrossUnits_Compiles;
const
  UnitASrc =
    '''
    unit DupExtA;
    interface
    function LenA(const S: string): Int;
    implementation
    function _strlenA(S: Pointer): Int64; external name 'strlen';
    function LenA(const S: string): Int;
    begin
      Result := Int32(_strlenA(PChar(S)))
    end;
    end.
    ''';
  UnitBSrc =
    '''
    unit DupExtB;
    interface
    function LenB(const S: string): Int;
    implementation
    function _strlenA(S: Pointer): Int64; external name 'strlen';
    function LenB(const S: string): Int;
    begin
      Result := Int32(_strlenA(PChar(S)))
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseDupExt;
    uses DupExtA, DupExtB;
    begin
      WriteLn(LenA('abc') + LenB('defgh'))
    end.
    ''';
var
  APas, BPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  APas    := FScratch + '/DupExtA.pas';
  BPas    := FScratch + '/DupExtB.pas';
  ProgPas := FScratch + '/use_dupext.pas';
  ProgBin := FScratch + '/use_dupext';

  WriteFile(APas, UnitASrc);
  WriteFile(BPas, UnitBSrc);
  WriteFile(ProgPas, ProgSrc);

  { Single invocation: both units are picked up off the unit path and
    compiled alongside the program. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_dupext) exit code 0' + #10 + Captured, 0, Rc);
  AssertTrue('use_dupext exists', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_dupext exit code', 0, Rc);
  AssertEquals('use_dupext stdout', '8' + #10, Captured)
end;

procedure TSepCompileTests.TestNativeIncremental_MultiUnitClass_Compiles;
{ Incremental compilation (per-unit .o + embedded .bif) is the DEFAULT on the
  native backend (as it is on QBE).  Compile a program using a unit that
  declares a class (exercises the system-def suppression + global
  typeinfo.TObject and per-unit string literals in the unit object) WITHOUT any
  --incremental flag — the default path must produce a working binary and leave
  a per-unit .o behind. }
const
  UnitSrc =
    '''
    unit ShapesU;
    interface
    type
      TShape = class
        Name: string;
        function Describe: string;
      end;
    implementation
    function TShape.Describe: string;
    begin Result := 'shape:' + Name end;
    end.
    ''';
  ProgSrc =
    '''
    program UseShapes;
    uses ShapesU;
    var S: TShape;
    begin
      S := TShape.Create();
      S.Name := 'box';
      WriteLn(S.Describe());
      S.Free()
    end.
    ''';
var
  UnitPas, ProgPas, ProgBin, UnitObj: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitPas := FScratch + '/ShapesU.pas';
  ProgPas := FScratch + '/use_shapes.pas';
  ProgBin := FScratch + '/use_shapes';
  { Incremental writes the per-unit .o next to the output with a lowercased
    unit name (see UnitOPath in Blaise.pas). }
  UnitObj := FScratch + '/shapesu.o';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);
  DeleteFile(UnitObj);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_shapes) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_shapes exists', FileExists(ProgBin));
  AssertTrue('per-unit ShapesU.o cached', FileExists(UnitObj));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_shapes exit code', 0, Rc);
  AssertEquals('use_shapes stdout', 'shape:box' + #10, Captured)
end;

procedure TSepCompileTests.TestNativeNoIncremental_MultiUnitClass_Compiles;
{ --no-incremental opts out of the default per-unit .o emission: the same
  multi-unit-class program must still compile and run as a single whole-program
  object, and NO per-unit .o is left behind. }
const
  UnitSrc =
    '''
    unit ShapesU;
    interface
    type
      TShape = class
        Name: string;
        function Describe: string;
      end;
    implementation
    function TShape.Describe: string;
    begin Result := 'shape:' + Name end;
    end.
    ''';
  ProgSrc =
    '''
    program UseShapes;
    uses ShapesU;
    var S: TShape;
    begin
      S := TShape.Create();
      S.Name := 'box';
      WriteLn(S.Describe());
      S.Free()
    end.
    ''';
var
  UnitPas, ProgPas, ProgBin, UnitObj: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitPas := FScratch + '/ShapesU.pas';
  ProgPas := FScratch + '/use_shapes_ni.pas';
  ProgBin := FScratch + '/use_shapes_ni';
  UnitObj := FScratch + '/shapesu.o';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);
  DeleteFile(UnitObj);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native', '--no-incremental',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_shapes_ni) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_shapes_ni exists', FileExists(ProgBin));
  AssertFalse('no per-unit ShapesU.o with --no-incremental', FileExists(UnitObj));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_shapes_ni exit code', 0, Rc);
  AssertEquals('use_shapes_ni stdout', 'shape:box' + #10, Captured)
end;

function TSepCompileTests.RunProc(const AExe: string;
  const AArgs: array of string; out AStdout: string): Int;
var
  Proc:  TProcess;
  I:     Int;
  Chunk: string;
begin
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := AExe;
    for I := 0 to High(AArgs) do
      Proc.Parameters.Add(AArgs[I]);
    Proc.Execute();
    AStdout := '';
    repeat
      Chunk := Proc.ReadOutput();
      AStdout := AStdout + Chunk
    until (Chunk = '') and not Proc.Running;
    Proc.WaitOnExit();
    Result := Proc.ExitCode
  finally
    Proc.Free()
  end
end;

procedure TSepCompileTests.AssertNotStrongDef(const ANm, ASym, AWhere: string);
{ nm prints one line '<addr> <bind> <name>' per symbol: 'T'/'D' = strong
  text/data def (the GH #174 collision), 'W'/'V' = weak def (the fix), 'U' =
  external reference.  A base-class symbol re-defined by a leaf object
  must not be strong; weak or extern is fine.  (Blaise Pos is 0-based and
  returns -1 when not found.)

  Mach-O (a macOS host): BSD nm prints no weak letter -- a weak definition is
  still 'D' or 'T' -- so ANm is 'nm -m' output instead, one
  '<addr> (<seg>,<sect>) <binding> <name>' line per symbol, where the GH #174
  collision is an 'external' (strong) definition and the fix is 'weak
  external'.  Names carry the C '_' prefix and a unit global is '_g.<Name>'.
  A table the backend keeps object-LOCAL (arm64's published-method table is
  object-local, and so is its methods. label) cannot collide, so on Mach-O
  that symbol alone may be absent. }
var
  MName: string;
begin
  if HostTarget().OS = osMacOS then
  begin
    if ASym = 'rtl.platform.abi.0.GGh174' then
      MName := '_g.' + ASym
    else
      MName := '_' + ASym;
    { '(undefined) external' is a reference, not a definition }
    AssertTrue(ASym + ' must not be a strong external def in ' + AWhere +
      ' — GH #174', (Pos(') external ' + MName + #10, ANm + #10) < 0) or
      (Pos('(undefined) external ' + MName + #10, ANm + #10) >= 0));
    if Copy(ASym, 0, 8) <> 'methods.' then
      AssertTrue(ASym + ' must be weak in ' + AWhere + ' — GH #174',
        Pos(') weak external ' + MName + #10, ANm + #10) >= 0);
    Exit
  end;
  { Present at all — a trailing-newline exact match so a prefix (e.g.
    typeinfo.TGh174Base) is not matched by a search for a shorter name. }
  AssertTrue(ASym + ' present in ' + AWhere,
    Pos(' ' + ASym + #10, ANm + #10) >= 0);
  { Neither strong-text (' T ') nor strong-data (' D ') binding for it. }
  AssertTrue(ASym + ' must not be a strong text def in ' + AWhere +
    ' — GH #174', Pos(' T ' + ASym + #10, ANm + #10) < 0);
  AssertTrue(ASym + ' must not be a strong data def in ' + AWhere +
    ' — GH #174', Pos(' D ' + ASym + #10, ANm + #10) < 0)
end;

procedure TSepCompileTests.TestNoIncremental_RtlUnitClass_ArchiveLinks;
{ GH #174: two leaf units, each USING a shared RTL base unit that
  declares a class + a unit global, are each compiled STANDALONE with
  --no-incremental (the runtime/Makefile archive-producer path).  Because the
  base unit is inlined into both, every inlining object re-DEFINES its class
  typeinfo/vtable/_FieldCleanup and its global.  Before the fix each such
  definition was STRONG (a gas .globl), so archiving the two leaves and linking
  a puller that pulls BOTH failed with 'multiple definition of
  typeinfo.TGh174Base' / GGh174.  The fix emits them WEAK; nm must show 'W'/'V'
  (weak), never 'T'/'D' (strong), for the base class's symbols and global in the
  leaf objects.  Asserting the binding directly (rather than driving a full
  archive link) isolates THIS defect from the orthogonal fact that a
  --no-incremental object also inlines its runtime.* deps. }
const
  { The base is ABSTRACT and published and implements an interface, so it emits
    the FULL set of per-class symbols an inlining object re-defines —
    typeinfo/vtable/_FieldCleanup/methods/itab/impllist — plus a unit
    global, while emitting NO concrete method body of its own (Kind is abstract;
    the override lives in each leaf).  Every one of those definitions must be
    weak.  (A concrete base method body is a separate, still-latent case not
    exercised here: no RTL class today declares one.) }
  BaseSrc =
    '''
    unit rtl.platform.abi;
    interface
    type
      IGh174 = interface
        function Kind: string;
      end;
      TGh174Base = class(IGh174)
        Tag: Int;
      published
        function Kind: string; virtual; abstract;
      end;
    var GGh174: TGh174Base;
    implementation
    end.
    ''';
  LeafASrc =
    '''
    unit gh174a;
    interface
    uses rtl.platform.abi;
    function MakeGh174A: TGh174Base;
    implementation
    type TGh174A = class(TGh174Base) function Kind: string; override; end;
    function TGh174A.Kind: string; begin Result := 'A' end;
    function MakeGh174A: TGh174Base; begin Result := TGh174A.Create() end;
    end.
    ''';
  LeafBSrc =
    '''
    unit gh174b;
    interface
    uses rtl.platform.abi;
    function MakeGh174B: TGh174Base;
    implementation
    type TGh174B = class(TGh174Base) function Kind: string; override; end;
    function TGh174B.Kind: string; begin Result := 'B' end;
    function MakeGh174B: TGh174Base; begin Result := TGh174B.Create() end;
    end.
    ''';

  Syms: array[0..6] of string = (
    'typeinfo.rtl.platform.abi.0.TGh174Base', 'vtable.rtl.platform.abi.0.TGh174Base',
    '_FieldCleanup.rtl.platform.abi.0.TGh174Base',
    'methods.rtl.platform.abi.0.TGh174Base', 'impllist.rtl.platform.abi.0.TGh174Base',
    'typeinfo.rtl.platform.abi.0.IGh174', 'rtl.platform.abi.0.GGh174');
var
  BasePas, LeafAPas, LeafBPas: string;
  BaseObj, LeafAObj, LeafBObj: string;
  Captured, NmA, NmB, Itab: string;
  Rc, I: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  BasePas  := FScratch + '/rtl.platform.abi.pas';
  LeafAPas := FScratch + '/gh174a.pas';
  LeafBPas := FScratch + '/gh174b.pas';
  { Objects go in a subdir that is NOT on --unit-path, so each leaf INLINES the
    base unit from source (--no-incremental) rather than auto-discovering a
    prebuilt base.o and importing it externally — matching runtime/Makefile,
    whose .o outputs land in target/ while --unit-path points at the sources.
    This is what makes every leaf re-define the base symbols. }
  ForceDirectories(FScratch + '/obj');
  BaseObj  := FScratch + '/obj/rtl.platform.abi.o';
  LeafAObj := FScratch + '/obj/gh174a.o';
  LeafBObj := FScratch + '/obj/gh174b.o';

  WriteFile(BasePas, BaseSrc);
  WriteFile(LeafAPas, LeafASrc);
  WriteFile(LeafBPas, LeafBSrc);

  { Compile each unit STANDALONE with --no-incremental + native/internal — the
    exact recipe runtime/Makefile uses to build blaise_rtl.a members. }
  Rc := RunBlaise(['--source', BasePas, '--output', BaseObj,
                   '--backend', 'native', '--assembler', 'internal',
                   '--no-incremental', '--rtl-src', FScratch], Captured);
  AssertEquals('compile base (out: ' + Captured + ')', 0, Rc);
  Rc := RunBlaise(['--source', LeafAPas, '--output', LeafAObj,
                   '--backend', 'native', '--assembler', 'internal',
                   '--no-incremental', '--rtl-src', FScratch], Captured);
  AssertEquals('compile leaf A (out: ' + Captured + ')', 0, Rc);
  Rc := RunBlaise(['--source', LeafBPas, '--output', LeafBObj,
                   '--backend', 'native', '--assembler', 'internal',
                   '--no-incremental', '--rtl-src', FScratch], Captured);
  AssertEquals('compile leaf B (out: ' + Captured + ')', 0, Rc);

  { arm64 names the interface without its unit }
  if HostTarget().CPU = cpuArm64 then
    Itab := 'itab.rtl.platform.abi.0.TGh174Base.IGh174'
  else
    Itab := 'itab.rtl.platform.abi.0.TGh174Base.rtl.platform.abi.0.IGh174';

  { Both leaf objects inline the base unit, so each re-defines the base class's
    symbols and the global.  None of these may be a STRONG local
    definition, or two members collide when archived + both pulled. }
  { Mach-O: 'nm -m' spells the binding out (see AssertNotStrongDef) }
  if HostTarget().OS = osMacOS then
  begin
    Rc := RunProc('nm', ['-m', LeafAObj], NmA);
    AssertEquals('nm leaf A', 0, Rc);
    Rc := RunProc('nm', ['-m', LeafBObj], NmB);
    AssertEquals('nm leaf B', 0, Rc)
  end
  else
  begin
    Rc := RunProc('nm', [LeafAObj], NmA);
    AssertEquals('nm leaf A', 0, Rc);
    Rc := RunProc('nm', [LeafBObj], NmB);
    AssertEquals('nm leaf B', 0, Rc)
  end;

  for I := 0 to High(Syms) do
  begin
    AssertNotStrongDef(NmA, Syms[I], 'leaf A');
    AssertNotStrongDef(NmB, Syms[I], 'leaf B');
  end;
  AssertNotStrongDef(NmA, Itab, 'leaf A');
  AssertNotStrongDef(NmB, Itab, 'leaf B');
end;

procedure TSepCompileTests.TestNativeImplSectionClass_Compiles;
{ A class declared entirely in a unit's IMPLEMENTATION section, used by an
  interface-exported routine of that unit.  The unit object must emit the
  class's method bodies, typeinfo, vtable and _FieldCleanup so the call site
  links.  Native default (incremental) path. }
const
  UnitSrc =
    '''
    unit ImplCls;
    interface
    function MakeAndGet: Int;
    implementation
    type
      TFoo = class
        FX: Int;
        constructor Create(AX: Int);
        function GetX: Int;
      end;
    constructor TFoo.Create(AX: Int);
    begin FX := AX end;
    function TFoo.GetX: Int;
    begin Result := FX end;
    function MakeAndGet: Int;
    var F: TFoo;
    begin
      F := TFoo.Create(7);
      Result := F.GetX();
      F.Free()
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseImplCls;
    uses ImplCls;
    begin
      WriteLn(MakeAndGet())
    end.
    ''';
var
  UnitPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitPas := FScratch + '/ImplCls.pas';
  ProgPas := FScratch + '/use_implcls.pas';
  ProgBin := FScratch + '/use_implcls';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_implcls) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_implcls exists', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_implcls exit code', 0, Rc);
  AssertEquals('use_implcls stdout', '7' + #10, Captured)
end;

procedure TSepCompileTests.TestNativeImplSectionMetaclassInInit_Runs;
{ The unit's INITIALIZATION block references an impl-section class as a metaclass
  value (assigns the class to a `class of` global).  Before the
  DefineOwningUnit re-assertion fix, per-unit codegen emitted that metaclass ref
  under a bare, undefined `typeinfo.<TFoo>` symbol, linking to garbage and
  crashing at runtime.  Native (default) path. }
const
  UnitSrc =
    '''
    unit ImplMetaN;
    interface
    function MakeViaMeta: Int;
    implementation
    type
      TFoo = class
        FX: Int;
        constructor Create;
        function GetX: Int;
      end;
      TFooClass = class of TFoo;
    var
      GCls: TFooClass;
    constructor TFoo.Create;
    begin FX := 42 end;
    function TFoo.GetX: Int;
    begin Result := FX end;
    function MakeViaMeta: Int;
    var F: TFoo;
    begin
      F := GCls.Create();
      Result := F.GetX();
      F.Free()
    end;
    initialization
      GCls := TFoo;
    end.
    ''';
  ProgSrc =
    '''
    program UseImplMetaN;
    uses ImplMetaN;
    begin
      WriteLn(MakeViaMeta())
    end.
    ''';
var
  UnitPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitPas := FScratch + '/ImplMetaN.pas';
  ProgPas := FScratch + '/use_implmetan.pas';
  ProgBin := FScratch + '/use_implmetan';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_implmetan) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_implmetan exists', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_implmetan exit code', 0, Rc);
  AssertEquals('use_implmetan stdout', '42' + #10, Captured)
end;

procedure TSepCompileTests.TestImplSectionClass_DoesNotLeakCrossUnit;
{ A class declared in unit A's IMPLEMENTATION section is private to A.  A second
  unit B that never `uses` A must NOT see it — referencing it must be a compile
  error, not a silent success via the flat global scope.  (Both A and B sit on
  the same unit path, so before the fix B resolved A's impl class by leak.) }
const
  UnitASrc =
    '''
    unit LeakA;
    interface
    procedure Noop;
    implementation
    type
      TPrivate = class
        V: Int;
      end;
    procedure Noop; begin end;
    end.
    ''';
  UnitBSrc =
    '''
    unit LeakB;
    interface
    function Use: Int;
    implementation
    function Use: Int;
    var X: TPrivate;       // LeakB does NOT use LeakA — must be unknown
    begin
      X := TPrivate.Create();
      Result := X.V;
      X.Free()
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseLeak;
    uses LeakA, LeakB;
    begin
      WriteLn(Use())
    end.
    ''';
var
  UnitAPas, UnitBPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitAPas := FScratch + '/LeakA.pas';
  UnitBPas := FScratch + '/LeakB.pas';
  ProgPas  := FScratch + '/use_leak.pas';
  ProgBin  := FScratch + '/use_leak';

  WriteFile(UnitAPas, UnitASrc);
  WriteFile(UnitBPas, UnitBSrc);
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertTrue('compile must FAIL (impl-section class is unit-private), out: '
             + Captured, Rc <> 0);
  AssertTrue('error names the unknown type TPrivate, out: ' + Captured,
             Pos('TPrivate', Captured) >= 0)
end;

procedure TSepCompileTests.TestNativeIncremental_UnitUsesUnit_Compiles;
{ Compile a UNIT that uses another unit, in unit-mode (--source <unit>.pas
  --output <unit>.o), via the default incremental path.  This is the runtime
  Makefile's exact invocation and used to segfault (nil Prog.SymbolTable in the
  incremental worker setup).  A program that uses the compiled unit must then
  build and run, proving the per-unit object is correct. }
const
  BaseSrc =
    '''
    unit BaseU;
    interface
    type TFoo = record A: Int; end;
    function MakeFoo(N: Int): TFoo;
    implementation
    function MakeFoo(N: Int): TFoo;
    begin Result.A := N end;
    end.
    ''';
  DerivedSrc =
    '''
    unit DerivedU;
    interface
    uses BaseU;
    function Doubled(N: Int): Int;
    implementation
    function Doubled(N: Int): Int;
    var F: TFoo;
    begin F := MakeFoo(N); Result := F.A * 2 end;
    end.
    ''';
  ProgSrc =
    '''
    program UseDerived;
    uses DerivedU;
    begin
      WriteLn(Doubled(21))
    end.
    ''';
var
  BasePas, DerivedPas, DerivedObj, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  BasePas    := FScratch + '/BaseU.pas';
  DerivedPas := FScratch + '/DerivedU.pas';
  DerivedObj := FScratch + '/derivedu.o';
  ProgPas    := FScratch + '/use_derived.pas';
  ProgBin    := FScratch + '/use_derived';

  WriteFile(BasePas, BaseSrc);
  WriteFile(DerivedPas, DerivedSrc);
  DeleteFile(DerivedObj);

  { Unit-mode incremental compile: this is the call that crashed. }
  Rc := RunBlaise(['--source', DerivedPas, '--output', DerivedObj,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(DerivedU unit) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('DerivedU.o exists', FileExists(DerivedObj));

  { The emitted unit object must be usable: build + run a program over it. }
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_derived) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_derived exists', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_derived exit code', 0, Rc);
  AssertEquals('use_derived stdout', '42' + #10, Captured)
end;

procedure TSepCompileTests.TestNativeIncremental_FloatFieldRead_InUnit;
const
  UnitSrc =
    '''
    unit NumU;
    interface
    type
      TNum = class
        FFloat: Float64;
        procedure SetF(v: Float64);
        function GetF: Float64;
      end;
    implementation
    procedure TNum.SetF(v: Float64); begin FFloat := v; end;
    function TNum.GetF: Float64; begin Result := FFloat; end;
    end.
    ''';
  ProgSrc =
    '''
    program UseNum;
    uses NumU;
    var N: TNum;
    begin
      N := TNum.Create();
      N.SetF(3.5);
      WriteLn(N.GetF());
      N.Free()
    end.
    ''';
var
  UnitPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitPas := FScratch + '/NumU.pas';
  ProgPas := FScratch + '/use_num.pas';
  ProgBin := FScratch + '/use_num';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);

  { Incremental (per-unit .o) is the default; NumU is compiled to numu.o, whose
    GetF must read FFloat from Self+offset, not a global symbol. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_num) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_num exists', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_num exit code', 0, Rc);
  AssertEquals('use_num stdout', '3.5' + #10, Captured)
end;

procedure TSepCompileTests.TestIncrementalRebuild_ImplOnlyUses_KeepsLinkLibs;
const
  { HelperU binds a library that does not exist, so the library either
    shows in the link error (Mach-O and PE resolve libraries at link time)
    or in the binary (ELF records a DT_NEEDED and resolves at run time). }
  HelperSrc =
    '''
    unit HelperU;
    interface
    function HelperVal: Int;
    implementation
    function nope(X: Int): Int; external 'nosuchlib_blaise_xyz' name 'nope';
    function HelperVal: Int;
    begin
      if ParamCount() > 5 then Result := nope(1) else Result := 42
    end;
    end.
    ''';
  MidSrc =
    '''
    unit MidU;
    interface
    function MidVal: Int;
    implementation
    uses HelperU;
    function MidVal: Int;
    begin Result := HelperVal() + 1 end;
    end.
    ''';
  ProgSrc =
    '''
    program UseMid;
    uses MidU;
    begin
      WriteLn(MidVal())
    end.
    ''';
  LibName = 'nosuchlib_blaise_xyz';
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Build: Int;

  function LibraryBound(): Boolean;
  begin
    Result := (Pos(LibName, Captured) >= 0) or
      (FileExists(ProgBin) and (Pos(LibName, ReadFile(ProgBin)) >= 0));
  end;

begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  ProgPas  := FScratch + '/use_mid_lib.pas';
  ProgBin  := FScratch + '/use_mid_lib';
  CacheDir := FScratch + '/units-impl-lib';
  WriteFile(FScratch + '/HelperU.pas', HelperSrc);
  WriteFile(FScratch + '/MidU.pas', MidSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  { Build 1 compiles every unit from source; build 2 takes MidU from the
    cache, so HelperU is reached only as a link-only dependency. }
  for Build := 1 to 2 do
  begin
    if FileExists(ProgBin) then
      DeleteFile(ProgBin);
    RunBlaise(['--source', ProgPas, '--output', ProgBin,
               '--unit-cache', CacheDir,
               '--unit-path', FScratch], Captured);
    AssertTrue('build ' + IntToStr(Build) + ' binds ' + LibName +
      ' (out: ' + Captured + ')', LibraryBound());
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_ImplOnlyUses_LinksDependency;
const
  HelperSrc =
    '''
    unit HelperU;
    interface
    function HelperVal: Int;
    implementation
    function HelperVal: Int;
    begin Result := 42 end;
    end.
    ''';
  { MidU uses HelperU only in its IMPLEMENTATION section — HelperU does not
    appear in MidU's interface, so MidU's .bif must still record it as an
    implementation-section dependency. }
  MidSrc =
    '''
    unit MidU;
    interface
    function MidVal: Int;
    implementation
    uses HelperU;
    function MidVal: Int;
    begin Result := HelperVal() + 1 end;
    end.
    ''';
  ProgSrc =
    '''
    program UseMid;
    uses MidU;
    begin
      WriteLn(MidVal())
    end.
    ''';
var
  HelperPas, MidPas, ProgPas, ProgBin, CacheDir: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  HelperPas := FScratch + '/HelperU.pas';
  MidPas    := FScratch + '/MidU.pas';
  ProgPas   := FScratch + '/use_mid.pas';
  ProgBin   := FScratch + '/use_mid';
  CacheDir  := FScratch + '/units-impl';

  WriteFile(HelperPas, HelperSrc);
  WriteFile(MidPas, MidSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  { Build 1 (clean cache): every unit is parsed from source, so HelperU's
    object is linked.  This populates the cache with .o/.bif for MidU and
    HelperU. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 run exit code', 0, Rc);
  AssertEquals('build1 stdout', '43' + #10, Captured);

  { Build 2 (populated cache): MidU is now loaded from its cached iface.
    The loader must still pull in HelperU (MidU's impl-only dependency) and
    link helperu.o — otherwise the link drops it and the program aborts at
    run time with an undefined symbol. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_mid exists after rebuild', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code (impl-only dep must be linked)', 0, Rc);
  AssertEquals('build2 stdout', '43' + #10, Captured)
end;

{ BUG-20261027-warm-rebuild-arm64-backend-fieldcleanup.

  A TWO-level implementation-only chain: MidE impl-uses HelperE, which
  impl-uses LeafE.  After LeafE is edited, MidE and HelperE are unchanged.
  MidE loads from its cache, so HelperE is collected as a link-only object,
  and the collector recursed into LeafE, found its object stale and simply
  dropped it: LeafE was neither linked nor recompiled, and the link failed
  with an undefined LeafE symbol.  (In the compiler this is
  blaise.codegen.toolkit, itself reached link-only, impl-using the arm64
  backend.)  One level deep, the cached consumer's staleness check already
  caught it, which is why the single-level test above never saw this. }
procedure TSepCompileTests.TestIncrementalRebuild_ImplOnlyDepEdited_Recompiles;
const
  LeafSrcV1 =
    '''
    unit LeafE;
    interface
    function LeafVal: Int;
    implementation
    function LeafVal: Int;
    begin Result := 42 end;
    end.
    ''';
  LeafSrcV2 =
    '''
    unit LeafE;
    interface
    function LeafVal: Int;
    implementation
    function LeafVal: Int;
    begin Result := 50 end;
    end.
    ''';
  HelperSrc =
    '''
    unit HelperE;
    interface
    function HelperVal: Int;
    implementation
    uses LeafE;
    function HelperVal: Int;
    begin Result := LeafVal() + 1 end;
    end.
    ''';
  MidSrc =
    '''
    unit MidE;
    interface
    function MidVal: Int;
    implementation
    uses HelperE;
    function MidVal: Int;
    begin Result := HelperVal() + 1 end;
    end.
    ''';
  ProgSrc =
    '''
    program UseMidE;
    uses MidE;
    begin
      WriteLn(MidVal())
    end.
    ''';
var
  Dir, LeafPas, ProgPas, ProgBin, CacheDir: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir := FScratch + '/implonly_edit';
  ForceDirectories(Dir);
  LeafPas := Dir + '/leafe.pas';
  ProgPas := Dir + '/use_mide.pas';
  ProgBin := Dir + '/use_mide';
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);

  WriteFile(LeafPas, LeafSrcV1);
  WriteFile(Dir + '/helpere.pas', HelperSrc);
  WriteFile(Dir + '/mide.pas', MidSrc);
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 stdout', '44' + #10, Captured);

  WriteFile(LeafPas, LeafSrcV2);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 runs the edited impl-only dependency', '52' + #10,
    Captured)
end;

{ BUG-20260918-generic-body-edit-skips-consumer-rebuild.

  A generic's method bodies are cloned and RE-ANALYSED in the CONSUMER, so the
  consumer's object physically contains code generated from the template's
  body.  Its cache validity therefore depends on the declaring unit's BODY —
  which no interface hash can see, because editing a method body leaves the
  interface unchanged.

  The loader already propagates staleness for that reason (a dependency taken
  via the source path forces the dependent to recompile), but it only scanned
  INTERFACE uses.  A generic instantiated from a unit's IMPLEMENTATION section
  is just as real a code dependency, so the consumer kept its stale
  monomorphisation and the program silently ran the OLD body.

  The uses clause below is deliberately in ConsumerU's IMPLEMENTATION section:
  with it in the interface this passes even against the broken compiler. }
procedure TSepCompileTests.TestIncrementalRebuild_ImplOnlyGenericBodyEdit_Rebuilds;
const
  GenSrcV1 =
    '''
    unit GBodyDep;
    interface
    type
      TGBox<T> = class
        function Tag(): Int;
      end;
    implementation
    function TGBox<T>.Tag(): Int;
    begin
      Result := 111
    end;
    end.
    ''';
  { Identical but for the body's constant — the INTERFACE is byte-for-byte the
    same, which is the whole point. }
  GenSrcV2 =
    '''
    unit GBodyDep;
    interface
    type
      TGBox<T> = class
        function Tag(): Int;
      end;
    implementation
    function TGBox<T>.Tag(): Int;
    begin
      Result := 222
    end;
    end.
    ''';
  ConsumerSrc =
    '''
    unit ConsumerU;
    interface
    function Run(): Int;
    implementation
    uses GBodyDep;
    function Run(): Int;
    var B: TGBox<Int>;
    begin
      B := TGBox<Int>.Create();
      Result := B.Tag();
      B.Free()
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseGBody;
    uses ConsumerU;
    begin
      WriteLn(Run())
    end.
    ''';
var
  GenPas, ConsPas, ProgPas, Bin1, Bin2, CacheDir, Dir: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir      := FScratch + '/gbody_implonly';
  ForceDirectories(Dir);
  GenPas   := Dir + '/gbodydep.pas';
  ConsPas  := Dir + '/consumeru.pas';
  ProgPas  := Dir + '/use_gbody.pas';
  Bin1     := Dir + '/use_gbody1';
  Bin2     := Dir + '/use_gbody2';
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);

  WriteFile(GenPas, GenSrcV1);
  WriteFile(ConsPas, ConsumerSrc);
  WriteFile(ProgPas, ProgSrc);

  { Build 1 (cold cache): everything from source; ConsumerU's object is
    written carrying a monomorphisation of the v1 body. }
  Rc := RunBlaise(['--source', ProgPas, '--output', Bin1,
                   '--unit-cache', CacheDir,
                   '--unit-path', Dir], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Bin1, Captured);
  AssertEquals('build1 run exit code', 0, Rc);
  AssertEquals('build1 stdout', '111' + #10, Captured);

  { Edit ONLY the generic's body.  ConsumerU's own source is untouched and
    GBodyDep's interface is unchanged, so nothing but the body differs. }
  WriteFile(GenPas, GenSrcV2);

  { Build 2 (warm cache): GBodyDep is correctly detected stale and recompiled.
    ConsumerU must follow it — it instantiated the generic, so its cached
    object holds the old body.  Before the fix this printed 111. }
  Rc := RunBlaise(['--source', ProgPas, '--output', Bin2,
                   '--unit-cache', CacheDir,
                   '--unit-path', Dir], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Bin2, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 must run the NEW generic body', '222' + #10, Captured)
end;

{ A generic instance used by two units was emitted only by the first unit
  compiled: the second found it in the program's symbol table and referenced
  the first unit's copy.  When the first unit stopped using the generic, a
  warm build recompiled it, reused the second unit's cached object, and the
  link failed on the instance's undefined methods
  (BUG-20261030-generic-instance-owner-cache).  Each unit that uses an
  instance now emits its own weak copy. }
procedure TSepCompileTests.TestIncrementalRebuild_SharedGenericInstance_OtherUserDrops;
const
  BoxSrc =
    '''
    unit SBox;
    interface
    type
      TSBox<T> = class
        V: T;
        procedure Put(A: T);
      end;
    implementation
    procedure TSBox<T>.Put(A: T);
    begin
      V := A
    end;
    end.
    ''';
  FirstV1 =
    '''
    unit SFirst;
    interface
    function First(): Int32;
    implementation
    uses SBox;
    function First(): Int32;
    var B: TSBox<Int32>;
    begin
      B := TSBox<Int32>.Create();
      B.Put(1);
      Result := B.V
    end;
    end.
    ''';
  FirstV2 =
    '''
    unit SFirst;
    interface
    function First(): Int32;
    implementation
    function First(): Int32;
    begin
      Result := 10
    end;
    end.
    ''';
  SecondSrc =
    '''
    unit SSecond;
    interface
    function Second(): Int32;
    implementation
    uses SBox;
    function Second(): Int32;
    var B: TSBox<Int32>;
    begin
      B := TSBox<Int32>.Create();
      B.Put(2);
      Result := B.V
    end;
    end.
    ''';
  ProgSrc =
    '''
    program SharedInst;
    uses SFirst, SSecond;
    begin
      WriteLn(First() + Second())
    end.
    ''';
var
  Dir, CacheDir, FirstPas, ProgPas, Bin1, Bin2, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir      := FScratch + '/shared_instance';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  FirstPas := Dir + '/sfirst.pas';
  ProgPas  := Dir + '/sharedinst.pas';
  Bin1     := Dir + '/sharedinst1';
  Bin2     := Dir + '/sharedinst2';
  WriteFile(Dir + '/sbox.pas', BoxSrc);
  WriteFile(FirstPas, FirstV1);
  WriteFile(Dir + '/ssecond.pas', SecondSrc);
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', Bin1,
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Bin1, Captured);
  AssertEquals('build1 stdout', '3' + #10, Captured);

  { SFirst no longer uses the generic; SSecond is untouched and is reused
    from the cache. }
  WriteFile(FirstPas, FirstV2);
  Rc := RunBlaise(['--source', ProgPas, '--output', Bin2,
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Bin2, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout', '12' + #10, Captured)
end;

procedure TSepCompileTests.TestIncrementalRebuild_ImportedInstanceStaysOutOfOtherUnits;
const
  PosSrc =
    '''
    unit upos;
    interface
    uses Generics.Collections;
    type
      TPos = record
        X: Int32;
        class operator Equal(const A, B: TPos): Boolean;
      end;
      THolder = class
      public
        Items: TList<TPos>;
        constructor Create();
        function Has(const P: TPos): Boolean;
      end;
    implementation
    class operator TPos.Equal(const A, B: TPos): Boolean;
    begin
      Result := A.X = B.X
    end;
    constructor THolder.Create();
    begin
      Items := TList<TPos>.Create()
    end;
    function THolder.Has(const P: TPos): Boolean;
    begin
      Result := Items.IndexOf(P) >= 0
    end;
    end.
    ''';
  OtherV1 =
    '''
    unit uother;
    interface
    function Answer(): Int32;
    implementation
    function Answer(): Int32;
    begin
      Result := 42
    end;
    end.
    ''';
  OtherV2 =
    '''
    unit uother;
    interface
    function Answer(): Int32;
    implementation
    function Answer(): Int32;
    begin
      Result := 43
    end;
    end.
    ''';
  LibSrc =
    '''
    program ImpLib;
    uses upos, uother;
    begin
      WriteLn(THolder.Create().Items.Count + Answer())
    end.
    ''';
  AppSrc =
    '''
    program ImpApp;
    uses uother;
    begin
      WriteLn(Answer())
    end.
    ''';
var
  Dir, CacheDir, OtherPas, LibPas, AppPas, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir      := FScratch + '/imported_instance';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  OtherPas := Dir + '/uother.pas';
  LibPas   := Dir + '/implib.pas';
  AppPas   := Dir + '/impapp.pas';
  WriteFile(Dir + '/upos.pas', PosSrc);
  WriteFile(OtherPas, OtherV1);
  WriteFile(LibPas, LibSrc);
  { The units use Generics.Collections: name the stdlib, as a host without
    a blaise.cfg (the FreeBSD cross-check) does not find it otherwise. }
  WriteFile(AppPas, AppSrc);

  Rc := RunBlaise(['--source', LibPas, '--output', Dir + '/implib1',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);

  { Only uother changes; upos comes from the cache, so TList<TPos> is
    created while importing its interface. }
  WriteFile(OtherPas, OtherV2);
  Rc := RunBlaise(['--source', LibPas, '--output', Dir + '/implib2',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('warm rebuild exit code (out: ' + Captured + ')', 0, Rc);

  { A program that uses only uother links uother's fresh object alone. }
  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/impapp',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('uother-only program exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/impapp', Captured);
  AssertEquals('uother-only program run exit code', 0, Rc);
  AssertEquals('uother-only program stdout', '43' + #10, Captured)
end;

procedure TSepCompileTests.TestWarmRebuild_ImportedWeakAndUnretainedFieldsStayNonOwning;
const
  BaseSrc =
    '''
    unit ubasew;
    interface
    type
      TBase = class
        FName: string;
        [Weak] FPrev: TObject;
        [Unretained] FRaw: TObject;
        procedure Remember(AObj: TObject);
      end;
    implementation
    procedure TBase.Remember(AObj: TObject);
    begin
      FPrev := AObj;
      FRaw := AObj
    end;
    end.
    ''';
  DerivedV1 =
    '''
    unit uderivedw;
    interface
    uses ubasew;
    type
      TDerived = class(TBase)
        FOwned: TObject;
        [Weak] FParent: TObject;
      end;
    implementation
    end.
    ''';
  DerivedV2 =
    '''
    unit uderivedw;
    interface
    uses ubasew;
    type
      TDerived = class(TBase)
        FOwned: TObject;
        [Weak] FParent: TObject;
      end;
    implementation
    { edited: rebuilt against ubasew's cached interface }
    end.
    ''';
  AppSrc =
    '''
    program WeakApp;
    uses ubasew, uderivedw;
    type
      PI32 = ^Int32;
    function RC(P: Pointer): Int32;
    begin
      Result := PI32(P - 16)^
    end;
    var
      Target: TObject;
      D: TDerived;
    begin
      Target := TObject.Create();
      D := TDerived.Create();
      D.Remember(Target);
      D.FParent := Target;
      D.FPrev := Target;
      D.FRaw := Target;
      D.FOwned := TObject.Create();
      Write(RC(Pointer(Target)), ' ');
      D := nil;
      WriteLn(RC(Pointer(Target)))
    end.
    ''';
var
  Dir, CacheDir, DerivedPas, AppPas, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir      := FScratch + '/imported_weak_fields';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  DerivedPas := Dir + '/uderivedw.pas';
  AppPas     := Dir + '/weakapp.pas';
  WriteFile(Dir + '/ubasew.pas', BaseSrc);
  WriteFile(DerivedPas, DerivedV1);
  WriteFile(AppPas, AppSrc);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/weakapp1',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/weakapp1', Captured);
  AssertEquals('cold build: only Target holds Target', '1 1' + #10, Captured);

  { uderivedw (and the program) now compile against ubasew's cached
    interface. }
  WriteFile(DerivedPas, DerivedV2);
  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/weakapp2',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('warm rebuild exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/weakapp2', Captured);
  AssertEquals('warm rebuild: the imported fields still take no reference',
    '1 1' + #10, Captured)
end;

procedure TSepCompileTests.TestWarmRebuild_WeakUnitGlobalsZeroOnTargetDeath;
const
  UnitSrc =
    '''
    unit uweakg;
    interface
    type
      TNode = class
      public
        destructor Destroy(); override;
      end;
    var
      [Weak] UW: TNode;
      [Unretained] UU: TObject;
      Dtors: Int;
    threadvar
      [Weak] TW: TNode;
    procedure StoreImpl(A: TNode);
    function ImplIsNil(): Boolean;
    implementation
    var
      [Weak] IW: TNode;
    destructor TNode.Destroy();
    begin
      Dtors := Dtors + 1;
      inherited Destroy();
    end;
    procedure StoreImpl(A: TNode);
    begin
      IW := A;
    end;
    function ImplIsNil(): Boolean;
    begin
      Result := IW = nil;
    end;
    end.
    ''';
  AppV1 =
    '''
    program WeakGApp;
    uses uweakg;
    type
      PI32 = ^Int32;
    function RC(P: Pointer): Int32;
    begin
      Result := PI32(P - 16)^
    end;
    var
      S: TNode;
      O: TObject;
    begin
      O := TObject.Create();
      UU := O;
      Write(RC(Pointer(O)), ' ');
      S := TNode.Create();
      UW := S;
      TW := S;
      StoreImpl(S);
      Write(RC(Pointer(S)), ' ');
      S := nil;
      WriteLn(Dtors, ' ', UW = nil, ' ', TW = nil, ' ', ImplIsNil())
    end.
    ''';
var
  Dir, CacheDir, AppPas, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir      := FScratch + '/weak_unit_globals';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  AppPas   := Dir + '/weakgapp.pas';
  WriteFile(Dir + '/uweakg.pas', UnitSrc);
  WriteFile(AppPas, AppV1);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/weakgapp1',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/weakgapp1', Captured);
  AssertEquals('weakgapp1 exit code (out: ' + Captured + ')', 0, Rc);
  AssertEquals('cold build: no reference taken, every weak global nil',
    '1 1 1 TRUE TRUE TRUE' + #10, UpperCase(Captured));

  { the program, edited, now compiles against uweakg's cached interface }
  WriteFile(AppPas, AppV1 + '{ edited }' + #10);
  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/weakgapp2',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('warm rebuild exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/weakgapp2', Captured);
  AssertEquals('weakgapp2 exit code (out: ' + Captured + ')', 0, Rc);
  AssertEquals('warm rebuild: the imported globals stay weak / unretained',
    '1 1 1 TRUE TRUE TRUE' + #10, UpperCase(Captured))
end;

procedure TSepCompileTests.TestWarmRebuild_WeakStaticVarsZeroOnTargetDeath;
const
  UnitSrc =
    '''
    unit uweaks;
    interface
    type
      TNode = class
      public
        destructor Destroy(); override;
      end;
      TReg = class
      public
        static var [Weak] Current: TNode;
        static var [Unretained] Raw: TObject;
        static procedure Track(A: TNode);
        static function TrackedIsNil(): Boolean;
      end;
      TRecReg = record
        static var [Weak] Last: TNode;
      end;
      TGReg<T> = class
      public
        static var [Weak] Item: T;
      end;
    var
      Dtors: Int;
    implementation
    destructor TNode.Destroy();
    begin
      Dtors := Dtors + 1;
      inherited Destroy();
    end;
    static procedure TReg.Track(A: TNode);
    begin
      Current := A;
    end;
    static function TReg.TrackedIsNil(): Boolean;
    begin
      Result := Current = nil;
    end;
    end.
    ''';
  AppV1 =
    '''
    program WeakSApp;
    uses uweaks;
    type
      PI32 = ^Int32;
    function RC(P: Pointer): Int32;
    begin
      Result := PI32(P - 16)^
    end;
    var
      S: TNode;
      O: TObject;
    begin
      O := TObject.Create();
      TReg.Raw := O;
      Write(RC(Pointer(O)), ' ');
      S := TNode.Create();
      TReg.Track(S);
      TRecReg.Last := S;
      TGReg<TNode>.Item := S;
      Write(RC(Pointer(S)), ' ');
      S := nil;
      WriteLn(Dtors, ' ', TReg.TrackedIsNil(), ' ', TReg.Current = nil, ' ',
        TRecReg.Last = nil, ' ', TGReg<TNode>.Item = nil)
    end.
    ''';
var
  Dir, CacheDir, AppPas, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir      := FScratch + '/weak_static_vars';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  AppPas   := Dir + '/weaksapp.pas';
  WriteFile(Dir + '/uweaks.pas', UnitSrc);
  WriteFile(AppPas, AppV1);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/weaksapp1',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/weaksapp1', Captured);
  AssertEquals('weaksapp1 exit code (out: ' + Captured + ')', 0, Rc);
  AssertEquals('cold build: no reference taken, every weak static var nil',
    '1 1 1 TRUE TRUE TRUE TRUE' + #10, UpperCase(Captured));

  { the program, edited, now compiles against uweaks's cached interface }
  WriteFile(AppPas, AppV1 + '{ edited }' + #10);
  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/weaksapp2',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('warm rebuild exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/weaksapp2', Captured);
  AssertEquals('weaksapp2 exit code (out: ' + Captured + ')', 0, Rc);
  AssertEquals('warm rebuild: the imported static vars stay weak / unretained',
    '1 1 1 TRUE TRUE TRUE TRUE' + #10, UpperCase(Captured))
end;

procedure TSepCompileTests.TestWarmRebuild_InheritedDestructorOfImportedClassRuns;
const
  BaseSrc =
    '''
    unit ubased;
    interface
    type
      TBase = class
      public
        constructor Create();
        destructor Destroy; override;
      end;
    implementation
    constructor TBase.Create();
    begin
    end;
    destructor TBase.Destroy;
    begin
      WriteLn('base destroy')
    end;
    end.
    ''';
  AppSrc =
    '''
    program DtorApp;
    uses ubased;
    type
      TSub = class(TBase)
      end;
    var
      S: TSub;
    begin
      S := TSub.Create();
      S := nil;
      WriteLn('end')
    end.
    ''';
var
  Dir, CacheDir, AppPas, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir      := FScratch + '/imported_inherited_dtor';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  AppPas   := Dir + '/dtorapp.pas';
  WriteFile(Dir + '/ubased.pas', BaseSrc);
  WriteFile(AppPas, AppSrc);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/dtorapp1',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/dtorapp1', Captured);
  AssertEquals('cold build', 'base destroy' + #10 + 'end' + #10, Captured);

  { The program now compiles against ubased's cached interface. }
  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/dtorapp2',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('warm rebuild exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/dtorapp2', Captured);
  AssertEquals('warm rebuild: the inherited destructor still runs',
    'base destroy' + #10 + 'end' + #10, Captured)
end;

procedure TSepCompileTests.TestWarmRebuild_InheritedAbstractSlotOfImportedClass;
const
  BaseSrc =
    '''
    unit uabsbase;
    interface
    type
      TBase = class
      public
        function HasMember(const Member: string): Boolean; virtual; abstract;
        function Name: string; virtual;
      end;
    implementation
    function TBase.Name: string;
    begin
      Result := 'base';
    end;
    end.
    ''';
  AppSrc =
    '''
    program AbsApp;
    uses uabsbase;
    type
      TMid = class(TBase)
      public
        function Name: string; override;
      end;
      TChild = class(TMid)
      public
        function HasMember(const Member: string): Boolean; override;
      end;
    function TMid.Name: string;
    begin
      Result := 'mid';
    end;
    function TChild.HasMember(const Member: string): Boolean;
    begin
      Result := Length(Member) < 5;
    end;
    var
      Obj: TBase;
    begin
      Obj := TChild.Create();
      if Obj.HasMember('x') then
        WriteLn('yes ', Obj.Name())
    end.
    ''';
  { TMid leaves HasMember abstract, so it cannot be instantiated, whether
    uabsbase is compiled from source or read from its cached interface. }
  BadSrc =
    '''
    program AbsBad;
    uses uabsbase;
    type
      TMid = class(TBase)
      end;
    var
      Obj: TBase;
    begin
      Obj := TMid.Create();
      WriteLn(Obj.Name())
    end.
    ''';
var
  Dir, CacheDir, AppPas, BadPas, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir      := FScratch + '/imported_abstract_slot';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  AppPas   := Dir + '/absapp.pas';
  BadPas   := Dir + '/absbad.pas';
  WriteFile(Dir + '/uabsbase.pas', BaseSrc);
  WriteFile(AppPas, AppSrc);
  WriteFile(BadPas, BadSrc);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/absapp1',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/absapp1', Captured);
  AssertEquals('cold build output', 'yes mid' + #10, Captured);
  AssertEquals('cold build run exit code', 0, Rc);

  { The program, which declares TMid, is compiled again from source while
    uabsbase comes from its cached interface. }
  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/absapp2',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('warm rebuild exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/absapp2', Captured);
  AssertEquals('warm rebuild output', 'yes mid' + #10, Captured);
  AssertEquals('warm rebuild run exit code', 0, Rc);

  Rc := RunBlaise(['--source', BadPas, '--output', Dir + '/absbad',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertTrue('a cached abstract method still makes TMid abstract (rc ' +
    IntToStr(Rc) + ', out: ' + Captured + ')',
    (Rc <> 0) and (Pos('Cannot instantiate abstract class', Captured) >= 0))
end;

procedure TSepCompileTests.TestWarmRebuild_GenericMethodsOfImportedTypes;
const
  GenSrc =
    '''
    unit ugenm;
    interface
    type
      TBase = class
      public
        static function Conv<T>(const A: T): T;
        function Id<T>(const A: T): T;
      end;
      TUtil = class(TBase)
      private
        static function Hid<T>(const A: T): T;
      public
        static procedure Say<T>(const A: T);
      end;
      TRec = record
        N: Int;
        static function Wrap<T>(const A: T): T;
      end;
    implementation
    static function TBase.Conv<T>(const A: T): T;
    begin
      Result := A;
    end;
    function TBase.Id<T>(const A: T): T;
    begin
      Result := A;
    end;
    static function TUtil.Hid<T>(const A: T): T;
    begin
      Result := A;
    end;
    static procedure TUtil.Say<T>(const A: T);
    begin
      WriteLn(Hid<T>(Conv<T>(A)));
    end;
    static function TRec.Wrap<T>(const A: T): T;
    begin
      Result := A;
    end;
    end.
    ''';
  AppSrc =
    '''
    program GenMApp;
    uses ugenm;
    var
      U: TUtil;
    begin
      U := TUtil.Create();
      WriteLn(TUtil.Conv<string>('a') + U.Id<string>('b'));
      TUtil.Say<Int>(7);
      U.Say<string>('c');
      WriteLn(TRec.Wrap<Int>(41) + 1)
    end.
    ''';
  PeekSrc =
    '''
    program GenMPeek;
    uses ugenm;
    begin
      WriteLn(TUtil.Hid<string>('x'))
    end.
    ''';
  Expected = 'ab' + #10 + '7' + #10 + 'c' + #10 + '42' + #10;
var
  Dir, CacheDir, AppPas, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir      := FScratch + '/imported_generic_methods';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  AppPas   := Dir + '/genmapp.pas';
  WriteFile(Dir + '/ugenm.pas', GenSrc);
  WriteFile(AppPas, AppSrc);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/genmapp1',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/genmapp1', Captured);
  AssertEquals('cold build', Expected, Captured);

  { The program now compiles against ugenm's cached interface. }
  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/genmapp2',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('warm rebuild exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/genmapp2', Captured);
  AssertEquals('warm rebuild: generic methods instantiate from the cache',
    Expected, Captured);

  { a private generic method stays private through the cached interface }
  WriteFile(Dir + '/genmpeek.pas', PeekSrc);
  Rc := RunBlaise(['--source', Dir + '/genmpeek.pas', '--output',
                   Dir + '/genmpeek', '--unit-cache', CacheDir,
                   '--unit-path', Dir], Captured);
  AssertTrue('a private generic method is rejected (out: ' + Captured + ')',
    (Rc <> 0) and (Pos('not accessible', Captured) >= 0))
end;

procedure TSepCompileTests.TestWarmRebuild_ClosureInImportedGenericInstanceSeesItsUnit;
const
  UaSrc =
    '''
    unit ua;
    interface
    type
      TReport = class
      public
        Done: Int;
      end;
      TReportProc = reference to procedure(AReport: TReport);
      TTask<T> = class
      public
        function Reporter(): TReportProc;
      end;
    implementation
    function TTask<T>.Reporter(): TReportProc;
    begin
      Result := procedure(AReport: TReport)
        var
          R: TReport;
        begin
          R := AReport;
          WriteLn('done ', R.Done);
        end;
    end;
    end.
    ''';
  UbSrc =
    '''
    unit ub;
    interface
    uses
      ua;
    type
      THolder = class
      public
        function Make(): TTask<Int>;
      end;
    procedure RunIt();
    implementation
    function THolder.Make(): TTask<Int>;
    begin
      Result := TTask<Int>.Create();
    end;
    procedure RunIt();
    var
      P: TReport;
    begin
      P := TReport.Create();
      P.Done := 5;
      THolder.Create().Make().Reporter()(P);
    end;
    end.
    ''';
  AppSrc =
    '''
    program GenClosApp;
    uses ub;
    begin
      RunIt()
    end.
    ''';
var
  Dir, CacheDir, AppPas, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir      := FScratch + '/generic_closure_view';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  AppPas   := Dir + '/genclosapp.pas';
  WriteFile(Dir + '/ua.pas', UaSrc);
  WriteFile(Dir + '/ub.pas', UbSrc);
  WriteFile(AppPas, AppSrc);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/genclosapp1',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/genclosapp1', Captured);
  AssertEquals('cold build', 'done 5' + #10, Captured);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/genclosapp2',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('warm rebuild exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/genclosapp2', Captured);
  AssertEquals('warm rebuild: the closure sees its generic''s unit',
    'done 5' + #10, Captured)
end;

procedure TSepCompileTests.TestWarmRebuild_InferredGenericCallsOfImportedUnit;
const
  GenSrc =
    '''
    unit uginf;
    interface
    type
      TBase = class
      public
        static function Conv<T>(const A: T): T;
        function Id<T>(const A: T): T;
      end;
      TUtil = class(TBase)
      end;
      TRec = record
        N: Int;
        static function Wrap<T>(const A: T): T;
      end;
    function Twice<T>(const A: T): string;
    implementation
    static function TBase.Conv<T>(const A: T): T;
    begin
      Result := A;
    end;
    function TBase.Id<T>(const A: T): T;
    begin
      Result := A;
    end;
    static function TRec.Wrap<T>(const A: T): T;
    begin
      Result := A;
    end;
    function Twice<T>(const A: T): string;
    begin
      Result := A + A;
    end;
    end.
    ''';
  AppSrc =
    '''
    program GenInfApp;
    uses uginf;
    var
      U: TUtil;
    begin
      U := TUtil.Create();
      WriteLn(Twice('ab'));
      WriteLn(TUtil.Conv('a') + U.Id('b'));
      WriteLn(TRec.Wrap(41) + 1)
    end.
    ''';
  Expected = 'abab' + #10 + 'ab' + #10 + '42' + #10;
var
  Dir, CacheDir, AppPas, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir      := FScratch + '/imported_inferred_generics';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  AppPas   := Dir + '/geninfapp.pas';
  WriteFile(Dir + '/uginf.pas', GenSrc);
  WriteFile(AppPas, AppSrc);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/geninfapp1',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/geninfapp1', Captured);
  AssertEquals('cold build', Expected, Captured);

  Rc := RunBlaise(['--source', AppPas, '--output', Dir + '/geninfapp2',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('warm rebuild exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/geninfapp2', Captured);
  AssertEquals('warm rebuild: inferred calls resolve from the cache',
    Expected, Captured)
end;

procedure TSepCompileTests.TestWarmRebuild_AliasOfGenericInstanceKeepsItsMethods;
const
  LibSrc =
    '''
    unit ualib;
    interface
    uses Generics.Collections;
    type
      TLib = class
      public
        Natives: TDictionary<string, string>;
      end;
    implementation
    end.
    ''';
  EnvSrc =
    '''
    unit uaenv;
    interface
    uses Generics.Collections;
    type
      TEnvironment = TDictionary<string, string>;
    implementation
    end.
    ''';
  IconSrc =
    '''
    unit uaicon;
    interface
    uses Generics.Collections;
    type
      TIcons = class
      private
        FFiles: TDictionary<string, string>;
      public
        constructor Create();
        function Find(const AKey: string): string;
      end;
    implementation
    constructor TIcons.Create();
    begin
      FFiles := TDictionary<string, string>.Create();
      FFiles.Add('x', 'icon');
    end;
    function TIcons.Find(const AKey: string): string;
    var
      FileName: string;
    begin
      if not FFiles.TryGetValue(AKey, FileName) then
        Exit('?');
      Result := FileName;
    end;
    end.
    ''';
  LibApp =
    '''
    program alibapp;
    uses ualib;
    begin
    end.
    ''';
  App =
    '''
    program aliasapp;
    uses ualib, uaenv, uaicon;
    var
      I: TIcons;
      E: TEnvironment;
    begin
      I := TIcons.Create();
      E := TEnvironment.Create();
      E.Add('k', 'v');
      WriteLn(I.Find('x'), ' ', E['k'])
    end.
    ''';
var
  Dir, CacheDir, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  Dir      := FScratch + '/alias_generic_instance';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  WriteFile(Dir + '/ualib.pas', LibSrc);
  WriteFile(Dir + '/uaenv.pas', EnvSrc);
  WriteFile(Dir + '/uaicon.pas', IconSrc);
  WriteFile(Dir + '/alibapp.pas', LibApp);
  WriteFile(Dir + '/aliasapp.pas', App);

  { ualib, whose interface exposes the instance, goes into the cache first }
  Rc := RunBlaise(['--source', Dir + '/alibapp.pas', '--output',
                   Dir + '/alibapp', '--unit-cache', CacheDir,
                   '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                   Captured);
  AssertEquals('library build exit code (out: ' + Captured + ')', 0, Rc);
  { then the alias and an unrelated user of the instance, from source }
  Rc := RunBlaise(['--source', Dir + '/aliasapp.pas', '--output',
                   Dir + '/aliasapp', '--unit-cache', CacheDir,
                   '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                   Captured);
  AssertEquals('the alias does not hide the instance''s methods (out: ' +
    Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/aliasapp', Captured);
  AssertEquals('runs', 'icon v' + #10, Captured)
end;

procedure TSepCompileTests.TestNoIncremental_GenericIntfInstanceInTwoModules_Links;
const
  ASrc =
    '''
    unit ua;
    interface
    uses Generics.Collections;
    type
      TFoo = class
        N: Int32;
      end;
      TReg = class
        D: TDictionary<string, TFoo>;
        constructor Create();
      end;
    implementation
    constructor TReg.Create();
    begin
      D := TDictionary<string, TFoo>.Create()
    end;
    end.
    ''';
  UserSrc =
    '''
    unit %s;
    interface
    function %s(): Int32;
    implementation
    uses ua;
    function %s(): Int32;
    var
      R: TReg;
    begin
      R := TReg.Create();
      R.D.Add('a', TFoo.Create());
      Result := R.D.Count
    end;
    end.
    ''';
  ProgSrc =
    '''
    program IntfDup;
    uses ua, ub, uc;
    begin
      WriteLn(CountB() + CountC())
    end.
    ''';
var
  Dir, CacheDir, ProgPas, Bin, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir      := FScratch + '/intf_dup';
  ForceDirectories(Dir);
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  ProgPas  := Dir + '/intfdup.pas';
  Bin      := Dir + '/intfdup';
  WriteFile(CacheDir + '/ua.pas', ASrc);
  WriteFile(Dir + '/ub.pas', Format(UserSrc, ['ub', 'CountB', 'CountB']));
  WriteFile(Dir + '/uc.pas', Format(UserSrc, ['uc', 'CountC', 'CountC']));
  WriteFile(ProgPas, ProgSrc);

  { ua's object (with its embedded interface) alone, its source removed:
    ub and uc are compiled from source and both carry IMap<string, TFoo>. }
  Rc := RunBlaise(['--source', CacheDir + '/ua.pas', '--output', CacheDir + '/ua.o',
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('ua.o exit code (out: ' + Captured + ')', 0, Rc);
  DeleteFile(CacheDir + '/ua.pas');

  Rc := RunBlaise(['--source', ProgPas, '--output', Bin, '--no-incremental',
                   '--unit-path', CacheDir, '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('--no-incremental exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Bin, Captured);
  AssertEquals('run exit code', 0, Rc);
  AssertEquals('stdout', '2' + #10, Captured)
end;

procedure TSepCompileTests.TestIncrementalRebuild_UnitIfaceAnonArrayVar;
const
  StaticLibSrc =
    '''
    unit SArrLib;
    interface
    var UA: array[0..2] of string;
    implementation
    end.
    ''';
  DynLibSrc =
    '''
    unit DArrLib;
    interface
    var DA: array of string;
    implementation
    end.
    ''';
  StaticProgSrc =
    '''
    program UseSArr;
    uses SArrLib;
    begin UA[0] := 'hi'; WriteLn(UA[0]) end.
    ''';
  DynProgSrc =
    '''
    program UseDArr;
    uses DArrLib;
    begin SetLength(DA, 2); DA[1] := 'dyn'; WriteLn(DA[1]) end.
    ''';

  procedure RunWarmRebuild(const AUnitName, AUnitSrc, AProgName, AProgSrc,
                           AExpected: string);
  var
    UnitPas, ProgPas, ProgBin, CacheDir, Captured: string;
    Rc: Int;
  begin
    UnitPas  := FScratch + '/' + AUnitName + '.pas';
    ProgPas  := FScratch + '/' + AProgName + '.pas';
    ProgBin  := FScratch + '/' + AProgName;
    CacheDir := FScratch + '/cache-' + AUnitName;
    WriteFile(UnitPas, AUnitSrc);
    WriteFile(ProgPas, AProgSrc);
    ForceDirectories(CacheDir);
    { Build 1 (clean cache): unit parsed from source. }
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(AUnitName + ' build1 exit (out: ' + Captured + ')', 0, Rc);
    { Build 2 (warm): unit imported from its cached .bif — the round-trip that
      used to fail with EImportError. }
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(AUnitName + ' build2 (warm) exit (out: ' + Captured + ')', 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(AUnitName + ' warm run exit', 0, Rc);
    AssertEquals(AUnitName + ' warm stdout', AExpected + #10, Captured);
  end;

begin
  if not ToolchainAvailable() then
  begin Fail('toolchain missing'); Exit end;
  if not FileExists(BlaisePath()) then
  begin Fail('blaise binary missing'); Exit end;
  RunWarmRebuild('SArrLib', StaticLibSrc, 'UseSArr', StaticProgSrc, 'hi');
  RunWarmRebuild('DArrLib', DynLibSrc, 'UseDArr', DynProgSrc, 'dyn');
end;

procedure TSepCompileTests.TestIncrementalRebuild_QualifiedGrandparentMethod;
const
  { Three-level chain mirroring TAssert->TTestCase->TE2ETestCase.  Greet is
    defined on the grandparent TBase.  CRITICAL: the grandparent unit has a
    DOTTED name (chain.base) — the trigger for this bug.  A cross-unit parent
    is serialised in the .bif as `Unit.Type`; when the unit is dotted
    (chain.base.TBase) the decoder must split at the LAST dot.  Splitting at
    the first dot yielded type='base.TBase', so the cached parent could not be
    relinked and the leaf's inherited-method walk dead-ended. }
  BaseSrc =
    '''
    unit chain.base;
    interface
    type
      TBase = class
        function Greet: Int;
      end;
    implementation
    function TBase.Greet: Int;
    begin Result := 7 end;
    end.
    ''';
  { TMid's parent TBase lives in the dotted unit chain.base, so chain.mid's
    .bif serialises the parent qualified as `chain.base.TBase`. }
  MidSrc =
    '''
    unit chain.mid;
    interface
    uses chain.base;
    type
      TMid = class(TBase)
        function MidOnly: Int;
      end;
    implementation
    function TMid.MidOnly: Int;
    begin Result := 1 end;
    end.
    ''';
  { Leaf unit: TLeaf inherits Greet from TBase via TMid (two cached units up).
    The marker comment is edited between builds to force a recompile-from-
    source of THIS unit while chain.base/chain.mid stay cached. }
  LeafSrc =
    '''
    unit chain.leaf;
    interface
    uses chain.mid;
    type
      TLeaf = class(TMid)
        function Run: Int;
      end;
    implementation
    { rev 1 }
    function TLeaf.Run: Int;
    begin Result := Greet() + MidOnly() end;
    end.
    ''';
  LeafSrc2 =
    '''
    unit chain.leaf;
    interface
    uses chain.mid;
    type
      TLeaf = class(TMid)
        function Run: Int;
      end;
    implementation
    { rev 2 — edited to force recompile from source }
    function TLeaf.Run: Int;
    begin Result := Greet() + MidOnly() end;
    end.
    ''';
  ProgSrc =
    '''
    program UseLeaf;
    uses chain.leaf;
    var L: TLeaf;
    begin
      L := TLeaf.Create();
      WriteLn(L.Run());
      L.Free()
    end.
    ''';
var
  BasePas, MidPas, LeafPas, ProgPas, ProgBin, CacheDir: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  BasePas  := FScratch + '/chain.base.pas';
  MidPas   := FScratch + '/chain.mid.pas';
  LeafPas  := FScratch + '/chain.leaf.pas';
  ProgPas  := FScratch + '/use_leaf.pas';
  ProgBin  := FScratch + '/use_leaf';
  CacheDir := FScratch + '/units-qgp';

  WriteFile(BasePas, BaseSrc);
  WriteFile(MidPas, MidSrc);
  WriteFile(LeafPas, LeafSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  { Build 1 (clean cache): all units from source; populates the cache. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 run exit code', 0, Rc);
  AssertEquals('build1 stdout', '8' + #10, Captured);

  { Edit the LEAF unit's content so build 2 recompiles it FROM SOURCE while
    BaseU and MidU load from their cached .bif/.o.  The inherited Greet (on
    the cached grandparent TBase) must still resolve through MidU's
    qualified parent link. }
  WriteFile(LeafPas, LeafSrc2);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code — grandparent method must resolve (out: '
    + Captured + ')', 0, Rc);
  AssertTrue('use_leaf exists after rebuild', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout', '8' + #10, Captured)
end;

procedure TSepCompileTests.TestCachedObject_FromAnotherTarget_IsRebuilt;
const
  { Per-unit objects are cached beside --output and are not keyed by
    --target.  Building for the host and then cross-building into the SAME
    directory used to hand the second link the first build's objects -- on
    the Mac the Linux link died with "not an ELF file (bad magic)".  A cached
    object whose container belongs to another target must be rebuilt. }
  UnitSrc =
    '''
    unit xtgt.u;
    interface
    function Twice(X: Int): Int;
    implementation
    function Twice(X: Int): Int; begin Result := X * 2 end;
    end.
    ''';
  ProgSrc =
    '''
    program UseXtgt;
    uses xtgt.u;
    begin
      WriteLn(Twice(21))
    end.
    ''';
var
  Dir, ProgPas, Captured, Other: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  { cross-build to a target whose CONTAINER this host does not use: Mach-O
    from an ELF host (Linux, FreeBSD), ELF from macOS.  (FreeBSD -> Linux
    would be ELF -> ELF, which the container check rightly does not flag.) }
  if HostTarget().OS = osMacOS then
    Other := 'linux-x86_64'
  else
    Other := 'macos-arm64';
  Dir := FScratch + '/xtgt';
  ForceDirectories(Dir);
  WriteFile(Dir + '/xtgt.u.pas', UnitSrc);
  ProgPas := Dir + '/use_xtgt.pas';
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/use_xtgt',
                   '--unit-path', Dir], Captured);
  AssertEquals('host build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/use_xtgt_x',
                   '--target', Other, '--unit-path', Dir], Captured);
  AssertEquals('cross build into the same directory (out: ' + Captured + ')',
    0, Rc);
  AssertTrue('the stale object was reported, not linked',
    Pos('built for another target', Captured) >= 0);
end;

procedure TSepCompileTests.TestCachedObject_SameContainerOtherOS_IsRebuilt;
const
  { BUG-20261004-unit-cache-not-keyed-by-os: FreeBSD and Linux x86-64 both
    use ELF, so the container check passed a FreeBSD-built object to a
    Linux link.  The .bif records the target; another target's entry is
    rebuilt.  Both builds cross-compile, so this runs on every host. }
  UnitSrc =
    '''
    unit xos.u;
    interface
    function Twice(X: Int): Int;
    implementation
    function Twice(X: Int): Int; begin Result := X * 2 end;
    end.
    ''';
  ProgSrc =
    '''
    program UseXos;
    uses xos.u;
    begin
      WriteLn(Twice(21))
    end.
    ''';
var
  Dir, ProgPas, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/xos';
  ForceDirectories(Dir);
  WriteFile(Dir + '/xos.u.pas', UnitSrc);
  ProgPas := Dir + '/use_xos.pas';
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/use_xos_bsd',
                   '--target', 'freebsd-x86_64', '--unit-path', Dir], Captured);
  AssertEquals('freebsd build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/use_xos_lnx',
                   '--target', 'linux-x86_64', '--unit-path', Dir], Captured);
  AssertEquals('linux build into the same directory (out: ' + Captured + ')',
    0, Rc);
  AssertTrue('the FreeBSD object was reported, not linked (out: ' +
    Captured + ')', Pos('built for another target', Captured) >= 0);
  { and the reverse direction, now that the Linux object is cached }
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/use_xos_bsd',
                   '--target', 'freebsd-x86_64', '--unit-path', Dir], Captured);
  AssertEquals('freebsd rebuild exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('the Linux object was reported, not linked',
    Pos('built for another target', Captured) >= 0);
end;

procedure TSepCompileTests.TestCachedObject_OtherDefines_IsRebuilt;
const
  UnitSrc =
    '''
    unit dflag.u;
    interface
    function Mode(): string;
    implementation
    function Mode(): string;
    begin
    {$IFDEF RELEASE}
      Result := 'release'
    {$ELSE}
      Result := 'default'
    {$ENDIF}
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseDflag;
    uses dflag.u;
    begin
      WriteLn(Mode())
    end.
    ''';
var
  Dir, ProgPas, CacheDir, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/dflag';
  CacheDir := Dir + '/units';
  ForceDirectories(CacheDir);
  WriteFile(Dir + '/dflag.u.pas', UnitSrc);
  ProgPas := Dir + '/use_dflag.pas';
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/p1',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('build without the define (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/p1', Captured);
  AssertEquals('build 1 run', 0, Rc);
  AssertEquals('build 1 takes the ELSE branch', 'default' + #10, Captured);

  { Same cache, now with the define: the cached unit was compiled with the
    other branch and must not be reused. }
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/p2',
                   '--unit-cache', CacheDir, '--unit-path', Dir,
                   '--define', 'RELEASE'], Captured);
  AssertEquals('build with the define (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Dir + '/p2', Captured);
  AssertEquals('build 2 run', 0, Rc);
  AssertEquals('build 2 takes the IFDEF branch', 'release' + #10, Captured);

  { And dropping the define again goes back to the ELSE branch. }
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/p3',
                   '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
  AssertEquals('build without the define again (out: ' + Captured + ')',
    0, Rc);
  Rc := RunBinary(Dir + '/p3', Captured);
  AssertEquals('build 3 run', 0, Rc);
  AssertEquals('build 3 takes the ELSE branch again', 'default' + #10,
    Captured);
end;

procedure TSepCompileTests.TestCachedObject_BehindOutdatedOne_IsReused;
const
  { hocleaf is reached through hocmid's implementation section only, so both
    ways the loader takes a cached object are covered. }
  LeafSrc =
    '''
    unit hocleaf;
    interface
    function Leaf(): Int;
    implementation
    function Leaf(): Int; begin Result := %d end;
    end.
    ''';
  MidSrc =
    '''
    unit hocmid;
    interface
    function Mid(): Int;
    implementation
    uses hocleaf;
    function Mid(): Int; begin Result := Leaf() + %d end;
    end.
    ''';
  ProgSrc =
    '''
    program UseHoc;
    uses hocmid;
    begin
      WriteLn(Mid())
    end.
    ''';
  Mark = 'reused-object-marker';
var
  Dir, SrcDir, PkgDir, CacheDir, ProgPas, Captured: string;

  procedure WriteUnits(ALeaf, AMid: Int);
  begin
    WriteFile(SrcDir + '/hocleaf.pas', Format(LeafSrc, [ALeaf]));
    WriteFile(SrcDir + '/hocmid.pas', Format(MidSrc, [AMid]));
  end;

  procedure Build(const AWhat, AExpected: string);
  begin
    AssertEquals(AWhat + ' (out: ' + Captured + ')', 0,
      RunBlaise(['--source', ProgPas, '--output', Dir + '/prog',
                 '--unit-cache', CacheDir, '--unit-path', PkgDir,
                 '--unit-path', SrcDir], Captured));
    AssertEquals(AWhat + ' runs', 0, RunBinary(Dir + '/prog', Captured));
    AssertEquals(AWhat + ' output', AExpected + #10, Captured);
  end;

  { Bytes after the end of an object do no harm, and go when it is written
    again. }
  procedure MarkObject(const AName: string);
  begin
    WriteFile(CacheDir + '/' + AName, ReadFile(CacheDir + '/' + AName) + Mark);
  end;

  function IsMarked(const AName: string): Boolean;
  begin
    Result := Pos(Mark, ReadFile(CacheDir + '/' + AName)) >= 0;
  end;

begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/hoc';
  SrcDir := Dir + '/src';
  PkgDir := Dir + '/pkg';
  CacheDir := Dir + '/units';
  ForceDirectories(SrcDir);
  ForceDirectories(PkgDir);
  ForceDirectories(CacheDir);
  ProgPas := Dir + '/use_hoc.pas';
  WriteFile(ProgPas, ProgSrc);

  { The installed objects, which the sources then move on from. }
  WriteUnits(1, 10);
  AssertEquals('build of the package (out: ' + Captured + ')', 0,
    RunBlaise(['--source', ProgPas, '--output', Dir + '/pkgprog',
               '--unit-cache', PkgDir, '--unit-path', SrcDir], Captured));
  WriteUnits(2, 20);

  Build('first build', '22');
  MarkObject('hocleaf.o');
  MarkObject('hocmid.o');
  Build('second build', '22');
  AssertTrue('hocmid.o is reused', IsMarked('hocmid.o'));
  AssertTrue('hocleaf.o is reused', IsMarked('hocleaf.o'));

  { With both objects outdated the unit is still compiled again. }
  WriteUnits(3, 30);
  Build('build after an edit', '33');
end;

const
  NoLinkUnitSrc =
    '''
    unit nlkunit;
    interface
    function Answer(): Int;
    implementation
    function Answer(): Int; begin Result := %s end;
    end.
    ''';
  NoLinkProgSrc =
    '''
    program UseNlk;
    uses nlkunit;
    begin
      WriteLn(Answer())
    end.
    ''';

procedure TSepCompileTests.TestNoLink_WritesUnitObjectsOnly;
const
  Mark = 'reused-object-marker';
var
  Dir, ProgPas, Obj, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/nlk';
  ForceDirectories(Dir);
  ProgPas := Dir + '/use_nlk.pas';
  Obj := Dir + '/units/nlkunit.o';
  { The scratch directory outlives a run. }
  DeleteFile(Obj);
  DeleteFile(Dir + '/prog');
  WriteFile(Dir + '/nlkunit.pas', Format(NoLinkUnitSrc, ['42']));
  WriteFile(ProgPas, NoLinkProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/prog', '--no-link',
                   '--unit-cache', Dir + '/units', '--unit-path', Dir], Captured);
  AssertEquals('exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('the unit has its object', FileExists(Obj));
  AssertFalse('no executable', FileExists(Dir + '/prog'));
  AssertFalse('no assembly left behind', FileExists(Dir + '/prog.s'));

  { The object is a complete one: a build that links takes it as it is.
    Bytes after its end do no harm, and go when it is written again. }
  WriteFile(Obj, ReadFile(Obj) + Mark);
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/prog',
                   '--unit-cache', Dir + '/units', '--unit-path', Dir], Captured);
  AssertEquals('linking build (out: ' + Captured + ')', 0, Rc);
  AssertTrue('the object is reused', Pos(Mark, ReadFile(Obj)) >= 0);
  AssertEquals('program runs', 0, RunBinary(Dir + '/prog', Captured));
  AssertEquals('program output', '42' + #10, Captured);

  { --no-link needs no --output when --unit-cache says where objects go. }
  DeleteFile(Obj);
  Rc := RunBlaise(['--source', ProgPas, '--no-link',
                   '--unit-cache', Dir + '/units', '--unit-path', Dir], Captured);
  AssertEquals('without --output (out: ' + Captured + ')', 0, Rc);
  AssertTrue('object without --output', FileExists(Obj));
end;

procedure TSepCompileTests.TestNoLink_ErrorInUnit_Fails;
var
  Dir, ProgPas, Captured: string;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/nlkerr';
  ForceDirectories(Dir);
  ProgPas := Dir + '/use_nlk.pas';
  WriteFile(Dir + '/nlkunit.pas', Format(NoLinkUnitSrc, ['Nowhere']));
  WriteFile(ProgPas, NoLinkProgSrc);
  AssertEquals('exit code', 1,
    RunBlaise(['--source', ProgPas, '--output', Dir + '/prog', '--no-link',
               '--unit-cache', Dir + '/units', '--unit-path', Dir], Captured));
  AssertTrue('names the error (out: ' + Captured + ')',
    Pos('Nowhere', Captured) >= 0);
end;

procedure TSepCompileTests.TestNoLink_WithNoIncremental_IsRejected;
var
  Dir, ProgPas, Captured: string;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/nlkinc';
  ForceDirectories(Dir);
  ProgPas := Dir + '/use_nlk.pas';
  WriteFile(Dir + '/nlkunit.pas', Format(NoLinkUnitSrc, ['42']));
  WriteFile(ProgPas, NoLinkProgSrc);
  AssertEquals('exit code', 1,
    RunBlaise(['--source', ProgPas, '--output', Dir + '/prog', '--no-link',
               '--no-incremental', '--unit-path', Dir], Captured));
  AssertTrue('says why (out: ' + Captured + ')',
    Pos('--no-link cannot be used with --no-incremental', Captured) >= 0);
end;

procedure TSepCompileTests.TestProgramNamedAfterUnitInBuild_IsRejected;
const
  LeafSrc =
    '''
    unit pcleaf;
    interface
    function Twice(X: Int): Int;
    implementation
    function Twice(X: Int): Int; begin Result := X * 2 end;
    end.
    ''';
  MidSrc =
    '''
    unit pcmid;
    interface
    uses pcleaf;
    function Four(X: Int): Int;
    implementation
    function Four(X: Int): Int; begin Result := Twice(Twice(X)) end;
    end.
    ''';
  ProgSrc =
    '''
    program pcleaf;
    uses pcmid;
    var G: Int;
    begin
      G := Four(10);
      WriteLn(G)
    end.
    ''';
var
  Dir, ProgPas, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/pclash';
  ForceDirectories(Dir);
  WriteFile(Dir + '/pcleaf.pas', LeafSrc);
  WriteFile(Dir + '/pcmid.pas', MidSrc);
  ProgPas := Dir + '/prog.pas';
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/prog',
                   '--unit-path', Dir], Captured);
  AssertTrue('rejected (out: ' + Captured + ')', Rc <> 0);
  AssertTrue('names the clash (out: ' + Captured + ')',
    Pos('has the same name as the unit', Captured) >= 0);
end;

procedure TSepCompileTests.TestUnitCache_MissingDirectory_IsCreated;
const
  { --unit-cache naming a directory that does not exist yet used to fail
    every build with "Worker exception: Cannot open file for writing:
    <dir>/<unit>.o.bif.tmp" -- the RTL object cache already created its own
    directory, the unit cache did not.  The nested path proves the whole
    chain is created, not just the leaf. }
  UnitSrc =
    '''
    unit ucmiss.u;
    interface
    function Twice(X: Int): Int;
    implementation
    function Twice(X: Int): Int; begin Result := X * 2 end;
    end.
    ''';
  ProgSrc =
    '''
    program UseUcMiss;
    uses ucmiss.u;
    begin
      WriteLn(Twice(21))
    end.
    ''';
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/ucmiss.u.pas', UnitSrc);
  ProgPas := FScratch + '/use_ucmiss.pas';
  ProgBin := FScratch + '/use_ucmiss';
  CacheDir := FScratch + '/ucmiss-' + IntToStr(GetProcessID()) + '/nested/cache';
  WriteFile(ProgPas, ProgSrc);
  AssertFalse('cache dir must not pre-exist', DirectoryExists(CacheDir));
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('cache dir was created', DirectoryExists(CacheDir));
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('run exit code', 0, Rc);
  AssertEquals('stdout', '42' + #10, Captured)
end;

procedure TSepCompileTests.TestInheritedMethodStmtCall_FromCachedUnit_PassesSelf;
const
  { An inherited method called as a bare STATEMENT (implicit Self) whose
    declaring class arrives through a cached interface.  The decl synthesised
    from the .bif used to carry no OwnerTypeName, and arm64's statement-call
    path reads an empty owner as "plain routine" -- it dropped Self, so the
    callee took the string arg as Self and the Boolean as the string, and
    segfaulted in _StringAddRef.  Same three-level shape as
    TAssert -> TTestCase -> a test class, where it broke TestRunner. }
  BaseSrc =
    '''
    unit selfstmt.base;
    interface
    type
      TBase = class
        FTag: string;
        procedure Note(AMsg: string; AFlag: Boolean); overload;
        procedure Note(AFlag: Boolean); overload;
      end;
    implementation
    procedure TBase.Note(AMsg: string; AFlag: Boolean);
    begin
      WriteLn(FTag, ':', AMsg, ':', AFlag)
    end;
    procedure TBase.Note(AFlag: Boolean);
    begin
      Self.Note('bare', AFlag)
    end;
    end.
    ''';
  MidSrc =
    '''
    unit selfstmt.mid;
    interface
    uses selfstmt.base;
    type
      TMid = class(TBase)
      end;
    implementation
    end.
    ''';
  LeafSrc =
    '''
    unit selfstmt.leaf;
    interface
    uses selfstmt.mid;
    type
      TLeaf = class(TMid)
        procedure Go;
      end;
    implementation
    procedure TLeaf.Go;
    begin
      Note('grand', True);
      Note(False)
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseSelfStmt;
    uses selfstmt.leaf;
    var L: TLeaf;
    begin
      L := TLeaf.Create();
      L.FTag := 'tag';
      L.Go();
      L.Free()
    end.
    ''';
  Expected = 'tag:grand:True' + #10 + 'tag:bare:False' + #10;
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/selfstmt.base.pas', BaseSrc);
  WriteFile(FScratch + '/selfstmt.mid.pas', MidSrc);
  WriteFile(FScratch + '/selfstmt.leaf.pas', LeafSrc);
  ProgPas := FScratch + '/use_selfstmt.pas';
  ProgBin := FScratch + '/use_selfstmt';
  CacheDir := FScratch + '/units-selfstmt';
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('run exit code (out: ' + Captured + ')', 0, Rc);
  AssertEquals('stdout', Expected, Captured)
end;

{ Regression for the cached-unit virtual-constructor vtable-slot bug.

  BaseU declares a class with a non-virtual constructor Create (which still
  takes a vtable slot for class-of dispatch) FOLLOWED by a virtual method
  Tag.  A descendant TDerived overrides Tag, and the program creates the
  instance through a class-of reference (Cls.Create) so the constructor is
  reached via the vtable.  Create sets FValue := 7; if the cached import
  drops Create's vtable slot, Cls.Create dispatches into Tag's slot instead,
  FValue stays 0, and the program prints '0' rather than '7'. }
procedure TSepCompileTests.TestIncrementalRebuild_VirtualCtorVtableSlot;
const
  BaseSrc =
    '''
    unit BaseU;
    interface
    type
      TBase = class(TObject)
      private
        FValue: Int;
      public
        constructor Create;
        function Tag: Int; virtual;
        property Value: Int read FValue;
      end;
      TBaseClass = class of TBase;
    implementation
    constructor TBase.Create;
    begin
      inherited Create();
      Self.FValue := 7
    end;
    function TBase.Tag: Int;
    begin
      Result := 100
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseBase;
    uses BaseU;
    var
      Cls: TBaseClass;
      Obj: TBase;
    begin
      Cls := TBase;
      Obj := Cls.Create();
      WriteLn(Obj.Value)
    end.
    ''';
var
  BasePas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  BasePas  := FScratch + '/BaseU.pas';
  ProgPas  := FScratch + '/use_base.pas';
  ProgBin  := FScratch + '/use_base';
  CacheDir := FScratch + '/units-vctor';

  WriteFile(BasePas, BaseSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  { Build 1 (clean cache): BaseU is parsed from source.  Populates the
    cache with BaseU's .o/.bif. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 run exit code', 0, Rc);
  AssertEquals('build1 stdout (ctor ran)', '7' + #10, Captured);

  { Build 2 (populated cache): BaseU is loaded from its cached .bif.  The
    importer must re-create the Create vtable slot so Cls.Create dispatches
    to the constructor and FValue is set to 7. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_base exists after rebuild', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout (cached ctor slot)', '7' + #10, Captured)
end;

{ Compile AProgSrc twice into the SAME unit cache alongside a shared SetLib
  unit (a set-of-enum type, a Byte-based set type, a plain non-overloaded
  taker, and an overloaded pair), and assert both builds succeed and print
  AExpected.  A cold-only test cannot see the bug — the second build is the
  one that imports SetLib from its .bif. }
procedure TSepCompileTests.RunWarmSetLibProgram(const ATag, AProgSrc,
  AExpected: string);
const
  SetLibSrc =
    '''
    unit SetLib;
    interface
    type
      TOpt = (oA, oB, oC);
      TOpts = set of TOpt;
      TByteSet = set of Byte;
    function PlainEnum(const O: TOpts): Int;
    function CountBytes(const B: TByteSet): Int;
    function Pick(const O: TOpts): Int; overload;
    function Pick(const O: TOpts; AExtra: Int): Int; overload;
    implementation
    function PlainEnum(const O: TOpts): Int;
    var
      E: TOpt;
    begin
      Result := 0;
      for E := oA to oC do
        if E in O then Inc(Result)
    end;
    function CountBytes(const B: TByteSet): Int;
    var
      I: Int;
    begin
      Result := 0;
      for I := 0 to 255 do
        if I in B then Inc(Result)
    end;
    function Pick(const O: TOpts): Int;
    begin
      Result := 1
    end;
    function Pick(const O: TOpts; AExtra: Int): Int;
    begin
      Result := 2 + AExtra
    end;
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/SetLib.pas';
  ProgPas  := FScratch + '/use_setlib_' + ATag + '.pas';
  ProgBin  := FScratch + '/use_setlib_' + ATag;
  CacheDir := FScratch + '/units-setlit-' + ATag;

  WriteFile(LibPas, SetLibSrc);
  WriteFile(ProgPas, AProgSrc);
  ForceDirectories(CacheDir);

  { Build 1 (clean cache): SetLib is parsed from source. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 run exit code', 0, Rc);
  AssertEquals('build1 stdout', AExpected, Captured);

  { Build 2 (populated cache): SetLib is imported from its cached .bif. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout (cached enum members)', AExpected, Captured)
end;

procedure TSepCompileTests.TestIncrementalRebuild_SetLiteralArg_EnumBase;
const
  ProgSrc =
    '''
    program UseSetLib;
    uses SetLib;
    begin
      WriteLn(PlainEnum([oA]));
      WriteLn(PlainEnum([oA, oC]))
    end.
    ''';
begin
  RunWarmSetLibProgram('plain', ProgSrc, '1' + #10 + '2' + #10)
end;

procedure TSepCompileTests.TestIncrementalRebuild_SetLiteralArg_OverloadedEnumBase;
const
  ProgSrc =
    '''
    program UseSetLibOvl;
    uses SetLib;
    begin
      WriteLn(Pick([oB]));
      WriteLn(Pick([oB], 5))
    end.
    ''';
begin
  { 1 = the 1-arg overload, 7 = the 2-arg overload (2 + 5). }
  RunWarmSetLibProgram('ovl', ProgSrc, '1' + #10 + '7' + #10)
end;

procedure TSepCompileTests.TestIncrementalRebuild_SetLiteralArg_EmptyAndByteBase;
const
  ProgSrc =
    '''
    program UseSetLibEmpty;
    uses SetLib;
    begin
      WriteLn(PlainEnum([]));
      WriteLn(CountBytes([]));
      WriteLn(CountBytes([3, 9, 200]))
    end.
    ''';
begin
  RunWarmSetLibProgram('empty', ProgSrc, '0' + #10 + '0' + #10 + '3' + #10)
end;

procedure TSepCompileTests.TestIncrementalRebuild_OpenArrayProcType_Warm;
const
  LibSrc =
    '''
    unit OAProc;
    interface
    type
      TCnt = function(const A: array of Int): Int;
    function Cnt(const A: array of Int): Int;
    implementation
    function Cnt(const A: array of Int): Int;
    begin
      Result := Length(A)
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseOAProc;
    uses OAProc;
    var
      C: TCnt;
      D: array of Int;
    begin
      C := @Cnt;
      SetLength(D, 5);
      WriteLn(C([1, 2, 3]));
      WriteLn(C(D))
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/OAProc.pas';
  ProgPas  := FScratch + '/use_oaproc.pas';
  ProgBin  := FScratch + '/use_oaproc';
  CacheDir := FScratch + '/units-oaproc';

  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  { Pass 0 fills the cache from source; pass 1 imports OAProc from its .bif. }
  for Pass := 0 to 1 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]), '3' + #10 + '5' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_InterfaceArrayConsts_Warm;
const
  LibSrc =
    '''
    unit ArrConsts;
    interface
    type
      TColour = (cRed, cGreen, cBlue);
      TTriple = array[0..2] of Int32;
    const
      Fixed: array[1..3] of Int32 = (7, 8, 9);
      Dyn: array of Byte = (4, 5, 6, 250);
      Names: array[TColour] of string = ('red', 'green', 'blue');
      Grid: array[0..1, 0..2] of Int32 = ((1, 2, 3), (4, 5, 6));
      Named: TTriple = (10, 20, 30);
      Flags: array[Boolean] of Int32 = (100, 200);
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program UseArrConsts;
    uses ArrConsts;
    var I: Int32;
    begin
      I := 2;
      WriteLn(Fixed[1], ' ', Fixed[I], ' ', Low(Fixed), ' ', High(Fixed));
      WriteLn(Dyn[3], ' ', Length(Dyn));
      WriteLn(Names[cGreen], ' ', Names[cBlue]);
      WriteLn(Grid[1, 2], ' ', Grid[0, I]);
      WriteLn(Named[1]);
      WriteLn(Flags[True])
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  { Array constants declared in a unit INTERFACE, read by an importing
    program.  Pass 0 builds the unit from source; pass 1 imports it from its
    cached .bif.  The CONST block used to carry only scalar fields, so on the
    warm pass every array const came back as an Integer and the program was
    rejected ("String subscript '[]' requires a string expression, got
    'Int32'") -- BUG-20261008-warm-embed-dynarray-const-import.  Every index
    form is covered: integer range, dynamic, enum, multi-dimensional, a named
    array type and Boolean. }
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/ArrConsts.pas';
  ProgPas  := FScratch + '/use_arrconsts.pas';
  ProgBin  := FScratch + '/use_arrconsts';
  CacheDir := FScratch + '/units-arrconsts';

  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]),
      '7 8 1 3' + #10 + '250 4' + #10 + 'green blue' + #10 + '6 3' + #10 +
      '20' + #10 + '200' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_InterfaceTypedScalarConsts_Warm;
const
  LibSrc =
    '''
    unit ScalConsts;
    interface
    type
      TColour = (cRed, cGreen, cBlue);
    const
      Base = 5;
      Alias = Base;
      Fav = cGreen;
      Typed: TColour = cBlue;
      On = True;
      Big = 40000000000;
      Ratio = 2.5;
      Same = Ratio;
      Tag = 'v' + 'w';
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program UseScalConsts;
    uses ScalConsts;
    { an untyped constant is Int (D4): Show(Alias) reaches Int64 }
    procedure Show(X: Int32); overload; begin Write('int ') end;
    procedure Show(X: Int64); overload; begin Write('int64 ') end;
    procedure Show(X: TColour); overload; begin Write('colour ') end;
    procedure Show(X: Boolean); overload; begin Write('bool ') end;
    var C: TColour;
    begin
      C := Fav;
      WriteLn(Alias + 1, ' ', Ord(C), ' ', Ord(Typed), ' ', On, ' ', C = Fav);
      WriteLn(Big, ' ', Same * 2:0:2, ' ', Tag);
      Show(Alias); Show(Fav); Show(Typed); Show(On); Show(Big);
      WriteLn()
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/ScalConsts.pas';
  ProgPas  := FScratch + '/use_scalconsts.pas';
  ProgBin  := FScratch + '/use_scalconsts';
  CacheDir := FScratch + '/units-scalconsts';

  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]),
      '6 1 2 True True' + #10 + '40000000000 5.00 vw' + #10 +
      'int64 colour colour bool int64 ' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_ConstExprArrayBound_Warm;
const
  LibSrc =
    '''
    unit ArrBounds;
    interface
    const
      N = 4;
    type
      TR = record
        A: Int32;
        CC: array[0..N - 1] of Byte;
        M: array[1..N * 2] of array[0..N - 2] of Int32;
      end;
      TC = class
        Buf: array[0..N + 1] of Byte;
      end;
    var
      G: array[-1..N] of UInt16;
    procedure Fill(var R: TR);
    implementation
    procedure Fill(var R: TR);
    begin
      R.CC[N - 1] := 7;
      R.M[N * 2][N - 2] := 9;
      G[-1] := 11
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseArrBounds;
    uses ArrBounds;
    var R: TR; C: TC;
    begin
      Fill(R);
      C := TC.Create();
      C.Buf[N + 1] := 122;
      WriteLn(SizeOf(TR), ' ', R.CC[3], ' ', R.M[8][2], ' ', G[-1], ' ',
        High(G), ' ', C.Buf[5])
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  LibPas   := FScratch + '/ArrBounds.pas';
  ProgPas  := FScratch + '/use_arrbounds.pas';
  ProgBin  := FScratch + '/use_arrbounds';
  CacheDir := FScratch + '/units-arrbounds';
  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    DeleteFile(ProgBin);
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]),
      '104 7 9 11 4 122' + #10, Captured);
  end;
end;

{ BUG-20260921-nested-forward-pointer-alias: the warm build failed with
  "Class TList1 field type PNode unresolved" -- the .bif dropped nested
  plain aliases, in either declaration order. }
{ BUG-20261004-warmcache-overload-lost-after-dep-edit: umid names ubase's
  TBag without `uses ubase` (it sees it through the open unit-symbol leak,
  BUG-20261005-unit-symbol-leak).  Editing ubase recompiled it while umid
  kept its cached iface, whose TBag no longer matched the caller's, and the
  warm build failed: "No matching overload for 'TLinker.Collect'".  The
  compiler's own blaise.linker.elf hit exactly this after any edit to
  classes.pas. }
procedure TSepCompileTests.TestIncrementalRebuild_LeakedDependencyEdited;
const
  BaseSrc =
    '''
    unit ubase;
    interface
    type
      TBag = class
        N: Int32;
      end;
    implementation
    end.
    ''';
  MidSrc =
    '''
    unit umid;
    interface
    uses ubase;
    type
      TLinker = class
        function Collect(ADest: TBag): Int32;
      end;
    implementation
    function TLinker.Collect(ADest: TBag): Int32;
    begin
      ADest.N := ADest.N + 1;
      Result := ADest.N
    end;
    end.
    ''';
  ProgSrc =
    '''
    program useleak;
    uses ubase, umid;
    var L: TLinker; B: TBag;
    begin
      L := TLinker.Create();
      B := TBag.Create();
      B.N := High(Int32) - 1;
      WriteLn(L.Collect(B))
    end.
    ''';
var
  BasePas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  BasePas  := FScratch + '/ubase.pas';
  ProgPas  := FScratch + '/useleak.pas';
  ProgBin  := FScratch + '/useleak';
  CacheDir := FScratch + '/units-useleak';
  WriteFile(BasePas, BaseSrc);
  WriteFile(FScratch + '/umid.pas', MidSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    { the second build follows an edit to ubase alone }
    if Pass = 1 then
      WriteFile(BasePas, BaseSrc + '{ edited }' + #10);
    DeleteFile(ProgBin);
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]), '2147483647' + #10, Captured);
  end;
end;

{ The cache validator hashed a unit's source through TStringList.Text,
  which normalises line endings and appends a final newline; the writer
  hashed the raw bytes.  A file with no final newline, or with CRLF
  endings, never validated, so it was recompiled on every build -- the
  compiler's own blaise.codegen.pas was, twice per build. }
procedure TSepCompileTests.TestIncrementalRebuild_NoFinalNewline_StaysCached;
const
  ProgSrc =
    '''
    program usenl;
    uses unonl, ucrlf;
    begin
      WriteLn(A() + B())
    end.
    ''';
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  ProgPas  := FScratch + '/usenl.pas';
  ProgBin  := FScratch + '/usenl';
  CacheDir := FScratch + '/units-usenl';
  WriteFile(FScratch + '/unonl.pas',
    'unit unonl;' + #10 + 'interface' + #10 + 'function A: Int;' + #10 +
    'implementation' + #10 + 'function A: Int; begin Result := 40 end;' +
    #10 + 'end.');
  WriteFile(FScratch + '/ucrlf.pas',
    'unit ucrlf;' + #13#10 + 'interface' + #13#10 + 'function B: Int;' +
    #13#10 + 'implementation' + #13#10 +
    'function B: Int; begin Result := 2 end;' + #13#10 + 'end.' + #13#10);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    DeleteFile(ProgBin);
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    if Pass = 1 then
      AssertTrue('the warm build reuses both units: ' + Captured,
        Pos('recompiling from source', Captured) < 0);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d stdout', [Pass]), '42' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_NestedPointerAlias_Warm;
const
  LibSrc =
    '''
    unit NestPtrs;
    interface
    type
      TList1 = class
        type
          PNode = ^TNode;
          TNode = record
            Val: Int;
            Next: PNode;
          end;
        var
          Head: PNode;
        function Count: Int;
      end;
      TList2 = class
        type
          TItem = record
            Val: Int;
          end;
          PItem = ^TItem;
        var
          First: PItem;
      end;
    implementation
    function TList1.Count: Int;
    var Q: PNode;
    begin
      Result := 0;
      Q := Head;
      while Q <> nil do begin Inc(Result); Q := Q^.Next end
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseNestPtrs;
    uses NestPtrs;
    var
      L: TList1;
      N1, N2: TList1.TNode;
      L2: TList2;
      It: TList2.TItem;
    begin
      N2.Val := 2; N2.Next := nil;
      N1.Val := 1; N1.Next := @N2;
      L := TList1.Create();
      L.Head := @N1;
      It.Val := 9;
      L2 := TList2.Create();
      L2.First := @It;
      WriteLn(L.Count(), ' ', L.Head^.Next^.Val, ' ', L2.First^.Val)
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  LibPas   := FScratch + '/NestPtrs.pas';
  ProgPas  := FScratch + '/use_nestptrs.pas';
  ProgBin  := FScratch + '/use_nestptrs';
  CacheDir := FScratch + '/units-nestptrs';
  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    DeleteFile(ProgBin);
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]), '2 2 9' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_ArrayAliasAsGenericArg_Warm;
const
  TypesSrc =
    '''
    unit base.types;
    interface
    type
      TPcm = array of Int16;
      TQuad = array[0..3] of Int16;
    implementation
    end.
    ''';
  HelperSrc =
    '''
    unit helper.concatpcm;
    interface
    uses base.types;
    function CcPcm(A1, A2: TPcm): TPcm;
    implementation
    function CcPcm(A1, A2: TPcm): TPcm;
    var
      I: Int;
    begin
      SetLength(Result, Length(A1) + Length(A2));
      for I := 0 to Length(A1) - 1 do
        Result[I] := A1[I];
      for I := 0 to Length(A2) - 1 do
        Result[Length(A1) + I] := A2[I];
    end;
    end.
    ''';
  ProgSrc =
    '''
    program use_pcm;
    uses classes, generics.collections, base.types, helper.concatpcm;
    type
      TDi = TDictionary<string, TPcm>;
    var
      P1, P2, P3: TPcm;
      Q: TQuad;
      Di: TDi;
      Lq: TList<TQuad>;
    begin
      SetLength(P1, 2);
      P1[0] := Low(Int16);
      P1[1] := High(Int16);
      SetLength(P2, 1);
      P2[0] := -1;
      Di := TDi.Create;
      Di.Add('p1', P1);
      Di.Add('p2', P2);
      if Di.ContainsKey('p1') then
        P3 := CcPcm(P1, Di.GetItem('p2'));
      P1 := Di.GetItem('p1');
      Q[0] := Low(Int16);
      Q[3] := High(Int16);
      Lq := TList<TQuad>.Create;
      Lq.Add(Q);
      Q := Lq[0];
      WriteLn(Length(P3), ' ', P3[0], ' ', P3[1], ' ', P3[2], ' ',
        Length(P1), ' ', Lq[0][0], ' ', Q[3])
    end.
    ''';
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  ProgPas  := FScratch + '/use_pcm.pas';
  ProgBin  := FScratch + '/use_pcm';
  CacheDir := FScratch + '/units-pcm';
  WriteFile(FScratch + '/base.types.pas', TypesSrc);
  WriteFile(FScratch + '/helper.concatpcm.pas', HelperSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    DeleteFile(ProgBin);
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch,
                     '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                    Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]),
      '3 -32768 32767 -1 2 -32768 32767' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_PointerAliasAsGenericArg_Warm;
const
  LibSrc =
    '''
    unit PtrTypes;
    interface
    type
      TPt = record
        X, Y: Int32;
      end;
      PPt = ^TPt;
      PI64 = ^Int64;
      TBox = class
        type
          TNode = record
            V: Int32;
          end;
          PNode = ^TNode;
      end;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program use_ptrs;
    uses classes, Generics.Collections, PtrTypes;
    var
      R: TPt;
      V: Int64;
      P: PPt;
      L: TList<PPt>;
      LI: TList<PI64>;
      N: TBox.TNode;
      LN: TList<TBox.PNode>;
    begin
      R.X := Low(Int32);
      R.Y := High(Int32);
      V := Low(Int64);
      L := TList<PPt>.Create;
      L.Add(@R);
      P := L[0];
      LI := TList<PI64>.Create;
      LI.Add(@V);
      N.V := 7;
      LN := TList<TBox.PNode>.Create;
      LN.Add(@N);
      WriteLn(P^.X, ' ', L[0]^.Y, ' ', LI[0]^, ' ', LN[0]^.V)
    end.
    ''';
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  ProgPas  := FScratch + '/use_ptrs.pas';
  ProgBin  := FScratch + '/use_ptrs';
  CacheDir := FScratch + '/units-ptrs';
  WriteFile(FScratch + '/PtrTypes.pas', LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    DeleteFile(ProgBin);
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch,
                     '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                    Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]),
      '-2147483648 2147483647 -9223372036854775808 7' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_TypeIndexedArrayAlias_Warm;
const
  LibSrc =
    '''
    unit IdxArrs;
    interface
    type
      TC = (cRed, cGreen, cBlue);
      TArr = array[boolean] of Int32;
      TByC = array[TC] of Int32;
      TByB = array[Byte] of Byte;
      TFT = array[False..True] of Int64;
      TGrid = array[Boolean, TC] of UInt16;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program UseIdxArrs;
    uses IdxArrs;
    var
      R: TArr; C: TByC; B: TByB; F: TFT; G: TGrid;
    begin
      R[FALSE] := 7;
      C[cBlue] := 8;
      B[255] := 9;
      F[True] := 10;
      G[True, cGreen] := 11;
      WriteLn(R[FALSE], ' ', C[cBlue], ' ', B[255], ' ', F[True], ' ',
        G[True, cGreen], ' ', SizeOf(TArr), ' ', SizeOf(TByC), ' ',
        SizeOf(TByB), ' ', SizeOf(TGrid))
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  LibPas   := FScratch + '/IdxArrs.pas';
  ProgPas  := FScratch + '/use_idxarrs.pas';
  ProgBin  := FScratch + '/use_idxarrs';
  CacheDir := FScratch + '/units-idxarrs';
  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    DeleteFile(ProgBin);
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]),
      '7 8 9 10 11 8 12 256 12' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_CtorIdentity_Warm;
const
  LibSrc =
    '''
    unit CtorLib;
    interface
    type
      TThing = class
        V: Int;
        constructor Init(A: Int);
        static function CreateDefault(): TThing;
      end;
      TThingClass = class of TThing;
      TBigThing = class(TThing)
        constructor Init(A: Int);
      end;
    implementation
    constructor TThing.Init(A: Int); begin V := A; end;
    function TThing.CreateDefault(): TThing; begin Result := TThing.Init(42); end;
    constructor TBigThing.Init(A: Int); begin V := A * 100; end;
    end.
    ''';
  ProgSrc =
    '''
    program UseCtorLib;
    uses CtorLib;
    var T: TThing; C: TThingClass;
    begin
      T := TThing.CreateDefault();
      Write(T.V, ' ');
      T := TThing.Init(3);
      Write(T.V, ' ');
      C := TBigThing;
      T := C.Init(2);
      WriteLn(T.V)
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/CtorLib.pas';
  ProgPas  := FScratch + '/use_ctorlib.pas';
  ProgBin  := FScratch + '/use_ctorlib';
  CacheDir := FScratch + '/units-ctorlib';

  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]), '42 3 200' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_MetaclassClassName_Warm;
const
  LibSrc =
    '''
    unit MetaNameLib;
    interface
    type
      TShape = class
      end;
      TShapeClass = class of TShape;
      TCircle = class(TShape)
      end;
    function DescribeKind(AKind: TShapeClass): string;
    implementation
    function DescribeKind(AKind: TShapeClass): string;
    begin
      Result := 'kind ' + AKind.ClassName;
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseMetaNameLib;
    uses MetaNameLib;
    var K: TShapeClass;
    begin
      K := TCircle;
      WriteLn(K.ClassName, ' ', TCircle.ClassName, ' ', DescribeKind(K), ' ',
        DescribeKind(TShape), ' ', K.ClassType = TCircle)
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/MetaNameLib.pas';
  ProgPas  := FScratch + '/use_metanamelib.pas';
  ProgBin  := FScratch + '/use_metanamelib';
  CacheDir := FScratch + '/units-metanamelib';

  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  for Pass := 0 to 1 do
  begin
    DeleteFile(ProgBin);
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir,
                     '--unit-path', FScratch], Captured);
    AssertEquals(Format('build%d exit code (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Format('build%d run exit code', [Pass]), 0, Rc);
    AssertEquals(Format('build%d stdout', [Pass]),
      'TCircle TCircle kind TCircle kind TShape True' + #10, Captured);
  end;
end;

procedure TSepCompileTests.TestIncrementalRebuild_SharedEnumMemberName_Warm;
const
  DualSrc =
    '''
    unit DualEnum;
    interface
    type
      TColour = (cRed, cShared, cBlue);
      TShape = (sBox, sShared, sDot);
      TColours = set of TColour;
      TShapes = set of TShape;
    function CountColours(const C: TColours): Int;
    function CountShapes(const S: TShapes): Int;
    implementation
    function CountColours(const C: TColours): Int;
    var
      E: TColour;
    begin
      Result := 0;
      for E := cRed to cBlue do
        if E in C then Inc(Result)
    end;
    function CountShapes(const S: TShapes): Int;
    var
      E: TShape;
    begin
      Result := 0;
      for E := sBox to sDot do
        if E in S then Inc(Result)
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseDualEnum;
    uses DualEnum;
    begin
      WriteLn(CountColours([cRed, cShared]));
      WriteLn(CountShapes([sShared, sDot]))
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/DualEnum.pas';
  ProgPas  := FScratch + '/use_dualenum.pas';
  ProgBin  := FScratch + '/use_dualenum';
  CacheDir := FScratch + '/units-dualenum';

  WriteFile(LibPas, DualSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 run exit code', 0, Rc);
  AssertEquals('build1 stdout', '2' + #10 + '2' + #10, Captured);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout (shared member name)', '2' + #10 + '2' + #10, Captured)
end;

procedure TSepCompileTests.TestIncrementalRebuild_SharedEnumMemberName_BareRef_Warm;
const
  DualSrc =
    '''
    unit BareDual;
    interface
    type
      TColour = (cRed, cShared, cBlue);
      TShape = (sBox, sMid, sPad, cShared);
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program UseBareDual;
    uses BareDual;
    var
      S: TShape;
    begin
      S := cShared;
      WriteLn(Ord(S))
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/BareDual.pas';
  ProgPas  := FScratch + '/use_baredual.pas';
  ProgBin  := FScratch + '/use_baredual';
  CacheDir := FScratch + '/units-baredual';

  WriteFile(LibPas, DualSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 run exit code', 0, Rc);
  { The declared type TShape narrows the shared name to its own member. }
  AssertEquals('build1 stdout (Ord(TShape.cShared))', '3' + #10, Captured);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout (cached shared name, same ordinal)',
               '3' + #10, Captured)
end;

procedure TSepCompileTests.TestDebugOpdf_PerUnitSection_InDependencyObject;
const
  DepSrc =
    '''
    unit OpdfDep;
    interface
    procedure Greet(const AName: string);
    implementation
    procedure Greet(const AName: string);
    var
      Total: Int;
      Msg: string;
    begin
      Total := 0;
      Msg := 'Hello, ';
      Msg := Msg + AName;
      Total := Total + 1;
      WriteLn(Msg);
      Total := Total + 1;
      WriteLn('Count is ', Total)
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseOpdfDep;
    uses OpdfDep;
    begin
      Greet('World')
    end.
    ''';
var
  DepPas, ProgPas, ProgBin, CacheDir, DepObj: string;
  Captured, ObjOut: string;
  Rc, MagicAt, WantArch: Int;
  FIn: TFileInputStream;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas   := FScratch + '/OpdfDep.pas';
  ProgPas  := FScratch + '/use_opdfdep.pas';
  ProgBin  := FScratch + '/use_opdfdep';
  CacheDir := FScratch + '/units-opdf';
  DepObj   := CacheDir + '/opdfdep.o';

  WriteFile(DepPas, DepSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  { Default (incremental) native build with --debug-opdf: the dependency
    unit is compiled to its own .o in the cache dir.  With per-unit OPDF the
    worker embeds a self-contained .opdf section into that .o so pdr can break
    inside OpdfDep.Greet.  Before this feature only the program object carried
    OPDF, so the dependency .o had no .opdf section. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native', '--debug-opdf',
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(--debug-opdf) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_opdfdep exists', FileExists(ProgBin));
  AssertTrue('dependency object exists at ' + DepObj, FileExists(DepObj));

  { The unit .o must carry an OPDF payload whose header names THIS host's
    architecture.  Read the object's bytes rather than asking objdump (ELF-only
    and absent on macOS): the header is the magic 'OPDF', a 2-byte version, a
    16-byte build id, then TargetArch (opdf_types: archX86_64 = 2,
    archAArch64 = 4).  The arm64 emitter used to write 2 on every target. }
  FIn := TFileInputStream.Create(DepObj);
  try
    SetLength(ObjOut, Int32(FIn.Size()));
    if Length(ObjOut) > 0 then
      FIn.Read(PChar(ObjOut), Length(ObjOut));
  finally
    FIn.Free();
  end;
  MagicAt := Pos('OPDF' + #2 + #0, ObjOut);
  AssertTrue('dependency .o carries an OPDF payload', MagicAt >= 0);
  if HostTarget().CPU = cpuArm64 then
    WantArch := 4
  else
    WantArch := 2;
  AssertEquals('OPDF TargetArch matches the host CPU', WantArch,
    StrAt(ObjOut, MagicAt + 22));

  { The program still runs correctly. }
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_opdfdep exit code', 0, Rc);
  AssertEquals('use_opdfdep stdout', 'Hello, World' + #10 + 'Count is 2' + #10,
    Captured)
end;

procedure TSepCompileTests.TestDebugOpdf_UnitAsSource_Compiles;
const
  UnitSrc =
    '''
    unit OpdfTop;
    interface
    uses SysUtils;
    type
      TRate = (rLow = 8000, rHigh = 44100);
      TSettings = record
        Wpm: Int;
        Rate: TRate;
        Level: Float32;
      end;
    var
      Defaults: TSettings;
    function Describe(): string;
    implementation
    function Describe(): string;
    var
      N: Int;
    begin
      N := Ord(Defaults.Rate);
      Result := IntToStr(Defaults.Wpm) + ' ' + IntToStr(N)
    end;
    initialization
      Defaults.Wpm := 18;
      Defaults.Rate := rHigh;
      Defaults.Level := 0.75;
    end.
    ''';
  ProgSrc =
    '''
    program UseOpdfTop;
    uses OpdfTop;
    begin
      WriteLn(Describe())
    end.
    ''';
var
  Dir, UnitPas, UnitObj, ProgPas, ProgBin: string;
  Captured, ObjOut: string;
  Rc, MagicAt, WantArch: Int;
  FIn: TFileInputStream;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  Dir := FScratch + '/gh231_unit_opdf';
  ForceDirectories(Dir);
  UnitPas := Dir + '/opdftop.pas';
  UnitObj := Dir + '/opdftop.o';
  ProgPas := Dir + '/use_opdftop.pas';
  ProgBin := Dir + '/use_opdftop';
  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', UnitPas, '--output', UnitObj,
                   '--debug-opdf',
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                  Captured);
  AssertEquals('unit --debug-opdf exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('unit object exists', FileExists(UnitObj));

  FIn := TFileInputStream.Create(UnitObj);
  try
    SetLength(ObjOut, Int32(FIn.Size()));
    if Length(ObjOut) > 0 then
      FIn.Read(PChar(ObjOut), Length(ObjOut));
  finally
    FIn.Free();
  end;
  MagicAt := Pos('OPDF' + #2 + #0, ObjOut);
  AssertTrue('unit object carries an OPDF payload', MagicAt >= 0);
  if HostTarget().CPU = cpuArm64 then
    WantArch := 4
  else
    WantArch := 2;
  AssertEquals('OPDF TargetArch matches the host CPU', WantArch,
    StrAt(ObjOut, MagicAt + 22));

  { The object is the only way to resolve OpdfTop once the source is gone. }
  DeleteFile(UnitPas);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--debug-opdf',
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                  Captured);
  AssertEquals('program compile exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_opdftop exit code', 0, Rc);
  AssertEquals('use_opdftop stdout', '18 44100' + #10, Captured)
end;

procedure TSepCompileTests.TestDebugOpdf_StdlibGenericsAndDottedUnit_Links;
const
  UnitSrc =
    '''
    unit Opdf.Shapes;
    interface
    type
      TBox<T> = class
      private
        FItem: T;
        function GetItem: T;
        procedure SetItem(AValue: T);
      public
        property Item: T read GetItem write SetItem;
      end;
      TSquare = class
      private
        FSide: Int32;
        function GetArea: Int32;
      public
        constructor Create(ASide: Int32);
        property Area: Int32 read GetArea;
      end;
    var
      GBox: TBox<Int32>;
    implementation
    function TBox<T>.GetItem: T;
    begin
      Result := FItem;
    end;
    procedure TBox<T>.SetItem(AValue: T);
    begin
      FItem := AValue;
    end;
    constructor TSquare.Create(ASide: Int32);
    begin
      FSide := ASide;
    end;
    function TSquare.GetArea: Int32;
    begin
      Result := FSide * FSide;
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseOpdfShapes;
    uses Classes, SysUtils, StrUtils, Generics.Collections, Opdf.Shapes;
    var
      SL: TStringList;
      L: TList<String>;
      Sq: TSquare;
    begin
      SL := TStringList.Create();
      SL.Add('a');
      SL.Add('b');
      L := TList<String>.Create();
      L.Add('x');
      GBox := TBox<Int32>.Create();
      GBox.Item := 5;
      Sq := TSquare.Create(3);
      WriteLn(IntToStr(SL.Count) + ' ' + L[0] + ' ' + IntToStr(GBox.Item) +
        ' ' + IntToStr(Sq.Area));
    end.
    ''';
var
  Dir, ProgPas, ProgBin, Mode: string;
  Captured: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  { Both OPDF emission paths: the default incremental build (one section per
    unit object) and the whole-program build (one section for everything). }
  for Pass := 0 to 1 do
  begin
    if Pass = 0 then
      Mode := 'incremental'
    else
      Mode := 'whole-program';
    Dir := FScratch + '/gh253_opdf_' + IntToStr(Pass);
    ForceDirectories(Dir);
    ProgPas := Dir + '/use_opdfshapes.pas';
    ProgBin := Dir + '/use_opdfshapes';
    WriteFile(Dir + '/opdf.shapes.pas', UnitSrc);
    WriteFile(ProgPas, ProgSrc);

    if Pass = 0 then
      Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                       '--debug-opdf',
                       '--unit-path', Dir,
                       '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                      Captured)
    else
      Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                       '--debug-opdf', '--no-incremental',
                       '--unit-path', Dir,
                       '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                      Captured);
    AssertEquals(Mode + ' --debug-opdf exit code (out: ' + Captured + ')',
      0, Rc);
    { the Mach-O linker tolerates an unresolved OPDF reference with a note
      and leaves the address 0; the ELF link rejects it outright }
    AssertTrue(Mode + ' OPDF references only defined symbols (out: ' +
      Captured + ')', Pos('undefined symbol', Captured) < 0);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals(Mode + ' use_opdfshapes exit code', 0, Rc);
    AssertEquals(Mode + ' use_opdfshapes stdout', '2 x 5 9' + #10, Captured);
  end;
end;

{ Shared source for the two cross-unit static-member tests below.  RegModU
  declares a class with all three static member forms; the consuming program
  reaches them across the compiled .bif boundary. }
const
  StaticRegModSrc =
    '''
    unit RegModU;
    interface
    type
      TReg = class
      private static var
        FCount: Int;
      public
        static function Next: Int;
        { Static property whose getter is a static method: exercises
          TPropertyDecl.IsStatic surviving the .bif round-trip (a non-static
          import would dispatch with a bogus Self). }
        static property Counter: Int read Next;
      public static const
        Tag = 7;
      end;
    implementation
    static function TReg.Next: Int;
    begin
      FCount := FCount + 1;
      Result := FCount;
    end;
    end.
    ''';
  StaticRegProgSrc =
    '''
    program UseReg;
    uses RegModU;
    begin
      WriteLn(TReg.Next());
      WriteLn(TReg.Next());
      WriteLn(TReg.Counter);
      WriteLn(TReg.Tag)
    end.
    ''';

const
  RecClosUnitSrc =
    '''
    unit recclos;
    interface
    type
      TVal = record
        X: Int;
        static function Make(A: Int): TVal;
        function Doubled: Int;
      end;
      TStep = reference to procedure;
      TWalker = class
      public
        procedure Walk(AMsg: string; AStep: TStep); overload;
        procedure Walk(AStep: TStep); overload;
      end;
    implementation
    static function TVal.Make(A: Int): TVal;
    begin
      Result.X := A
    end;
    function TVal.Doubled: Int;
    begin
      Result := X * 2
    end;
    procedure TWalker.Walk(AMsg: string; AStep: TStep);
    begin
      WriteLn(AMsg);
      AStep()
    end;
    procedure TWalker.Walk(AStep: TStep);
    begin
      AStep()
    end;
    end.
    ''';
  RecClosProgSrc =
    '''
    program userec;
    uses recclos;
    var
      V: TVal;
      W: TWalker;
    begin
      V := TVal.Make(21);
      W := TWalker.Create();
      W.Walk('go', procedure begin WriteLn(V.Doubled()) end)
    end.
    ''';

procedure TSepCompileTests.RunRecordMethodsAndClosuresWarmCache(
  const ABackend: string);
var
  UnitPas, ProgPas, ProgBin, CacheDir: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  UnitPas  := FScratch + '/recclos.pas';
  ProgPas  := FScratch + '/userec_' + ABackend + '.pas';
  ProgBin  := FScratch + '/userec_' + ABackend;
  CacheDir := FScratch + '/units-recclos-' + ABackend;
  WriteFile(UnitPas, RecClosUnitSrc);
  WriteFile(ProgPas, RecClosProgSrc);
  ForceDirectories(CacheDir);

  { Build 1: cold cache — everything from source. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', ABackend,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('cold build exit (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('cold run exit', 0, Rc);
  AssertEquals('cold stdout', 'go' + #10 + '42' + #10, Captured);

  { Build 2: warm cache — recclos loads from its .bif; the record's static
    and instance methods and the reference-to overloads must all resolve. }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', ABackend,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('warm build exit (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('warm run exit', 0, Rc);
  AssertEquals('warm stdout', 'go' + #10 + '42' + #10, Captured)
end;

procedure TSepCompileTests.TestRecordMethodsAndClosures_WarmCache_Native;
begin
  Self.RunRecordMethodsAndClosuresWarmCache('native');
end;

procedure TSepCompileTests.TestStaticMembers_CrossUnit_Native;
var
  UnitPas, ProgPas, ProgBin, CacheDir: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitPas  := FScratch + '/RegModU.pas';
  ProgPas  := FScratch + '/use_reg_native.pas';
  ProgBin  := FScratch + '/use_reg_native';
  CacheDir := FScratch + '/units-static-native';

  WriteFile(UnitPas, StaticRegModSrc);
  WriteFile(ProgPas, StaticRegProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('native build1 exit (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('native build1 run exit', 0, Rc);
  AssertEquals('native build1 stdout', '1' + #10 + '2' + #10 + '3' + #10 + '7' + #10, Captured);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('native build2 exit (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('native build2 run exit', 0, Rc);
  AssertEquals('native build2 stdout', '1' + #10 + '2' + #10 + '3' + #10 + '7' + #10, Captured)
end;

procedure TSepCompileTests.TestSameNamedModuleVar_AcrossUnits_ExternalLink_Native;
{ ua and ub each declare `var GVal: Integer` AND `threadvar GTls: Integer`.  On
  the native backend these must become ua_GVal/ub_GVal and ua_GTls/ub_GTls, not a
  single colliding GVal/GTls — proved by building with the EXTERNAL linker (which
  hard-fails on a duplicate definition) and by the program printing all four
  independent values. }
const
  UnitASrc =
    '''
    unit uaMV;
    interface
    procedure SetA(X: Int);
    function GetA: Int;
    procedure SetTlsA(X: Int);
    function GetTlsA: Int;
    implementation
    var GVal: Int;
    threadvar GTls: Int;
    procedure SetA(X: Int); begin GVal := X; end;
    function GetA: Int; begin Result := GVal; end;
    procedure SetTlsA(X: Int); begin GTls := X; end;
    function GetTlsA: Int; begin Result := GTls; end;
    end.
    ''';
  UnitBSrc =
    '''
    unit ubMV;
    interface
    procedure SetB(X: Int);
    function GetB: Int;
    procedure SetTlsB(X: Int);
    function GetTlsB: Int;
    implementation
    var GVal: Int;
    threadvar GTls: Int;
    procedure SetB(X: Int); begin GVal := X; end;
    function GetB: Int; begin Result := GVal; end;
    procedure SetTlsB(X: Int); begin GTls := X; end;
    function GetTlsB: Int; begin Result := GTls; end;
    end.
    ''';
  ProgSrc =
    '''
    program useMV;
    uses uaMV, ubMV;
    begin
      SetA(11); SetB(22);
      SetTlsA(33); SetTlsB(44);
      WriteLn(GetA());
      WriteLn(GetB());
      WriteLn(GetTlsA());
      WriteLn(GetTlsB());
    end.
    ''';
var
  UnitAPas, UnitBPas, ProgPas, ProgBin, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitAPas := FScratch + '/uaMV.pas';
  UnitBPas := FScratch + '/ubMV.pas';
  ProgPas  := FScratch + '/use_mv_native.pas';
  ProgBin  := FScratch + '/use_mv_native';

  WriteFile(UnitAPas, UnitASrc);
  WriteFile(UnitBPas, UnitBSrc);
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native', '--linker', 'external',
                   '--unit-path', FScratch], Captured);
  AssertEquals('native external link exit (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_mv_native exists', FileExists(ProgBin));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_mv_native run exit', 0, Rc);
  AssertEquals('use_mv_native stdout',
    '11' + #10 + '22' + #10 + '33' + #10 + '44' + #10, Captured)
end;

procedure TSepCompileTests.TestGenericInstance_CrossUnitCache_DefaultPropSetter_Runs;
const
  GenSrc =
    '''
    unit ugenBP;
    interface
    type
      TReg<T> = class
      private
        FVal: T;
        function GetItem(AKey: Int): T;
        procedure SetItem(AKey: Int; AVal: T);
      public
        procedure Put(AVal: T);
        function Get(): T;
        property Items[AKey: Int]: T read GetItem write SetItem; default;
      end;
    implementation
    function TReg<T>.GetItem(AKey: Int): T;
    begin
      Result := FVal
    end;
    procedure TReg<T>.SetItem(AKey: Int; AVal: T);
    begin
      FVal := AVal
    end;
    procedure TReg<T>.Put(AVal: T);
    begin
      FVal := AVal
    end;
    function TReg<T>.Get(): T;
    begin
      Result := FVal
    end;
    end.
    ''';
  ProviderSrc =
    '''
    unit uproviderBP;
    interface
    uses ugenBP;
    function ProvideReg(): TReg<Int>;
    implementation
    function ProvideReg(): TReg<Int>;
    begin
      Result := TReg<Int>.Create();
      Result[0] := 5
    end;
    end.
    ''';
  ReexportSrc =
    '''
    unit ureexportBP;
    interface
    uses ugenBP;
    type
      THolder = class
      public
        FReg: TReg<Int>;
        constructor Create();
      end;
    implementation
    constructor THolder.Create();
    begin
      FReg := TReg<Int>.Create()
    end;
    end.
    ''';
  Prog1Src =
    '''
    program prog1bp;
    uses ugenBP, uproviderBP, ureexportBP;
    var H: THolder;
    begin
      H := THolder.Create();
      H.FReg.Put(ProvideReg().Get());
      WriteLn(H.FReg.Get())
    end.
    ''';
  Consumer1Src =
    '''
    unit uconsumer1BP;
    interface
    uses ugenBP, ureexportBP;
    function ReadHolder(AH: THolder): Int;
    implementation
    function ReadHolder(AH: THolder): Int;
    begin
      Result := AH.FReg.Get()
    end;
    end.
    ''';
  Consumer2Src =
    '''
    unit uconsumer2BP;
    interface
    uses ugenBP, ureexportBP;
    procedure WriteHolder(AH: THolder; AVal: Int);
    implementation
    procedure WriteHolder(AH: THolder; AVal: Int);
    begin
      AH.FReg[0] := AVal
    end;
    end.
    ''';
  Prog2Src =
    '''
    program prog2bp;
    uses ugenBP, ureexportBP, uconsumer1BP, uconsumer2BP;
    var H: THolder;
    begin
      H := THolder.Create();
      WriteHolder(H, 42);
      WriteLn(ReadHolder(H))
    end.
    ''';
var
  GenPas, ProviderPas, ReexportPas: string;
  Consumer1Pas, Consumer2Pas: string;
  Prog1Pas, Prog2Pas, Prog1Bin, Prog2Bin: string;
  Cache1, Cache2: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  GenPas       := FScratch + '/ugenBP.pas';
  ProviderPas  := FScratch + '/uproviderBP.pas';
  ReexportPas  := FScratch + '/ureexportBP.pas';
  Consumer1Pas := FScratch + '/uconsumer1BP.pas';
  Consumer2Pas := FScratch + '/uconsumer2BP.pas';
  Prog1Pas     := FScratch + '/prog1bp.pas';
  Prog2Pas     := FScratch + '/prog2bp.pas';
  Prog1Bin     := FScratch + '/prog1bp';
  Prog2Bin     := FScratch + '/prog2bp';
  Cache1       := FScratch + '/cache1bp';
  Cache2       := FScratch + '/cache2bp';

  WriteFile(GenPas, GenSrc);
  WriteFile(ProviderPas, ProviderSrc);
  WriteFile(ReexportPas, ReexportSrc);
  WriteFile(Consumer1Pas, Consumer1Src);
  WriteFile(Consumer2Pas, Consumer2Src);
  WriteFile(Prog1Pas, Prog1Src);
  WriteFile(Prog2Pas, Prog2Src);
  ForceDirectories(Cache1);
  ForceDirectories(Cache2);

  { Process 1: populate cache1 with uprovider/ureexport compiled from source
    (uprovider's compile is where TReg<Integer> is first instantiated). }
  Rc := RunBlaise(['--source', Prog1Pas, '--output', Prog1Bin,
                   '--unit-cache', Cache1,
                   '--unit-path', FScratch], Captured);
  AssertEquals('prog1 build exit (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Prog1Bin, Captured);
  AssertEquals('prog1 run exit', 0, Rc);
  AssertEquals('prog1 stdout', '5' + #10, Captured);

  { Hide the cached units' sources so process 2 must import their .bifs. }
  DeleteFile(GenPas);
  DeleteFile(ProviderPas);
  DeleteFile(ReexportPas);

  { Process 2: fresh cache, consumers compiled from source against cache1's
    .bifs.  uconsumer1 (compiled first) inherits the import-time pending
    instance; uconsumer2's default-property write must reference a SetItem
    copy that actually exists in some linked object. }
  Rc := RunBlaise(['--source', Prog2Pas, '--output', Prog2Bin,
                   '--unit-cache', Cache2,
                   '--unit-path', Cache1,
                   '--unit-path', FScratch], Captured);
  AssertEquals('prog2 build exit (out: ' + Captured + ')', 0, Rc);
  AssertTrue('prog2 exists', FileExists(Prog2Bin));

  { The historical failure mode is a LAZY link: the build succeeds and the
    dynamic loader aborts at run time with
    "undefined symbol: ureexportBP_TReg_Integer_SetItem". }
  Rc := RunBinary(Prog2Bin, Captured);
  AssertEquals('prog2 run exit (loader must resolve all instance symbols)',
    0, Rc);
  AssertEquals('prog2 stdout', '42' + #10, Captured)
end;

procedure TSepCompileTests.TestGenericBodyClosure_RoundTrip_WithoutSource;
const
  DepSrc =
    '''
    unit uclosgen;
    interface
    type
      TGetter<T> = reference to function(): T;
      TBox<T> = class
      public
        FVal: T;
        function Make(): TGetter<T>;
      end;
    implementation
    function TBox<T>.Make(): TGetter<T>;
    begin
      Result := function(): T
        begin
          Result := FVal
        end;
    end;
    end.
    ''';
  ProgSrc =
    '''
    program useclos;
    uses uclosgen;
    var
      BI: TBox<Int>;
      BS: TBox<string>;
      GI: TGetter<Int>;
      GS: TGetter<string>;
    begin
      BI := TBox<Int>.Create();
      BI.FVal := 41;
      BS := TBox<string>.Create();
      BS.FVal := 'boxed';
      GI := BI.Make();
      GS := BS.Make();
      BS := nil;
      WriteLn(GI() + 1);
      WriteLn(GS())
    end.
    ''';
var
  DepPas, DepObj, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  DepPas  := FScratch + '/uclosgen.pas';
  DepObj  := FScratch + '/uclosgen.o';
  ProgPas := FScratch + '/useclos.pas';
  ProgBin := FScratch + '/useclos';

  WriteFile(DepPas, DepSrc);
  Rc := RunBlaise(['--source', DepPas, '--output', DepObj], Captured);
  AssertEquals('blaise(uclosgen) exit (out: ' + Captured + ')', 0, Rc);

  DeleteFile(DepPas);
  AssertFalse('uclosgen.pas hidden', FileExists(DepPas));

  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(useclos) exit (out: ' + Captured + ')', 0, Rc);

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('useclos run exit', 0, Rc);
  AssertEquals('useclos stdout', '42' + #10 + 'boxed' + #10, Captured)
end;

procedure TSepCompileTests.TestCollidingGenerics_TwoSourceUnits_Rejected;
const
  UnitASrc =
    '''
    unit GdupA;
    interface
    type
      TBox<T> = class
      public
        FValue: T;
      end;
    function MakeA(): Int;
    implementation
    function MakeA(): Int;
    var B: TBox<Int>;
    begin
      B := TBox<Int>.Create();
      B.FValue := 41;
      Result := B.FValue;
      B.Free()
    end;
    end.
    ''';
  UnitBSrc =
    '''
    unit GdupB;
    interface
    type
      TBox<T> = class
      public
        FTag: Int;
        FValue: T;
      end;
    function MakeB(): Int;
    implementation
    function MakeB(): Int;
    var B: TBox<Int>;
    begin
      B := TBox<Int>.Create();
      B.FValue := 1;
      Result := B.FValue;
      B.Free()
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseDup;
    uses GdupA, GdupB;
    begin
      WriteLn(MakeA() + MakeB())
    end.
    ''';
var
  ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  WriteFile(FScratch + '/GdupA.pas', UnitASrc);
  WriteFile(FScratch + '/GdupB.pas', UnitBSrc);
  ProgPas := FScratch + '/use_dup.pas';
  ProgBin := FScratch + '/use_dup';
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch], Captured);
  AssertTrue('compile must FAIL (colliding generic TBox), out: ' + Captured,
             Rc <> 0);
  AssertTrue('error names the colliding generic, out: ' + Captured,
             Pos('TBox', Captured) >= 0);
  AssertTrue('error says declared in both, out: ' + Captured,
             Pos('is declared in both', Captured) >= 0);
  AssertTrue('error names unit GdupA, out: ' + Captured,
             Pos('GdupA', Captured) >= 0);
  AssertTrue('error names unit GdupB, out: ' + Captured,
             Pos('GdupB', Captured) >= 0)
end;

procedure TSepCompileTests.TestCollidingGenerics_CachedIface_Rejected;
{ Same collision, but each unit is first compiled to its own .o (each is
  fine in isolation) and the sources are hidden — the consumer build sees
  only the cached .bif ifaces, so the conflict must be caught on the
  uSemanticImport registration path, not the source-analysis one. }
const
  UnitASrc =
    '''
    unit GcacA;
    interface
    type
      TBox<T> = class
      public
        FValue: T;
      end;
    function MakeA(): Int;
    implementation
    function MakeA(): Int;
    var B: TBox<Int>;
    begin
      B := TBox<Int>.Create();
      B.FValue := 41;
      Result := B.FValue;
      B.Free()
    end;
    end.
    ''';
  UnitBSrc =
    '''
    unit GcacB;
    interface
    type
      TBox<T> = class
      public
        FTag: Int;
        FValue: T;
      end;
    function MakeB(): Int;
    implementation
    function MakeB(): Int;
    var B: TBox<Int>;
    begin
      B := TBox<Int>.Create();
      B.FValue := 1;
      Result := B.FValue;
      B.Free()
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseCac;
    uses GcacA, GcacB;
    begin
      WriteLn(MakeA() + MakeB())
    end.
    ''';
var
  UnitAPas, UnitBPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitAPas := FScratch + '/GcacA.pas';
  UnitBPas := FScratch + '/GcacB.pas';
  ProgPas  := FScratch + '/use_cac.pas';
  ProgBin  := FScratch + '/use_cac';

  WriteFile(UnitAPas, UnitASrc);
  Rc := RunBlaise(['--source', UnitAPas,
                   '--output', FScratch + '/GcacA.o'], Captured);
  AssertEquals('blaise(GcacA) exit code 0' + #10 + Captured, 0, Rc);
  WriteFile(UnitBPas, UnitBSrc);
  Rc := RunBlaise(['--source', UnitBPas,
                   '--output', FScratch + '/GcacB.o'], Captured);
  AssertEquals('blaise(GcacB) exit code 0' + #10 + Captured, 0, Rc);

  DeleteFile(UnitAPas);
  DeleteFile(UnitBPas);

  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch], Captured);
  AssertTrue('compile must FAIL (colliding cached generic TBox), out: '
             + Captured, Rc <> 0);
  AssertTrue('error names the colliding generic, out: ' + Captured,
             Pos('TBox', Captured) >= 0);
  AssertTrue('error says declared in both, out: ' + Captured,
             Pos('is declared in both', Captured) >= 0)
end;

procedure TSepCompileTests.TestCollidingGenericRoutines_FromSource_Rejected;
const
  UnitASrc =
    '''
    unit GfsA;
    interface
    function Pick<T>(AVal: T): T;
    implementation
    function Pick<T>(AVal: T): T;
    begin
      Result := AVal
    end;
    end.
    ''';
  UnitBSrc =
    '''
    unit GfsB;
    interface
    function Pick<T>(AVal: T): T;
    implementation
    function Pick<T>(AVal: T): T;
    begin
      Result := AVal
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseFs;
    uses GfsA, GfsB;
    begin
      WriteLn(Pick<Int>(7))
    end.
    ''';
var
  Dir, ProgPas, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/gfscoll';
  ForceDirectories(Dir);
  WriteFile(Dir + '/GfsA.pas', UnitASrc);
  WriteFile(Dir + '/GfsB.pas', UnitBSrc);
  ProgPas := Dir + '/use_fs.pas';
  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', Dir + '/use_fs',
                   '--unit-path', Dir], Captured);
  AssertTrue('compile must FAIL (colliding generic routine Pick), out: '
             + Captured, Rc <> 0);
  AssertTrue('error says declared in both, out: ' + Captured,
             Pos('is declared in both', Captured) >= 0)
end;

procedure TSepCompileTests.TestGenericFuncFromSourceUnits_EveryBuildMode;
const
  BSrc =
    '''
    unit gfb;
    interface
    function Twice<T>(A: T): T;
    function UseOwn: Int;
    implementation
    function Helper(A: Int): Int; begin Result := A end;
    function Twice<T>(A: T): T; begin Result := A + A end;
    function UseOwn: Int; begin Result := Helper(Twice<Int>(4)) end;
    end.
    ''';
  CSrc =
    '''
    unit gfc;
    interface
    uses gfb;
    function FromC: string;
    implementation
    function FromC: string; begin Result := Twice<string>('ab') end;
    end.
    ''';
  ProgSrc =
    '''
    program pgf;
    uses gfb, gfc;
    begin
      WriteLn(Twice<Int>(21), ' ', UseOwn(), ' ', FromC(), ' ',
        Twice<string>('x'))
    end.
    ''';
  Expected = '42 8 abab xx' + #10;
var
  Dir, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc, Leg: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  Dir := FScratch + '/gfsrc';
  ForceDirectories(Dir);
  WriteFile(Dir + '/gfb.pas', BSrc);
  WriteFile(Dir + '/gfc.pas', CSrc);
  ProgPas := Dir + '/pgf.pas';
  ProgBin := Dir + '/pgf';
  WriteFile(ProgPas, ProgSrc);
  { whole-program: every module in one object, so a shared instance must be
    defined once }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--no-incremental', '--unit-path', Dir], Captured);
  AssertEquals('whole-program build (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('whole-program run exit code', 0, Rc);
  AssertEquals('whole-program stdout', Expected, Captured);
  { incremental: cold cache, then warm cache (units loaded from .bif) }
  CacheDir := Dir + '/cache';
  for Leg := 0 to 1 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                     '--unit-cache', CacheDir, '--unit-path', Dir], Captured);
    AssertEquals('incremental build ' + IntToStr(Leg) + ' (out: ' +
      Captured + ')', 0, Rc);
    Rc := RunBinary(ProgBin, Captured);
    AssertEquals('incremental run exit code ' + IntToStr(Leg), 0, Rc);
    AssertEquals('incremental stdout ' + IntToStr(Leg), Expected, Captured);
  end;
end;

procedure TSepCompileTests.TestCollidingGenericRoutines_CachedIface_Rejected;
const
  UnitASrc =
    '''
    unit GfnA;
    interface
    function Pick<T>(AVal: T): T;
    implementation
    function Pick<T>(AVal: T): T;
    begin
      Result := AVal
    end;
    end.
    ''';
  UnitBSrc =
    '''
    unit GfnB;
    interface
    function Pick<T>(AVal: T): T;
    implementation
    function Pick<T>(AVal: T): T;
    begin
      Result := AVal
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseFn;
    uses GfnA, GfnB;
    begin
      WriteLn(Pick<Int>(7))
    end.
    ''';
var
  UnitAPas, UnitBPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  UnitAPas := FScratch + '/GfnA.pas';
  UnitBPas := FScratch + '/GfnB.pas';
  ProgPas  := FScratch + '/use_fn.pas';
  ProgBin  := FScratch + '/use_fn';

  WriteFile(UnitAPas, UnitASrc);
  Rc := RunBlaise(['--source', UnitAPas,
                   '--output', FScratch + '/GfnA.o'], Captured);
  AssertEquals('blaise(GfnA) exit code 0' + #10 + Captured, 0, Rc);
  WriteFile(UnitBPas, UnitBSrc);
  Rc := RunBlaise(['--source', UnitBPas,
                   '--output', FScratch + '/GfnB.o'], Captured);
  AssertEquals('blaise(GfnB) exit code 0' + #10 + Captured, 0, Rc);

  DeleteFile(UnitAPas);
  DeleteFile(UnitBPas);

  WriteFile(ProgPas, ProgSrc);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-path', FScratch], Captured);
  AssertTrue('compile must FAIL (colliding generic routine Pick), out: '
             + Captured, Rc <> 0);
  AssertTrue('error names the colliding routine, out: ' + Captured,
             Pos('Pick', Captured) >= 0);
  AssertTrue('error says declared in both, out: ' + Captured,
             Pos('is declared in both', Captured) >= 0)
end;

procedure TSepCompileTests.TestStaticAsyncReactor_LinksAndRuns;
{$IFDEF LINUX}
const
  ProgSrc =
    '''
    program staticepoll;
    uses async.fibers;
    procedure Work(AArg: Pointer);
    begin
      FiberSleep(1);
      WriteLn('OK')
    end;
    begin
      SpawnFiber(@Work, nil);
      RunScheduler();
      WriteLn('DONE')
    end.
    ''';
var
  ProgPas, ProgBin, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  if not FileExists(BlaisePath()) then begin Ignore('blaise binary missing'); Exit; end;

  ProgPas := FScratch + '/staticepoll.pas';
  ProgBin := FScratch + '/staticepoll';
  WriteFile(ProgPas, ProgSrc);

  { Compile + link --static.  Before BUG-042 Gap 1 this died with an internal
    linker error: undefined reference to epoll_ctl / eventfd. }
  Rc := RunBlaise(['--source', ProgPas, '--backend', 'native', '--static',
                   '--output', ProgBin,
                   '--unit-path', ProjectRoot() + 'compiler/src/main/pascal',
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                  Captured);
  AssertEquals('static compile+link exit code, out: ' + Captured, 0, Rc);
  AssertTrue('static binary exists', FileExists(ProgBin));

  { It must actually run (drives epoll_wait + eventfd through the reactor). }
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('static binary exit code', 0, Rc);
  AssertEquals('static binary stdout', 'OK' + #10 + 'DONE' + #10, Captured);
end;
{$ELSE}
begin
  Ignore('static async reactor is Linux-only');
end;
{$ENDIF}

procedure TSepCompileTests.TestInterfaceArrayConst_AcrossUnits_Native;
{ GH #182 follow-up: PieceU declares a multi-dimensional array const, indexed
  by an enum-subrange type, in its INTERFACE section.  Under the default
  incremental model PieceU compiles to its own .o; the program is a SEPARATE
  .o that reads CTargets — exactly the reporter's array13a shape.  Before the
  fix, native's EmitArrayConstData never emitted .globl for a unit-level array
  const, so the backing data label was local to PieceU.o and the link failed
  with "undefined reference to `__bac_..._CTargets'". }
const
  UnitSrc =
    '''
    unit PieceU;
    interface
    type
      TPieceType = (ptNil, ptWhitePawn, ptBlackPawn, ptRook,
                    ptKnight, ptBishop, ptQueen, ptKing);
      TPieceTypeStrict = ptWhitePawn..ptKing;
    const
      CTargets: array[TPieceTypeStrict, 0..1] of Int64 = (
        (11, 12), (21, 22), (31, 32), (41, 42),
        (51, 52), (61, 62), (71, 72));
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program UsePiece;
    uses PieceU;
    begin
      WriteLn(CTargets[ptWhitePawn, 0], ' ', CTargets[ptRook, 1], ' ',
              CTargets[ptKing, 0])
    end.
    ''';
var
  UnitPas, ProgPas, ProgBin, UnitObj: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  if not FileExists(BlaisePath()) then begin Ignore('blaise binary missing'); Exit; end;

  UnitPas := FScratch + '/PieceU.pas';
  ProgPas := FScratch + '/use_piece_native.pas';
  ProgBin := FScratch + '/use_piece_native';
  UnitObj := FScratch + '/pieceu.o';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);
  DeleteFile(UnitObj);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_piece_native) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_piece_native exists', FileExists(ProgBin));
  AssertTrue('per-unit PieceU.o cached', FileExists(UnitObj));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_piece_native exit code', 0, Rc);
  AssertEquals('use_piece_native stdout', '11 32 71' + #10, Captured)
end;

procedure TSepCompileTests.TestUnitInterfaceGlobals_ItabHalf_Native;
{ A unit-level interface variable is two symbols, <Unit>_X and <Unit>_X_itab.
  arm64 resolved a global's owning unit by looking the exact name up, and
  'X_itab' is no symbol -- so the itab half got a bare, unregistered name and
  stopped with "store to variable 'GHandler_itab'" (an implementation-section
  global, the stdlib test-suite's shape) or "load of variable 'GPub_itab'"
  (an interface-section global read from the program). }
const
  UnitSrc =
    '''
    unit UGlobIntf;
    interface
    type
      IG = interface
        function Greet(N: Int): Int;
      end;
      TG = class(IG)
        function Greet(N: Int): Int;
      end;
    var
      GPub: IG;
    procedure Setup;
    function UsePriv(N: Int): Int;
    implementation
    var
      GPriv: IG;
    function TG.Greet(N: Int): Int;
    begin
      Result := N * 2;
    end;
    procedure Setup;
    begin
      GPriv := TG.Create();
      GPub := GPriv;
    end;
    function UsePriv(N: Int): Int;
    begin
      Result := GPriv.Greet(N);
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseGlobIntf;
    uses UGlobIntf;
    begin
      Setup();
      WriteLn(UsePriv(4), ' ', GPub.Greet(5));
      GPub := nil;
      WriteLn(GPub = nil)
    end.
    ''';
var
  UnitPas, ProgPas, ProgBin: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  if not FileExists(BlaisePath()) then begin Ignore('blaise binary missing'); Exit; end;

  UnitPas := FScratch + '/UGlobIntf.pas';
  ProgPas := FScratch + '/use_globintf_native.pas';
  ProgBin := FScratch + '/use_globintf_native';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_globintf_native) exit code (out: ' + Captured + ')', 0, Rc);

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_globintf_native exit code', 0, Rc);
  AssertEquals('use_globintf_native stdout', '8 10' + #10 + 'True' + #10, Captured)
end;

procedure TSepCompileTests.TestInterfaceJumboSetConst_AcrossUnits_Native;
{ Same label-visibility gap, but for a JUMBO (>64-member enum) set constant
  declared in a unit's interface section — jumbo sets share EmitArrayConstData
  with array consts (a byte-blob bitmap under the same mangled label scheme). }
const
  UnitSrc =
    '''
    unit BigSetU;
    interface
    type
      TBig = (b00,b01,b02,b03,b04,b05,b06,b07,b08,b09,b10,b11,b12,b13,b14,b15,
              b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,
              b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,
              b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,
              b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79);
      TBigSet = set of TBig;
    const
      HIGHS: TBigSet = [b65, b70, b79];
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program UseBigSet;
    uses BigSetU;
    begin
      WriteLn(b65 in HIGHS, b70 in HIGHS, b79 in HIGHS, b00 in HIGHS)
    end.
    ''';
var
  UnitPas, ProgPas, ProgBin, UnitObj: string;
  Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  if not FileExists(BlaisePath()) then begin Ignore('blaise binary missing'); Exit; end;

  UnitPas := FScratch + '/BigSetU.pas';
  ProgPas := FScratch + '/use_bigset_native.pas';
  ProgBin := FScratch + '/use_bigset_native';
  UnitObj := FScratch + '/bigsetu.o';

  WriteFile(UnitPas, UnitSrc);
  WriteFile(ProgPas, ProgSrc);
  DeleteFile(UnitObj);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--backend', 'native',
                   '--unit-path', FScratch], Captured);
  AssertEquals('blaise(use_bigset_native) exit code (out: ' + Captured + ')', 0, Rc);
  AssertTrue('use_bigset_native exists', FileExists(ProgBin));
  AssertTrue('per-unit BigSetU.o cached', FileExists(UnitObj));

  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('use_bigset_native exit code', 0, Rc);
  AssertEquals('use_bigset_native stdout', 'TrueTrueTrueFalse' + #10, Captured)
end;

procedure TSepCompileTests.TestIncrementalRebuild_GenericFuncSigOverTypeParam_Warm;
const
  LibSrc =
    '''
    unit GenSig;
    interface
    type
      TPtrBox<T> = class
        F: ^T;
        N: Int;
      end;
    function Make<T>(): TPtrBox<T>;
    function Same<T>(A: TPtrBox<T>): TPtrBox<T>;
    implementation
    function Make<T>(): TPtrBox<T>;
    begin
      Result := TPtrBox<T>.Create();
      Result.N := 9
    end;
    function Same<T>(A: TPtrBox<T>): TPtrBox<T>;
    begin
      Result := A
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseGenSig;
    uses GenSig;
    begin
      WriteLn(Same<Int>(Make<Int>()).N)
    end.
    ''';
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/GenSig.pas';
  ProgPas  := FScratch + '/use_gensig.pas';
  ProgBin  := FScratch + '/use_gensig';
  CacheDir := FScratch + '/units-gensig';

  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 run exit code', 0, Rc);
  AssertEquals('build1 stdout', '9' + #10, Captured);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout', '9' + #10, Captured)
end;

procedure TSepCompileTests.TestIncrementalRebuild_ClassOperators_Warm;
const
  LibSrc =
    '''
    unit OpVec;
    interface
    type
      TVec = record
        X: Int;
        class operator Add(const A, B: TVec): TVec;
        class operator Multiply(const A: TVec; B: Int): TVec;
        class operator Multiply(A: Int; const B: TVec): TVec;
        class operator Negative(const A: TVec): TVec;
        class operator Equal(const A, B: TVec): Boolean;
        class operator LessThan(const A, B: TVec): Boolean;
      end;
      TBag = class
        N: Int;
        constructor Create(AN: Int);
        class operator Add(const A, B: TBag): TBag;
      end;
    function Vec(AX: Int): TVec;
    implementation
    function Vec(AX: Int): TVec;
    begin
      Result.X := AX
    end;
    class operator TVec.Add(const A, B: TVec): TVec;
    begin
      Result.X := A.X + B.X
    end;
    class operator TVec.Multiply(const A: TVec; B: Int): TVec;
    begin
      Result.X := A.X * B
    end;
    class operator TVec.Multiply(A: Int; const B: TVec): TVec;
    begin
      Result.X := A * B.X
    end;
    class operator TVec.Negative(const A: TVec): TVec;
    begin
      Result.X := -A.X
    end;
    class operator TVec.Equal(const A, B: TVec): Boolean;
    begin
      Result := A.X = B.X
    end;
    class operator TVec.LessThan(const A, B: TVec): Boolean;
    begin
      Result := A.X < B.X
    end;
    constructor TBag.Create(AN: Int);
    begin
      N := AN
    end;
    class operator TBag.Add(const A, B: TBag): TBag;
    begin
      Result := TBag.Create(A.N + B.N)
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UseOpVec;
    uses OpVec;
    var
      A, B: TVec;
    begin
      A := Vec(2);
      B := Vec(5);
      WriteLn((A + B * 3).X, ' ', (2 * A).X, ' ', (-A).X);
      WriteLn(A = Vec(2), ' ', A < B, ' ', B < A);
      WriteLn((TBag.Create(3) + TBag.Create(4)).N)
    end.
    ''';
  Expected = '17 4 -2' + #10 + 'True True False' + #10 + '7' + #10;
var
  LibPas, ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  LibPas   := FScratch + '/OpVec.pas';
  ProgPas  := FScratch + '/use_opvec.pas';
  ProgBin  := FScratch + '/use_opvec';
  CacheDir := FScratch + '/units-opvec';

  WriteFile(LibPas, LibSrc);
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 run exit code', 0, Rc);
  AssertEquals('build1 stdout', Expected, Captured);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout', Expected, Captured)
end;

const
  ImplChainBaseSrc =
    '''
    unit IcBase;
    interface
    type
      TBaseBackend = class
        FName: string;
        constructor Create(const AName: string);
        function Describe(): string; virtual;
      end;
    implementation
    constructor TBaseBackend.Create(const AName: string);
    begin
      FName := AName
    end;
    function TBaseBackend.Describe(): string;
    begin
      Result := 'base ' + FName
    end;
    end.
    ''';
  ImplChainArmSrc =
    '''
    unit IcArm;
    interface
    uses IcBase;
    type
      TArmBackend = class(TBaseBackend)
        FExtra: string;
        function Describe(): string; override;
      end;
    implementation
    function TArmBackend.Describe(): string;
    begin
      Result := 'arm ' + FName
    end;
    end.
    ''';
  { the leaf with only its method BODY changed }
  ImplChainArm2Src =
    '''
    unit IcArm;
    interface
    uses IcBase;
    type
      TArmBackend = class(TBaseBackend)
        FExtra: string;
        function Describe(): string; override;
      end;
    implementation
    function TArmBackend.Describe(): string;
    begin
      Result := 'ARM2 ' + FName
    end;
    end.
    ''';
  ImplChainTkSrc =
    '''
    unit IcTk;
    interface
    uses IcBase;
    function MakeBackend(): TBaseBackend;
    implementation
    uses IcArm;
    function MakeBackend(): TBaseBackend;
    begin
      Result := TArmBackend.Create('x')
    end;
    end.
    ''';
  ImplChainDrvSrc =
    '''
    unit IcDrv;
    interface
    function Run(): string;
    implementation
    uses IcBase, IcTk;
    function Run(): string;
    begin
      Result := MakeBackend().Describe()
    end;
    end.
    ''';
  ImplChainProgSrc =
    '''
    program UseImplChain;
    uses IcDrv;
    begin
      WriteLn(Run())
    end.
    ''';

procedure TSepCompileTests.TestIncrementalRebuild_StaleImplOnlyDep_Warm;
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  ProgPas  := FScratch + '/use_implchain.pas';
  ProgBin  := FScratch + '/use_implchain';
  CacheDir := FScratch + '/units-implchain';
  WriteFile(FScratch + '/IcBase.pas', ImplChainBaseSrc);
  WriteFile(FScratch + '/IcArm.pas', ImplChainArmSrc);
  WriteFile(FScratch + '/IcTk.pas', ImplChainTkSrc);
  WriteFile(FScratch + '/IcDrv.pas', ImplChainDrvSrc);
  WriteFile(ProgPas, ImplChainProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 stdout', 'arm x' + #10, Captured);

  { edit only the leaf's BODY }
  WriteFile(FScratch + '/IcArm.pas', ImplChainArm2Src);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout (edited body)', 'ARM2 x' + #10, Captured)
end;

procedure TSepCompileTests.TestIncrementalRebuild_MissingImplOnlyDepObject_Warm;
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then
  begin
    Fail('toolchain missing — compiler or RTL not found');
    Exit
  end;
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;

  ProgPas  := FScratch + '/use_implchain2.pas';
  ProgBin  := FScratch + '/use_implchain2';
  CacheDir := FScratch + '/units-implchain2';
  WriteFile(FScratch + '/IcBase.pas', ImplChainBaseSrc);
  WriteFile(FScratch + '/IcArm.pas', ImplChainArmSrc);
  WriteFile(FScratch + '/IcTk.pas', ImplChainTkSrc);
  WriteFile(FScratch + '/IcDrv.pas', ImplChainDrvSrc);
  WriteFile(ProgPas, ImplChainProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);

  AssertTrue('leaf object existed', FileExists(CacheDir + '/icarm.o'));
  DeleteFile(CacheDir + '/icarm.o');
  AssertFalse('leaf object deleted', FileExists(CacheDir + '/icarm.o'));
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir,
                   '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 run exit code', 0, Rc);
  AssertEquals('build2 stdout', 'arm x' + #10, Captured)
end;

const
  VisTypesUnitSrc =
    '''
    unit VisTypes;
    interface
    type
      TUnitRec = record
        One: Int;
      end;
    implementation
    end.
    ''';
  VisBaseUnitSrc =
    '''
    unit VisBase;
    interface
    uses VisTypes;
    var
      Ur: TUnitRec;
    implementation
    initialization
      Ur.One := 1;
    end.
    ''';

procedure TSepCompileTests.TestUsesVisibility_TransitiveType_ColdAndWarm;
const
  BadSrc =
    '''
    program VisBad;
    uses VisBase;
    var
      Pr: TUnitRec;
    begin
      Pr.One := 2;
      WriteLn(Pr.One)
    end.
    ''';
  GoodSrc =
    '''
    program VisGood;
    uses VisBase, VisTypes;
    var
      Pr: TUnitRec;
    begin
      Pr.One := 2;
      WriteLn(Pr.One + Ur.One)
    end.
    ''';
var
  BadPas, GoodPas, Bin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/VisTypes.pas', VisTypesUnitSrc);
  WriteFile(FScratch + '/VisBase.pas', VisBaseUnitSrc);
  BadPas   := FScratch + '/visbad.pas';
  GoodPas  := FScratch + '/visgood.pas';
  Bin      := FScratch + '/visprog';
  CacheDir := FScratch + '/units-vis';
  WriteFile(BadPas, BadSrc);
  WriteFile(GoodPas, GoodSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', BadPas, '--output', Bin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
  AssertTrue('cold: rejected (out: ' + Captured + ')', Rc <> 0);
  AssertTrue('cold: names the missing unit (out: ' + Captured + ')',
    Pos('declared in unit ''VisTypes''', Captured) >= 0);

  Rc := RunBlaise(['--source', GoodPas, '--output', Bin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
  AssertEquals('good build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(Bin, Captured);
  AssertEquals('good run stdout', '3' + #10, Captured);

  { Units now cached: the bad program must still be rejected. }
  Rc := RunBlaise(['--source', BadPas, '--output', Bin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
  AssertTrue('warm: rejected (out: ' + Captured + ')', Rc <> 0);
  AssertTrue('warm: names the missing unit (out: ' + Captured + ')',
    Pos('declared in unit ''VisTypes''', Captured) >= 0)
end;

procedure TSepCompileTests.TestGenericBody_NotCapturedByConsumer_ColdAndWarm;
const
  HelpSrc =
    '''
    unit CapHelp;
    interface
    const
      Hello = 'unit-const';
    function Greet(): string;
    implementation
    function Greet(): string;
    begin
      Result := 'unit-func'
    end;
    end.
    ''';
  BoxSrc =
    '''
    unit CapBox;
    interface
    uses CapHelp;
    type
      TCapBox<T> = class
        function Get(): string;
      end;
    function CapGet<T>(const A: T): string;
    implementation
    function TCapBox<T>.Get(): string;
    begin
      Result := Hello + ' ' + Greet()
    end;
    function CapGet<T>(const A: T): string;
    begin
      Result := Greet() + ' ' + Hello
    end;
    end.
    ''';
  ProgSrc =
    '''
    program CapProg;
    uses CapBox;
    const
      Hello = 'PROG-CONST';
    function Greet(): string;
    begin
      Result := 'PROG-FUNC'
    end;
    procedure Run();
    var
      B: TCapBox<Int>;
    begin
      B := TCapBox<Int>.Create();
      WriteLn(B.Get());
      WriteLn(CapGet<Int>(1));
      WriteLn(Hello, ' ', Greet())
    end;
    begin
      Run()
    end.
    ''';
  Expected = 'unit-const unit-func' + #10 + 'unit-func unit-const' + #10 +
             'PROG-CONST PROG-FUNC' + #10;
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/CapHelp.pas', HelpSrc);
  WriteFile(FScratch + '/CapBox.pas', BoxSrc);
  ProgPas  := FScratch + '/capprog.pas';
  ProgBin  := FScratch + '/capprog';
  CacheDir := FScratch + '/units-cap';
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 stdout', Expected, Captured);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 stdout', Expected, Captured)
end;

procedure TSepCompileTests.TestGenericBody_ImplUsesOfDeclaringUnit_Warm;
const
  LeafSrc =
    '''
    unit IuLeaf;
    interface
    const
      LeafBase = 40;
    function LeafAdd(N: Int): Int;
    implementation
    function LeafAdd(N: Int): Int;
    begin
      Result := N + LeafBase
    end;
    end.
    ''';
  GenSrc =
    '''
    unit IuGen;
    interface
    type
      TIuBox<T> = class
        FValue: T;
        function Total(): Int;
      end;
    implementation
    uses IuLeaf;
    function TIuBox<T>.Total(): Int;
    begin
      Result := LeafAdd(SizeOf(T)) + LeafBase
    end;
    end.
    ''';
  ProgSrc =
    '''
    program IuProg;
    uses IuGen;
    var
      B: TIuBox<Int64>;
    begin
      B := TIuBox<Int64>.Create();
      WriteLn(B.Total())
    end.
    ''';
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/IuLeaf.pas', LeafSrc);
  WriteFile(FScratch + '/IuGen.pas', GenSrc);
  ProgPas  := FScratch + '/iuprog.pas';
  ProgBin  := FScratch + '/iuprog';
  CacheDir := FScratch + '/units-iu';
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 stdout', '88' + #10, Captured);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 stdout', '88' + #10, Captured)
end;

procedure TSepCompileTests.TestGenericBody_ClosureUsesDeclaringUnit_ColdAndWarm;
const
  LeafSrc =
    '''
    unit GcwLeaf;
    interface
    const
      LeafBase = 40;
    type
      TGcwNote = class
        Size: Int;
      end;
    implementation
    end.
    ''';
  GenSrc =
    '''
    unit GcwGen;
    interface
    type
      TGcwProc = reference to procedure;
      TGcwTask<T> = class
        function Step(): TGcwProc;
      end;
    implementation
    uses SysUtils, GcwLeaf;
    function TGcwTask<T>.Step(): TGcwProc;
    begin
      Result := procedure()
        var
          Note: TGcwNote;
        begin
          Note := TGcwNote.Create();
          Note.Size := LeafBase + SizeOf(T);
          try
            raise Exception.Create('boom');
          except
            on E: Exception do
              WriteLn(E.Message, ' ', Note.Size);
          end
        end
    end;
    end.
    ''';
  MidSrc =
    '''
    unit GcwMid;
    interface
    procedure RunTask();
    implementation
    uses GcwGen;
    procedure RunTask();
    var
      T: TGcwTask<Int64>;
      Q: TGcwProc;
    begin
      T := TGcwTask<Int64>.Create();
      Q := T.Step();
      Q()
    end;
    end.
    ''';
  ProgSrc =
    '''
    program GcwProg;
    uses GcwMid;
    begin
      RunTask()
    end.
    ''';
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/GcwLeaf.pas', LeafSrc);
  WriteFile(FScratch + '/GcwGen.pas', GenSrc);
  WriteFile(FScratch + '/GcwMid.pas', MidSrc);
  ProgPas  := FScratch + '/gcwprog.pas';
  ProgBin  := FScratch + '/gcwprog';
  CacheDir := FScratch + '/units-gcw';
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);

  { GcwGen uses SysUtils: name the stdlib, as a host without a configured
    unit path (the FreeBSD cross-check) does not find it otherwise }
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('cold build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('cold stdout', 'boom 48' + #10, Captured);

  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'], Captured);
  AssertEquals('warm build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('warm stdout', 'boom 48' + #10, Captured)
end;

procedure TSepCompileTests.TestGenericBody_TypeArgShadowsDeclaringUnitName;
const
  HelpSrc =
    '''
    unit TaHelp;
    interface
    type
      TRec = record
        X: Int;
      end;
    implementation
    end.
    ''';
  BoxSrc =
    '''
    unit TaBox;
    interface
    uses TaHelp;
    type
      TTaBox<T> = class
        FValue: T;
        function Size(): Int;
      end;
    function TaSize<T>(const A: T): Int;
    implementation
    function TTaBox<T>.Size(): Int;
    var
      Tmp: T;
    begin
      Tmp := FValue;
      Result := SizeOf(Tmp)
    end;
    function TaSize<T>(const A: T): Int;
    var
      Tmp: T;
    begin
      Tmp := A;
      Result := SizeOf(Tmp)
    end;
    end.
    ''';
  ProgSrc =
    '''
    program TaProg;
    uses TaBox;
    type
      TRec = record
        A, B, C: Int64;
      end;
    var
      Bx: TTaBox<TRec>;
      R: TRec;
    begin
      Bx := TTaBox<TRec>.Create();
      Bx.FValue.C := 9;
      R.C := 4;
      WriteLn(Bx.Size(), ' ', TaSize<TRec>(R), ' ', Bx.FValue.C)
    end.
    ''';
var
  ProgPas, ProgBin, CacheDir, Captured: string;
  Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/TaHelp.pas', HelpSrc);
  WriteFile(FScratch + '/TaBox.pas', BoxSrc);
  ProgPas  := FScratch + '/taprog.pas';
  ProgBin  := FScratch + '/taprog';
  CacheDir := FScratch + '/units-ta';
  WriteFile(ProgPas, ProgSrc);
  ForceDirectories(CacheDir);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
  AssertEquals('build1 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build1 stdout', '24 24 9' + #10, Captured);
  Rc := RunBlaise(['--source', ProgPas, '--output', ProgBin,
                   '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
  AssertEquals('build2 exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('build2 stdout', '24 24 9' + #10, Captured)
end;

procedure TSepCompileTests.TestWholeProgram_GenericInstanceSharedByUnits;
const
  UnitASrc =
    '''
    unit WpA;
    interface
    uses Generics.Collections;
    procedure AddA(L: TList<string>);
    implementation
    procedure AddA(L: TList<string>);
    begin
      L.Add('a');
    end;
    end.
    ''';
  UnitBSrc =
    '''
    unit WpB;
    interface
    uses Generics.Collections;
    function MakeB(): TList<string>;
    implementation
    function MakeB(): TList<string>;
    begin
      Result := TList<string>.Create();
      Result.Add('b');
    end;
    end.
    ''';
  ProgSrc =
    '''
    program WpProg;
    uses Generics.Collections, WpA, WpB;
    var
      L: TList<string>;
    begin
      L := MakeB();
      AddA(L);
      WriteLn(L.Count, ' ', L[0], L[1]);
    end.
    ''';
var
  Dir, ProgBin, Captured: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Dir := FScratch + '/wholeprog_generic';
  ForceDirectories(Dir);
  WriteFile(Dir + '/wpa.pas', UnitASrc);
  WriteFile(Dir + '/wpb.pas', UnitBSrc);
  WriteFile(Dir + '/wpprog.pas', ProgSrc);
  ProgBin := Dir + '/wpprog';
  Rc := RunBlaise(['--source', Dir + '/wpprog.pas', '--output', ProgBin,
                   '--no-incremental', '--unit-path', Dir,
                   '--unit-path', ProjectRoot() + 'stdlib/src/main/pascal'],
                  Captured);
  AssertEquals('build exit code (out: ' + Captured + ')', 0, Rc);
  Rc := RunBinary(ProgBin, Captured);
  AssertEquals('stdout', '2 ba' + #10, Captured);
end;

procedure TSepCompileTests.TestIncrementalRebuild_DependencyInOtherCache_Rebuilt;
const
  ShapeV1 =
    '''
    unit OcShape;
    interface
    type
      TShaped = record
        G: Int;
        X: Float32;
      end;
      TShapedArray = array of TShaped;
    implementation
    end.
    ''';
  ShapeV2 =
    '''
    unit OcShape;
    interface
    type
      TShaped = record
        G: Int;
        X: Float32;
        Extra1, Extra2: Int;
      end;
      TShapedArray = array of TShaped;
    implementation
    end.
    ''';
  MidSrc =
    '''
    unit OcMid;
    interface
    uses OcShape;
    function Shape(N: Int): TShapedArray;
    implementation
    function Shape(N: Int): TShapedArray;
    var
      I: Int;
    begin
      SetLength(Result, N);
      for I := 0 to N - 1 do
        Result[I].G := I;
    end;
    end.
    ''';
  LibProgSrc =
    '''
    program OcLib;
    uses OcShape, OcMid;
    begin
    end.
    ''';
  ParaSrc =
    '''
    unit OcPara;
    interface
    uses OcShape;
    type
      TPara = class
        Items: array of TShaped;
        procedure Fill(N: Int);
      end;
    implementation
    procedure TPara.Fill(N: Int);
    var
      I: Int;
    begin
      SetLength(Items, N);
      for I := 0 to N - 1 do
        Items[I].G := I;
    end;
    end.
    ''';
  ChainSrc =
    '''
    unit OcChain;
    interface
    uses OcMid;
    function Third(): Int;
    implementation
    function Third(): Int;
    begin
      Result := Shape(10)[3].G;
    end;
    end.
    ''';
  AppSrc =
    '''
    program OcApp;
    uses OcShape, OcPara, OcChain;
    var
      P: TPara;
      S: TShaped;
    begin
      P := TPara.Create();
      P.Fill(10);
      WriteLn(SizeOf(S), ' ', P.Items[3].G, ' ', Third());
      P.Free();
    end.
    ''';
var
  Dir, LibDir, AppDir, Captured: string;
  Rc: Int;

  procedure Build(const AWhat: string);
  begin
    Rc := RunBlaise(['--source', LibDir + '/oclib.pas', '--output',
                     LibDir + '/oclib', '--unit-cache', LibDir + '/units',
                     '--unit-path', LibDir], Captured);
    AssertEquals(AWhat + ': library exit code (out: ' + Captured + ')', 0, Rc);
    { the application sees the library only through its cache }
    Rc := RunBlaise(['--source', AppDir + '/ocapp.pas', '--output',
                     AppDir + '/ocapp', '--unit-cache', AppDir + '/units',
                     '--unit-path', AppDir, '--unit-path', LibDir + '/units'],
                    Captured);
    AssertEquals(AWhat + ': application exit code (out: ' + Captured + ')',
                 0, Rc);
    Rc := RunBinary(AppDir + '/ocapp', Captured);
  end;

begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Dir := FScratch + '/othercache_rebuild';
  LibDir := Dir + '/lib';
  AppDir := Dir + '/app';
  ForceDirectories(LibDir);
  ForceDirectories(AppDir);
  WriteFile(LibDir + '/ocshape.pas', ShapeV1);
  WriteFile(LibDir + '/ocmid.pas', MidSrc);
  WriteFile(LibDir + '/oclib.pas', LibProgSrc);
  WriteFile(AppDir + '/ocpara.pas', ParaSrc);
  WriteFile(AppDir + '/occhain.pas', ChainSrc);
  WriteFile(AppDir + '/ocapp.pas', AppSrc);
  Build('build1');
  AssertEquals('build1 stdout', '16 3 3' + #10, Captured);
  WriteFile(LibDir + '/ocshape.pas', ShapeV2);
  Build('build2');
  AssertEquals('build2 stdout', '32 3 3' + #10, Captured);
end;

procedure TSepCompileTests.TestUInt64Literal_StaysUnsigned_ColdAndWarm;
const
  UnitSrc =
    '''
    unit UlUnit;
    interface
    type
      TUl<T> = class
        procedure Show();
      end;
    procedure Def(U: UInt64 = 18446744073709551615; F: Float64 = 9223372036854775808; I: Int64 = -5);
    implementation
    procedure TUl<T>.Show();
    begin
      WriteLn(18446744073709551614)
    end;
    procedure Def(U: UInt64; F: Float64; I: Int64);
    begin
      WriteLn(U, ' ', F > 0, ' ', I)
    end;
    end.
    ''';
  ProgSrc =
    '''
    program UlProg;
    uses UlUnit;
    begin
      Def();
      TUl<Int32>.Create().Show()
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/UlUnit.pas', UnitSrc);
  ProgPas := FScratch + '/ulprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/ulprog';
  CacheDir := FScratch + '/units-ul';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '18446744073709551615 True -5' + #10 + '18446744073709551614' + #10,
      Captured);
  end
end;

procedure TSepCompileTests.TestSetConstants_ColdAndWarm;
const
  UnitSrc =
    '''
    unit ScUnit;
    interface
    type
      TE = (eA, eB, eC);
      TB = set of Byte;
      TC = class
      public const
        S = [eA, eC];
        J: TB = [3, 100];
      end;
      TG<T> = class
      public const
        S = [eB];
        procedure Show();
      end;
    const
      U = [eA] + TC.S;
      V: TB = TC.J + [200];
    implementation
    procedure TG<T>.Show();
    begin
      WriteLn(Ord(eA in S), Ord(eB in S))
    end;
    end.
    ''';
  ProgSrc =
    '''
    program ScProg;
    uses ScUnit;
    const
      W: TB = V + TC.J - [3];
    begin
      WriteLn(Ord(eA in TC.S), Ord(eB in TC.S), Ord(eC in U));
      WriteLn(Ord(100 in TC.J), Ord(200 in V), Ord(3 in W), Ord(200 in W));
      TG<Int32>.Create().Show()
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/ScUnit.pas', UnitSrc);
  ProgPas := FScratch + '/scprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/scprog';
  CacheDir := FScratch + '/units-sc';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '101' + #10 + '1101' + #10 + '01' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestGenericBodyConstants_ColdAndWarm;
const
  UnitSrc =
    '''
    unit GcUnit;
    interface
    type
      TE = (eA, eB, eC);
      TB = set of Byte;
      TP = record X: Int; Y: string; L: array[0..1] of Byte; end;
      TG<T> = class
        procedure P();
        procedure Q();
      end;
      TGR<T> = record
        V: T;
        procedure P();
      end;
    function F<T>(X: T): Int;
    implementation
    procedure TG<T>.P();
    const K = 7; S = 'hi'; R = 2.5; Z = SizeOf(T); KK = K * 3 + 1; U = 18446744073709551615; SS = S + '!';
    A: array[0..2] of Int = (4, 5, K * 2);
    B: array[TE] of string = ('x', S, '');
    M: array[0..1, 0..1] of Byte = ((1, 2), (3, 300));
    PT: TP = (X: K + 1; Y: 'y'; L: (3, 4));
    E = [eA, eC]; J: TB = [3, 100]; C = J + [7..9];
    begin WriteLn(K, S, R, ' ', Z, ' ', KK, ' ', U, SS);
    WriteLn(A[2], B[eB], M[1, 0], M[1, 1], Ord(eC in E), Ord(100 in J), Ord(8 in C),
      PT.X, PT.Y, PT.L[1]) end;
    procedure TG<T>.Q();
    var N: Int;
      function Fwd(I: Int): Int; forward;
      procedure Inner(D: Int);
      const L: array[0..1] of Int = (40, 50);
      begin N := N + L[D]; if D > 0 then N := N + Fwd(D) end;
      function Fwd(I: Int): Int;
      begin Result := SizeOf(T) + I end;
    begin N := 1; Inner(1); WriteLn(N) end;
    procedure TGR<T>.P();
    const L: array[0..1] of Int = (40, 50);
    begin WriteLn(L[1]) end;
    function F<T>(X: T): Int;
    const K = 9; L: array[0..1] of Int = (40, 50);
    begin Result := K + L[1] end;
    end.
    ''';
  ProgSrc =
    '''
    program GcProg;
    uses GcUnit;
    type
      TR = record
        N: Int;
        procedure Show();
      end;
    procedure TR.Show();
    const
      A: array[0..2] of string = ('a', 'b', 'c');
    begin
      WriteLn(A[N])
    end;
    var
      G: TGR<Int32>;
      R: TR;
    begin
      TG<Int32>.Create().P();
      TG<Byte>.Create().P();
      TG<Byte>.Create().Q();
      G.P();
      R.N := 2;
      R.Show();
      WriteLn(F<Int32>(1))
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/GcUnit.pas', UnitSrc);
  ProgPas := FScratch + '/gcprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/gcprog';
  CacheDir := FScratch + '/units-gc';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '7hi2.5 4 22 18446744073709551615hi!' + #10 + '14hi3441118y4' + #10 +
      '7hi2.5 1 22 18446744073709551615hi!' + #10 + '14hi3441118y4' + #10 +
      '53' + #10 + '50' + #10 + 'c' + #10 + '59' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestGenericBody_KeepsUnitQualifier;
const
  OneSrc =
    '''
    unit QOne;
    interface
    type
      TB = set of Byte;
      TS = set of 0..7;
    const
      N = 1;
      F = 1.5;
      ST = 's1';
      BS: TB = [1, 100];
      SS: TS = [1];
      AR: array[0..1] of Int = (1, 5);
    var
      V: Int = 1;
    implementation
    end.
    ''';
  UnitSrc =
    '''
    unit QTwo;
    interface
    type
      TB = set of Byte;
      TS = set of 0..7;
    const
      N = 2;
      F = 2.5;
      ST = 's2';
      BS: TB = [2, 100];
      SS: TS = [2];
      AR: array[0..1] of Int = (2, 5);
    var
      V: Int = 2;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program QProg;
    uses QOne, QTwo;
    type
      TG<T> = class
      public
        const M = QOne.N + 40;
        procedure P();
      end;
    procedure TG<T>.P();
    const
      L = QOne.N * 7;
      A: array[0..1] of Int = (QOne.N, QTwo.N);
    begin
      QOne.V := 9;
      WriteLn(L, A[0], A[1], QOne.ST, QOne.F, QOne.V, QTwo.V, QOne.AR[0]);
      case QOne.V - 8 of
        QOne.N: WriteLn('one');
        QTwo.N: WriteLn('two');
      end
    end;
    begin
      TG<Byte>.Create().P();
      WriteLn(TG<Byte>.M)
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/QOne.pas', OneSrc);
  WriteFile(FScratch + '/QTwo.pas', UnitSrc);
  ProgPas := FScratch + '/qprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/qprog';
  CacheDir := FScratch + '/units-qprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '712s11.5921' + #10 + 'one' + #10 + '41' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestSameNamedConstants_LastUnitWins_ColdAndWarm;
const
  OneSrc =
    '''
    unit QOne;
    interface
    type
      TB = set of Byte;
      TS = set of 0..7;
    const
      N = 1;
      F = 1.5;
      ST = 's1';
      BS: TB = [1, 100];
      SS: TS = [1];
      AR: array[0..1] of Int = (1, 5);
    var
      V: Int = 1;
    implementation
    end.
    ''';
  UnitSrc =
    '''
    unit QTwo;
    interface
    type
      TB = set of Byte;
      TS = set of 0..7;
    const
      N = 2;
      F = 2.5;
      ST = 's2';
      BS: TB = [2, 100];
      SS: TS = [2];
      AR: array[0..1] of Int = (2, 5);
    var
      V: Int = 2;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program QProg;
    uses QOne, QTwo;
    begin
      WriteLn(1 in SS, 2 in SS, 1 in BS, 2 in BS, AR[0], N);
      WriteLn(1 in QOne.SS, 1 in QOne.BS, 2 in QOne.BS, QOne.AR[0], QOne.N);
      WriteLn(2 in QTwo.SS, 2 in QTwo.BS, 1 in QTwo.BS, QTwo.AR[0], QTwo.N)
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/QOne.pas', OneSrc);
  WriteFile(FScratch + '/QTwo.pas', UnitSrc);
  ProgPas := FScratch + '/qprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/qprog';
  CacheDir := FScratch + '/units-qprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      'FalseTrueFalseTrue22' + #10 + 'TrueTrueFalse11' + #10 +
      'TrueTrueFalse22' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestClosureInGeneric_InstantiatedInUnitAndProgram;
const
  GenSrc =
    '''
    unit CuUnit;
    interface
    type
      TG<T> = class
        function F(): Int;
      end;
    implementation
    function TG<T>.F(): Int;
    var
      P: reference to function(): Int;
      K: Int;
    begin
      K := SizeOf(T);
      P := function(): Int begin Result := K end;
      Result := P()
    end;
    end.
    ''';
  UnitSrc =
    '''
    unit CvUnit;
    interface
    uses CuUnit;
    function Two(): Int;
    implementation
    function Two(): Int;
    begin
      Result := TG<Int64>.Create().F()
    end;
    end.
    ''';
  ProgSrc =
    '''
    program CuProg;
    uses CuUnit, CvUnit;
    begin
      WriteLn(TG<Int64>.Create().F(), Two())
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/CuUnit.pas', GenSrc);
  WriteFile(FScratch + '/CvUnit.pas', UnitSrc);
  ProgPas := FScratch + '/cuprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/cuprog';
  CacheDir := FScratch + '/units-cuprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '88' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestQualifiedConstant_TypeOfItsUnit;
const
  OneSrc = 'unit QOne; interface const N: UInt64 = 18446744073709551615; ' +
    'implementation end.';
  UnitSrc =
    '''
    unit QTwo;
    interface
    const N: Int8 = 3;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program QProg;
    uses QOne, QTwo;
    const
      Q = QOne.N div 2;
      R = QTwo.N - 5;
    begin
      WriteLn(Q, ' ', R, ' ', QOne.N div 2 > 0)
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/QOne.pas', OneSrc);
  WriteFile(FScratch + '/QTwo.pas', UnitSrc);
  ProgPas := FScratch + '/qprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/qprog';
  CacheDir := FScratch + '/units-qprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '9223372036854775807 -2 True' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestGenericBodyTypes_ColdAndWarm;
const
  UnitSrc =
    '''
    unit GtUnit;
    interface
    type
      TG<T> = class
        procedure P();
      end;
    procedure F<T>(V: T);
    implementation
    procedure TG<T>.P();
    type
      TE = (eA, eB = 4, eC);
      TS = set of TE;
      TSub = eB..eC;
      TNum = 1..5;
      TInt = Int64;
      PInt = ^TInt;
      TR = packed record A: Byte; V: T; N: Int64; E: TE; end;
      TArr = array[0..2] of TR;
      TFn = reference to function(X: Int): Int;
      IOne = interface;
      ITwo = interface function One(): IOne; end;
      IOne = interface function Two(): ITwo; end;
    const
      K: TS = [eA, eC];
    var
      S: TS; L: TSub; N: TNum; I: TInt; Q: PInt; A: TArr; G: TFn; O: IOne;
    begin
      S := K - [eA]; L := eB; N := 5; I := 7; Q := @I; A[1].N := 9; A[1].E := eC; O := nil;
      G := function(X: Int): Int begin Result := X * 2 end;
      WriteLn(Ord(eC in S), Ord(eA in S), Ord(L), N, Q^, A[1].N, Ord(A[1].E),
        ' ', SizeOf(TR), ' ', G(6), Ord(O = nil))
    end;
    procedure F<T>(V: T);
    type TL = record A: T; B: string; end;
      procedure Inner();
      type TE = (x0, x1);
      begin WriteLn(Ord(High(TE))) end;
    var X: TL;
    begin X.A := V; X.B := 'b'; WriteLn(X.A, X.B); Inner() end;
    end.
    ''';
  ProgSrc =
    '''
    program GtProg;
    uses GtUnit;
    begin
      TG<Int32>.Create().P();
      TG<Byte>.Create().P();
      F<string>('a')
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/GtUnit.pas', UnitSrc);
  ProgPas := FScratch + '/gtprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/gtprog';
  CacheDir := FScratch + '/units-gtprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '1045795 17 121' + #10 + '1045795 14 121' + #10 + 'ab' + #10 + '1' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestNestedPackedRecord_ColdAndWarm;
const
  UnitSrc =
    '''
    unit NpUnit;
    interface
    type
      TC = class
      public
        type
          TIn = packed record A: Byte; B: Int32; end;
        var
          Q: TIn;
          Z: Byte;
      end;
    function Gap(C: TC): Int;
    implementation
    function Gap(C: TC): Int;
    begin
      Result := Int(Int64(@C.Z) - Int64(@C.Q))
    end;
    end.
    ''';
  ProgSrc =
    '''
    program NpProg;
    uses NpUnit;
    var
      C: TC;
      L: TC.TIn;
    begin
      C := TC.Create();
      WriteLn(SizeOf(L), Gap(C), Int64(@C.Z) - Int64(@C.Q), Int64(@C.Q.B) - Int64(@C.Q.A))
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/NpUnit.pas', UnitSrc);
  ProgPas := FScratch + '/npprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/npprog';
  CacheDir := FScratch + '/units-npprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '5551' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestUnitQualifiedArrayBounds;
const
  UnitSrc =
    '''
    unit Ab.Unit1;
    interface
    const
      N = 3;
      M = 2;
    type
      TE = (x, y);
      TS = 1..4;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program AbProg;
    uses Ab.Unit1;
    type
      TC = class
      public
        const M = 7;
        var A: array[0..Ab.Unit1.N] of Byte;
      end;
    const
      C: array[Ab.Unit1.TE] of Int = (4, 5);
      D: array[Ab.Unit1.TE, 0..Ab.Unit1.M] of Int = ((1, 2, 3), (4, 5, 6));
    var
      E: array[0..Ab.Unit1.N - 1, Ab.Unit1.TS] of Byte;
      F: array[Ab.Unit1.TE] of Int;
      G: array[Ab.Unit1.x..Ab.Unit1.y] of Int;
      H: array[Ab.Unit1.M..Ab.Unit1.N * 2] of Int;
    procedure P(Ab: TC);
    var
      L: array[0..Ab.M] of Byte;
    begin
      WriteLn(Length(L))
    end;
    begin
      WriteLn(SizeOf(TC.Create().A), C[Ab.Unit1.y], D[Ab.Unit1.y, 2]);
      WriteLn(SizeOf(E), Length(F), Length(G), Length(H));
      P(nil)
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/Ab.Unit1.pas', UnitSrc);
  ProgPas := FScratch + '/abprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/abprog';
  CacheDir := FScratch + '/units-abprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '456' + #10 + '12225' + #10 + '8' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestNestedTypesOfSiblings_ColdAndWarm;
const
  UnitSrc =
    '''
    unit NeUnit;
    interface
    const
      Last = 3;
    type
      TOwner = class
      type
        TIdx = 2..3;
        TItem = record
          A: Int;
          B: array[0..Last] of Byte;
        end;
        TPair = array[0..1] of TItem;
        TByIdx = array[TIdx] of TItem;
        TMany = array of TItem;
        TDeep = array[0..Last] of array of TItem;
      public
        FPair: TPair;
        static function Third(const A: TByIdx): Int;
      end;
      THold = record
      type
        TBytes = array[0..Last] of Byte;
      public
        F: TBytes;
      end;
    implementation
    function TOwner.Third(const A: TByIdx): Int;
    begin
      Result := A[3].A
    end;
    end.
    ''';
  ProgSrc =
    '''
    program neprog;
    uses
      NeUnit;
    var
      I: TOwner.TByIdx;
      P: TOwner.TPair;
      M: TOwner.TMany;
      D: TOwner.TDeep;
      H: THold;
    begin
      SetLength(M, 2);
      M[1].A := 7;
      I[3].A := 5;
      I[2].B[3] := 9;
      D[3] := M;
      WriteLn(SizeOf(I), ' ', SizeOf(P), ' ', SizeOf(H), ' ', D[3][1].A);
      WriteLn(TOwner.Third(I), ' ', I[2].B[3])
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/NeUnit.pas', UnitSrc);
  ProgPas := FScratch + '/neprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/neprog';
  CacheDir := FScratch + '/units-neprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '32 32 4 7' + #10 +
      '5 9' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestSubrangeNamedBounds_ColdAndWarm;
const
  UnitSrc =
    '''
    unit SbUnit;
    interface
    const
      First = -2;
      Last = 6;
    type
      TKind = (kA, kB, kC, kD);
      TNum = 3..Last + 1;
      TBoth = First..Last * 100;
      TOwner = class
      type
        TIdx = 2..Last;
        TKinds = kB..kC;
        TBytes = array[TIdx] of Byte;
      public
        static function Sum(A: TIdx; B: TKinds): Int;
      end;
    const
      Start = kB;
    type
      TTail = Start..kD;
      TNums = set of TNum;
    implementation
    function TOwner.Sum(A: TIdx; B: TKinds): Int;
    begin
      Result := A + Ord(B)
    end;
    end.
    ''';
  ProgSrc =
    '''
    program sbprog;
    uses
      SbUnit;
    type
      TOwn = First..SbUnit.Last;
    var
      A: array[TNum] of Byte;
      B: TOwner.TBytes;
      S: TNums;
      T: array[TTail] of Byte;
      K: TOwner.TKinds;
    begin
      S := [3, 7];
      K := kC;
      WriteLn(Low(TNum), ' ', High(TNum), ' ', Low(TBoth), ' ', High(TBoth), ' ', SizeOf(TBoth));
      WriteLn(SizeOf(A), ' ', SizeOf(B), ' ', SizeOf(T), ' ', Ord(Low(TTail)), ' ', 7 in S);
      WriteLn(TOwner.Sum(6, K), ' ', Low(TOwn), ' ', High(TOwn))
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/SbUnit.pas', UnitSrc);
  ProgPas := FScratch + '/sbprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/sbprog';
  CacheDir := FScratch + '/units-sbprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '3 7 -2 600 2' + #10 +
      '5 5 3 1 True' + #10 +
      '8 -2 6' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestSizeOfQualifiedType_OfItsUnit;
const
  UnitSrc =
    '''
    unit SqUnit;
    interface
    type
      TNum = 1..3;
    implementation
    end.
    ''';
  ProgSrc =
    '''
    program sqprog;
    uses
      SqUnit;
    type
      TNum = 1..9000;
    const
      Size = SizeOf(SqUnit.TNum);
    begin
      WriteLn(SizeOf(SqUnit.TNum), ' ', High(SqUnit.TNum), ' ', Size);
      WriteLn(SizeOf(TNum), ' ', High(TNum))
    end.
    ''';
var
  ProgPas, Bin, CacheDir, Captured: string;
  Pass, Rc: Int;
begin
  if not FileExists(BlaisePath()) then
  begin
    Fail('blaise binary missing at ' + BlaisePath());
    Exit
  end;
  WriteFile(FScratch + '/SqUnit.pas', UnitSrc);
  ProgPas := FScratch + '/sqprog.pas';
  WriteFile(ProgPas, ProgSrc);
  Bin := FScratch + '/sqprog';
  CacheDir := FScratch + '/units-sqprog';
  ForceDirectories(CacheDir);
  for Pass := 1 to 2 do
  begin
    Rc := RunBlaise(['--source', ProgPas, '--output', Bin,
                     '--unit-cache', CacheDir, '--unit-path', FScratch], Captured);
    AssertEquals(Format('build %d (out: %s)', [Pass, Captured]), 0, Rc);
    Rc := RunBinary(Bin, Captured);
    AssertEquals(Format('run %d', [Pass]),
      '1 3 1' + #10 +
      '2 9000' + #10, Captured);
  end
end;

procedure TSepCompileTests.TestRun_UnitObjectCutShort;
const
  Prog = '''
    program p;
    uses CutUnit;
    begin
      WriteLn(Third());
    end.
    ''';
var
  Output, ObjPath, Whole: string;
  Code, I: Int;
begin
  if not E2ERunsOnHost() or not ToolchainAvailable() then
  begin
    Ignore('<no toolchain for the target>');
    Exit;
  end;
  WriteScratchUnit('''
    unit CutUnit;
    interface
    function Third: string;
    implementation
    const
      Names: array[0..2] of string = ('one', 'two', 'three');
    function Third: string;
    begin
      Result := Names[2];
    end;
    end.
    ''');
  CompileAndRunInScratch(Prog, Output, Code);
  AssertEquals('whole', 'three', Trim(Output));
  ObjPath := FScratch + '/cutunit.o';
  Whole := ReadFile(ObjPath);
  AssertTrue('the object is written', Length(Whole) > 0);
  for I := 0 to 8 do
  begin
    if I = 8 then
      WriteFile(ObjPath, Copy(Whole, 0, Length(Whole) - 1))
    else
      WriteFile(ObjPath, Copy(Whole, 0, Length(Whole) * I div 8));
    CompileAndRunInScratch(Prog, Output, Code);
    AssertEquals('cut ' + IntToStr(I), 'three', Trim(Output));
  end;
end;

procedure TSepCompileTests.TestImplOnlyUnit_NamedInOtherCase_StartsAndEnds;
const
  Expected = '+Both main -Both -Last ';
  Units: array[0..2] of string = ('icboth', 'iclast', 'ictop');
var
  Captured, Name: string;

  procedure Build(const AWhat: string);
  begin
    AssertEquals(AWhat + ' (out: ' + Captured + ')', 0, RunBlaise(['--source',
      FScratch + '/icprog.pas', '--output', FScratch + '/icprog', '--unit-path',
      FScratch, '--unit-cache', FScratch + '/iccache'], Captured));
    AssertEquals(AWhat, 0, RunBinary(FScratch + '/icprog', Captured));
    AssertEquals(AWhat, Expected, Captured);
  end;

begin
  if not FileExists(BlaisePath()) then begin Ignore('blaise binary missing'); Exit; end;
  for Name in Units do
    if FileExists(FScratch + '/iccache/' + Name + '.o') then
      DeleteFile(FScratch + '/iccache/' + Name + '.o');
  WriteFile(FScratch + '/icboth.pas',
    '''
    unit IcBoth;
    interface
    implementation
    initialization
      Write('+Both ');
    finalization
      Write('-Both ');
    end.
    ''');
  WriteFile(FScratch + '/iclast.pas',
    '''
    unit IcLast;
    interface
    implementation
    finalization
      Write('-Last ');
    end.
    ''');
  WriteFile(FScratch + '/ictop.pas',
    '''
    unit IcTop;
    interface
    implementation
    uses iclast, ICBOTH;
    end.
    ''');
  WriteFile(FScratch + '/icprog.pas',
    '''
    program icprog;
    uses ictop;
    begin
      Write('main ')
    end.
    ''');
  Build('clean');
  Build('all cached');
end;

procedure TSepCompileTests.TestUnitOrder_IsThatOfACleanBuild;
const
  { In the order the program and the units use them, each after its own;
    iowork has a finalization section only }
  Expected = '+iozeta +ioshared +ioalpha +iomid main ' +
    '-iomid -ioalpha -ioshared -iozeta -iowork ';
  Units: array[0..4] of string = ('iowork', 'iozeta', 'ioshared', 'ioalpha', 'iomid');
var
  Captured, Clean: string;
  I: Int;

  procedure PutUnit(const AName, AUses, AImplUses: string; AStarts: Boolean = True);
  var
    Start: string;
  begin
    if AStarts then
      Start := 'initialization'#10'  Write(''+' + AName + ' '');'#10
    else
      Start := '';
    WriteFile(FScratch + '/' + AName + '.pas',
      'unit ' + AName + ';'#10'interface'#10 + AUses + #10'implementation'#10 +
      AImplUses + #10 + Start +
      'finalization'#10'  Write(''-' + AName + ' '');'#10'end.'#10);
  end;

  procedure Build(const AWhat: string);
  begin
    AssertEquals(AWhat + ' (out: ' + Captured + ')', 0, RunBlaise(['--source',
      FScratch + '/ioprog.pas', '--output', FScratch + '/ioprog', '--unit-path',
      FScratch, '--unit-cache', FScratch + '/iocache'], Captured));
    AssertEquals(AWhat, 0, RunBinary(FScratch + '/ioprog', Captured));
    AssertEquals(AWhat, Expected, Captured);
  end;

begin
  if not FileExists(BlaisePath()) then begin Ignore('blaise binary missing'); Exit; end;
  for I := Low(Units) to High(Units) do
    if FileExists(FScratch + '/iocache/' + Units[I] + '.o') then
      DeleteFile(FScratch + '/iocache/' + Units[I] + '.o');
  PutUnit('iowork', '', '', False);
  PutUnit('iozeta', '', 'uses iowork;');
  PutUnit('ioshared', '', '');
  PutUnit('ioalpha', '', 'uses ioshared;');
  PutUnit('iomid', 'uses ioalpha;', '');
  WriteFile(FScratch + '/ioprog.pas',
    '''
    program ioprog;
    uses iozeta, iomid, ioalpha;
    begin
      Write('main ')
    end.
    ''');
  Build('clean');
  Clean := ReadFile(FScratch + '/ioprog');
  Build('all cached');
  AssertTrue('the same executable', Clean = ReadFile(FScratch + '/ioprog'));
  for I := Low(Units) to High(Units) do
  begin
    DeleteFile(FScratch + '/iocache/' + Units[I] + '.o');
    Build(Units[I] + ' compiled again');
    AssertTrue('the same executable, ' + Units[I], Clean = ReadFile(FScratch + '/ioprog'));
  end;
end;

initialization
  RegisterTest(TSepCompileTests);

end.
