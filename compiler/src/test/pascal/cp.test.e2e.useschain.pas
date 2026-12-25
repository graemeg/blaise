{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Andrew Haines
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.useschain;

{ Regression tests for the per-unit visibility / uses-chain lookup.

  - The implicit System unit must always be reachable without an
    explicit `uses` clause in the user program.
  - Builtins like WriteLn, IntToStr, Length must resolve through the
    chain, not via a special-cased compiler hook. }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EUsesChainTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { GH #264: unit A's implementation uses B and B's interface uses A's
      type -- legal Pascal, and the only valid analysis order interleaves
      the units (A's interface, B, A's implementation).  Both uses orders,
      cold and from the unit cache. }
    procedure TestRun_ImplUseCycle_BothUsesOrders_ColdAndWarm;
    { ...and with A itself compiled as the top level (--source a.pas), the
      issue's own shape: the back-edge must not load A again as a
      dependency of B. }
    procedure TestRun_ImplUseCycle_UnitAsSource;
    { BUG-20261113-impl-type-impl-const-bound: implementation-section types
      sized on implementation-section constants have the right size, cold
      and from the unit cache. }
    procedure TestRun_ImplTypeSizedOnImplConst_ColdAndWarm;
    procedure TestRun_ImplicitSystem_NoUsesClause_WriteLnInt;
    procedure TestRun_ImplicitSystem_NoUsesClause_IntToStr;
    procedure TestRun_ImplicitSystem_NoUsesClause_Length;
    { Unit-qualified symbol references 'UnitName.Symbol'. }
    procedure TestRun_QualifiedSystem_CallExprAndStmt;
    procedure TestRun_QualifiedUnit_CallAndVar;
    procedure TestRun_DottedQualifiedUnit_CallAndVar;
    procedure TestRun_IsAs_QualifiedType_UnitNamesake;
    { Cross-unit const shadowing: two used units export the same const name;
      the unit later in the `uses` clause wins (last-in-uses), and reversing
      the order flips the winner. }
    procedure TestRun_CrossUnitConst_LastWins;
    procedure TestRun_CrossUnitConst_LastWins_Reversed;
    { Two used units each export a record TOutcome, and one uses its own as
      a generic argument and an array element in its interface.  The generic
      instance and the array type are those of the declaring unit's record,
      whichever unit wins the bare name in the program; the program's own
      TList<TOutcome> and array of TOutcome are of the winner's.  It was
      "Type mismatch in pointer write: expected 'TOutcome' but got
      'TOutcome'". }
    procedure TestRun_SameNamedRecord_GenericArgFromUnitInterface;
    procedure TestRun_SameNamedRecord_EachUnitsInstanceApart;
    { Unit.Name(...) inside a method of the same name calls the unit's
      routine (statement and expression forms); it was "No matching
      overload for 'TW.Save' with 2 argument(s)". }
    procedure TestRun_UnitQualifiedCall_InSameNamedMethod;
    { A unit's property typed TList<TFrame> over its own record reads from
      the unit cache: the property's type was exported under its source
      spelling, which the importer could not resolve, and the compiler
      crashed on S.Frames.Count (nil property type). }
    procedure TestRun_GenericPropertyOfUnitRecord_FromUnitCache;
    { Unit-qualified const disambiguation: a 'Unit.Foo' reference resolves
      against that specific unit's exports, so it is never shadowed by a
      same-named const in another used unit, regardless of `uses` order. }
    procedure TestRun_CrossUnitConst_QualifiedDisambig;
    { Unit-qualified ancestor in a class declaration: class(Unit.TParent)
      binds to that unit's type so inheritance works across units. }
    procedure TestRun_QualifiedInheritance;
    { Two units each declare an impl-private global of the SAME name; with
      unit-prefix mangling on module-scope globals they no longer collide at
      link, so a program using both links and runs. }
    procedure TestRun_SameNamedGlobals_NoLinkCollision;
    { Cross-unit interface VAR shadowing: two used units export the same var
      name; the unit later in `uses` wins a bare reference (last-in-uses), and
      reversing the order flips the winner — mirrors the const last-wins rule. }
    { Two used units export routines of the same names (a function and a
      procedure): the last in 'uses' answers a bare call and Unit.Name
      reaches either, cold and from the unit cache, in both orders.  The
      second unit failed with "Duplicate identifier"; a warm build kept the
      FIRST unit's routine. }
    procedure TestRun_CrossUnitRoutine_LastWins_QualifiedReachesBoth;
    { A program's own routine shadows a used unit's routine of the same name
      (FPC/Delphi scoping); the unit's stays reachable as Unit.Name.  It was
      "Duplicate identifier 'PadRight'" beside StrUtils.PadRight. }
    procedure TestRun_ProgramRoutine_ShadowsUnitRoutine;
    { A unit-qualified reference reaches the unit's symbol past a local of
      the same name: a call to the routine, through a var parameter, and a
      read and write of the unit's const and var.  A local variable was taken
      for the qualified callee ("'Twice' is not a function"), and a local
      procedural variable was called in the unit routine's place. }
    procedure TestRun_QualifiedReference_PastSameNamedLocal;
    { A parameter or local variable named like a used unit hides the unit
      name in its routine (FPC and Delphi): ux.GV there is the local
      record's field.  It was taken for the unit qualifier, so the routine
      silently read and wrote the unit's global GV. }
    procedure TestRun_LocalNamedLikeUnit_HidesTheUnitName;
    { In a method whose class has a field GV, ug.GV := 50 writes the unit's
      variable, as ug.GV reads it.  The write went to the field. }
    procedure TestRun_QualifiedAssignment_PastSameNamedField;
    { ua.W, W a [Weak] global of ua, is that unit's W in every receiver form
      -- a call, a field read and write, @ua.W.Show, Free -- with a W in
      another used unit, and in a method of a class with a field W.  The
      forms dropped the unit: they used the other unit's W, or took the
      field's weak slot for the object itself. }
    procedure TestRun_QualifiedWeakReceiver_IsThatUnitsVariable;
    { ua.TH.SW.Free(), SW a [Weak] static var, clears that TH's var and not
      the one of a same-named class in another used unit. }
    procedure TestRun_FreeQualifiedStaticVar_SameNamedClasses;
    { A unit qualifies its own declarations with its own name (ADR-0117):
      routines and overloads, constants (in an interface constant too),
      variables, types (in signatures, is and as), enum members, a private
      routine and constant, an inline body and a generic method body, and in
      a method a routine past a field, a method and a local of its name;
      cold and from the unit cache.  It failed with "Undeclared identifier
      'uw'" (BUG-20261214-own-unit-qualifier). }
    procedure TestRun_UnitQualifiesItsOwnNames_ColdAndWarm;
    { The same through a dotted unit name, A.B.C.Twice. }
    procedure TestRun_DottedUnitQualifiesItsOwnNames;
    { A program qualifies its own global, constant and routine with its own
      name, also in a method whose field and method share the routine's
      name. }
    procedure TestRun_ProgramQualifiesItsOwnNames;
    { a type named like the module it is declared in, in a routine or in a
      unit's interface, is the type and not the module }
    procedure TestRun_TypeNamedLikeTheModule_HidesItsName;
    { A unit's private routine is not ambiguous with a same-named routine
      exported by a unit it does not use, even when that unit was compiled
      first in the same build ("Ambiguous overload of 'JoinPath'"). }
    procedure TestRun_PrivateRoutine_IgnoresUnusedUnitsExport;
    { A unit's private routine named like a System routine is that unit's
      alone: another unit, and the program, still call the System routine
      (BUG-20261128-impl-routine-leaks-into-other-units). }
    procedure TestRun_PrivateRoutine_NamedLikeBuiltin_StaysPrivate;
    { ADR-0147: a unit's routine named like a built-in function is called in
      the unit and in its users; a unit that does not use it gets System's }
    procedure TestRun_UnitFunction_NamedLikeBuiltin_ShadowsForItsUsers;
    { Units exporting a procedure and a function in one overload set, one
      in each order: the program calls each by its arguments
      (BUG-20261128-mixed-overload-proc-func). }
    procedure TestRun_UnitMixedProcFuncOverloads_EitherOrder;
    { An inherited property's accessors are named after the class that
      declares them, even when the derived class's unit is not used by the
      code that reaches it through another unit's property (it linked
      against the never-emitted ua_TDerived..SetText). }
    procedure TestRun_InheritedPropertyAccessor_ThroughUnusedUnit;
    { An inherited method is found on a receiver whose ancestors' units the
      caller does not use ("Class 'TDerived' has no method 'Count'"). }
    procedure TestRun_InheritedMethod_ThroughUnusedUnit;
    procedure TestRun_CrossUnitVar_LastWins;
    procedure TestRun_CrossUnitVar_LastWins_Reversed;
    { Unit-qualified VAR disambiguation: 'Unit.V' references that specific
      unit's own slot (distinct storage), independent of the bare last-wins
      winner, so both values are readable side by side. }
    procedure TestRun_CrossUnitVar_QualifiedDisambig;
    procedure TestRun_CrossUnitVar_SameName_DistinctStorage;
    procedure TestRun_CrossUnitTypes_WarmCache_LastWinsFollowsUses;
    { Cross-unit TYPE shadowing: two used units export a class of the same name;
      they coexist (no 'Duplicate type name' error, no link collision) and a
      bare reference binds to the unit later in `uses` (last-in-uses wins),
      flipping when the order is reversed — mirrors the const/var rule. }
    procedure TestRun_CrossUnitType_LastWins;
    procedure TestRun_CrossUnitType_LastWins_Reversed;
    { Unit-qualified TYPE disambiguation: 'Unit.TShape' binds to that unit's own
      class (distinct vtable/dispatch), independent of the bare last-wins
      winner, so both behaviours are observable side by side. }
    procedure TestRun_CrossUnitType_QualifiedDisambig;
    { Unit-qualified ENUM member 'Unit.TEnum.Member' (field-access form) binds
      the enum type to that specific unit's exports via directed lookup, so it
      reaches members the bare/last-wins enum type does not — independent of
      `uses` order. }
    procedure TestRun_CrossUnitEnum_QualifiedMember;

    { Interface satisfied by a NON-VIRTUAL method inherited across units }
    procedure TestRun_CrossUnitIntf_InheritedNonVirtual;
    procedure TestRun_CrossUnitIntf_InheritedCasingMismatch;
    procedure TestRun_CrossUnitIntf_InheritedVirtualStillUsesVTable;
    procedure TestRun_CrossUnitIntf_OverrideWins;
    { A derived class that inherits its interface gets its own itab across
      units (the removed QBE backend's unit path once emitted none) }
    procedure TestRun_CrossUnitIntf_DerivedGetsOwnItab;
    procedure TestRun_CrossUnitIntf_MultiHopAndIntfAncestor;
    { Generic INSTANCE inheriting its interface from a generic ancestor }
    procedure TestRun_GenericInstance_InheritedIntfGetsItab;
    { A generic instance first written in a unit's implementation section is
      shared with the units after it.  The compiler overflowed its stack
      instantiating TBox<Int> again and again (exit 139). }
    procedure TestRun_ImplSectionGenericInstance_SharedWithLaterUnits;
    { An anonymous 'array of Int64' (and 'array[0..1] of Int64', '^Int64')
      first written in a unit's implementation section is shared with later
      units, so a later unit's global and local of that spelling are one
      type (Classes.JoinParkedThreads, built after such a unit). }
    procedure TestRun_ImplSectionAnonArrayType_SharedWithLaterUnits;
    { A class or record of the program and one of a used unit share a name:
      each receiver reaches the methods of its own type, in every call form. }
    procedure TestRun_SameNamedTypes_MethodsOfOwnType;
    { ... and the static vars, constants and nested types of its own type. }
    procedure TestRun_SameNamedTypes_MembersOfOwnType;
    { Two classes of ONE program each with a static var of a name: a method
      reaches its own class's by the bare name, also inherited, in a nested
      routine, in a closure and in a generic class. }
    procedure TestRun_StaticVarsOfOneName_BareInMethods;
    { Two used units export one name: a variable's fields, elements and
      methods, and a type's static members, are those of the unit written
      before it, in a statement as in an expression. }
    procedure TestRun_QualifiedReceiver_KeepsItsUnit;
    { Same-named types of two units each with a member array constant: one
      data label each, reached bare, qualified and through an instance, cold
      and from the unit cache. }
    procedure TestRun_MemberArrayConst_TwoUnits_ColdAndWarm;
    { constants, subranges, defaults and array elements written with a
      qualified or shared enum member, declared in a unit and read by its
      importer, built from source and from the cached interface }
    procedure TestRun_QualifiedConstNames_ColdAndWarm;
    { an array indexed by an enumeration, in every place an array is held or
      indexed, with a member name that two enumerations share; arrays that
      differ only in the index type stay interchangeable, also as the
      argument of a generic (ADR-0152) }
    procedure TestRun_EnumIndexedArrays_ColdAndWarm;
    { an untyped set constant and one of more than 64 members keep their type
      and value when read from the cached interface }
    procedure TestRun_ImportedSetConst_ColdAndWarm;
    { Generic methods of one name in same-named types of two units and the
      program: each call runs, and each instance is, its own type's. }
    procedure TestRun_GenericMethod_SameNamedTypes_ColdAndWarm;
  end;

implementation

uses
  process, blaise.codegen.target;

procedure TE2EUsesChainTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-useschain');
end;

const
  LE = #10;

  { GH #264 fixture: each unit of the cycle uses a symbol of the other. }
  CycOneSrc = '''
    unit cycone;
    interface
    type
      TColour = (cRed, cGreen);
    function Describe(): string;
    implementation
    uses cyctwo;
    function Describe(): string;
    var
      T: TTrouble;
    begin
      T := TTrouble.Create();
      T.C := cGreen;
      Result := T.Name() + ' ' + IntToStr(Ord(T.C));
    end;
    end.
    ''';
  CycTwoSrc = '''
    unit cyctwo;
    interface
    uses cycone;
    type
      TTrouble = class
        C: TColour;
        function Name(): string;
      end;
    implementation
    function TTrouble.Name(): string;
    begin
      Result := 'trouble';
    end;
    end.
    ''';

procedure TE2EUsesChainTests.TestRun_ImplUseCycle_BothUsesOrders_ColdAndWarm;
const
  OneFirstSrc = '''
    program P;
    uses cycone;
    begin
      WriteLn(Describe());
    end.
    ''';
  TwoFirstSrc = '''
    program P;
    uses cyctwo, cycone;
    var T: TTrouble;
    begin
      T := TTrouble.Create();
      WriteLn(T.Name(), ' ', Describe());
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('uses cycone, cold: ' + Output,
    CompileAndRunWithUnits(CycOneSrc, CycTwoSrc, OneFirstSrc, Output, RCode));
  AssertEquals('uses cycone, cold', 'trouble 1' + LE, Output);
  AssertTrue('uses cycone, warm: ' + Output,
    CompileAndRunInScratch(OneFirstSrc, Output, RCode));
  AssertEquals('uses cycone, warm', 'trouble 1' + LE, Output);
  DeleteScratchFile('cycone.o');
  DeleteScratchFile('cyctwo.o');
  AssertTrue('uses cyctwo, cycone, cold: ' + Output,
    CompileAndRunInScratch(TwoFirstSrc, Output, RCode));
  AssertEquals('uses cyctwo, cycone, cold', 'trouble trouble 1' + LE, Output);
  AssertTrue('uses cyctwo, cycone, warm: ' + Output,
    CompileAndRunInScratch(TwoFirstSrc, Output, RCode));
  AssertEquals('uses cyctwo, cycone, warm', 'trouble trouble 1' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_ImplUseCycle_UnitAsSource;
const
  { Distinct names, so this test's unit objects never meet the other's. }
  ASrc = '''
    unit cycsrca;
    interface
    type
      TColour = (cRed, cGreen);
    function Describe(): string;
    implementation
    uses cycsrcb;
    function Describe(): string;
    var
      T: TTrouble;
    begin
      T := TTrouble.Create();
      Result := T.Name();
    end;
    end.
    ''';
  BSrc = '''
    unit cycsrcb;
    interface
    uses cycsrca;
    type
      TTrouble = class
        C: TColour;
        function Name(): string;
      end;
    implementation
    function TTrouble.Name(): string;
    begin
      Result := 'trouble';
    end;
    end.
    ''';
  ProgSrc = '''
    program P;
    uses cycsrca;
    begin
      WriteLn(Describe());
    end.
    ''';
var
  Output, Chunk: string;
  RCode:  Int;
  Proc:   TProcess;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  WriteScratchUnit(ASrc);
  WriteScratchUnit(BSrc);
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := ProjectRoot() + 'compiler/target/blaise';
    Proc.Parameters.Add('--source');
    Proc.Parameters.Add(FScratch + '/cycsrca.pas');
    Proc.Parameters.Add('--unit-path');
    Proc.Parameters.Add(FScratch);
    Proc.Parameters.Add('--target');
    Proc.Parameters.Add(TargetName(E2ETargetDesc()));
    Proc.Parameters.Add('--output');
    Proc.Parameters.Add(FScratch + '/cycsrca.o');
    Proc.Execute();
    Output := '';
    repeat
      Chunk := Proc.ReadOutput();
      Output := Output + Chunk
    until (Chunk = '') and not Proc.Running;
    Proc.WaitOnExit();
    RCode := Proc.ExitCode
  finally
    Proc.Free()
  end;
  AssertEquals('unit as --source compiles: ' + Output, 0, RCode);
  { The objects it left beside the units serve a program that uses them. }
  AssertTrue('program over the unit objects: ' + Output,
    CompileAndRunInScratch(ProgSrc, Output, RCode));
  AssertEquals('program over the unit objects', 'trouble' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_ImplTypeSizedOnImplConst_ColdAndWarm;
const
  USrc = '''
    unit implconst;
    interface
    function Sizes(): string;
    implementation
    const
      N = 32;
    type
      TR = record
        A: array[0..N - 1] of Byte;
      end;
      TBare = record
        A: array[0..N] of Byte;
      end;
      TArr = array[0..N - 1] of Int32;
    function Sizes(): string;
    var
      R: TR;
    begin
      R.A[N - 1] := 7;
      Result := IntToStr(SizeOf(TR)) + ' ' + IntToStr(SizeOf(TBare)) + ' ' +
        IntToStr(SizeOf(TArr)) + ' ' + IntToStr(R.A[N - 1]);
    end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses implconst;
    begin
      WriteLn(Sizes());
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnit('implconst', USrc, DrvSrc, Output, RCode));
  AssertEquals('cold', '32 33 128 7' + LE, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(DrvSrc, Output, RCode));
  AssertEquals('warm', '32 33 128 7' + LE, Output);
end;

const
  SrcWriteLnInt = '''
    program P;
    begin
      WriteLn(42)
    end.
    ''';

  SrcIntToStr = '''
    program P;
    var
      S: string;
    begin
      S := IntToStr(123);
      WriteLn(S)
    end.
    ''';

  SrcLength = '''
    program P;
    var
      S: string;
      N: Int;
    begin
      S := 'hello';
      N := Length(S);
      WriteLn(N)
    end.
    ''';

procedure TE2EUsesChainTests.TestRun_ImplicitSystem_NoUsesClause_WriteLnInt;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(SrcWriteLnInt, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('writeln(42)', '42' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_ImplicitSystem_NoUsesClause_IntToStr;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(SrcIntToStr, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('IntToStr(123)', '123' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_ImplicitSystem_NoUsesClause_Length;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(SrcLength, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('Length(''hello'')', '5' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_QualifiedSystem_CallExprAndStmt;
const
  Src = '''
    program P;
    begin
      System.WriteLn(System.Length('hello'))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { 'System.WriteLn' (qualified call statement) and 'System.Length(...)'
    (qualified call expression) both resolve via the implicit System unit. }
  AssertTrue(CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('Length(''hello'') = 5', '5' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_QualifiedUnit_CallAndVar;
const
  UnitSrc = '''
    unit qsym;
    interface
    function Add3(N: Int): Int;
    var
      GBase: Int;
    implementation
    function Add3(N: Int): Int;
    begin
      Result := N + 3
    end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses qsym;
    begin
      qsym.GBase := 10;
      WriteLn(qsym.Add3(qsym.GBase))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Qualified assignment target (qsym.GBase :=), qualified var read
    (qsym.GBase), and qualified function call (qsym.Add3) across a used unit. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnit('qsym', UnitSrc, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('Add3(10) = 13', '13' + LE, Output);
end;

{ BUG-20261022-is-as-qualified-type: O is nsq.TMine tests for the unit's
  class, not the program's namesake, for classes and interfaces alike. }
procedure TE2EUsesChainTests.TestRun_IsAs_QualifiedType_UnitNamesake;
const
  UnitSrc = '''
    unit nsq;
    interface
    type
      IHi = interface
        function Hi(): Int;
      end;
      TMine = class(TObject, IHi)
        Tag: Int;
        function Hi(): Int;
      end;
    implementation
    function TMine.Hi(): Int;
    begin
      Result := Tag + 1
    end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses nsq;
    type
      IHi = interface
        function Hi(): Int;
      end;
      TMine = class
        Tag: Int;
      end;
    var
      O, Q: TObject;
      M: nsq.TMine;
    begin
      M := nsq.TMine.Create();
      M.Tag := 41;
      O := M;
      Q := TMine.Create();
      WriteLn(O is nsq.TMine, ' ', O is TMine, ' ', Q is nsq.TMine, ' ', Q is TMine);
      WriteLn(O is nsq.IHi, ' ', O is IHi);
      WriteLn((O as nsq.TMine).Tag, ' ', (O as nsq.IHi).Hi())
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run',
    CompileAndRunWithUnit('nsq', UnitSrc, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('qualified operands bind the unit''s types',
    'True False False True' + LE + 'True False' + LE + '41 42' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_DottedQualifiedUnit_CallAndVar;
const
  UnitSrc = '''
    unit My.Pkg;
    interface
    function Add3(N: Int): Int;
    var
      GBase: Int;
    implementation
    function Add3(N: Int): Int;
    begin
      Result := N + 3
    end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses My.Pkg;
    begin
      My.Pkg.GBase := 10;
      WriteLn(My.Pkg.Add3(My.Pkg.GBase))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Same as above but through a two-part dotted unit name 'My.Pkg'. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnit('My.Pkg', UnitSrc, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('Add3(10) = 13', '13' + LE, Output);
end;

const
  UA_Const = '''
    unit ua;
    interface
    const Foo = 100;
    implementation
    end.
    ''';
  UB_Const = '''
    unit ub;
    interface
    const Foo = 200;
    implementation
    end.
    ''';

procedure TE2EUsesChainTests.TestRun_CrossUnitConst_LastWins;
const
  DrvSrc = '''
    program P;
    uses ua, ub;
    begin
      WriteLn(Foo)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Both ua and ub export `Foo`; ub is later in `uses`, so bare Foo = 200. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(UA_Const, UB_Const, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('last-in-uses (ub) wins', '200' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitConst_LastWins_Reversed;
const
  DrvSrc = '''
    program P;
    uses ub, ua;
    begin
      WriteLn(Foo)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Reversed `uses` order: ua is now later, so bare Foo = 100. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(UA_Const, UB_Const, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('last-in-uses (ua) wins', '100' + LE, Output);
end;

const
  UA_Outcome = '''
    unit ua;
    interface
    type
      TOutcome = record
        Name: string;
        Code: Int;
      end;
    function NamedOutcome(const AName: string): TOutcome;
    implementation
    function NamedOutcome(const AName: string): TOutcome;
    begin
      Result.Name := AName;
      Result.Code := 1;
    end;
    end.
    ''';
  UB_Outcome = '''
    unit ub;
    interface
    uses Generics.Collections;
    type
      TOutcome = record
        Suite: string;
        Test: string;
        Passed: Boolean;
      end;
      TOutcomes = array of TOutcome;
    function Make(const S: string): TList<TOutcome>;
    function MakeArray(const S: string): TOutcomes;
    implementation
    function Make(const S: string): TList<TOutcome>;
    var
      O: TOutcome;
    begin
      Result := TList<TOutcome>.Create();
      O.Suite := S;
      O.Test := 'T';
      O.Passed := True;
      Result.Add(O);
    end;
    function MakeArray(const S: string): TOutcomes;
    begin
      SetLength(Result, 1);
      Result[0].Suite := S;
    end;
    end.
    ''';

procedure TE2EUsesChainTests.TestRun_SameNamedRecord_GenericArgFromUnitInterface;
const
  DrvSrc = '''
    program P;
    uses ub, ua;
    begin
      WriteLn(Make('s')[0].Suite, ' ', MakeArray('a')[0].Suite, ' ', NamedOutcome('n').Name)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(UA_Outcome, UB_Outcome, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('s a n' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_SameNamedRecord_EachUnitsInstanceApart;
const
  DrvSrc = '''
    program P;
    uses Generics.Collections, ub, ua;
    var
      L: TList<TOutcome>;
      A: array of TOutcome;
    begin
      { The bare name is ua's record here. }
      L := TList<TOutcome>.Create();
      L.Add(NamedOutcome('mine'));
      SetLength(A, 1);
      A[0] := NamedOutcome('arr');
      WriteLn(L[0].Name, ' ', A[0].Code, ' ', Make('theirs')[0].Suite, ' ', Make('x').Count)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(UA_Outcome, UB_Outcome, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('mine 1 theirs 1' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_UnitQualifiedCall_InSameNamedMethod;
const
  QuSrc = '''
    unit qu;
    interface
    procedure Save(const A: string; N: Int);
    function Load(N: Int): Int;
    implementation
    procedure Save(const A: string; N: Int);
    begin
      WriteLn(A, N);
    end;
    function Load(N: Int): Int;
    begin
      Result := N * 2;
    end;
    end.
    ''';
  QvSrc = '''
    unit qv;
    interface
    implementation
    end.
    ''';
  DrvSrc = '''
    program P;
    uses qu, qv;
    type
      TW = class
        procedure Save();
        function Load(): Int;
      end;
    procedure TW.Save();
    begin
      qu.Save('x', 1);
    end;
    function TW.Load(): Int;
    begin
      Result := qu.Load(21);
    end;
    var W: TW;
    begin
      W := TW.Create();
      W.Save();
      WriteLn(W.Load());
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(QuSrc, QvSrc, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('x1' + LE + '42' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_QualifiedReference_PastSameNamedLocal;
const
  UxSrc = '''
    unit ux;
    interface
    const
      K = 5;
    var
      GV: Int;
    function Twice(X: Int): Int;
    procedure Bump(var N: Int);
    implementation
    function Twice(X: Int): Int; begin Result := X * 2; end;
    procedure Bump(var N: Int); begin N := N + 1000; end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses ux;
    type
      TFn = function(X: Int): Int;
    function Neg(X: Int): Int; begin Result := -X; end;
    function Loc(X: Int): Int;
    var
      Twice: Int;
      K: Int;
      GV: Int;
      Bump: Int;
    begin
      Twice := 100;
      K := 50;
      GV := 7;
      ux.GV := 9;
      Bump := 0;
      ux.Bump(Bump);
      Result := ux.Twice(X) + Twice + ux.K + K + GV + ux.GV + Bump;
    end;
    function Loc2(X: Int): Int;
    var
      Twice: TFn;
    begin
      Twice := @Neg;
      Result := ux.Twice(X) + Twice(X);
    end;
    begin
      WriteLn(Loc(3));
      WriteLn(Loc2(3));
      WriteLn(GV);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnit('ux', UxSrc, DrvSrc, Output, RCode));
  AssertEquals('cold', '1177' + LE + '3' + LE + '9' + LE, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(DrvSrc, Output, RCode));
  AssertEquals('warm', '1177' + LE + '3' + LE + '9' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_LocalNamedLikeUnit_HidesTheUnitName;
const
  UxSrc = '''
    unit ux;
    interface
    type
      TR = record
        GV: Int;
      end;
    var
      GV: Int;
    implementation
    end.
    ''';
  DrvSrc = '''
    program P;
    uses ux;
    function ByParam(ux: TR): Int;
    begin
      ux.GV := ux.GV + 1;
      Result := ux.GV;
    end;
    function ByLocal(): Int;
    var
      ux: TR;
    begin
      ux.GV := 20;
      Result := ux.GV;
    end;
    var
      R: TR;
    begin
      ux.GV := 5;
      R.GV := 10;
      WriteLn(ByParam(R), ' ', ByLocal(), ' ', ux.GV, ' ', GV);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run: ' + Output,
    CompileAndRunWithUnit('ux', UxSrc, DrvSrc, Output, RCode));
  AssertEquals('11 20 5 5' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_QualifiedAssignment_PastSameNamedField;
const
  UgSrc = '''
    unit ug;
    interface
    var
      GV: Int;
    implementation
    end.
    ''';
  DrvSrc = '''
    program P;
    uses ug;
    type
      TC = class
        GV: Int;
        procedure Run();
      end;
    procedure TC.Run();
    begin
      GV := 1;
      ug.GV := 50;
      WriteLn(GV, ' ', ug.GV);
    end;
    begin
      TC.Create().Run();
      WriteLn(GV);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run: ' + Output,
    CompileAndRunWithUnit('ug', UgSrc, DrvSrc, Output, RCode));
  AssertEquals('1 50' + LE + '50' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_QualifiedWeakReceiver_IsThatUnitsVariable;
const
  UaSrc = '''
    unit ua;
    interface
    type
      TT = class
        Name: string;
        constructor Create(const AName: string);
        procedure Show();
        function Get(): string;
      end;
    var
      [Weak] W: TT;
      S: TT;
    implementation
    constructor TT.Create(const AName: string);
    begin Name := AName end;
    procedure TT.Show();
    begin WriteLn('show ', Name) end;
    function TT.Get(): string;
    begin Result := Name end;
    end.
    ''';
  UbSrc = '''
    unit ub;
    interface
    uses ua;
    var
      [Weak] W: TT;
      S: TT;
    implementation
    end.
    ''';
  DrvSrc = '''
    program P;
    uses ua, ub;
    type
      TProc = procedure of object;
      TC = class
        W: TT;
        [Weak] S: TT;
        procedure Run();
        procedure Drop();
      end;
    var A, B, C: TT;
    procedure TC.Run();
    var M: TProc;
    begin
      ua.W.Show();
      ua.S.Show();
      M := @ua.W.Show;
      M();
      M := @ua.S.Show;
      M();
      ua.W.Name := ua.W.Name + '1';
      ua.S.Name := ua.S.Name + '2';
      WriteLn(ua.W.Get(), ' ', ua.S.Get(), ' ', ub.W.Name, ' ', W.Name);
    end;
    procedure TC.Drop();
    begin
      ua.W.Free();
      WriteLn(ua.W = nil, ' ', ub.W = nil, ' ', W = nil);
      ua.S.Free();
      WriteLn(ua.S = nil, ' ', ub.S = nil, ' ', S = nil);
    end;
    var O: TC; M: TProc;
    begin
      A := TT.Create('A');
      B := TT.Create('B');
      C := TT.Create('C');
      ua.W := A;
      ua.S := A;
      ub.W := B;
      ub.S := B;
      ua.W.Show();
      ub.W.Show();
      M := @ua.W.Show;
      M();
      M := @ua.S.Show;
      M();
      ua.W.Name := 'a';
      WriteLn(ua.W.Name, ub.W.Name, ua.W.Get(), ub.W.Get());
      O := TC.Create();
      O.W := C;
      O.S := C;
      O.Run();
      O.Drop();
      WriteLn(A.Name, ' ', B.Name, ' ', C.Name);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run: ' + Output,
    CompileAndRunWithUnits(UaSrc, UbSrc, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals(
    'show A' + LE + 'show B' + LE + 'show A' + LE + 'show A' + LE +
    'aBaB' + LE +
    'show a' + LE + 'show a' + LE + 'show a' + LE + 'show a' + LE +
    'a12 a12 B C' + LE +
    'True False False' + LE +
    'True False False' + LE +
    'a12 B C' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_FreeQualifiedStaticVar_SameNamedClasses;
const
  UaSrc = '''
    unit ua;
    interface
    type
      TT = class
        N: Int;
      end;
      TH = class
        static var [Weak] SW: TT;
        static property P: TT read SW;
      end;
    implementation
    end.
    ''';
  UbSrc = '''
    unit ub;
    interface
    uses ua;
    type
      TH = class
        static var [Weak] SW: TT;
        static property P: TT read SW;
      end;
    implementation
    end.
    ''';
  DrvSrc = '''
    program P;
    uses ua, ub;
    var A: TT;
    begin
      A := TT.Create();
      A.N := 7;
      ua.TH.SW := A;
      ub.TH.SW := A;
      ua.TH.SW.Free();
      WriteLn(ua.TH.SW = nil, ' ', ub.TH.SW = nil, ' ', A.N);
      ua.TH.SW := A;
      ua.TH.P.Free();
      WriteLn(ua.TH.SW = nil, ' ', ub.TH.SW = nil, ' ', A.N);
      ub.TH.P.Free();
      WriteLn(ub.TH.SW = nil, ' ', A.N);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run: ' + Output,
    CompileAndRunWithUnits(UaSrc, UbSrc, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('True False 7' + LE + 'True False 7' + LE + 'True 7' + LE,
    Output);
end;

procedure TE2EUsesChainTests.TestRun_UnitQualifiesItsOwnNames_ColdAndWarm;
const
  UwSrc = '''
    unit uw;
    interface
    type
      TColour = (cRed, cGreen, cBlue);
      TBase = class
      end;
      TThing = class(TBase)
      public
        Describe: string;
        constructor Create();
        function Run(X: Int): Int;
        function Twice(X: Int): Int;
        static function Make(): uw.TThing;
      end;
      TBox<T> = class
        Base: Int;
        function Get(): Int;
      end;
    const
      K = 5;
      K2 = uw.K + 1;
    var
      GV: Int;
      GC: uw.TColour;
    function Twice(X: Int): Int; overload;
    function Twice(const S: string): string; overload;
    function Describe(X: Int): string;
    function Base(): Int;
    function Inl(X: Int): Int; inline;
    function Pub(X: Int): Int;
    implementation
    const
      Hidden = 30;
    function Helper(X: Int): Int; begin Result := X + uw.Hidden; end;
    function Inl(X: Int): Int; begin Result := X + uw.K; end;
    function Pub(X: Int): Int; begin Result := uw.Helper(X); end;
    function Base(): Int; begin Result := 40; end;
    function TBox<T>.Get(): Int; begin Result := uw.Base() + Base; end;
    constructor TThing.Create(); begin Describe := 'field'; end;
    static function TThing.Make(): uw.TThing; begin Result := uw.TThing.Create(); end;
    function Twice(X: Int): Int; begin Result := X * 2; end;
    function Twice(const S: string): string; begin Result := S + S; end;
    function Describe(X: Int): string; begin Result := 'routine' + IntToStr(X); end;
    function TThing.Twice(X: Int): Int; begin Result := -1; end;
    function TThing.Run(X: Int): Int;
    var
      B: TBase;
      T: TThing;
      GV: Int;
    begin
      B := Self;
      GV := 1000;
      T := B as uw.TThing;
      if (B is uw.TThing) and (T = Self) then
        Result := uw.Twice(X) + Length(uw.Twice('ab')) + uw.K2 + uw.GV +
          Ord(uw.GC) + Ord(uw.TColour.cBlue) + GV
      else
        Result := 0;
      WriteLn(uw.Describe(X), ' ', Describe);
    end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses uw;
    var
      B: TBox<Int>;
    begin
      uw.GV := 100;
      GC := cGreen;
      WriteLn(TThing.Make().Run(3));
      B := TBox<Int>.Create();
      B.Base := 2;
      WriteLn(B.Get(), ' ', Inl(1), ' ', Pub(2));
    end.
    ''';
  Expected = 'routine3 field' + LE + '1119' + LE + '42 6 32' + LE;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnit('uw', UwSrc, DrvSrc, Output, RCode));
  AssertEquals('cold', Expected, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(DrvSrc, Output, RCode));
  AssertEquals('warm', Expected, Output);
end;

procedure TE2EUsesChainTests.TestRun_DottedUnitQualifiesItsOwnNames;
const
  UnitSrc = '''
    unit A.B.C;
    interface
    type
      TRec = record
        Twice: Int;
      end;
    const
      Z = 1;
    function Twice(X: Int): Int;
    function Quad(X: Int): Int;
    function Loc(X: Int): Int;
    implementation
    function Twice(X: Int): Int; begin Result := X * 2; end;
    function Quad(X: Int): Int; begin Result := A.B.C.Twice(A.B.C.Twice(X)); end;
    function Loc(X: Int): Int;
    var
      Twice: Int;
      Z: Int;
      R: a.b.c.TRec;
    begin
      Twice := 100;
      Z := 50;
      R.Twice := 1000;
      Result := A.B.C.Twice(X) + Twice + a.b.c.Z + Z + R.Twice;
    end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses A.B.C;
    begin
      WriteLn(Quad(3), ' ', Loc(3), ' ', A.B.C.Twice(4));
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run: ' + Output,
    CompileAndRunWithUnit('A.B.C', UnitSrc, DrvSrc, Output, RCode));
  AssertEquals('12 1157 8' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_TypeNamedLikeTheModule_HidesItsName;
const
  UnitA = '''
    unit tynamed;
    interface
    type
      tynamed = class
        static function Bar(): Int;
      end;
    function Via(): Int;
    implementation
    static function tynamed.Bar(): Int; begin Result := 3 end;
    function Via(): Int; begin Result := tynamed.Bar() end;
    end.
    ''';
  UnitB = '''
    unit tyother;
    interface
    implementation
    end.
    ''';
  Prog = '''
    program Tyhide;
    uses tynamed, tyother;
    var V: Int;
    procedure Local();
    type
      Tyhide = record
        X: Int;
        const K = 4;
      end;
    begin
      WriteLn(Tyhide.K)
    end;
    begin
      Tyhide.V := 5;
      WriteLn(Via());
      Tyhide.Local();
      WriteLn(Tyhide.V)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compiles: ' + Output,
    CompileAndRunWithUnits(UnitA, UnitB, Prog, Output, RCode));
  AssertEquals('output', '3' + LE + '4' + LE + '5' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_ProgramQualifiesItsOwnNames;
const
  Src = '''
    program Prg;
    type
      TC = class
        Total: Int;
        function Bump(X: Int): Int;
        function Run(): Int;
      end;
    const
      K = 7;
    var
      Total: Int;
    function Bump(X: Int): Int;
    begin
      Result := X + Prg.K;
    end;
    function TC.Bump(X: Int): Int;
    begin
      Result := -X;
    end;
    function TC.Run(): Int;
    begin
      Total := 1;
      Prg.Total := Prg.Total + 10;
      Result := Prg.Bump(Total) + Bump(Total) + Prg.Total;
    end;
    begin
      prg.Total := 5;
      WriteLn(TC.Create().Run(), ' ', Total, ' ', PRG.Bump(0));
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run: ' + Output,
    CompileAndRunNative(Src, Output, RCode));
  AssertEquals('22 15 7' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_GenericPropertyOfUnitRecord_FromUnitCache;
const
  UfSrc = '''
    unit uf;
    interface
    uses Generics.Collections;
    type
      TFrame = record
        Name: string;
      end;
      TSession = class
      private
        FFrames: TList<TFrame>;
      public
        constructor Create();
        property Frames: TList<TFrame> read FFrames;
      end;
    implementation
    constructor TSession.Create();
    var
      F: TFrame;
    begin
      FFrames := TList<TFrame>.Create();
      F.Name := 'main';
      FFrames.Add(F);
    end;
    end.
    ''';
  UgSrc = '''
    unit ug;
    interface
    implementation
    end.
    ''';
  DrvSrc = '''
    program P;
    uses uf, ug;
    var S: TSession;
    begin
      S := TSession.Create();
      if S.Frames.Count > 0 then
        WriteLn(S.Frames.Count, ' ', S.Frames[0].Name);
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnits(UfSrc, UgSrc, DrvSrc, Output, RCode));
  AssertEquals('cold', '1 main' + LE, Output);
  AssertTrue('warm (uf from the unit cache): ' + Output,
    CompileAndRunWithUnits(UfSrc, UgSrc, DrvSrc, Output, RCode));
  AssertEquals('warm', '1 main' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitConst_QualifiedDisambig;
const
  DrvSrc = '''
    program P;
    uses ua, ub;
    begin
      WriteLn(ua.Foo);
      WriteLn(ub.Foo)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Both ua and ub export `Foo`; qualified references pick each unit's own
    value (ua.Foo = 100, ub.Foo = 200) independent of the bare last-wins rule. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(UA_Const, UB_Const, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('ua.Foo then ub.Foo', '100' + LE + '200' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_QualifiedInheritance;
const
  UnitSrc = '''
    unit ua;
    interface
    type
      TParent = class
        function Base: Int;
      end;
    implementation
    function TParent.Base: Int;
    begin
      Result := 41
    end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses ua;
    type
      TChild = class(ua.TParent)
        function Plus1: Int;
      end;
    function TChild.Plus1: Int;
    begin
      Result := Base() + 1
    end;
    var
      C: TChild;
    begin
      C := TChild.Create();
      WriteLn(C.Plus1())
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { class(ua.TParent) resolves the qualified ancestor to ua's type; the child
    inherits Base (41) and adds 1 -> 42. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnit('ua', UnitSrc, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('inherited Base + 1', '42' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_SameNamedGlobals_NoLinkCollision;
const
  UnitOne = '''
    unit uone;
    interface
    function GetOne: Int;
    implementation
    var G: Int;
    function GetOne: Int;
    begin
      G := 11;
      Result := G
    end;
    end.
    ''';
  UnitTwo = '''
    unit utwo;
    interface
    function GetTwo: Int;
    implementation
    var G: Int;
    function GetTwo: Int;
    begin
      G := 22;
      Result := G
    end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses uone, utwo;
    begin
      WriteLn(GetOne() + GetTwo())
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Both units emit a global named G; without unit-prefix mangling the two
    '$G' definitions collide at link.  Mangling makes them distinct, so the
    program links and prints 11 + 22 = 33. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(UnitOne, UnitTwo, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('GetOne + GetTwo', '33' + LE, Output);
end;

const
  UVA_Var = '''
    unit uva;
    interface
    var V: Int32 = 7;
    implementation
    end.
    ''';
  UVB_Var = '''
    unit uvb;
    interface
    var V: Int32 = 9;
    implementation
    end.
    ''';

const
  URA_Routine = '''
    unit ura;
    interface
    function Who(): string;
    procedure Say(N: Int);
    implementation
    function Who(): string; begin Result := 'A' end;
    procedure Say(N: Int); begin WriteLn('ura ', N) end;
    end.
    ''';
  URB_Routine = '''
    unit urb;
    interface
    function Who(): string;
    procedure Say(N: Int);
    implementation
    function Who(): string; begin Result := 'B' end;
    procedure Say(N: Int); begin WriteLn('urb ', N) end;
    end.
    ''';

procedure TE2EUsesChainTests.TestRun_CrossUnitRoutine_LastWins_QualifiedReachesBoth;
const
  ProgAB = '''
    program P;
    uses ura, urb;
    begin
      WriteLn(Who(), ura.Who(), urb.Who());
      Say(1); ura.Say(2); urb.Say(3)
    end.
    ''';
  ProgBA = '''
    program P;
    uses urb, ura;
    begin
      WriteLn(Who(), ura.Who(), urb.Who());
      Say(1); ura.Say(2); urb.Say(3)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnits(URA_Routine, URB_Routine, ProgAB, Output, RCode));
  AssertEquals('cold: last-in-uses (urb) wins',
    'BAB' + LE + 'urb 1' + LE + 'ura 2' + LE + 'urb 3' + LE, Output);
  AssertTrue('warm, reversed: ' + Output,
    CompileAndRunWithUnits(URA_Routine, URB_Routine, ProgBA, Output, RCode));
  AssertEquals('warm: last-in-uses (ura) wins',
    'AAB' + LE + 'ura 1' + LE + 'ura 2' + LE + 'urb 3' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_ProgramRoutine_ShadowsUnitRoutine;
const
  Prog = '''
    program P;
    uses ura;
    function Who(): string; begin Result := 'P' end;
    procedure Say(N: Int); begin WriteLn('prog ', N) end;
    begin
      WriteLn(Who(), ura.Who());
      Say(1); ura.Say(2)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnits(URA_Routine, URB_Routine, Prog, Output, RCode));
  AssertEquals('cold: the program''s own routine wins',
    'PA' + LE + 'prog 1' + LE + 'ura 2' + LE, Output);
  AssertTrue('warm: ' + Output,
    CompileAndRunWithUnits(URA_Routine, URB_Routine, Prog, Output, RCode));
  AssertEquals('warm: the program''s own routine wins',
    'PA' + LE + 'prog 1' + LE + 'ura 2' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_InheritedPropertyAccessor_ThroughUnusedUnit;
const
  UPA = '''
    unit upa;
    interface
    type
      TBase = class
      private
        FText: string;
        procedure SetText(const AValue: string);
        function GetText(): string;
      public
        property Text: string read GetText write SetText;
      end;
      TDerived = class(TBase)
      end;
    implementation
    procedure TBase.SetText(const AValue: string);
    begin
      FText := AValue
    end;
    function TBase.GetText(): string;
    begin
      Result := FText
    end;
    end.
    ''';
  UPB = '''
    unit upb;
    interface
    uses upa;
    type
      THolder = class
      private
        FEd: TDerived;
      public
        constructor Create();
        property Ed: TDerived read FEd;
      end;
    implementation
    constructor THolder.Create();
    begin
      FEd := TDerived.Create()
    end;
    end.
    ''';
  Prog = '''
    program P;
    uses upb;
    var H: THolder;
    begin
      H := THolder.Create();
      H.Ed.Text := 'set';
      WriteLn(H.Ed.Text)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRunWithUnits(UPA, UPB, Prog, Output, RCode));
  AssertEquals('set' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_InheritedMethod_ThroughUnusedUnit;
const
  UMA = '''
    unit uma;
    interface
    type
      TBase = class
      public
        function Count(): Int;
        function Twice(N: Int): Int; overload;
        function Twice(const S: string): string; overload;
      end;
      TDerived = class(TBase)
      end;
    implementation
    function TBase.Count(): Int;
    begin
      Result := 7
    end;
    function TBase.Twice(N: Int): Int;
    begin
      Result := N * 2
    end;
    function TBase.Twice(const S: string): string;
    begin
      Result := S + S
    end;
    end.
    ''';
  UMB = '''
    unit umb;
    interface
    uses uma;
    type
      TLeaf = class(TDerived)
      end;
      THolder = class
      private
        FL: TLeaf;
      public
        constructor Create();
        property L: TLeaf read FL;
      end;
    implementation
    constructor THolder.Create();
    begin
      FL := TLeaf.Create()
    end;
    end.
    ''';
  Prog = '''
    program P;
    uses umb;
    var H: THolder;
    begin
      H := THolder.Create();
      WriteLn(H.L.Count());
      WriteLn(H.L.Twice(4));
      WriteLn(H.L.Twice('ab'))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRunWithUnits(UMA, UMB, Prog, Output, RCode));
  AssertEquals('7' + LE + '8' + LE + 'abab' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_PrivateRoutine_IgnoresUnusedUnitsExport;
const
  UJX = '''
    unit ujx;
    interface
    function JoinPath(const A, B: string): string;
    implementation
    function JoinPath(const A, B: string): string;
    begin
      Result := A + '/' + B
    end;
    end.
    ''';
  UJY = '''
    unit ujy;
    interface
    function Use(): string;
    implementation
    function JoinPath(const ADir, AName: string): string;
    begin
      Result := ADir + '|' + AName
    end;
    function Use(): string;
    begin
      Result := JoinPath('x', 'y')
    end;
    end.
    ''';
  Prog = '''
    program P;
    uses ujx, ujy;
    begin
      WriteLn(ujy.Use());
      WriteLn(JoinPath('a', 'b'))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRunWithUnits(UJX, UJY, Prog, Output, RCode));
  AssertEquals('each unit''s own JoinPath', 'x|y' + LE + 'a/b' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_UnitFunction_NamedLikeBuiltin_ShadowsForItsUsers;
const
  UA = '''
    unit ushba;
    interface
    function DirectoryExists(const ADir: string): Boolean;
    procedure A();
    implementation
    function DirectoryExists(const ADir: string): Boolean;
    begin
      Result := True
    end;
    function Trim(const S: string): string;
    begin
      Result := '[' + S + ']'
    end;
    procedure A();
    begin
      WriteLn('A: ', DirectoryExists('/blaise-none-xyz'), ' ', Trim(' x '))
    end;
    end.
    ''';
  UB = '''
    unit ushbb;
    interface
    procedure B();
    implementation
    uses SysUtils;
    procedure B();
    begin
      WriteLn('B: ', DirectoryExists('/blaise-none-xyz'), ' ', Trim(' x '))
    end;
    end.
    ''';
  Prog = '''
    program P;
    uses SysUtils, ushba, ushbb;
    begin
      A();
      B();
      WriteLn('P: ', DirectoryExists('/blaise-none-xyz'), ' ', Trim(' x '))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRunWithUnits(UA, UB, Prog, Output, RCode));
  AssertEquals('ushba''s DirectoryExists in ushba and P; System''s in ushbb',
    'A: True [ x ]' + LE + 'B: False x' + LE + 'P: True x' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_PrivateRoutine_NamedLikeBuiltin_StaysPrivate;
const
  UA = '''
    unit upba;
    interface
    procedure A();
    implementation
    procedure RemoveDir(const ADir: string);
    begin
      WriteLn('private RemoveDir')
    end;
    procedure A();
    begin
      RemoveDir('/x')
    end;
    end.
    ''';
  UB = '''
    unit upbb;
    interface
    procedure B();
    implementation
    procedure B();
    begin
      RemoveDir('/blaise-none-xyz');
      WriteLn('B: System RemoveDir')
    end;
    end.
    ''';
  Prog = '''
    program P;
    uses upba, upbb;
    begin
      A();
      B();
      RemoveDir('/blaise-none-xyz');
      WriteLn('P: System RemoveDir')
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRunWithUnits(UA, UB, Prog, Output, RCode));
  AssertEquals('upba''s own RemoveDir, System''s elsewhere',
    'private RemoveDir' + LE + 'B: System RemoveDir' + LE +
    'P: System RemoveDir' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_UnitMixedProcFuncOverloads_EitherOrder;
const
  UF = '''
    unit umixf;
    interface
    function ReadLineF(out S: string): Boolean; overload;
    procedure ReadLineF(); overload;
    implementation
    var N: Int;
    function ReadLineF(out S: string): Boolean;
    begin
      Inc(N);
      S := 'f' + IntToStr(N);
      Result := N <= 2
    end;
    procedure ReadLineF();
    begin
      WriteLn('f proc')
    end;
    end.
    ''';
  UP = '''
    unit umixp;
    interface
    procedure ReadLineP(); overload;
    function ReadLineP(out S: string): Boolean; overload;
    implementation
    var N: Int;
    procedure ReadLineP();
    begin
      WriteLn('p proc')
    end;
    function ReadLineP(out S: string): Boolean;
    begin
      Inc(N);
      S := 'p' + IntToStr(N);
      Result := N <= 2
    end;
    end.
    ''';
  Prog = '''
    program P;
    uses umixf, umixp;
    var L: string;
    begin
      while ReadLineF(L) do
        WriteLn(L);
      ReadLineF();
      while ReadLineP(L) do
        WriteLn(L);
      ReadLineP()
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRunWithUnits(UF, UP, Prog, Output, RCode));
  AssertEquals('each call by its arguments',
    'f1' + LE + 'f2' + LE + 'f proc' + LE +
    'p1' + LE + 'p2' + LE + 'p proc' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitVar_LastWins;
const
  DrvSrc = '''
    program P;
    uses uva, uvb;
    begin
      WriteLn(V)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Both uva and uvb export `V`; uvb is later in `uses`, so bare V = 9.
    The shadowed uva.V keeps its own slot (no link collision). }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(UVA_Var, UVB_Var, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('last-in-uses (uvb) wins', '9' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitVar_LastWins_Reversed;
const
  DrvSrc = '''
    program P;
    uses uvb, uva;
    begin
      WriteLn(V)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Reversed `uses` order: uva is now later, so bare V = 7. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(UVA_Var, UVB_Var, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('last-in-uses (uva) wins', '7' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitVar_QualifiedDisambig;
const
  DrvSrc = '''
    program P;
    uses uva, uvb;
    begin
      WriteLn(uva.V);
      WriteLn(uvb.V)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Qualified references pick each unit's own slot (uva.V = 7, uvb.V = 9)
    regardless of the bare last-wins rule — distinct storage per unit. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(UVA_Var, UVB_Var, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('uva.V then uvb.V', '7' + LE + '9' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitVar_SameName_DistinctStorage;
const
  { Two units declare the same uninitialised globals.  Each unit's own code
    reaches its own copy (a unit's declarations shadow its uses clause), a
    qualified write lands in the named unit's slot, and the managed strings
    of both units are released at exit. }
  UnitC = '''
    unit uvc;
    interface
    var V: Int; S: string;
    procedure SetC;
    function GetC: string;
    implementation
    procedure SetC; begin V := 1; S := 'c' + IntToStr(V) end;
    function GetC: string; begin Result := S + '/' + IntToStr(V) end;
    end.
    ''';
  UnitD = '''
    unit uvd;
    interface
    var V: Int; S: string;
    procedure SetD;
    function GetD: string;
    implementation
    procedure SetD; begin V := 2; S := 'd' + IntToStr(V) end;
    function GetD: string; begin Result := S + '/' + IntToStr(V) end;
    end.
    ''';
  DrvSrc = '''
    program P;
    uses uvc, uvd;
    begin
      SetC(); SetD();
      WriteLn(uvc.V, ' ', uvd.V, ' ', V);
      uvc.V := 10; uvd.V := 20;
      WriteLn(GetC(), ' ', GetD());
      uvc.S := uvc.S + '!';
      WriteLn(uvc.S, ' ', uvd.S, ' ', S)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run: ' + Output,
    CompileAndRunWithUnits(UnitC, UnitD, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('each unit keeps its own V and S',
    '1 2 2' + LE + 'c1/10 d2/20' + LE + 'c1! d2 d2' + LE, Output);
end;

const
  TCA_Type = '''
    unit tca;
    interface
    type
      TShape = class
        function Sides: Int;
      end;
    implementation
    function TShape.Sides: Int;
    begin
      Result := 3
    end;
    end.
    ''';
  TCB_Type = '''
    unit tcb;
    interface
    type
      TShape = class
        function Sides: Int;
      end;
    implementation
    function TShape.Sides: Int;
    begin
      Result := 4
    end;
    end.
    ''';

procedure TE2EUsesChainTests.TestRun_CrossUnitType_LastWins;
const
  DrvSrc = '''
    program P;
    uses tca, tcb;
    var S: TShape;
    begin
      S := TShape.Create();
      WriteLn(S.Sides())
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Both tca and tcb export class `TShape`; tcb is later in `uses`, so bare
    TShape binds to tcb (Sides = 4).  The two types coexist with distinct
    code symbols — no duplicate-identifier error and no link collision. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(TCA_Type, TCB_Type, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('last-in-uses (tcb) wins', '4' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitType_LastWins_Reversed;
const
  DrvSrc = '''
    program P;
    uses tcb, tca;
    var S: TShape;
    begin
      S := TShape.Create();
      WriteLn(S.Sides())
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Reversed `uses` order: tca is now later, so bare TShape binds to tca
    (Sides = 3). }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(TCA_Type, TCB_Type, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('last-in-uses (tca) wins', '3' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitType_QualifiedDisambig;
const
  DrvSrc = '''
    program P;
    uses tca, tcb;
    var
      A: tca.TShape;
      B: tcb.TShape;
    begin
      A := tca.TShape.Create();
      B := tcb.TShape.Create();
      WriteLn(A.Sides());
      WriteLn(B.Sides())
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Qualified references bind each variable to its own unit's class, so
    A.Sides = 3 (tca) and B.Sides = 4 (tcb) regardless of last-wins. }
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(TCA_Type, TCB_Type, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('tca.TShape then tcb.TShape', '3' + LE + '4' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitTypes_WarmCache_LastWinsFollowsUses;
const
  { Two units declare a class TShape and an enum TPalette of the same names.
    The first program caches both units; the second loads them from that
    cache in the opposite uses order.  A cached unit's type used to be
    dropped on a name collision and its members merged into the other
    unit's type, so the warm build bound the wrong class and lost the
    second unit's enum members. }
  UnitA = '''
    unit wca;
    interface
    type
      TShape = class function Sides: Int; end;
      TPalette = (paOne, paTwo, paThree);
    implementation
    function TShape.Sides: Int; begin Result := 3 end;
    end.
    ''';
  UnitB = '''
    unit wcb;
    interface
    type
      TShape = class function Sides: Int; end;
      TPalette = (paZero, paOne);
    implementation
    function TShape.Sides: Int; begin Result := 4 end;
    end.
    ''';
  ProgAB = '''
    program P;
    uses wca, wcb;
    var S: TShape;
    begin
      S := TShape.Create();
      WriteLn(S.Sides(), ' ', Ord(wca.TPalette.paThree), ' ', Ord(wcb.TPalette.paZero))
    end.
    ''';
  ProgBA = '''
    program P;
    uses wcb, wca;
    var S: TShape; A: wca.TShape; B: wcb.TShape;
    begin
      S := TShape.Create(); A := wca.TShape.Create(); B := wcb.TShape.Create();
      WriteLn(S.Sides(), ' ', A.Sides(), B.Sides(), ' ',
        Ord(wca.TPalette.paThree), ' ', Ord(wcb.TPalette.paZero))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold compile+link+run: ' + Output,
    CompileAndRunWithUnits(UnitA, UnitB, ProgAB, Output, RCode));
  AssertEquals('cold: last-in-uses (wcb) wins', '4 2 0' + LE, Output);
  AssertTrue('warm compile+link+run: ' + Output,
    CompileAndRunWithUnits(UnitA, UnitB, ProgBA, Output, RCode));
  AssertEquals('warm: last-in-uses (wca) wins, qualified names keep their unit',
    '3 34 2 0' + LE, Output);
end;

const
  EA_Enum = '''
    unit ea;
    interface
    type TPalette = (paOne, paTwo, paThree);
    implementation
    end.
    ''';
  EB_Enum = '''
    unit eb;
    interface
    type TPalette = (paZero, paOne);
    implementation
    end.
    ''';

procedure TE2EUsesChainTests.TestRun_CrossUnitEnum_QualifiedMember;
const
  { ea.TPalette.paThree exists only in ea (ordinal 2); eb.TPalette.paZero only
    in eb (ordinal 0).  A flat/last-wins enum-type lookup would resolve one of
    them to the other unit's TPalette and fail "no member"; the qualifier picks
    each unit's own enum. }
  DrvSrc = '''
    program P;
    uses ea, eb;
    begin
      WriteLn(Ord(ea.TPalette.paThree));
      WriteLn(Ord(eb.TPalette.paZero))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(EA_Enum, EB_Enum, DrvSrc, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('ea.paThree=2, eb.paZero=0', '2' + LE + '0' + LE, Output);
end;

{ ------------------------------------------------------------------ }
{ Interface method inherited across a unit boundary                     }
{ ------------------------------------------------------------------ }

procedure TE2EUsesChainTests.TestRun_CrossUnitIntf_InheritedNonVirtual;
var
  Output: string; RCode: Int; Dir: string;
begin
  { ub.TDer satisfies IThing purely by inheriting ua.TBase.Id, which is
    NON-VIRTUAL and therefore has no vtable slot.  The itab emitted for TDer
    used to name TDer..Id -- a symbol nothing defines, because the body was
    emitted as ua_TBase..Id -- so the program linked and then died at load
    with "undefined symbol: TDer..Id".  The backends now climb the type
    DESCRIPTOR chain (populated across units) to the declaring ancestor. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Dir := '/tmp/blaise-useschain-intf-inheritednonvirtual';
  if not DirectoryExists(Dir) then ForceDirectories(Dir);
  WriteFile(Dir + '/ua.pas',
    '''
unit ua;
    interface
    type
      IThing = interface
        function Id: string;
      end;
      TBase = class(IThing)
        FId: string;
        function Id: string;
      end;
    implementation
    function TBase.Id: string; begin Result := FId end;
    end.
    ''');
  WriteFile(Dir + '/ub.pas',
    '''
unit ub;
    interface
    uses ua;
    type
      TDer = class(TBase)
        constructor Create;
      end;
    implementation
    constructor TDer.Create;
    begin
      inherited Create();
      FId := 'inherited-ok';
    end;
    end.
    ''');
  AssertTrue('compile+link+run',
    CompileAndRunNativeCLI(
    '''
program P;
    uses ua, ub;
    var T: TDer; I: IThing;
    begin
      T := TDer.Create();
      I := T;
      WriteLn(I.Id())
    end.
    ''', False, Dir, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('output', 'inherited-ok', Trim(Output));
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitIntf_InheritedCasingMismatch;
var
  Output: string; RCode: Int; Dir: string;
begin
  { The interface declares Id; the class spells it ID.  Pascal identifiers are
    case-insensitive but LINK symbols are not, so the descriptor lookup has to
    fold case -- otherwise it misses and falls through to the error. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Dir := '/tmp/blaise-useschain-intf-inheritedcasingmismatch';
  if not DirectoryExists(Dir) then ForceDirectories(Dir);
  WriteFile(Dir + '/ua.pas',
    '''
unit ua;
    interface
    type
      IThing = interface
        function Id: string;
      end;
      TBase = class(IThing)
        FId: string;
        function ID: string;
      end;
    implementation
    function TBase.ID: string; begin Result := FId end;
    end.
    ''');
  WriteFile(Dir + '/ub.pas',
    '''
unit ub;
    interface
    uses ua;
    type
      TDer = class(TBase)
        constructor Create;
      end;
    implementation
    constructor TDer.Create;
    begin
      inherited Create();
      FId := 'casing-ok';
    end;
    end.
    ''');
  AssertTrue('compile+link+run',
    CompileAndRunNativeCLI(
    '''
program P;
    uses ua, ub;
    var T: TDer; I: IThing;
    begin
      T := TDer.Create();
      I := T;
      WriteLn(I.Id())
    end.
    ''', False, Dir, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('output', 'casing-ok', Trim(Output));
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitIntf_InheritedVirtualStillUsesVTable;
var
  Output: string; RCode: Int; Dir: string;
begin
  { Regression guard: a VIRTUAL inherited method must still resolve through the
    vtable's ImplName, not the new descriptor climb.  Both routes happen to
    name the same symbol here, so what this really pins is that the vtable arm
    still fires first and the change did not reorder resolution. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Dir := '/tmp/blaise-useschain-intf-inheritedvirtualstillusesvtable';
  if not DirectoryExists(Dir) then ForceDirectories(Dir);
  WriteFile(Dir + '/ua.pas',
    '''
unit ua;
    interface
    type
      IThing = interface
        function Id: string;
      end;
      TBase = class(IThing)
        FId: string;
        function Id: string; virtual;
      end;
    implementation
    function TBase.Id: string; begin Result := FId end;
    end.
    ''');
  WriteFile(Dir + '/ub.pas',
    '''
unit ub;
    interface
    uses ua;
    type
      TDer = class(TBase)
        constructor Create;
      end;
    implementation
    constructor TDer.Create;
    begin
      inherited Create();
      FId := 'virtual-ok';
    end;
    end.
    ''');
  AssertTrue('compile+link+run',
    CompileAndRunNativeCLI(
    '''
program P;
    uses ua, ub;
    var T: TDer; I: IThing;
    begin
      T := TDer.Create();
      I := T;
      WriteLn(I.Id())
    end.
    ''', False, Dir, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('output', 'virtual-ok', Trim(Output));
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitIntf_OverrideWins;
var
  Output: string; RCode: Int; Dir: string;
begin
  { An OVERRIDE in the descendant must win over the ancestor's body.  A climb
    that searched the chain before consulting the vtable would wrongly pick the
    ancestor, so this pins the ordering from the other side. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Dir := '/tmp/blaise-useschain-intf-overridewins';
  if not DirectoryExists(Dir) then ForceDirectories(Dir);
  WriteFile(Dir + '/ua.pas',
    '''
unit ua;
    interface
    type
      IThing = interface
        function Id: string;
      end;
      TBase = class(IThing)
        FId: string;
        function Id: string; virtual;
      end;
    implementation
    function TBase.Id: string; begin Result := 'BASE' end;
    end.
    ''');
  WriteFile(Dir + '/ub.pas',
    '''
unit ub;
    interface
    uses ua;
    type
      TDer = class(TBase)
        constructor Create;
        function Id: string; override;
      end;
    implementation
    constructor TDer.Create;
    begin
      inherited Create();
      FId := 'x';
    end;
    function TDer.Id: string; begin Result := 'DERIVED' end;
    end.
    ''');
  AssertTrue('compile+link+run',
    CompileAndRunNativeCLI(
    '''
program P;
    uses ua, ub;
    var T: TDer; I: IThing;
    begin
      T := TDer.Create();
      I := T;
      WriteLn(I.Id())
    end.
    ''', False, Dir, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('output', 'DERIVED', Trim(Output));
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitIntf_DerivedGetsOwnItab;
var
  Output: string; RCode: Int;
begin
  { QBE's UNIT path (AppendUnit) skipped any class whose own ImplementsCount
    was 0, so a derived class that INHERITS its interface emitted no itab and
    no impllist at all -- the reference from the narrowing site then dangled:
      undefined reference to `itab.qb_TDer.IThing'
    The whole-program path (EmitInterfaceDefs) had always walked the ancestor
    chain; only the unit path lacked it, so single-unit tests never saw this.
    Native was unaffected -- which is why the native tests above passed. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(
    '''
unit qa;
    interface
    type
      IThing = interface
        function Id: string;
      end;
      TBase = class(IThing)
        FId: string;
        function Id: string;
      end;
    implementation
    function TBase.Id: string; begin Result := FId end;
    end.
    ''',
    '''
unit qb;
    interface
    uses qa;
    type
      TDer = class(TBase)
        constructor Create;
      end;
    implementation
    constructor TDer.Create;
    begin
      inherited Create();
      FId := 'derived-qbe-ok';
    end;
    end.
    ''',
    '''
program P;
    uses qa, qb;
    var T: TDer; I: IThing;
    begin
      T := TDer.Create();
      I := T;
      WriteLn(I.Id())
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('output', 'derived-qbe-ok', Trim(Output));
end;

procedure TE2EUsesChainTests.TestRun_CrossUnitIntf_MultiHopAndIntfAncestor;
var
  Output: string; RCode: Int;
begin
  { Harder shape for the same QBE unit path, all in one program:
      * TLeaf reaches its interface through a PASS-THROUGH ancestor (TMid
        declares nothing), so a one-hop-only walk would miss it;
      * IDog descends from IAnimal, so narrowing to the ANCESTOR interface
        needs its own itab too (the interface parent chain);
      * Virt is overridden in TLeaf, so the vtable must still win over the
        descriptor-chain fallback. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+link+run',
    CompileAndRunWithUnits(
    '''
unit ra;
    interface
    type
      IAnimal = interface
        function Name: string;
      end;
      IDog = interface(IAnimal)
        function Bark: string;
      end;
      TBase = class(IDog)
        function Name: string;
        function Bark: string;
        function Virt: string; virtual;
      end;
    implementation
    function TBase.Name: string; begin Result := 'base-name' end;
    function TBase.Bark: string; begin Result := 'woof' end;
    function TBase.Virt: string; begin Result := 'base-virt' end;
    end.
    ''',
    '''
unit rb;
    interface
    uses ra;
    type
      TMid = class(TBase)
      end;
      TLeaf = class(TMid)
        function Virt: string; override;
      end;
    implementation
    function TLeaf.Virt: string; begin Result := 'leaf-virt' end;
    end.
    ''',
    '''
program P;
    uses ra, rb;
    var L: TLeaf; D: IDog; A: IAnimal;
    begin
      L := TLeaf.Create();
      D := L;  A := L;
      WriteLn(D.Name(), '|', D.Bark(), '|', A.Name(), '|', L.Virt())
    end.
    ''', Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('output', 'base-name|woof|base-name|leaf-virt', Trim(Output));
end;

procedure TE2EUsesChainTests.TestRun_GenericInstance_InheritedIntfGetsItab;
begin
  { Same defect as the two tests above, but on the GENERIC-INSTANCE emitters:
    they skipped an instance whose own ImplementsCount was 0, so TDer<Integer>
    -- which satisfies IBox only by inheriting from TBase<T> -- got no itab.
    QBE failed to link; native linked but the itab reference was unresolved
    and the program produced nothing.  Both backends are covered here because
    both were broken (unlike the plain-class case, which was QBE-only).

    Fixing the skip then exposed two follow-on gaps, both fixed with it:
    the instantiation path never recorded its methods via AddMethodSym, so
    the descriptor climb found nothing; and QBE returned the recorded symbol
    unmangled, emitting $TBase<Integer>_Show, which QBE rejects ('<'). }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
program P;
    type
      IBox = interface
        function Show: string;
      end;
      TBase<T> = class(IBox)
        function Show: string;
      end;
      TDer<T> = class(TBase<T>)
      end;
    var D: TDer<Int>; I: IBox;
    function TBase<T>.Show: string; begin Result := 'boxed' end;
    begin
      D := TDer<Int>.Create();
      I := D;
      WriteLn(I.Show())
    end.
    ''', 'boxed' + LE, 0);
end;

procedure TE2EUsesChainTests.TestRun_ImplSectionGenericInstance_SharedWithLaterUnits;
const
  UBox = '''
    unit uisbox;
    interface
    type
      TBox<T> = class
        Value: T;
        function Clone(): TBox<T>;
      end;
    implementation
    function TBox<T>.Clone(): TBox<T>;
    begin
      Result := TBox<T>.Create();
      Result.Value := Value
    end;
    end.
    ''';
  UHolder = '''
    unit uisholder;
    interface
    function Answer(): Int;
    implementation
    uses uisbox;
    type
      THolder = class
        Box: TBox<Int>;
      end;
    function Answer(): Int;
    var
      H: THolder;
    begin
      H := THolder.Create();
      H.Box := TBox<Int>.Create();
      H.Box.Value := 41;
      Result := H.Box.Clone().Value + 1
    end;
    end.
    ''';
  UUser = '''
    unit uisuser;
    interface
    uses uisbox;
    function Doubled(ABox: TBox<Int>): Int;
    implementation
    function Doubled(ABox: TBox<Int>): Int;
    begin
      Result := ABox.Clone().Value * 2
    end;
    end.
    ''';
  Prog = '''
    program P;
    uses uisbox, uisholder, uisuser;
    var
      B: TBox<Int>;
    begin
      B := TBox<Int>.Create();
      B.Value := Answer();
      WriteLn(Answer());
      WriteLn(Doubled(B))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  WriteScratchUnit(UBox);
  AssertTrue('compile+run: ' + Output,
    CompileAndRunWithUnits(UHolder, UUser, Prog, Output, RCode));
  AssertEquals('42' + LE + '84' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_ImplSectionAnonArrayType_SharedWithLaterUnits;
const
  UFirst = '''
    unit uiafirst;
    interface
    function Count(): Int;
    implementation
    type
      THolder = class
        Dyn: array of Int64;
        Fixed: array[0..1] of Int64;
        Ptr: ^Int64;
      end;
    function Count(): Int;
    var
      H: THolder;
    begin
      H := THolder.Create();
      SetLength(H.Dyn, 2);
      Result := Length(H.Dyn)
    end;
    end.
    ''';
  ULater = '''
    unit uialater;
    interface
    function Total(): Int64;
    implementation
    var
      GDyn: array of Int64;
      GFixed: array[0..1] of Int64;
      GPtr: ^Int64;
    function Total(): Int64;
    var
      LDyn: array of Int64;
      LFixed: array[0..1] of Int64;
      LPtr: ^Int64;
    begin
      SetLength(GDyn, 1);
      GDyn[0] := High(Int64) - 2;
      GFixed[1] := 2;
      LDyn := GDyn;
      LFixed := GFixed;
      GPtr := @LFixed[1];
      LPtr := GPtr;
      Result := LDyn[0] + LPtr^
    end;
    end.
    ''';
  Prog = '''
    program P;
    uses uiafirst, uialater;
    begin
      WriteLn(Count());
      WriteLn(Total())
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output,
    CompileAndRunWithUnits(UFirst, ULater, Prog, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('2' + LE + '9223372036854775807' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_SameNamedTypes_MethodsOfOwnType;
const
  UnitSrc = '''
    unit samemeth;
    interface
    type
      TA = class
        procedure M(A: Int);
        procedure O(A: Int); overload;
        procedure O(const A: string); overload;
        function F(): Int;
        static function S(): Int;
        function GetI(I: Int): Int;
        property Items[I: Int]: Int read GetI; default;
      end;
      TD = class(TA)
        procedure M(A: Int);
      end;
      TR = record
        V: Int;
        procedure Show();
        function Sum(): Int;
      end;
    implementation
    procedure TA.M(A: Int); begin WriteLn('u.M ', A) end;
    procedure TA.O(A: Int); begin WriteLn('u.O int') end;
    procedure TA.O(const A: string); begin WriteLn('u.O str') end;
    function TA.F(): Int; begin Result := 11 end;
    static function TA.S(): Int; begin Result := 12 end;
    function TA.GetI(I: Int): Int; begin Result := 100 + I end;
    procedure TD.M(A: Int); begin Write('u.TD '); inherited M(A) end;
    procedure TR.Show(); begin WriteLn('u.Show ', V) end;
    function TR.Sum(): Int; begin Result := V + 1000 end;
    end.
    ''';
  Prog = '''
    program P;
    uses samemeth;
    type
      TA = class
        procedure M(A: Int);
        procedure O(A: Int); overload;
        procedure O(const A: string); overload;
        function F(): Int;
        static function S(): Int;
        function GetI(I: Int): Int;
        property Items[I: Int]: Int read GetI; default;
      end;
      TD = class(TA)
        procedure M(A: Int);
      end;
      TE = class(samemeth.TA)
        procedure M(A: Int);
        procedure K();
      end;
      TR = record
        W, V: Int;
        procedure Show();
        function Sum(): Int;
      end;
    procedure TA.M(A: Int); begin WriteLn('p.M ', A) end;
    procedure TA.O(A: Int); begin WriteLn('p.O int') end;
    procedure TA.O(const A: string); begin WriteLn('p.O str') end;
    function TA.F(): Int; begin Result := 21 end;
    static function TA.S(): Int; begin Result := 22 end;
    function TA.GetI(I: Int): Int; begin Result := 200 + I end;
    procedure TD.M(A: Int); begin Write('p.TD '); inherited M(A) end;
    procedure TE.M(A: Int); begin Write('p.TE '); inherited M(A) end;
    procedure TE.K();
    begin
      O(1);
      Self.O('a');
      WriteLn(F(), ' ', S(), ' ', Self[4])
    end;
    procedure TR.Show(); begin WriteLn('p.Show ', V) end;
    function TR.Sum(): Int; begin Result := V + 2000 end;
    procedure Run();
    var
      A: TA; D: TD; R: TR;
      UA: samemeth.TA; UD: samemeth.TD; UR: samemeth.TR;
      E: TE;
    begin
      A := TA.Create(); A.M(1); A.O(1); A.O('a');
      WriteLn(A.F(), ' ', TA.S(), ' ', A[3]);
      D := TD.Create(); D.M(2); D.O(2);
      R.V := 3; R.Show(); WriteLn(R.Sum());
      UA := samemeth.TA.Create(); UA.M(1); UA.O(1); UA.O('a');
      WriteLn(UA.F(), ' ', samemeth.TA.S(), ' ', UA[3]);
      UD := samemeth.TD.Create(); UD.M(2); UD.O(2);
      UR.V := 3; UR.Show(); WriteLn(UR.Sum());
      E := TE.Create(); E.M(4); E.K()
    end;
    begin
      Run()
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output,
    CompileAndRunWithUnit('samemeth', UnitSrc, Prog, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals(
    'p.M 1' + LE + 'p.O int' + LE + 'p.O str' + LE + '21 22 203' + LE +
    'p.TD p.M 2' + LE + 'p.O int' + LE + 'p.Show 3' + LE + '2003' + LE +
    'u.M 1' + LE + 'u.O int' + LE + 'u.O str' + LE + '11 12 103' + LE +
    'u.TD u.M 2' + LE + 'u.O int' + LE + 'u.Show 3' + LE + '1003' + LE +
    'p.TE u.M 4' + LE + 'u.O int' + LE + 'u.O str' + LE + '11 12 104' + LE,
    Output);
end;

procedure TE2EUsesChainTests.TestRun_SameNamedTypes_MembersOfOwnType;
const
  UnitSrc = '''
    unit samememb;
    interface
    type
      TA = class
        static var Cnt: Int;
        public const Lim = 10;
        type TIn = record X: Int; end;
        static procedure Show();
      end;
    implementation
    static procedure TA.Show(); begin Cnt := Cnt + 1; WriteLn('u ', Cnt, ' ', Lim, ' ', SizeOf(TIn)) end;
    end.
    ''';
  Prog = '''
    program P;
    uses samememb;
    type
      TA = class
        static var Cnt: Int;
        public const Lim = 20;
        type TIn = record X, Y, Z: Int; end;
        static procedure Show();
      end;
      TE = class(samememb.TA)
        static procedure K();
      end;
    static procedure TA.Show(); begin WriteLn('p ', Cnt, ' ', Lim, ' ', SizeOf(TIn)) end;
    static procedure TE.K();
    begin
      Cnt := Cnt + 100;
      WriteLn('e ', Cnt, ' ', Lim, ' ', SizeOf(TIn))
    end;
    begin
      TA.Cnt := 5;
      TA.Show();
      TE.K();
      TE.Show();
      WriteLn(TA.Cnt, ' ', samememb.TA.Cnt, ' ', TA.Lim, ' ', samememb.TA.Lim)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output,
    CompileAndRunWithUnit('samememb', UnitSrc, Prog, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('p 5 20 ' + IntToStr(3 * SizeOf(Int)) + LE +
    'e 100 10 ' + IntToStr(SizeOf(Int)) + LE +
    'u 101 10 ' + IntToStr(SizeOf(Int)) + LE +
    '5 101 20 10' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_StaticVarsOfOneName_BareInMethods;
const
  Plain = '''
    program P;
    type
      TA = class
        static var Cnt: Int;
        static var Sa: array[0..1] of Int;
        static procedure Show();
      end;
      TB = class
        static var Cnt: Int;
        static var Sa: array[0..1] of Int;
        static procedure Show();
        procedure I();
      end;
    static procedure TA.Show(); begin Cnt := 1; Sa[0] := 3; WriteLn('A ', Cnt, ' ', Sa[0]) end;
    static procedure TB.Show(); begin Cnt := 2; Sa[0] := 4; Inc(Cnt); WriteLn('B ', Cnt, ' ', Sa[0]) end;
    procedure TB.I(); begin Cnt := Cnt + 5; Sa[0] := 9; WriteLn('I ', Cnt, ' ', Sa[0]) end;
    var B: TB;
    begin
      TA.Show(); TB.Show(); WriteLn(TA.Cnt, ' ', TB.Cnt, ' ', TA.Sa[0], ' ', TB.Sa[0]);
      B := TB.Create(); B.I(); WriteLn(TA.Cnt, ' ', TB.Cnt, ' ', TA.Sa[0], ' ', TB.Sa[0])
    end.
    ''';
  Scopes = '''
    program P;
    uses generics.collections;
    type
      TProc = reference to procedure;
      TA = class
        static var N: Int;
        static var S: string;
        static procedure Run();
      end;
      TB = class(TA)
        static var N: Int;
        procedure M(S: string);
        procedure Nest();
        procedure Clo();
        static procedure Par(N: Int);
      end;
      TG<T> = class
        static var N: Int;
        procedure Bump();
      end;
      TGS = class(TG<Int>)
        procedure K();
      end;
      TC = class
        static var N: Int;
        static procedure G();
      end;
    static procedure TA.Run(); begin N := 1; S := 'a' end;
    procedure TB.M(S: string); begin N := 2; WriteLn(S, ' ', N, ' ', TA.N, ' ', TA.S) end;
    procedure TB.Nest();
      procedure In1();
      begin N := N + 10; S := S + 'x' end;
    begin In1(); WriteLn(N, ' ', S) end;
    procedure TB.Clo();
    var P: TProc;
    begin P := procedure begin N := N + 100 end; P(); WriteLn(N) end;
    static procedure TB.Par(N: Int); begin WriteLn('par ', N, ' ', TB.N) end;
    procedure TG<T>.Bump(); begin N := N + 1 end;
    procedure TGS.K(); begin N := N + 5; WriteLn('K ', N) end;
    static procedure TC.G();
    var X: TG<string>; L: TList<Int>;
    begin N := 50; X := TG<string>.Create(); X.Bump(); L := TList<Int>.Create(); L.Add(N); Inc(N); WriteLn(N, ' ', TG<string>.N, ' ', L[0]) end;
    var B: TB; GS: TGS;
    begin
      TA.Run(); B := TB.Create(); B.M('p'); B.Nest(); B.Clo(); TB.Par(7); TC.G();
      GS := TGS.Create(); GS.Bump(); GS.K();
      WriteLn(TA.N, ' ', TB.N, ' ', TC.N, ' ', TG<Int>.N, ' ', TA.S)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRun(Plain, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('A 1 3' + LE + 'B 3 4' + LE + '1 3 3 4' + LE + 'I 8 9' + LE +
    '1 8 3 9' + LE, Output);
  AssertTrue('compile+run: ' + Output, CompileAndRun(Scopes, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('p 2 1 a' + LE + '12 ax' + LE + '112' + LE + 'par 7 112' + LE +
    '51 1 50' + LE + 'K 6' + LE + '1 112 51 6 ax' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_QualifiedReceiver_KeepsItsUnit;
const
  UnitA = '''
    unit qualrecva;
    interface
    type
      TRec = record F: Int; G: Int; A: array[0..2] of Int; procedure Put(X: Int); end;
      TObj = class F: Int; procedure Say(); end;
      TA = class
        static var Cnt: Int;
        public const Lim = 10;
        static procedure Show();
        static property P: Int read Cnt write Cnt;
      end;
    var V: TRec; O: TObj; Arr: array[0..2] of Int;
    implementation
    procedure TRec.Put(X: Int); begin G := X end;
    procedure TObj.Say(); begin WriteLn('a ', F) end;
    static procedure TA.Show(); begin WriteLn('a.TA ', Cnt, ' ', Lim) end;
    initialization
      O := TObj.Create()
    end.
    ''';
  UnitB = '''
    unit qualrecvb;
    interface
    type
      TRec = record F: Int; G: Int; A: array[0..2] of Int; procedure Put(X: Int); end;
      TObj = class F: Int; procedure Say(); end;
      TA = class
        static var Cnt: Int;
        public const Lim = 20;
        static procedure Show();
        static property P: Int read Cnt write Cnt;
      end;
    var V: TRec; O: TObj; Arr: array[0..2] of Int;
    implementation
    procedure TRec.Put(X: Int); begin G := X end;
    procedure TObj.Say(); begin WriteLn('b ', F) end;
    static procedure TA.Show(); begin WriteLn('b.TA ', Cnt, ' ', Lim) end;
    initialization
      O := TObj.Create()
    end.
    ''';
  Prog = '''
    program P;
    uses qualrecva, qualrecvb;
    begin
      qualrecva.V.F := 1; qualrecvb.V.F := 2; qualrecva.O.F := 3; qualrecvb.O.F := 4; qualrecva.V.A[1] := 5; qualrecvb.V.A[1] := 6; qualrecva.Arr[1] := 7; qualrecvb.Arr[1] := 8;
      qualrecva.V.Put(9); qualrecvb.V.Put(10);
      WriteLn(qualrecva.V.F, qualrecvb.V.F, ' ', qualrecva.O.F, qualrecvb.O.F, ' ', qualrecva.V.A[1], qualrecvb.V.A[1], ' ', qualrecva.Arr[1], qualrecvb.Arr[1], ' ', qualrecva.V.G, ' ', qualrecvb.V.G);
      qualrecva.O.Say(); qualrecvb.O.Say(); Inc(qualrecva.V.F, 10); WriteLn(qualrecva.V.F, ' ', qualrecvb.V.F);
      V.F := 21; O.F := 22; Arr[0] := 23; WriteLn(qualrecvb.V.F, ' ', qualrecvb.O.F, ' ', qualrecvb.Arr[0], ' ', qualrecva.V.F);
      qualrecva.O.Free(); if qualrecva.O = nil then WriteLn('nil'); qualrecvb.O.Say();
      qualrecva.Arr[1] := qualrecva.Arr[1] + 1; WriteLn(qualrecva.Arr[1], ' ', qualrecvb.Arr[1]);
      qualrecva.TA.Cnt := 1; qualrecvb.TA.Cnt := 2;
      qualrecva.TA.Show(); qualrecvb.TA.Show();
      qualrecva.TA.P := 7; qualrecvb.TA.P := 8;
      WriteLn(qualrecva.TA.P, ' ', qualrecvb.TA.P, ' ', TA.P)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output,
    CompileAndRunWithUnits(UnitA, UnitB, Prog, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('12 34 56 78 9 10' + LE + 'a 3' + LE + 'b 4' + LE + '11 2' + LE +
    '21 22 23 11' + LE + 'nil' + LE + 'b 22' + LE + '8 8' + LE +
    'a.TA 1 10' + LE + 'b.TA 2 20' + LE + '7 8 8' + LE, Output);
end;

procedure TE2EUsesChainTests.TestRun_MemberArrayConst_TwoUnits_ColdAndWarm;
const
  UnitA = '''
    unit membarra;
    interface
    type
      TA = class
        public const Arr: array[0..1] of Int = (1, 2);
        static function Own(): Int;
      end;
      TR = record
        X: Int;
        public const Nm: array[0..1] of string = ('a0', 'a1');
      end;
    implementation
    static function TA.Own(): Int; begin Result := Arr[0] * 10 + Arr[1] end;
    end.
    ''';
  UnitB = '''
    unit membarrb;
    interface
    type
      TA = class
        public const Arr: array[0..1] of Int = (3, 4);
        static function Own(): Int;
      end;
      TR = record
        X: Int;
        public const Nm: array[0..1] of string = ('b0', 'b1');
      end;
    implementation
    static function TA.Own(): Int; begin Result := Arr[0] * 10 + Arr[1] end;
    end.
    ''';
  Prog = '''
    program P;
    uses membarra, membarrb;
    type
      TE = class(membarra.TA)
        procedure K(I: Int);
      end;
    procedure TE.K(I: Int); begin WriteLn(Arr[0], ' ', Arr[I]) end;
    var
      E: TE;
      T: membarra.TA;
      R: membarra.TR;
      I: Int;
    begin
      I := 1;
      WriteLn(membarra.TA.Arr[1], ' ', membarrb.TA.Arr[1], ' ', TA.Arr[I]);
      WriteLn(membarra.TR.Nm[0], ' ', membarrb.TR.Nm[I], ' ', R.Nm[I]);
      WriteLn(membarra.TA.Own(), ' ', membarrb.TA.Own());
      E := TE.Create();
      E.K(1);
      T := membarra.TA.Create();
      WriteLn(T.Arr[I])
    end.
    ''';
  Expected = '2 4 4' + LE + 'a0 b1 a1' + LE + '12 34' + LE + '1 2' + LE +
    '2' + LE;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnits(UnitA, UnitB, Prog, Output, RCode));
  AssertEquals('cold', Expected, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(Prog, Output, RCode));
  AssertEquals('warm', Expected, Output);
end;

procedure TE2EUsesChainTests.TestRun_QualifiedConstNames_ColdAndWarm;
const
  UnitA = '''
    unit qualca;
    interface
    type
      TEn = (eA, eB, dup);
      TOther = (xA, dup, xC);
      TSh = TOther.dup..TOther.xC;
      TQual = TEn.eB..TEn.dup;
      TLow = dup..xC;
    const
      K = TEn.dup;
      H: TOther = dup;
      F = 1.5;
      AC: array[0..2] of TOther = (TOther.xC, dup, xA);
      AF: array[0..2] of Float64 = (F, 2, -0.5);
    var
      GA: array[0..2] of TEn = (eB, TEn.dup, eA);
      GB: array[0..1] of Boolean = (True, False);
    type
      TC = class
      const
        M = 7;
        S = 'str';
        CA: array[0..2] of Int32 = (M, $10, 3);
        CE: array[0..1] of TOther = (dup, xC);
      public
        static function D(X: TOther = dup; Y: TEn = TEn.dup; Z: Int32 = TC.M): Int32;
      end;
    implementation
    static function TC.D(X: TOther; Y: TEn; Z: Int32): Int32;
    begin
      Result := Ord(X) * 100 + Ord(Y) * 10 + Z
    end;
    end.
    ''';
  UnitB = '''
    unit qualcb;
    interface
    implementation
    end.
    ''';
  Prog = '''
    program P;
    uses qualca, qualcb;
    const
      Q = qualca.TEn.dup;
      R = qualca.TC.M;
      U = qualca.K;
      S2 = TC.S + '!';
      A2: array[0..1] of string = (TC.S, 'TC.S');
      A3: array[0..1] of Int32 = (TC.M, TC.M or 8);
      A4: array[0..1] of Float64 = (qualca.F, TC.M);
    var
      T: TSh;
      A: array[TOther.xA..TOther.xC] of Int32;
      B: array[TLow] of Int32;
    begin
      WriteLn(Ord(Q), R, Ord(U), S2, ' ', A2[0], A2[1], ' ', A3[0], ' ', A3[1]);
      WriteLn(A4[0] = 1.5, A4[1] = 7, AF[0] = 1.5, AF[1] = 2, AF[2] = -0.5);
      WriteLn(Ord(K), Ord(H), ' ', Ord(AC[0]), Ord(AC[1]), Ord(AC[2]));
      WriteLn(Ord(GA[0]), Ord(GA[1]), Ord(GA[2]), ' ', GB[0], GB[1]);
      WriteLn(TC.CA[0], ' ', TC.CA[1], ' ', TC.CA[2], ' ', Ord(TC.CE[0]), Ord(TC.CE[1]));
      WriteLn(TC.D(), ' ', TC.D(xC));
      WriteLn(Low(A), High(A), ' ', Low(B), High(B), ' ', Ord(High(TQual)));
      T := TOther.dup;
      WriteLn(Ord(T))
    end.
    ''';
  Expected = '272str! strTC.S 7 15' + LE + 'TrueTrueTrueTrueTrue' + LE +
    '21 210' + LE + '120 TrueFalse' + LE + '7 16 3 12' + LE + '127 227' + LE +
    '02 12 2' + LE + '1' + LE;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnits(UnitA, UnitB, Prog, Output, RCode));
  AssertEquals('cold', Expected, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(Prog, Output, RCode));
  AssertEquals('warm', Expected, Output);
end;

procedure TE2EUsesChainTests.TestRun_EnumIndexedArrays_ColdAndWarm;
const
  UnitA = '''
    unit enidxa;
    interface
    type
      TEn = (eA, eB, dup);
      TOther = (xA, dup, xC);
      TSub = eB..dup;
      TAE = array[TEn] of Int32;
      TAO = array[TOther] of Int32;
      TPlain = array[0..2] of Int32;
      TGrid = array[TEn, TOther] of Int32;
      TRec = record A: TAE; N: array[TSub] of string; G: TGrid; end;
      PAE = ^TAE;
      TFn = function(const X: TAE): Int32;
      TBox<T> = class F: T; procedure Put(const V: T); function Get: T; end;
      TC = class
      const
        CA: array[TEn] of Int32 = (1, 2, 3);
        CS: array[TOther.dup..TOther.xC] of string = ('p', 'q');
      public
        F: array[TEn] of Int32;
        static var SV: array[TOther] of Int32;
        procedure Go(O: Int32);
        function GetA: TAE;
        property PA: TAE read GetA;
        property PF: TAE read F write F;
      end;
    const
      KA: array[TEn] of string = ('a', 'b', 'd');
      KM: array[TEn, 0..1] of Int32 = ((1, 2), (3, 4), (5, 6));
      KR: array[eA..eB] of Int32 = (7, 8);
    var
      V: array[TEn] of Int32;
      D: array of TAE;
    function Sum(const X: TAE): Int32;
    function SumO(X: TAO): Int32;
    procedure Fill(var X: TPlain);
    function Ret: TAE;
    implementation
    procedure TBox<T>.Put(const V: T); begin F := V end;
    function TBox<T>.Get: T; begin Result := F end;
    function TC.GetA: TAE; begin Result := F end;
    procedure TC.Go(O: Int32); begin F[dup] := O; SV[dup] := F[dup] + CA[dup]; SV[xC] := PA[dup] + PF[eA]; end;
    function Sum(const X: TAE): Int32; begin Result := X[eA] + X[eB] + X[dup] end;
    function SumO(X: TAO): Int32; begin Result := X[xA] + X[dup] + X[xC] end;
    procedure Fill(var X: TPlain); begin X[0] := 1; X[1] := 2; X[2] := 3 end;
    function Ret: TAE; begin Fill(Result) end;
    end.
    ''';
  UnitB = '''
    unit enidxb;
    interface
    implementation
    end.
    ''';
  Prog = '''
    program Enidx;
    uses enidxa, enidxb, Generics.Collections;
    type TL = array[TEn] of array[Boolean] of Int32;
    var E: TEn; S: TSub; I: Int32; A: TAE; O: TAO; P: TPlain; R: TRec; G: TGrid; C: TC; Q: PAE; FN: TFn;
      BX: TBox<TAE>; BP: TBox<TPlain>; L: TList<TAE>; DD: array of array[TEn] of Int32; N: TL;
      Dt: TDictionary<string, TAE>; EO: TOther;
    function Loc: Int32;
    var LA: array[TEn] of Int32;
      procedure Inner; begin LA[dup] := 9; LA[eA] := LA[dup] end;
    begin LA[eB] := 1; Inner(); Result := Sum(LA) end;
    begin
      Fill(A); O := A; P := O; WriteLn(Sum(A), Sum(O), SumO(A), Sum(P), Sum(Ret()), Ret()[dup]);
      for E := eA to dup do V[E] := Ord(E) * 2;
      for EO := xA to xC do O[EO] := Ord(EO); S := dup; I := 1; E := eB;
      WriteLn(V[dup], V[eB], V[I], V[S], V[1], O[dup], O[xC], ' ', KA[dup], KA[E], KM[dup, 1], KR[eB]);
      R.A := V; R.N[dup] := 'n'; R.N[S] := R.N[dup] + 'm'; R.G[dup, dup] := 5; R.G[eA][xC] := 6; G := R.G;
      WriteLn(R.A[dup], R.N[dup], G[dup, dup], G[dup][dup], G[eA, xC], Length(G), High(R.N), SizeOf(TGrid));
      C := TC.Create(); C.Go(4); C.F[eB] := 8; C.PF[eA] := 2;
      WriteLn(C.F[dup], TC.SV[dup], TC.SV[xC], C.CA[dup], TC.CA[dup], TC.CS[dup], TC.CS[xC], C.PA[eB], C.PF[eA]);
      Q := @A; Q^[dup] := 11; FN := @Sum; WriteLn(A[dup], Q^[dup], ' ', FN(A));
      BX := TBox<TAE>.Create(); BX.Put(A); BX.Put(O); BP := TBox<TPlain>.Create(); BP.Put(A);
      WriteLn(BX.Get()[TEn.dup], ' ', BX.F[TEn.dup], ' ', BP.F[2]);
      L := TList<TAE>.Create(); L.Add(A); L.Add(V); A := L[1]; WriteLn(A[dup], L[0][TEn.dup]);
      SetLength(D, 2); D[1][dup] := 3; SetLength(DD, 1); DD[0][dup] := D[1][dup]; DD := D; WriteLn(DD[1][dup], ' ', Loc());
      N[dup][True] := 4; WriteLn(N[dup, True]);
      Dt := TDictionary<string, TAE>.Create(); Dt.Add('k', V); WriteLn(Dt['k'][TEn.dup]);
    end.
    ''';
  Expected = '666663' + LE +
    '4224212 db68' + LE +
    '4nm5563236' + LE +
    '47433pq82' + LE +
    '1111 14' + LE +
    '2 2 11' + LE +
    '411' + LE +
    '3 19' + LE +
    '4' + LE +
    '4' + LE;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnits(UnitA, UnitB, Prog, Output, RCode));
  AssertEquals('cold', Expected, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(Prog, Output, RCode));
  AssertEquals('warm', Expected, Output);
end;

procedure TE2EUsesChainTests.TestRun_ImportedSetConst_ColdAndWarm;
const
  UnitHead = '''
    unit setca;
    interface
    type
      TEn = (eA, eB, eC);
      TJ = (
    ''';
  UnitTail = '''
      );
      TJSet = set of TJ;
    const
      SU = [eB..eC];
      JT: TJSet = [j3, j69];
      JU = [j2, j65];
    implementation
    end.
    ''';
  UnitB = '''
    unit setcb;
    interface
    implementation
    end.
    ''';
  Prog = '''
    program P;
    uses setca, setcb;
    var
      V: set of TEn;
      J: TJSet;
    begin
      V := SU;
      J := JT;
      WriteLn(eB in SU, eA in SU, eC in V);
      WriteLn(j3 in JT, j4 in JT, j69 in J, j2 in JU, j65 in JU, j66 in JU)
    end.
    ''';
  Expected = 'TrueFalseTrue' + LE + 'TrueFalseTrueTrueTrueFalse' + LE;
var Output, Members: string; RCode, I: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Members := 'j0';
  for I := 1 to 69 do
    Members := Members + ', j' + IntToStr(I);
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnits(UnitHead + Members + #10 + UnitTail, UnitB, Prog,
      Output, RCode));
  AssertEquals('cold', Expected, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(Prog, Output, RCode));
  AssertEquals('warm', Expected, Output);
end;

procedure TE2EUsesChainTests.TestRun_GenericMethod_SameNamedTypes_ColdAndWarm;
const
  UnitA = '''
    unit gma;
    interface
    type
      TA = class
        Tag: string;
        function G<T>(const A: T): T;
        static function S<T>(const A: T): string;
      end;
      TR = record
        X: Int;
        function G<T>(const A: T): string;
      end;
    function UseA(): string;
    implementation
    function TA.G<T>(const A: T): T; begin Tag := Tag + 'a'; Result := A end;
    static function TA.S<T>(const A: T): string; begin Result := 'S' + 'a' end;
    function TR.G<T>(const A: T): string; begin Result := 'R' + 'a' end;
    function UseA(): string;
    var O: TA;
    begin O := TA.Create(); O.G<Int>(1); Result := O.Tag + TA.S<Int>(1) end;
    end.
    ''';
  UnitB = '''
    unit gmb;
    interface
    type
      TA = class
        Tag: string;
        function G<T>(const A: T): T;
        static function S<T>(const A: T): string;
      end;
      TR = record
        X: Int;
        function G<T>(const A: T): string;
      end;
    function UseB(): string;
    implementation
    function TA.G<T>(const A: T): T; begin Tag := Tag + 'b'; Result := A end;
    static function TA.S<T>(const A: T): string; begin Result := 'S' + 'b' end;
    function TR.G<T>(const A: T): string; begin Result := 'R' + 'b' end;
    function UseB(): string;
    var O: TA;
    begin O := TA.Create(); O.G<Int>(1); Result := O.Tag + TA.S<Int>(1) end;
    end.
    ''';
  Prog = '''
    program P;
    uses gma, gmb;
    type
      TA = class
        Tag: string;
        function G<T>(const A: T): T;
      end;
      TSub = class(gma.TA) end;
    function TA.G<T>(const A: T): T; begin Tag := Tag + 'p'; Result := A end;
    var
      O: TA;
      A: gma.TA;
      B: gmb.TA;
      S: TSub;
      RA: gma.TR;
      RB: gmb.TR;
    begin
      O := TA.Create(); A := gma.TA.Create(); B := gmb.TA.Create(); S := TSub.Create();
      WriteLn(O.G<Int>(1) + A.G<Int>(2) + B.G<Int>(3));
      S.G<Int>(4); S.G<string>('x');
      WriteLn(O.Tag, ' ', A.Tag, ' ', B.Tag, ' ', S.Tag);
      WriteLn(RA.G<Int>(1), ' ', RB.G<Int>(1));
      WriteLn(gma.TA.S<Int>(1), ' ', gmb.TA.S<Int>(1));
      WriteLn(UseA(), ' ', UseB())
    end.
    ''';
  Expected = '6' + LE + 'p a b aa' + LE + 'Ra Rb' + LE + 'Sa Sb' + LE +
    'aSa bSb' + LE;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnits(UnitA, UnitB, Prog, Output, RCode));
  AssertEquals('cold', Expected, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(Prog, Output, RCode));
  AssertEquals('warm', Expected, Output);
end;

initialization
  RegisterTest(TE2EUsesChainTests);

end.
