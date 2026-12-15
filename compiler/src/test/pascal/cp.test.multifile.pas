{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.multifile;

{ Tests for multi-file compilation: TUnitLoader (search, cycle detection,
  dependency ordering), TSemanticAnalyser.AnalyseUnitForExport (cross-unit
  symbol visibility), and combined code generation via AppendUnit/AppendProgram. }

interface

uses
  Classes, SysUtils, Contnrs, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic,
  uUnitLoader;

type
  TMultifileTests = class(TTestCase)
  private
    FTmpDir: string;
    procedure WriteUnit(const AName, ASrc: string);
    function  MakeSearchPaths: TStringList;
    function  ParseProg(const ASrc: string): TProgram;
    function  ParseUnitSrc(const ASrc: string): TUnit;
    { Analyse AUnitSrcs (in dependency order) then AProgSrc in one analyser.
      Returns '' when analysis succeeds, else the semantic error message. }
    function  AnalyseUnitsAndProg(const AUnitSrcs: array of string;
                                  const AProgSrc: string): string;
  protected
    procedure SetUp; override;
    procedure TearDown; override;
  published
    { ------------------------------------------------------------------ }
    { TUnitLoader                                                          }
    { ------------------------------------------------------------------ }
    procedure TestUnitLoader_LocatesUnitInSearchPath;
    procedure TestUnitLoader_RaisesOnMissingUnit;
    procedure TestUnitLoader_DetectsCycle;
    procedure TestUnitLoader_ImplSectionBackEdge_Tolerated;
    procedure TestUnitLoader_DependencyOrder;
    { GH #264: a unit compiled as the top level (--source unit.pas) whose
      implementation uses a unit that interface-uses it back.  The root is
      already parsed, so the back-edge must not load it a second time from
      the search path as a dependency. }
    procedure TestUnitLoader_LoadAllForRoot_BackEdgeDoesNotReloadRoot;
    { GH #264: CycA's implementation uses CycB, and CycB's interface uses
      CycA's type.  No whole-unit order works; analysing CycA's interface,
      then CycB, then CycA's implementation does -- and a whole-unit order
      reports the unknown type, as it did before the phases existed. }
    procedure TestSemanticAnalyser_ImplUseCycle_PhasedOrderResolves;
    procedure TestSemanticAnalyser_ImplUseCycle_WholeUnitOrderFails;
    { BUG-20261113-impl-type-impl-const-bound: a type declared in a unit's
      implementation section sizes itself on a constant of that section
      (array[0..N - 1], array[0..N], a named array type); a const that needs
      the section's types still resolves after them; and an unresolvable bound
      reports the type declaration's position, not line 0. }
    procedure TestSemanticAnalyser_ImplTypeSizedOnImplConst;
    procedure TestSemanticAnalyser_ImplConstAfterImplTypes;
    procedure TestSemanticAnalyser_ImplTypeBadBound_ReportsDeclPosition;
    { ------------------------------------------------------------------ }
    { AnalyseUnitForExport                                                 }
    { ------------------------------------------------------------------ }
    procedure TestSemanticAnalyser_ExportedTypeVisibleInProgram;
    procedure TestSemanticAnalyser_ExportedFuncVisibleInProgram;
    { Flat-merge of units that each privately bind the same external C symbol,
      or bind to a real RTL function — must not raise a false
      "ambiguous overload" / "duplicate identifier" (bugs.txt: runtime module
      library compile failed). }
    procedure TestSemanticAnalyser_DuplicateExternalBindingTolerated;
    procedure TestSemanticAnalyser_ExternalBindingToRealFuncTolerated;
    procedure TestSemanticAnalyser_PrivateImplProcsPerUnitNotAmbiguous;
    { A used unit privately binds an external C symbol in its IMPLEMENTATION
      section; the program then declares its OWN binding of the same name.
      The program's declaration must define a callable symbol.  It used to be
      swallowed: the program's forward/impl pairing searched FProcIndex — which
      is global across every compiled unit — without restricting the match to
      the current compilation, so the unit's private, body-less external entry
      looked like a forward declaration the program was implementing.  The
      program's own declaration was then skipped rather than defined, and the
      call reported "Undeclared function".  The unit-to-unit half of this was
      already fixed in AnalyseUnit; this is the program half.  Real-world bite:
      any program that binds a libc symbol async.io also binds privately (e.g.
      getsockopt) failed to compile. }
    procedure TestSemanticAnalyser_ProgramExternalShadowsUnitPrivateExternal;
    { A routine private to one unit's implementation, named like a System
      routine (RemoveDir), hides nothing from another unit or the program:
      there the call is the System routine's
      (BUG-20261128-impl-routine-leaks-into-other-units). }
    procedure TestSemanticAnalyser_ImplPrivateRoutineHidesNoBuiltinElsewhere;
    { A unit exporting a procedure and a function in one overload set, in
      either order: the program's call in an expression is the function,
      bare and unit-qualified (BUG-20261128-mixed-overload-proc-func). }
    procedure TestSemanticAnalyser_UnitMixedProcFuncOverloads_EitherOrder;
    { ------------------------------------------------------------------ }
    { Uses-clause visibility (GH #248)                                     }
    { ------------------------------------------------------------------ }
    { A program sees only the units in its own uses clause.  A type, const,
      routine or variable of a unit that is merely used BY a used unit is not
      visible, bare or unit-qualified -- the same rule FPC and Delphi apply.
      Blaise resolved them through the flat global symbol table. }
    procedure TestUsesVisibility_TransitiveTypeRejected;
    procedure TestUsesVisibility_TransitiveQualifiedTypeRejected;
    { A classic name hidden in ClassicPascalTypes gets the D11 hint alone, which
      already names the unit; one hidden in any other unit gets the unit hint
      alone, as the D11 advice to add ClassicPascalTypes would mislead. }
    procedure TestUsesVisibility_HiddenClassicName_OneHint;
    procedure TestUsesVisibility_HiddenClassicNameElsewhere_UnitHint;
    procedure TestUsesVisibility_TransitiveRoutineRejected;
    procedure TestUsesVisibility_TransitiveConstRejected;
    { ...and as a generic type argument. }
    procedure TestUsesVisibility_TransitiveTypeArgRejected;
    { A generic instance first written in a unit's implementation section
      (there TBox<Int>, a field of an impl-section class) is shared by every
      unit that later writes the same spelling.  It was marked private to
      that unit, so the next unit could not find it, instantiated it again
      and could not register the copy under the taken name: the copy's own
      method returning TBox<T> instantiated it again, without end, until the
      compiler's stack overflowed. }
    procedure TestUsesVisibility_ImplSectionGenericInstanceShared;
    { An anonymous structural type ('array of Int64', 'array[0..1] of
      Int64', '^Int64') first written in a unit's implementation section is
      interned under its spelling, shared by every unit that later writes it.
      It was marked private to that unit, so a later unit could not find it
      and could not register its own copy under the taken name: each of its
      uses built a fresh descriptor, and assigning one to another failed with
      "expected 'array of Int64' but got 'array of Int64'". }
    procedure TestUsesVisibility_ImplSectionAnonArrayTypeShared;
    procedure TestUsesVisibility_ImplUsesNotReExported;
    { A unit's implementation-section uses are visible to that unit's own
      implementation. }
    procedure TestUsesVisibility_ImplUsesVisibleInImplementation;
    { A transitive unit's type may still be USED without being named: through
      a variable, a function result, or an inherited member. }
    procedure TestUsesVisibility_TransitiveTypeReachedThroughValues;
    procedure TestUsesVisibility_InheritedFromTransitiveClass;
    { A generic body resolves names in its DECLARING unit's uses, so a
      consumer need not use those units itself. }
    procedure TestUsesVisibility_GenericBodySeesDeclaringUnitUses;
    procedure TestUsesVisibility_GenericFuncBodySeesDeclaringUnitUses;
    { ...and so does an anonymous method inside a generic body, whose body is
      analysed later, after the instantiation's view of the declaring unit
      has closed (BUG-20261119-warm-cache-generic-type-uses). }
    procedure TestUsesVisibility_GenericClosureBodySeesDeclaringUnitUses;
    { ...while the consumer's own type arguments still resolve. }
    procedure TestUsesVisibility_GenericOverConsumerType;
    { A default argument names a constant of a unit its DECLARING unit uses;
      a call that omits it resolves the constant there, so the caller need
      not use that unit (BUG-20261214-default-param-caller-scope): for a
      routine, a method, an interface method and a negated constant. }
    procedure TestUsesVisibility_DefaultArgFromDeclaringUnitUses;
    { An enum member is visible only where its unit is: another unit that
      merely loaded the enum's unit (even in an implementation uses) must
      not add its members to this unit's candidates
      (BUG-20261215-enum-member-unit-leak). }
    procedure TestUsesVisibility_EnumMemberFromUnusedUnit_NotACandidate;
    procedure TestUsesVisibility_EnumMemberFromUnusedUnit_Undeclared;
    { ...but where the expected type names the enum (a parameter of that
      type), its member resolves even from a unit this one does not use. }
    procedure TestUsesVisibility_EnumMemberFromUnusedUnit_TypedContext;
    { A loaded unit that declares its own PInteger takes the flat slot; a
      program that does not use it still gets System's PInteger, and one that
      does gets the unit's. }
    procedure TestUsesVisibility_UnitShadowsSystemPointerAlias;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                              }
{ ------------------------------------------------------------------ }

procedure TMultifileTests.SetUp;
begin
  FTmpDir := GetTempDir() + 'blaise_mf_' + IntToStr(GetProcessID());
  ForceDirectories(FTmpDir);
end;

procedure TMultifileTests.TearDown;
begin
  { Temp .pas files are left; just attempt to remove the dir. }
  RemoveDir(FTmpDir);
end;

procedure TMultifileTests.WriteUnit(const AName, ASrc: string);
var
  F: TStringList;
begin
  F := TStringList.Create();
  try
    F.Text := ASrc;
    F.SaveToFile(FTmpDir + '/' + AName + '.pas');
  finally
    F.Free();
  end;
end;

function TMultifileTests.MakeSearchPaths: TStringList;
begin
  Result := TStringList.Create();
  Result.Add(FTmpDir);
end;

function TMultifileTests.ParseProg(const ASrc: string): TProgram;
var
  L: TLexer;
  P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free();
    L.Free();
  end;
end;

function TMultifileTests.ParseUnitSrc(const ASrc: string): TUnit;
var
  L: TLexer;
  P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.ParseUnit();
  finally
    P.Free();
    L.Free();
  end;
end;

function TMultifileTests.AnalyseUnitsAndProg(const AUnitSrcs: array of string;
                                             const AProgSrc: string): string;
var
  Units: TObjectList;
  Prog:  TProgram;
  SA:    TSemanticAnalyser;
  I:     Int;
begin
  Result := '';
  Units := TObjectList.Create(True);
  Prog  := nil;
  SA    := TSemanticAnalyser.Create();
  try
    try
      for I := 0 to High(AUnitSrcs) do
      begin
        Units.Add(ParseUnitSrc(AUnitSrcs[I]));
        SA.AnalyseUnitForExport(TUnit(Units.Items[Units.Count - 1]));
      end;
      Prog := ParseProg(AProgSrc);
      SA.Analyse(Prog);
    except
      on E: ESemanticError do
        Result := E.Message;
    end;
  finally
    SA.Free();
    Prog.Free();
    Units.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ TUnitLoader tests                                                    }
{ ------------------------------------------------------------------ }

const
  { GH #264 fixture: an implementation-use cycle in which each side uses a
    symbol of the other. }
  CycASrc = '''
    unit CycA;
    interface
    type
      TColour = (cRed, cGreen);
    function Describe(): string;
    implementation
    uses CycB;
    function Describe(): string;
    var
      T: TTrouble;
    begin
      T := TTrouble.Create();
      Result := T.Name();
    end;
    end.
    ''';
  CycBSrc = '''
    unit CycB;
    interface
    uses CycA;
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

procedure TMultifileTests.TestUnitLoader_LocatesUnitInSearchPath;
const
  Src =
    '''
        unit MathUtils;
        interface
        function Add(A, B: Int): Int;
        implementation
        function Add(A, B: Int): Int;
        begin
          Result := A + B
        end;
        end.
        ''';
var
  Paths:  TStringList;
  Loader: TUnitLoader;
  Names:  TStringList;
  Units:  TObjectList;
begin
  WriteUnit('MathUtils', Src);

  Paths  := MakeSearchPaths();
  Loader := TUnitLoader.Create(Paths);
  Names  := TStringList.Create();
  try
    Names.Add('MathUtils');
    Units := Loader.LoadAll(Names);
    try
      AssertEquals('one unit loaded', 1, Units.Count);
      AssertEquals('unit name', 'MathUtils', TUnit(Units.Items[0]).Name);
    finally
      Units.Free();
    end;
  finally
    Names.Free();
    Loader.Free();
    Paths.Free();
  end;
end;

procedure TMultifileTests.TestUnitLoader_RaisesOnMissingUnit;
var
  Paths:  TStringList;
  Loader: TUnitLoader;
  Names:  TStringList;
  Units:  TObjectList;
begin
  Paths  := MakeSearchPaths();
  Loader := TUnitLoader.Create(Paths);
  Names  := TStringList.Create();
  try
    Names.Add('NoSuchUnit');
    try
      Units := Loader.LoadAll(Names);
      Units.Free();
      Fail('Expected EUnitNotFound');
    except
      on E: EUnitNotFound do ;  { expected }
    end;
  finally
    Names.Free();
    Loader.Free();
    Paths.Free();
  end;
end;

procedure TMultifileTests.TestUnitLoader_DetectsCycle;
const
  SrcA =
    '''
        unit CycleA;
        interface
        uses CycleB;
        implementation
        end.
        ''';
  SrcB =
    '''
        unit CycleB;
        interface
        uses CycleA;
        implementation
        end.
        ''';
var
  Paths:  TStringList;
  Loader: TUnitLoader;
  Names:  TStringList;
  Units:  TObjectList;
begin
  WriteUnit('CycleA', SrcA);
  WriteUnit('CycleB', SrcB);

  Paths  := MakeSearchPaths();
  Loader := TUnitLoader.Create(Paths);
  Names  := TStringList.Create();
  try
    Names.Add('CycleA');
    try
      Units := Loader.LoadAll(Names);
      Units.Free();
      Fail('Expected ECircularDependency');
    except
      on E: ECircularDependency do ;  { expected }
    end;
  finally
    Names.Free();
    Loader.Free();
    Paths.Free();
  end;
end;

procedure TMultifileTests.TestUnitLoader_ImplSectionBackEdge_Tolerated;
const
  { BackA's INTERFACE uses BackB; BackB's IMPLEMENTATION uses BackA.  This is a
    legal Object Pascal arrangement — interfaces are compiled before bodies, so
    BackB's body may name BackA even though BackA's interface (transitively)
    needs BackB.  It must load without an ECircularDependency, unlike the
    interface↔interface cycle above. }
  SrcA =
    '''
        unit BackA;
        interface
        uses BackB;
        implementation
        end.
        ''';
  SrcB =
    '''
        unit BackB;
        interface
        implementation
        uses BackA;
        end.
        ''';
var
  Paths:  TStringList;
  Loader: TUnitLoader;
  Names:  TStringList;
  Units:  TObjectList;
begin
  WriteUnit('BackA', SrcA);
  WriteUnit('BackB', SrcB);

  Paths  := MakeSearchPaths();
  Loader := TUnitLoader.Create(Paths);
  Names  := TStringList.Create();
  try
    Names.Add('BackA');
    { Must NOT raise — the back-edge is through an implementation-section use. }
    Units := Loader.LoadAll(Names);
    try
      AssertEquals('both units loaded', 2, Units.Count);
    finally
      Units.Free();
    end;
  finally
    Names.Free();
    Loader.Free();
    Paths.Free();
  end;
end;

procedure TMultifileTests.TestUnitLoader_DependencyOrder;
const
  SrcC =
    '''
        unit DepC;
        interface
        implementation
        end.
        ''';
  SrcB =
    '''
        unit DepB;
        interface
        uses DepC;
        implementation
        end.
        ''';
  SrcA =
    '''
        unit DepA;
        interface
        uses DepB;
        implementation
        end.
        ''';
var
  Paths:  TStringList;
  Loader: TUnitLoader;
  Names:  TStringList;
  Units:  TObjectList;
begin
  WriteUnit('DepC', SrcC);
  WriteUnit('DepB', SrcB);
  WriteUnit('DepA', SrcA);

  Paths  := MakeSearchPaths();
  Loader := TUnitLoader.Create(Paths);
  Names  := TStringList.Create();
  try
    Names.Add('DepA');
    Units := Loader.LoadAll(Names);
    try
      AssertEquals('three units loaded', 3, Units.Count);
      AssertEquals('first is leaf DepC', 'DepC', TUnit(Units.Items[0]).Name);
      AssertEquals('second is DepB',     'DepB', TUnit(Units.Items[1]).Name);
      AssertEquals('third is DepA',      'DepA', TUnit(Units.Items[2]).Name);
    finally
      Units.Free();
    end;
  finally
    Names.Free();
    Loader.Free();
    Paths.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ AnalyseUnitForExport tests                                           }
{ ------------------------------------------------------------------ }

procedure TMultifileTests.TestSemanticAnalyser_ExportedTypeVisibleInProgram;
const
  UnitSrc =
    '''
        unit Shapes;
        interface
        type
          TPoint = record
            X: Int;
            Y: Int;
          end;
        implementation
        end.
        ''';
  ProgSrc =
    '''
        program TestP;
        uses Shapes;
        var p: TPoint;
        begin
          p.X := 1
        end.
        ''';
var
  U:    TUnit;
  Prog: TProgram;
  SA:   TSemanticAnalyser;
begin
  U    := ParseUnitSrc(UnitSrc);
  Prog := ParseProg(ProgSrc);
  SA   := TSemanticAnalyser.Create();
  try
    SA.AnalyseUnitForExport(U);
    { If TPoint is not in global scope, Analyse will raise ESemanticError }
    SA.Analyse(Prog);
    AssertNotNull('prog analysed', Prog.SymbolTable);
  finally
    SA.Free();
    Prog.Free();
    U.Free();
  end;
end;

procedure TMultifileTests.TestSemanticAnalyser_ExportedFuncVisibleInProgram;
const
  UnitSrc =
    '''
        unit MathU;
        interface
        function Add(A, B: Int): Int;
        implementation
        function Add(A, B: Int): Int;
        begin
          Result := A + B
        end;
        end.
        ''';
  ProgSrc =
    '''
        program TestP;
        uses MathU;
        var r: Int;
        begin
          r := Add(1, 2)
        end.
        ''';
var
  U:    TUnit;
  Prog: TProgram;
  SA:   TSemanticAnalyser;
begin
  U    := ParseUnitSrc(UnitSrc);
  Prog := ParseProg(ProgSrc);
  SA   := TSemanticAnalyser.Create();
  try
    SA.AnalyseUnitForExport(U);
    SA.Analyse(Prog);
    AssertNotNull('prog analysed', Prog.SymbolTable);
  finally
    SA.Free();
    Prog.Free();
    U.Free();
  end;
end;

procedure TMultifileTests.TestSemanticAnalyser_DuplicateExternalBindingTolerated;
const
  { Two units each declare the SAME parameterless external C binding in their
    implementation section and call it.  In the flat-merge both land in the
    one global overload group; they denote ONE function and must collapse. }
  UnitASrc =
    '''
        unit AltA;
        interface
        procedure DoA;
        implementation
        procedure ext_abort; external name 'abort';
        procedure DoA;
        begin
          ext_abort()
        end;
        end.
        ''';
  UnitBSrc =
    '''
        unit AltB;
        interface
        procedure DoB;
        implementation
        procedure ext_abort; external name 'abort';
        procedure DoB;
        begin
          ext_abort()
        end;
        end.
        ''';
  ProgSrc =
    '''
        program TestP;
        uses AltA, AltB;
        begin
          DoA(); DoB()
        end.
        ''';
var
  UA, UB: TUnit;
  Prog:   TProgram;
  SA:     TSemanticAnalyser;
begin
  UA   := ParseUnitSrc(UnitASrc);
  UB   := ParseUnitSrc(UnitBSrc);
  Prog := ParseProg(ProgSrc);
  SA   := TSemanticAnalyser.Create();
  try
    SA.AnalyseUnitForExport(UA);
    SA.AnalyseUnitForExport(UB);
    SA.Analyse(Prog);
    AssertNotNull('prog analysed without ambiguity', Prog.SymbolTable);
  finally
    SA.Free();
    Prog.Free();
    UB.Free();
    UA.Free();
  end;
end;

procedure TMultifileTests.TestSemanticAnalyser_ExternalBindingToRealFuncTolerated;
const
  { An unmangled RTL-style unit (blaise_*) exports a real function whose link
    symbol is its bare name; a second unit binds to it via `external name`.
    The flat-merge sees one real def + one external binding for the same link
    symbol — must not be a duplicate identifier nor an ambiguous overload. }
  MemSrc =
    '''
        unit blaise_testmem;
        interface
        function _TestGetMem(Size: Int): Pointer;
        implementation
        function _TestGetMem(Size: Int): Pointer;
        begin
          Result := nil
        end;
        end.
        ''';
  UseSrc =
    '''
        unit UserU;
        interface
        function GrabMem: Pointer;
        implementation
        function _TestGetMem(Size: Int32): Pointer; external name '_TestGetMem';
        function GrabMem: Pointer;
        begin
          Result := _TestGetMem(8)
        end;
        end.
        ''';
  ProgSrc =
    '''
        program TestP;
        uses blaise_testmem, UserU;
        var p: Pointer;
        begin
          p := GrabMem()
        end.
        ''';
var
  UM, UU: TUnit;
  Prog:   TProgram;
  SA:     TSemanticAnalyser;
begin
  UM   := ParseUnitSrc(MemSrc);
  UU   := ParseUnitSrc(UseSrc);
  Prog := ParseProg(ProgSrc);
  SA   := TSemanticAnalyser.Create();
  try
    SA.AnalyseUnitForExport(UM);
    SA.AnalyseUnitForExport(UU);
    SA.Analyse(Prog);
    AssertNotNull('prog analysed: external binding to real func', Prog.SymbolTable);
  finally
    SA.Free();
    Prog.Free();
    UU.Free();
    UM.Free();
  end;
end;

procedure TMultifileTests.TestSemanticAnalyser_PrivateImplProcsPerUnitNotAmbiguous;
const
  { Two units each declare a PRIVATE (implementation-only, non-external) helper
    of the same name and call it.  Each unit's call must bind to its own copy;
    the other unit's private helper is not a visible competing candidate. }
  UnitASrc =
    '''
        unit PrivA;
        interface
        function GoA: Int;
        implementation
        function Helper(X: Int): Int;
        begin
          Result := X + 1
        end;
        function GoA: Int;
        begin
          Result := Helper(10)
        end;
        end.
        ''';
  UnitBSrc =
    '''
        unit PrivB;
        interface
        function GoB: Int;
        implementation
        function Helper(X: Int): Int;
        begin
          Result := X + 2
        end;
        function GoB: Int;
        begin
          Result := Helper(20)
        end;
        end.
        ''';
  ProgSrc =
    '''
        program TestP;
        uses PrivA, PrivB;
        var r: Int;
        begin
          r := GoA() + GoB()
        end.
        ''';
var
  UA, UB: TUnit;
  Prog:   TProgram;
  SA:     TSemanticAnalyser;
begin
  UA   := ParseUnitSrc(UnitASrc);
  UB   := ParseUnitSrc(UnitBSrc);
  Prog := ParseProg(ProgSrc);
  SA   := TSemanticAnalyser.Create();
  try
    SA.AnalyseUnitForExport(UA);
    SA.AnalyseUnitForExport(UB);
    SA.Analyse(Prog);
    AssertNotNull('prog analysed: per-unit private helpers', Prog.SymbolTable);
  finally
    SA.Free();
    Prog.Free();
    UB.Free();
    UA.Free();
  end;
end;

procedure TMultifileTests.TestSemanticAnalyser_ImplPrivateRoutineHidesNoBuiltinElsewhere;
const
  UnitASrc = '''
    unit PrivBltA;
    interface
    procedure A();
    implementation
    procedure RemoveDir(const ADir: string);
    begin
    end;
    procedure A();
    begin
      RemoveDir('/x')
    end;
    end.
    ''';
  UnitBSrc = '''
    unit PrivBltB;
    interface
    procedure B();
    implementation
    procedure B();
    begin
      RemoveDir('/x')
    end;
    end.
    ''';
  ProgSrc = '''
    program TestP;
    uses PrivBltA, PrivBltB;
    begin
      A();
      B();
      RemoveDir('/x')
    end.
    ''';
begin
  AssertEquals('another unit and the program see the System routines', '',
    AnalyseUnitsAndProg([UnitASrc, UnitBSrc], ProgSrc));
end;

procedure TMultifileTests.TestSemanticAnalyser_UnitMixedProcFuncOverloads_EitherOrder;
const
  FuncFirst = '''
    unit MixF;
    interface
    function ReadLine(out S: string): Boolean; overload;
    procedure ReadLine(); overload;
    implementation
    function ReadLine(out S: string): Boolean;
    begin
      S := 'x';
      Result := False
    end;
    procedure ReadLine();
    begin
    end;
    end.
    ''';
  ProcFirst = '''
    unit MixP;
    interface
    procedure ReadLine(); overload;
    function ReadLine(out S: string): Boolean; overload;
    implementation
    procedure ReadLine();
    begin
    end;
    function ReadLine(out S: string): Boolean;
    begin
      S := 'x';
      Result := False
    end;
    end.
    ''';
  ProgF = '''
    program TestP;
    uses MixF;
    var L: string;
    begin
      while ReadLine(L) do
        ReadLine();
      while MixF.ReadLine(L) do
        MixF.ReadLine()
    end.
    ''';
  ProgP = '''
    program TestP;
    uses MixP;
    var L: string;
    begin
      while ReadLine(L) do
        ReadLine();
      while MixP.ReadLine(L) do
        MixP.ReadLine()
    end.
    ''';
begin
  AssertEquals('function declared first', '',
    AnalyseUnitsAndProg([FuncFirst], ProgF));
  AssertEquals('procedure declared first', '',
    AnalyseUnitsAndProg([ProcFirst], ProgP));
end;

procedure TMultifileTests.TestSemanticAnalyser_ProgramExternalShadowsUnitPrivateExternal;
const
  { The unit's ext_probe is implementation-private and body-less.  The program
    declares its own ext_probe and calls it — that call must resolve. }
  UnitSrc =
    '''
        unit ExtPriv;
        interface
        function GoX: Int;
        implementation
        function ext_probe(X: Int32): Int32; external name 'abs';
        function GoX: Int;
        begin
          Result := ext_probe(-7)
        end;
        end.
        ''';
  ProgSrc =
    '''
        program TestP;
        uses ExtPriv;
        function ext_probe(X: Int32): Int32; external name 'abs';
        var r: Int;
        begin
          r := ext_probe(-5) + GoX()
        end.
        ''';
var
  U:    TUnit;
  Prog: TProgram;
  SA:   TSemanticAnalyser;
begin
  U    := ParseUnitSrc(UnitSrc);
  Prog := ParseProg(ProgSrc);
  SA   := TSemanticAnalyser.Create();
  try
    SA.AnalyseUnitForExport(U);
    SA.Analyse(Prog);
    AssertNotNull('prog analysed: own external binding not swallowed by the '
      + 'used unit''s private one', Prog.SymbolTable);
  finally
    SA.Free();
    Prog.Free();
    U.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Uses-clause visibility (GH #248)                                     }
{ ------------------------------------------------------------------ }

const
  VisTypesSrc =
    '''
        unit VisTypes;
        interface
        type
          TUnitRec = record
            One: Int;
            Two: Int;
          end;
          TBaseObj = class
            function Hello(): Int;
          end;
        const
          VisAnswer = 42;
        function VisTwice(N: Int): Int;
        implementation
        function TBaseObj.Hello(): Int;
        begin
          Result := 7
        end;
        function VisTwice(N: Int): Int;
        begin
          Result := N * 2
        end;
        end.
        ''';
  VisBaseSrc =
    '''
        unit VisBase;
        interface
        uses VisTypes;
        type
          TDerivedObj = class(TBaseObj)
          end;
        var
          Ur: TUnitRec;
        function MakeRec(): TUnitRec;
        implementation
        function MakeRec(): TUnitRec;
        begin
          Result.One := 5
        end;
        end.
        ''';

procedure TMultifileTests.TestUsesVisibility_TransitiveTypeRejected;
const
  ProgSrc =
    '''
        program P;
        uses VisBase;
        var
          Ur: TUnitRec;
        begin
          Ur.One := 1
        end.
        ''';
var
  Msg: string;
begin
  Msg := AnalyseUnitsAndProg([VisTypesSrc, VisBaseSrc], ProgSrc);
  AssertTrue('rejected, naming the type: ' + Msg, Pos('TUnitRec', Msg) >= 0);
  AssertTrue('names the unit to add to uses: ' + Msg,
    Pos('declared in unit ''VisTypes''', Msg) >= 0);
  AssertTrue('mentions the uses clause: ' + Msg,
    Pos('not in the uses clause', Msg) >= 0);
end;

procedure TMultifileTests.TestUsesVisibility_TransitiveQualifiedTypeRejected;
const
  ProgSrc =
    '''
        program P;
        uses VisBase;
        var
          R: VisTypes.TUnitRec;
        begin
          R.One := 1
        end.
        ''';
var
  Msg: string;
begin
  Msg := AnalyseUnitsAndProg([VisTypesSrc, VisBaseSrc], ProgSrc);
  AssertTrue('qualified name of an unused unit rejected: ' + Msg,
    Pos('TUnitRec', Msg) >= 0);
  AssertTrue('names the unit to add: ' + Msg,
    Pos('''TUnitRec'' is declared in unit ''VisTypes''', Msg) >= 0);
end;

const
  ClassicStubSrc =
    '''
        unit ClassicPascalTypes;
        interface
        type
          Integer = Int32;
        implementation
        end.
        ''';
  ClassicUserSrc =
    '''
        unit ClassicUser;
        interface
        uses ClassicPascalTypes;
        var
          Count: Integer;
        implementation
        end.
        ''';
  OwnIntegerSrc =
    '''
        unit OwnTypes;
        interface
        type
          Integer = Int64;
        implementation
        end.
        ''';
  OwnUserSrc =
    '''
        unit OwnUser;
        interface
        uses OwnTypes;
        var
          Count: Integer;
        implementation
        end.
        ''';

procedure TMultifileTests.TestUsesVisibility_HiddenClassicName_OneHint;
const
  ProgSrc =
    '''
        program P;
        uses ClassicUser;
        var
          N: Integer;
        begin
          N := 1
        end.
        ''';
var
  Msg: string;
begin
  Msg := AnalyseUnitsAndProg([ClassicStubSrc, ClassicUserSrc], ProgSrc);
  AssertTrue('D11 hint: ' + Msg,
    Pos('''Integer'' is not a builtin type: use Int32', Msg) >= 0);
  AssertTrue('the unit is named once, by the D11 hint: ' + Msg,
    Pos('is declared in unit', Msg) < 0);
end;

procedure TMultifileTests.TestUsesVisibility_HiddenClassicNameElsewhere_UnitHint;
const
  ProgSrc =
    '''
        program P;
        uses OwnUser;
        var
          N: Integer;
        begin
          N := 1
        end.
        ''';
var
  Msg: string;
begin
  Msg := AnalyseUnitsAndProg([OwnIntegerSrc, OwnUserSrc], ProgSrc);
  AssertTrue('names the declaring unit: ' + Msg,
    Pos('''Integer'' is declared in unit ''OwnTypes''', Msg) >= 0);
  AssertTrue('no advice to add ClassicPascalTypes: ' + Msg,
    Pos('ClassicPascalTypes', Msg) < 0);
end;

procedure TMultifileTests.TestUsesVisibility_TransitiveRoutineRejected;
const
  ProgSrc =
    '''
        program P;
        uses VisBase;
        var
          N: Int;
        begin
          N := VisTwice(3)
        end.
        ''';
var
  Msg: string;
begin
  Msg := AnalyseUnitsAndProg([VisTypesSrc, VisBaseSrc], ProgSrc);
  AssertTrue('routine of an unused unit rejected: ' + Msg,
    Pos('VisTwice', Msg) >= 0);
end;

procedure TMultifileTests.TestUsesVisibility_TransitiveConstRejected;
const
  ProgSrc =
    '''
        program P;
        uses VisBase;
        var
          N: Int;
        begin
          N := VisAnswer
        end.
        ''';
var
  Msg: string;
begin
  Msg := AnalyseUnitsAndProg([VisTypesSrc, VisBaseSrc], ProgSrc);
  AssertTrue('const of an unused unit rejected: ' + Msg,
    Pos('VisAnswer', Msg) >= 0);
end;

procedure TMultifileTests.TestUsesVisibility_ImplUsesNotReExported;
const
  MidSrc =
    '''
        unit VisMid;
        interface
        function MidValue(): Int;
        implementation
        uses VisTypes;
        function MidValue(): Int;
        begin
          Result := VisAnswer
        end;
        end.
        ''';
  ProgSrc =
    '''
        program P;
        uses VisMid;
        var
          N: Int;
        begin
          N := MidValue() + VisTwice(1)
        end.
        ''';
var
  Msg: string;
begin
  Msg := AnalyseUnitsAndProg([VisTypesSrc, MidSrc], ProgSrc);
  AssertTrue('implementation uses are private to the unit: ' + Msg,
    Pos('VisTwice', Msg) >= 0);
end;

procedure TMultifileTests.TestUsesVisibility_ImplUsesVisibleInImplementation;
const
  MidSrc =
    '''
        unit VisMid;
        interface
        function MidValue(): Int;
        implementation
        uses VisTypes;
        type
          TLocalBox = record
            R: TUnitRec;
          end;
        var
          Box: TLocalBox;
        function MidValue(): Int;
        var
          O: TBaseObj;
        begin
          O := TBaseObj.Create();
          Box.R.One := VisTwice(VisAnswer);
          Result := Box.R.One + O.Hello()
        end;
        end.
        ''';
  ProgSrc =
    '''
        program P;
        uses VisMid;
        var
          N: Int;
        begin
          N := MidValue()
        end.
        ''';
begin
  AssertEquals('implementation uses resolve inside the unit', '',
    AnalyseUnitsAndProg([VisTypesSrc, MidSrc], ProgSrc));
end;

procedure TMultifileTests.TestUsesVisibility_TransitiveTypeReachedThroughValues;
const
  ProgSrc =
    '''
        program P;
        uses VisBase;
        var
          N: Int;
        begin
          Ur.One := 1;
          VisBase.Ur.Two := 2;
          N := MakeRec().One + Ur.Two
        end.
        ''';
begin
  AssertEquals('values of a transitive type need no uses entry', '',
    AnalyseUnitsAndProg([VisTypesSrc, VisBaseSrc], ProgSrc));
end;

procedure TMultifileTests.TestUsesVisibility_InheritedFromTransitiveClass;
const
  ProgSrc =
    '''
        program P;
        uses VisBase;
        var
          D: TDerivedObj;
          N: Int;
        begin
          D := TDerivedObj.Create();
          N := D.Hello()
        end.
        ''';
begin
  AssertEquals('inherited member of a transitive base class', '',
    AnalyseUnitsAndProg([VisTypesSrc, VisBaseSrc], ProgSrc));
end;

const
  VisHelpSrc =
    '''
        unit VisHelp;
        interface
        const
          HelpBase = 100;
        function HelpAdd(N: Int): Int;
        implementation
        function HelpAdd(N: Int): Int;
        begin
          Result := N + HelpBase
        end;
        end.
        ''';
  VisGenSrc =
    '''
        unit VisGen;
        interface
        uses VisHelp;
        type
          TGenBox<T> = class
            FValue: T;
            function Bumped(): Int;
          end;
        function GenBump<T>(const A: T): Int;
        implementation
        function TGenBox<T>.Bumped(): Int;
        begin
          Result := HelpAdd(HelpBase)
        end;
        function GenBump<T>(const A: T): Int;
        begin
          Result := HelpAdd(SizeOf(A))
        end;
        end.
        ''';

procedure TMultifileTests.TestUsesVisibility_TransitiveTypeArgRejected;
const
  ProgSrc =
    '''
        program P;
        uses VisBase, VisGen;
        var
          B: TGenBox<TUnitRec>;
        begin
          B := TGenBox<TUnitRec>.Create()
        end.
        ''';
var
  Msg: string;
begin
  Msg := AnalyseUnitsAndProg([VisTypesSrc, VisBaseSrc, VisHelpSrc, VisGenSrc], ProgSrc);
  AssertTrue('type argument of an unused unit rejected: ' + Msg,
    Pos('TUnitRec', Msg) >= 0);
  AssertTrue('names the unit to add: ' + Msg,
    Pos('declared in unit ''VisTypes''', Msg) >= 0);
end;

procedure TMultifileTests.TestUsesVisibility_ImplSectionAnonArrayTypeShared;
const
  FirstSrc =
    '''
        unit ImplAnonFirst;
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
  LaterSrc =
    '''
        unit ImplAnonLater;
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
          GDyn[0] := 40;
          GFixed[1] := 2;
          LDyn := GDyn;
          LFixed := GFixed;
          GPtr := @LFixed[1];
          LPtr := GPtr;
          Result := LDyn[0] + LPtr^
        end;
        end.
        ''';
  ProgSrc =
    '''
        program P;
        uses ImplAnonFirst, ImplAnonLater;
        var
          N: Int64;
        begin
          N := Total() + Count()
        end.
        ''';
begin
  AssertEquals('an impl-section anonymous array type is shared', '',
    AnalyseUnitsAndProg([FirstSrc, LaterSrc], ProgSrc));
end;

procedure TMultifileTests.TestUsesVisibility_ImplSectionGenericInstanceShared;
const
  BoxSrc =
    '''
        unit ImplInstBox;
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
  ImplSrc =
    '''
        unit ImplInstHolder;
        interface
        function Answer(): Int;
        implementation
        uses ImplInstBox;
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
  UserSrc =
    '''
        unit ImplInstUser;
        interface
        uses ImplInstBox;
        function Doubled(ABox: TBox<Int>): Int;
        implementation
        function Doubled(ABox: TBox<Int>): Int;
        begin
          Result := ABox.Clone().Value * 2
        end;
        end.
        ''';
  ProgSrc =
    '''
        program P;
        uses ImplInstBox, ImplInstHolder, ImplInstUser;
        var
          B: TBox<Int>;
          N: Int;
        begin
          B := TBox<Int>.Create();
          B.Value := Answer();
          N := Doubled(B)
        end.
        ''';
begin
  AssertEquals('an impl-section instance is found by later units', '',
    AnalyseUnitsAndProg([BoxSrc, ImplSrc, UserSrc], ProgSrc));
end;

procedure TMultifileTests.TestUsesVisibility_GenericBodySeesDeclaringUnitUses;
const
  ProgSrc =
    '''
        program P;
        uses VisGen;
        var
          B: TGenBox<Int>;
          N: Int;
        begin
          B := TGenBox<Int>.Create();
          N := B.Bumped()
        end.
        ''';
begin
  AssertEquals('generic class body resolves in its declaring unit', '',
    AnalyseUnitsAndProg([VisHelpSrc, VisGenSrc], ProgSrc));
end;

procedure TMultifileTests.TestUsesVisibility_GenericFuncBodySeesDeclaringUnitUses;
const
  ProgSrc =
    '''
        program P;
        uses VisGen;
        var
          N: Int;
        begin
          N := GenBump<Int>(3)
        end.
        ''';
begin
  AssertEquals('generic function body resolves in its declaring unit', '',
    AnalyseUnitsAndProg([VisHelpSrc, VisGenSrc], ProgSrc));
end;

procedure TMultifileTests.TestUsesVisibility_GenericClosureBodySeesDeclaringUnitUses;
const
  HelpSrc =
    '''
        unit GcHelp;
        interface
        const
          GcBase = 40;
        type
          TGcNote = class
            Size: Int;
          end;
        implementation
        end.
        ''';
  GenSrc =
    '''
        unit GcGen;
        interface
        type
          TGcProc = reference to procedure;
          TGcBox<T> = class
            function Step(): TGcProc;
          end;
        implementation
        uses GcHelp;
        function TGcBox<T>.Step(): TGcProc;
        begin
          Result := procedure()
            var
              Note: TGcNote;
              Inner: TGcProc;
            begin
              Note := TGcNote.Create();
              Note.Size := GcBase + SizeOf(T);
              Inner := procedure()
                var
                  Again: TGcNote;
                begin
                  Again := TGcNote.Create();
                  Again.Size := GcBase
                end;
              Inner()
            end
        end;
        end.
        ''';
  ProgSrc =
    '''
        program P;
        uses GcGen;
        var
          B: TGcBox<Int>;
          Q: TGcProc;
        begin
          B := TGcBox<Int>.Create();
          Q := B.Step();
          Q()
        end.
        ''';
begin
  AssertEquals('a closure in a generic body resolves in its declaring unit',
    '', AnalyseUnitsAndProg([HelpSrc, GenSrc], ProgSrc));
end;

procedure TMultifileTests.TestUsesVisibility_GenericOverConsumerType;
const
  ProgSrc =
    '''
        program P;
        uses VisGen;
        type
          TProgRec = record
            A: Int;
          end;
        procedure Run();
        type
          TLocalRec = record
            B: Int;
          end;
        var
          B1: TGenBox<TProgRec>;
          B2: TGenBox<TLocalRec>;
          N: Int;
        begin
          B1 := TGenBox<TProgRec>.Create();
          B2 := TGenBox<TLocalRec>.Create();
          N := B1.Bumped() + B2.Bumped() + GenBump<TProgRec>(B1.FValue)
        end;
        begin
          Run()
        end.
        ''';
begin
  AssertEquals('type arguments declared by the consumer still resolve', '',
    AnalyseUnitsAndProg([VisHelpSrc, VisGenSrc], ProgSrc));
end;

const
  VisDefSrc =
    '''
        unit VisDef;
        interface
        uses VisTypes;
        type
          IDefTwice = interface
            function Twice(N: Int; M: Int = VisAnswer): Int;
          end;
          TDefObj = class(TObject, IDefTwice)
            function Scale(N: Int; M: Int = VisAnswer): Int;
            function Twice(N: Int; M: Int = VisAnswer): Int;
          end;
        function DefAdd(N: Int; M: Int = VisAnswer): Int;
        function DefSub(N: Int; M: Int = -VisAnswer): Int;
        implementation
        function TDefObj.Scale(N: Int; M: Int): Int;
        begin
          Result := N * M
        end;
        function TDefObj.Twice(N: Int; M: Int): Int;
        begin
          Result := 2 * N + M
        end;
        function DefAdd(N: Int; M: Int): Int;
        begin
          Result := N + M
        end;
        function DefSub(N: Int; M: Int): Int;
        begin
          Result := N + M
        end;
        end.
        ''';

procedure TMultifileTests.TestUsesVisibility_DefaultArgFromDeclaringUnitUses;
const
  ProgSrc =
    '''
        program P;
        uses VisDef;
        var
          O: TDefObj;
          I: IDefTwice;
          N: Int;
        begin
          O := TDefObj.Create();
          I := O;
          N := DefAdd(1) + DefSub(1) + O.Scale(2) + I.Twice(3)
        end.
        ''';
begin
  AssertEquals('omitted defaults resolve in the declaring unit', '',
    AnalyseUnitsAndProg([VisTypesSrc, VisDefSrc], ProgSrc));
end;

const
  EnumLeakBaseSrc =
    '''
        unit EnumLeakA;
        interface
        type
          TKindA = (kNone, kFile);
        implementation
        end.
        ''';
  EnumLeakMidSrc =
    '''
        unit EnumLeakMid;
        interface
        function MidKind(): Int;
        implementation
        uses EnumLeakA;
        function MidKind(): Int;
        begin
          Result := Ord(kFile)
        end;
        end.
        ''';

procedure TMultifileTests.TestUsesVisibility_EnumMemberFromUnusedUnit_NotACandidate;
const
  OwnSrc =
    '''
        unit EnumLeakB;
        interface
        type
          TKindB = (kNone, kFail);
        function Probe(): Boolean;
        implementation
        function Probe(): Boolean;
        var
          K: TKindB;
        begin
          K := kFail;
          Result := (K = kNone) and (Ord(kNone) = 0)
        end;
        end.
        ''';
  ProgSrc =
    '''
        program P;
        uses EnumLeakMid, EnumLeakB;
        var
          B: Boolean;
        begin
          B := Probe() and (MidKind() = 1)
        end.
        ''';
begin
  AssertEquals('only the visible enum declares kNone', '',
    AnalyseUnitsAndProg([EnumLeakBaseSrc, EnumLeakMidSrc, OwnSrc], ProgSrc));
end;

procedure TMultifileTests.TestUsesVisibility_EnumMemberFromUnusedUnit_Undeclared;
const
  ProgSrc =
    '''
        program P;
        uses EnumLeakMid;
        var
          N: Int;
        begin
          N := Ord(kFile)
        end.
        ''';
begin
  AssertTrue('a member of an enum in an unused unit does not resolve',
    Pos('kFile', AnalyseUnitsAndProg([EnumLeakBaseSrc, EnumLeakMidSrc],
      ProgSrc)) >= 0);
end;

procedure TMultifileTests.TestUsesVisibility_EnumMemberFromUnusedUnit_TypedContext;
const
  UserSrc =
    '''
        unit EnumLeakUser;
        interface
        uses EnumLeakA;
        function KindOrd(AKind: TKindA): Int;
        implementation
        function KindOrd(AKind: TKindA): Int;
        begin
          Result := Ord(AKind)
        end;
        end.
        ''';
  ProgSrc =
    '''
        program P;
        uses EnumLeakUser;
        var
          N: Int;
        begin
          N := KindOrd(kFile)
        end.
        ''';
begin
  AssertEquals('the parameter type names the enum', '',
    AnalyseUnitsAndProg([EnumLeakBaseSrc, UserSrc], ProgSrc));
end;

procedure TMultifileTests.TestUsesVisibility_UnitShadowsSystemPointerAlias;
const
  OwnSrc =
    '''
        unit VisOwnPtr;
        interface
        type
          PInt32 = ^Byte;
        function Peek(P: PInt32): Int32;
        implementation
        function Peek(P: PInt32): Int32;
        begin
          Result := P^
        end;
        end.
        ''';
  MidSrc =
    '''
        unit VisPtrMid;
        interface
        function MidPeek(): Int32;
        implementation
        uses VisOwnPtr;
        function MidPeek(): Int32;
        var
          B: Byte;
        begin
          B := 3;
          Result := Peek(@B)
        end;
        end.
        ''';
  NotUsingSrc =
    '''
        program P;
        uses VisPtrMid;
        var
          I: Int32;
          Q: PInt32;
        begin
          Q := @I;
          Q^ := MidPeek()
        end.
        ''';
  UsingSrc =
    '''
        program P;
        uses VisOwnPtr;
        var
          B: Byte;
          Q: PInt32;
        begin
          Q := @B;
          B := Peek(Q)
        end.
        ''';
begin
  AssertEquals('System''s PInt32 despite a hidden unit''s own', '',
    AnalyseUnitsAndProg([OwnSrc, MidSrc], NotUsingSrc));
  AssertEquals('the used unit''s PInt32 wins over System''s', '',
    AnalyseUnitsAndProg([OwnSrc], UsingSrc));
end;

procedure TMultifileTests.TestUnitLoader_LoadAllForRoot_BackEdgeDoesNotReloadRoot;
var
  Paths:  TStringList;
  Loader: TUnitLoader;
  Root:   TUnit;
  Units:  TObjectList;
begin
  { CycA is on the search path too, as it is beside the file in a real
    --source compile. }
  WriteUnit('CycA', CycASrc);
  WriteUnit('CycB', CycBSrc);
  Paths  := MakeSearchPaths();
  Loader := TUnitLoader.Create(Paths);
  Root   := ParseUnitSrc(CycASrc);
  try
    Units := Loader.LoadAllForRoot(Root);
    try
      AssertEquals('only the dependency is loaded', 1, Units.Count);
      AssertEquals('the dependency is CycB', 'CycB', TUnit(Units.Items[0]).Name);
    finally
      Units.Free();
    end;
  finally
    Root.Free();
    Loader.Free();
    Paths.Free();
  end;
end;

procedure TMultifileTests.TestSemanticAnalyser_ImplUseCycle_PhasedOrderResolves;
const
  ProgSrc = '''
    program P;
    uses CycA;
    begin
      WriteLn(Describe());
    end.
    ''';
var
  UA, UB: TUnit;
  Prog:   TProgram;
  SA:     TSemanticAnalyser;
  Err:    string;
begin
  Err := '';
  UA := ParseUnitSrc(CycASrc);
  UB := ParseUnitSrc(CycBSrc);
  Prog := nil;
  SA := TSemanticAnalyser.Create();
  try
    try
      SA.AnalyseUnitInterface(UA);
      SA.AnalyseUnitInterface(UB);
      SA.AnalyseUnitImplementation(UB);
      SA.AnalyseUnitImplementation(UA);
      Prog := ParseProg(ProgSrc);
      SA.Analyse(Prog);
    except
      on E: ESemanticError do
        Err := E.Message;
    end;
  finally
    SA.Free();
    Prog.Free();
    UB.Free();
    UA.Free();
  end;
  AssertEquals('phased analysis resolves both directions', '', Err);
end;

procedure TMultifileTests.TestSemanticAnalyser_ImplUseCycle_WholeUnitOrderFails;
var
  Err: string;
begin
  { The loader's order for 'uses CycB, CycA' analysed whole units: CycB
    first, before the CycA type its interface names. }
  Err := AnalyseUnitsAndProg([CycBSrc, CycASrc], 'program P; begin end.');
  AssertTrue('whole-unit order cannot see CycA''s type: ' + Err,
    Pos('TColour', Err) >= 0);
end;

procedure TMultifileTests.TestSemanticAnalyser_ImplTypeSizedOnImplConst;
const
  USrc = '''
    unit ImplConstA;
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
    begin
      Result := IntToStr(SizeOf(TR)) + IntToStr(SizeOf(TBare)) + IntToStr(SizeOf(TArr));
    end;
    end.
    ''';
begin
  AssertEquals('impl type sized on impl const', '',
    AnalyseUnitsAndProg([USrc], 'program P; uses ImplConstA; begin WriteLn(Sizes()); end.'));
end;

procedure TMultifileTests.TestSemanticAnalyser_ImplConstAfterImplTypes;
const
  USrc = '''
    unit ImplConstB;
    interface
    function Pick(): Int;
    implementation
    const
      N = 3;
    type
      TE = (eA, eB, eC);
      TR = record
        A: array[0..N - 1] of Int32;
      end;
    const
      First: TE = eB;
      Last = eC;
    function Pick(): Int;
    var
      R: TR;
    begin
      R.A[N - 1] := Ord(First) + Ord(Last);
      Result := R.A[N - 1];
    end;
    end.
    ''';
begin
  AssertEquals('impl consts that need impl types still resolve', '',
    AnalyseUnitsAndProg([USrc], 'program P; uses ImplConstB; begin WriteLn(Pick()); end.'));
end;

procedure TMultifileTests.TestSemanticAnalyser_ImplTypeBadBound_ReportsDeclPosition;
const
  USrc = '''
    unit ImplConstC;
    interface
    implementation
    const
      N = 4;
    type
      TBad = record
        A: array[0..M - 1] of Byte;
      end;
    end.
    ''';
var
  Err: string;
begin
  Err := AnalyseUnitsAndProg([USrc], 'program P; begin end.');
  AssertTrue('names the undeclared bound: ' + Err, Pos('''M''', Err) >= 0);
  AssertTrue('at the type declaration, line 7: ' + Err, Pos('line 7 col', Err) >= 0);
end;

initialization
  RegisterTest(TMultifileTests);
end.
