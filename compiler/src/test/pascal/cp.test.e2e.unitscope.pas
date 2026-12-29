{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.unitscope;

{ The declarations of a module are nearer than those of the units it uses
  (ADR-0117): enumeration members and the routines of an implementation
  section, too.  With them, what a unit's private section may hold (a generic
  class, the code of a generic that another unit instantiates) and properties
  over static variables, own and imported.  Each program is built cold, from
  sources, and warm, from the units' objects. }

interface

uses
  classes, sysutils, strutils, contnrs, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EUnitScopeTests = class(TE2ETestCase)
  private
    FUnits: TStringList;
    procedure AddUnit(const AName, ASrc: string);
    { ASrc prints AExpected, cold and warm. }
    procedure AssertPrints(const AWhat, ASrc, AExpected: string);
    { The compiler refuses ASrc, cold and warm, naming AMessage. }
    procedure AssertRefused(const AWhat, ASrc, AMessage: string);
  protected
    procedure SetUp; override;
  published
    { enumeration members }
    procedure TestRun_EnumMember_OwnHidesUsedUnits;
    procedure TestRun_EnumMember_InAUnitsSections;
    { a constant that names a type or member of its own block, which a used
      unit also declares }
    procedure TestRun_ConstantNamesItsBlocksDeclarations;
    procedure TestRun_EnumMember_LastUsedUnitWins;
    procedure TestRun_EnumMember_ExpectedTypeWins;
    procedure TestRun_EnumMember_LocalNameWins;
    procedure TestCompile_EnumMember_IsNoAssignmentTarget;
    { generics of an implementation section }
    procedure TestRun_GenericOfTheImplementation;
    procedure TestRun_GenericInADeclarationNamesALaterRoutine;
    { routines }
    procedure TestRun_ImplementationRoutineHidesUsed;
    procedure TestRun_OverloadsOfTwoUnitsAreOneSet;
    { properties over static variables }
    procedure TestRun_PropertyOverStaticVar;
    procedure TestRun_PropertyOverStaticVar_Subscripted;
    procedure TestCompile_PropertyOverStaticVar_TypeChecked;
    { a generic's code, instantiated by another unit }
    procedure TestRun_GenericReachesItsUnitsPrivateMembers;
    procedure TestRun_PropertyOfAnImportedGenericRecord;
    { an exception passes a generic's code that two objects have, and what
      each frame holds is released, whichever assembler and linker is used }
    procedure TestRun_RaiseThroughAnotherObjectsGeneric;
    { a forward routine named like one of a used unit or of a hidden one; an
      `overload` one forms a set with the used unit's, also a cached unit's }
    procedure TestRun_ForwardNamedLikeAUsedUnitsRoutine;
    { a generic method of a generic class calls a generic of a unit that only
      its own unit uses }
    procedure TestRun_GenericMethodUsesItsUnitsGenerics;
    { a generic of the interface uses types and generics of its unit's
      implementation section, whatever the user calls its own }
    procedure TestRun_GenericUsesItsUnitsPrivateTypes;
    { two units' private types of one name, and a third unit's public one }
    procedure TestRun_PrivateTypesOfOneName;
    { no other unit can name what an implementation section declares }
    procedure TestCompile_PrivateNamesAreRefused;
    { `static var A, B: T` }
    procedure TestRun_StaticVarNameList;
    { an anonymous enumeration in the heading of a generic }
    procedure TestRun_EnumerationInAGenericsHeading;
    { a generic's body binds its own unit's types and instances; private names
      of a used unit are refused there as anywhere }
    procedure TestRun_GenericBindsItsUnitsInstance;
    procedure TestRun_PrivateTypeInAListOfAGeneric;
    procedure TestCompile_GenericNamesNoPrivateOfAUsedUnit;
    { names that compose to the symbol of another declaration }
    procedure TestRun_ClassNamedLikeTheUnwindLabel;
    procedure TestRun_MemberBesideAComposedName;
    { a static variable of a floating-point type }
    procedure TestRun_FloatStaticVar;
    { the receiver of a property over a static variable is evaluated once, as
      over a field: with every type of value, and released }
    procedure TestRun_PropertyOverStaticVar_Receiver;
    procedure TestRun_PropertyOverStaticVar_ReceiverValues;
    procedure TestRun_PropertyOverStaticVar_ReceiverReleased;
    procedure TestRun_PropertyOverStaticVar_WrittenThrough;
    { a call qualified by a unit's name }
    procedure TestRun_QualifiedCall;
    procedure TestRun_QualifiedProceduralVariable;
    { the private members of a used unit's generic }
    procedure TestCompile_PrivateFieldOfAUnitsGeneric;
    procedure TestRun_PrivateFieldInAGenericsUnit;
    { the member of the expected enumeration and a nearer declaration }
    procedure TestRun_ExpectedEnumMemberPastNearerNames;
    procedure TestRun_PropertyOverStaticVar_Called;
    { a type's own constant is nearer than a module's }
    procedure TestRun_OwnConstantInAMethod;
    { a parameter's default is resolved where the parameter is declared }
    procedure TestRun_DefaultNamesOwnConstant;
    procedure TestRun_DefaultPastTheCallersNames;
    procedure TestCompile_DefaultInAProceduralType;
    { a property's accessor must be accessible from the property's type }
    procedure TestCompile_AccessorPrivateToAnAncestor;
    procedure TestRun_AccessorsInReach;
    { a routine or type that the unit's own implementation hides, or that no
      used unit exports to it }
    procedure TestCompile_HiddenRoutineAndMetaclass;
    { the private types of a generic's body depend on one another }
    procedure TestRun_PrivateTypesOfAGenericInOrder;
    { a static variable's bare name is in scope in its class only }
    procedure TestCompile_BareStaticVarOutsideItsClass;
    procedure TestRun_BareStaticVarInItsClass;
    { the symbols of instances and overloads are no plain name's }
    procedure TestRun_InstanceBesideAComposedName;
    procedure TestRun_OverloadBesideAComposedName;
    { the bodies of a unit's generics, cold and warm }
    procedure TestRun_GenericBodyDeclarationsFromCache;
    { a member's large set and a variable named as its symbol was }
    procedure TestRun_LargeSetMemberBesideAComposedName;
    { a unit's symbols are no program's or other unit's }
    procedure TestRun_UnitSymbolBesideAComposedName;
    { a program's type in an argument of an argument binds the program's,
      not a type of that name in the generic's unit }
    procedure TestRun_ProgramTypeInANestedArgument;
    { a generic class of a cached unit still implements its interfaces }
    procedure TestRun_CachedGenericClassKeepsItsInterfaces;
    { 'class of T' as a type argument, for a class named like one of the
      generic's own unit }
    procedure TestRun_MetaclassInATypeArgument;
    { a plain class whose interface is an instance of a generic, or has a
      namesake in another used unit }
    procedure TestRun_CachedClassKeepsItsInterfaces;
    { classes, variables and routines that spell the teardown of a unit, the
      halves of an interface variable and the routines the compiler writes }
    procedure TestRun_LabelsBesideUnitsAndVariables;
    { program 'wire' with a unit 'wire.tcp': messages keep the unit's name;
      and no unit is named for a name no unit declares }
    procedure TestRun_ProgramNamedLikeAUnitsFirstPart;
  end;

implementation

procedure TE2EUnitScopeTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test_e2e_unitscope');
  FUnits := TStringList.Create();
end;

procedure TE2EUnitScopeTests.AddUnit(const AName, ASrc: string);
begin
  WriteScratchUnit(ASrc);
  FUnits.Add(AName);
  DeleteScratchFile(AName + '.o');
end;

procedure TE2EUnitScopeTests.AssertPrints(const AWhat, ASrc,
  AExpected: string);
var
  Output: string;
  Code: Int;
begin
  CompileAndRunInScratch(ASrc, Output, Code);
  AssertEquals(AWhat + ', cold', AExpected, Output);
  CompileAndRunInScratch(ASrc, Output, Code);
  AssertEquals(AWhat + ', warm', AExpected, Output);
end;

procedure TE2EUnitScopeTests.AssertRefused(const AWhat, ASrc,
  AMessage: string);
var
  Output: string;
  Code, I: Int;
begin
  for I := 0 to 1 do
  begin
    CompileAndRunInScratch(ASrc, Output, Code);
    if (Pos('compile failed', Output) < 0) or (Pos(AMessage, Output) < 0) then
      Fail(AWhat + ': expected a refusal with ''' + AMessage + ''', got: ' +
        Output);
  end;
end;

const
  { names that the tests' enumerations declare too }
  NamesSrc = '''
    unit sa;
    interface
    const
      nConst = 77;
      nTyped: Int64 = 78;
    var
      nVar: Int64 = 79;
    function nFunc: Int64;
    type
      nType = Int64;
      TOther = (nMember, nMember2, nMember3);
    implementation
    function nFunc: Int64;
    begin
      Result := 80;
    end;
    end.
    ''';

procedure TE2EUnitScopeTests.TestRun_EnumMember_OwnHidesUsedUnits;
begin
  AddUnit('sa', NamesSrc);
  AssertPrints('own', '''
    program p;
    uses sa;
    type
      T = (nMember3, nConst, nTyped, nVar, nFunc, nMember);
    const
      C = nConst;
      A: array[0..Ord(nVar)] of T = (nConst, nTyped, nVar, nFunc);
    var
      V: T;
      S: set of T;
      N: Int64;
    begin
      V := nVar;
      S := [nConst, nFunc];
      WriteLn(Ord(nConst), Ord(nTyped), Ord(V), Ord(nFunc), Ord(nMember));
      WriteLn(Ord(C), High(A), Ord(A[3]), nVar in S, nFunc in S);
      case V of
        nConst: WriteLn('const');
        nVar: WriteLn('var');
      end;
      N := sa.nConst + sa.nVar;
      WriteLn(N, ' ', sa.nFunc(), ' ', nVar = V, ' ', Ord(TOther.nMember));
    end.
    ''', '12345' + #10 + '134FalseTrue' + #10 + 'var' + #10 +
    '156 80 True 0' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_EnumMember_InAUnitsSections;
begin
  AddUnit('sa', NamesSrc);
  AddUnit('sb', '''
    unit sb;
    interface
    uses sa;
    type
      TI = (iA, nConst);
    const
      Exported = nConst;
    procedure Run;
    implementation
    type
      TP = (pA, pB, nVar);
    procedure Run;
    var
      P: TP;
    begin
      P := nVar;
      WriteLn(Ord(nConst), Ord(nVar), Ord(P), Ord(Exported), sa.nVar);
    end;
    end.
    ''');
  { a private enumeration is not in the program's way }
  AssertPrints('sections', '''
    program p;
    uses sa, sb;
    begin
      Run();
      WriteLn(Ord(nConst), ' ', nVar);
    end.
    ''', '122179' + #10 + '1 79' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_ConstantNamesItsBlocksDeclarations;
begin
  AddUnit('sa', NamesSrc);
  AddUnit('sd', '''
    unit sd;
    interface
    uses sa;
    const
      Size = SizeOf(nType);
      Last = High(nType);
      Cast = nType(300);
      nTyped = Size;
      Twice = nTyped * 2;
      Member = TOther.nMember;
      Typed: nType = 5;
    type
      nType = Byte;
      TOther = (oA, oB, nMember);
    implementation
    end.
    ''');
  AssertPrints('constants', '''
    program p;
    uses sa, sd;
    begin
      WriteLn(Size, ' ', Last, ' ', Cast, ' ', nTyped, ' ', Twice, ' ',
        Ord(Member), ' ', SizeOf(Typed));
    end.
    ''', '1 255 44 1 2 2 1' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_EnumMember_LastUsedUnitWins;
const
  Body = '''
    begin
      WriteLn(Ord(nConst), ' ', Ord(nMember));
    end.
    ''';
begin
  AddUnit('sa', NamesSrc);
  AddUnit('sc', '''
    unit sc;
    interface
    type
      TC = (cA, cB, nConst, nMember);
    implementation
    end.
    ''');
  AssertPrints('enumeration last', 'program p; uses sa, sc; ' + Body,
    '2 3' + #10);
  AssertPrints('constant last', 'program p; uses sc, sa; ' + Body,
    '77 0' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_EnumMember_ExpectedTypeWins;
begin
  AddUnit('sa', NamesSrc);
  AssertPrints('expected type', '''
    program p;
    uses sa;
    type
      T = (tA, tB, tC, nMember);
    procedure Show(A: TOther);
    begin
      WriteLn(Ord(A));
    end;
    var
      O: TOther;
      V: T;
    begin
      O := nMember;
      V := nMember;
      Show(nMember);
      WriteLn(Ord(O), Ord(V), Ord(nMember));
    end.
    ''', '0' + #10 + '033' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_EnumMember_LocalNameWins;
begin
  AddUnit('sa', NamesSrc);
  AssertPrints('local', '''
    program p;
    uses sa;
    type
      T = (tA, nConst, nVar);
    procedure Show(nConst: Int64);
    var
      nVar: Int64;
    begin
      nVar := nConst + 1;
      WriteLn(nConst, ' ', nVar);
    end;
    procedure Own;
    type
      TL = (lA, lB, lC, nConst);
    begin
      WriteLn(Ord(nConst), Ord(nVar));
    end;
    begin
      Show(5);
      Own();
    end.
    ''', '5 6' + #10 + '32' + #10);
end;

procedure TE2EUnitScopeTests.TestCompile_EnumMember_IsNoAssignmentTarget;
begin
  AddUnit('sa', NamesSrc);
  AssertRefused('assignment', '''
    program p;
    uses sa;
    type
      T = (tA, nVar);
    begin
      nVar := 3;
    end.
    ''', '''nVar'' is not a variable');
end;

procedure TE2EUnitScopeTests.TestRun_GenericOfTheImplementation;
begin
  AddUnit('ug2', '''
    unit ug2;
    interface
    type
      TI<T> = class
        F: T;
        function Get(): Int;
      end;
    procedure Run2();
    implementation
    const K = 3;
    type
      TC<T> = class
        F: T;
        static var Count: Int;
        procedure Put(V: T);
        function Get(): Int;
        function Map<U>(V: U): U;
      end;
      TR<T> = record
        V: T;
        function Twice(): Int;
      end;
      THolder = class
        B: TC<Int>;
        R: TR<string>;
      end;
      TD<T> = class(TC<T>)
        function Get2(): Int;
      end;
    var
      G: TC<string>;
      GI: TI<Int>;
    function Helper(A: Int): Int; begin Result := A * K end;
    function TI<T>.Get(): Int; begin Result := Helper(1) end;
    procedure TC<T>.Put(V: T); begin F := V; Inc(Count) end;
    function TC<T>.Get(): Int; begin Result := Helper(Count) end;
    function TC<T>.Map<U>(V: U): U; begin Result := V end;
    function TR<T>.Twice(): Int; begin Result := 2 * Helper(1) end;
    function TD<T>.Get2(): Int; begin Result := Get() + 1 end;
    procedure Run2();
    var H: THolder; D: TD<Boolean>;
    begin
      G := TC<string>.Create(); G.Put('x'); GI := TI<Int>.Create();
      H := THolder.Create(); H.B := TC<Int>.Create(); H.B.Put(4);
      D := TD<Boolean>.Create(); D.Put(True);
      WriteLn(G.Get(), ' ', GI.Get(), ' ', H.B.Get(), ' ', H.R.Twice(), ' ', D.Get2(), ' ', G.Map<Int>(7));
    end;
    end.
    ''');
  AssertPrints('private generics', '''
    program p;
    uses ug2;
    begin
      Run2();
    end.
    ''', '3 3 3 6 4 7' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_GenericInADeclarationNamesALaterRoutine;
begin
  AssertPrints('later routine', '''
    program p;
    type
      TC<T> = class
        F: T;
        function Get: Int;
      end;
      THolder = class
        B: TC<Int>;
      end;
    var
      N: Int = 5;
    function Helper(A: Int): Int;
    begin
      Result := A * 3 + N;
    end;
    function TC<T>.Get: Int;
    begin
      Result := Helper(1);
    end;
    var
      H: THolder;
    begin
      H := THolder.Create();
      H.B := TC<Int>.Create();
      WriteLn(H.B.Get());
    end.
    ''', '8' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_ImplementationRoutineHidesUsed;
begin
  AddUnit('ra', '''
    unit ra;
    interface
    function Name: string;
    function Twice(A: Int64): Int64;
    function Over(A: Int64): string; overload;
    implementation
    function Name: string;
    begin
      Result := 'ra';
    end;
    function Twice(A: Int64): Int64;
    begin
      Result := A * 2;
    end;
    function Over(A: Int64): string; overload;
    begin
      Result := 'ra';
    end;
    end.
    ''');
  AddUnit('rb', '''
    unit rb;
    interface
    procedure Run;
    implementation
    uses ra;
    function Name: string;
    begin
      Result := 'rb';
    end;
    function Twice(A: string): string;
    begin
      Result := A + A;
    end;
    function Over(A: Int64): string; overload;
    begin
      Result := 'rb';
    end;
    procedure Run;
    begin
      WriteLn(Name(), ra.Name(), Twice('x'), ra.Twice(4), Over(1), ra.Over(1));
    end;
    end.
    ''');
  AssertPrints('routines', '''
    program p;
    uses ra, rb;
    begin
      Run();
      WriteLn(Name(), Twice(3));
    end.
    ''', 'rbraxx8rbra' + #10 + 'ra6' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_OverloadsOfTwoUnitsAreOneSet;
begin
  AddUnit('oa', '''
    unit oa;
    interface
    function Kind(A: Int64): string; overload;
    function Kind(const A: string): string; overload;
    implementation
    function Kind(A: Int64): string; overload;
    begin
      Result := 'int';
    end;
    function Kind(const A: string): string; overload;
    begin
      Result := 'string';
    end;
    end.
    ''');
  AddUnit('ob', '''
    unit ob;
    interface
    procedure Run;
    implementation
    uses oa;
    function Kind(A: Boolean): string; overload;
    begin
      Result := 'boolean';
    end;
    function Kind(A: Int64): string; overload;
    begin
      Result := 'own int';
    end;
    procedure Run;
    begin
      WriteLn(Kind(True), ' ', Kind(1), ' ', Kind('a'));
    end;
    end.
    ''');
  AssertPrints('overloads', '''
    program p;
    uses oa, ob;
    begin
      Run();
      WriteLn(Kind(1));
    end.
    ''', 'boolean own int string' + #10 + 'int' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_PropertyOverStaticVar;
begin
  AddUnit('us', '''
    unit us;
    interface
    type
      TV = class(TObject)
      private
        static var FCount: Int;
        static var FName: string;
        static var FArr: array[0..2] of Int;
        FOwn: Int;
      public
        property Count: Int read FCount write FCount;
        property Name: string read FName write FName;
        property Half: Int read FCount write FOwn;
        static property SC: Int read FCount write FCount;
        procedure Bump();
        static function Tot(): Int;
        function Loc(): Int;
      end;
      TW = class(TV)
      public
        property Count2: Int read FCount write FCount;
      end;
      TG<T> = class
      private
        static var FV: T;
      public
        property V: T read FV write FV;
        static property SV: T read FV write FV;
        function Get(): T;
        procedure Put(A: T);
      end;
      TGR<T> = record
        static var FV: T;
        property V: T read FV write FV;
      end;
      TSub = class(TG<Int>)
        property V2: Int read FV write FV;
      end;
    implementation
    procedure TV.Bump(); begin Count := Count + 1; Self.Count := Self.Count + 1; Inc(Count) end;
    static function TV.Tot(): Int; begin Result := FCount * 100 end;
    function TV.Loc(): Int; var FCount: Int; begin FCount := 50; Count := 7; Result := FCount + Count end;
    function TG<T>.Get(): T; begin Result := V end;
    procedure TG<T>.Put(A: T); begin V := A end;
    end.
    ''');
  AssertPrints('imported', '''
    program p;
    uses us;
    type TH = class V: TV; end;
    var A, B: TV; W: TW; G: TG<Int>; GS: TG<string>; R: TGR<Int>; S: TSub; H: TH;
    begin
      A := TV.Create(); B := TV.Create(); W := TW.Create();
      A.Count := 3; B.Bump(); Inc(A.Count); 
      WriteLn(A.Count, ' ', B.Count, ' ', W.Count, ' ', W.Count2, ' ', TV.Tot(), ' ', TV.SC);
      W.Count2 := 20; A.Name := 'n' + 'm'; A.Name := A.Name + 'x'; B.Half := 4; W.Name := W.Name + 'y';
      WriteLn(A.Count, ' ', B.Name, ' ', B.Half);
      H := TH.Create(); H.V := A; H.V.Count := 9; WriteLn(H.V.Count, ' ', A.Loc(), ' ', A.Count, ' ', Length(H.V.Name));
      G := TG<Int>.Create(); G.V := 5; G.Put(G.V + 1); GS := TG<string>.Create(); GS.V := 'gs'; GS.Put(GS.Get() + '!');
      R.V := 8; S := TSub.Create(); S.V2 := S.V2 + 10;
      WriteLn(G.V, ' ', GS.V, ' ', R.V, ' ', S.V, ' ', TG<Int>.SV);
      TG<Int>.SV := 77; WriteLn(G.V);
    end.
    ''', '''
    7 7 7 7 700 7
    20 nmxy 20
    9 57 7 4
    16 gs! 8 16 16
    77
    ''');
end;

procedure TE2EUnitScopeTests.TestRun_PropertyOverStaticVar_Subscripted;
begin
  AssertPrints('subscripts', '''
    program p;
    type
      TA = array[0..2] of Int;
      TC = class
        static var FArr: TA;
        static var FS: string;
        static function GetS(): string;
        static property A: TA read FArr;
        static property S: string read FS write FS;
        static property G: string read GetS;
        property IA: TA read FArr;
        property IS_: string read FS;
        procedure M();
        static procedure N();
      end;
    static function TC.GetS(): string; begin Result := 'xyz' end;
    procedure TC.M(); begin WriteLn(A[1], S[1], G[1], Self.A[1], Self.S[1], Self.G[1]) end;
    static procedure TC.N(); begin WriteLn(A[1], S[1], G[1]) end;
    var C: TC;
    begin
      C := TC.Create(); TC.FArr[1] := 4; TC.S := 'abc';
      WriteLn(TC.A[1], TC.S[1], TC.G[1], ' ', C.A[1], C.S[1], C.G[1], C.IA[1], C.IS_[2]); C.M(); TC.N();
    end.
    ''', '''
    498121 498121499
    498121498121
    498121
    ''');
end;

procedure TE2EUnitScopeTests.TestCompile_PropertyOverStaticVar_TypeChecked;
begin
  AssertRefused('another type', '''
    program p;
    type
      TC = class
        static var FCount: Int64;
        property Count: string read FCount;
      end;
    var
      C: TC;
    begin
      C := TC.Create();
      WriteLn(C.Count);
    end.
    ''', 'Property ''Count''');
end;

procedure TE2EUnitScopeTests.TestRun_GenericReachesItsUnitsPrivateMembers;
begin
  AddUnit('uw', '''
    unit uw;
    interface
    type
      TP = class
      private
        FP: Int;
        static var SP: Int;
        function M(): Int;
      end;
      TQ<T> = class
        function Get(A: TP): Int;
      end;
    implementation
    function TP.M(): Int; begin Result := 5 end;
    function TQ<T>.Get(A: TP): Int; begin A.FP := 3; TP.SP := 4; Result := A.FP * 100 + TP.SP * 10 + A.M() end;
    end.
    ''');
  AssertPrints('private members', '''
    program p;
    uses uw;
    var
      Q: TQ<string>;
    begin
      Q := TQ<string>.Create();
      WriteLn(Q.Get(TP.Create()));
    end.
    ''', '345' + #10);
  AssertRefused('from the program', '''
    program p;
    uses uw;
    var
      A: TP;
    begin
      A := TP.Create();
      A.FP := 1;
    end.
    ''', 'is not accessible');
end;

procedure TE2EUnitScopeTests.TestRun_PropertyOfAnImportedGenericRecord;
begin
  AddUnit('ux', '''
    unit ux;
    interface
    type
      TGR<T> = record
        FV: T;
        property V: T read FV write FV;
      end;
    implementation
    end.
    ''');
  AssertPrints('property', '''
    program p;
    uses ux;
    var
      R: TGR<Int>;
    begin
      R.V := 3;
      WriteLn(R.V);
    end.
    ''', '3' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_ForwardNamedLikeAUsedUnitsRoutine;
begin
  AddUnit('fa', '''
    unit fa;
    interface
    procedure Foo;
    procedure Bar(const A: string); overload;
    implementation
    procedure Foo;
    begin
      WriteLn('fa.Foo');
    end;
    procedure Bar(const A: string);
    begin
      WriteLn('fa.Bar');
    end;
    end.
    ''');
  AddUnit('fb', '''
    unit fb;
    interface
    procedure Go;
    implementation
    uses fa;
    procedure Go;
    begin
      Foo();
    end;
    end.
    ''');
  AssertPrints('used', '''
    program p;
    uses fa;
    function Foo(X: Int64): Int64; forward;
    function Bar(X: Int64): Int64; overload; forward;
    procedure Early;
    begin
      WriteLn(Foo(5), Bar(6));
    end;
    function Foo(X: Int64): Int64;
    begin
      Result := X + 1;
    end;
    function Bar(X: Int64): Int64;
    begin
      Result := X + 2;
    end;
    begin
      WriteLn(Foo(1), Bar(3));
      Early();
      Bar('a');
      fa.Foo();
    end.
    ''', '25' + #10 +
    '68' + #10 +
    'fa.Bar' + #10 +
    'fa.Foo' + #10);
  AssertPrints('hidden', '''
    program p;
    uses fb;
    function Foo(X: Int64): Int64; forward;
    function Bar(X: Int64): Int64; overload; forward;
    procedure Early;
    begin
      WriteLn(Foo(5), Bar(6));
    end;
    function Foo(X: Int64): Int64;
    begin
      Result := X + 1;
    end;
    function Bar(X: Int64): Int64;
    begin
      Result := X + 2;
    end;
    begin
      WriteLn(Foo(1), Bar(3));
      Early();
      Go();
    end.
    ''', '25' + #10 +
    '68' + #10 +
    'fa.Foo' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_GenericMethodUsesItsUnitsGenerics;
begin
  AddUnit('ga', '''
    unit ga;
    interface
    function Id<T>(A: T): T;
    implementation
    function Id<T>(A: T): T;
    begin
      Result := A;
    end;
    end.
    ''');
  AddUnit('gb', '''
    unit gb;
    interface
    uses ga;
    type
      TQ<T> = class
        function D<U>(A: U): U;
      end;
    implementation
    function TQ<T>.D<U>(A: U): U;
    begin
      Result := Id<U>(A);
    end;
    end.
    ''');
  AssertPrints('method', '''
    program p;
    uses gb;
    var
      Q: TQ<string>;
    begin
      Q := TQ<string>.Create();
      WriteLn(Q.D<Int>(1), Q.D<string>('a'));
    end.
    ''', '1a' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_GenericUsesItsUnitsPrivateTypes;
begin
  AddUnit('gp', '''
    unit gp;
    interface
    type
      TBox<T> = class
        F: T;
        function Wrap: string;
      end;
      TPlain = class
        function Go<T>(A: T): Int;
      end;
    implementation
    uses SysUtils;
    type
      TKind = (kA, kB, kC);
      TSub = kB..kC;
      TKinds = set of TKind;
      TCounts = array[TKind] of Int;
      TDyn = array of TKind;
      PRec = ^TRec;
      TRec = record
        X, Y: Int;
        A: array[0..2] of string;
        static function Z: Int;
      end;
      TTwice = reference to function(A: Int): Int;
      ICount = interface
        function Q: Int;
      end;
      TFwd = class;
      THolder = class
        H: TFwd;
      end;
      TFwd = class(TObject, ICount)
        const C = 9;
        static var S: Int;
        function Q: Int;
        procedure V; virtual;
        property R: Int read Q;
      end;
      TSub2 = class(TFwd)
        procedure V; override;
      end;
      TFwdClass = class of TFwd;
      TWrap<T> = class
        V: T;
        K: TKind;
        R: TRec;
        function Up: T;
      end;
      TWrapR<T> = record
        V: T;
      end;
    static function TRec.Z: Int;
    begin
      Result := 3;
    end;
    function TFwd.Q: Int;
    begin
      Result := 5 + S;
    end;
    procedure TFwd.V;
    begin
      Inc(S);
    end;
    procedure TSub2.V;
    begin
      inherited V();
      Inc(S, 10);
    end;
    function TWrap<T>.Up: T;
    begin
      Result := V;
    end;
    function Help<T>(A: T): T;
    var
      W: TWrap<T>;
    begin
      W := TWrap<T>.Create();
      W.V := A;
      Result := W.Up();
    end;
    function TBox<T>.Wrap: string;
    var
      W: TWrap<T>;
      WR: TWrapR<T>;
      R: TRec;
      P: PRec;
      H: THolder;
      I: ICount;
      S: TKinds;
      N: TCounts;
      D: TDyn;
      C: TFwdClass;
      F2: TTwice;
      K: TSub;
    begin
      W := TWrap<T>.Create();
      W.V := Help<T>(F);
      W.K := kC;
      WR.V := F;
      R.A[1] := 'arr';
      R.X := TRec.Z();
      W.R := R;
      P := @R;
      P^.Y := 4;
      H := THolder.Create();
      H.H := TSub2.Create();
      H.H.V();
      I := H.H;
      S := [kA, kC];
      N[kB] := 7;
      SetLength(D, 2);
      D[1] := kC;
      C := TFwd;
      F2 := function(A: Int): Int begin Result := A * 2; end;
      K := kC;
      Result := W.R.A[1] + IntToStr(R.Y + R.X) + ' ' + IntToStr(I.Q()) + ' ' +
        IntToStr(H.H.R) + ' ' + IntToStr(N[kB]) + IntToStr(Ord(D[1])) +
        C.ClassName + IntToStr(F2(4)) + IntToStr(TFwd.C) + IntToStr(Ord(K));
      if W.K in S then
        Result := Result + '!';
    end;
    function TPlain.Go<T>(A: T): Int;
    var
      K: TKind;
    begin
      K := kB;
      Result := Ord(K);
    end;
    end.
    ''');
  AssertPrints('private types', '''
    program p;
    uses gp;
    type
      TKind = (kC, kD);
    var
      B: TBox<string>;
      Q: TPlain;
    begin
      B := TBox<string>.Create();
      WriteLn(B.Wrap());
      Q := TPlain.Create();
      WriteLn(Q.Go<Int>(1), Ord(kC));
    end.
    ''', 'arr7 16 16 72TFwd892!' + #10 +
    '10' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_PrivateTypesOfOneName;
begin
  AddUnit('pa', '''
    unit pa;
    interface
    type
      TBoxa<T> = class
        function W: Int;
      end;
    implementation
    type
      TRec = record
        Fa: Int;
      end;
      TKind = (fa, onlya);
      TWrapa<T> = class
        F: T;
      end;
    function Helpa<T>(A: T): T;
    var
      W: TWrapa<T>;
    begin
      W := TWrapa<T>.Create();
      W.F := A;
      Result := W.F;
    end;
    function TBoxa<T>.W: Int;
    var
      R: TRec;
      K: TKind;
    begin
      K := onlya;
      R.Fa := Helpa<Int>(10);
      Result := R.Fa + Ord(K);
    end;
    end.
    ''');
  AddUnit('pb', '''
    unit pb;
    interface
    type
      TBoxb<T> = class
        function W: Int;
      end;
    implementation
    type
      TRec = record
        Fb: Int;
      end;
      TKind = (fb, onlyb);
      TWrapb<T> = class
        F: T;
      end;
    function Helpb<T>(A: T): T;
    var
      W: TWrapb<T>;
    begin
      W := TWrapb<T>.Create();
      W.F := A;
      Result := W.F;
    end;
    function TBoxb<T>.W: Int;
    var
      R: TRec;
      K: TKind;
    begin
      K := onlyb;
      R.Fb := Helpb<Int>(20);
      Result := R.Fb + Ord(K);
    end;
    end.
    ''');
  AddUnit('pc', '''
    unit pc;
    interface
    type
      TRec = record
        A: Int;
      end;
      TKind = (cA, cB, cMore);
    implementation
    end.
    ''');
  AssertPrints('one name', '''
    program p;
    uses pc, pa, pb;
    var
      R: TRec;
      K: TKind;
      A: TBoxa<string>;
      B: TBoxb<string>;
    begin
      R.A := 1;
      K := cMore;
      A := TBoxa<string>.Create();
      B := TBoxb<string>.Create();
      WriteLn(R.A, Ord(K), ' ', A.W(), ' ', B.W());
    end.
    ''', '12 11 21' + #10);
end;

procedure TE2EUnitScopeTests.TestCompile_PrivateNamesAreRefused;
begin
  AddUnit('pa', '''
    unit pa;
    interface
    type
      TBoxa<T> = class
        function W: Int;
      end;
    implementation
    type
      TRec = record
        Fa: Int;
      end;
      TKind = (fa, onlya);
      TWrapa<T> = class
        F: T;
      end;
    function Helpa<T>(A: T): T;
    var
      W: TWrapa<T>;
    begin
      W := TWrapa<T>.Create();
      W.F := A;
      Result := W.F;
    end;
    function TBoxa<T>.W: Int;
    var
      R: TRec;
      K: TKind;
    begin
      K := onlya;
      R.Fa := Helpa<Int>(10);
      Result := R.Fa + Ord(K);
    end;
    end.
    ''');
  AddUnit('pb', '''
    unit pb;
    interface
    type
      TBoxb<T> = class
        function W: Int;
      end;
    implementation
    type
      TRec = record
        Fb: Int;
      end;
      TKind = (fb, onlyb);
      TWrapb<T> = class
        F: T;
      end;
    function Helpb<T>(A: T): T;
    var
      W: TWrapb<T>;
    begin
      W := TWrapb<T>.Create();
      W.F := A;
      Result := W.F;
    end;
    function TBoxb<T>.W: Int;
    var
      R: TRec;
      K: TKind;
    begin
      K := onlyb;
      R.Fb := Helpb<Int>(20);
      Result := R.Fb + Ord(K);
    end;
    end.
    ''');
  AddUnit('pc', '''
    unit pc;
    interface
    type
      TRec = record
        A: Int;
      end;
      TKind = (cA, cB, cMore);
    implementation
    end.
    ''');
  AssertRefused('type', '''
    program p;
    uses pa, pb;
    var
      R: TRec;
    begin
      WriteLn(1);
    end.
    ''',
    'Unknown type ''TRec''');
  AssertRefused('qualified type', '''
    program p;
    uses pa, pb;
    var
      R: pa.TRec;
    begin
      WriteLn(1);
    end.
    ''',
    'Unknown type ''pa.TRec''');
  AssertRefused('member', '''
    program p;
    uses pa, pb;
    begin
      WriteLn(Ord(onlya));
    end.
    ''',
    'Undeclared identifier ''onlya'' at');
  AssertRefused('generic type', '''
    program p;
    uses pa, pb;
    var
      W: TWrapa<Int>;
    begin
      WriteLn(1);
    end.
    ''',
    'Unknown type ''TWrapa<Int>''');
  AssertRefused('generic routine', '''
    program p;
    uses pa, pb;
    begin
      WriteLn(Helpa<Int>(1));
    end.
    ''',
    'Undeclared function ''Helpa<Int>'' at');
end;

procedure TE2EUnitScopeTests.TestRun_RaiseThroughAnotherObjectsGeneric;
const
  Kinds: array[0..1] of string = ('internal', 'external');
  UnitSrc = '''
    unit AsmBox;
    interface
    type
      TBox<T> = class
        Kept: T;
        function Put(const A: T; AFail: Boolean): T;
        destructor Destroy; override;
      end;
    var
      Freed: Int;
    function UnitBox(AFail: Boolean): string;
    implementation
    uses SysUtils;
    destructor TBox<T>.Destroy;
    begin
      Inc(Freed);
      inherited Destroy();
    end;
    function TBox<T>.Put(const A: T; AFail: Boolean): T;
    var
      Other: TBox<T>;
    begin
      Other := TBox<T>.Create();
      Other.Kept := A;
      if AFail then
        raise Exception.Create('put');
      Kept := Other.Kept;
      Result := Kept;
    end;
    function UnitBox(AFail: Boolean): string;
    var
      B: TBox<string>;
    begin
      B := TBox<string>.Create();
      Result := B.Put('unit' + IntToStr(Freed), AFail);
    end;
    end.
    ''';
  ProgSrc = '''
    program p;
    uses SysUtils, AsmBox;
    function ProgBox(AFail: Boolean): string;
    var
      B: TBox<string>;
    begin
      B := TBox<string>.Create();
      Result := B.Put('prog' + IntToStr(Freed), AFail);
    end;
    var
      I: Int;
    begin
      WriteLn(UnitBox(False), ' ', ProgBox(False), ' ', Freed);
      for I := 1 to 3 do
        try
          if I = 2 then
            WriteLn(UnitBox(True))
          else
            WriteLn(ProgBox(True));
        except
          on E: Exception do
            WriteLn(E.Message, ' ', Freed);
        end;
    end.
    ''';
var
  A, L: Int;
  Output: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  for A := 0 to 1 do
    for L := 0 to 1 do
    begin
      AddUnit('asmbox', UnitSrc);
      SetLength(FCompilerArgs, 4);
      FCompilerArgs[0] := '--assembler';
      FCompilerArgs[1] := Kinds[A];
      FCompilerArgs[2] := '--linker';
      FCompilerArgs[3] := Kinds[L];
      CompileAndRunInScratch(ProgSrc, Output, Code);
      FCompilerArgs := nil;
      AssertEquals(Kinds[A] + ' assembler, ' + Kinds[L] + ' linker',
        'unit0 prog2 4' + #10 + 'put 6' + #10 + 'put 8' + #10 + 'put 10' + #10,
        Output);
    end;
end;

procedure TE2EUnitScopeTests.TestRun_StaticVarNameList;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('in a program', '''
    program p;
    type
      T = class
        static var A, B: Int;
      end;
      R = record
        static var P, Q: Int;
        X: Int;
      end;
    begin
      T.A := 2;
      T.B := 5;
      R.P := 7;
      R.Q := 9;
      WriteLn(T.A, ' ', T.B, ' ', R.P, ' ', R.Q);
    end.
    ''',
    '2 5 7 9' + #10);
  AddUnit('us', '''
    unit us;
    interface
    type
      T = class
        static var A, B: Int;
        private static var S, U: string;
        public static function G: string;
      end;
      R = record
        static var P, Q: Int;
        X: Int;
      end;
    implementation
    function T.G: string;
    begin
      U := 'a';
      Result := S + U;
    end;
    end.
    ''');
  AssertPrints('of a used unit', '''
    program p;
    uses us;
    begin
      T.A := 2;
      T.B := 5;
      R.P := 7;
      R.Q := 9;
      WriteLn(T.A, ' ', T.B, ' ', T.G(), ' ', R.P, ' ', R.Q);
    end.
    ''',
    '2 5 a 7 9' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_EnumerationInAGenericsHeading;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('class and record', '''
    program p;
    type
      G<T> = class
        X: set of (qa, qb);
        Y: array of set of (qc, qd);
      end;
      R<T> = record
        Z: set of (ra, rb);
        W: T;
      end;
    var
      A: G<Int>;
      B: R<Int>;
    begin
      A := G<Int>.Create();
      A.X := [qb];
      B.Z := [ra];
      B.W := 3;
      WriteLn(qb in A.X, ' ', B.W);
    end.
    ''',
    'True 3' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_GenericBindsItsUnitsInstance;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ub', '''
    unit ub;
    interface
    type
      TBag<T> = class
        static var Cnt: Int;
        static function Sz: Int;
      end;
    implementation
    function TBag<T>.Sz: Int;
    begin
      Result := SizeOf(T);
    end;
    end.
    ''');
  AddUnit('ua', '''
    unit ua;
    interface
    uses ub;
    type
      TRec = record
        A, B, C: Int64;
      end;
    function Q<X>: Int;
    function Z<X>: Int;
    implementation
    function Q<X>: Int;
    begin
      Inc(TBag<TRec>.Cnt);
      Result := TBag<TRec>.Cnt;
    end;
    function Z<X>: Int;
    begin
      Result := TBag<TRec>.Sz();
    end;
    end.
    ''');
  AssertPrints('static members', '''
    program p;
    uses ua, ub;
    type
      TRec = record
        A: Byte;
      end;
    begin
      TBag<TRec>.Cnt := 100;
      Inc(TBag<TRec>.Cnt);
      WriteLn(TBag<TRec>.Cnt);
      WriteLn(101);
      WriteLn(Q<Int>());
      WriteLn(Z<Int>());
    end.
    ''',
    '101' + #10 + '101' + #10 + '1' + #10 + '24' + #10);
  AddUnit('ua', '''
    unit ua;
    interface
    uses Generics.Collections;
    type
      TNode = class
        V: Int;
      end;
    function Q<X>: Int;
    implementation
    function Q<X>: Int;
    var
      L: TList<TNode>;
    begin
      L := TList<TNode>.Create();
      L.Add(TNode.Create());
      L[0].V := 5;
      Result := L[0].V;
    end;
    end.
    ''');
  AssertPrints('a list', '''
    program p;
    uses ua, Generics.Collections;
    type
      TNode = class
        W: string;
      end;
    var
      L: TList<TNode>;
    begin
      L := TList<TNode>.Create();
      L.Add(TNode.Create());
      WriteLn(Q<Int>());
    end.
    ''',
    '5' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_PrivateTypeInAListOfAGeneric;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    uses Generics.Collections;
    function Q<X>(A: X): Int;
    implementation
    type
      TNode = class
        V: Int;
        Sub: TList<TNode>;
      end;
      TNodeList = TList<TNode>;
    function Q<X>(A: X): Int;
    var
      L: TNodeList;
      N: TNode;
    begin
      L := TNodeList.Create();
      N := TNode.Create();
      N.V := 3;
      L.Add(N);
      Result := 0;
      for N in L do Inc(Result, N.V);
    end;
    end.
    ''');
  AssertPrints('for-in over a list', '''
    program p;
    uses ua;
    begin
      WriteLn(Q<Int>(1));
    end.
    ''',
    '3' + #10);
  AddUnit('ua', '''
    unit ua;
    interface
    uses Generics.Collections;
    function Q<X>(A: X): Int;
    implementation
    type
      TNode = class
        V: Int;
      end;
      TR = record
        A: Int;
      end;
      TNodes = TList<TNode>;
    function Q<X>(A: X): Int;
    var
      D: TDictionary<string, TList<TNode>>;
      L: TList<TR>;
      R: TR;
    begin
      D := TDictionary<string, TList<TNode>>.Create();
      D.Add('a', TNodes.Create());
      D.Items['a'].Add(TNode.Create());
      D.Items['a'][0].V := 4;
      WriteLn(D.Items['a'][0].V);
      L := TList<TR>.Create();
      R.A := 4;
      L.Add(R);
      WriteLn(L[0].A);
      Result := 0;
    end;
    end.
    ''');
  AssertPrints('a dictionary of lists, a list of records', '''
    program p;
    uses ua;
    begin
      WriteLn(Q<Int>(1));
    end.
    ''',
    '4' + #10 + '4' + #10 + '0' + #10);
end;

procedure TE2EUnitScopeTests.TestCompile_GenericNamesNoPrivateOfAUsedUnit;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    function Dummy: Int;
    implementation
    type
      TNode = class
        V: Int;
      end;
    function Dummy: Int;
    begin
      Result := TNode.Create().V;
    end;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua;
    function Q<X>(A: X): Int;
    implementation
    function Q<X>(A: X): Int;
    var
      N: ua.TNode;
    begin
      N := nil;
      Result := 1;
    end;
    end.
    ''');
  AssertRefused('a routine, qualified', '''
    program p;
    uses ub;
    begin
      WriteLn(Q<Int>(1));
    end.
    ''',
    'Unknown type ''ua.TNode''');
  AddUnit('ua', '''
    unit ua;
    interface
    function Dummy: Int;
    implementation
    type
      TNode = class
        V: Int;
      end;
    function Dummy: Int;
    begin
      Result := TNode.Create().V;
    end;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua;
    type
      TB<X> = class
        function Q: Int;
      end;
    implementation
    function TB<X>.Q: Int;
    begin
      Result := ua.TNode.Create().V;
    end;
    end.
    ''');
  AssertRefused('a method, qualified', '''
    program p;
    uses ub;
    begin
      WriteLn(TB<Int>.Create().Q());
    end.
    ''',
    'Undeclared identifier ''TNode''');
  AddUnit('ua', '''
    unit ua;
    interface
    function Dummy: Int;
    implementation
    type
      TNode = class
        V: Int;
      end;
    function Dummy: Int;
    begin
      Result := TNode.Create().V;
    end;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua;
    function Q<X>(A: X): Int;
    implementation
    function Q<X>(A: X): Int;
    var
      N: TNode;
    begin
      N := nil;
      Result := 1;
    end;
    end.
    ''');
  AssertRefused('a routine', '''
    program p;
    uses ub;
    begin
      WriteLn(Q<Int>(1));
    end.
    ''',
    'Unknown type ''TNode''');
  AddUnit('ua', '''
    unit ua;
    interface
    function Dummy: Int;
    implementation
    type
      TNode = class
        V: Int;
      end;
    function Dummy: Int;
    begin
      Result := TNode.Create().V;
    end;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua;
    type
      TB<X> = class
        function Q: Int;
      end;
    implementation
    function TB<X>.Q: Int;
    begin
      Result := TNode.Create().V;
    end;
    end.
    ''');
  AssertRefused('a method', '''
    program p;
    uses ub;
    begin
      WriteLn(TB<Int>.Create().Q());
    end.
    ''',
    'Undeclared identifier ''TNode''');
  AddUnit('ua', '''
    unit ua;
    interface
    function Dummy: Int;
    implementation
    var
      G: Int;
    const
      K = 4;
    function Dummy: Int;
    begin
      Result := G;
    end;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua;
    type
      TB<X> = class
        function Q: Int;
      end;
    implementation
    function TB<X>.Q: Int;
    begin
      Result := ua.G;
    end;
    end.
    ''');
  AssertRefused('a variable', '''
    program p;
    uses ub;
    begin
      WriteLn(TB<Int>.Create().Q());
    end.
    ''',
    'Identifier ''G'' not declared in unit ''ua''');
  AddUnit('ua', '''
    unit ua;
    interface
    function Dummy: Int;
    implementation
    const
      K = 4;
    function Dummy: Int;
    begin
      Result := K;
    end;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua;
    type
      TB<X> = class
        function Q: Int;
      end;
    implementation
    function TB<X>.Q: Int;
    begin
      Result := K;
    end;
    end.
    ''');
  AssertRefused('a constant', '''
    program p;
    uses ub;
    begin
      WriteLn(TB<Int>.Create().Q());
    end.
    ''',
    'Undeclared identifier ''K''');
  AddUnit('ua', '''
    unit ua;
    interface
    function Dummy: Int;
    implementation
    type
      TNode = class
        V: Int;
      end;
    function Dummy: Int;
    begin
      Result := TNode.Create().V;
    end;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua, Generics.Collections;
    type
      TB<X> = class
        function Q: Int;
      end;
    implementation
    function TB<X>.Q: Int;
    begin
      Result := TList<TNode>.Create().Count;
    end;
    end.
    ''');
  AssertRefused('a type argument', '''
    program p;
    uses ub;
    begin
      WriteLn(TB<Int>.Create().Q());
    end.
    ''',
    'Unknown type ''^TNode'' for field in ''TList<TNode>''');
  AddUnit('ua', '''
    unit ua;
    interface
    uses Generics.Collections;
    function Q<X>(A: X): Int;
    implementation
    type
      TNode = class
        V: Int;
      end;
    function Q<X>(A: X): Int;
    var
      L: TList<TNode>;
    begin
      L := nil;
      Result := 1;
    end;
    end.
    ''');
  AssertRefused('the program', '''
    program p;
    uses ua, Generics.Collections;
    var
      L: TList<ua.TNode>;
    begin
      L := TList<ua.TNode>.Create();
      WriteLn(Q<Int>(1), L.Count);
    end.
    ''',
    'Unknown type ''^ua.TNode'' for field in ''TList<ua.TNode>''');
end;

procedure TE2EUnitScopeTests.TestRun_ClassNamedLikeTheUnwindLabel;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('an array constant', '''
    program p;
    type
      Lunw = class
        const lo: array[0..1] of Int = (4,5);
      end;
    begin
      WriteLn(Lunw.lo[1]);
    end.
    ''',
    '5' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_MemberBesideAComposedName;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('members', '''
    program p;
    type
      T = class
        static var V: Int;
        const A: array[0..1] of Int = (4, 0);
        static function M: Int;
        function I: Int; virtual;
      end;
    var
      T_V: Int;
      T_A: Int;
    function T_M: Int;
    begin
      Result := 6;
    end;
    function T_I: Int;
    begin
      Result := 8;
    end;
    function T.M: Int;
    begin
      Result := 5;
    end;
    function T.I: Int;
    begin
      Result := 7;
    end;
    begin
      T.V := 3;
      WriteLn(T.V, ' ', T_V, ' ', T.A[0] + T_A, ' ', T.M(), ' ', T_M(), ' ', T.Create().I(), ' ', T_I());
    end.
    ''',
    '3 0 4 5 6 7 8' + #10);
  AssertPrints('nested routines', '''
    program p;
    function P_N: Int;
    begin
      Result := 2;
    end;
    function Q_P: Int;
    function N: Int;
    begin
      Result := 1;
    end;
    begin
      Result := N();
    end;
    function Q_P_N: Int;
    begin
      Result := 2;
    end;
    begin
      WriteLn(Q_P(), ' ', Q_P_N());
    end.
    ''',
    '1 2' + #10);
  AssertPrints('a static variable spelt like a C function', '''
    program p;
    type
      sched = class
        static var yield: Int;
      end;
    begin
      sched.yield := 1;
      Sleep(0);
      WriteLn(sched.yield);
    end.
    ''',
    '1' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_FloatStaticVar;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('read by name', '''
    program p;
    type
      T = class
        static var F: Float64;
        static var G: Float32;
      end;
    begin
      T.F := 1.5;
      T.G := 2.5;
      Write(T.F:0:1, ' ');
      WriteLn((T.G * 2):0:1);
    end.
    ''',
    '1.5 5.0' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_PropertyOverStaticVar_Receiver;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('calls and an index', '''
    program p;
    type
      T = class
        static var F: Int;
        V: Int;
        destructor Destroy; override;
        property P: Int read F write F;
      end;
    destructor T.Destroy;
    begin
      Inc(F, 0);
      inherited Destroy();
    end;
    var
      G: T;
      A: array[0..1] of T;
    function Mk: T;
    begin
      WriteLn('mk');
      Result := G;
    end;
    function Ix: Int;
    begin
      WriteLn('ix');
      Result := 0;
    end;
    begin
      G := T.Create();
      A[0] := G;
      T.F := 4;
      WriteLn(Mk().P);
      Mk().P := 7;
      WriteLn(T.F);
      A[Ix()].P := 8;
      WriteLn(T.F);
      Inc(Mk().P);
      WriteLn(T.F);
      WriteLn(Mk().P);
      WriteLn('free');
    end.
    ''',
    'mk' + #10 +
    '4' + #10 +
    'mk' + #10 +
    '7' + #10 +
    'ix' + #10 +
    '8' + #10 +
    'mk' + #10 +
    '9' + #10 +
    'mk' + #10 +
    '9' + #10 +
    'free' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_PropertyOverStaticVar_ReceiverValues;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('each type', '''
    program prg;
    uses SysUtils, ClassicPascalTypes;
    type
      T = class;
      TArr = array of string;
      TBig = set of 0..200;
      TSmall = set of 0..7;
      TRec = record
        A, B: Int;
        S: string;
        function Tw: Int;
      end;
      TCb = reference to function(X: Int): Int;
      TM = function(X: Int): Int;
      TFix = array[0..2] of Int;
      TC = class of T;
      T = class
        N: Int;
        static var FD: Double;
        static var FG: Single;
        static var FA: TArr;
        static var FX: TFix;
        static var FR: TRec;
        static var FB: TBig;
        static var FM: TSmall;
        static var FC: TCb;
        static var FP: TM;
        static var FE: Byte;
        static var FK: TC;
        static var FO: T;
        [Weak] static var FW: T;
        property D: Double read FD write FD;
        property G: Single read FG write FG;
        property A: TArr read FA write FA;
        property X: TFix read FX write FX;
        property R: TRec read FR write FR;
        property B: TBig read FB write FB;
        property M: TSmall read FM write FM;
        property C: TCb read FC write FC;
        property P: TM read FP write FP;
        property E: Byte read FE write FE;
        property K: TC read FK write FK;
        property O: T read FO write FO;
        property W: T read FW write FW;
        destructor Destroy; override;
      end;
      TS = record
        S: string;
        N: Int;
        static var F: Int;
        property P: Int read F write F;
      end;
    var
      G: T;
    function TRec.Tw: Int;
    begin
      Result := A * 2;
    end;
    destructor T.Destroy;
    begin
      Write('~', N, ' ');
      inherited Destroy();
    end;
    function Mk: T;
    begin
      Write('mk ');
      Result := G;
    end;
    function MkS: TS;
    begin
      Write('mks ');
      Result.S := 'long' + IntToStr(G.N);
    end;
    function Dbl(X: Int): Int;
    begin
      Result := X * 2;
    end;
    procedure ByV(R: TRec);
    begin
      Write(R.S, R.A, ' ');
    end;
    procedure ByC(const R: TRec);
    begin
      Write(R.S, R.A, ' ');
    end;
    procedure OpenA(const A: array of string);
    begin
      Write(Length(A), ' ');
    end;
    procedure FixA(const A: TFix);
    begin
      Write(A[1], ' ');
    end;
    var
      Z: TArr;
      L: TRec;
      F: TFix;
      S: string;
      Q: T;
      C2: TCb;
      P2: TM;
    begin
      G := T.Create();
      G.N := 1;
      Mk().D := 1.5;
      WriteLn(Mk().D:0:2);
      WriteLn((Mk().D * 2):0:1);
      if Mk().D > 1 then WriteLn('gt');
      Mk().G := 2.5;
      WriteLn(Mk().G:0:2);
      Z := ['x', 'y', 'z'];
      Mk().A := Z;
      for S in Mk().A do Write(S);
      WriteLn();
      WriteLn(High(Mk().A), Mk().A[2]);
      OpenA(Mk().A);
      WriteLn();
      Mk().A[1] := 'yy';
      WriteLn(G.A[1]);
      F[1] := 9;
      Mk().X := F;
      WriteLn(Mk().X[1]);
      FixA(Mk().X);
      WriteLn();
      F := Mk().X;
      WriteLn(F[1]);
      L.A := 4;
      L.S := 'ls';
      Mk().R := L;
      ByV(Mk().R);
      ByC(Mk().R);
      WriteLn(Mk().R.Tw());
      Mk().B := [3, 150];
      WriteLn(150 in Mk().B, 151 in Mk().B, (Mk().B * [3]) = [3]);
      Mk().M := [3];
      WriteLn(3 in Mk().M, Mk().M = [3]);
      Mk().C := function(X: Int): Int
      begin
        Result := X + 1;
      end;
      C2 := Mk().C;
      WriteLn(C2(4));
      Mk().P := @Dbl;
      P2 := Mk().P;
      WriteLn(P2(4));
      WriteLn(Assigned(Mk().P));
      Mk().E := 200;
      Inc(Mk().E, 50);
      WriteLn(Mk().E);
      Mk().K := T;
      Q := Mk().K.Create();
      Q.N := 7;
      WriteLn(Mk().K.ClassName);
      Mk().O := Q;
      Mk().W := Q;
      WriteLn(Mk().W.N, Mk().W = Q, Mk().W <> nil);
      Mk().O.N := 8;
      WriteLn(Mk().O.N);
      Mk().O := nil;
      Q := nil;
      WriteLn(Mk().W = nil);
      WriteLn(MkS().P * 0);
      WriteLn('.');
      WriteLn('s' + Mk().A[0] + Mk().R.S);
      case Mk().E of
        0..10: WriteLn('a');
        250: WriteLn('b');
      end;
      G.C := nil;
      C2 := nil;
      Mk().A := nil;
      WriteLn('end');
    end.
    ''',
    'mk mk 1.50' + #10 +
    'mk 3.0' + #10 +
    'mk gt' + #10 +
    'mk mk 2.50' + #10 +
    'mk mk xyz' + #10 +
    'mk 2mk z' + #10 +
    'mk 3 ' + #10 +
    'mk yy' + #10 +
    'mk mk 9' + #10 +
    'mk 9 ' + #10 +
    'mk 9' + #10 +
    'mk mk ls4 mk ls4 mk 8' + #10 +
    'mk mk Truemk Falsemk True' + #10 +
    'mk mk Truemk True' + #10 +
    'mk mk 5' + #10 +
    'mk mk 8' + #10 +
    'mk True' + #10 +
    'mk mk mk 250' + #10 +
    'mk mk mk T' + #10 +
    'mk mk mk 7mk Truemk True' + #10 +
    'mk mk 8' + #10 +
    'mk ~8 mk True' + #10 +
    'mks 0' + #10 +
    '.' + #10 +
    'mk mk sxls' + #10 +
    'mk b' + #10 +
    'mk end' + #10 +
    '~1 ');
end;

procedure TE2EUnitScopeTests.TestRun_PropertyOverStaticVar_ReceiverReleased;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('a new object', '''
    program prg;
    uses SysUtils;
    type
      T = class;
      TArr = array of string;
      IFoo = interface
        function Id: Int;
      end;
      TImp = class(IFoo)
        function Id: Int;
      end;
      TRec = record
        A, B: Int;
        S: string;
      end;
      TCb = reference to function: Int;
      T = class
        N: Int;
        static var F: Int;
        static var FS: string;
        static var FA: TArr;
        static var FT: array[0..2] of Int;
        static var FR: TRec;
        static var FI: IFoo;
        static var FO: T;
        destructor Destroy; override;
        property P: Int read F write F;
        property S: string read FS write FS;
        property A: TArr read FA write FA;
        property R: TRec read FR write FR;
        property I: IFoo read FI write FI;
        property O: T read FO write FO;
      end;
      R2 = record
        N: Int;
        static var F: Int;
        property P: Int read F write F;
      end;
    var
      G: T;
      Arr: array[0..1] of T;
      RG: R2;
      RA: array[0..1] of R2;
      Shared: T;
    destructor T.Destroy;
    begin
      Write('~', N, ' ');
      inherited Destroy();
    end;
    function TImp.Id: Int;
    begin
      Result := 42;
    end;
    function Mk: T;
    begin
      Write('mk ');
      Result := G;
    end;
    function Fresh: T;
    begin
      Result := T.Create();
      Result.N := 5;
      Write('new ');
    end;
    function Ix: Int;
    begin
      Write('ix ');
      Result := 0;
    end;
    function MkR: R2;
    begin
      Write('mkr ');
      Result := RG;
    end;
    function V: Int;
    begin
      Write('v ');
      Result := 6;
    end;
    function VS: string;
    begin
      Write('vs ');
      Result := 'q' + IntToStr(6);
    end;
    function VA: TArr;
    begin
      Write('va ');
      Result := ['a', 'b'];
    end;
    function VR: TRec;
    begin
      Write('vr ');
      Result.A := 2;
      Result.S := 'r';
    end;
    function VI: IFoo;
    begin
      Write('vi ');
      Result := TImp.Create();
    end;
    function VO: T;
    begin
      Write('vo ');
      Result := G;
    end;
    procedure VarP(var X: Int);
    begin
      X := X + 1;
    end;
    procedure Show(const X: string);
    begin
      Write('[', X, '] ');
    end;
    procedure Boom;
    begin
      raise Exception.Create('x');
    end;
    var
      Z: TArr;
      L: TRec;
      C: TCb;
      K: Int;
    begin
      G := T.Create();
      G.N := 1;
      Arr[0] := G;
      Arr[1] := G;
      Mk().P := 7;
      WriteLn(Mk().P);
      Arr[Ix()].P := 8;
      WriteLn(Arr[Ix()].P);
      Inc(Mk().P);
      WriteLn(G.P);
      Mk().S := 'abc';
      WriteLn(Mk().S);
      Show(Mk().S + 'd');
      WriteLn(Length(Mk().S));
      Z := ['x', 'y'];
      Mk().A := Z;
      WriteLn(Mk().A[1], Length(Mk().A));
      L.A := 3;
      L.S := 'rec';
      Mk().R := L;
      WriteLn(Mk().R.S, Mk().R.A);
      L := Mk().R;
      WriteLn(L.S);
      Mk().I := TImp.Create();
      WriteLn(Mk().I.Id());
      Mk().O := G;
      WriteLn(Mk().O.N);
      Mk().O := nil;
      WriteLn(Mk().O = nil);
      WriteLn(Fresh().P * 0);
      WriteLn('after');
      Fresh().S := 'zz';
      WriteLn('after2');
      K := Fresh().N + Fresh().P * 0;
      WriteLn(K);
      Show(Fresh().S);
      WriteLn('after3');
      if (Mk().P > 100) and (Fresh().P > 0) then WriteLn('no') else WriteLn('short');
      while Mk().P < 0 do WriteLn('no');
      for K := 0 to 1 do Write(Fresh().P * 0);
      WriteLn();
      RA[Ix()].P := 4;
      WriteLn(RA[Ix()].P);
      WriteLn(MkR().P * 0);
      C := function: Int
      begin
        Result := Mk().P * 0;
      end;
      WriteLn(C());
      case Mk().P of
        9: WriteLn('nine');
        else WriteLn('other');
      end;
      try
        Fresh().S := 'a' + IntToStr(1 div (Ix() * 0));
      except
        on E: Exception do WriteLn('caught');
      end;
      Mk().P := V();
      Mk().S := VS();
      Mk().A := VA();
      Mk().R := VR();
      Mk().I := VI();
      Mk().O := VO();
      Arr[Ix()].P := V();
      RA[Ix()].P := V();
      WriteLn();
      Fresh().P := V();
      WriteLn('.');
      Fresh().S := VS();
      WriteLn('.');
      Fresh().A := VA();
      WriteLn('.');
      Fresh().R := VR();
      WriteLn('.');
      Fresh().I := VI();
      WriteLn('.');
      Fresh().O := VO();
      WriteLn('.');
      G.O := nil;
      G.I := nil;
      WriteLn('end');
    end.
    ''',
    'mk mk 7' + #10 +
    'ix ix 8' + #10 +
    'mk 9' + #10 +
    'mk mk abc' + #10 +
    'mk [abcd] mk 3' + #10 +
    'mk mk ymk 2' + #10 +
    'mk mk recmk 3' + #10 +
    'mk rec' + #10 +
    'mk mk 42' + #10 +
    'mk mk 1' + #10 +
    'mk mk True' + #10 +
    'new 0' + #10 +
    '~5 after' + #10 +
    'new ~5 after2' + #10 +
    'new new ~5 ~5 5' + #10 +
    'new [zz] ~5 after3' + #10 +
    'mk short' + #10 +
    'mk new 0~5 new 0~5 ' + #10 +
    'ix ix 4' + #10 +
    'mkr 0' + #10 +
    'mk 0' + #10 +
    'mk nine' + #10 +
    'new ix ~5 caught' + #10 +
    'mk v mk vs mk va mk vr mk vi mk vo ix v ix v ' + #10 +
    'new v ~5 .' + #10 +
    'new vs ~5 .' + #10 +
    'new va ~5 .' + #10 +
    'new vr ~5 .' + #10 +
    'new vi ~5 .' + #10 +
    'new vo ~5 .' + #10 +
    'end' + #10 +
    '~1 ');
end;

procedure TE2EUnitScopeTests.TestRun_PropertyOverStaticVar_WrittenThrough;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('elements and a default property', '''
    program p;
    uses SysUtils, Generics.Collections;
    type
      TArr = array of Int;
      T = class
        static var FA: TArr;
        static var FS: string;
        static var FL: TList<Int>;
        property A: TArr read FA;
        property S: string read FS write FS;
        property L: TList<Int> read FL write FL;
        static property SA: TArr read FA write FA;
      end;
    var
      G: T;
    function Mk: T;
    begin
      Write('mk ');
      Result := G;
    end;
    function Ix: Int;
    begin
      Write('ix ');
      Result := 1;
    end;
    begin
      G := T.Create();
      T.FA := [1, 2, 3];
      T.FS := 'abq';
      T.FL := TList<Int>.Create();
      T.FL.Add(4);
      Write(Chr(Mk().S[2]), ' ');
      Mk().A[Ix()] := 7;
      Write(T.FA[1], ' ', G.A[1], ' ');
      Mk().S[0] := Ord('z');
      Write(Copy(T.FS, 0, 1));
      T.SA[0] := 8;
      G.SA[2] := 3;
      Write(T.FA[0], ' ');
      Mk().L[0] := 5;
      Write(G.L[0], ' ');
      G.L[0] := 9;
      Write(T.FL[0], ' ', T.FA[2], ' ');
    end.
    ''',
    'mk q mk ix 7 7 mk z8 mk 5 9 3 ');
end;

procedure TE2EUnitScopeTests.TestRun_QualifiedCall;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    function Conv(A: Int): Int;
    procedure Bar;
    implementation
    function Conv(A: Int): Int;
    begin
      Result := A + 1;
    end;
    procedure Bar;
    begin
      WriteLn(9);
    end;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    type
      Conv = Byte;
    implementation
    end.
    ''');
  AssertPrints('beside a type and a variable', '''
    program p;
    uses ua, ub;
    var
      Bar: Int;
    begin
      WriteLn(ua.Conv(300));
      WriteLn(ua.Conv(300));
      ua.Bar();
    end.
    ''',
    '301' + #10 + '301' + #10 + '9' + #10);
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TF = function(A: Int): Int;
    var
      FV: TF;
    type
      Conv = Byte;
    function Ov(A: Int): Int;
    function G<T>(A: T): T;
    implementation
    function K(A: Int): Int;
    begin
      Result := A + 1;
    end;
    function Ov(A: Int): Int;
    begin
      Result := A + 2;
    end;
    function G<T>(A: T): T;
    begin
      Result := A;
    end;
    initialization
    FV := @K;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua;
    type
      FV = Byte;
      Ov = Byte;
    function Conv(A: Int): Int;
    implementation
    function Conv(A: Int): Int;
    begin
      Result := A;
    end;
    end.
    ''');
  AssertPrints('casts, own routines', '''
    program p;
    uses ua, ub;
    var
      Foo: Int;
    function Bar(A: Int): Int;
    begin
      Result := A + 3;
    end;
    begin
      WriteLn(ua.FV(4));
      WriteLn(ua.FV(8));
      WriteLn(ua.Conv(300));
      WriteLn(ua.Ov(10));
      WriteLn(p.Bar(10));
    end.
    ''',
    '5' + #10 + '9' + #10 + '44' + #10 + '12' + #10 + '13' + #10);
  AddUnit('ua', '''
    unit ua;
    interface
    function G<T>(A: T): T;
    implementation
    function G<T>(A: T): T;
    begin
      Result := A;
    end;
    end.
    ''');
  AssertPrints('a generic function', '''
    program p;
    uses ua;
    begin
      WriteLn(ua.G<Int>(7));
    end.
    ''',
    '7' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_QualifiedProceduralVariable;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TF = function(A: Int): Int;
      TP = procedure(A: Int);
    var
      FV: TF;
      PV: TP;
    implementation
    function K(A: Int): Int;
    begin
      Result := A + 1;
    end;
    procedure P(A: Int);
    begin
      Write(A + 1, ' ');
    end;
    initialization
    FV := @K;
    PV := @P;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    type
      TF = function(A: Int): Int;
      TP = procedure(A: Int);
    var
      FV: TF;
      PV: TP;
    implementation
    function K(A: Int): Int;
    begin
      Result := A + 2;
    end;
    procedure P(A: Int);
    begin
      Write(A + 2, ' ');
    end;
    initialization
    FV := @K;
    PV := @P;
    end.
    ''');
  AddUnit('uc', '''
    unit uc;
    interface
    uses ub, ua;
    procedure R;
    implementation
    procedure R;
    begin
      Write(FV(10), ' ');
      Write(ub.FV(10), ' ');
    end;
    end.
    ''');
  AssertPrints('of two units', '''
    program p;
    uses uc, ua, ub;
    begin
      R();
      Write(ua.FV(10), ' ', ub.FV(10), ' ');
      Write(FV(10), ' ');
      ua.PV(10);
      PV(10);
    end.
    ''',
    '11 12 11 12 12 11 12 ');
end;

procedure TE2EUnitScopeTests.TestCompile_PrivateFieldOfAUnitsGeneric;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TG<T> = class
      private
        FV: T;
      public
        X: Int;
      end;
    implementation
    end.
    ''');
  AssertRefused('read', '''
    program p;
    uses ua;
    var
      G: TG<Int>;
    begin
      G := TG<Int>.Create();
      WriteLn(G.FV);
    end.
    ''',
    '''FV'' is not accessible from here');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TG<T> = class
      private
        FV: T;
      public
        X: Int;
      end;
    implementation
    end.
    ''');
  AssertRefused('written', '''
    program p;
    uses ua;
    var
      G: TG<Int>;
    begin
      G := TG<Int>.Create();
      G.FV := 3;
    end.
    ''',
    '''FV'' is not accessible from here');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TG<T> = class
      private
        FV: T;
        property PV: T read FV write FV;
      end;
    implementation
    end.
    ''');
  AssertRefused('a property', '''
    program p;
    uses ua;
    var
      G: TG<Int>;
    begin
      G := TG<Int>.Create();
      G.PV := 3;
    end.
    ''',
    '''PV'' is not accessible from here');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TG<T> = record
      private
        FV: T;
      end;
    implementation
    end.
    ''');
  AssertRefused('of a record', '''
    program p;
    uses ua;
    var
      G: TG<Int>;
    begin
      G.FV := 3;
    end.
    ''',
    '''FV'' is not accessible from here');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TG<T> = class
      protected
        PT: T;
      end;
    implementation
    end.
    ''');
  AssertRefused('protected', '''
    program p;
    uses ua;
    var
      G: TG<Int>;
    begin
      G := TG<Int>.Create();
      G.PT := 3;
    end.
    ''',
    '''PT'' is not accessible from here');
end;

procedure TE2EUnitScopeTests.TestRun_PrivateFieldInAGenericsUnit;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TG<T> = class
      private
        FV: T;
      protected
        PT: T;
      public
        procedure Cp(O: TG<T>);
        function Get: T;
      end;
      TH<T> = class
      private
        FH: T;
      public
        function Peek(G: TG<T>): T;
      end;
    function Own: Int;
    function Gen<T>(A: T): T;
    implementation
    procedure TG<T>.Cp(O: TG<T>);
    begin
      FV := O.FV;
      Self.FV := O.FV;
    end;
    function TG<T>.Get: T;
    begin
      Result := FV;
    end;
    function TH<T>.Peek(G: TG<T>): T;
    begin
      Result := G.FV;
    end;
    function Own: Int;
    var
      G: TG<Int>;
    begin
      G := TG<Int>.Create();
      G.FV := 4;
      Result := G.FV;
    end;
    function Gen<T>(A: T): T;
    var
      G: TG<T>;
    begin
      G := TG<T>.Create();
      G.FV := A;
      Result := G.FV;
    end;
    end.
    ''');
  AssertPrints('in the unit, a descendant and the program', '''
    program p;
    uses ua;
    type
      TD = class(TG<Int>)
        procedure S;
      end;
      TL<T> = class
      private
        FL: T;
      end;
    procedure TD.S;
    begin
      PT := 3;
      Self.PT := 3;
      Write(Self.PT, ' ');
    end;
    var
      D: TD;
      L: TL<Int>;
      H: TH<string>;
      G: TG<string>;
    begin
      D := TD.Create();
      D.S();
      Write(Own(), ' ', Gen<Int>(5), ' ');
      L := TL<Int>.Create();
      L.FL := 6;
      Write(L.FL, ' ');
      D.Cp(D);
      H := TH<string>.Create();
      G := TG<string>.Create();
      WriteLn(Gen<string>('7'), H.Peek(G), ' ', Length(H.Peek(G)) + 7);
    end.
    ''',
    '3 4 5 6 7 7' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_ExpectedEnumMemberPastNearerNames;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('u2', '''
    unit u2;
    interface
    type
      T = (eA, eB);
    implementation
    end.
    ''');
  AddUnit('ue', '''
    unit ue;
    interface
    const
      eB = 200;
    implementation
    end.
    ''');
  AssertPrints('a constant', '''
    program p;
    uses u2, ue;
    var
      X: T;
    begin
      X := eB;
      WriteLn(Ord(X), ' ', eB);
    end.
    ''',
    '1 200' + #10);
  AddUnit('u2', '''
    unit u2;
    interface
    type
      T = (eA, eB);
    procedure Q(X: T); overload;
    procedure Q(X: Int); overload;
    procedure Q1(X: T);
    type
      TC = class
        procedure M(X: T);
      end;
    implementation
    procedure Q(X: T);
    begin
      Write(Ord(X), ' ');
    end;
    procedure Q(X: Int);
    begin
      Write(X, ' ');
    end;
    procedure Q1(X: T);
    begin
      Write(Ord(X), ' ');
    end;
    procedure TC.M(X: T);
    begin
      Write(Ord(X), ' ');
    end;
    end.
    ''');
  AddUnit('ue', '''
    unit ue;
    interface
    const
      eB = 200;
    implementation
    end.
    ''');
  AssertPrints('each context', '''
    program p;
    uses u2, ue;
    type
      R = record
        F: T;
      end;
    var
      X: T;
      Z: R;
      A: array[0..1] of T;
      S: set of T;
    function G: T;
    begin
      Result := eB;
    end;
    function H: T;
    begin
      Exit(eB);
    end;
    procedure L;
    var
      eB: T;
    begin
      eB := eA;
      X := eB;
      Write(Ord(X), ' ');
    end;
    procedure N(eB: T);
    begin
      X := eB;
      Write(Ord(X), ' ');
    end;
    begin
      X := eB;
      Write(Ord(X), ' ');
      Z.F := eB;
      Write(Ord(Z.F), ' ');
      A[1] := eB;
      Write(Ord(A[1]), ' ');
      Q1(eB);
      Q(eB);
      TC.Create().M(eB);
      Write(Ord(G()), ' ');
      S := [eB];
      Write(eB in S, ' ');
      L();
      N(eA);
      X := eA;
      Write(Ord(X), ' ');
      case T.eB of
        eB: Write(1, ' ');
      end;
      Write(eB, ' ');
      Write(Ord(H()), ' ');
    end.
    ''',
    '1 1 1 1 200 1 1 True 0 0 0 1 200 1 ');
  AddUnit('u2', '''
    unit u2;
    interface
    type
      T = (eA, eB);
    implementation
    end.
    ''');
  AssertPrints('a variable and a constant of the enumeration', '''
    program p;
    uses u2;
    var
      X, eB: T;
    const
      eA: T = T.eB;
    begin
      eB := T.eA;
      X := eB;
      Write(Ord(X), ' ');
      if X = eB then Write(0);
    end.
    ''',
    '0 0');
end;

procedure TE2EUnitScopeTests.TestRun_PropertyOverStaticVar_Called;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('a function', '''
    program q;
    type
      TF = function(A: Int): Int;
      TA = class
        static var F: TF;
        property P: TF read F write F;
        static property S: TF read F;
        function Go: Int;
      end;
    function Nx(A: Int): Int;
    begin
      Result := A + 1;
    end;
    function TA.Go: Int;
    begin
      Result := P(6);
    end;
    var
      A: TA;
    begin
      A := TA.Create();
      A.P := @Nx;
      WriteLn(A.P(4), ' ', TA.S(5), ' ', A.Go());
    end.
    ''',
    '5 6 7' + #10);
  AssertPrints('each form', '''
    program p;
    type
      TF = function(A: Int): Int;
      TP = procedure(A: Int);
      TR = reference to function(A: Int): Int;
      TA = class
        static var F: TF;
        static var Q: TP;
        static var C: TR;
        static function GF: TF;
        property P: TF read F write F;
        property PQ: TP read Q;
        static property S: TF read F;
        static property SQ: TP read Q;
        static property G: TF read GF;
        property PC: TR read C write C;
        function Go: Int;
        static function St: Int;
        procedure Pr;
      end;
      TB = class(TA)
        function Gb: Int;
      end;
    function Nx(A: Int): Int;
    begin
      Result := A + 1;
    end;
    procedure Sh(A: Int);
    begin
      Write('s', A, ' ');
    end;
    function Gx(A: Int): Int;
    begin
      Write('g');
      Result := A;
    end;
    function TA.GF: TF;
    begin
      Result := @Gx;
    end;
    function TA.Go: Int;
    begin
      Result := P(6);
    end;
    function TA.St: Int;
    begin
      Result := S(7);
    end;
    procedure TA.Pr;
    begin
      PQ(7);
    end;
    function TB.Gb: Int;
    begin
      Result := P(8);
    end;
    var
      A: TB;
    function Mk: TA;
    begin
      Write('mk ');
      Result := A;
    end;
    begin
      A := TB.Create();
      A.P := @Nx;
      TA.Q := @Sh;
      Write(Mk().P(4), ' ');
      Mk().PQ(6);
      A.Pr();
      Write(A.Go(), ' ', TA.St(), ' ', A.Gb(), ' ');
      Write(TA.G(10), ' ');
      Write(A.G(11), ' ');
      TA.SQ(12);
      Write(A.S(12), ' ');
      A.PC := function(X: Int): Int
      begin
        Result := X;
      end;
      Write(A.PC(14), ' ');
      Write('b1');
    end.
    ''',
    'mk 5 mk s6 s7 7 8 9 g10 g11 s12 13 14 b1');
end;

procedure TE2EUnitScopeTests.TestRun_OwnConstantInAMethod;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('a global constant', '''
    program prg;
    const
      K = 1;
    type
      T = class
        const K = 5;
        function M: Int;
        static function S: Int;
      end;
    function T.M: Int;
    begin
      Result := K;
    end;
    function T.S: Int;
    begin
      Result := K;
    end;
    begin
      Write(T.Create().M(), ' ', K);
    end.
    ''',
    '5 1');
  AssertPrints('contexts', '''
    program prg;
    const
      K = 1;
    type
      T = class
        const K = 5;
        function A: Int;
        function B: Int;
        function C(K: Int): Int;
        function D: Int;
      end;
      U = class(T)
        function E: Int;
      end;
      E1 = (K2);
    function T.A: Int;
    begin
      case 5 of
        K: Result := K;
      end;
    end;
    function T.B: Int;
    var
      X: array[0..K] of Int;
    begin
      Result := High(X);
    end;
    function T.C(K: Int): Int;
    begin
      Result := K;
    end;
    function T.D: Int;
    const
      K = 9;
    begin
      Result := K;
    end;
    function U.E: Int;
    begin
      Result := K;
    end;
    var
      O: U;
    begin
      O := U.Create();
      Write(O.A(), ' ', O.B(), ' ', O.C(9), ' ', O.D(), ' ', K + 1, ' ', O.E());
    end.
    ''',
    '5 5 9 9 2 5');
  AssertPrints('an enumeration member', '''
    program prg;
    type
      E = (K, L);
      TG<X> = class
        const K = 7;
        function M: Int;
      end;
      T = record
        const L = 8;
        function M: Int;
      end;
      V = class
        static var L: Int;
        function M: Int;
      end;
    function TG<X>.M: Int;
    begin
      Result := K;
    end;
    function T.M: Int;
    begin
      Result := L;
    end;
    function V.M: Int;
    begin
      Result := L;
    end;
    var
      R: T;
    begin
      V.L := 4;
      Write(TG<Int>.Create().M(), ' ', R.M(), ' ', V.Create().M());
    end.
    ''',
    '7 8 4');
  AssertPrints('another class''s static variable', '''
    program prg;
    type
      T = class
        const L = 8;
        function M: Int;
      end;
      V = class
        static var L: Int;
      end;
    function T.M: Int;
    begin
      Result := L;
    end;
    begin
      V.L := 4;
      Write(T.Create().M(), ' ', V.L);
    end.
    ''',
    '8 4');
  AssertPrints('the static variable of a generic', '''
    program prg;
    type
      TG<X> = class
        static var F: Int;
        function M: Int;
        static function S: Int;
      end;
    var
      F: Int;
    function TG<X>.M: Int;
    begin
      F := 7;
      Result := F;
    end;
    function TG<X>.S: Int;
    begin
      Result := F;
    end;
    begin
      F := 1;
      Write(TG<Int>.Create().M(), ' ', TG<Int>.S(), ' ', F);
    end.
    ''',
    '7 7 1');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TA = class
      strict private
        const H = 9;
      public
        const K = 5;
        N = 'S';
        A: array[0..1] of Int = (6, 7);
      end;
    implementation
    end.
    ''');
  AssertPrints('inherited', '''
    program prg;
    uses ua;
    const
      H = 1;
      K = 2;
      N = 'x';
      A: array[0..1] of Int = (3, 4);
    type
      TB = class(TA)
        procedure P;
      end;
    procedure TB.P;
    begin
      Write(K, ' ', A[0], ' ', H, ' ', N, ' ');
    end;
    begin
      TB.Create().P();
      Write(K);
    end.
    ''',
    '5 6 1 S 2');
end;

procedure TE2EUnitScopeTests.TestRun_DefaultNamesOwnConstant;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('of a class', '''
    program p;
    type
      T = class
        const K = 5;
        function M(X: Int = K): Int;
        static function S(X: Int = K): Int;
      end;
      R = record
        const K = 6;
        function M(X: Int = K): Int;
        Y: Int;
      end;
    function T.M(X: Int): Int;
    begin
      Result := X;
    end;
    function T.S(X: Int): Int;
    begin
      Result := X;
    end;
    function R.M(X: Int): Int;
    begin
      Result := X;
    end;
    var
      V: R;
    begin
      WriteLn(T.Create().M(), ' ', T.S(), ' ', V.M());
    end.
    ''',
    '5 5 6' + #10);
  AssertPrints('beside a global one', '''
    program prg;
    const
      K = 1;
    type
      T = class
        const K = 5;
        function M(X: Int = K): Int;
        static function S(X: Int = K): Int;
      end;
      U = record
        const K = 5;
        function M(X: Int = K): Int;
      end;
    function T.M(X: Int): Int;
    begin
      Result := X;
    end;
    function T.S(X: Int): Int;
    begin
      Result := X;
    end;
    function U.M(X: Int): Int;
    begin
      Result := X;
    end;
    var
      R: U;
    begin
      Write(T.Create().M(), ' ', T.S(), ' ', R.M());
    end.
    ''',
    '5 5 5');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      T = class
      strict private
        const K = 5;
      public
        function M(X: Int = K): Int;
        static function S(X: Int = K): Int;
      end;
      TG<X> = class
        const Z = 7;
        function M(A: Int = Z): Int;
      end;
      TD = class(T)
        const J = 6;
        function N(X: Int = J): Int;
      end;
    implementation
    function T.M(X: Int): Int;
    begin
      Result := X;
    end;
    function T.S(X: Int): Int;
    begin
      Result := X;
    end;
    function TG<X>.M(A: Int): Int;
    begin
      Result := A;
    end;
    function TD.N(X: Int): Int;
    begin
      Result := X;
    end;
    end.
    ''');
  AssertPrints('of a used unit''s class', '''
    program prg;
    uses ua;
    const
      K = 1;
      Z = 2;
      J = 3;
    type
      TX = class(TD)
        const K = 9;
        function Q: Int;
      end;
    function TX.Q: Int;
    begin
      Result := Self.M();
    end;
    begin
      Write(T.S(), ' ', TX.Create().Q(), ' ', TD.Create().N(), ' ', TG<Int>.Create().M(), ' ', TG<string>.Create().M());
    end.
    ''',
    '5 5 6 7 7');
end;

procedure TE2EUnitScopeTests.TestRun_DefaultPastTheCallersNames;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('the class of the caller', '''
    program prg;
    const
      K = 5;
    type
      T = class
        procedure M(X: Int = K);
      end;
      C2 = class
        const K = 7;
        procedure R;
      end;
    procedure P(X: Int = K);
    begin
      Write(X, ' ');
    end;
    procedure T.M(X: Int);
    begin
      Write(X, ' ');
    end;
    procedure C2.R;
    begin
      P();
      T.Create().M();
    end;
    begin
      C2.Create().R();
    end.
    ''',
    '5 5 ');
  AssertPrints('a local of the caller', '''
    program prg;
    const
      K = 5;
    procedure P(X: Int = K);
    begin
      Write(X, ' ');
    end;
    procedure Q;
    const
      K = 9;
    begin
      P();
    end;
    begin
      Q();
      P();
    end.
    ''',
    '5 5 ');
  AssertPrints('both', '''
    program prg;
    const
      K = 5;
    type
      T = class
        procedure M(X: Int = K);
      end;
    procedure T.M(X: Int);
    begin
      Write(X, ' ');
    end;
    type
      U = class
        const K = 8;
        procedure R;
      end;
    procedure U.R;
    const
      K = 9;
    begin
      T.Create().M();
    end;
    procedure O;
    const
      E = 3;
    procedure N(X: Int = E);
    begin
      Write(X, ' ');
    end;
    const
      E2 = 4;
    begin
      N();
    end;
    begin
      U.Create().R();
      T.Create().M();
      O();
    end.
    ''',
    '5 5 3 ');
  AssertPrints('a nested routine', '''
    program prg;
    procedure O;
    const
      E = 3;
    type
      F = procedure(X: Int = E);
    procedure N(X: Int = E);
    begin
      Write(X);
    end;
    begin
      N();
    end;
    begin
      O();
    end.
    ''',
    '3');
end;

procedure TE2EUnitScopeTests.TestCompile_DefaultInAProceduralType;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertRefused('unknown name', '''
    program p;
    type
      F = procedure(X: Int = Zz) of object;
    begin
    end.
    ''',
    'Undeclared identifier ''Zz''');
end;

procedure TE2EUnitScopeTests.TestCompile_AccessorPrivateToAnAncestor;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TA = class
      private
        FV: Int;
      end;
    implementation
    end.
    ''');
  AssertRefused('a field', '''
    program p;
    uses ua;
    type
      TB = class(TA)
        property V: Int read FV;
      end;
    begin
      WriteLn(TB.Create().V);
    end.
    ''',
    '''FV'' is not accessible from here');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TA = class
      strict private
        FV: Int;
      public
        function G: Int;
      end;
    implementation
    function TA.G: Int;
    begin
      Result := FV;
    end;
    end.
    ''');
  AssertRefused('written', '''
    program p;
    uses ua;
    type
      TB = class(TA)
        property V: Int read G write FV;
      end;
    begin
      WriteLn(TB.Create().V);
    end.
    ''',
    '''FV'' is not accessible from here');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TA = class
      private
        function GetV: Int;
      end;
    implementation
    function TA.GetV: Int;
    begin
      Result := 1;
    end;
    end.
    ''');
  AssertRefused('a method', '''
    program p;
    uses ua;
    type
      TB = class(TA)
        property V: Int read GetV;
      end;
    begin
      WriteLn(TB.Create().V);
    end.
    ''',
    '''GetV'' is not accessible from here');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TA = class
        private static var FS: Int;
      end;
    implementation
    end.
    ''');
  AssertRefused('a static variable', '''
    program p;
    uses ua;
    type
      TB = class(TA)
        property V: Int read FS;
      end;
    begin
      WriteLn(TB.Create().V);
    end.
    ''',
    '''FS'' is not accessible from here');
  AssertRefused('strict private', '''
    program p;
    type
      TA = class
      strict private
        FW: Int;
      end;
      TB = class(TA)
        property W: Int read FW;
      end;
    begin
      WriteLn(TB.Create().W);
    end.
    ''',
    '''FW'' is not accessible from here');
end;

procedure TE2EUnitScopeTests.TestRun_AccessorsInReach;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('of the unit', '''
    program p;
    type
      TA = class
      private
        FV: Int;
      strict private
        FW: Int;
      protected
        FP: Int;
      public
        property W: Int read FW;
      end;
      TB = class(TA)
        property V: Int read FV;
        property P: Int read FP;
      end;
    begin
      WriteLn(TB.Create().V, ' ', TB.Create().P, ' ', TB.Create().W);
    end.
    ''',
    '0 0 0' + #10);
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TA<X> = class
      private
        FV: Int;
        function GV: Int;
      strict private
        static var FS: Int;
        function GS: Int;
      protected
        FP: Int;
      public
        constructor Create;
        property V: Int read FV;
        property W: Int read GV;
        property S: Int read FS;
        property Z: Int read GS;
      end;
      TD<X> = class(TA<X>)
      public
        property DV: Int read FV;
        property DW: Int read GV;
        property DP: Int read FP;
      end;
      TR<X> = record
      private
        FV: Int;
      public
        property V: Int read FV write FV;
      end;
    implementation
    constructor TA<X>.Create;
    begin
      FV := 1;
      FS := 3;
      FP := 5;
    end;
    function TA<X>.GV: Int;
    begin
      Result := 2;
    end;
    function TA<X>.GS: Int;
    begin
      Result := 4;
    end;
    end.
    ''');
  AssertPrints('of a generic', '''
    program prg;
    uses ua;
    type
      T = class(TA<string>)
        property PP: Int read FP;
      end;
    procedure Q;
    var
      A: TA<Int>;
      B: TA<string>;
      R: TR<Int>;
      D: TD<Int>;
      E: T;
    begin
      D := TD<Int>.Create();
      R.V := D.DV + D.DW + D.DP + R.V;
      E := T.Create();
      R.V := E.PP;
      A := TA<Int>.Create();
      B := TA<string>.Create();
      Write(A.V, ' ', A.W, ' ', A.S, ' ', A.Z, ' ', B.V, ' ', B.W, ' ', B.S, ' ', B.Z);
    end;
    begin
      Q();
    end.
    ''',
    '1 2 3 4 1 2 3 4');
end;

procedure TE2EUnitScopeTests.TestCompile_HiddenRoutineAndMetaclass;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    function Foo(A: Int64): string;
    implementation
    function Foo(A: Int64): string;
    begin
      Result := 'ua';
    end;
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua;
    procedure Go;
    implementation
    function Foo(A: string): string;
    begin
      Result := 'ub';
    end;
    procedure Go;
    begin
      WriteLn(Foo(5));
    end;
    end.
    ''');
  AssertRefused('a routine of a farther unit', '''
    program p;
    uses ub;
    begin
      Go();
    end.
    ''',
    'Type mismatch in argument 1 of ''Foo'': expected ''string'' but got ''Int64''');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      THid = class
      end;
    implementation
    end.
    ''');
  AddUnit('ub', '''
    unit ub;
    interface
    uses ua;
    type
      TC = class of THid;
    var
      K: TC;
    implementation
    end.
    ''');
  AssertRefused('the metaclass of a type not used', '''
    program p;
    uses ub;
    var
      K: class of THid;
    begin
      K := nil;
      WriteLn(1);
    end.
    ''',
    'Unknown type ''class of THid'' (''THid'' is declared in unit ''ua'', which is not in the uses clause)');
end;

procedure TE2EUnitScopeTests.TestRun_PrivateTypesOfAGenericInOrder;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TG<X> = class
        function M: Int;
      end;
    implementation
    type
      TA = record
        N: Int;
      end;
      TE = (eA, eB);
      TArr = array[0..1] of TA;
      TB = record
        A: TArr;
        E: TE;
      end;
      TC = class
        B: TB;
      end;
    function TG<X>.M: Int;
    var
      C: TC;
    begin
      C := TC.Create();
      C.B.A[1].N := 6;
      C.B.E := eB;
      Result := C.B.A[1].N + Ord(C.B.E);
    end;
    end.
    ''');
  AssertPrints('a class of records', '''
    program p;
    uses ua;
    begin
      Write(TG<Int>.Create().M(), ' ', TG<string>.Create().M());
    end.
    ''',
    '7 7');
end;

procedure TE2EUnitScopeTests.TestCompile_BareStaticVarOutsideItsClass;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertRefused('in the program', '''
    program prg;
    type
      V = class
        static var L: Int;
      end;
    begin
      L := 4;
      Write(L);
    end.
    ''',
    'Undeclared variable ''L''');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      V = class
        static var L: Int;
      end;
    implementation
    end.
    ''');
  AssertRefused('of a used unit', '''
    program prg;
    uses ua;
    begin
      L := 4;
      Write(L);
    end.
    ''',
    'Undeclared variable ''L''');
  AssertRefused('of a record', '''
    program prg;
    type
      R = record
        static var L: Int;
      end;
    procedure P;
    begin
      L := 4;
    end;
    begin
      P();
      Write(R.L);
    end.
    ''',
    'Undeclared variable ''L''');
  AssertRefused('in another class', '''
    program prg;
    type
      V = class
        static var L: Int;
      end;
      W = class
        procedure M;
      end;
    procedure W.M;
    begin
      L := 4;
    end;
    begin
      W.Create().M();
      Write(V.L);
    end.
    ''',
    'Undeclared variable ''L''');
end;

procedure TE2EUnitScopeTests.TestRun_BareStaticVarInItsClass;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('beside a global of the name', '''
    program prg;
    type
      V = class
        static var L: Int;
        procedure M;
        static procedure S;
      end;
      W = class(V)
        procedure N;
      end;
    var
      L: Int;
    procedure V.M;
    begin
      Write(L, ' ');
    end;
    procedure V.S;
    begin
      Write(L, ' ');
    end;
    procedure W.N;
    begin
      Write(L);
    end;
    begin
      L := 9;
      V.L := 4;
      Write(L, ' ');
      V.Create().M();
      V.S();
      W.Create().N();
    end.
    ''',
    '9 4 4 4');
  AssertPrints('beside an enumeration member', '''
    program prg;
    type
      E = (L, K);
      V = class
        static var K: Int;
      end;
    begin
      V.K := 2;
      Write(Ord(K), ' ', V.K);
    end.
    ''',
    '1 2');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TA = class
      private
        static var P: Int;
      strict private
        static var SP: Int;
      protected
        static var Q: Int;
      public
        procedure Show;
      end;
    implementation
    procedure TA.Show;
    begin
      Write(P, ' ', Q, ' ', SP, ' ');
    end;
    end.
    ''');
  AssertPrints('an ancestor''s private one, beside a global', '''
    program prg;
    uses ua;
    var
      P, SP: Int;
    type
      TB = class(TA)
        procedure N;
      end;
    procedure TB.N;
    begin
      Q := 7;
      P := 5;
      SP := 6;
    end;
    begin
      TB.Create().N();
      TB.Create().Show();
      Write(P, ' ', SP);
    end.
    ''',
    '0 7 0 5 6');
end;

procedure TE2EUnitScopeTests.TestRun_ProgramTypeInANestedArgument;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ug', '''
    unit ug;
    interface
    type
      TRec = record A: Int; end;
      TBox<T> = class
        V: T;
        static var N: Int;
        function Get(): T;
      end;
      TPair<A, B> = record
        X: A;
        Y: B;
      end;
      IHas<T> = interface
        function Val(): T;
      end;
      THas<T> = class(TObject, IHas<T>)
        F: T;
        function Val(): T;
      end;
    implementation
    function TBox<T>.Get(): T;
    begin
      Inc(N);
      Result := V;
    end;
    function THas<T>.Val(): T;
    begin
      Result := F;
    end;
    end.
    ''');
  AssertPrints('in a pair in a box', '''
    program prg;
    uses ug;
    type
      TRec = record A, B, C: Int; end;
    var
      B4: TBox<TPair<TRec, Int>>;
    begin
      B4 := TBox<TPair<TRec, Int>>.Create();
      B4.V.X.C := 3;
      Write(SizeOf(B4.V.X), ' ', SizeOf(B4.V), ' ', B4.Get().X.C);
    end.
    ''',
    '24 32 3');
  AssertPrints('in a box in a box', '''
    program prg;
    uses ug;
    type
      TRec = record A, B, C: Int; end;
    var
      B: TBox<TRec>;
      L: TBox<TBox<TRec>>;
    begin
      B := TBox<TRec>.Create();
      L := TBox<TBox<TRec>>.Create();
      L.V := B;
      B.V.C := 5;
      Write(SizeOf(B.V), ' ', SizeOf(L.V.V), ' ', L.Get().V.C);
    end.
    ''',
    '24 24 5');
  AssertPrints('in an array in a box', '''
    program prg;
    uses ug;
    type
      TRec = record A, B, C: Int; end;
      TArr = array of TRec;
    var
      B: TBox<TArr>;
    begin
      B := TBox<TArr>.Create();
      SetLength(B.V, 1);
      B.V[0].C := 4;
      Write(SizeOf(B.V[0]), ' ', B.Get()[0].C);
    end.
    ''',
    '24 4');
end;

procedure TE2EUnitScopeTests.TestRun_CachedGenericClassKeepsItsInterfaces;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('uh', '''
    unit uh;
    interface
    type
      IHas<T> = interface
        function Val(): T;
      end;
      IPlain = interface
        function Name(): string;
      end;
      THas<T> = class(TObject, IHas<T>, IPlain)
        F: T;
        function Val(): T;
        function Name(): string;
      end;
    implementation
    function THas<T>.Val(): T;
    begin
      Result := F;
    end;
    function THas<T>.Name(): string;
    begin
      Result := 'has';
    end;
    end.
    ''');
  AssertPrints('a generic and a plain interface', '''
    program prg;
    uses uh;
    var
      H: THas<Int>;
      I: IHas<Int>;
      P: IPlain;
    begin
      H := THas<Int>.Create();
      H.F := 7;
      I := H;
      P := H;
      Write(I.Val(), ' ', P.Name());
    end.
    ''',
    '7 has');
  AssertPrints('an interface of a program''s record', '''
    program prg;
    uses uh;
    type
      TRec = record A, B, C: Int; end;
    var
      H: THas<TRec>;
      I: IHas<TRec>;
    begin
      H := THas<TRec>.Create();
      H.F.C := 5;
      I := H;
      Write(I.Val().C);
    end.
    ''',
    '5');
end;

procedure TE2EUnitScopeTests.TestRun_InstanceBesideAComposedName;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('a class', '''
    program prg;
    type
      TBox<T> = class
        N: T;
        static var G: Int;
        function M: Int; virtual;
        destructor Destroy; override;
      end;
      TBox_Int64 = class
        N: string;
        static var G: Int;
        function M: Int; virtual;
      end;
    function TBox<T>.M: Int;
    begin
      Result := 1;
    end;
    destructor TBox<T>.Destroy;
    begin
      inherited Destroy();
    end;
    function TBox_Int64.M: Int;
    begin
      Result := 2;
    end;
    begin
      TBox<Int>.G := 7;
      TBox_Int64.G := 8;
      Write(TBox<Int>.Create().M(), ' ', TBox_Int64.Create().M(), ' ', TBox<Int>.G, ' ', TBox_Int64.G);
    end.
    ''',
    '1 2 7 8');
  AssertPrints('a routine', '''
    program prg;
    function F<T>(X: T): Int;
    begin
      Result := 1;
    end;
    function F_Int64(X: Int): Int;
    begin
      Result := 2;
    end;
    begin
      Write(F<Int>(3), ' ', F_Int64(3));
    end.
    ''',
    '1 2');
  AssertPrints('a record', '''
    program prg;
    type
      TBox<T> = record
        N: T;
        function M: Int;
      end;
      TBox_Int64 = record
        N: string;
        function M: Int;
      end;
    function TBox<T>.M: Int;
    begin
      Result := 1;
    end;
    function TBox_Int64.M: Int;
    begin
      Result := 2;
    end;
    var
      A: TBox<Int>;
      B: TBox_Int64;
    begin
      Write(A.M(), ' ', B.M());
    end.
    ''',
    '1 2');
  AssertPrints('two instances', '''
    program prg;
    type
      TX = class
      end;
      TX_TX = class
      end;
      T2<A, B> = class
        function M: Int;
      end;
    function T2<A, B>.M: Int;
    begin
      Result := SizeOf(A) div 8;
    end;
    type
      R = record
        P, Q: Int;
      end;
      R_R = record
        P: Int;
      end;
    begin
      Write(T2<R_R, R>.Create().M(), ' ', T2<R, R_R>.Create().M());
    end.
    ''',
    '1 2');
  AssertPrints('an interface', '''
    program prg;
    uses SysUtils;
    type
      IBox<T> = interface
        function M: Int;
      end;
      IA = IBox<Int>;
      IBox_Int64 = interface
        function M: Int;
      end;
      T = class(TObject, IBox<Int>)
        function M: Int;
      end;
    function T.M: Int;
    begin
      Result := 1;
    end;
    var
      O: T;
    begin
      O := T.Create();
      Write(Supports(O, IA), ' ', Supports(O, IBox_Int64));
    end.
    ''',
    'True False');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TBox<T> = class
        N: T;
        function M: Int;
      end;
    function FromU: Int;
    implementation
    function TBox<T>.M: Int;
    begin
      Result := 1;
    end;
    function FromU: Int;
    begin
      Result := TBox<Int>.Create().M();
    end;
    end.
    ''');
  AssertPrints('an instance made in a unit', '''
    program prg;
    uses ua;
    type
      TBox_Int64 = class
        N: string;
        function M: Int;
      end;
    function TBox_Int64.M: Int;
    begin
      Result := 2;
    end;
    begin
      Write(FromU(), ' ', TBox_Int64.Create().M(), ' ', TBox<Int>.Create().M());
    end.
    ''',
    '1 2 1');
  AssertPrints('arguments of every kind', '''
    program prg;
    type
      TE = (e1, e2);
      TBox<T> = class
        N: T;
        function M: Int;
      end;
      TF = procedure(X: Int) of object;
      TR = array[-1..3] of Int;
      TD = array of string;
      A1 = TBox<TR>;
      TS = set of TE;
      TP = ^Int;
      A2 = TBox<TS>;
      A3 = TBox<TP>;
      A4 = TBox<TD>;
      A5 = TBox<TF>;
      B2 = TBox<TBox<Int>>;
      A6 = TBox<B2>;
      TQ = procedure(X: Int; const S: string);
      A7 = TBox<TQ>;
    function TBox<T>.M: Int;
    begin
      Result := 1;
    end;
    begin
      Write(A1.Create().M(), ' ', A2.Create().M(), ' ', A3.Create().M(), ' ', A4.Create().M(), ' ', A5.Create().M(), ' ', A6.Create().M(), ' ', A7.Create().M());
    end.
    ''',
    '1 1 1 1 1 1 1');
end;

procedure TE2EUnitScopeTests.TestRun_OverloadBesideAComposedName;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AssertPrints('a routine named as an overload''s symbol', '''
    program prg;
    function F(const S: string): string; overload;
    begin
      Result := 'S';
    end;
    function F(X: Int): string; overload;
    begin
      Result := 'I';
    end;
    function F_D_S: string;
    begin
      Result := 'D';
    end;
    function F_D_string: string;
    begin
      Result := 'D';
    end;
    function F_D_L: string;
    begin
      Result := 'D';
    end;
    function F_D_I: string;
    begin
      Result := 'D';
    end;
    function F_D_q: string;
    begin
      Result := 'D';
    end;
    begin
      Write(F('a'), ' ', F_D_S());
    end.
    ''',
    'S D');
  AssertPrints('two signatures of like letters', '''
    program prg;
    type
      Ta = record
        N: Int;
      end;
      Tb = record
        N: Int;
      end;
      TaRTb = record
        N: Int;
      end;
    function F(A: Ta; B: Tb): Int; overload;
    begin
      Result := 2;
    end;
    function F(A: TaRTb): Int; overload;
    begin
      Result := 1;
    end;
    var
      X: Ta;
      Y: Tb;
      Z: TaRTb;
    begin
      Write(F(X, Y), ' ', F(Z));
    end.
    ''',
    '2 1');
end;

procedure TE2EUnitScopeTests.TestRun_GenericBodyDeclarationsFromCache;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ub', '''
    unit ub;
    interface
    type
      TNode = class
        V: Int;
      end;
      TG<T> = class
        N: T;
        function Run(X: Int): Int;
        function Name: string;
        function W: string;
      end;
    function F<T>(A: T): Int;
    implementation
    function TG<T>.Run(X: Int): Int;
    const
      K = 3;
      A: array[0..1] of Int = (4, 7);
    var
      S: Int;
    procedure Add(D: Int);
    const
      L = K + 1;
    function Twice(Q: Int): Int;
    begin
      Result := Q * 2;
    end;
    begin
      S := S + Twice(D) + L - 4;
    end;
    begin
      S := K;
      Add(A[1] - 3);
      Add(X);
      Result := S + 1;
    end;
    function TG<T>.Name: string;
    const
      P = 'hi';
    function Q: string;
    begin
      Result := P + 'x';
    end;
    begin
      Result := Q();
    end;
    function TG<T>.W: string;
    var
      [Weak] R: TNode;
      H: TNode;
    begin
      H := TNode.Create();
      R := H;
      H := nil;
      if R = nil then Result := 'nil' else Result := 'alive';
    end;
    function F<T>(A: T): Int;
    const
      M = 2;
    var
      G: Int;
    procedure Inc3;
    begin
      G := G + 3 * M;
    end;
    begin
      G := SizeOf(T) div 4;
      Inc3();
      Result := G;
    end;
    end.
    ''');
  AssertPrints('nested routines, constants, a weak variable', '''
    program prg;
    uses ub;
    var
      G: TG<Int>;
    begin
      G := TG<Int>.Create();
      Write(G.Run(1), ' ');
      Write(TG<string>.Create().Run(1) + 11, ' ', TG<Byte>.Create().Name(), ' ', F<Int>(1), ' ', G.W(), ' ', F<Byte>(1) - 3);
    end.
    ''',
    '14 25 hix 8 nil 3');
  AddUnit('ub', '''
    unit ub;
    interface
    type
      TR<T> = record
        V: T;
        function Go: Int;
      end;
    function Pick<T>(A: T): Int;
    function UseIt: Int;
    const
      Hid = 5;
    procedure Help(var X: Int);
    implementation
    procedure Help(var X: Int);
    begin
      X := X + Hid;
    end;
    function TR<T>.Go: Int;
    var
      S: Int;
    procedure In1;
    procedure In2;
    begin
      Help(S);
    end;
    begin
      In2();
      S := S + 4;
    end;
    begin
      S := 0;
      In1();
      Result := S;
    end;
    function Pick<T>(A: T): Int;
    const
      C: array[0..2] of string = ('a', 'bb', 'ccccc');
    function Len(I: Int): Int;
    begin
      Result := Length(C[I]);
    end;
    begin
      Result := Len(2);
    end;
    function UseIt: Int;
    var
      R: TR<Int>;
    begin
      Result := R.Go();
    end;
    end.
    ''');
  AssertPrints('two levels in a record, a string array', '''
    program prg;
    uses ub;
    const
      Hid = 100;
    var
      R: TR<Int>;
      Q: TR<string>;
    begin
      Write(UseIt(), ' ', Q.Go(), ' ', Pick<Int>(1));
    end.
    ''',
    '9 9 5');
  AddUnit('ub', '''
    unit ub;
    interface
    type
      TFn = reference to function: Int;
      TG<T> = class
        function Mk(X: Int): TFn;
      end;
    implementation
    function TG<T>.Mk(X: Int): TFn;
    const
      K = 5;
    var
      Y: Int;
    function Nest: Int;
    begin
      Result := Y + K;
    end;
    begin
      Y := X;
      Result := function: Int
      begin
        Result := Y + K;
      end;
      if X > 5 then Y := Nest() - K;
    end;
    end.
    ''');
  AddUnit('uc', '''
    unit uc;
    interface
    function U: Int;
    implementation
    uses ub;
    function U: Int;
    begin
      Result := TG<Int>.Create().Mk(1)();
    end;
    end.
    ''');
  AssertPrints('a closure beside a nested routine', '''
    program prg;
    uses ub, uc;
    var
      F: TFn;
    begin
      F := TG<Int>.Create().Mk(6);
      Write(U(), ' ', F());
    end.
    ''',
    '6 11');
end;

procedure TE2EUnitScopeTests.TestRun_LargeSetMemberBesideAComposedName;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ub', '''
    unit ub;
    interface
    type
      TB = set of Byte;
      TC = class
      public
        const S: TB = [3, 200];
      end;
    implementation
    end.
    ''');
  AssertPrints('a class in each module', '''
    program prg;
    uses ub;
    type
      TS = set of Byte;
      T = class
      public
        const S: TS = [3, 200];
      end;
    var
      T_S: Int;
      ub_TC_S: Int;
    begin
      T_S := 5;
      ub_TC_S := 6;
      Write(200 in T.S, ' ', 4 in T.S, ' ', 200 in TC.S, ' ', T_S, ' ', ub_TC_S);
    end.
    ''',
    'True False True 5 6');
end;

procedure TE2EUnitScopeTests.TestRun_UnitSymbolBesideAComposedName;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ua', '''
    unit ua;
    interface
    function Foo: Int;
    implementation
    function Foo: Int;
    begin
      Result := 1;
    end;
    end.
    ''');
  AssertPrints('a routine named as a unit routine''s symbol was', '''
    program prg;
    uses ua;
    function ua_Foo: Int;
    begin
      Result := 2;
    end;
    begin
      Write(ua.Foo(), ' ', ua_Foo());
    end.
    ''',
    '1 2');
  AddUnit('a', '''
    unit a;
    interface
    function b_c: Int;
    implementation
    function b_c: Int;
    begin
      Result := 1;
    end;
    end.
    ''');
  AddUnit('a_b', '''
    unit a_b;
    interface
    function c: Int;
    implementation
    function c: Int;
    begin
      Result := 2;
    end;
    end.
    ''');
  AssertPrints('unit a''s b_c beside unit a_b''s c', '''
    program prg;
    uses a, a_b;
    begin
      Write(a.b_c(), ' ', a_b.c());
    end.
    ''',
    '1 2');
  AddUnit('a', '''
    unit a;
    interface
    type
      b = class
        type c = record
          N: Int;
          S: string;
        end;
      end;
    function Mk: string;
    implementation
    function Mk: string;
    var
      R: b.c;
    begin
      R.N := 1;
      R.S := 'x';
      Result := IntToStr(R.N) + R.S;
    end;
    end.
    ''');
  AddUnit('a.b', '''
    unit a.b;
    interface
    type
      c = record
        N: Int;
        S: string;
      end;
    function Mk2: string;
    implementation
    function Mk2: string;
    var
      R: c;
    begin
      R.N := 2;
      R.S := 'y';
      Result := IntToStr(R.N) + R.S;
    end;
    end.
    ''');
  AssertPrints('a nested record beside a dotted unit''s', '''
    program prg;
    uses a, a.b;
    begin
      Write(Mk(), ' ', Mk2());
    end.
    ''',
    '1x 2y');
  AddUnit('typeinfo', '''
    unit typeinfo;
    interface
    var
      G: Int;
    implementation
    initialization
    G := 1;
    end.
    ''');
  AssertPrints('a unit named typeinfo beside a class init', '''
    program prg;
    uses typeinfo;
    type
      init = class
        N: Int;
      end;
    var
      O: init;
    begin
      O := init.Create();
      O.N := 2;
      Write(G, ' ', O.N);
    end.
    ''',
    '1 2');
  AddUnit('ua', '''
    unit ua;
    interface
    var
      V: Int = 1;
    implementation
    end.
    ''');
  AssertPrints('a variable named as a unit variable''s symbol was', '''
    program prg;
    uses ua;
    var
      ua_V: Int = 2;
    begin
      Write(ua.V, ' ', ua_V);
    end.
    ''',
    '1 2');
  AddUnit('ua', '''
    unit ua;
    interface
    type
      TFoo = class
        function M: Int; virtual;
      end;
    implementation
    function TFoo.M: Int;
    begin
      Result := 3;
    end;
    end.
    ''');
  AssertPrints('a class named as a unit class''s symbol was', '''
    program prg;
    uses ua;
    type
      ua_TFoo = class
        function M: Int; virtual;
      end;
    function ua_TFoo.M: Int;
    begin
      Result := 2;
    end;
    begin
      Write(TFoo.Create().M(), ' ', ua_TFoo.Create().M());
    end.
    ''',
    '3 2');
end;

procedure TE2EUnitScopeTests.TestRun_MetaclassInATypeArgument;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ug', '''
    unit ug;
    interface
    type
      TShape = class
        constructor Create(); 
        function Name(): string;
      end;
      TBox<T> = class
        V: T;
        function Get(): T;
      end;
      TCls = class end;
    implementation
    constructor TShape.Create(); begin end;
    function TShape.Name(): string; begin Result := 'ug'; end;
    function TBox<T>.Get(): T; begin Result := V; end;
    end.
    ''');
  AssertPrints('a class of the program', '''
    program m;
    uses ug, SysUtils;
    type
      TShape = class(ug.TShape)
        N: Int;
        constructor Create();
        function Name(): string;
      end;
      TShapeClass = class of TShape;
    constructor TShape.Create(); begin N := 5; end;
    function TShape.Name(): string; begin Result := 'program ' + IntToStr(N); end;
    var B: TBox<TShapeClass>;
    begin
      B := TBox<TShapeClass>.Create();
      B.V := TShape;
      WriteLn(B.V.Create().Name());
    end.
    ''',
    'program 5' + #10);
  AddUnit('um', '''
    unit um;
    interface
    uses ug;
    type
      TCls = class
        N: Int;
        constructor Create(); virtual;
      end;
      TD = class(TCls) end;
      TCRef = class of TCls;
    procedure Go();
    implementation
    constructor TCls.Create();
    begin
      N := 5;
    end;
    procedure Go();
    var
      B: TBox<TCRef>;
      O: TCRef;
    begin
      B := TBox<TCRef>.Create();
      B.V := TD;
      O := B.Get();
      WriteLn(O.Create().N);
    end;
    end.
    ''');
  AssertPrints('a class of a unit', '''
    program n;
    uses um;
    begin
      Go();
    end.
    ''',
    '5' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_CachedClassKeepsItsInterfaces;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('ux', '''
    unit ux;
    interface
    type TRec = record A: Int; end;
      IHas<T> = interface function Get(): T; end;
      IPlain = interface function P(): Int; end;
    implementation
    end.
    ''');
  AddUnit('uy', '''
    unit uy;
    interface
    type
      IPlain = interface function Q(): Int; function Q2(): Int; end;
    implementation
    end.
    ''');
  AddUnit('uk', '''
    unit uk;
    interface
    uses ux;
    type
      TLoc = record A: Int; end;
      T1 = class(TObject, IHas<Int>) function Get(): Int; end;
      T2 = class(TObject, IHas<TLoc>) function Get(): TLoc; end;
    implementation
    function T1.Get(): Int; begin Result := 1; end;
    function T2.Get(): TLoc; begin Result.A := 2; end;
    end.
    ''');
  AddUnit('uh', '''
    unit uh;
    interface
    uses ux, uy;
    type
      TOne = class(TObject, IHas<ux.TRec>)
        function Get(): ux.TRec;
      end;
      THas<T> = class(TObject, ux.IPlain)
        V: T;
        function P(): Int;
      end;
      TNamed = class(TObject, ux.IPlain)
        function P(): Int;
      end;
    implementation
    function TOne.Get(): ux.TRec; begin Result.A := 12; end;
    function THas<T>.P(): Int; begin Result := 11; end;
    function TNamed.P(): Int; begin Result := 13; end;
    end.
    ''');
  AssertPrints('instances of a generic interface', '''
    program p;
    uses uk, uh, ux;
    var
      I: IHas<Int>;
      L: IHas<TLoc>;
      R: IHas<TRec>;
    begin
      I := T1.Create();
      L := T2.Create();
      R := TOne.Create();
      WriteLn(I.Get(), ' ', L.Get().A, ' ', R.Get().A);
    end.
    ''',
    '1 2 12' + #10);
  AssertPrints('an interface with a namesake', '''
    program p;
    uses uh, ux;
    var
      I: ux.IPlain;
    begin
      I := THas<Int>.Create();
      Write(I.P());
      I := TNamed.Create();
      WriteLn(' ', I.P());
    end.
    ''',
    '11 13' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_LabelsBesideUnitsAndVariables;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('typeinfo', '''
    unit typeinfo;
    interface
    procedure Hi();
    implementation
    procedure Hi(); begin WriteLn('hi'); end;
    initialization
      WriteLn('init');
    finalization
      WriteLn('fin');
    end.
    ''');
  AssertPrints('the teardown of a unit', '''
    program p;
    uses typeinfo;
    type
      final = class V: Int; end;
      fini = class V: Int; end;
    var A: final; B: fini;
    begin
      A := final.Create(); B := fini.Create(); A.V := 1; B.V := 2;
      Hi(); WriteLn(A.V, B.V, A.ClassName, B.ClassName);
    end.
    ''',
    'init' + #10 +
    'hi' + #10 +
    '12finalfini' + #10 +
    'fin' + #10);
  AssertPrints('the halves of an interface variable', '''
    program p;
    type
      IFoo = interface procedure Say(); end;
      obj = class(TObject, IFoo) procedure Say(); end;
      itab = class N: Int; end;
    procedure obj.Say(); begin WriteLn('say'); end;
    var typeinfo, vtable: IFoo; T: itab;
    begin
      typeinfo := obj.Create(); typeinfo.Say(); vtable := typeinfo; vtable.Say();
      T := itab.Create(); T.N := 4; WriteLn(T.N, T.ClassName);
    end.
    ''',
    'say' + #10 +
    'say' + #10 +
    '4itab' + #10);
  AssertPrints('the thunk of an attribute', '''
    program p;
    type
      TE = (eA, eB);
      TA = class(TCustomAttribute)
        F: Int;
        constructor Create(A: Int);
      end;
    constructor TA.Create(A: Int); begin F := A; end;
    type
      [TA(5)]
      TFoo = class V: Int; end;
    procedure __attr_TFoo_c0(); begin WriteLn('mine'); end;
    procedure __enumname__0(); begin WriteLn('mine2'); end;
    procedure __enumname_p_0(); begin WriteLn('mine3'); end;
    var E: TE; F: TFoo;
    begin
      E := eB; WriteLn(E); F := TFoo.Create(); __attr_TFoo_c0(); __enumname__0(); __enumname_p_0();
    end.
    ''',
    '1' + #10 +
    'mine' + #10 +
    'mine2' + #10 +
    'mine3' + #10);
  AssertPrints('the names of an enumeration', '''
    program q;
    type TE = (eA, eB);
    procedure __enumname__0(); begin WriteLn('mine2'); end;
    procedure __enumname_q_0(); begin WriteLn('mine3'); end;
    var E: TE; S: string;
    begin
      E := eB; S := TE.NameOf(E); WriteLn(S, Ord(E)); __enumname__0(); __enumname_q_0();
    end.
    ''',
    'eB1' + #10 +
    'mine2' + #10 +
    'mine3' + #10);
end;

procedure TE2EUnitScopeTests.TestRun_ProgramNamedLikeAUnitsFirstPart;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  AddUnit('wire.tcp', '''
    unit wire.tcp;
    interface
    type
      TRec = record A: Int; end;
      TBox<T> = class V: T; end;
    implementation
    end.
    ''');
  AssertRefused('a type of the unit', '''
    program wire;
    uses wire.tcp;
    type
      TOut = class
      type
        TRec = record A, B: Int; end;
      end;
    var
      B: TBox<TOut.TRec>;
      C: TBox<wire.tcp.TRec>;
    begin
      B := C;
    end.
    ''',
    'expected ''TBox<TOut.TRec>'' but got ''TBox<wire.tcp.TRec>''');
  AssertRefused('a name of another routine', '''
    program P;
    procedure A();
    type TEn = (e1, e2);
    begin WriteLn(Ord(e2)) end;
    begin A(); WriteLn(Ord(e2)) end.
    ''',
    'Undeclared identifier ''e2'' at line');
end;

initialization
  RegisterTest(TE2EUnitScopeTests);

end.
