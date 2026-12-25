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

initialization
  RegisterTest(TE2EUnitScopeTests);

end.
