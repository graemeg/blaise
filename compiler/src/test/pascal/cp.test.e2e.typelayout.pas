{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.typelayout;

{ Records whose size is asked for, or that are held by value, before the pass
  over the types' members reaches them; the constants of a class or record as
  bounds; types nested in a class used through aliases, casts and generic
  instances. }

interface

uses
  blaise.testing, SysUtils, uLexer, uParser, uAST, uSemantic,
  cp.test.e2e.base;

type
  TE2ETypeLayoutTests = class(TE2ETestCase)
  private
    procedure AssertRefused(const AWhat, ASrc, AMessage: string);
  protected
    procedure SetUp; override;
  published
    { a record holding a record declared later in the block got offsets
      worked out from a size of 0: its fields overlapped }
    { A type nested in a class or record comes before the unit's type of its
      name in the whole of that class, and stands outside its heritage list. }
    { The signature and the body of an anonymous method, a generic method and
      a generic descendant name a class's nested type like its other methods. }
    { A generic type of the program names the program's types, whatever the
      routine that instantiates it declares; one local to a routine names the
      routine's. }
    procedure TestRun_GenericType_NamesModuleTypes;
    { A generic of the program asks for the size of a local type whose fields
      have other local types. }
    procedure TestRun_LocalTypes_NeededByGeneric;
    { A generic method names the type parameter of its generic class, in
      locals, local types and closures. }
    procedure TestRun_GenericMethod_NamesClassParameter;
    { Generic routines and methods that call themselves or each other, which
      hung the compiler, and one whose parameter hides its class's. }
    procedure TestRun_GenericRoutine_CallsItself;
    procedure TestRun_NestedType_InClosuresAndGenerics;
    { ... whoever instantiates the generic method first. }
    procedure TestRun_NestedType_GenericMethodFromAnywhere;
    { ... also when nothing else in the unit has the name. }
    procedure TestRun_NestedType_InGenericHeadings;
    procedure TestRun_NestedType_HidesUnitType;
    { A member constant over a nested type declared after it waits for it. }
    procedure TestRun_NestedType_ConstOfHidingType;
    { A generic body does not see the nested types of the class that names
      its instance. }
    procedure TestRun_NestedType_NotInGenericBody;
    { A record local to a method names its own nested type bare. }
    procedure TestRun_NestedType_OfLocalRecordInMethod;
    procedure TestRun_FieldOfLaterRecord;
    { the same through a generic record instantiated before the block's
      records have their fields }
    procedure TestRun_GenericInstanceOverBlockRecord;
    { the same for a nested record reached early through an alias }
    procedure TestRun_NestedRecordReachedEarly;
    { SizeOf a record of the block, in a bound and in a member constant, was
      0 }
    procedure TestRun_SizeOfBlockRecord;
    procedure TestError_SizeNotKnown;
    { a size asked for while the record's own fields are being added, or by
      a constant that waits and asks again: the fields were added twice }
    procedure TestRun_SizeAskedWhileFieldsAreAdded;
    { a record completed for a constant of a generic is code of its block:
      its names mean nothing of the generic's }
    procedure TestRun_SizeAskedByGeneric_OutsideItsScope;
    { a generic's constant that needs a type declared later in the block }
    procedure TestRun_GenericConstant_WaitsForLaterType;
    { a constant that waits, or is inherited, is meant and not a unit's of
      the same name; a class declared forward has its constants, too }
    procedure TestRun_MemberConstants_NotTheUnits;
    { a record that holds itself, and a class among its own ancestors, sent
      the compiler into endless recursion }
    procedure TestError_ContainsItself;
    procedure TestError_InheritsFromItself;
    { a member constant is seen after its declaration only; bounds inside the
      type take it before a unit's constant of the name, and see inherited
      ones }
    procedure TestRun_MemberConstants_OrderAndScope;
    procedure TestError_MemberConstant_BeforeDeclaration;
    { the casts of a temporary through an alias of a class: the object
      leaked; and through an alias of an interface }
    procedure TestRun_CastsThroughAliases_Release;
    { a hidden nested type as a type argument is judged where it is written,
      not in the instance made from it }
    procedure TestRun_HiddenNestedType_AsTypeArgument;
    { an implementation's result type names its owner's nested type bare }
    procedure TestRun_ImplementationResult_NestedTypeArgument;
    { an instance of a generic class made while the types of the block are
      being declared lacked its parent's fields and virtual methods, or its
      interfaces }
    procedure TestRun_GenericClass_ParentDeclaredInBlock;
    { an instance that could not be built yet was built anew: the types made
      from it kept the first one, with its size }
    procedure TestRun_GenericInstance_HasOneDescriptor;
    { a class whose parent is declared after it lacked the parent's fields
      and virtual methods }
    procedure TestRun_ParentDeclaredLater;
    { a constant that waits is folded for the constant or bound that names
      it; a unit's constant is known beside a generic parent }
    procedure TestRun_WaitingConstant_NamedByOthers;
    { TUserId = TKey<TUser> before TUser: the same type as a TKey<TUser>
      written after it }
    procedure TestRun_AliasOverLaterType;
    { a type an alias needs is registered before its turn; what stands between
      the two still means what it did there, or is refused }
    procedure TestRun_BetweenAliasAndItsType;
    { a generic over a nested type of a record that is local to a routine
      means that type, not the program's of the same name }
    procedure TestRun_GenericOverNestedTypeOfLocalRecord;
    procedure TestError_NameBetweenAliasAndItsType;
  end;

implementation

const
  LE = #10;

procedure TE2ETypeLayoutTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-typelayout');
end;

procedure TE2ETypeLayoutTests.AssertRefused(const AWhat, ASrc,
  AMessage: string);
var
  L: TLexer;
  P: TParser;
  Prog: TProgram;
  SA: TSemanticAnalyser;
  Msg: string;
begin
  Msg := '';
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Prog := P.Parse();
  finally
    P.Free();
    L.Free();
  end;
  try
    SA := TSemanticAnalyser.Create();
    try
      try
        SA.Analyse(Prog);
      except
        on E: ESemanticError do
          Msg := E.Message;
      end;
    finally
      SA.Free();
    end;
  finally
    Prog.Free();
  end;
  AssertTrue(AWhat + ': ' + Msg, Pos(AMessage, Msg) >= 0);
end;

procedure TE2ETypeLayoutTests.TestRun_GenericType_NamesModuleTypes;
const
  Src1 = '''
    program n7;
    type
      TItem = record A: Int8; end;
      TBox<T> = class public F: TItem; V: T; function S(): Int; end;
    function TBox<T>.S(): Int; var X: TItem; begin Result := SizeOf(X) * 10000 + SizeOf(F) * 100 + SizeOf(V) end;
    procedure Go2();
    type TItem = record A, B, C: Int64; end;
    var B: TBox<Int8>;
    begin B := TBox<Int8>.Create(); WriteLn(B.S()) end;
    begin Go2() end.
    ''';
  Src2 = '''
    program n8;
    uses Generics.Collections;
    type
      TItem = record A: Int8; end;
      TRec<T> = record F: TItem; V: T; end;
      IBox<T> = interface function Item(): TItem; function Val(): T; end;
      TFn<T> = function(A: TItem; B: T): Int;
      TBase<T> = class public I: TItem; V: T; end;
      TBox<T> = class(TBase<T>, IBox<T>)
       public
        L: TList<TItem>; R: TRec<T>;
        function Item(): TItem; function Val(): T;
      end;
    function TBox<T>.Item(): TItem; var X: TItem; begin X.A := SizeOf(X); Result := X end;
    function TBox<T>.Val(): T; begin Result := V end;
    function Fn1(A: TItem; B: Int8): Int; begin Result := SizeOf(A) + B end;
    procedure Loc();
    type TItem = record A, B, C: Int64; end;
    var B: TBox<Int8>; I: IBox<Int8>; R: TRec<Int8>; F: TFn<Int8>; D: TBox<TItem>; J: IBox<TItem>; M: TItem;
    begin
      B := TBox<Int8>.Create(); I := B; F := @Fn1;
      WriteLn(SizeOf(B.I), SizeOf(B.R), SizeOf(R.F), I.Item().A, SizeOf(I.Item()));
      D := TBox<TItem>.Create(); D.V.C := 77; J := D; M := J.Val();
      WriteLn(SizeOf(D.I), ' ', SizeOf(D.V), ' ', M.C, ' ', D.Item().A, ' ', SizeOf(D.R.V), ' ', SizeOf(D.R.F))
    end;
    begin Loc() end.
    ''';
  Src3 = '''
    program lgn;
    type TItem = record A: Int8; end;
    procedure Go();
    type
      TItem = record A, B: Int64; end;
      TBox<T> = record F: TItem; V: T; end;
    var B: TBox<Int8>;
    begin WriteLn(SizeOf(B.F), ' ', SizeOf(B)) end;
    begin Go() end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '10101' + LE, 0);
  AssertRunsOnAll(Src2, '12111' + LE + '1 24 77 1 24 1' + LE, 0);
  AssertRunsOnAll(Src3, '16 24' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_LocalTypes_NeededByGeneric;
const
  Src1 = '''
    program r4;
    { local blocks: size asked by a generic inside a routine and inside a generic method }
    type
      TN<T> = class public const S = SizeOf(T); var V: T; end;
      TH<T> = class
        function Go(const X: T): Int;
      end;
    function TH<T>.Go(const X: T): Int;
    type TA = record N: TN<TB>; C: T; end; TB = record P: T; Q: Int64; R: TA; end;
    var A: TA;
    begin A.N := TN<TB>.Create(); A.N.V.Q := 5; A.C := X; Result := SizeOf(TA) * 100 + SizeOf(TB) + A.N.V.Q * 10000 end;
    procedure Loc();
    type TA = record N: TN<TB>; C: Int64; end; TB = record P: Int64; Q: Int64; R: TA; end;
    var A: TA;
    begin A.N := TN<TB>.Create(); A.N.V.Q := 5; WriteLn(A.N.V.Q, ' ', SizeOf(TA), ' ', SizeOf(TB), ' ', TN<TB>.S) end;
    begin Loc(); WriteLn(TH<Int64>.Create().Go(1), ' ', TH<string>.Create().Go('a')) end.
    ''';
  Src2 = '''
    program r4b;
    type
      TBox<T> = record V: T; const S = SizeOf(T); end;
      TItem = record A: Int64; end;
      THold<T> = class V: TBox<T>; I: TItem; end;
    procedure Outer();
    type TItem = record A, B, C: Int64; end;
      procedure Inner();
      type TX = record F: TBox<TY>; I: TItem; end; TY = record G: TItem; P: ^TX; end;
      var H: THold<TY>;
      begin
        H := THold<TY>.Create();
        WriteLn(SizeOf(TX), ' ', SizeOf(TY), ' ', SizeOf(H.I), ' ', TBox<TY>.S, ' ', SizeOf(H.V))
      end;
    begin Inner() end;
    begin Outer() end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '5 16 32 32' + LE + '51632 51632' + LE, 0);
  AssertRunsOnAll(Src2, '56 32 8 32 32' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_GenericMethod_NamesClassParameter;
const
  Src1 = '''
    program gm1;
    type
      TG<T> = class
        V: T;
        function GM<U>(const X: U): Int;
        function M(): Int;
      end;
      TI8 = Int8;
    function TG<T>.GM<U>(const X: U): Int;
    var A: T; F: reference to function(): Int;
    begin
      F := function(): Int begin Result := SizeOf(T); end;
      Result := SizeOf(T) * 100 + SizeOf(A) * 10 + F();
    end;
    function TG<T>.M(): Int; begin Result := Self.GM<TI8>(1); end;
    procedure P();
    type TI8 = Int64;
    var V: string; A: string; G: TG<TI8>;
    begin
      G := TG<TI8>.Create();
      WriteLn(G.M(), ' ', G.GM<Byte>(1), ' ', G.GM<TI8>(1));
    end;
    begin
      P();
    end.
    ''';
  Src2 = '''
    program su1;
    type TH<T> = class V: T; function GM<U>(const X: U): Int; end;
    function TH<T>.GM<U>(const X: U): Int; type TA = record C: T; D: U; end; var A: TA; Z: T; begin Result := SizeOf(TA) * 10 + SizeOf(Z); end;
    var H: TH<Int64>; B: Int8; begin H := TH<Int64>.Create(); WriteLn(H.GM<Int8>(B)); end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '888 888 888' + LE, 0);
  AssertRunsOnAll(Src2, '168' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_GenericRoutine_CallsItself;
const
  Src1 = '''
    program gr2;
    type
      TP = class
        function Rec<U>(const X: U; N: Int): Int;
        function Even<U>(const X: U; N: Int): Boolean;
        function Odd<U>(const X: U; N: Int): Boolean;
      end;
      TG<T> = class
        V: T;
        function Rec<U>(const X: U; N: Int): string;
        function GM<T>(const X: T): Int;
      end;
    function TP.Rec<U>(const X: U; N: Int): Int;
    begin
      if N = 0 then Exit(0);
      Result := 1 + Self.Rec<U>(X, N - 1);
    end;
    function TP.Even<U>(const X: U; N: Int): Boolean;
    begin
      if N = 0 then Exit(True);
      Result := Self.Odd<U>(X, N - 1);
    end;
    function TP.Odd<U>(const X: U; N: Int): Boolean;
    begin
      if N = 0 then Exit(False);
      Result := Self.Even<U>(X, N - 1);
    end;
    function TG<T>.Rec<U>(const X: U; N: Int): string;
    begin
      if N = 0 then Exit('.');
      Result := 'r' + Self.Rec<U>(X, N - 1);
    end;
    function TG<T>.GM<T>(const X: T): Int;
    var Y: T;
    begin
      Y := X;
      Result := Y;
    end;
    function Count<U>(const X: U; N: Int): Int;
    begin
      if N = 0 then Exit(0);
      Result := 1 + Count<U>(X, N - 1);
    end;
    var P: TP; G: TG<Int8>; Q: Int64;
    begin
      P := TP.Create();
      G := TG<Int8>.Create();
      Q := 300;
      WriteLn(P.Rec<Int8>(1, 3), P.Even<string>('a', 5), G.Rec<Int>(1, 2));
      WriteLn(Count<Int8>(1, 3), ' ', G.GM<Int64>(Q));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '3Falserr.' + LE + '3 300' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_NestedType_InClosuresAndGenerics;
const
  Src1 = '''
    program q1;
    type
      TS = record X, Y, Z: Int64; end;
      TK = class
       public
        type TS = record X: Int64; end;
        procedure Go();
        function Gen<T>(V: T): Int;
      end;
      TG<T> = class(TK)
       public
        const C = SizeOf(TS);
        var F: TS; V: T;
        function M(A: TS): Int;
        property P: TS read F;
      end;
    procedure TK.Go();
    type TPr = reference to function(A: TS): TS;
    var P: TPr; V, W: TS; N: Int;
    begin
      N := 3;
      P := function(A: TS): TS
        var L: TS; Q: reference to function(B: TS): Int;
        const D = SizeOf(TS);
        begin
          L := A; L.X := L.X + N + SizeOf(TS) + SizeOf(L) * 100 + D * 10000;
          Q := function(B: TS): Int var Z: TS; begin Z := B; Result := SizeOf(Z) + SizeOf(TS) end;
          L.X := L.X + Q(L) * 1000000;
          Result := L
        end;
      V.X := 1; W := P(V); WriteLn(W.X)
    end;
    function TK.Gen<T>(V: T): Int;
    var L: TS; P: reference to function(A: TS): Int;
    begin
      P := function(A: TS): Int var Z: TS; begin Z := A; Result := SizeOf(Z) end;
      Result := SizeOf(L) + SizeOf(TS) * 100 + P(L) * 10000 + SizeOf(V) * 1000000
    end;
    function TG<T>.M(A: TS): Int;
    var L: TS; P: reference to function(A: TS): Int;
    begin
      P := function(A: TS): Int var Z: TS; begin Z := A; Result := SizeOf(Z) + SizeOf(TS) end;
      L := A; F := A; Result := SizeOf(L) + P(L) * 100 + SizeOf(Self.P) * 10000 + C * 100000 + SizeOf(V) * 10000000
    end;
    var K: TK; G: TG<TS>; H: TG<Int8>; S: TK.TS; U: TS;
    begin
      K := TK.Create(); K.Go(); WriteLn(K.Gen<Int8>(1), ' ', K.Gen<TS>(U));
      G := TG<TS>.Create(); H := TG<Int8>.Create();
      WriteLn(G.M(S), ' ', H.M(S))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '16080812' + LE + '1080808 24080808' + LE + '240881608 10881608' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_NestedType_GenericMethodFromAnywhere;
const
  Src1 = '''
    program k4;
    type
      TS = record X, Y, Z: Int64; end;
      TFoo = class
        type TS = record X: Int64; end;
        function Get<T>(V: T): Int64;
        function Conv<T>(A: TS; V: T): Int;
        procedure Go;
      end;
    function TFoo.Get<T>(V: T): Int64;
    var L: TS;
    begin
      Result := SizeOf(L);
    end;
    function TFoo.Conv<T>(A: TS; V: T): Int;
    var L: TS;
    begin
      L := A;
      Result := SizeOf(L);
    end;
    procedure TFoo.Go;
    begin
      WriteLn('inside ', Get<Int8>(1));
    end;
    var F: TFoo; S: TS;
    begin
      F := TFoo.Create();
      F.Go();
      WriteLn('outside ', F.Get<Int>(1));
    end.
    ''';
  Src2 = '''
    program k5;
    type
      TS = record X, Y, Z: Int64; end;
      TFoo = class
        type TS = record X: Int64; end;
        function Get<T>(V: T): Int64;
        function Conv<T>(A: TS; V: T): Int;
        procedure Go;
      end;
    function TFoo.Get<T>(V: T): Int64;
    var L: TS;
    begin
      Result := SizeOf(L);
    end;
    function TFoo.Conv<T>(A: TS; V: T): Int;
    var L: TS;
    begin
      L := A;
      Result := SizeOf(L);
    end;
    procedure TFoo.Go;
    begin
      WriteLn('inside ', Get<Int>(1));
    end;
    var F: TFoo; S: TS;
    begin
      F := TFoo.Create();

      WriteLn('outside ', F.Get<Int>(1));  F.Go();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, 'inside 8' + LE + 'outside 8' + LE, 0);
  AssertRunsOnAll(Src2, 'outside 8' + LE + 'inside 8' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_NestedType_InGenericHeadings;
const
  Src1 = '''
    program g1;
    type
      TFoo = class
        type TS = record X: Byte; end;
        function Q<T>(V: T): Int;
        function P<T>(V: T; const S: TS): TS;
        function R: Int;
      end;
    function TFoo.Q<T>(V: T): Int;
    var L: TS;
    begin
      L.X := 3;
      Result := SizeOf(L) + SizeOf(TS) * 10 + Self.P<T>(V, L).X * 100;
    end;
    function TFoo.P<T>(V: T; const S: TS): TS;
    begin
      Result := S;
    end;
    function TFoo.R: Int;
    begin
      Result := Self.Q<Int>(3);
    end;
    var F: TFoo;
    begin
      F := TFoo.Create();
      WriteLn(F.R());
      WriteLn(F.Q<Int>(1));
    end.
    ''';
  Src2 = '''
    program q8;
    type
      TBase = class public type TKey = record A, B: Int64; end; end;
      TMid<T> = class(TBase) public K: TKey; V: T; function KK(X: TKey): TKey; end;
      TGen<T> = class(TMid<T>) public L: TKey; function Z(X: TKey): Int; property P: TKey read L; end;
    function TMid<T>.KK(X: TKey): TKey; begin Result := X; Result.A := Result.A + SizeOf(TKey) end;
    function TGen<T>.Z(X: TKey): Int; begin Result := KK(X).A + SizeOf(L) end;
    var G: TGen<Int8>; K: TBase.TKey;
    begin G := TGen<Int8>.Create(); K.A := 1; WriteLn(G.Z(K)); G.L := G.KK(K); WriteLn(G.P.A) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '311' + LE + '311' + LE, 0);
  AssertRunsOnAll(Src2, '33' + LE + '17' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_NestedType_HidesUnitType;
const
  Src1 = '''
    program n1;
    type
      TS = record A: Int8; end;
      TV = Int64; TBef = 0..3;
      TC = class
       public
        type TS = record A, B: Int64; end;
        const Z = SizeOf(TS);
        const H = High(TV); type TV = Int8;
        const L = High(TA);
        type TA = array[0..6] of Int8;
        var F: TS;
        function M(): Int;
        function P(const X: TS; var Y: TA): Int;
        function R(): TS;
      end;
      TA = array[0..2] of Int8;
      TR = record
        type TS = record A, B, C: Int64; end;
        const Z = SizeOf(TS);
        var F: TS;
      end;
      TD = class(TC)
       public
        const ZD = SizeOf(TS);
        var G: TS;
      end;
    function TC.M(): Int; const Q = SizeOf(TS); begin Result := Q end;
    function TC.P(const X: TS; var Y: TA): Int; var V: TS; W: array of TS; I: Int; Q: ^TS; begin I := SizeOf(Y); Result := SizeOf(X) * 100000 + SizeOf(V) * 1000 + I * 100 + SizeOf(W[0]) + SizeOf(Q^) end;
    function TC.R(): TS; begin Result.B := 5 end;
    var YY: TC.TA;
    begin
      WriteLn(TC.Create().P(TC.Create().F, YY), ' ', TC.Create().R().B);
      WriteLn(TC.Z, ' ', SizeOf(TC.Create().F), ' ', TC.H, ' ', TC.L);
      WriteLn(TR.Z, ' ', TD.ZD, ' ', SizeOf(TD.Create().G), ' ', TC.Create().M(), ' ', SizeOf(TS))
    end.
    ''';
  Src2 = '''
    program n2;
    type
      TS = record A: Int8; end;
      TC = class
       public
        type TS = record A, B: Int64; end;
        var F: TS;
        function P(const X: TS): Int;
        function R(): TS;
        static function St(): Int;
      end;
      TD = class(TC)
       public
        var G: TS; H: array of TS; I: array[0..1] of TS; J: ^TS;
        function P2(const X: TS): Int;
      end;
      TX = class
        procedure Q(A: TS);
      end;
    function TC.P(const X: TS): Int; var V: TS; W: array of TS; I: Int; Q: ^TS; begin Result := SizeOf(X) * 1000000 + SizeOf(V) * 10000 + SizeOf(W[0]) * 100 + SizeOf(Q^) end;
    function TC.R(): TS; begin Result.B := 5 end;
    static function TC.St(): Int; var V: TS; begin Result := SizeOf(V) * 100 + SizeOf(TS) end;
    function TD.P2(const X: TS): Int; var V: TS; begin Result := SizeOf(X) * 100 + SizeOf(V) end;
    procedure TX.Q(A: TS); begin WriteLn(SizeOf(A)) end;
    var S: TS; D: TD;
    begin
      D := TD.Create();
      WriteLn(TC.Create().P(D.F), ' ', TC.Create().R().B, ' ', TC.St(), ' ', D.P2(D.G));
      WriteLn(SizeOf(D.G), ' ', SizeOf(D.H[0]), ' ', SizeOf(D.I), ' ', SizeOf(D.J^));
      TX.Create().Q(S)
    end.
    ''';
  Src3 = '''
    program n8;
    type
      TS = class public X: Int; end;
      IS1 = interface function G(): Int; end;
      TC = class(TS, IS1)
       public
        type TS = record A, B: Int64; end;
        type IS1 = Int8;
        var F: TS; H: IS1;
        function G(): Int;
      end;
    function TC.G(): Int; begin Result := SizeOf(F) * 10 + SizeOf(H) + X end;
    var I: IS1; C: TC;
    begin C := TC.Create(); C.X := 2; I := C; WriteLn(I.G()) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '1616732 5' + LE + '16 16 127 6' + LE + '24 16 16 16 1' + LE, 0);
  AssertRunsOnAll(Src2, '16161616 5 1616 1616' + LE + '16 16 32 16' + LE + '1' + LE, 0);
  AssertRunsOnAll(Src3, '163' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_NestedType_ConstOfHidingType;
const
  Src1 = '''
    program n3b;
    type
      TC = class
       public
        const Z = SizeOf(TN);
        type TN = record A, B: Int64; end;
      end;
      TA = array[0..TC.Z] of Int8;
      TR = record F: array[0..TC.Z] of Int8; end;
    begin WriteLn(TC.Z, ' ', SizeOf(TA), ' ', SizeOf(TR)) end.
    ''';
  Src2 = '''
    program n4;
    type
      TN = Int8;
      TC = class
       public
        const Z = SizeOf(TN);
        type TN = record A, B: Int64; end;
      end;
      TA = array[0..TC.Z] of Int8;
    begin WriteLn(TC.Z, ' ', SizeOf(TA)) end.
    ''';
  Src3 = '''
    program n9b;
    type
      TS = Int8;
      TE = class(TD) public const ZE = SizeOf(TS) + 1; end;
      TD = class(TC) public const ZD = SizeOf(TS); end;
      TC = class public type TS = record A, B: Int64; end; end;
      TB = array[0..TD.ZD] of Int8;
    begin WriteLn(TE.ZE, ' ', TD.ZD, ' ', SizeOf(TB)) end.
    ''';
  Src4 = '''
    program n10;
    type
      TS = Int8;
      TC = class public type TS = record A, B: Int64; end; end;
      TD = class(TC) public const ZD = SizeOf(TS); end;
      TB = array[0..TD.ZD] of Int8;
    begin WriteLn(TD.ZD, ' ', SizeOf(TB)) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '16 17 17' + LE, 0);
  AssertRunsOnAll(Src2, '16 17' + LE, 0);
  AssertRunsOnAll(Src3, '17 16 17' + LE, 0);
  AssertRunsOnAll(Src4, '16 17' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_NestedType_NotInGenericBody;
const
  Src1 = '''
    program n5t;
    type
      TItem = record A: Int8; end;
      TBox<T> = class public F: TItem; V: T; function S(): Int; end;
      TC = class
       public
        type TItem = record A, B: Int64; end;
        var F: TBox<TItem>;
        procedure Go();
      end;
      TD = class(TC)
       public
        procedure Go2();
      end;
    function TBox<T>.S(): Int; var X: TItem; begin Result := SizeOf(X) * 10000 + SizeOf(F) * 100 + SizeOf(V) end;
    procedure TC.Go();
    var B: TBox<Int32>; C: TBox<TItem>; D: TBox<TC.TItem>;
    begin
      B := TBox<Int32>.Create(); C := TBox<TItem>.Create(); D := C; F := C;
      WriteLn(B.S(), ' ', C.S(), ' ', D.S(), ' ', F.S())
    end;
    procedure TD.Go2();
    var B: TBox<Int8>; C: TBox<TItem>;
    begin
      B := TBox<Int8>.Create(); C := TBox<TItem>.Create();
      WriteLn(B.S(), ' ', C.S())
    end;
    var U: TBox<TItem>;
    begin
      U := TBox<TItem>.Create(); WriteLn(U.S());
      TC.Create().Go(); TD.Create().Go2()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '10101' + LE + '10104 10116 10116 10116' + LE + '10101 10116' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_NestedType_OfLocalRecordInMethod;
const
  Src1 = '''
    program n6;
    type
      TZ = Int8;
      TK = class
       public
        type TZ = Int16;
        procedure M();
      end;
    procedure TK.M();
    type TQ = record type TZ = record P, R: Int64; end; public A: TZ; const S = SizeOf(TZ); end;
    var Q: TQ; Z: TZ;
    begin Q.A.P := 3; WriteLn(SizeOf(Q), ' ', SizeOf(Z), ' ', Q.A.P) end;
    begin TK.Create().M() end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '16 2 3' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_FieldOfLaterRecord;
const
  Src =
    '''
    program P;
    type
      TA = record
        X: TB;
        Y: Int64;
        Z: array[0..1] of TC;
        W: string;
      end;
      TB = record
        P, Q: Int64;
      end;
      TC = record
        B: Byte;
        S: string;
      end;
      TK = class
        V: TA;
        N: Int64;
      end;
    var
      V: TA;
      K: TK;
    begin
      V.X.P := 1;
      V.X.Q := 2;
      V.Y := 3;
      V.Z[0].S := 'a';
      V.Z[1].B := 4;
      V.Z[1].S := 'b';
      V.W := 'w';
      K := TK.Create();
      K.N := 5;
      K.V := V;
      WriteLn(V.X.P, V.X.Q, V.Y, V.Z[0].S, V.Z[1].B, V.Z[1].S, V.W, ' ',
        SizeOf(TA));
      WriteLn(K.V.X.P, K.V.X.Q, K.V.Y, K.V.Z[0].S, K.V.Z[1].B, K.V.Z[1].S,
        K.V.W, K.N)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '123a4bw 64' + LE + '123a4bw5' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_GenericInstanceOverBlockRecord;
const
  Src =
    '''
    program P;
    type
      TBox<T> = record
        F: T;
        G: Int64;
      end;
      TR = record
        P, Q: Int64;
      end;
      TA = TBox<TR>;
    var
      V: TA;
    begin
      V.F.P := 1;
      V.F.Q := 2;
      V.G := 3;
      WriteLn(V.F.P, V.F.Q, V.G, ' ', SizeOf(TA))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '123 24' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_NestedRecordReachedEarly;
const
  Src =
    '''
    program P;
    type
      TR = record
        X, Y: Int64;
      end;
      TOwn = class
      public
        type
          TS = record
            A: TR;
            B: Int64;
            C: TLater;
            D: string;
          end;
      end;
      PS = ^TOwn.TS;
      TAl = TOwn.TS;
      TArr = array of TOwn.TS;
      TLater = record
        S: string;
        N: Int64;
      end;
    var
      V: TAl;
      Q: PS;
      L: TArr;
    begin
      V.A.X := 1;
      V.A.Y := 2;
      V.B := 3;
      V.C.S := 'c';
      V.C.N := 4;
      V.D := 'd';
      Q := @V;
      SetLength(L, 2);
      L[1] := Q^;
      WriteLn(L[1].A.X, L[1].A.Y, L[1].B, L[1].C.S, L[1].C.N, L[1].D, ' ',
        SizeOf(TAl))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '123c4d 48' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_SizeOfBlockRecord;
const
  Src =
    '''
    program P;
    type
      TR = record
        A: Byte;
        B: TIn;
        type
          TIn = record
            C: Int64;
          end;
      end;
      TB = array[0..SizeOf(TR) - 1] of Byte;
      TI = 0..SizeOf(TB);
      TC = class
      public
        const
          Z = SizeOf(TR);
          L = SizeOf(TLate) + Z;
        type
          TBytes = array[0..Z] of Byte;
        var
          F: array[0..L - 1] of Byte;
      end;
      TD = array[0..TC.Z] of Byte;
      TLate = record
        Q: Int64;
        R: TR;
      end;
    begin
      WriteLn(SizeOf(TR), ' ', SizeOf(TB), ' ', High(TI), ' ', TC.Z, ' ',
        TC.L, ' ', SizeOf(TC.TBytes), ' ', Length(TC.Create().F), ' ',
        SizeOf(TD))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '16 16 16 16 40 17 40 17' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_SizeAskedWhileFieldsAreAdded;
const
  SrcRecord =
    '''
    program g2;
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
    var I: TItem;
    begin
      I.Id := 3; I.Kids := TNode<TItem>.Create(); I.Kids.V.Id := 4;
      WriteLn(I.Id, I.Kids.V.Id, ' ', SizeOf(TItem), ' ', TNode<TItem>.Sz);
    end.
    ''';
  SrcGeneric =
    '''
    program gr1;
    type
      TNode<T> = class
      public
        const Sz = SizeOf(T);
        var V: T; Next: TNode<T>;
      end;
      TItem<X> = record
        Id: X;
        Kids: TNode<TItem<X>>;
        More: X;
      end;
      TI = TItem<Int64>;
      TN = TNode<TI>;
    var A: array[0..1] of TI; G: Int64;
    begin
      G := 7;
      A[0].Id := 1; A[1].Id := 2; A[1].More := 3;
      A[1].Kids := TN.Create();
      A[1].Kids.V.Id := 9;
      WriteLn(A[0].Id, A[1].Id, A[1].Kids.V.Id, A[1].More, G, ' ', SizeOf(TI), ' ', TN.Sz)
    end.
    ''';
  SrcRetried =
    '''
    program a1;
    type
      TR = record
        type TE = TLater;
        var A: Int64; B: TE; C: Int64;
      end;
      TC = class const Z = SizeOf(TR); end;
      TLater = Int32;
    var V: TR;
    begin
      V.A := 1; V.B := 2; V.C := 3;
      WriteLn(V.A, ' ', V.B, ' ', V.C, ' ', SizeOf(TR), ' ', TC.Z);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcRecord, '34 16 16' + LE, 0);
  AssertRunsOnAll(SrcGeneric, '12937 24 24' + LE, 0);
  AssertRunsOnAll(SrcRetried, '1 2 3 24 24' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_SizeAskedByGeneric_OutsideItsScope;
const
  SrcNested =
    '''
    program f2;
    type
      TBx<T> = class
       public
        const N = SizeOf(T);
        var H: T;
      end;
      TA = class X: TBx<TR>; Y: Int64; end;
      TR = record
        type TS = record A, B: Int64; end;
        var P: Int64; R: TS;
      end;
    var V: TR; S: TR.TS;
    begin
      V.R.B := 5; V.P := 1; S := V.R;
      WriteLn(SizeOf(TR), ' ', S.B);
    end.
    ''';
  SrcParamName =
    '''
    program e7;
    type
      TKey = record Q: array[0..9] of Int64; end;
      TMap<TKey, TVal> = class
       public
        const N = SizeOf(TVal);
        var H: TKey;
      end;
      TA = class X: TMap<Byte, TR>; Y: Int64; end;
      TR = record P: Int64; R: TKey; end;
    var V: TR;
    begin
      V.R.Q[9] := 5; V.P := 1;
      WriteLn(SizeOf(TR), ' ', TMap<Byte, TR>.N, ' ', V.R.Q[9]);
    end.
    ''';
  SrcParamOwnName =
    '''
    program e6;
    type
      T = record Q: array[0..9] of Int64; end;
      TBx<T> = class
       public
        const N = SizeOf(T);
        var H: T;
      end;
      TA = class X: TBx<TR>; Y: Int64; end;
      TR = record P: Int64; R: T; end;
    begin
      WriteLn(SizeOf(TR), ' ', TBx<TR>.N);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcNested, '24 5' + LE, 0);
  AssertRunsOnAll(SrcParamName, '88 88 5' + LE, 0);
  AssertRunsOnAll(SrcParamOwnName, '88 88' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_GenericConstant_WaitsForLaterType;
const
  SrcUsed =
    '''
    program hb6;
    const N = 100;
    type
      TBx<T> = class
      public
        const N = SizeOf(T); M = N * 2;
        var H: T;
        function Get(): Int;
      end;
      TR = record A: TLater; B: Int64; end;
      TAl = TBx<TR>;
      TDer = class(TAl)
      public const Q = M + 1;
      end;
      TLater = record X: Int64; end;
      TArr = array[0..TAl.M] of Byte;
    function TBx<T>.Get(): Int;
    begin Result := N + M end;
    begin WriteLn(TAl.Create().Get(), ' ', TDer.Q, ' ', SizeOf(TArr)) end.
    ''';
  SrcNestedAlias =
    '''
    program hb1;
    type
      TBx<T> = class
      public
        const N = SizeOf(T);
        var H: T; K: Int64;
        function Get(): Int64;
      end;
      TR = record A: TLater; B: Int64; end;
      TOwn = class
      public
        type TI = TBx<TR>;
      end;
      TAl = TOwn.TI;
      TLater = record X: Int64; end;
    function TBx<T>.Get(): Int64;
    begin Result := K end;
    var B: TBx<TR>;
    begin
      B := TBx<TR>.Create(); B.H.B := 5; B.K := 6;
      WriteLn(B.H.B, B.Get())
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcUsed, '48 33 33' + LE, 0);
  AssertRunsOnAll(SrcNestedAlias, '56' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_MemberConstants_NotTheUnits;
const
  SrcInherited =
    '''
    program o3b;
    const N = 100;
    type
      TLate = record X, Y: Int32; end;
      TBase = class
       public
        const N = 5;
      end;
      TOwn = class(TBase)
       public
        const M = N + 1;
        var F: array[0..N] of Byte;
      end;
    begin
      WriteLn(TOwn.M, ' ', SizeOf(TOwn.Create().F));
    end.
    ''';
  SrcForward =
    '''
    program b1;
    type
      TOwn = class;
      TOwn = class
       public
        const N = 3;
      end;
      TI = 0..TOwn.N;
      TA = array[TI] of Int;
      TS = set of 0..TOwn.N;
    var V: TA;
    begin
      WriteLn(High(TI), Length(V));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInherited, '6 6' + LE, 0);
  AssertRunsOnAll(SrcForward, '34' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestError_SizeNotKnown;
begin
  AssertRefused('a field of a later type',
    'program P; type TR = record A: TL; end; ' +
    'TB = array[0..SizeOf(TR) - 1] of Byte; TL = record A: Int64; end; ' +
    'begin end.',
    'The size of ''TR'' is not known here: the type ''TL'' of its field ' +
    '''A'' is declared later');
  AssertRefused('a later type', 'program P; type ' +
    'TB = array[0..SizeOf(TL) - 1] of Byte; TL = record A: Int64; end; ' +
    'begin end.', 'Unknown type ''TL''');
  { its bound was the unit's N }
  AssertRefused('a nested subrange over a constant that waits',
    'program P; const N = 100; type TOwn = class public ' +
    'const N = SizeOf(TLate); type TI = 0..N; end; TAl = TOwn.TI; ' +
    'TLate = record X: Int64; end; begin end.',
    'Unknown type ''TOwn.TI''');
  AssertRefused('aliases that wait for each other',
    'program P; type TBx<T> = class end; TA = TBx<TB>; TB = TBx<TA>; ' +
    'begin end.',
    'Type ''TA'' is declared in terms of itself');
  AssertRefused('aliases that need each other through an array',
    'program P; type TKey<T> = record V: Int64; end; TA = TKey<TB>; ' +
    'TB = array of TA; begin end.',
    'Type ''TA'' is declared in terms of itself');
  AssertRefused('a set of a record that waits',
    'program P; type TKey<T> = record V: Int64; end; TCol = TKey<TL>; ' +
    'TS = set of TCol; TL = class end; begin end.',
    'Set base type ''TCol'' must be an enumeration');
end;

procedure TE2ETypeLayoutTests.TestError_ContainsItself;
begin
  AssertRefused('through another',
    'program P; type TA = record X: TB; end; ' +
    'TB = record Y: array[0..1] of TA; end; begin end.',
    'Record ''TA'' contains itself');
  AssertRefused('through a nested one',
    'program P; type T = record B: TN; type TN = record A: T; end; end; ' +
    'begin end.', 'contains itself');
  AssertRefused('generic',
    'program P; type T<X> = record A: X; B: T<X>; end; var V: T<Int>; ' +
    'begin end.', 'contains itself');
end;

procedure TE2ETypeLayoutTests.TestError_InheritsFromItself;
begin
  AssertRefused('directly', 'program P; type T = class(T) end; begin end.',
    'Class ''T'' inherits from itself');
  AssertRefused('through another',
    'program P; type TA = class(TB) end; TB = class(TA) end; begin end.',
    'inherits from itself');
  AssertRefused('generic', 'program P; type TG<T> = class(TG<T>) end; ' +
    'var V: TG<Int>; begin end.', 'inherits from itself');
  AssertRefused('two generics over each other', 'program P; type ' +
    'TA<T> = class(TB<T>) end; TB<T> = class(TA<T>) end; var V: TA<Int>; ' +
    'begin end.', 'Class ''TA<Int64>'' inherits from itself');
  AssertRefused('a type argument as the parent', 'program P; type ' +
    'TG<T> = class(T) end; TA = class(TG<TA>) end; begin end.',
    'Class ''TA'' inherits from itself');
end;

procedure TE2ETypeLayoutTests.TestRun_MemberConstants_OrderAndScope;
const
  Src =
    '''
    program P;
    const
      N = 7;
      Late = 20;
    type
      TG<T> = record
        A: array[0..N] of T;
      end;
      TC = class
        X: TG<Byte>;
        Z: array[0..N] of Byte;
        procedure P();
      public
        const
          First = Late + 1;
          Late = 2;
          N = 3;
          Names: array[0..1] of string = ('a', 'b');
          T: Int = 5;
          M = T + 1;
        type
          TI = 0..N;
      end;
      TD = class(TC)
        V: array[0..N] of Byte;
      end;
    procedure TC.P();
    begin
      WriteLn(Length(X.A), Length(Z), High(TI), ' ', First, ' ', M)
    end;
    begin
      TC.Create().P();
      WriteLn(Length(TD.Create().V))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '843 21 6' + LE + '4' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestError_MemberConstant_BeforeDeclaration;
begin
  AssertRefused('later sibling',
    'program P; type T = class const M = N + 1; const N = 4; end; ' +
    'begin end.', 'references ''N'', which is not a constant');
end;

procedure TE2ETypeLayoutTests.TestRun_CastsThroughAliases_Release;
const
  Src =
    '''
    program P;
    type
      IFoo = interface
        function Get(): Int;
      end;
      TObj = class(TObject, IFoo)
        function Get(): Int;
        destructor Destroy; override;
      end;
      TAl = TObj;
      TOwn = class
      public
        type
          TK = TObj;
          TI = IFoo;
      end;
    function TObj.Get(): Int;
    begin
      Result := 11
    end;
    destructor TObj.Destroy;
    begin
      WriteLn('D');
      inherited Destroy()
    end;
    function Mk(): TObject;
    begin
      Result := TObj.Create()
    end;
    function MkI(): IFoo;
    begin
      Result := TObj.Create()
    end;
    procedure Run();
    var
      B: TObj;
      I: IFoo;
      N: Int;
    begin
      B := TAl(Mk());
      B := nil;
      WriteLn(1);
      B := TOwn.TK(Mk());
      B := nil;
      WriteLn(2);
      N := TOwn.TK(Mk()).Get();
      WriteLn(N);
      I := TOwn.TI(MkI());
      WriteLn(I.Get());
      I := nil;
      WriteLn(3)
    end;
    begin
      Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'D' + LE + '1' + LE + 'D' + LE + '2' + LE + 'D' + LE +
    '11' + LE + '11' + LE + 'D' + LE + '3' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_HiddenNestedType_AsTypeArgument;
const
  Src =
    '''
    program P;
    uses Generics.Collections;
    type
      IBox<T> = interface
        function Get(): T;
      end;
      TBox<T> = class(TObject, IBox<T>)
        V: T;
        function Get(): T;
      end;
      TOwn = class
      strict private
        type
          TSP = record
            B: Int;
          end;
          TArr = array[0..1] of TSP;
        FS: TBox<TSP>;
        FL: TList<TSP>;
        FN: TDictionary<string, TList<TSP>>;
      public
        function Mk(): IBox<TSP>;
        function One(): TSP;
        procedure Go();
      end;
    function Same<T>(const X: T): T;
    begin
      Result := X
    end;
    function TBox<T>.Get(): T;
    begin
      Result := V
    end;
    function TOwn.Mk(): IBox<TSP>;
    begin
      FS := TBox<TSP>.Create();
      FS.V := Self.One();
      Result := FS
    end;
    function TOwn.One(): TSP;
    begin
      Result.B := 7
    end;
    procedure TOwn.Go();
    var
      A: TBox<TArr>;
    begin
      A := TBox<TArr>.Create();
      A.V[1].B := 4;
      FL := TList<TSP>.Create();
      FL.Add(Same<TSP>(Same(A.Get()[1])));
      FN := TDictionary<string, TList<TSP>>.Create();
      FN.Add('k', FL);
      WriteLn(FN['k'][0].B)
    end;
    begin
      TOwn.Create().Go();
      WriteLn(TOwn.Create().Mk().Get().B, Same(TOwn.Create().One()).B)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src, '4' + LE + '77' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_ImplementationResult_NestedTypeArgument;
const
  Src =
    '''
    program P;
    type
      TBox<T> = class
        V: T;
      end;
      TOwn = class
      private
        type
          TSP = record
            B: Int;
          end;
      public
        function Mk(): TBox<TSP>;
      end;
    function TOwn.Mk(): TBox<TSP>;
    begin
      Result := TBox<TSP>.Create();
      Result.V.B := 7
    end;
    begin
      WriteLn(TOwn.Create().Mk().V.B)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '7' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_GenericClass_ParentDeclaredInBlock;
const
  SrcSize =
    '''
    program q8g;
    type
      TBase = class
       public
        Id: Int64; S: string;
        procedure Fill();
      end;
      TBx<T> = class(TBase) public V: T; end;
      TR = record F: TBx<Int64>; X: Int64; end;
      TC = class public const Z = SizeOf(TR); end;
    procedure TBase.Fill(); begin Id := 9; S := 'long enough string ' + 'x' end;
    var B: TBx<Int64>;
    begin B := TBx<Int64>.Create(); B.V := 4; B.Fill(); WriteLn(B.V) end.
    ''';
  SrcPointer =
    '''
    program q8f;
    type
      TBase = class
       public
        procedure A1(); virtual;
        procedure A2(); virtual;
      end;
      TBx<T> = class(TBase) public V: T; end;
      TOwn = class
       public
        type TS = record X: Int64; end; TL = TBx<Int64>;
      end;
      PS = ^TOwn.TS;
    procedure TBase.A1(); begin WriteLn('a1') end;
    procedure TBase.A2(); begin WriteLn('a2') end;
    var B: TBx<Int64>; C: TBase;
    begin B := TBx<Int64>.Create(); C := B; C.A1(); C.A2(); WriteLn(C is TBase, B.V) end.
    ''';
  SrcArgument =
    '''
    program q8h;
    type
      TNode<T> = class public const Sz = SizeOf(T); var V: T; end;
      TBx<T> = class(TBase) public W: T; end;
      TA = class public X: TNode<TR>; end;
      TBase = class
       public
        Id: Int64; S: string;
        procedure Fill(); virtual;
      end;
      TR = record F: TBx<Int64>; X: Int64; end;
    procedure TBase.Fill(); begin Id := 9; S := 'long enough string ' + 'x' end;
    var B: TBx<Int64>; A: TA;
    begin A := TA.Create(); A.X := TNode<TR>.Create(); B := TBx<Int64>.Create(); A.X.V.F := B; B.W := 4; B.Fill(); WriteLn(B.W, B.Id) end.
    ''';
  SrcAlias =
    '''
    program j2;
    type
      TObj = class Id: Int64; procedure SetId(); end;
      TBx<T> = class(TObj) V: T; end;
      TBI = TBx<Int64>;
    procedure TObj.SetId(); begin Id := 9 end;
    var B: TBI;
    begin B := TBI.Create(); B.V := 1; B.SetId(); WriteLn(B.V, B.Id) end.
    ''';
  SrcBody =
    '''
    program w3;
    uses Generics.Collections;
    type
      TNode<T> = class(TRoot) public V: T; Kids: TList<TNode<T>>; function Sum(): Int; end;
      TTree = class public Top: TNode<Int>; end;
      TAlias = TNode<Int>;
      TRoot = class public Tag: Int; constructor Create(ATag: Int); function Sum(): Int; virtual; end;
    constructor TRoot.Create(ATag: Int); begin Tag := ATag end;
    function TRoot.Sum(): Int; begin Result := Tag end;
    function TNode<T>.Sum(): Int; var N: TNode<T>; begin Result := Tag; if Kids <> nil then for N in Kids do Result := Result + N.Sum() end;
    var T: TTree; A: TAlias;
    begin T := TTree.Create(); T.Top := TNode<Int>.Create(5); T.Top.Kids := TList<TNode<Int>>.Create(); A := TAlias.Create(8); T.Top.Kids.Add(A); WriteLn(T.Top.Sum(), ' ', T.Top.Tag, ' ', A.V) end.
    ''';
  SrcInterface =
    '''
    program q9;
    type
      TBx<T> = class(TObject, IFoo)
       public
        V: T;
        function G(): Int;
      end;
      TOwn = class
       public
        type TS = record X: Int64; end;
             TL = TBx<Int64>;
      end;
      PS = ^TOwn.TS;
      IFoo = interface function G(): Int; end;
    function TBx<T>.G(): Int; begin Result := 5 end;
    var I: IFoo;
    begin I := TBx<Int64>.Create(); WriteLn(I.G()) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSize, '4' + LE, 0);
  AssertRunsOnAll(SrcPointer, 'a1' + LE + 'a2' + LE + 'True0' + LE, 0);
  AssertRunsOnAll(SrcArgument, '49' + LE, 0);
  AssertRunsOnAll(SrcAlias, '19' + LE, 0);
  AssertRunsOnAll(SrcBody, '13 5 0' + LE, 0);
  AssertRunsOnAll(SrcInterface, '5' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_GenericInstance_HasOneDescriptor;
const
  SrcClass =
    '''
    program q7;
    type
      TBx<T> = class
       public
        Next: array of TBx<T>;
        L: TLate;
        V: T;
      end;
      TOwn = class
       public
        type TS = record X: Int64; end;
             TL = TBx<Int64>;
        var F: TL;
      end;
      PS = ^TOwn.TS;
      TLate = record X, Y: Int64; end;
    var B: TBx<Int64>;
    begin
      B := TBx<Int64>.Create(); B.V := 4;
      SetLength(B.Next, 1); B.Next[0] := TBx<Int64>.Create(); B.Next[0].V := 5;
      WriteLn(B.V, B.Next[0].V);
    end.
    ''';
  SrcRecord =
    '''
    program q7e;
    type
      TBx<T> = record
        N: ^TBx<T>;
        A: array of TBx<T>;
        V: T;
        L: TLate;
        W: T;
      end;
      TOwn = class
       public
        type TS = record X: Int64; end;
             TL = TBx<Int64>;
        var F: TL;
      end;
      PS = ^TOwn.TS;
      TLate = record X, Y: Int64; end;
    var B: TBx<Int64>;
    begin
      SetLength(B.A, 2); B.A[1].V := 5;
      WriteLn(SizeOf(B.N^), ' ', SizeOf(B.A[0]), ' ', SizeOf(B));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClass, '45' + LE, 0);
  AssertRunsOnAll(SrcRecord, '48 48 48' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_ParentDeclaredLater;
const
  SrcPlain =
    '''
    program w4;
    type
      TA = class(TB) public Y: Int; procedure Hi(); override; end;
      TB = class public X: Int64; procedure Hi(); virtual; end;
    procedure TB.Hi(); begin WriteLn('b', X) end;
    procedure TA.Hi(); begin inherited Hi(); WriteLn('a', Y) end;
    var A: TA;
    begin A := TA.Create(); A.X := 5; A.Y := 6; A.Hi() end.
    ''';
  SrcThroughGeneric =
    '''
    program w5;
    type
      TG<T> = class(TB) public G: T; end;
      TA = class(TG<Int>) public Y: Int; end;
      TB = class public X: Int64; procedure Hi(); virtual; end;
    procedure TB.Hi(); begin WriteLn('b', X) end;
    var A: TA;
    begin A := TA.Create(); A.X := 5; A.Y := 6; A.G := 7; A.Hi(); WriteLn(A.Y, A.G) end.
    ''';
  SrcAllKinds =
    '''
    program w2;
    type
      TW<T> = class(TMid<T>, IGet<T>) public function Get(): T; end;
      TUse = class(TW<TRec>) public Own: Int; A: array of TW<TRec>; end;
      TMid<T> = class(TBase) public M: TPair<T>; end;
      TPair<T> = record A, B: T; N: TW<T>; end;
      IGet<T> = interface function Get(): T; end;
      TRec = record P: Int64; Q: TLast; end;
      TPR = TPair<TRec>;
      TK = class public const Z = SizeOf(TPR); Y = SizeOf(TRec); end;
      TBase = class public Id: Int64; procedure Hi(); virtual; end;
      TKid = class(TUse) public procedure Hi(); override; end;
      TLast = record R: Int64; S: string; end;
    function TW<T>.Get(): T; begin Result := M.B end;
    procedure TBase.Hi(); begin WriteLn('base ', Id) end;
    procedure TKid.Hi(); begin inherited Hi(); WriteLn('kid ', M.B.Q.S) end;
    var K: TKid; G: IGet<TRec>; B: TBase;
    begin
      K := TKid.Create(); K.Id := 7; K.Own := 3; K.M.B.Q.S := 'str' + IntToStr(4); K.M.N := K;
      SetLength(K.A, 2); K.A[1] := K; B := K; B.Hi(); G := K;
      WriteLn(G.Get().Q.S, ' ', TK.Z, ' ', TK.Y, ' ', K.A[1].Id, ' ', K.Own);
      K.M.N := nil; K.A[1] := nil
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcPlain, 'b5' + LE + 'a6' + LE, 0);
  AssertRunsOnAll(SrcThroughGeneric, 'b5' + LE + '67' + LE, 0);
  AssertRunsOnAll(SrcAllKinds, 'base 7' + LE + 'kid str4' + LE + 'str4 56 24 7 3' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_WaitingConstant_NamedByOthers;
const
  SrcDescendant =
    '''
    program r7b;
    type
      TBx<T> = class public const N = SizeOf(T); var H: T; end;
      TCx<T> = class public const Q = SizeOf(T) + 1; var H: TBx<T>; G: array[0..Q] of Byte; end;
      TDx<T> = class(TBx<T>) public const R = N + 1; var J: T; end;
      TR = record A: TLater; B: Int64; end;
      TAl = TDx<TR>;
      TLater = record X: Int64; end;
    begin WriteLn(TDx<TR>.R, ' ', ' ', TDx<TR>.N, ' ') end.
    ''';
  SrcBounds =
    '''
    program q2;
    uses Generics.Collections;
    type
      TBx<T> = class
       public
        const N = SizeOf(T); K = N div 8;
        var H: T; L: TList<TBx<T>>;
        function Get(X: Int = N): Int;
        function Arr(): Int;
        static function S(): Int;
      end;
      TD<T> = class(TBx<T>)
        function Q(): Int;
        var G: array[0..N] of Byte;
      end;
      TR = record A: TLater; B: Int64; end;
      TAl = TBx<TR>;
      TAd = TD<TR>;
      TLater = record X: Int64; end;
      TA2 = array[0..TAl.K] of Byte;
    function TBx<T>.Get(X: Int): Int; begin Result := X + N end;
    function TBx<T>.Arr(): Int; var A: array[0..N - 1] of T; begin Result := Length(A) + SizeOf(A) end;
    static function TBx<T>.S(): Int; begin Result := N end;
    function TD<T>.Q(): Int; begin Result := N * 2 + K end;
    var D: TAd;
    begin D := TAd.Create(); WriteLn(D.Get(), ' ', D.Arr(), ' ', TAl.S(), ' ', D.Q(), ' ', Length(D.G), ' ', SizeOf(TA2), ' ', TAl.N, ' ', TBx<TR>.K) end.
    ''';
  SrcUnitConst =
    '''
    program r8c;
    const K = 6;
    type
      TG<T> = class public V: T; end;
      TOwn = class(TG<Int64>)
       public
        type TS = record A: array[0..K] of Byte; end;
      end;
      TB = array[0..SizeOf(TOwn.TS)] of Byte;
      TLast = record X: Int; end;
    begin WriteLn(SizeOf(TB)) end.
    ''';
  SrcGenericParent =
    '''
    program q6c;
    const K = 6;
    type
      TKind = (ka, kb, kc);
      TG<T> = class public const G = SizeOf(T); var V: T; end;
      TOwn = class(TG<Int64>)
       public
        const D = Ord(kc); M = K + 1; Z = G + 1;
        type TS = record A: array[0..K] of Byte; end; TI = 0..K; TJ = 0..G;
        var F: array[0..Z] of Byte; S: TS;
      end;
      TB = array[0..SizeOf(TOwn.TS)] of Byte;
      TIx = TOwn.TI;
    begin WriteLn(SizeOf(TB), ' ', High(TIx), ' ', TOwn.Z, ' ', SizeOf(TOwn.Create().F), ' ', High(TOwn.TJ)) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcDescendant, '17  16 ' + LE, 0);
  AssertRunsOnAll(SrcBounds, '32 272 16 34 17 3 16 2' + LE, 0);
  AssertRunsOnAll(SrcUnitConst, '8' + LE, 0);
  AssertRunsOnAll(SrcGenericParent, '8 6 9 10 8' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_AliasOverLaterType;
const
  SrcAlias =
    '''
    program mc7b;
    type
      TBx<T> = class public V: T; end;
      TBI = TBx<TItem>;
      TItem = class public Id: Int64; end;
    var L: TBI; M: TBx<TItem>;
    begin L := TBx<TItem>.Create(); M := L; M.V := TItem.Create(); WriteLn(M.V.Id) end.
    ''';
  SrcPhantom =
    '''
    program x08;
    type
      TPh<T> = class public Id: Int64; end;
      TPr<T> = record Id: Int64; end;
      TV<T> = class public V: T; end;
      TM<T> = class public function F(A: T): Int64; end;
      IF1<T> = interface function G(A: T): T; end;
      TFn<T> = reference to function(A: T): Int64;
      TPA<T> = class public A: ^T; end;
      TDA<T> = class public A: array of T; end;
      TA = TPh<TPh<TL>>;
      TL = class public X: Int64; end;
    function TM<T>.F(A: T): Int64; begin Result := 7 end;
    var A: TA;
    begin A := TA.Create(); A.Id := 3; WriteLn(A.Id) end.
    ''';
  SrcInterface =
    '''
    program x24;
    type
      IF1<T> = interface function G(): Int64; end;
      TA = IF1<TL>;
      TAx = class(TObject, TA) public function G(): Int64; end;
      TL = class public X: Int64; end;
    function TAx.G(): Int64; begin Result := 5 end;
    var A: TA;
    begin A := TAx.Create(); WriteLn(A.G()) end.
    ''';
  SrcChain =
    '''
    program w11;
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
    var U: TUser; L: TList<TUser>; P: PId; H: THold; D: TKey<TKey<TNum>>; E: TDeep; K: TKey<TUser>;
    begin
      U := TUser.Create(); U.Id.Value := 4; U.Kids := TList<TUser>.Create(); L := U.Kids; L.Add(TUser.Create());
      P := @U.Id; H := THold.Create(); H.A[1] := P^; SetLength(H.I, 2); H.I[1] := H.A[1]; H.N := H.I[1]; K := H.N;
      E.Value := 6; D := E;
      WriteLn(L.Count, H.N.Value, K.Value, D.Value, ' ', THold.Z, ' ', SizeOf(TPair));
    end.
    ''';
  SrcBounds =
    '''
    program vb5;
    type
      TKey<T> = record Value: Int64; end;
      TI = TKey<TL>;
      TSr = 0..SizeOf(TI);
      TS = set of TSr;
      TAr = array[TSr] of TI;
      TBy = array[0..SizeOf(TI) - 1] of Byte;
      THold = class public const C = SizeOf(TBy); type TQ = 0..SizeOf(TBy); end;
      TSt = 0..SizeOf(TBy);
      TL = class public X: Int64; end;
    var S: TS;
    begin S := [3]; WriteLn(High(TSr), 3 in S, SizeOf(TAr), ' ', SizeOf(TBy), THold.C, High(TSt)) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcAlias, '0' + LE, 0);
  AssertRunsOnAll(SrcPhantom, '3' + LE, 0);
  AssertRunsOnAll(SrcInterface, '5' + LE, 0);
  AssertRunsOnAll(SrcChain, '1446 8 16' + LE, 0);
  AssertRunsOnAll(SrcBounds, '8True72 888' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_GenericOverNestedTypeOfLocalRecord;
const
  Src =
    '''
    program P;
    type
      TV<T> = record A: T; B: T; end;
      TC<T> = class public V: T; function Size(): Int64; end;
      TQ = record type TZ = record P, Q, R: Int64; end; public A: TZ; end;
      TOwn = class;
      TIdx = 0..TOwn.N;
      TOwn = class public const N = 200; public V: TIdx; end;
    function TC<T>.Size(): Int64; begin Result := SizeOf(V) end;
    procedure One();
    type TQ = record type TZ = record P, Q: Int64; end; type TS = 0..70000;
      public A: TZ; end;
    var B: TV<TQ.TZ>; C: TC<TQ.TZ>; S: TV<TQ.TS>;
    begin
      B.B.Q := 4; C := TC<TQ.TZ>.Create(); C.V := B.B; S.B := 5;
      WriteLn(SizeOf(B), ' ', C.Size(), ' ', C.V.Q, ' ', SizeOf(S), S.B)
    end;
    procedure Two();
    type TQ = record type TZ = record P: Byte; end; public A: TZ; end;
    var B: TV<TQ.TZ>;
    begin B.B.P := 7; WriteLn(SizeOf(B), B.B.P) end;
    var B: TV<TQ.TZ>;
    begin
      One(); Two(); B.B.R := 9; WriteLn(SizeOf(B), B.B.R, ' ', High(TIdx))
    end.
    ''';
begin
  if not ToolchainAvailable() then
  begin
    Ignore('toolchain/RTL not available');
    Exit;
  end;
  AssertRunsOnAll(Src, '32 16 4 85' + #10 + '27' + #10 + '489 200' + #10, 0);
end;

procedure TE2ETypeLayoutTests.TestRun_BetweenAliasAndItsType;
const
  Src =
    '''
    program P;
    type
      TKey<T> = record Value: Int64; end;
      TV<T> = class public V: T; end;
      { in a class a name is the block's own type wherever it stands }
      TWhole = TKey<TWords>;
      TInner = class public const C = SizeOf(Integer); end;
      Integer = record A, B: Int64; end;
      TWords = array of Integer;
      TShade = (red, green, blue);
      TId = record U, V: Int64; end;
    procedure Loc();
    type
      TA = TKey<TDark>;
      TAr = array[red..blue] of Byte;
      TSr = 0..Ord(blue);
      TDark = (pale, dim, red, green, x, blue);
    begin WriteLn(SizeOf(TAr), High(TSr), Ord(blue)) end;
    procedure Members();
    type
      TA = TKey<TArr>;
      TB = TKey<TMid>;
      TE = (ea, eb, ec);
      TMid = eb..ec;
      TArr = array[ea..ec] of Int16;
      TS = set of TMid;
    begin WriteLn(SizeOf(TArr), Ord(Low(TMid)), Ord(High(TMid))) end;
    procedure Pointers();
    type
      TA = TKey<PN>;
      PN = ^TN;
      TN = array[0..1] of PN;
    var N: TN;
    begin N[0] := @N; WriteLn(N[0]^[1] = nil) end;
    procedure Named();
    type
      TA = TV<TB>;
      PI = ^TId;
      TK = TKey<PL>;
      TId = record A: Int64; end;
      TB = array of TId;
      PL = ^TId;
    var X: TA; I: PI;
    begin
      X := TA.Create(); SetLength(X.V, 2); I := @X.V[1]; I^.A := 4;
      WriteLn(X.V[1].A, SizeOf(PL^))
    end;
    begin Loc(); Members(); Pointers(); Named(); WriteLn(TInner.C) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '325' + LE + '612' + LE + 'True' + LE + '48' + LE +
    '16' + LE, 0);
end;

procedure TE2ETypeLayoutTests.TestError_NameBetweenAliasAndItsType;
const
  Head = 'program P; type TKey<T> = record V: Int64; end; ' +
    'TId = record U, V: Int64; end; procedure Loc(); type TA = TKey<TB>; ';
  Tail = ' TId = record A: Int64; end; TB = array of TId; ' +
    'begin end; begin end.';
begin
  AssertRefused('an alias', Head + 'TC = TId;' + Tail,
    '''TId'' in the declaration of ''TC'' is ambiguous');
  AssertRefused('an array', Head + 'TC = array of TId;' + Tail,
    '''TId'' in the declaration of ''TC'' is ambiguous');
  AssertRefused('after the dots of a range',
    Head + 'TC = array[0..TId.K] of Byte;' + Tail,
    '''TId'' in the declaration of ''TC'' is ambiguous');
  AssertRefused('a bound', Head + 'TC = 0..SizeOf(TId);' + Tail,
    '''TId'' in the declaration of ''TC'' is ambiguous');
end;

initialization
  RegisterTest(TE2ETypeLayoutTests);

end.
