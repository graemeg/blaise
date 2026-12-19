{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.generics;

{ End-to-end tests for generics — compile + run on BOTH backends
  (AssertRunsOnAll), so the generated code is actually exercised rather than
  only the IR substring.  Grew out of the test-hardening sweep; each test
  pins behaviour that the IR/semantic-only generics tests cannot see. }

interface

uses
  SysUtils, blaise.testing, cp.test.e2e.base;

type
  TE2EGenericsTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { array-of-T fields of a generic class and record hold managed and plain
      elements }
    procedure TestRun_ArrayOfTypeParamFields;
    { member constants of generic classes and records, qualified on the
      instance and bare in its methods, for two instances; one template in
      a unit, read back from the cached interface
      (BUG-20261030-generic-class-members) }
    procedure TestRun_GenericTypeMemberConstants;
    { a static var of a generic class or record is ONE slot per instance for
      the whole program, whichever units instantiate it: two units and the
      program share TCnt<Int>.Count, TCnt<string> has its own, and a managed
      one (string) is released once, after every unit's finalization -- so
      a unit's finalization can still read it -- with no leak under --debug
      (BUG-20261030-generic-class-members) }
    procedure TestRun_GenericStaticVar_SharedAcrossUnits;
    { every managed kind of generic static var, read and written from the
      instance's methods and qualified, released at exit without a leak }
    procedure TestRun_GenericStaticVar_ManagedKinds_NoLeak;
    { a generic instance's static var reached through a DESCENDANT class
      (TSub = class(TCnt<Int>) in a unit, TP = class(TSub) in the program):
      every object that touches the slot lists the instance, so the slot is
      one weak copy, registered once -- it was defined strong and released
      twice on x86-64 }
    procedure TestRun_GenericStaticVar_ThroughDescendant_NoLeak;
    { the bare names bound for one instance's methods do not leak into
      another generic's bodies analysed meanwhile: TOther<U>.Peek's bare
      Count is the global constant, not TCnt<T>.Count }
    procedure TestRun_GenericStaticVar_BareNamesDoNotLeak;
    { a generic routine's bare names resolve where the template is declared,
      whoever instantiates it: a caller's same-named local, its static
      method and its instance method do not shadow the globals
      (BUG-20261203-generic-func-inherits-method-context) }
    procedure TestRun_GenericFunc_BareNamesFromTemplateContext;
    { A constraint violation on a template declared in a unit is reported
      at the program's line, in the program -- not at that line "in" the
      template's unit (BUG-20261120-constraint-error-no-location) }
    procedure TestCompile_ConstraintError_UnitTemplate_NamesUseSite;
    { A unit's generic routine whose implementation does not repeat the
      interface's constraint still enforces it: the body decl is the
      template, and it lost the constraint, so a violating argument reached
      the body ("has no method 'Area'"); a constraint that disagrees with
      the interface is rejected }
    procedure TestCompile_UnitGenericRoutine_ImplInheritsConstraint;
    { A generic routine read back from a cached unit interface keeps its
      constraints: the .bif reader dropped them, so once the unit was
      cached any argument type was accepted and the body failed }
    procedure TestCompile_CachedGenericRoutine_KeepsConstraint;
    { BUG-20261022-generic-type-method-overloads: overloaded methods,
      constructors and virtual methods of generic classes and records, the
      generic declared in a unit; one virtual overload is overridden, and
      TBox<Integer> holds two overloads substitution made identical }
    procedure TestRun_GenericTypeOverloads;
    procedure TestRun_TwoInstances_SelfCallReachesOwnInstance;
    procedure TestRun_GenericForIn_UserEnumerator;
    procedure TestRun_IMap_OneCallSiteBothImplementations;
    procedure TestRun_TOrderedDictionary_KeepsInsertionOrder;
    procedure TestRun_TDictionary_AddLookupUpdateRemove;
    procedure TestRun_TDictionary_DynArrayValue;
    procedure TestRun_TSet_IncludeExcludeContains;
    procedure TestRun_StackQueueList_OrderAcrossGrow;
    { Generic free functions }
    procedure TestRun_GenericFunc_IntAndString;
    procedure TestRun_GenericFunc_TypedLocal;
    procedure TestRun_GenericFunc_ParamlessTypedLocalReturn;
    procedure TestRun_GenericFunc_TwoTypedLocals;
    { Generic classes / records }
    procedure TestRun_GenericClass_GetSet;
    procedure TestRun_GenericRecord_Fields;
    procedure TestRun_GenericClass_MethodTypedLocal;
    { Multiple type params + distinct instantiations }
    procedure TestRun_GenericRecord_TwoTypeParams;
    procedure TestRun_GenericClass_DistinctInstantiations;
    { Nesting }
    procedure TestRun_NestedGeneric_TBoxOfTBox;
    { Generic base names are case-insensitive (GH #212) }
    procedure TestRun_GenericRef_MixedCaseSpellings_OneType;
    { Local variable named after the type parameter (var t: T) — must not be
      rejected as shadowing a visible type. }
    procedure TestRun_GenericClass_LocalNamedLikeTypeParam;
    procedure TestRun_GenericRecord_LocalNamedLikeTypeParam;
    { Non-generic class inheriting from a generic-class instance
      (class(TBox<Integer>)) — parent classification + symbol mangling. }
    procedure TestRun_InheritFromGenericInstance_MethodAndField;
    procedure TestRun_InheritFromGenericInstance_VirtualOverride;
    { Generic class implementing a (non-generic) interface, used through the
      interface — class(IVal) on a generic template must wire AddImplements. }
    procedure TestRun_GenericClassImplementsInterface;
    procedure TestRun_GenericClassImplementsInterface_MethodArgs;
    { Interface constraint <T: IShape>: the instance calls the interface's
      methods through T, for a direct implementor, an implementor through an
      ancestor class, an implementor of a derived interface, and the
      interface type itself; in a generic function, class and method. }
    procedure TestRun_IntfConstraint_CallsThroughT;
    { Type-argument inference from the arguments: F(C) runs the F<TCircle>
      instance -- free functions (expression and statement), two type
      parameters, 'array of T', a literal yielding to an Int64 variable, and
      generic methods through an instance, the type, Self and a descendant. }
    procedure TestRun_InferTypeArgs_EveryCallForm;
    { Generic METHODS (method-level <T>): a method declaring its own type
      parameter, instantiated per call site (obj.M<Integer>(...)). }
    procedure TestRun_GenericMethod_Pick;
    procedure TestRun_GenericMethod_TwoInstantiations;
    procedure TestRun_GenericMethod_UsesSelfField;
    procedure TestRun_GenericMethod_TwoTypeParams;
    procedure TestRun_GenericMethod_OutOfLineImpl;
    { Every explicit call form of a generic method runs: static through the
      type name (own and inherited), unqualified from an instance and a
      static method, and as statements
      (BUG-20261106-static-generic-method-call). }
    procedure TestRun_GenericMethod_EveryExplicitCallForm;

    { Open-array parameters whose ELEMENT type is the class's type parameter
      (BUG-20260803-generic-open-array-elem-type) }
    procedure TestRun_GenericOpenArray_ElementTypeIsT;
    procedure TestRun_GenericOpenArray_PassesElementToTMethod;
    procedure TestRun_GenericOpenArray_StaticFactory;
    procedure TestRun_GenericOpenArray_TwoInstantiations;

    { Member visibility survives import of a generic }
    procedure TestRun_GenericImport_PrivateMethodIsRejected;
    procedure TestRun_GenericImport_PublicMethodStillReachable;
    { GH #228: TDictionary with numeric keys and values, and with a static
      array as the value type (x86-64 failed to assemble the instance:
      its symbols carried the '[0..3]' of the array type) }
    procedure TestRun_Dictionary_NumericAndStaticArrayTypeArgs;
    { a generic function instance called more than once ("Ambiguous
      overload" on the second call) }
    procedure TestRun_GenericFunc_CalledTwice;
    { GH #217: generic procedures and a discarded generic function called as
      statements -- one and two type parameters, var parameters, after
      `if` -- (it was "Bare reference to 'GenericProc' requires ()") }
    procedure TestRun_GenericProcedure_CalledAsStatement;
    { A static procedure, and a static function whose result is dropped, of
      a generic class called as statements -- TW<Int>.Go(1); -- with two
      type arguments, after `if`, as TW<T>.Go(A) in another generic's body,
      and a constructor whose result is dropped (it was "Expected '(' after
      generic type arguments"; only the expression form parsed) }
    procedure TestRun_GenericClassStaticMethod_CalledAsStatement;
    { A generic class overriding an abstract method of a non-generic parent,
      called through the parent type, for two instances (it was "Runtime
      error: abstract method called"; a plain virtual parent method worked) }
    procedure TestRun_GenericOverrideOfAbstractMethod;
    { The type parameter is in scope in a generic function's body: a
      generic class constructed over T (TBox<T>.Create()) and SizeOf(T)
      (they failed with "Unknown type '^T' for field in 'TList<T>'" and
      "Undeclared identifier 'T'") }
    procedure TestRun_GenericFunc_BodyUsesTypeParam;
    { T(X), a value cast to the type parameter, at every integer kind and an
      enum, with boundary values, in a generic class method and a generic
      function -- the result matches the concrete cast.  arm64 failed to
      compile it (BUG-20261028-arm64-typeparam-cast). }
    procedure TestRun_TypeParamCast_EveryIntegerKind;
    { [Weak] on a field of a generic class: the instance's field is weak,
      as in a non-generic class -- it does not keep its target alive and is
      cleared when the target dies.  The attribute was dropped when the
      template was instantiated. }
    procedure TestRun_WeakFieldOfGenericClass;
    { ...and the same with the generic class in a unit. }
    procedure TestRun_WeakFieldOfGenericClass_InUnit;
    { [Weak] and [Unretained] on a field of a generic RECORD: the [Weak]
      field does not keep its target alive and is cleared when it dies, the
      [Unretained] one takes no reference.  Both were silently strong: the
      attributes were never carried to the instance
      (BUG-20261219-weak-generic-record-field). }
    procedure TestRun_NonOwningFieldsOfGenericRecord;
    { ...and the same with the generic record in a unit. }
    procedure TestRun_NonOwningFieldsOfGenericRecord_InUnit;
    { A unit's interface alias of a generic instance (TContours =
      TList<TContour>) used from a program, through a method and the default
      indexed property: arm64 called the getter under the unit's prefix, which
      the instance's methods do not carry, and the link failed. }
    procedure TestRun_GenericInstanceAlias_InUnit;
    { A dictionary whose values are dictionaries, and a list of them: the
      inner instance's comma split the outer argument list, and the
      declaration failed with 'Unknown type' }
    procedure TestRun_DictionaryOfDictionaries;
    { A generic routine declared 'forward': a call did nothing, as the
      declaration without a body stayed the template. }
    procedure TestRun_ForwardGenericRoutine;
    procedure TestRun_ForwardGenericRoutine_InUnit;
  end;

implementation

const
  LE = #10;

procedure TE2EGenericsTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-generics');
end;

const
  SrcFuncIntStr = '''
    program Prg;
    function Max<T>(A, B: T): T; begin if A > B then Result := A else Result := B end;
    function Pick<T>(C: Boolean; A, B: T): T; begin if C then Result := A else Result := B end;
    begin
      WriteLn(Max<Int>(3, 7));
      WriteLn(Pick<string>(True, 'yes', 'no'))
    end.
    ''';

  SrcFuncTypedLocal = '''
    program Prg;
    function Echo<T>(X: T): T; var tmp: T; begin tmp := X; Result := tmp end;
    begin WriteLn(Echo<Int>(8)) end.
    ''';

  SrcFuncParamlessLocal = '''
    program Prg;
    function Zero<T>: T; var v: T; begin Result := v end;
    begin WriteLn(Zero<Int>()) end.
    ''';

  SrcFuncTwoLocals = '''
    program Prg;
    function Sum<T>(A, B: T): T; var x, y: T; begin x := A; y := B; Result := x + y end;
    begin WriteLn(Sum<Int>(20, 22)) end.
    ''';

  SrcClassGetSet = '''
    program Prg;
    type TBox<T> = class
      FV: T;
      procedure SetV(V: T); begin FV := V end;
      function GetV: T; begin Result := FV end;
    end;
    var b: TBox<Int>;
    begin b := TBox<Int>.Create(); b.SetV(99); WriteLn(b.GetV()); b.Free() end.
    ''';

  SrcRecordFields = '''
    program Prg;
    type TPair<T> = record A, B: T; end;
    var pr: TPair<Int>;
    begin pr.A := 10; pr.B := 32; WriteLn(pr.A + pr.B) end.
    ''';

  SrcClassMethodLocal = '''
    program Prg;
    type TBox<T> = class
      FV: T;
      function Get: T; var tmp: T; begin tmp := FV; Result := tmp end;
      procedure Put(X: T); var local: T; begin local := X; FV := local end;
    end;
    var b: TBox<Int>;
    begin b := TBox<Int>.Create(); b.Put(33); WriteLn(b.Get()); b.Free() end.
    ''';

  SrcRecordTwoParams = '''
    program Prg;
    type TKV<K, V> = record Key: K; Val: V; end;
    var kv: TKV<string, Int>;
    begin kv.Key := 'age'; kv.Val := 40; WriteLn(kv.Key, '=', kv.Val) end.
    ''';

  SrcDistinctInst = '''
    program Prg;
    type TBox<T> = class FV: T; procedure SetV(V: T); begin FV := V end; function GetV: T; begin Result := FV end; end;
    var bi: TBox<Int>; bs: TBox<string>;
    begin
      bi := TBox<Int>.Create(); bi.SetV(5);
      bs := TBox<string>.Create(); bs.SetV('hi');
      WriteLn(bi.GetV(), ' ', bs.GetV());
      bi.Free(); bs.Free()
    end.
    ''';

  SrcNestedBox = '''
    program Prg;
    type TBox<T> = class
      FV: T;
      procedure SetV(V: T); begin FV := V end;
      function GetV: T; begin Result := FV end;
    end;
    var outer: TBox<TBox<Int>>; inner: TBox<Int>;
    begin
      inner := TBox<Int>.Create(); inner.SetV(7);
      outer := TBox<TBox<Int>>.Create(); outer.SetV(inner);
      WriteLn(outer.GetV().GetV());
      outer.Free(); inner.Free()
    end.
    ''';

{ GH #212.  A generic referenced under a differently-cased spelling must
  resolve to the SAME instantiation, not fail and not mint a second one.

  The IR-level tests assert that the template resolves and that the instances
  are identical descriptors; this one proves the program actually links and
  runs — one monomorphisation means one set of emitted methods, and the
  assignment `c := a` below only compiles if all three spellings really are the
  same type.

  The odd spelling comes FIRST deliberately: the defect was order-dependent,
  and a leading exact-case reference masked it. }
const
  SrcMixedCaseGeneric =
    '''
    program p;
    type
      TBox<T> = class
        FValue: T;
        procedure SetV(AV: T);
        function GetV(): T;
      end;
      TIntBox = tbox<Int>;
    procedure TBox<T>.SetV(AV: T);
    begin
      Self.FValue := AV
    end;
    function TBox<T>.GetV(): T;
    begin
      Result := Self.FValue
    end;
    var
      a: tbox<Int>;
      b: TBOX<Int>;
      c: TIntBox;
    begin
      a := tbox<Int>.Create();
      a.SetV(11);
      WriteLn(a.GetV());
      b := TBOX<Int>.Create();
      b.SetV(22);
      WriteLn(b.GetV());
      c := a;
      WriteLn(c.GetV());
      a.Free(); b.Free()
    end.
    ''';

procedure TE2EGenericsTests.TestRun_GenericRef_MixedCaseSpellings_OneType;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcMixedCaseGeneric, '11' + LE + '22' + LE + '11' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericFunc_IntAndString;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcFuncIntStr, '7' + LE + 'yes' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericFunc_TypedLocal;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcFuncTypedLocal, '8' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericFunc_ParamlessTypedLocalReturn;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcFuncParamlessLocal, '0' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericFunc_TwoTypedLocals;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcFuncTwoLocals, '42' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericClass_GetSet;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClassGetSet, '99' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericRecord_Fields;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcRecordFields, '42' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericClass_MethodTypedLocal;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClassMethodLocal, '33' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericRecord_TwoTypeParams;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcRecordTwoParams, 'age=40' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericClass_DistinctInstantiations;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcDistinctInst, '5 hi' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_NestedGeneric_TBoxOfTBox;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcNestedBox, '7' + LE, 0);
end;

const
  SrcClassLocalLikeParam = '''
    program Prg;
    type TB<T> = class
      V: T;
      function R: T; var t: T; begin t := V; Result := t end;
    end;
    var b: TB<Int>;
    begin b := TB<Int>.Create(); b.V := 7; WriteLn(b.R()); b.Free() end.
    ''';

  SrcRecordLocalLikeParam = '''
    program Prg;
    type TW<T> = record
      V: T;
      function R: T; var t: T; begin t := V; Result := t end;
    end;
    var w: TW<Int>;
    begin w.V := 55; WriteLn(w.R()) end.
    ''';

procedure TE2EGenericsTests.TestRun_GenericClass_LocalNamedLikeTypeParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClassLocalLikeParam, '7' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericRecord_LocalNamedLikeTypeParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcRecordLocalLikeParam, '55' + LE, 0);
end;

const
  SrcInheritGenericMethodField = '''
    program P;
    type
      TBox<T> = class
        FVal: T;
        procedure SetIt(v: T); begin FVal := v; end;
        function GetIt: T; begin Result := FVal; end;
      end;
      TIntBox = class(TBox<Int>) end;
    var b: TIntBox;
    begin
      b := TIntBox.Create;
      b.SetIt(7);
      WriteLn(b.GetIt());
      WriteLn(b.FVal);
      b := nil
    end.
    ''';

  SrcInheritGenericVirtual = '''
    program P;
    type
      TBase<T> = class
        function Describe: string; virtual; begin Result := 'base' end;
        function Wrap: string; begin Result := '[' + Self.Describe() + ']' end;
      end;
      TIntD = class(TBase<Int>)
        function Describe: string; override; begin Result := 'derived' end;
      end;
    var d: TBase<Int>;
    begin
      d := TIntD.Create;
      WriteLn(d.Wrap());
      d := nil
    end.
    ''';

procedure TE2EGenericsTests.TestRun_InheritFromGenericInstance_MethodAndField;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritGenericMethodField, '7' + LE + '7' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_InheritFromGenericInstance_VirtualOverride;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritGenericVirtual, '[derived]' + LE, 0);
end;

const
  SrcGenericImplementsIntf = '''
    program P;
    type
      IVal = interface function Get: Int; end;
      TBox<T> = class(IVal)
        FV: Int;
        constructor Create(v: Int); begin FV := v end;
        function Get: Int; begin Result := FV end;
      end;
    var iv: IVal;
    begin
      iv := TBox<Int>.Create(77);
      WriteLn(iv.Get());
      iv := nil
    end.
    ''';

  SrcGenericImplementsIntfArgs = '''
    program P;
    type
      IAdder = interface function Add(a, b: Int): Int; end;
      TCalc<T> = class(IAdder)
        function Add(a, b: Int): Int; begin Result := a + b end;
      end;
    var ad: IAdder;
    begin
      ad := TCalc<Int>.Create;
      WriteLn(ad.Add(15, 27));
      ad := nil
    end.
    ''';

procedure TE2EGenericsTests.TestRun_GenericClassImplementsInterface;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcGenericImplementsIntf, '77' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericClassImplementsInterface_MethodArgs;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcGenericImplementsIntfArgs, '42' + LE, 0);
end;

const
  SrcIntfConstraint = '''
    program Prog;
    type
      IShape = interface
        function Area: Int;
        function Name: string;
      end;
      ISolid = interface(IShape)
        function Volume: Int;
      end;
      TSquare = class(TObject, IShape)
        FSide: Int;
        constructor Create(ASide: Int);
        function Area: Int;
        function Name: string;
      end;
      TBigSquare = class(TSquare)
        function Name: string;
      end;
      TCube = class(TObject, ISolid)
        function Area: Int;
        function Name: string;
        function Volume: Int;
      end;
      THolder<T: IShape> = class
        FItem: T;
        constructor Create(AItem: T);
        function Describe: string;
      end;
      TUtil = class
        function Measure<T: IShape>(const S: T): Int;
      end;
    constructor TSquare.Create(ASide: Int); begin FSide := ASide end;
    function TSquare.Area: Int; begin Result := FSide * FSide end;
    function TSquare.Name: string; begin Result := 'square' end;
    function TBigSquare.Name: string; begin Result := 'big' end;
    function TCube.Area: Int; begin Result := 54 end;
    function TCube.Name: string; begin Result := 'cube' end;
    function TCube.Volume: Int; begin Result := 27 end;
    constructor THolder<T>.Create(AItem: T); begin FItem := AItem end;
    function THolder<T>.Describe: string;
    begin
      Result := FItem.Name() + '=' + IntToStr(FItem.Area())
    end;
    function TUtil.Measure<T>(const S: T): Int; begin Result := S.Area() + 1 end;
    function Describe<T: IShape>(const S: T): string;
    begin
      Result := S.Name() + ':' + IntToStr(S.Area())
    end;
    var
      Sq: TSquare; Big: TBigSquare; C: TCube; I: IShape; U: TUtil;
      HB: THolder<TBigSquare>;
    begin
      Sq := TSquare.Create(3);
      Big := TBigSquare.Create(4);
      C := TCube.Create();
      I := TSquare.Create(5);
      WriteLn(Describe<TSquare>(Sq));
      WriteLn(Describe<TBigSquare>(Big));
      WriteLn(Describe<TCube>(C));
      WriteLn(Describe<IShape>(I));
      HB := THolder<TBigSquare>.Create(Big);
      WriteLn(HB.Describe());
      U := TUtil.Create();
      WriteLn(U.Measure<TCube>(C))
    end.
    ''';

const
  SrcInferTypeArgs = '''
    program Prog;
    type
      IShape = interface
        function Area: Int;
      end;
      TSquare = class(TObject, IShape)
        FSide: Int;
        constructor Create(ASide: Int);
        function Area: Int;
      end;
      TUtil = class
        FTag: string;
        function Pick<T>(Cond: Boolean; A, B: T): T;
        static function Make<T>(A: T): T;
        procedure Show<T>(const X: T);
        function Inner(): string;
      end;
      TSub = class(TUtil)
      end;
    constructor TSquare.Create(ASide: Int); begin FSide := ASide end;
    function TSquare.Area: Int; begin Result := FSide * FSide end;
    function TUtil.Pick<T>(Cond: Boolean; A, B: T): T;
    begin if Cond then Result := A else Result := B end;
    static function TUtil.Make<T>(A: T): T; begin Result := A end;
    procedure TUtil.Show<T>(const X: T); begin WriteLn(FTag, ':show') end;
    function TUtil.Inner(): string;
    begin
      Show(1);
      Result := Pick(False, 'x', 'y')
    end;
    function AreaOf<T: IShape>(const S: T): Int; begin Result := S.Area() end;
    function Max<T>(A, B: T): T;
    begin if A > B then Result := A else Result := B end;
    function First<T>(const A: array of T): T; begin Result := A[0] end;
    function Join<K, V>(A: K; B: V): string;
    begin Result := IntToStr(A) + '/' + B end;
    procedure Log<T>(const X: T); begin WriteLn('log ', X) end;
    var
      Sq: TSquare; N: Int64; W: Int32; Names: array of string; U: TUtil;
      S: TSub;
    begin
      Sq := TSquare.Create(3);
      WriteLn(AreaOf(Sq));
      N := 5000000000;
      WriteLn(Max(1, N));
      W := -5;
      WriteLn(Max(-1, W));
      WriteLn(Max(W, 3 - 10));
      WriteLn(Max(3, 9));
      SetLength(Names, 2);
      Names[0] := 'alpha';
      Names[1] := 'beta';
      WriteLn(First(Names));
      WriteLn(Join(7, 'seven'));
      Log('stmt');
      U := TUtil.Create();
      U.FTag := 'u';
      WriteLn(U.Pick(True, 'a', 'b'));
      WriteLn(TUtil.Make(42));
      U.Show(Sq);
      WriteLn(U.Inner());
      S := TSub.Create();
      S.FTag := 's';
      WriteLn(S.Pick(False, 10, 20));
      WriteLn(TSub.Make('inherited'))
    end.
    ''';

procedure TE2EGenericsTests.TestRun_InferTypeArgs_EveryCallForm;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInferTypeArgs,
    '9' + LE + '5000000000' + LE + '-1' + LE + '-5' + LE + '9' + LE +
    'alpha' + LE + '7/seven' + LE +
    'log stmt' + LE + 'a' + LE + '42' + LE + 'u:show' + LE + 'u:show' + LE +
    'y' + LE + '20' + LE + 'inherited' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_IntfConstraint_CallsThroughT;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcIntfConstraint,
    'square:9' + LE + 'big:16' + LE + 'cube:54' + LE + 'square:25' + LE +
    'big=16' + LE + '55' + LE, 0);
end;

const
  SrcGenMethodPick = '''
    program Prog;
    type
      TUtil = class
        function Pick<T>(cond: Boolean; a, b: T): T;
          begin if cond then Result := a else Result := b end;
      end;
    var u: TUtil;
    begin
      u := TUtil.Create;
      WriteLn(u.Pick<Int>(True, 7, 9));
      WriteLn(u.Pick<Int>(False, 7, 9));
      u := nil
    end.
    ''';

  SrcGenMethodTwo = '''
    program Prog;
    type
      TUtil = class
        function Echo<T>(x: T): T; begin Result := x end;
      end;
    var u: TUtil;
    begin
      u := TUtil.Create;
      WriteLn(u.Echo<Int>(42));
      WriteLn(u.Echo<string>('hi'));
      u := nil
    end.
    ''';

  SrcGenMethodSelf = '''
    program Prog;
    type
      TBox = class
        FBase: Int;
        constructor Create(b: Int); begin FBase := b end;
        function Combine<T>(x: T): T; begin Result := x end;
        function Offset: Int; begin Result := FBase end;
      end;
    var b: TBox;
    begin
      b := TBox.Create(100);
      WriteLn(b.Combine<Int>(5) + b.Offset());
      b := nil
    end.
    ''';

  SrcGenMethodTwoParams = '''
    program Prog;
    type
      TUtil = class
        function First<A, B>(x: A; y: B): A; begin Result := x end;
      end;
    var u: TUtil;
    begin
      u := TUtil.Create;
      WriteLn(u.First<Int, string>(7, 'ignored'));
      u := nil
    end.
    ''';

procedure TE2EGenericsTests.TestRun_GenericMethod_Pick;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcGenMethodPick, '7' + LE + '9' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericMethod_TwoInstantiations;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcGenMethodTwo, '42' + LE + 'hi' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericMethod_UsesSelfField;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcGenMethodSelf, '105' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericMethod_TwoTypeParams;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcGenMethodTwoParams, '7' + LE, 0);
end;

const
  { Out-of-line implementation form: the body lives outside the class. }
  SrcGenMethodOutOfLine = '''
    program Prog;
    type
      TUtil = class
        function Pick<T>(cond: Boolean; a, b: T): T;
      end;
    function TUtil.Pick<T>(cond: Boolean; a, b: T): T;
    begin if cond then Result := a else Result := b end;
    var u: TUtil;
    begin
      u := TUtil.Create;
      WriteLn(u.Pick<string>(True, 'aa', 'bb'));
      WriteLn(u.Pick<Int>(False, 1, 2));
      u := nil
    end.
    ''';

const
  SrcGenMethodCallForms =
    '''
        program P;
        type
          TBase = class
          public
            static function Conv<T>(const A: T): T;
          end;
          TBox = class(TBase)
          public
            function Id<T>(const A: T): T;
            procedure Show<T>(const A: T);
            static procedure SShow<T>(const A: T);
            procedure Inner();
            static procedure SInner();
          end;
        static function TBase.Conv<T>(const A: T): T;
        begin
          Result := A;
        end;
        function TBox.Id<T>(const A: T): T;
        begin
          Result := A;
        end;
        procedure TBox.Show<T>(const A: T);
        begin
          WriteLn(A);
        end;
        static procedure TBox.SShow<T>(const A: T);
        begin
          WriteLn(A);
        end;
        procedure TBox.Inner();
        begin
          WriteLn(Id<string>('i1') + Conv<string>('i2'));
          Show<string>('i3');
          SShow<string>('i4');
          Self.Show<Int>(5);
        end;
        static procedure TBox.SInner();
        begin
          WriteLn(Conv<string>('s1'));
          SShow<string>('s2');
          TBox.SShow<Int>(3);
        end;
        var B: TBox;
        begin
          B := TBox.Create();
          WriteLn(TBox.Conv<string>('m1') + TBase.Conv<string>('m2'));
          TBox.SShow<string>('m3');
          B.Show<string>('m4');
          B.Inner();
          TBox.SInner();
          WriteLn(TBox.Conv<Int>(41) + 1);
        end.
        ''';

procedure TE2EGenericsTests.TestRun_GenericMethod_EveryExplicitCallForm;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcGenMethodCallForms,
    'm1m2' + LE + 'm3' + LE + 'm4' + LE + 'i1i2' + LE + 'i3' + LE + 'i4' + LE +
    '5' + LE + 's1' + LE + 's2' + LE + '3' + LE + '42' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericMethod_OutOfLineImpl;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcGenMethodOutOfLine, 'aa' + LE + '2' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ Open-array parameters with a generic element type                    }
{ ------------------------------------------------------------------ }

procedure TE2EGenericsTests.TestRun_GenericOpenArray_ElementTypeIsT;
begin
  { `array of T` must substitute T at instantiation.  It used to leave the
    ELEMENT type unresolved -- it fell back to Integer -- so indexing the
    array in a TBox<string> reported 'expected string but got Int32'.
    Plain T parameters were always substituted correctly; only the nested
    element type was missed. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TBox<T> = class
        procedure Probe(const AItems: array of T);
      end;
    procedure TBox<T>.Probe(const AItems: array of T);
    var V: T;
    begin
      V := AItems[0];
      WriteLn(V)
    end;
    var B: TBox<string>;
    begin
      B := TBox<string>.Create();
      B.Probe(['hello', 'world'])
    end.
    ''', 'hello' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericOpenArray_PassesElementToTMethod;
begin
  { The indirect shape: an element read from `array of T` is handed to a
    method taking T.  This is what AddAll/AddRange on a generic collection
    needs, and it failed with 'No matching overload ... with 1 argument(s)'
    because the element typed as Integer. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TBox<T> = class
        FAcc: string;
        procedure Add(const V: T);
        procedure AddAll(const AItems: array of T);
      end;
    procedure TBox<T>.Add(const V: T);
    begin
      FAcc := FAcc + V
    end;
    procedure TBox<T>.AddAll(const AItems: array of T);
    var I: Int;
    begin
      for I := Low(AItems) to High(AItems) do
        Self.Add(AItems[I])
    end;
    var B: TBox<string>;
    begin
      B := TBox<string>.Create();
      B.AddAll(['a', 'b', 'c']);
      WriteLn(B.FAcc)
    end.
    ''', 'abc' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericOpenArray_StaticFactory;
begin
  { The motivating case: a static factory on the generic itself, taking a
    bracket literal.  This is the shape TSet<T>.From uses. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TBox<T> = class
        FN: Int;
        FFirst: T;
        static function From(const AItems: array of T): TBox<T>;
      end;
    static function TBox<T>.From(const AItems: array of T): TBox<T>;
    begin
      Result := TBox<T>.Create();
      Result.FN := High(AItems) - Low(AItems) + 1;
      if Result.FN > 0 then
        Result.FFirst := AItems[0]
    end;
    var B: TBox<string>;
    begin
      B := TBox<string>.From(['x', 'y', 'z']);
      WriteLn(B.FN);
      WriteLn(B.FFirst)
    end.
    ''', '3' + LE + 'x' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericOpenArray_TwoInstantiations;
begin
  { Two instantiations of the same generic must each get their OWN element
    type -- a fix that substituted once and cached would pass the single-
    instantiation tests above and fail here. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TBox<T> = class
        procedure First(const AItems: array of T);
      end;
    procedure TBox<T>.First(const AItems: array of T);
    var V: T;
    begin
      V := AItems[0];
      WriteLn(V)
    end;
    var
      S: TBox<string>;
      N: TBox<Int>;
    begin
      S := TBox<string>.Create();
      N := TBox<Int>.Create();
      S.First(['str']);
      N.First([42])
    end.
    ''', 'str' + LE + '42' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ Member visibility across a generic import                            }
{ ------------------------------------------------------------------ }

procedure TE2EGenericsTests.TestRun_GenericImport_PrivateMethodIsRejected;
var
  Output: string;
  RCode:  Int;
  Ok:     Boolean;
begin
  { A `private` method on a generic was callable from any importing unit,
    while the same method on a NON-generic class was correctly rejected.
    Two causes, both needed: ReadGenericClassPayload rebuilt the method decl
    without Visibility, and the instantiated decl's OwningUnit names the
    ANALYSING compilation (deliberately — every unit that touches TFoo<Bar>
    materialises it and they must agree on one bare symbol), which
    MemberVisibleTo then read as same-unit.  VisibilityUnit carries the
    TEMPLATE's declaring unit for the check.

    Must reach the compiler, not just the harness: this test asserts the
    compile FAILS, with the access diagnostic. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Ok := CompileAndRunWithUnit('gvis',
      '''
      unit gvis;
      interface
      type
        TGuard<T> = class
        private
          procedure Hidden;
        public
          procedure Shown;
        end;
      implementation
      procedure TGuard<T>.Hidden;
      begin WriteLn('hidden') end;
      procedure TGuard<T>.Shown;
      begin WriteLn('shown') end;
      end.
      ''',
      '''
      program P;
      uses gvis;
      var G: TGuard<string>;
      begin
        G := TGuard<string>.Create();
        G.Hidden()
      end.
      ''', Output, RCode);
  AssertFalse('calling a private method on an imported generic must not compile',
              Ok);
  AssertTrue('the diagnostic names the access violation, got: ' + Output,
             Pos('''Hidden'' is not accessible', Output) >= 0);
end;

procedure TE2EGenericsTests.TestRun_GenericImport_PublicMethodStillReachable;
begin
  { The other half — the fix must not lock out legitimate public access. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TGuard<T> = class
      private
        procedure Hidden;
      public
        procedure Shown;
      end;
    procedure TGuard<T>.Hidden;
    begin WriteLn('hidden') end;
    procedure TGuard<T>.Shown;
    begin WriteLn('shown') end;
    var G: TGuard<string>;
    begin
      G := TGuard<string>.Create();
      G.Shown()
    end.
    ''', 'shown' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_StackQueueList_OrderAcrossGrow;
const
  {
    TStack<Integer> pops LIFO and TQueue<Integer> dequeues FIFO, each across a
    Grow (10 elements, initial capacity 4); Peek does not remove; TList<Integer>
    holds 20 elements across its Grow.  Replaces the QBE IR checks in
    cp.test.tstack, cp.test.tqueue and cp.test.tlist. }
  Src = '''
    program P;
    uses Generics.Collections;
    var S: TStack<Int>; Q: TQueue<Int>; L: TList<Int>; I: Int;
    begin
      S := TStack<Int>.Create();
      for I := 1 to 10 do
        S.Push(I * 10);
      Write(S.Count, ' ', S.Peek(), ' ', S.Count, ':');
      while not S.IsEmpty() do
        Write(' ', S.Pop());
      WriteLn('');
      Q := TQueue<Int>.Create();
      for I := 1 to 10 do
        Q.Enqueue(I);
      Write(Q.Count, ' ', Q.Peek(), ' ', Q.Count, ':');
      while not Q.IsEmpty() do
        Write(' ', Q.Dequeue());
      WriteLn('');
      L := TList<Int>.Create();
      for I := 0 to 19 do
        L.Add(I * I);
      WriteLn(L.Count, ' ', L[0], ' ', L[19], ' ', L[7])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '10 100 10: 100 90 80 70 60 50 40 30 20 10' + LE +
    '10 1 10: 1 2 3 4 5 6 7 8 9 10' + LE +
    '20 0 361 49' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_TSet_IncludeExcludeContains;
const
  {
    TSet<Integer> ignores duplicate Includes, Excludes a member (and a
    non-member harmlessly), and answers Contains, across a Grow and hash rebuild
    (20 elements).  Replaces the QBE IR checks in cp.test.tset. }
  Src = '''
    program P;
    uses Generics.Collections;
    var S: TSet<Int>; I, N: Int;
    begin
      S := TSet<Int>.Create();
      for I := 1 to 20 do
        S.Include(I);
      S.Include(5);
      S.Include(20);
      WriteLn(S.Count, ' ', S.Contains(7), ' ', S.Contains(21));
      S.Exclude(7);
      S.Exclude(99);
      N := 0;
      for I := 1 to 20 do
        if S.Contains(I) then
          N := N + 1;
      WriteLn(S.Count, ' ', S.Contains(7), ' ', N)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '20 True False' + LE +
    '19 False 19' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_TDictionary_AddLookupUpdateRemove;
const
  {
    TDictionary<Integer, Integer>: Add across a Grow, the default property read
    and write, ContainsKey, TryGetValue hit and miss, and Remove.  Replaces the QBE
    IR checks in cp.test.tdictionary. }
  Src = '''
    program P;
    uses Generics.Collections;
    var D: TDictionary<Int, Int>; I, V: Int;
    begin
      D := TDictionary<Int, Int>.Create();
      for I := 1 to 20 do
        D.Add(I, I * 100);
      WriteLn(D.Count, ' ', D[5], ' ', D[20]);
      D[5] := 7;
      WriteLn(D[5], ' ', D.ContainsKey(5), ' ', D.ContainsKey(21));
      if D.TryGetValue(12, V) then
        WriteLn('got ', V);
      if not D.TryGetValue(42, V) then
        WriteLn('no 42');
      D.Remove(12);
      WriteLn(D.Count, ' ', D.ContainsKey(12), ' ', D[13])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '20 500 2000' + LE +
    '7 True False' + LE +
    'got 1200' + LE +
    'no 42' + LE +
    '19 False 1300' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_TOrderedDictionary_KeepsInsertionOrder;
const
  {
    TOrderedDictionary keeps insertion order through GetKey/GetValue, an update
    through the default property keeps the key's position, and Remove/TryGetValue
    work.  Replaces the QBE IR checks in cp.test.tordereddictionary. }
  Src = '''
    program P;
    uses Generics.Collections;
    var D: TOrderedDictionary<Int, Int>; I, V: Int;
    begin
      D := TOrderedDictionary<Int, Int>.Create();
      D.Add(30, 3);
      D.Add(10, 1);
      D.Add(20, 2);
      for I := 0 to D.Count - 1 do
        Write(D.GetKey(I), '=', D.GetValue(I), ' ');
      WriteLn('');
      D[10] := 11;
      for I := 0 to D.Count - 1 do
        Write(D.GetKey(I), '=', D.GetValue(I), ' ');
      WriteLn('');
      D.Remove(30);
      if D.TryGetValue(20, V) then
        WriteLn(D.Count, ' ', V, ' ', D.ContainsKey(30))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '30=3 10=1 20=2 ' + LE +
    '30=3 10=11 20=2 ' + LE +
    '2 2 False' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_IMap_OneCallSiteBothImplementations;
const
  {
    One IMap<Integer, Integer> call site drives both TDictionary and
    TOrderedDictionary through their interface tables: Add, Remove, TryGetValue,
    ContainsKey, GetCount.  Replaces the QBE IR checks in cp.test.imap (typeinfo,
    itab, impllist, indirect dispatch). }
  Src = '''
    program P;
    uses Generics.Collections;
    procedure Fill(M: IMap<Int, Int>; const Tag: string);
    var V: Int;
    begin
      M.Add(1, 10);
      M.Add(2, 20);
      M.Add(3, 30);
      M.Remove(2);
      V := 0;
      if M.TryGetValue(3, V) then
        WriteLn(Tag, ' ', M.GetCount(), ' ', V, ' ', M.ContainsKey(2), ' ', M.ContainsKey(1));
    end;
    begin
      Fill(TDictionary<Int, Int>.Create(), 'dict');
      Fill(TOrderedDictionary<Int, Int>.Create(), 'ordered')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'dict 2 30 False True' + LE +
    'ordered 2 30 False True' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericForIn_UserEnumerator;
const
  {
    for X in L over a user generic list calls its generic enumerator's
    GetEnumerator, MoveNext and Current.  Replaces the QBE IR checks in
    cp.test.genericforin. }
  Src = '''
    program P;
    type
      TListEnumerator<T> = class
        FList:  ^T;
        FIndex: Int;
        FCount: Int;
        function MoveNext: Boolean;
        begin
          Self.FIndex := Self.FIndex + 1;
          Result := Self.FIndex < Self.FCount
        end;
        function GetCurrent: T;
        begin
          Result := (Self.FList + Self.FIndex)^
        end;
        property Current: T read GetCurrent;
      end;
      TMyList<T> = class
        FData:  ^T;
        FCount: Int;
        procedure Add(V: T);
        var Slot: ^T;
        begin
          Self.FData := ReallocMem(Self.FData, (Self.FCount + 1) * SizeOf(T));
          Slot := Pointer(Self.FData) + Self.FCount * SizeOf(T);
          Slot^ := V;
          Self.FCount := Self.FCount + 1
        end;
        function GetEnumerator: TListEnumerator<T>;
        begin
          Result := TListEnumerator<T>.Create();
          Result.FList := Self.FData;
          Result.FIndex := -1;
          Result.FCount := Self.FCount
        end;
      end;
    var
      L: TMyList<Int>;
      X: Int;
    begin
      L := TMyList<Int>.Create();
      L.Add(4);
      L.Add(8);
      L.Add(15);
      for X in L do
        Write(X, ' ');
      WriteLn('|')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '4 8 15 |' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_TwoInstances_SelfCallReachesOwnInstance;
const
  {
    Two instances of one generic class side by side: a method of each instance
    that calls another method through Self must reach ITS OWN instance's body
    (TBox<Integer>.Init -> TBox<Integer>.SetValue, TBox<string>.Init ->
    TBox<string>.SetValue), each storing into its own field type. }
  Src = '''
    program Prg;
    type
      TBox<T> = class
        FValue: T;
        procedure SetValue(V: T);
        begin
          Self.FValue := V
        end;
        procedure Init(V: T);
        begin
          Self.SetValue(V)
        end;
        function GetValue: T;
        begin
          Result := Self.FValue
        end;
      end;
    var
      A: TBox<Int>;
      B: TBox<string>;
    begin
      A := TBox<Int>.Create();
      B := TBox<string>.Create();
      A.Init(42);
      B.Init('forty-two');
      WriteLn(A.GetValue(), ' ', B.GetValue())
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '42 forty-two' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_TDictionary_DynArrayValue;
const
  { GH #220: a dyn-array VALUE type.  x86-64 first failed to link (the
    IMap<string, array of Byte> typeinfo was never emitted, fixed by
    fbd36994); arm64 then could not store a dyn array into TryGetValue's
    out param or the entry fields. }
  Src = '''
    program P;
    uses Generics.Collections;
    type
      TBytes = array of Byte;
    var
      D: TDictionary<string, TBytes>;
      A, V: TBytes;
    begin
      D := TDictionary<string, TBytes>.Create();
      SetLength(A, 2);
      A[1] := 9;
      D.Add('a', A);
      SetLength(A, 3);
      D['b'] := A;
      WriteLn(D['a'][1], ' ', Length(D['b']));
      if D.TryGetValue('a', V) then
        WriteLn('got ', Length(V), ' ', V[1]);
      D.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '9 3' + LE + 'got 2 9' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_ArrayOfTypeParamFields;
const
  Src = '''
    program P;
    type
      TBox<T> = class
        FItems: array of T;
        FFix: array[0..1] of T;
        FNest: array of array of T;
        procedure Add(const V: T);
      end;
      TRB<T> = record
        D: array of T;
      end;
    procedure TBox<T>.Add(const V: T);
    begin
      SetLength(FItems, Length(FItems) + 1);
      FItems[High(FItems)] := V;
      FFix[1] := V;
      SetLength(FNest, 1);
      FNest[0] := FItems
    end;
    var
      B: TBox<string>;
      R: TRB<Int>;
    begin
      B := TBox<string>.Create();
      B.Add('x');
      B.Add('y');
      WriteLn(Length(B.FItems), B.FItems[1], B.FFix[1], Length(B.FNest[0]));
      SetLength(R.D, 3);
      R.D[2] := 7;
      WriteLn(R.D[2])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '2yy2' + LE + '7' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericTypeOverloads;
const
  UnitSrc = '''
    unit gover;
    interface
    type
      TBase<T> = class
        FV: T;
        constructor Create(); overload;
        constructor Create(const A: T); overload;
        function Describe(): string; overload; virtual;
        function Describe(const P: string): string; overload; virtual;
      end;
      TKid<T> = class(TBase<T>)
        function Describe(const P: string): string; overload; override;
      end;
      TPair<T> = record
        A: T;
        function Get(): T; overload;
        function Get(D: Int): Int; overload;
      end;
      TBox<T> = class
        procedure Put(A: T); overload;
        procedure Put(A: Int); overload;
      end;
    implementation
    constructor TBase<T>.Create(); begin end;
    constructor TBase<T>.Create(const A: T); begin FV := A end;
    function TBase<T>.Describe(): string; begin Result := 'base0' end;
    function TBase<T>.Describe(const P: string): string; begin Result := 'base1 ' + P end;
    function TKid<T>.Describe(const P: string): string; begin Result := 'kid ' + P end;
    function TPair<T>.Get(): T; begin Result := A end;
    function TPair<T>.Get(D: Int): Int; begin Result := D * 2 end;
    procedure TBox<T>.Put(A: T); begin WriteLn('T') end;
    procedure TBox<T>.Put(A: Int); begin WriteLn('Int') end;
    end.
    ''';
  Src = '''
    program UseGOver;
    uses gover;
    var B: TBase<string>; K: TBase<Int>; P: TPair<string>;
      BS: TBox<string>; BI: TBox<Int>;
    begin
      B := TBase<string>.Create('hi');
      WriteLn(B.FV, ' ', B.Describe(), ' ', B.Describe('x'));
      K := TKid<Int>.Create(7);
      WriteLn(K.FV, ' ', K.Describe(), ' ', K.Describe('y'));
      K := TKid<Int>.Create();
      WriteLn(K.FV);
      P.A := 'pa';
      WriteLn(P.Get(), ' ', P.Get(21));
      BS := TBox<string>.Create();
      BS.Put('a');
      BS.Put(1);
      BI := TBox<Int>.Create();
      WriteLn(BI <> nil)
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile + run', CompileAndRunWithUnit('gover', UnitSrc, Src,
    Output, ExitCode));
  AssertEquals('exit code', 0, ExitCode);
  AssertEquals('stdout', 'hi base0 base1 x' + #10 + '7 base0 kid y' + #10 +
    '0' + #10 + 'pa 42' + #10 + 'T' + #10 + 'Int' + #10 + 'True' + #10,
    Output);
end;

procedure TE2EGenericsTests.TestRun_Dictionary_NumericAndStaticArrayTypeArgs;
const
  Src = '''
    program P;
    uses Generics.Collections;
    type
      Tar = array[0..3] of Int;
      TNeg = array[-2..1] of string;
    var
      D1: TDictionary<Byte, Tar>;
      D2: TDictionary<Byte, Int>;
      D3: TDictionary<Int, TNeg>;
      A: Tar;
      N: TNeg;
      X: Byte;
    begin
      D1 := TDictionary<Byte, Tar>.Create();
      for X := 0 to 4 do
      begin
        A[3] := X * 10;
        D1.Add(X, A)
      end;
      for X := 0 to 4 do
      begin
        A := D1[X];
        Write(A[3], ' ')
      end;
      WriteLn();
      D2 := TDictionary<Byte, Int>.Create();
      for X := 0 to 4 do
        D2.Add(X, 32 * X);
      WriteLn(D2[4]);
      D3 := TDictionary<Int, TNeg>.Create();
      N[-2] := 'lo';
      N[1] := 'hi';
      D3.Add(-7, N);
      WriteLn(D3[-7][-2], ' ', D3[-7][1])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '0 10 20 30 40 ' + LE + '128' + LE + 'lo hi' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericFunc_CalledTwice;
const
  Src = '''
    program P;
    function Twice<T>(a: T): T;
    begin
      Result := a + a
    end;
    var I: Int; S: string;
    begin
      I := Twice<Int>(4);
      I := Twice<Int>(I);
      S := Twice<string>('ab');
      WriteLn(I, ' ', Twice<Int>(1), ' ', S, ' ', Twice<string>(S))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '16 2 abab abababab' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericProcedure_CalledAsStatement;
const
  Src = '''
    program P;
    type
      TPair<K, V> = record Key: K; Val: V; end;
    procedure GenericProc<T>(a, b: T);
    begin
      WriteLn(a, ' ', b)
    end;
    procedure Swap<T>(var a, b: T);
    var t: T;
    begin
      t := a; a := b; b := t
    end;
    function Twice<T>(a: T): T;
    begin
      Result := a + a
    end;
    procedure Show<K, V>(const P: TPair<K, V>);
    begin
      WriteLn(P.Key, '=', P.Val)
    end;
    var X, Y: Int; S1, S2: string; Pr: TPair<string, Int>;
    begin
      GenericProc<Int>(10, 11);
      GenericProc<string>('x', 'y');
      X := 1; Y := 2;
      Swap<Int>(X, Y);
      S1 := 'a'; S2 := 'b';
      Swap<string>(S1, S2);
      WriteLn(X, Y, S1, S2);
      Twice<Int>(4);
      WriteLn(Twice<Int>(4));
      Pr.Key := 'k'; Pr.Val := 9;
      Show<string, Int>(Pr);
      if X > 1 then GenericProc<Int>(7, 8)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '10 11' + LE + 'x y' + LE + '21ba' + LE + '8' + LE +
    'k=9' + LE + '7 8' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericClassStaticMethod_CalledAsStatement;
const
  Src = '''
    program P;
    type
      TW<T> = class
      public
        constructor Create();
        static procedure Go(A: T);
        static function Twice(A: T): T;
      end;
      TPair<K, V> = class
      public
        static procedure Show(AKey: K; AVal: V);
      end;
      TCaller<T> = class
      public
        procedure Call(A: T);
      end;
    constructor TW<T>.Create();
    begin
      WriteLn('created')
    end;
    procedure TCaller<T>.Call(A: T);
    begin
      TW<T>.Go(A)
    end;
    static procedure TW<T>.Go(A: T);
    begin
      WriteLn('go ', A)
    end;
    static function TW<T>.Twice(A: T): T;
    begin
      WriteLn('twice');
      Result := A + A
    end;
    static procedure TPair<K, V>.Show(AKey: K; AVal: V);
    begin
      WriteLn(AKey, '=', AVal)
    end;
    var X: Int;
    begin
      TW<Int>.Go(1);
      TW<string>.Go('s');
      TW<Int>.Twice(2);
      X := TW<Int>.Twice(3);
      WriteLn(X);
      TPair<string, Int>.Show('k', 9);
      if X > 1 then TW<Int>.Go(7);
      TCaller<Int>.Create().Call(8);
      TCaller<string>.Create().Call('c');
      TW<Int>.Create()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'go 1' + LE + 'go s' + LE + 'twice' + LE + 'twice' + LE +
    '6' + LE + 'k=9' + LE + 'go 7' + LE + 'go 8' + LE + 'go c' + LE +
    'created' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericOverrideOfAbstractMethod;
const
  Src = '''
    program P;
    type
      TBase = class
      public
        procedure Wait; virtual; abstract;
        function Name(): string; virtual; abstract;
      end;
      TWork<T> = class(TBase)
      public
        Value: T;
        procedure Wait; override;
        function Name(): string; override;
      end;
    procedure TWork<T>.Wait;
    begin
      WriteLn('waited ', Value)
    end;
    function TWork<T>.Name(): string;
    begin
      Result := 'work'
    end;
    var
      B: TBase;
      W: TWork<string>;
    begin
      B := TWork<Int>.Create();
      B.Wait();
      W := TWork<string>.Create();
      W.Value := 's';
      B := W;
      B.Wait();
      WriteLn(B.Name());
      TBase(TWork<Int>.Create()).Wait()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'waited 0' + LE + 'waited s' + LE + 'work' + LE +
    'waited 0' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericFunc_BodyUsesTypeParam;
const
  Src = '''
    program P;
    uses Generics.Collections;
    type
      TBox<T> = class
        Items: TList<T>;
        constructor Create(A: TList<T>);
      end;
    constructor TBox<T>.Create(A: TList<T>);
    begin
      Items := A
    end;
    function Wrap<T>(A: TList<T>): TBox<T>;
    begin
      Result := TBox<T>.Create(A)
    end;
    function Single<T>(V: T): TList<T>;
    begin
      Result := TList<T>.Create();
      Result.Add(V)
    end;
    function Size<T>(): Int;
    begin
      Result := SizeOf(T)
    end;
    var L: TList<Int>;
    begin
      L := TList<Int>.Create();
      L.Add(5); L.Add(6);
      WriteLn(Wrap<Int>(L).Items.Count);
      WriteLn(Single<string>('s')[0]);
      WriteLn(Size<Int64>(), ' ', Size<Byte>())
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '2' + LE + 's' + LE + '8 1' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_TypeParamCast_EveryIntegerKind;
const
  Src = '''
    program P;
    type
      TColour = (cRed, cGreen, cBlue);
      TConv<T> = class
        function Conv(X: Int64): T;
      end;
    function TConv<T>.Conv(X: Int64): T;
    begin
      Result := T(X)
    end;
    function Conv<T>(X: Int64): T;
    begin
      Result := T(X)
    end;
    begin
      WriteLn(TConv<Byte>.Create().Conv(300), ' ',
              TConv<Int8>.Create().Conv(200), ' ',
              TConv<Int16>.Create().Conv(40000), ' ',
              TConv<UInt16>.Create().Conv(70000));
      WriteLn(TConv<Int32>.Create().Conv(4294967297), ' ',
              TConv<UInt32>.Create().Conv(-1), ' ',
              TConv<Int64>.Create().Conv(-5), ' ',
              TConv<UInt64>.Create().Conv(4294967297), ' ',
              Ord(TConv<TColour>.Create().Conv(2)));
      WriteLn(Conv<Byte>(300), ' ', Conv<Int8>(200), ' ',
              Conv<Int16>(40000), ' ', Conv<UInt16>(70000));
      WriteLn(Conv<Int32>(4294967297), ' ', Conv<UInt32>(-1), ' ',
              Conv<Int64>(-5), ' ', Conv<UInt64>(4294967297), ' ',
              Ord(Conv<TColour>(2)))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '44 -56 -25536 4464' + LE + '1 4294967295 -5 4294967297 2' + LE +
    '44 -56 -25536 4464' + LE + '1 4294967295 -5 4294967297 2' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_WeakFieldOfGenericClass;
const
  Src = '''
    program P;
    type
      TR = class
        destructor Destroy; override;
      end;
      TG<T> = class
      public
        [Weak] W: TObject;
        V: T;
      end;
    destructor TR.Destroy; begin WriteLn('R destroyed'); inherited Destroy(); end;
    var
      G: TG<Int>;
      R: TObject;
    begin
      G := TG<Int>.Create();
      R := TR.Create();
      G.W := R;
      R := nil;
      WriteLn('assigned ', G.W <> nil);
      G.Free();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'R destroyed' + LineEnding + 'assigned False' + LineEnding, 0);
end;

procedure TE2EGenericsTests.TestRun_WeakFieldOfGenericClass_InUnit;
const
  UnitSrc = '''
    unit gweak;
    interface
    type
      TG<T> = class
      public
        [Weak] W: TObject;
        V: T;
      end;
    implementation
    end.
    ''';
  Src = '''
    program P;
    uses gweak;
    type
      TR = class
        destructor Destroy; override;
      end;
    destructor TR.Destroy; begin WriteLn('R destroyed'); inherited Destroy(); end;
    var
      G: TG<Int>;
      R: TObject;
    begin
      G := TG<Int>.Create();
      R := TR.Create();
      G.W := R;
      R := nil;
      WriteLn('assigned ', G.W <> nil);
      G.Free();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile + run: ' + Output,
    CompileAndRunWithUnit('gweak', UnitSrc, Src, Output, ExitCode));
  AssertEquals('exit code', 0, ExitCode);
  AssertEquals('stdout', 'R destroyed' + LineEnding + 'assigned False' + LineEnding,
    Output);
end;

const
  SrcGRecFieldsUnit = '''
    unit grweak;
    interface
    type
      TGR<T> = record
        [Weak] W: T;
        [Unretained] U: T;
        V: Int;
      end;
    implementation
    end.
    ''';
  SrcGRecFieldsProg = '''
    program P;
    uses grweak;
    type
      TR = class
        destructor Destroy; override;
      end;
      PI32 = ^Int32;
    destructor TR.Destroy; begin WriteLn('R destroyed'); inherited Destroy(); end;
    function RC(P: Pointer): Int32;
    begin
      Result := PI32(P - 16)^
    end;
    procedure Run();
    var
      G: TGR<TR>;
      R: TR;
    begin
      R := TR.Create();
      G.W := R;
      G.U := R;
      WriteLn('rc ', RC(Pointer(R)));
      R := nil;
      WriteLn('assigned ', G.W <> nil);
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''';

procedure TE2EGenericsTests.TestRun_NonOwningFieldsOfGenericRecord;
const
  Src = '''
    program P;
    type
      TGR<T> = record
        [Weak] W: T;
        [Unretained] U: T;
        V: Int;
      end;
      TR = class
        destructor Destroy; override;
      end;
      PI32 = ^Int32;
    destructor TR.Destroy; begin WriteLn('R destroyed'); inherited Destroy(); end;
    function RC(P: Pointer): Int32;
    begin
      Result := PI32(P - 16)^
    end;
    procedure Run();
    var
      G: TGR<TR>;
      R: TR;
    begin
      R := TR.Create();
      G.W := R;
      G.U := R;
      WriteLn('rc ', RC(Pointer(R)));
      R := nil;
      WriteLn('assigned ', G.W <> nil);
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'rc 1' + LineEnding + 'R destroyed' + LineEnding +
    'assigned False' + LineEnding + 'done' + LineEnding, 0);
end;

procedure TE2EGenericsTests.TestRun_NonOwningFieldsOfGenericRecord_InUnit;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile + run: ' + Output,
    CompileAndRunWithUnit('grweak', SrcGRecFieldsUnit, SrcGRecFieldsProg,
      Output, ExitCode));
  AssertEquals('exit code', 0, ExitCode);
  AssertEquals('stdout', 'rc 1' + LineEnding + 'R destroyed' + LineEnding +
    'assigned False' + LineEnding + 'done' + LineEnding, Output);
end;

procedure TE2EGenericsTests.TestRun_GenericInstanceAlias_InUnit;
const
  UnitSrc = '''
    unit galias;
    interface
    uses Generics.Collections;
    type
      TContour = record X: Int; end;
      TContours = TList<TContour>;
    function Make(): TContours;
    implementation
    function Make(): TContours;
    var
      C: TContour;
    begin
      Result := TContours.Create();
      C.X := 7;
      Result.Add(C);
    end;
    end.
    ''';
  Src = '''
    program P;
    uses galias;
    var
      L: TContours;
    begin
      L := Make();
      WriteLn(L.Count, ' ', L[0].X, ' ', L.Get(0).X);
      L.Free();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile + run: ' + Output,
    CompileAndRunWithUnit('galias', UnitSrc, Src, Output, ExitCode));
  AssertEquals('exit code', 0, ExitCode);
  AssertEquals('stdout', '1 7 7' + LineEnding, Output);
end;
procedure TE2EGenericsTests.TestRun_DictionaryOfDictionaries;
const
  Src = '''
    program P;
    uses Generics.Collections;
    type
      TInner = TDictionary<string, string>;
    var
      Outer: TDictionary<string, TInner>;
      Direct: TDictionary<Int, TDictionary<string, Int>>;
      L: TList<TDictionary<string, Int>>;
      D: TDictionary<string, Int>;
      I: TInner;
    begin
      Outer := TDictionary<string, TInner>.Create();
      I := TInner.Create();
      I.Add('k', 'v');
      Outer.Add('a', I);
      WriteLn(Outer['a']['k'], ' ', Outer.Count);
      Direct := TDictionary<Int, TDictionary<string, Int>>.Create();
      D := TDictionary<string, Int>.Create();
      D.Add('x', 7);
      Direct.Add(3, D);
      L := TList<TDictionary<string, Int>>.Create();
      L.Add(D);
      WriteLn(Direct[3]['x'] + L[0]['x'], ' ', L.Count);
      Outer.Free();
      Direct.Free();
      L.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'v 1' + LE + '14 1' + LE, 0);
end;

procedure TE2EGenericsTests.TestCompile_CachedGenericRoutine_KeepsConstraint;
const
  USrc = '''
    unit cshape4;
    interface
    type
      IShape = interface
        function Area: Int;
      end;
    function AreaOf<T: IShape>(const S: T): Int;
    implementation
    function AreaOf<T: IShape>(const S: T): Int;
    begin
      Result := S.Area()
    end;
    end.
    ''';
  PSrcPlain = '''
    program cuse4;
    uses cshape4;
    begin
      WriteLn(1)
    end.
    ''';
  PSrcBad = '''
    program cuse4;
    uses cshape4;
    type
      TPlain = class
      end;
    var
      P: TPlain;
    begin
      P := TPlain.Create();
      WriteLn(AreaOf(P))
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { the first build caches the unit; the second reads its interface back }
  AssertTrue('unit compiles and caches: ' + Output,
    CompileAndRunWithUnitNative('cshape4', USrc, PSrcPlain, Output, RCode));
  AssertFalse('violated: rejected',
    CompileAndRunInScratch(PSrcBad, Output, RCode));
  AssertTrue('violated: the constraint is reported: ' + Output,
    Pos('''TPlain'' does not implement ''IShape''', Output) >= 0);
end;

procedure TE2EGenericsTests.TestCompile_UnitGenericRoutine_ImplInheritsConstraint;
const
  USrc = '''
    unit cshape2;
    interface
    type
      IShape = interface
        function Area: Int;
      end;
      TSquare = class(TObject, IShape)
        function Area: Int;
      end;
    function AreaOf<T: IShape>(const S: T): Int;
    implementation
    function TSquare.Area: Int;
    begin
      Result := 4
    end;
    function AreaOf<T>(const S: T): Int;
    begin
      Result := S.Area()
    end;
    end.
    ''';
  USrcDiffers = '''
    unit cshape3;
    interface
    type
      IShape = interface
        function Area: Int;
      end;
    function AreaOf<T: IShape>(const S: T): Int;
    implementation
    function AreaOf<T: class>(const S: T): Int;
    begin
      Result := 0
    end;
    end.
    ''';
  PSrcOk = '''
    program cuse2;
    uses cshape2;
    var
      Q: TSquare;
    begin
      Q := TSquare.Create();
      WriteLn(AreaOf<TSquare>(Q))
    end.
    ''';
  PSrcBad = '''
    program cuse2;
    uses cshape2;
    type
      TPlain = class
      end;
    var
      P: TPlain;
    begin
      P := TPlain.Create();
      WriteLn(AreaOf(P))
    end.
    ''';
  PSrcDiffers = '''
    program cuse3;
    uses cshape3;
    begin
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('satisfied: compile+run: ' + Output,
    CompileAndRunWithUnitNative('cshape2', USrc, PSrcOk, Output, RCode));
  AssertEquals('satisfied: output', '4' + LE, Output);
  AssertFalse('violated: rejected',
    CompileAndRunWithUnitNative('cshape2', USrc, PSrcBad, Output, RCode));
  AssertTrue('violated: the constraint is reported: ' + Output,
    Pos('''TPlain'' does not implement ''IShape''', Output) >= 0);
  AssertFalse('differing constraint: rejected',
    CompileAndRunWithUnitNative('cshape3', USrcDiffers, PSrcDiffers, Output, RCode));
  AssertTrue('differing constraint: reported: ' + Output,
    Pos('differs from its declaration', Output) >= 0);
end;

procedure TE2EGenericsTests.TestCompile_ConstraintError_UnitTemplate_NamesUseSite;
const
  USrc = '''
    unit cshapes;
    interface
    type
      IShape = interface
        function Area: Int;
      end;
      THolder<T: IShape> = class
        FItem: T;
      end;
    function AreaOf<T: IShape>(const S: T): Int;
    implementation
    function AreaOf<T>(const S: T): Int;
    begin
      Result := S.Area()
    end;
    end.
    ''';
  PSrcCall = '''
    program cuse;
    uses cshapes;
    type
      TPlain = class
      end;
    var
      P: TPlain;
    begin
      P := TPlain.Create();
      WriteLn(AreaOf<TPlain>(P))
    end.
    ''';
  PSrcVar = '''
    program cuse;
    uses cshapes;
    type
      TPlain = class
      end;
    var
      H: THolder<TPlain>;
    begin
      H := nil
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertFalse('call rejected',
    CompileAndRunWithUnitNative('cshapes', USrc, PSrcCall, Output, RCode));
  AssertTrue('call: constraint named: ' + Output,
    Pos('does not implement ''IShape''', Output) >= 0);
  AssertTrue('call: at the program line, in the program: ' + Output,
    Pos('at line 10 col ', Output) >= 0);
  AssertTrue('call: no template-unit location: ' + Output,
    Pos('in cshapes', Output) < 0);
  AssertFalse('var rejected',
    CompileAndRunWithUnitNative('cshapes', USrc, PSrcVar, Output, RCode));
  AssertTrue('var: at the declaration line: ' + Output,
    Pos('at line 7 col ', Output) >= 0);
  AssertTrue('var: no template-unit location: ' + Output,
    Pos('in cshapes', Output) < 0);
end;

procedure TE2EGenericsTests.TestRun_GenericTypeMemberConstants;
const
  USrc = '''
    unit gconsts;
    interface
    type
      TBuf<T> = class
      public
        const Capacity = 8;
        const Tag = 'buf';
        const Doubled = Capacity * 2;
        const Sz = SizeOf(T);
        const Big = 18446744073709551615;
        const Label = Tag + '!';
        function Room: Int;
      end;
    implementation
    function TBuf<T>.Room: Int;
    begin
      Result := Capacity - 1 + Doubled
    end;
    end.
    ''';
  PSrc = '''
    program P;
    uses gconsts;
    type
      TCfg<T> = class
      public
        const Limit = 20;
        const Big = UInt64(-1);
        function Twice: Int;
      end;
      TPair<T> = record
        A, B: T;
        const Width = 2;
        function Size: Int;
      end;
    function TCfg<T>.Twice: Int; begin Result := Limit * 2 end;
    function TPair<T>.Size: Int; begin Result := Width * 10 end;
    var
      C: TCfg<Int>;
      R: TPair<string>;
      B: TBuf<Int>;
      U: UInt64;
    begin
      C := TCfg<Int>.Create();
      WriteLn(TCfg<Int>.Limit, ' ', TCfg<string>.Limit, ' ', C.Twice());
      U := TCfg<Int>.Big;
      WriteLn(U);
      WriteLn(TPair<Int>.Width, ' ', R.Size());
      B := TBuf<Int>.Create();
      WriteLn(TBuf<Int>.Capacity, ' ', TBuf<string>.Tag, ' ', B.Room());
      U := TBuf<Int>.Big;
      WriteLn(TBuf<Byte>.Sz, ' ', TBuf<Int>.Sz, ' ', TBuf<Int>.Doubled, ' ',
        U, ' ', TBuf<Int>.Label);
      C.Free();
      B.Free()
    end.
    ''';
var
  Output: string;
  RCode: Int;
  Ok: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { the call fills Output, so it runs before the message is built }
  Ok := CompileAndRunWithUnitNative('gconsts', USrc, PSrc, Output, RCode);
  AssertTrue('compile+run: ' + Output, Ok);
  Ok := CompileAndRunInScratch(PSrc, Output, RCode);
  AssertTrue('cached compile+run: ' + Output, Ok);
  AssertEquals('exit code', 0, RCode);
  AssertEquals('output',
    '20 20 40' + LE + '18446744073709551615' + LE + '2 20' + LE +
    '8 buf 23' + LE + '1 8 16 18446744073709551615 buf!' + LE, Output);
end;

procedure TE2EGenericsTests.TestRun_GenericStaticVar_SharedAcrossUnits;
const
  UGen = '''
    unit gsvgen;
    interface
    type
      TCnt<T> = class
      public
        static var Count: Int;
        static var Trail: string;
        static var First, Last: string;
        static procedure Bump(const ATag: string);
      end;
      TTally<T> = record
        static var Total: Int;
      end;
    implementation
    procedure TCnt<T>.Bump(const ATag: string);
    begin
      Count := Count + 1;
      Trail := Trail + ATag;
      if First = '' then
        First := ATag;
      Last := ATag
    end;
    end.
    ''';
  UA = '''
    unit gsva;
    interface
    procedure BumpA;
    function CountA: Int;
    implementation
    uses gsvgen;
    procedure BumpA;
    begin
      TCnt<Int>.Bump('a');
      TTally<Int>.Total := TTally<Int>.Total + 10
    end;
    function CountA: Int;
    begin
      Result := TCnt<Int>.Count
    end;
    finalization
      { gsva initialises before gsvb, so it is finalised AFTER gsvb, which
        also instantiates TCnt<Int>: the shared string must still be alive
        here (a per-unit release would already have freed it) }
      WriteLn('fini a: ', TCnt<Int>.Trail)
    end.
    ''';
  UB = '''
    unit gsvb;
    interface
    procedure BumpB;
    function CountB: Int;
    implementation
    uses gsvgen;
    procedure BumpB;
    begin
      TCnt<Int>.Bump('b');
      TCnt<string>.Bump('s')
    end;
    function CountB: Int;
    begin
      Result := TCnt<Int>.Count
    end;
    end.
    ''';
  PSrc = '''
    program P;
    uses gsvgen, gsva, gsvb;
    begin
      BumpA();
      BumpA();
      BumpB();
      TCnt<Int>.Bump('p');
      WriteLn(CountA(), ' ', CountB(), ' ', TCnt<Int>.Count, ' ',
        TCnt<string>.Count, ' ', TTally<Int>.Total);
      WriteLn(TCnt<Int>.Trail, ' ', TCnt<string>.Trail, ' ',
        TCnt<Int>.First, TCnt<Int>.Last)
    end.
    ''';
var
  Output: string;
  RCode: Int;
  Ok: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  WriteScratchUnit(UGen);
  WriteScratchUnit(UA);
  WriteScratchUnit(UB);
  Ok := CompileAndRunInScratch(PSrc, Output, RCode);
  AssertTrue('compile+run: ' + Output, Ok);
  AssertEquals('exit code', 0, RCode);
  AssertEquals('one slot per instance',
    '4 4 4 1 20' + LE + 'aabp s ap' + LE + 'fini a: aabp' + LE, Output);
  Ok := CompileAndRunInScratchDebug(PSrc, Output, RCode);
  AssertTrue('--debug compile+run: ' + Output, Ok);
  AssertEquals('--debug exit code (output: ' + Output + ')', 0, RCode);
  AssertTrue('--debug no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2EGenericsTests.TestRun_GenericStaticVar_ManagedKinds_NoLeak;
begin
  AssertLeakFreeOnAll('''
    program P;
    type
      IShape = interface
        function Area: Int;
      end;
      TSq = class(TObject, IShape)
        function Area: Int;
      end;
      TObj = class
        N: Int;
      end;
      TRec = record
        S: string;
        N: Int;
      end;
      THold<T> = class
      public
        static var S: string;
        static var O: TObj;
        static var I: IShape;
        static var D: array of string;
        static var R: TRec;
        static var P: reference to function: Int;
        static var V: T;
        procedure Fill;
      end;
    function TSq.Area: Int; begin Result := 9 end;
    procedure THold<T>.Fill;
    var
      K: Int;
    begin
      S := 'str' + IntToStr(7);
      O := TObj.Create();
      O.N := 5;
      I := TSq.Create();
      SetLength(D, 2);
      D[0] := 'd' + IntToStr(0);
      D[1] := 'd' + IntToStr(1);
      R.S := 'rec' + IntToStr(3);
      R.N := 3;
      K := 11;
      P := function: Int begin Result := K end;
    end;
    var
      H: THold<string>;
    begin
      H := THold<string>.Create();
      H.Fill();
      THold<string>.V := 'v' + IntToStr(1);
      WriteLn(THold<string>.S, ' ', THold<string>.O.N, ' ',
        THold<string>.I.Area(), ' ', THold<string>.D[1], ' ',
        THold<string>.R.S, ' ', THold<string>.P(), ' ', THold<string>.V);
      H.Free()
    end.
    ''', 'str7 5 9 d1 rec3 11 v1');
end;

procedure TE2EGenericsTests.TestRun_GenericStaticVar_ThroughDescendant_NoLeak;
const
  UGen = '''
    unit gsdgen;
    interface
    type
      TCnt<T> = class
      public
        static var Trail: string;
      end;
    implementation
    end.
    ''';
  USub = '''
    unit gsdsub;
    interface
    uses gsdgen;
    type
      TSub = class(TCnt<Int>)
      public
        procedure Mark(const ATag: string);
      end;
    implementation
    procedure TSub.Mark(const ATag: string);
    begin
      Trail := Trail + ATag
    end;
    end.
    ''';
  PSrc = '''
    program P;
    uses gsdgen, gsdsub;
    type
      TP = class(TSub)
      public
        procedure Note;
      end;
    procedure TP.Note;
    begin
      Trail := Trail + 'x' + IntToStr(7)
    end;
    var
      O: TP;
    begin
      O := TP.Create();
      O.Mark('m');
      O.Note();
      WriteLn(TCnt<Int>.Trail);
      O.Free()
    end.
    ''';
var
  Output: string;
  RCode: Int;
  Ok: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  WriteScratchUnit(UGen);
  WriteScratchUnit(USub);
  Ok := CompileAndRunInScratchDebug(PSrc, Output, RCode);
  AssertTrue('--debug compile+run: ' + Output, Ok);
  AssertEquals('--debug exit code (output: ' + Output + ')', 0, RCode);
  AssertEquals('one shared slot', 'mx7' + LE, Output);
end;

procedure TE2EGenericsTests.TestRun_GenericStaticVar_BareNamesDoNotLeak;
begin
  AssertRunsOnAll('''
    program P;
    const
      Count = 7;
    type
      TOther<U> = class
      public
        static function Peek: Int;
      end;
      TCnt<T> = class
      public
        static var Count: Int;
        static function Bump: Int;
      end;
    function TOther<U>.Peek: Int;
    begin
      Result := Count
    end;
    function TCnt<T>.Bump: Int;
    begin
      Count := Count + 100;
      Result := TOther<string>.Peek()
    end;
    begin
      WriteLn(TCnt<Int>.Bump(), ' ', TCnt<Int>.Count)
    end.
    ''', '7 100' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_GenericFunc_BareNamesFromTemplateContext;
const
  Src = '''
    program P;
    type
      TFoo = class
      public
        static procedure Log(const S: string);
        static procedure Go();
      end;
      TBar = class
      public
        procedure Log(const S: string);
        procedure Run();
      end;
    var
      N: Int;
    procedure Log(const S: string); begin WriteLn('global ', S) end;
    procedure Apply<T>(X: T); begin Log('direct'); WriteLn(N) end;
    static procedure TFoo.Log(const S: string); begin WriteLn('TFoo ', S) end;
    static procedure TFoo.Go();
    var N: Int;
    begin
      N := 99;
      Apply<Int>(1)
    end;
    procedure TBar.Log(const S: string); begin WriteLn('TBar ', S) end;
    procedure TBar.Run(); begin Apply<string>('x') end;
    procedure Caller();
    var N: Int;
    begin
      N := 98;
      Apply<Boolean>(True)
    end;
    var B: TBar;
    begin
      N := 5;
      TFoo.Go();
      B := TBar.Create();
      B.Run();
      Caller()
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    'global direct' + LE + '5' + LE + 'global direct' + LE + '5' + LE +
    'global direct' + LE + '5' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_ForwardGenericRoutine;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('native toolchain missing');
    Exit;
  end;
  { the default value is the declaration's alone }
  AssertRunsOnAll('''
    program P;
    function Pick<T>(const A: T; ACount: Int = 4): T; forward;
    procedure Show<T>(const A: T); forward;
    function Use(): Int;
    begin
      Show<string>('used');
      Result := Pick<Int>(3)
    end;
    procedure Show<T>(const A: T);
    begin WriteLn(A) end;
    function Pick<T>(const A: T; ACount: Int): T;
    begin
      WriteLn(ACount);
      Result := A
    end;
    begin
      WriteLn(Use());
      WriteLn(Pick<string>('abc', 5))
    end.
    ''', 'used' + LE + '4' + LE + '3' + LE + '5' + LE + 'abc' + LE, 0);
end;

procedure TE2EGenericsTests.TestRun_ForwardGenericRoutine_InUnit;
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('native toolchain missing');
    Exit;
  end;
  AssertTrue('compiles', CompileAndRunWithUnit('ufwdgen', '''
    unit ufwdgen;
    interface
    function Twice<T>(const A: T): T;
    procedure Z();
    implementation
    function Twice<T>(const A: T): T; forward;
    function Pick<T>(const A: T): T; forward;
    procedure Z();
    begin WriteLn(Pick<Int>(5)) end;
    function Twice<T>(const A: T): T;
    begin Result := A + A end;
    function Pick<T>(const A: T): T;
    begin Result := A end;
    end.
    ''', '''
    program P;
    uses ufwdgen;
    begin
      Z();
      WriteLn(Twice<Int>(4))
    end.
    ''', Output, RCode));
  AssertEquals('5' + LE + '8' + LE, Output);
end;

initialization
  RegisterTest(TE2EGenericsTests);

end.
