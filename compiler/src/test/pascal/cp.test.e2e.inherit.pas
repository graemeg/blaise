{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.inherit;

{ End-to-end tests for class inheritance — compile + run on BOTH backends.
  Grew out of the test-hardening sweep: cp.test.inherit.pas asserted only on
  generated QBE IR substrings and never fed the IR to QBE/native, so virtual
  dispatch, inherited calls, multi-level field layout, and destructor chaining
  were never proven to actually run.  Each test here runs the program on the
  QBE backend AND the native x86-64 backend and asserts on stdout. }

interface

uses
  SysUtils, blaise.testing, cp.test.e2e.base;

type
  TE2EInheritTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_VTable_OverrideInheritStaticAbstract;
    procedure TestRun_Inheritance_FieldsInheritedInheritsFromNil;
    procedure TestRun_Overloads_PickTheRightBody;
    { a procedure and a function in one overload set, declared procedure
      first, standalone, nested and as methods: each call runs the routine
      its arguments fit (BUG-20261128-mixed-overload-proc-func) }
    procedure TestRun_MixedProcFuncOverloads_ProcFirst;
    procedure TestRun_TypeTests_IsAsClassType;
    procedure TestRun_ThreeLevelVirtualOverride;
    procedure TestRun_InheritedInOverride;
    procedure TestRun_CtorChainInherited;
    procedure TestRun_PolymorphicArrayDispatch;
    procedure TestRun_IsAsOperators;
    procedure TestRun_VirtualDispatchInCtor;
    procedure TestRun_FourLevelFieldInherit;
    procedure TestRun_DoubleDispatchInherited;
    procedure TestRun_VirtualDestructorChain;
    { A property whose getter/setter is virtual must dispatch through the
      vtable, exactly like a direct accessor call does. }
    procedure TestRun_VirtualPropertyGetter_Dispatches;
    procedure TestRun_VirtualPropertySetter_Dispatches;
    { a call through the derived class to an overload it overrides runs the
      override: it was rejected as ambiguous between the two }
    procedure TestRun_OverriddenOverload_CalledOnDerived;
    { `inherited` runs the parent's overload the arguments fit, not the one
      declared first: constructor, statement and value }
    procedure TestRun_InheritedCall_PicksOverload;
    { A derived `overload` method must MERGE with the inherited overload set,
      not shadow it — both the base and derived variants stay callable. }
    procedure TestRun_OverloadMergeAcrossInheritance;
    { `inherited D(N);` (statement form) in a Double-returning override sets
      Result from d0 -- a `stur d0` to the frame, which the internal arm64
      assembler could not encode for an FP register. }
    procedure TestRun_InheritedStmt_DoubleResult;
    { InheritsFrom and ToString on every receiver form: a chained call
      (E.ClassType.InheritsFrom -- punit's exception check), a field, a
      function or constructor result (released after the call), Self and a
      var parameter.  arm64 accepted only a plain variable. }
    procedure TestRun_BuiltinMethods_EveryReceiverForm;
    { A ToString that HIDES the inherited virtual one, called on every
      receiver form: a local, Self.F, an implicit-Self field and H.F.  The
      member-access forms called the base vtable slot
      (BUG-20261106-field-tostring-hiding).  The same object seen through a
      base-typed field still dispatches virtually, and a class without a
      ToString of its own still gets the built-in. }
    procedure TestRun_HidingToString_EveryReceiverForm;
  end;

implementation

const
  LE = #10;

procedure TE2EInheritTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-inherit');
end;

const
  { 3-level hierarchy: a non-virtual Describe in the root calls a virtual
    Name; the most-derived override must be reached regardless of the
    static (TA) variable type. }
  SrcThreeLevel = '''
    program P;
    type
      TA = class
        function Name: string; virtual; begin Result := 'A'; end;
        function Describe: string; begin Result := 'I am ' + Self.Name(); end;
      end;
      TB = class(TA)
        function Name: string; override; begin Result := 'B'; end;
      end;
      TC = class(TB)
        function Name: string; override; begin Result := 'C'; end;
      end;
    var a: TA;
    begin
      a := TC.Create; WriteLn(a.Describe()); a := nil;
      a := TB.Create; WriteLn(a.Describe()); a := nil;
    end.
    ''';

  SrcInheritedInOverride = '''
    program P;
    type
      TBase = class
        function Greet: string; virtual; begin Result := 'base'; end;
      end;
      TDerived = class(TBase)
        function Greet: string; override; begin Result := inherited Greet() + '+derived'; end;
      end;
    var d: TDerived;
    begin
      d := TDerived.Create; WriteLn(d.Greet()); d := nil;
    end.
    ''';

  SrcCtorChain = '''
    program P;
    type
      TBase = class
        FX: Int;
        constructor Create(ax: Int); begin FX := ax; end;
      end;
      TDerived = class(TBase)
        FY: Int;
        constructor Create(ax, ay: Int); begin inherited Create(ax); FY := ay; end;
      end;
    var d: TDerived;
    begin
      d := TDerived.Create(3, 7); WriteLn(d.FX + d.FY); d := nil;
    end.
    ''';

  { Polymorphism through a base-typed array: each element dispatches to its
    own override. }
  SrcPolyArray = '''
    program P;
    type
      TShape = class
        function Area: Int; virtual; begin Result := 0; end;
      end;
      TSquare = class(TShape)
        FS: Int;
        constructor Create(s: Int); begin FS := s; end;
        function Area: Int; override; begin Result := FS * FS; end;
      end;
      TRect = class(TShape)
        FW, FH: Int;
        constructor Create(w, h: Int); begin FW := w; FH := h; end;
        function Area: Int; override; begin Result := FW * FH; end;
      end;
    var shapes: array[0..1] of TShape; i, total: Int;
    begin
      shapes[0] := TSquare.Create(4);
      shapes[1] := TRect.Create(3, 5);
      total := 0;
      for i := 0 to 1 do total := total + shapes[i].Area();
      WriteLn(total);
      shapes[0] := nil; shapes[1] := nil;
    end.
    ''';

  SrcIsAs = '''
    program P;
    type
      TAnimal = class
        function Sound: string; virtual; begin Result := '?'; end;
      end;
      TDog = class(TAnimal)
        function Sound: string; override; begin Result := 'woof'; end;
        function Fetch: string; begin Result := 'fetching'; end;
      end;
    var a: TAnimal; d: TDog;
    begin
      a := TDog.Create;
      WriteLn(a.Sound());
      if a is TDog then WriteLn('is-dog');
      d := a as TDog;
      WriteLn(d.Fetch());
      a := nil;
    end.
    ''';

  { Template-method pattern: a base constructor calls a virtual that the
    derived class overrides — the override must be reached even though the
    object is still being constructed. }
  SrcVirtualInCtor = '''
    program P;
    type
      TBase = class
        FInit: Int;
        constructor Create; begin FInit := Self.Compute(); end;
        function Compute: Int; virtual; begin Result := 1; end;
      end;
      TDerived = class(TBase)
        function Compute: Int; override; begin Result := 42; end;
      end;
    var b: TBase;
    begin
      b := TDerived.Create; WriteLn(b.FInit); b := nil;
    end.
    ''';

  { Four levels, each adding a field — checks that field offsets accumulate
    correctly down the hierarchy. }
  SrcFourLevelFields = '''
    program P;
    type
      T1 = class FA: Int; end;
      T2 = class(T1) FB: Int; end;
      T3 = class(T2) FC: Int; end;
      T4 = class(T3) FD: Int; end;
    var o: T4;
    begin
      o := T4.Create;
      o.FA := 1; o.FB := 2; o.FC := 3; o.FD := 4;
      WriteLn(o.FA + o.FB * 10 + o.FC * 100 + o.FD * 1000);
      o := nil;
    end.
    ''';

  { Double dispatch: an override calls inherited Wrap, which itself calls the
    virtual Tag — Tag must resolve to the derived override. }
  SrcDoubleDispatch = '''
    program P;
    type
      TA = class
        function Tag: string; virtual; begin Result := 'a'; end;
        function Wrap: string; virtual; begin Result := '[' + Self.Tag() + ']'; end;
      end;
      TB = class(TA)
        function Tag: string; override; begin Result := 'b'; end;
        function Wrap: string; override; begin Result := 'B' + inherited Wrap(); end;
      end;
    var a: TA;
    begin
      a := TB.Create; WriteLn(a.Wrap()); a := nil;
    end.
    ''';

  SrcDestructorChain = '''
    program P;
    type
      TBase = class
        destructor Destroy; override; begin WriteLn('base-destroy'); end;
      end;
      TDerived = class(TBase)
        destructor Destroy; override; begin WriteLn('derived-destroy'); inherited Destroy(); end;
      end;
    var d: TDerived;
    begin
      d := TDerived.Create;
      d.Free();
    end.
    ''';

  { A read property backed by a VIRTUAL getter: read through a base-typed
    variable holding a derived instance must reach the override (99), just as
    a direct b.GetVal() call does. }
  SrcVirtualGetter = '''
    program P;
    type
      TBase = class
        function GetVal: Int; virtual; begin Result := 1; end;
        property Val: Int read GetVal;
      end;
      TDerived = class(TBase)
        function GetVal: Int; override; begin Result := 99; end;
      end;
    var b: TBase;
    begin
      b := TDerived.Create;
      WriteLn(b.Val);
      b := nil;
    end.
    ''';

  { A write property backed by a VIRTUAL setter: assigning through a base-typed
    variable must reach the override, which records double the value. }
  SrcVirtualSetter = '''
    program P;
    type
      TBase = class
        FStore: Int;
        procedure SetVal(AValue: Int); virtual; begin FStore := AValue; end;
        property Val: Int write SetVal;
      end;
      TDerived = class(TBase)
        procedure SetVal(AValue: Int); override; begin FStore := AValue * 2; end;
      end;
    var b: TBase;
    begin
      b := TDerived.Create;
      b.Val := 21;
      WriteLn(b.FStore);
      b := nil;
    end.
    ''';

  { TDerived adds F(string) as an overload; the inherited F(Integer) must
    remain callable — the overload set merges across inheritance. }
  SrcOverloadMerge = '''
    program P;
    type
      TBase = class
        function F(x: Int): string; overload; begin Result := 'int:' + IntToStr(x); end;
      end;
      TDerived = class(TBase)
        function F(s: string): string; overload; begin Result := 'str:' + s; end;
      end;
    var d: TDerived;
    begin
      d := TDerived.Create;
      WriteLn(d.F('a'));
      WriteLn(d.F(5));
      d := nil;
    end.
    ''';

procedure TE2EInheritTests.TestRun_ThreeLevelVirtualOverride;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcThreeLevel, 'I am C' + LE + 'I am B' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_InheritedInOverride;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritedInOverride, 'base+derived' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_CtorChainInherited;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcCtorChain, '10' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_PolymorphicArrayDispatch;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcPolyArray, '31' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_IsAsOperators;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcIsAs, 'woof' + LE + 'is-dog' + LE + 'fetching' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_VirtualDispatchInCtor;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcVirtualInCtor, '42' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_FourLevelFieldInherit;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcFourLevelFields, '4321' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_DoubleDispatchInherited;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcDoubleDispatch, 'B[b]' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_VirtualDestructorChain;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcDestructorChain, 'derived-destroy' + LE + 'base-destroy' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_VirtualPropertyGetter_Dispatches;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcVirtualGetter, '99' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_VirtualPropertySetter_Dispatches;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcVirtualSetter, '42' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_OverloadMergeAcrossInheritance;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcOverloadMerge, 'str:a' + LE + 'int:5' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_MixedProcFuncOverloads_ProcFirst;
const
  Src = '''
    program p;
    type
      TR = class
        N: Int;
        procedure Next(); overload;
        function Next(out S: string): Boolean; overload;
      end;
    var
      N: Int;
    procedure TR.Next();
    begin
      WriteLn('m proc')
    end;
    function TR.Next(out S: string): Boolean;
    begin
      Inc(Self.N);
      S := 'm' + IntToStr(Self.N);
      Result := Self.N <= 2
    end;
    procedure ProcFirst(); overload;
    begin
      WriteLn('p proc')
    end;
    function ProcFirst(out S: string): Boolean; overload;
    begin
      Inc(N);
      S := 'p' + IntToStr(N);
      Result := N <= 2
    end;
    procedure Outer();
    var
      K: Int;
      L: string;
      procedure Inner(); overload;
      begin
        WriteLn('n proc')
      end;
      function Inner(out S: string): Boolean; overload;
      begin
        Inc(K);
        S := 'n' + IntToStr(K);
        Result := K <= 2
      end;
    begin
      K := 0;
      while Inner(L) do
        WriteLn(L);
      Inner()
    end;
    var
      R: TR;
      L: string;
    begin
      while ProcFirst(L) do
        WriteLn(L);
      ProcFirst();
      Outer();
      R := TR.Create();
      while R.Next(L) do
        WriteLn(L);
      R.Next()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'p1' + LE + 'p2' + LE + 'p proc' + LE +
    'n1' + LE + 'n2' + LE + 'n proc' + LE +
    'm1' + LE + 'm2' + LE + 'm proc' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_TypeTests_IsAsClassType;
const
  {
    Run-time type tests walk the typeinfo parent chain, whose root for a class
    with no declared parent is TObject: `is` against the class, an ancestor,
    TObject and an unrelated class; `as` succeeding;
    ClassType returning the instance's own typeinfo. }
  Src = '''
    program TypeTests;
    type
      TAnimal = class
        procedure Speak; virtual; begin WriteLn('...') end;
      end;
      TDog = class(TAnimal)
        procedure Speak; override; begin WriteLn('woof') end;
      end;
      TCat = class(TAnimal) end;
    var
      A: TAnimal;
      D: TDog;
    begin
      A := TDog.Create();
      WriteLn(A is TDog, ' ', A is TAnimal, ' ', A is TObject, ' ', A is TCat);
      D := A as TDog;
      D.Speak();
      WriteLn(A.ClassType = TDog, ' ', A.ClassType = TAnimal);
      A := TCat.Create();
      WriteLn(A is TDog, ' ', A is TAnimal, ' ', A.ClassType = TCat)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True True True False' + LE +
    'woof' + LE +
    'True False' + LE +
    'False True True' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_Overloads_PickTheRightBody;
const
  {
    Overload resolution, visible as which body runs: by arity, by parameter
    type, an exact match beating a widening one, a widening match used when it
    is the only one, class methods, virtual overloads dispatching to the
    override with the matching signature (each signature its own vtable slot),
    an overloaded method called through a field in expression context (it once
    picked the 4-parameter overload), and overloaded constructors by arity. }
  Src = '''
    program Overloads;
    type
      TFoo = class
        FA: Int;
        procedure Show(N: Int); overload;
        procedure Show(S: string); overload;
        constructor Create(A: Int; B: Int); overload;
        constructor Create(A: Int); overload;
      end;
      TBase = class
        procedure Greet(N: Int); overload; virtual;
        procedure Greet(S: string); overload; virtual;
      end;
      TChild = class(TBase)
        procedure Greet(N: Int); overload; override;
        procedure Greet(S: string); overload; override;
      end;
      THelper = class
        function Run(const S: string; out R: string; out N: Int;
                     const Args: array of string): Boolean; overload;
        function Run(const S: string; out R: string;
                     out N: Int): Boolean; overload;
      end;
      TOwner = class
        FHelper: THelper;
        procedure DoIt;
      end;
    procedure Greet; overload;
    begin WriteLn('hello') end;
    procedure Greet(N: Int); overload;
    begin WriteLn('greet ', N) end;
    procedure F(N: Int); overload;
    begin WriteLn('F int ', N) end;
    procedure F(D: Float64); overload;
    begin WriteLn('F double') end;
    procedure G(D: Float64); overload;
    begin WriteLn('G double') end;
    procedure TFoo.Show(N: Int);
    begin WriteLn('show int ', N) end;
    procedure TFoo.Show(S: string);
    begin WriteLn('show str ', S) end;
    constructor TFoo.Create(A: Int; B: Int);
    begin FA := A + B end;
    constructor TFoo.Create(A: Int);
    begin FA := -A end;
    procedure TBase.Greet(N: Int);
    begin WriteLn('base int ', N) end;
    procedure TBase.Greet(S: string);
    begin WriteLn('base str ', S) end;
    procedure TChild.Greet(N: Int);
    begin WriteLn('child int ', N) end;
    procedure TChild.Greet(S: string);
    begin WriteLn('child str ', S) end;
    function THelper.Run(const S: string; out R: string; out N: Int;
                         const Args: array of string): Boolean;
    begin R := 'with-args'; N := 1; Result := True end;
    function THelper.Run(const S: string; out R: string;
                         out N: Int): Boolean;
    begin R := 'no-args'; N := 0; Result := True end;
    procedure TOwner.DoIt;
    var S: string; N: Int; Ok: Boolean;
    begin
      Ok := FHelper.Run('x', S, N);
      WriteLn(S, ' ', N, ' ', Ok)
    end;
    var
      Foo: TFoo;
      B: TBase;
      O: TOwner;
    begin
      Greet();
      Greet(42);
      F(42);
      G(42);
      Foo := TFoo.Create(5);
      WriteLn(Foo.FA);
      Foo := TFoo.Create(5, 6);
      WriteLn(Foo.FA);
      Foo.Show(7);
      Foo.Show('hi');
      B := TChild.Create();
      B.Greet(1);
      B.Greet('x');
      B := TBase.Create();
      B.Greet(2);
      O := TOwner.Create();
      O.FHelper := THelper.Create();
      O.DoIt()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'hello' + LE +
    'greet 42' + LE +
    'F int 42' + LE +
    'G double' + LE +
    '-5' + LE +
    '11' + LE +
    'show int 7' + LE +
    'show str hi' + LE +
    'child int 1' + LE +
    'child str x' + LE +
    'base int 2' + LE +
    'no-args 0 True' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_Inheritance_FieldsInheritedInheritsFromNil;
const
  {
    Inheritance at run time: parent and child fields at their own offsets, an
    inherited method reached through a child instance, `inherited` with and
    without arguments, InheritsFrom on an instance (both answers) and on a
    metaclass value, and nil assignment and comparison of a self-referencing
    class field. }
  Src = '''
    program Inherit;
    type
      TAnimal = class
        Age: Int;
      end;
      TDog = class(TAnimal)
        Legs: Int;
      end;
      TBase = class
        X: Int;
        procedure SetX(V: Int);
        procedure Init; virtual;
      end;
      TChild = class(TBase)
        Y: Int;
        procedure SetX(V: Int);
        procedure Init; override;
      end;
      TNode = class
        Value: Int;
        Next: TNode;
      end;
      TBaseClass = class of TBase;
    procedure TBase.SetX(V: Int);
    begin Self.X := V end;
    procedure TBase.Init;
    begin Self.X := 100 end;
    procedure TChild.SetX(V: Int);
    begin inherited SetX(V * 2) end;
    procedure TChild.Init;
    begin
      inherited Init();
      Self.Y := 7
    end;
    var
      D: TDog;
      C: TChild;
      B: TBase;
      N: TNode;
      MC: TBaseClass;
    begin
      D := TDog.Create();
      D.Age := 3;
      D.Legs := 4;
      WriteLn(D.Age, ' ', D.Legs);
      C := TChild.Create();
      C.Init();
      WriteLn(C.X, ' ', C.Y);
      C.SetX(21);
      WriteLn(C.X);
      B := C;
      B.SetX(5);
      WriteLn(C.X);
      MC := TChild;
      WriteLn(C.InheritsFrom(TBase), ' ', D.InheritsFrom(TBase), ' ',
        MC.InheritsFrom(TBase), ' ', MC.InheritsFrom(TDog));
      N := TNode.Create();
      N.Value := 1;
      N.Next := TNode.Create();
      WriteLn(N.Next = nil);
      N.Next := nil;
      WriteLn(N.Next = nil, ' ', N.Value)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '3 4' + LE +
    '100 7' + LE +
    '42' + LE +
    '5' + LE +
    'True False True False' + LE +
    'False' + LE +
    'True 1' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_VTable_OverrideInheritStaticAbstract;
const
  {
    Virtual dispatch through the vtable: an override replaces its slot, an
    inherited virtual keeps the parent's entry, a static (non-virtual) method
    binds to the declared type, and fields sit after the vtable pointer.  An
    abstract class -- its abstract slots (and its interface's itab slot) bound
    to the runtime stub -- still builds, links and dispatches through a concrete
    subclass, both via the class and via the interface. }
  Src = '''
    program VTables;
    type
      TAnimal = class
        Name: string;
        procedure Speak; virtual;
        procedure Move; virtual;
        procedure Describe;
      end;
      TDog = class(TAnimal)
        procedure Speak; override;
        procedure Describe;
      end;
      IShape = interface
        procedure Draw;
      end;
      TShape = class(TObject, IShape)
        procedure Draw; virtual; abstract;
        procedure Area; virtual; abstract;
      end;
      TCircle = class(TShape)
        procedure Draw; override;
        procedure Area; override;
      end;
    procedure TAnimal.Speak; begin WriteLn(Name, ': ...') end;
    procedure TAnimal.Move; begin WriteLn(Name, ' walks') end;
    procedure TAnimal.Describe; begin WriteLn('an animal') end;
    procedure TDog.Speak; begin WriteLn(Name, ': woof') end;
    procedure TDog.Describe; begin WriteLn('a dog') end;
    procedure TCircle.Draw; begin WriteLn('circle drawn') end;
    procedure TCircle.Area; begin WriteLn('pi r squared') end;
    var
      A: TAnimal;
      S: TShape;
      I: IShape;
    begin
      A := TDog.Create();
      A.Name := 'rex';
      A.Speak();
      A.Move();
      A.Describe();
      TDog(A).Describe();
      A := TAnimal.Create();
      A.Name := 'generic';
      A.Speak();
      S := TCircle.Create();
      S.Draw();
      S.Area();
      I := TCircle.Create();
      I.Draw()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'rex: woof' + LE +
    'rex walks' + LE +
    'an animal' + LE +
    'a dog' + LE +
    'generic: ...' + LE +
    'circle drawn' + LE +
    'pi r squared' + LE +
    'circle drawn' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_InheritedStmt_DoubleResult;
const
  Src = '''
    program P;
    type
      TBase = class
        function D(N: Int): Float64; virtual;
      end;
      TDeriv = class(TBase)
        function D(N: Int): Float64; override;
      end;
    function TBase.D(N: Int): Float64;
    begin
      Result := N + 0.25
    end;
    function TDeriv.D(N: Int): Float64;
    begin
      inherited D(N)
    end;
    var B: TBase;
    begin
      B := TDeriv.Create();
      WriteLn(B.D(2):0:2);
      B.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '2.25' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_BuiltinMethods_EveryReceiverForm;
const
  Src = '''
    program P;
    type
      TA = class end;
      TB = class(TA)
        function ToString(): string; override;
        function Check(): Boolean;
      end;
      TH = class B: TB; end;
    function TB.ToString(): string; begin Result := 'B!' end;
    function TB.Check(): Boolean; begin Result := Self.InheritsFrom(TA) end;
    function MakeB(): TB; begin Result := TB.Create() end;
    procedure VP(var X: TA); begin WriteLn(X.InheritsFrom(TB), ' ', X.ToString()) end;
    var O: TObject; H: TH; A: TA;
    begin
      O := TB.Create();
      WriteLn(O.ClassType.InheritsFrom(TA));
      H := TH.Create(); H.B := TB.Create();
      WriteLn(H.B.InheritsFrom(TA), ' ', H.B.ToString());
      WriteLn(MakeB().InheritsFrom(TA), ' ', MakeB().ToString());
      WriteLn(TB.Create().InheritsFrom(TH));
      WriteLn(H.B.Check());
      A := TB.Create(); VP(A);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True' + LE + 'True B!' + LE + 'True B!' + LE + 'False' + LE +
    'True' + LE + 'True B!' + LE, 0);
  AssertLeakFreeOnAll(Src, 'B!');
end;

procedure TE2EInheritTests.TestRun_HidingToString_EveryReceiverForm;
const
  Src = '''
    program rs;
    type
      TBase = class
        function ToString: string; override;
      end;
      THider = class(TBase)
        function ToString: string;
      end;
      TPlain = class
      end;
      THolder = class
        FObj: THider;
        FBase: TBase;
        FPlain: TPlain;
        function ViaSelf: string;
        function ViaImplicit: string;
      end;
    function TBase.ToString: string;
    begin
      Result := 'base';
    end;
    function THider.ToString: string;
    begin
      Result := 'hider';
    end;
    function THolder.ViaSelf: string;
    begin
      Result := Self.FObj.ToString();
    end;
    function THolder.ViaImplicit: string;
    begin
      Result := FObj.ToString();
    end;
    var
      H: THolder;
      L: THider;
    begin
      H := THolder.Create();
      H.FObj := THider.Create();
      H.FBase := H.FObj;
      H.FPlain := TPlain.Create();
      L := H.FObj;
      WriteLn('local: ', L.ToString());
      WriteLn('Self.F: ', H.ViaSelf());
      WriteLn('implicit: ', H.ViaImplicit());
      WriteLn('H.FObj: ', H.FObj.ToString());
      WriteLn('H.FBase: ', H.FBase.ToString());
      WriteLn('H.FPlain: ', H.FPlain.ToString());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'local: hider' + LE + 'Self.F: hider' + LE + 'implicit: hider' + LE +
    'H.FObj: hider' + LE + 'H.FBase: base' + LE + 'H.FPlain: TPlain' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_OverriddenOverload_CalledOnDerived;
const
  Src = '''
    program OvrOvl;
    type
      TFn = reference to function(A: Int32): Int32;
      TBase = class
        procedure P(A: Int32); overload; virtual;
        procedure P(const S: string; N: Int32 = 5); overload; virtual;
        procedure P(const F: TFn); overload; virtual;
      end;
      TKid = class(TBase)
        procedure P(const S: string; N: Int32 = 5); overload; override;
        procedure P(const F: TFn); overload; override;
      end;
      TLast = class(TKid)
        procedure P(A: Int32); overload; override;
        procedure P(const S: string; N: Int32 = 5); overload; override;
      end;
    procedure TBase.P(A: Int32); begin WriteLn('base ', A) end;
    procedure TBase.P(const S: string; N: Int32); begin WriteLn('base ', S, N) end;
    procedure TBase.P(const F: TFn); begin WriteLn('base fn ', F(1)) end;
    procedure TKid.P(const S: string; N: Int32); begin WriteLn('kid ', S, N) end;
    procedure TKid.P(const F: TFn); begin WriteLn('kid fn ', F(1)) end;
    procedure TLast.P(A: Int32); begin WriteLn('last ', A) end;
    procedure TLast.P(const S: string; N: Int32); begin WriteLn('last ', S, N) end;
    var
      K: TKid;
      L: TLast;
    begin
      K := TKid.Create();
      K.P(1);
      K.P('a');
      K.P('b', 2);
      K.P((A) -> A + 1);
      L := TLast.Create();
      L.P(3);
      L.P('c');
      L.P((A) -> A + 2);
      K := L;
      K.P('d', 4);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, 'base 1' + LE + 'kid a5' + LE + 'kid b2' + LE +
    'kid fn 2' + LE + 'last 3' + LE + 'last c5' + LE + 'kid fn 3' + LE +
    'last d4' + LE, 0);
end;

procedure TE2EInheritTests.TestRun_InheritedCall_PicksOverload;
const
  Src = '''
    program InhOvl;
    type
      TFn = reference to function(A: Int32): Int32;
      TBase = class
        constructor Create(A: Int32); overload;
        constructor Create(const S: string); overload;
        procedure P(A: Int32); overload;
        procedure P(const S: string; N: Int32 = 5); overload; virtual;
        function F(A: Int32): string; overload;
        function F(const S: string): string; overload;
        function F(A: array of Int32): string; overload;
        procedure Each(const AFn: TFn);
      end;
      TKid = class(TBase)
        constructor Create(); overload;
        procedure P(const S: string; N: Int32 = 5); overload; override;
        function G(): string;
        procedure Each(const AFn: TFn);
      end;
    constructor TBase.Create(A: Int32); begin WriteLn('ctor int ', A) end;
    constructor TBase.Create(const S: string); begin WriteLn('ctor str ', S) end;
    procedure TBase.P(A: Int32); begin WriteLn('P int ', A) end;
    procedure TBase.P(const S: string; N: Int32); begin WriteLn('P str ', S, N) end;
    function TBase.F(A: Int32): string; begin Result := 'int' end;
    function TBase.F(const S: string): string; begin Result := 'str' end;
    function TBase.F(A: array of Int32): string; begin Result := 'arr' end;
    procedure TBase.Each(const AFn: TFn); begin WriteLn('fn ', AFn(4)) end;
    constructor TKid.Create(); begin inherited Create('x') end;
    procedure TKid.P(const S: string; N: Int32);
    begin
      inherited P(S + '!');
      inherited P(N);
    end;
    function TKid.G(): string;
    begin
      Result := inherited F('a') + ' ' + inherited F(1) + ' ' +
        inherited F([1, 2]);
    end;
    procedure TKid.Each(const AFn: TFn);
    begin
      inherited Each(AFn);
      inherited Each((A) -> A * 10);
    end;
    var
      K: TKid;
    begin
      K := TKid.Create();
      K.P('p');
      WriteLn(K.G());
      K.Each((A) -> A + 1);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, 'ctor str x' + LE + 'P str p!5' + LE + 'P int 5' + LE +
    'str int arr' + LE + 'fn 5' + LE + 'fn 40' + LE, 0);
end;

initialization
  RegisterTest(TE2EInheritTests);

end.
