{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.interfaces;

{ End-to-end tests for interfaces — compile + run on BOTH backends.  Grew
  out of the test-hardening sweep; the existing interface tests were
  IR/semantic-only, so the generated dispatch code was never exercised. }

interface

uses
  SysUtils, blaise.testing, cp.test.e2e.base;

type
  TE2EInterfaceTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { a property that shares its name with an inherited parameterless method
      hides it for a bare read, on an interface and on a class receiver --
      the method stays reachable as X.Size().  The interface read called the
      method; the class read was rejected as a bare method call }
    { an interface method call that leaves out trailing parameters with
      defaults passes the declared defaults -- as a statement, as an
      expression and through a chained receiver.  The slots were never
      filled: the callee read whatever the registers held, so a
      StartTimer(Ms, Proc) whose ARepeat defaults to False repeated }
    { Of overloads, the one with the interface method's parameters implements
      it, in whichever order they stand. }
    procedure TestRun_InterfaceMethod_ByOverload;
    { An ancestor's method may implement it, in plain and generic classes. }
    procedure TestRun_InterfaceMethod_ByInheritedMethod;
    { A set written out, a procedural type of the same shape and a descendant
      as the result are no other signature. }
    procedure TestRun_SameSignature_OtherwiseWritten;
    { The only method of its name, marked `overload`, may be an accessor. }
    { A property calls the accessors of the class that declares it, or an
      override, not a descendant's method of the same name. }
    { A property reads and writes the field of the class that declares it, not
      a descendant's field of the same name. }
    procedure TestRun_PropertyField_HiddenByDescendant;
    { An element written through a property that holds an object with a
      default property reaches the property's own field. }
    procedure TestRun_PropertyField_DefaultPropertyWrite;
    { A call through an interface means the overload its arguments fit, as a
      call of a class's method does. }
    procedure TestRun_OverloadedMethods_CalledThroughInterface;
    { A property of an interface is read and written by the overload that
      takes its index and value. }
    procedure TestRun_OverloadedAccessors_OfInterfaceProperty;
    { ... also where the value of the property is itself indexed. }
    procedure TestRun_OverloadedAccessor_Subscripted;
    procedure TestRun_PropertyAccessor_HiddenByDescendant;
    procedure TestRun_PropertyAccessor_MarkedOverload;
    { The types an interface local to a routine names, or an instance over a
      local type, are the routine's. }
    procedure TestRun_LocalInterface_HidesOuterType;
    procedure TestRun_IntfCall_DefaultArgsFilled;
    procedure TestRun_NilArgument_EveryCallForm;
    procedure TestRun_IntfResult_EveryArgumentShape;
    { enumeration and set defaults, and a generic interface instance's }
    procedure TestRun_IntfCall_EnumSetGenericDefaults;
    procedure TestRun_PropertyHidesInheritedMethod_BareRead;
    { FI.Sides inside a method, FI an interface field of Self: a property
      read through the implicit-Self field (it was "Undeclared identifier
      'FI'" while FI.Area() compiled), as a value, in a condition and as a
      for bound, with the interface held only by the field }
    procedure TestRun_ImplicitSelfIntfField_PropertyRead;
    { interface and metaclass fields read off a call result: the value
      outlives the transient object, which is freed once, after the statement }
    procedure TestRun_IntfAndMetaclassFieldOfCallResult;
    { var and out interface parameters after two by-value interfaces, in a
      procedure and a method: every parameter arrives in its own slot (x86-64
      mapped the out parameter over the caller's frame and crashed) }
    procedure TestRun_VarOutIntfParams_AfterFatParams;
    { a procedural field whose result comes back through the hidden result
      buffer (an interface, a record over 16 bytes), called on an explicit
      receiver and on implicit Self, into every consumer }
    procedure TestRun_ProcFieldCall_AggregateResult;
    procedure TestRun_ProcFieldCall_AggregateResult_DiscardedAndRepeated;
    { Obj as IFoo into every consumer: a field of Self, a var / out
      parameter, Result, an element, an argument, a receiver; a borrowed
      and an owned source; a failed cast in argument position raises }
    procedure TestRun_AsCast_IntoEveryConsumer;
    { interface values read in place -- an element of a field of Self, a
      dynamic-array element, P^ -- into every consumer, and interface
      arguments that spill to the stack (a class value among them) }
    procedure TestRun_InPlaceIntfSources_IntoEveryConsumer;
    { IFoo(X) as a checked conversion: from a class value (borrowed and
      owned) and a descendant interface, into every consumer }
    procedure TestRun_InterfaceCast_IntoEveryConsumer;
    { an external routine returning an interface follows the Blaise
      convention (result through the hidden pointer); arm64 stopped with
      external interface-returning call }
    procedure TestRun_ExternalIntfReturningCall;
    { [Weak] and [Unretained] INTERFACE fields take no reference: a weak
      one goes nil when the object dies, an unretained one never keeps it
      (both stored strongly before, on both ISAs) }
    procedure TestRun_NonOwningInterfaceFields;
    { a [Weak] interface local assigned by a nested routine (through its
      capture), from a captured source: arm64 stored it strongly, x86-64
      read the captured source through nonexistent <Name>_obj symbols }
    procedure TestRun_WeakInterfaceLocal_AssignedByNestedRoutine;
    { TGreet(MakeI()).X: the call's owned reference is released -- the shared
      object goes when its last real holder lets go }
    procedure TestRun_ClassCastOfInterfaceCall_ReleasesTheCallRef;
    { Interface (and closure) values read through a class PROPERTY getter, a
      static var, a static property, and as chained call receivers
      (C.PT.Name(), TC.ST.Name(), J.Next.Next.Name()).  arm64 refused them;
      the x86-64 compiler segfaulted on the getter forms. }
    procedure TestRun_InterfaceFromGettersAndStaticMembers;
    procedure TestRun_InterfaceProperty_ThroughRecordField;
    { Interface properties of every kind -- indexed and plain, Integer,
      Double, Single and string, read and written, on a variable and on a
      chained receiver.  An indexed read or write dropped the index on
      both backends (arm64 crashed, x86-64 failed to compile), and a float
      property crashed the x86-64 compiler. }
    procedure TestRun_InterfaceProperty_EveryKind;
    procedure TestRun_Interfaces_Combined;
    procedure TestRun_BasicDispatch;
    { arguments classified by the DECLARED parameter: Integer to Double,
      Double to Single, Int64 stack slots, ten doubles, a const string }
    procedure TestRun_IntfCall_ArgsByDeclaredParams;
    { a record-returning interface method taking float arguments, on every
      receiver form including a call result }
    procedure TestRun_IntfRecordReturn_FloatArgs_AllReceivers;
    procedure TestRun_MethodWithArgs;
    procedure TestRun_PolymorphicThroughInterfaceVar;
    procedure TestRun_ClassImplementsTwoInterfaces;
    { Passing a class instance directly to an interface-typed parameter
      (implicit class->interface narrowing at the call site). }
    procedure TestRun_GlobalClassVar_ToInterfaceParam;
    procedure TestRun_LocalClassVar_ToInterfaceParam;
    procedure TestRun_ConstructorResult_ToInterfaceParam;
    procedure TestRun_ProcInterfaceParam;
    { Interface inheritance: a derived-interface value is assignable where the
      base interface is expected (assignment, parameter, multi-level chain). }
    procedure TestRun_DerivedInterface_ToBaseVar;
    procedure TestRun_DerivedInterface_ToBaseParam;
    procedure TestRun_ThreeLevelInterfaceChain;
    { A class implementing a DERIVED interface, narrowed directly to a BASE
      interface (needs the class to emit an itab for the inherited base). }
    procedure TestRun_ClassImplDerived_ToBaseVar;
    procedure TestRun_ClassImplDerived_ToBaseParam;
    { A class that INHERITS an interface from its ancestor (the ancestor
      declares the interface; the descendant does not re-list it).  The
      descendant must be assignable/passable as that interface, dispatching to
      its own overrides and to inherited (non-overridden) methods alike
      (issue #130 bug3). }
    procedure TestRun_InheritedInterface_DescendantToVar;
    procedure TestRun_InheritedInterface_OverrideAndInheritedMethod;
    procedure TestRun_InheritedInterface_NonVirtualMethod;
    { An itab-dispatched method returning a RECORD.  Two ABI shapes:
      a memory-class record (has a managed field -> sret) and a register-class
      record (all-scalar, returned in registers).  Both must work when the
      result is ASSIGNED and when DISCARDED in statement position — the
      discarded statement and the assignment used to mis-handle the
      record-return ABI and corrupt memory (bug #5). }
    procedure TestRun_InterfaceMethod_ReturnsSretRecord;
    procedure TestRun_InterfaceMethod_ReturnsRegisterRecord;
    { An interface method returning a record, through every receiver and
      destination: a global, a field of Self, a var param, reassignment over
      a managed value, discarded, and as a by-const argument. }
    procedure TestRun_InterfaceMethod_RecordReturn_AllForms;
    { A value-returning interface-method call whose receiver is an interface
      stored in a FIELD of Self (bare `FField.M()`), and one via a method-LOCAL
      interface variable copied from that field.  On the native backend both used
      to emit bogus bare _obj/_itab global operands (undefined-symbol link error
      under --linker external, or a call-through-garbage SIGSEGV) instead of
      loading the receiver's real fat pointer from Self+offset / the local slot. }
    procedure TestRun_InterfaceField_ValueReturn_InMethod;
    { Interface method with SIX parameters: Self + 6 args = 7 integer slots,
      one more than the System V registers.  The native itab-dispatch pop
      loop used to raise ("register index 6 out of range") instead of
      spilling the overflow slot to the stack.  Three dispatch shapes are
      covered: a plain interface-variable receiver, a class-FIELD receiver
      (a separate emitter), and a DISCARDED interface-returning call (sret
      shifts args to start at %rdx, overflowing one slot earlier). }
    procedure TestRun_InterfaceMethod_SixArgs_SpillsToStack;
    procedure TestRun_InterfaceFieldMethod_SixArgs_SpillsToStack;
    procedure TestRun_DiscardedIntfReturn_FiveArgs_SpillsToStack;
    { Float arguments through itab dispatch: the native backend used to have
      NO float classification at interface call sites — a float literal arg
      failed codegen outright and a float variable would have been routed
      into an integer register while the callee reads %xmm0.  Shapes:
      float-only, float mixed among integers, mixed WITH integer-slot
      overflow (>6 int slots + a float), and a class-field receiver. }
    procedure TestRun_InterfaceMethod_FloatArg;
    procedure TestRun_InterfaceMethod_MixedIntFloatArgs;
    procedure TestRun_InterfaceMethod_FloatArgAndIntSpill;
    procedure TestRun_InterfaceFieldMethod_FloatArg;
    { BUG-038: a nested routine using an INTERFACE variable captured from
      its enclosing routine — dispatch through the captured fat pointer
      (native used to emit bogus bare _obj/_itab globals; QBE failed to
      compile), and forwarding the captured interface as an argument. }
    procedure TestRun_NestedProc_DispatchOnCapturedInterface;
    procedure TestRun_NestedProc_PassesCapturedInterfaceOn;
    { BUG-052 F2: a class declares an interface method as virtual;abstract and a
      descendant overrides it.  The abstract class's itab slot points at the
      abort stub; the concrete descendant's itab dispatches to its override. }
    procedure TestRun_AbstractInterfaceMethod_ConcreteOverride;
    { BUG-20260720-qbe-dynarray-intf-elem-read: read a dyn-array-of-interface
      element as a method receiver, an assignment source, and a call argument. }
    procedure TestRun_DynArrayOfInterface_ElementRead;
    { arm64 leg 40: IntfVar := Obj.Method() where a class-receiver method
      returns an interface — the fat pointer round-trips and dispatches. }
    procedure TestRun_InterfaceAssign_FromMethodResult;
    { Class downcast of an interface ARRAY ELEMENT used as a field-write
      receiver: QBE treated the element's fat-pointer ADDRESS as the object
      base, silently storing into the wrong memory
      (BUG-20260721-qbe-downcast-intf-elem-field-write). }
    procedure TestRun_ClassDowncastOfIntfElement_FieldWrite;
    { Class downcast of the remaining interface operand shapes: implicit-Self
      interface field, var-param interface, interface-returning call result,
      interface-returning METHOD-call result, sret interface Result, and a
      captured interface local inside a nested routine.  QBE's old ident
      special case emitted loads from nonexistent %_var_X_obj slots (fixed via
      EmitInterfaceExprPair); native's ident-only special case crashed on all
      of these shapes (BUG-20260722-native-downcast-intf-nonslot-shapes). }
    procedure TestRun_ClassDowncastOfIntf_IdentShapes;
    { Interface elements of ARRAY FIELDS (H.FArr[0] — a TFieldAccessExpr with
      IsArrayAccess, not a subscript node): the read arms treated the field
      slot as the pair base with no index scaling (SIGSEGV both backends),
      and the element STORE wrote only the obj half (garbage itab)
      (BUG-20260721-fieldaccess-intf-array-elem-read). }
    procedure TestRun_InterfaceElem_OfArrayField;
    { Interface element of an array field reached through a NESTED record chain
      (O.B.Arr[0].Hi()): the QBE chained-base read arm (FldAccess.Base <> nil)
      had drifted from the leaf arm and only returned the element address for
      tyRecord — so an interface element was loaded as an 8-byte scalar and
      dispatch/read crashed (QBE only; native uniform base handling was correct)
      (BUG-20260723-qbe-intf-nested-chain-array-elem). }
    procedure TestRun_InterfaceElem_OfNestedFieldChainArray;

    { Interface element read through an INDEXED PROPERTY (TList<IFoo>[i]) }
    procedure TestRun_InterfaceElem_ViaIndexedProperty_ToLocal;
    procedure TestRun_InterfaceElem_ViaIndexedProperty_ToResult;

    { A PROGRAM-level interface (or metaclass) global whose first use is a var
      argument.  x86-64 registered program globals of these kinds only on an
      assignment, so this one was never defined: the call linked against an
      undefined <Name>_obj and the program died with no output. }
    procedure TestRun_ProgramGlobals_ReachedOnlyThroughVarArg;
    { BUG-013: an interface call takes each argument at its DECLARED
      parameter type.  On x86-64 the argument loops classified by the
      argument's own type: a class passed to an interface parameter went as
      one word where the callee reads (obj, itab), and a hoisted call result
      (MkI(..), MkN(..)) was reloaded as one word -- every shape segfaulted.
      Covers the statement, field-receiver, discarded-result and
      expression-position dispatch paths, plus nil and float neighbours. }
    procedure TestRun_IntfCall_ArgsTakeDeclaredParamType;
    { a non-negative constant passed to a UInt64 parameter of an interface
      method, as a direct call allows }
    procedure TestRun_IntfCall_ConstToUInt64Param;
    procedure TestRun_IntfResult_FromArrayFieldElement;
    procedure TestCompile_CyclicIntfInheritance_ReportsNotHangs;
    { An interface whose parent is declared after it copied no methods of it: a
      call through the parent ran another method. }
    procedure TestRun_Intf_LaterParent;
    { The same with an instance of a generic interface at either end. }
    procedure TestRun_Intf_GenericLaterParent;
    { A plain interface derives from an instance; a property declared again
      hides its parent's; an instance has the properties of its generic. }
    procedure TestRun_Intf_GenericParentAndProperties;
    { P := G(Q) where G returns an interface and takes Q as a var or out
      parameter (or a float).  x86-64 pushed every argument's VALUE, so the
      callee wrote through the variable's contents as a pointer: nothing
      printed, or a crash. }
    procedure TestRun_InterfaceResult_VarOutAndFloatParams;
    { an interface method implemented by a VIRTUAL method dispatches through
      the object's vtable, as Delphi does: the override is reached through an
      interface taken from a base-typed variable, a parameter and a function
      result, down a two-level chain, for a record result returned through
      the hidden buffer and for a procedure; an inherited virtual method that
      is not overridden runs the ancestor's body, and a non-virtual method
      stays bound to the class that implements the interface.  The itab of
      the variable's STATIC class held the static address of its own method,
      so every override was ignored (BUG-20261215-intf-virtual-dispatch) }
    procedure TestRun_IntfVirtual_ReachesOverride;
    { the same through a method that is virtual and ABSTRACT in the class
      implementing the interface: the itab held the abort stub, so the call
      ended in "Runtime error 211: abstract method called" }
    procedure TestRun_IntfVirtual_AbstractReachesOverride;
    { a descendant that re-declares the interface: its own itab resolves the
      names in its own scope (a hiding non-virtual method, a reintroduced
      virtual one and the override below it), while an interface taken from
      the ancestor's type keeps the ancestor's resolution }
    procedure TestRun_IntfVirtual_RedeclaredOnDescendant;
    { the interface and its virtual implementation in a unit, the override in
      the program, compiled twice so the second build imports the unit from
      its cached interface; and a generic class implementing the interface }
    procedure TestRun_IntfVirtual_OverrideAcrossUnits;
    procedure TestRun_IntfVirtual_GenericBase;
  end;

implementation

const
  LE = #10;

procedure TE2EInterfaceTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-interfaces');
end;

const
  SrcBasic = '''
    program Prg;
    type
      IGreeter = interface function Greet: string; end;
      TEng = class(IGreeter) function Greet: string; begin Result := 'hello' end; end;
    var g: IGreeter;
    begin g := TEng.Create(); WriteLn(g.Greet()) end.
    ''';

  SrcArgs = '''
    program Prg;
    type
      ICalc = interface function Add(A, B: Int): Int; end;
      TCalc = class(ICalc) function Add(A, B: Int): Int; begin Result := A + B end; end;
    var c: ICalc;
    begin c := TCalc.Create(); WriteLn(c.Add(15, 27)) end.
    ''';

  SrcPolymorphic = '''
    program Prg;
    type
      IShape = interface function Area: Int; end;
      TSquare = class(IShape) FS: Int; function Area: Int; begin Result := FS * FS end; end;
      TRect = class(IShape) FW, FH: Int; function Area: Int; begin Result := FW * FH end; end;
    var s: IShape; total: Int;
    begin
      total := 0;
      s := TSquare.Create(); TSquare(s).FS := 4; total := total + s.Area();
      s := TRect.Create(); TRect(s).FW := 3; TRect(s).FH := 5; total := total + s.Area();
      WriteLn(total)
    end.
    ''';

  SrcTwoIntfs = '''
    program Prg;
    type
      IA = interface function NA: Int; end;
      IB = interface function NB: Int; end;
      TBoth = class(IA, IB) function NA: Int; begin Result := 1 end; function NB: Int; begin Result := 2 end; end;
    var a: IA; b: IB; o: TBoth;
    begin o := TBoth.Create(); a := o; b := o; WriteLn(a.NA() + b.NB()) end.
    ''';

  SrcGlobalToParam = '''
    program Prg;
    type INamed = interface function Name: string; end;
      TThing = class(INamed) function Name: string; begin Result := 'thing' end; end;
    function Describe(N: INamed): string; begin Result := 'I am ' + N.Name() end;
    var t: TThing;
    begin t := TThing.Create(); WriteLn(Describe(t)) end.
    ''';

  SrcLocalToParam = '''
    program Prg;
    type INamed = interface function Name: string; end;
      TThing = class(INamed) function Name: string; begin Result := 'thing' end; end;
    function Describe(N: INamed): string; begin Result := 'I am ' + N.Name() end;
    procedure Run; var t: TThing; begin t := TThing.Create(); WriteLn(Describe(t)) end;
    begin Run() end.
    ''';

  SrcCtorToParam = '''
    program Prg;
    type INamed = interface function Name: string; end;
      TThing = class(INamed) function Name: string; begin Result := 'thing' end; end;
    function Describe(N: INamed): string; begin Result := 'I am ' + N.Name() end;
    begin WriteLn(Describe(TThing.Create())) end.
    ''';

  SrcProcParam = '''
    program Prg;
    type ILog = interface procedure Emit; end;
      TC = class(ILog) procedure Emit; begin WriteLn('emit') end; end;
    procedure Use(L: ILog); begin L.Emit() end;
    var c: TC;
    begin c := TC.Create(); Use(c) end.
    ''';

procedure TE2EInterfaceTests.TestRun_InterfaceMethod_ByOverload;
const
  Src1 = '''
    program q3;
    type
      IA = interface procedure P(A: string); function F(): Int; end;
      TB = class procedure P(A: string); function F(): Int; virtual; end;
      TK = class(TB, IA)
        procedure P(A: Int); overload;
        procedure P(A: string); overload;
        function F(): Int; override;
      end;
    procedure TB.P(A: string); begin WriteLn('B', A) end;
    function TB.F(): Int; begin Result := 1 end;
    procedure TK.P(A: Int); begin WriteLn('int') end;
    procedure TK.P(A: string); begin WriteLn('str ', A) end;
    function TK.F(): Int; begin Result := 2 end;
    var X: IA;
    begin X := TK.Create(); X.P('abc'); WriteLn(X.F()) end.
    ''';
  Src2 = '''
    program q4;
    type
      IA = interface procedure P(A: string); function F(): Int; end;
      TB = class procedure P(A: string); function F(): Int; virtual; end;
      TK = class(TB, IA)
        procedure P(A: string); overload;
        procedure P(A: Int); overload;
        function F(): Int; override;
      end;
    procedure TB.P(A: string); begin WriteLn('B', A) end;
    function TB.F(): Int; begin Result := 1 end;
    procedure TK.P(A: Int); begin WriteLn('int') end;
    procedure TK.P(A: string); begin WriteLn('str ', A) end;
    function TK.F(): Int; begin Result := 2 end;
    var X: IA;
    begin X := TK.Create(); X.P('abc'); WriteLn(X.F()) end.
    ''';
  Src3 = '''
    program q7;
    type
      TB = class procedure P(A: string); virtual; overload; procedure P(A: Int); virtual; overload; end;
      IA = interface procedure P(A: Int); end;
      TK = class(TB, IA) procedure P(A: Int); override; overload; end;
    procedure TB.P(A: string); begin WriteLn('B', A) end;
    procedure TB.P(A: Int); begin WriteLn('Bi', A) end;
    procedure TK.P(A: Int); begin WriteLn('Ki', A) end;
    var X: IA;
    begin X := TK.Create(); X.P(4) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, 'str abc' + LE + '2' + LE, 0);
  AssertRunsOnAll(Src2, 'str abc' + LE + '2' + LE, 0);
  AssertRunsOnAll(Src3, 'Ki4' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceMethod_ByInheritedMethod;
const
  Src1 = '''
    program b5;
    type
      TBase = class function A(): Int; end;
      IA = interface function A(): Int; end;
      TC = class(TBase, IA) end;
    function TBase.A(): Int; begin Result := 1 end;
    var X: IA;
    begin X := TC.Create(); WriteLn(X.A()) end.
    ''';
  Src2 = '''
    program b7;
    type
      TBase = class function A(): Int; end;
      IA = interface function A(): Int; end;
      TG<T> = class(TBase, IA) X: T; end;
    function TBase.A(): Int; begin Result := 1 end;
    var X: IA;
    begin X := TG<Int>.Create(); WriteLn(X.A()) end.
    ''';
  Src3 = '''
    program s1;
    type
      TB = class procedure A; end;
      TK = class(TB, IA) procedure Z; end;
      IA = interface procedure A; end;
    procedure TB.A; begin WriteLn('A') end;
    procedure TK.Z; begin WriteLn('Z') end;
    var X: IA;
    begin
      X := TK.Create(); X.A();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '1' + LE, 0);
  AssertRunsOnAll(Src2, '1' + LE, 0);
  AssertRunsOnAll(Src3, 'A' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_SameSignature_OtherwiseWritten;
const
  Src1 = '''
    program B1;
    type
      TE = (ea, eb);
      TSetE = set of TE;
      IA = interface procedure P(A: TSetE); end;
      TK = class(TObject, IA) procedure P(A: set of TE); end;
    procedure TK.P(A: set of TE); begin if eb in A then WriteLn('ok') end;
    var X: IA;
    begin X := TK.Create(); X.P([eb]) end.
    ''';
  Src2 = '''
    program B2;
    type
      TE = (ea, eb);
      TSetE = set of TE;
      TB = class procedure P(A: TSetE); virtual; end;
      TK = class(TB) procedure P(A: set of TE); override; end;
    procedure TB.P(A: TSetE); begin end;
    procedure TK.P(A: set of TE); begin if eb in A then WriteLn('ok') end;
    var X: TB;
    begin X := TK.Create(); X.P([eb]) end.
    ''';
  Src3 = '''
    program D_TF1;
    type
      TPr = procedure(X: Int); TPs = procedure(Y: Int);
      TF1 = reference to function(X: Int): Int; TF2 = reference to function(X: Int): Int;
      TS1 = array[0..2] of Int; TS2 = array[0..2] of Int;
      TD1 = array of Int; TD2 = array of Int;
      TC1 = class of TObject; TC2 = class of TObject; TSb = 1..5;
      IA = interface procedure P(A: TF1); end;
      TK = class(TObject, IA) procedure P(A: TF2); end;
    procedure TK.P(A: TF2); begin WriteLn('ok') end;
    procedure Plain(A: TF2); begin end;
    var X: IA; V: TF1;
    begin X := TK.Create(); X.P(V); Plain(V) end.
    ''';
  Src4 = '''
    program D_TPr;
    type
      TPr = procedure(X: Int); TPs = procedure(Y: Int);
      TF1 = reference to function(X: Int): Int; TF2 = reference to function(X: Int): Int;
      TS1 = array[0..2] of Int; TS2 = array[0..2] of Int;
      TD1 = array of Int; TD2 = array of Int;
      TC1 = class of TObject; TC2 = class of TObject; TSb = 1..5;
      IA = interface procedure P(A: TPr); end;
      TK = class(TObject, IA) procedure P(A: TPs); end;
    procedure TK.P(A: TPs); begin WriteLn('ok') end;
    procedure Plain(A: TPs); begin end;
    var X: IA; V: TPr;
    begin X := TK.Create(); X.P(V); Plain(V) end.
    ''';
  Src5 = '''
    program C2;
    type
      TA = class end;
      TBx = class(TA) end;
      IA = interface function G: TA; end;
      TK = class(TObject, IA) function G: TBx; end;
      TL = class function G: TA; virtual; end;
      TM = class(TL) function G: TBx; override; end;
    function TK.G: TBx; begin Result := nil; WriteLn('k') end;
    function TL.G: TA; begin Result := nil end;
    function TM.G: TBx; begin Result := nil; WriteLn('m') end;
    var X: IA; L: TL;
    begin L := TM.Create(); L.G(); X := TK.Create(); X.G() end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, 'ok' + LE, 0);
  AssertRunsOnAll(Src2, 'ok' + LE, 0);
  AssertRunsOnAll(Src3, 'ok' + LE, 0);
  AssertRunsOnAll(Src4, 'ok' + LE, 0);
  AssertRunsOnAll(Src5, 'm' + LE + 'k' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_PropertyField_HiddenByDescendant;
const
  Src1 = '''
    program pf1;
    type
      TB = class
       public
        F: Int;
        property P: Int read F write F;
      end;
      TK = class(TB)
       public
        F: string;
        procedure Go();
      end;
    procedure TK.Go(); begin P := 5; WriteLn(P); Self.P := 6; WriteLn(Self.P); F := 's'; WriteLn(P) end;
    var K: TK; B: TB;
    begin K := TK.Create(); K.P := 3; WriteLn(K.P); K.Go(); K.F := 'abc'; WriteLn(K.P, K.F); B := K; WriteLn(B.P) end.
    ''';
  Src2 = '''
    program pf3;
    type
      TArr = array[0..2] of Int;
      TProc = procedure(A: Int);
      TIn = class public N: Int; end;
      TB = class
       public
        FV: Int; FA: TArr; FD: array of Int; FS: string; FP: TProc; FO: TIn;
        property V: Int read FV write FV;
        property A: TArr read FA write FA;
        property D: array of Int read FD write FD;
        property S: string read FS write FS;
        property P: TProc read FP write FP;
        property O: TIn read FO write FO;
      end;
      TK = class(TB)
       public
        FV: Int; FA: TArr; FD: array of Int; FS: string; FP: TProc; FO: TIn;
        procedure Go();
      end;
      TG<T> = class
       public
        F: T;
        property V: T read F write F;
      end;
      TH = class(TG<string>) public F: string; procedure Go(); end;
      TBox = class public K: TK; end;
    procedure P1(A: Int); begin WriteLn('one ', A) end;
    procedure P2(A: Int); begin WriteLn('two ', A) end;
    procedure TK.Go();
    begin
      V := 5; Inc(V); A[1] := 7; SetLength(FD, 2); FD[0] := 99; D[0] := 8; S := 'xyz'; P := @P1; O := TIn.Create(); O.N := 3;
      WriteLn(V, ' ', FV, ' ', A[1], ' ', FA[1], ' ', D[0], ' ', FD[0], ' ', S, ' ', FS, ' ', S[1], ' ', O.N);
      P(1); Self.P(2); FP(3)
    end;
    procedure TH.Go(); begin V := 'p'; F := 'f'; WriteLn(V, F, Self.V) end;
    var K: TK; B: TB; H: TH; X: TBox;
    begin
      K := TK.Create(); K.FV := 100; K.FA[1] := 200; K.FS := 'own'; K.FP := @P2; B := K; SetLength(B.FD, 2);
      K.Go();
      K.V := 11; K.A[2] := 12; K.D[1] := 13; K.S := 's'; K.P(4); K.O.N := 14;
      WriteLn(B.FV, ' ', B.FA[2], ' ', B.FD[1], ' ', B.FS, ' ', B.FO.N, ' ', K.FV, ' ', K.FA[2], ' ', K.FD[1], ' ', K.FS, ' ', K.FO = nil);
      WriteLn(K.V, ' ', K.A[2], ' ', K.D[1], ' ', K.S, ' ', K.O.N);
      X := TBox.Create(); X.K := K; X.K.V := 21; X.K.A[0] := 22; X.K.S := 'q'; Inc(X.K.V);
      WriteLn(X.K.V, ' ', X.K.A[0], ' ', X.K.S, ' ', B.FV, ' ', K.FV, ' ', K.FA[0]);
      H := TH.Create(); H.Go(); H.V := 'z'; WriteLn(H.V, H.F)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '3' + LE + '5' + LE + '6' + LE + '6' + LE + '6abc' + LE + '6' + LE, 0);
  AssertRunsOnAll(Src2, '6 100 7 200 8 99 xyz own 121 3' + LE + 'one 1' + LE + 'one 2' + LE + 'two 3' + LE + 'one 4' + LE + '11 12 13 s 14 100 0 0 own True' + LE + '11 12 13 s 14' + LE + '22 22 q 22 100 0' + LE + 'pfp' + LE + 'zf' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_PropertyField_DefaultPropertyWrite;
const
  Src1 = '''
    program hb3;
    uses Generics.Collections;
    type
      TB = class L: TList<Int>; property PL: TList<Int> read L write L; end;
      TK = class(TB) L: TList<Int>; end;
    var K: TK;
    begin
      K := TK.Create(); K.L := TList<Int>.Create(); K.L.Add(70); K.PL := TList<Int>.Create(); K.PL.Add(1); WriteLn(K.PL[0], ' ', K.PL.Count); K.PL[0] := 3; WriteLn(K.PL[0], ' ', K.L[0]);
    end.
    ''';
  Src2 = '''
    program hd3;
    type
      IL = interface function Get(I: Int): string; procedure Put(I: Int; const V: string); property D[I: Int]: string read Get write Put; default; end;
      TL = class(IL) V: array[0..3] of string; function Get(I: Int): string; procedure Put(I: Int; const V2: string); property D[I: Int]: string read Get write Put; default; end;
      TB = class F: TL; property P: TL read F write F; end;
      TM = class(TB) F: Int; end;
      TK = class(TM) procedure Go(); end;
    function TL.Get(I: Int): string; begin Result := V[I]; end;
    procedure TL.Put(I: Int; const V2: string); begin V[I] := V2; end;
    procedure TK.Go(); begin Self.P[1] := 'go'; WriteLn(P[1], Self.P[1]); end;
    var K: TK;
    begin K := TK.Create(); K.P := TL.Create(); K.P.D[0] := 'a'; WriteLn(K.P[0]); K.Go(); K.P[2] := 'k'; WriteLn(K.P[2]); end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '1 1' + LE + '3 70' + LE, 0);
  AssertRunsOnAll(Src2, 'a' + LE + 'gogo' + LE + 'k' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_OverloadedMethods_CalledThroughInterface;
const
  Src1 = '''
    program ov1;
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
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, 'str abc' + LE + 'int 4' + LE + 'both 4z' + LE + 'dbl 25' + LE + 'three' + LE + '4' + LE + '25' + LE + '9 1' + LE + '5 2' + LE + 'self int' + LE + 'self str' + LE + 'str chain' + LE + 'self str' + LE + '2s!' + LE + 'inh int,inh str,again' + LE + 'df 1 7' + LE + 'df 1 2' + LE + 'df a dt' + LE + 'df a b' + LE + 'oa int 3' + LE + 'oa str one' + LE + 'str field' + LE + 'int 5' + LE + 'both 6x' + LE + 'dbl 15' + LE + 'str chain2' + LE + 'int 8' + LE + 'put 1' + LE + 'put 2 5' + LE + 'put 3 3' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_OverloadedAccessors_OfInterfaceProperty;
const
  Src1 = '''
    program ov2;
    type
      IP = interface
        function Get(const K: string): Int; overload;
        function Get(I: Int): Int; overload;
        procedure Put(const K: string; V: Int); overload;
        procedure Put(I, V: Int); overload;
        function Name(I: Int): string; overload;
        function Name(): string; overload;
        property Items[I: Int]: Int read Get write Put; default;
        property Title: string read Name;
      end;
      TP = class(IP)
        function Get(const K: string): Int; overload;
        function Get(I: Int): Int; overload;
        procedure Put(const K: string; V: Int); overload;
        procedure Put(I, V: Int); overload;
        function Name(I: Int): string; overload;
        function Name(): string; overload;
      end;
    function TP.Get(const K: string): Int; begin Result := -1; end;
    function TP.Get(I: Int): Int; begin Result := I * 2; end;
    procedure TP.Put(const K: string; V: Int); begin WriteLn('put str'); end;
    procedure TP.Put(I, V: Int); begin WriteLn('put ', I, ' ', V); end;
    function TP.Name(I: Int): string; begin Result := 'wrong'; end;
    function TP.Name(): string; begin Result := 'title'; end;
    var X: IP;
    begin
      X := TP.Create();
      WriteLn(X.Items[4]); X.Items[3] := 9; X[5] := 6; WriteLn(X[7]);
      WriteLn(X.Title); WriteLn(X.Get('a')); X.Put('q', 1);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '8' + LE + 'put 3 9' + LE + 'put 5 6' + LE + '14' + LE + 'title' + LE + '-1' + LE + 'put str' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_OverloadedAccessor_Subscripted;
const
  Src1 = '''
    program ob1;
    uses Generics.Collections;
    type
      IX = interface
        function L(I: Byte): TList<string>; overload;
        function L(I: Int): TList<string>; overload;
        property Ls[I: Byte]: TList<string> read L;
      end;
      TX = class(IX)
        function L(I: Byte): TList<string>; overload;
        function L(I: Int): TList<string>; overload;
      end;
    function ML(const S: string): TList<string>; begin Result := TList<string>.Create(); Result.Add(S); end;
    function TX.L(I: Byte): TList<string>; begin Result := ML('byte'); end;
    function TX.L(I: Int): TList<string>; begin Result := ML('int'); end;
    var X: IX;
    begin
      X := TX.Create();
      WriteLn(X.Ls[1].Get(0), ' ', X.Ls[1][0]);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, 'byte byte' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_PropertyAccessor_HiddenByDescendant;
const
  Src1 = '''
    program F1;
    type
      TB = class
        function GX: Int; overload; virtual;
        function GN: Int; overload;
        procedure SX(V: Int); overload; virtual;
        property X: Int read GX write SX;
        property N: Int read GN;
      end;
      TK = class(TB)
        function GX(S: string): Int; overload; virtual;
        function GN(S: string): Int; overload; virtual;
        procedure SX(V: string); overload; virtual;
        procedure Go;
      end;
      TL = class(TK)
        function GX: Int; overload; override;
        procedure SX(V: Int); overload; override;
      end;
      TG<T> = class
        FV: T;
        function GV: T; overload; virtual;
        function GI(I: T): T; overload;
        property V: T read GV;
        property It[I: T]: T read GI; default;
      end;
      TGD = class(TG<Int>) function GV: Int; overload; override; end;
    function TB.GX: Int; begin Result := 1 end;
    function TB.GN: Int; begin Result := 2 end;
    procedure TB.SX(V: Int); begin WriteLn('sx', V) end;
    function TK.GX(S: string): Int; begin Result := 100 end;
    function TK.GN(S: string): Int; begin Result := 200 end;
    procedure TK.SX(V: string); begin WriteLn('bad') end;
    procedure TK.Go; begin WriteLn(X, N); X := 6; WriteLn(Self.X, Self.N) end;
    function TL.GX: Int; begin Result := 11 end;
    procedure TL.SX(V: Int); begin WriteLn('Lsx', V) end;
    function TG<T>.GV: T; begin Result := FV end;
    function TG<T>.GI(I: T): T; begin Result := I end;
    function TGD.GV: Int; begin Result := 33 end;
    var B: TB; K: TK; G: TG<Int>; S: TG<string>;
    begin
      B := TB.Create(); WriteLn(B.X, B.N); B.X := 3;
      K := TK.Create(); WriteLn(K.X, ' ', K.N); K.X := 4; K.Go();
      K := TL.Create(); WriteLn(K.X, ' ', K.N); K.X := 5; B := K; WriteLn(B.X); K.Go();
      G := TGD.Create(); WriteLn(G.V, G[7]); S := TG<string>.Create(); S.FV := 'q'; WriteLn(S.V, S['z']);
    end.
    ''';
  Src2 = '''
    program F4;
    type
      TB = class
        function GN: Int;
        procedure SN(V: Int);
        property N: Int read GN write SN;
      end;
      TK = class(TB)
        function GN(S: string): Int; overload; virtual;
        procedure SN(V: string); overload; virtual;
      end;
    function TB.GN: Int; begin Result := 2 end;
    procedure TB.SN(V: Int); begin WriteLn('set ', V) end;
    function TK.GN(S: string): Int; begin Result := 200 end;
    procedure TK.SN(V: string); begin WriteLn('bad') end;
    var K: TK;
    begin K := TK.Create(); WriteLn(K.N); K.N := 7 end.
    ''';
  Src3 = '''
    program f1s;
    type
      TB = class
        static var F: Int;
        static function GX(): Int;
        static procedure SX(V: Int);
        static property X: Int read GX write SX;
      end;
      TK = class(TB)
        static function GX(S: string): Int; overload;
        static procedure SX(V: string); overload;
      end;
    static function TB.GX(): Int; begin Result := TB.F + 1 end;
    static procedure TB.SX(V: Int); begin TB.F := V end;
    static function TK.GX(S: string): Int; begin Result := 100 end;
    static procedure TK.SX(V: string); begin WriteLn('bad') end;
    begin
      TK.X := 4; WriteLn(TK.X)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '12' + LE + 'sx3' + LE + '1 2' + LE + 'sx4' + LE + '12' + LE + 'sx6' + LE + '12' + LE + '11 2' + LE + 'Lsx5' + LE + '11' + LE + '112' + LE + 'Lsx6' + LE + '112' + LE + '337' + LE + 'qz' + LE, 0);
  AssertRunsOnAll(Src2, '2' + LE + 'set 7' + LE, 0);
  AssertRunsOnAll(Src3, '5' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_PropertyAccessor_MarkedOverload;
const
  Src1 = '''
    program E1;
    type
      TA = class public function GI(I: Int): Int; overload; virtual; property It[I: Int]: Int read GI; end;
    function TA.GI(I: Int): Int; begin Result := 70 end;
    begin WriteLn(TA.Create().It[1]) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '70' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_LocalInterface_HidesOuterType;
const
  Src1 = '''
    program L4;
    uses Generics.Collections;
    type TS = record A, B, C: Int64; end;
      IG<T> = interface function F(A: T): T; function L: TList<T>; end;
    procedure Loc;
    type
      TS = record X: Byte; end;
      TE = (ea, eb);
      IL = interface function R: TS; function E: TE; function LL: TList<TS>; procedure P(const A: array of TS; B: TList<TE>); end;
      IM = interface(IL) function S: TS; end;
    var X: IL; Y: IM; G: IG<TS>; H: IG<TE>; S: TS; L: TList<TS>;
    begin
      if X <> nil then begin S := X.R(); L := X.LL(); S := L[0]; X.P([S], nil); if X.E() = eb then WriteLn('x') end;
      if Y <> nil then begin S := Y.R(); S := Y.S(); S := Y.LL()[0] end;
      if G <> nil then begin S := G.F(S); S := G.L()[0] end;
      if H <> nil then if H.F(ea) = eb then WriteLn('q');
      WriteLn('loc ', SizeOf(S))
    end;
    procedure Loc2;
    type IL = interface function R: TS; function LL: TList<TS>; end;
    var X: IL; S: TS;
    begin if X <> nil then begin S := X.R(); S := X.LL()[0] end; WriteLn('loc2 ', SizeOf(S)) end;
    begin Loc(); Loc2() end.
    ''';
  Src2 = '''
    program lgx;
    uses Generics.Collections;
    type TS = record A, B, C: Int64; end;
      IG<T> = interface function F(A: T): T; function L(): TList<T>; end;
    procedure Loc();
    type TS = record X: Byte; end;
    var G: IG<TS>; S: TS;
    begin
      S.X := 3;
      if G <> nil then begin S := G.F(S); S := G.L()[0] end;
      WriteLn('loc ', SizeOf(S))
    end;
    var G: IG<TS>; S: TS;
    begin
      Loc();
      if G <> nil then S := G.L()[0];
      WriteLn(SizeOf(S))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, 'loc 1' + LE + 'loc2 24' + LE, 0);
  AssertRunsOnAll(Src2, 'loc 1' + LE + '24' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_BasicDispatch;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcBasic, 'hello' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_MethodWithArgs;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcArgs, '42' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_PolymorphicThroughInterfaceVar;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcPolymorphic, '31' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ClassImplementsTwoInterfaces;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcTwoIntfs, '3' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_GlobalClassVar_ToInterfaceParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcGlobalToParam, 'I am thing' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_LocalClassVar_ToInterfaceParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcLocalToParam, 'I am thing' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ConstructorResult_ToInterfaceParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcCtorToParam, 'I am thing' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ProcInterfaceParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcProcParam, 'emit' + LE, 0);
end;

const
  { IDog = interface(IAnimal): a derived-interface value is assignable where
    the base interface is expected. }
  SrcDerivedToBaseVar = '''
    program P;
    type
      IAnimal = interface function Name: string; end;
      IDog = interface(IAnimal) function Bark: string; end;
      TDog = class(IDog)
        function Name: string; begin Result := 'Rex' end;
        function Bark: string; begin Result := 'woof' end;
      end;
    var d: IDog; a: IAnimal;
    begin
      d := TDog.Create;
      a := d;
      WriteLn(a.Name());
      d := nil; a := nil
    end.
    ''';

  SrcDerivedToBaseParam = '''
    program P;
    type
      IAnimal = interface function Name: string; end;
      IDog = interface(IAnimal) function Bark: string; end;
      TDog = class(IDog)
        function Name: string; begin Result := 'Rex' end;
        function Bark: string; begin Result := 'woof' end;
      end;
    function Describe(a: IAnimal): string;
    begin Result := 'Animal: ' + a.Name() end;
    var d: IDog;
    begin
      d := TDog.Create;
      WriteLn(Describe(d));
      d := nil
    end.
    ''';

  SrcThreeLevelChain = '''
    program P;
    type
      IA = interface function A: Int; end;
      IB = interface(IA) function B: Int; end;
      IC = interface(IB) function C: Int; end;
      TImpl = class(IC)
        function A: Int; begin Result := 1 end;
        function B: Int; begin Result := 2 end;
        function C: Int; begin Result := 3 end;
      end;
    var c: IC; a: IA;
    begin
      c := TImpl.Create;
      a := c;
      WriteLn(a.A());
      c := nil; a := nil
    end.
    ''';

procedure TE2EInterfaceTests.TestRun_DerivedInterface_ToBaseVar;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcDerivedToBaseVar, 'Rex' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_DerivedInterface_ToBaseParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcDerivedToBaseParam, 'Animal: Rex' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ThreeLevelInterfaceChain;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcThreeLevelChain, '1' + LE, 0);
end;

const
  { TDog implements IDog (derived); narrowing the INSTANCE directly to an
    IAnimal var/param needs the class to emit itab.TDog.IAnimal. }
  SrcClassImplDerivedToBaseVar = '''
    program P;
    type
      IAnimal = interface function Name: string; end;
      IDog = interface(IAnimal) function Bark: string; end;
      TDog = class(IDog)
        function Name: string; begin Result := 'Rex' end;
        function Bark: string; begin Result := 'woof' end;
      end;
    var a: IAnimal;
    begin
      a := TDog.Create;
      WriteLn(a.Name());
      a := nil
    end.
    ''';

  SrcClassImplDerivedToBaseParam = '''
    program P;
    type
      IAnimal = interface function Name: string; end;
      IDog = interface(IAnimal) function Bark: string; end;
      TDog = class(IDog)
        function Name: string; begin Result := 'Rex' end;
        function Bark: string; begin Result := 'woof' end;
      end;
    function Describe(a: IAnimal): string; begin Result := 'A:' + a.Name() end;
    begin
      WriteLn(Describe(TDog.Create))
    end.
    ''';

procedure TE2EInterfaceTests.TestRun_ClassImplDerived_ToBaseVar;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClassImplDerivedToBaseVar, 'Rex' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ClassImplDerived_ToBaseParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClassImplDerivedToBaseParam, 'A:Rex' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InheritedInterface_DescendantToVar;
const
  { TLoud inherits IGreeter from TPerson; assigning a TLoud to an IGreeter var
    must work and dispatch to TLoud's override (issue #130 bug3 — the repro). }
  Src = '''
    program P;
    type
      IGreeter = interface function Greet: string; end;
      TPerson = class(IGreeter) function Greet: string; virtual; end;
      TLoud   = class(TPerson)  function Greet: string; override; end;
    function TPerson.Greet: string; begin Result := 'hi' end;
    function TLoud.Greet: string;   begin Result := 'HI' end;
    var g: IGreeter;
    begin
      g := TPerson.Create; WriteLn(g.Greet());
      g := TLoud.Create;   WriteLn(g.Greet());
      g := nil
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'hi' + LE + 'HI' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InheritedInterface_OverrideAndInheritedMethod;
const
  { Three-level chain through an interface parameter: each level's itab must
    resolve overridden methods to the level's own body and NON-overridden
    methods to the inherited ancestor body (Who is never overridden). }
  Src = '''
    program P;
    type
      IGreeter = interface
        function Greet: string;
        function Who: string;
      end;
      TPerson = class(IGreeter)
        function Greet: string; virtual;
        function Who: string; virtual;
      end;
      TLoud     = class(TPerson) function Greet: string; override; end;
      TVeryLoud = class(TLoud)   function Greet: string; override; end;
    function TPerson.Greet: string; begin Result := 'hi' end;
    function TPerson.Who: string;   begin Result := 'person' end;
    function TLoud.Greet: string;     begin Result := 'HI' end;
    function TVeryLoud.Greet: string; begin Result := 'HI!!!' end;
    procedure Use(g: IGreeter);
    begin WriteLn(g.Greet(), ' / ', g.Who()) end;
    var per: TPerson; lou: TLoud; vl: TVeryLoud;
    begin
      per := TPerson.Create; Use(per); per.Free();
      lou := TLoud.Create;   Use(lou); lou.Free();
      vl := TVeryLoud.Create; Use(vl); vl.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'hi / person' + LE + 'HI / person' + LE + 'HI!!! / person' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InheritedInterface_NonVirtualMethod;
const
  { Regression (issue #130 bug3): a NON-virtual interface method inherited by a
    descendant.  A non-virtual method gets no vtable slot, so the itab method ref
    cannot be resolved via the vtable; the descendant's itab used to name
    $TDerived_Hello (which does not exist) instead of the declaring ancestor's
    $TBase_Hello, causing an "undefined symbol"/link error.  The earlier
    inherited-interface tests only exercised VIRTUAL methods, which DO have
    vtable slots, so this path went uncovered.  Both backends must now link+run. }
  Src = '''
    program P;
    type
      IBase = interface procedure Hello; end;
      TBase = class(IBase) procedure Hello; end;
      TDerived = class(TBase) end;
    procedure TBase.Hello; begin WriteLn('hello') end;
    procedure Use(g: IBase); begin g.Hello() end;
    var d: TDerived; i: IBase;
    begin
      d := TDerived.Create;
      i := d;        // assignment to interface
      i.Hello();
      Use(d);        // parameter passing
      d.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'hello' + LE + 'hello' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceMethod_ReturnsSretRecord;
const
  { TRect has a managed (string) field, so ClassifyRecordReturn => sret. }
  Src = '''
    program P;
    type
      TRect = record Name: string; N: Int; end;
      IShape = interface
        function MakeRect(AN: Int): TRect;
      end;
      TShape = class(IShape)
        function MakeRect(AN: Int): TRect;
      end;
    function TShape.MakeRect(AN: Int): TRect;
    begin
      Result.Name := 'r';
      Result.N := AN;
      WriteLn('callee ', AN)
    end;
    var
      M: IShape;
      R: TRect;
    begin
      M := TShape.Create();
      R := M.MakeRect(5);       { assigned sret record return }
      WriteLn('assigned ', R.N);
      M.MakeRect(7)             { discarded sret record return }
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'callee 5' + LE + 'assigned 5' + LE + 'callee 7' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceMethod_ReturnsRegisterRecord;
const
  { TPt is all-scalar, so ClassifyRecordReturn => a register-class return
    (no sret buffer); the itab dispatch must capture the register result. }
  Src = '''
    program P;
    type
      TPt = record X, Y: Int; end;
      IShape = interface
        function MakePt(AN: Int): TPt;
      end;
      TShape = class(IShape)
        function MakePt(AN: Int): TPt;
      end;
    function TShape.MakePt(AN: Int): TPt;
    begin
      Result.X := AN;
      Result.Y := AN * 2;
      WriteLn('callee ', AN)
    end;
    var
      M: IShape;
      R: TPt;
    begin
      M := TShape.Create();
      R := M.MakePt(5);         { assigned register-class record return }
      WriteLn('assigned ', R.X, ' ', R.Y);
      M.MakePt(9)               { discarded register-class record return }
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'callee 5' + LE + 'assigned 5 10' + LE + 'callee 9' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceMethod_RecordReturn_AllForms;
const
  Src = '''
    program P;
    type
      TRect = record Name: string; N: Int; end;
      TPt = record X, Y: Int; end;
      IShape = interface
        function MakeRect(AN: Int): TRect;
        function MakePt(AN: Int): TPt;
      end;
      TShape = class(IShape)
        function MakeRect(AN: Int): TRect;
        function MakePt(AN: Int): TPt;
      end;
      TUser = class
        FS: IShape;
        procedure Go();
      end;
    function TShape.MakeRect(AN: Int): TRect;
    begin
      Result.Name := 'r' + IntToStr(AN);
      Result.N := AN
    end;
    function TShape.MakePt(AN: Int): TPt;
    begin
      Result.X := AN;
      Result.Y := AN * 2
    end;
    procedure Show(const R: TRect);
    begin
      WriteLn('show ', R.Name, ' ', R.N)
    end;
    procedure TUser.Go();
    var R: TRect; Q: TPt;
    begin
      R := FS.MakeRect(3);
      Q := FS.MakePt(4);
      WriteLn(R.Name, ' ', Q.Y);
      FS.MakeRect(5);
      FS.MakePt(6)
    end;
    procedure ByVar(var S: IShape);
    var R: TRect;
    begin
      R := S.MakeRect(8);
      WriteLn(R.Name);
      S.MakeRect(9)
    end;
    var M: IShape; R: TRect; U: TUser;
    begin
      M := TShape.Create();
      R := M.MakeRect(1);
      R := M.MakeRect(2);
      WriteLn(R.Name, ' ', R.N);
      Show(M.MakeRect(7));
      U := TUser.Create();
      U.FS := M;
      U.Go();
      ByVar(M);
      U.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'r2 2' + LE + 'show r7 7' + LE + 'r3 8' + LE + 'r8' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EInterfaceTests.TestRun_InterfaceField_ValueReturn_InMethod;
const
  { CallField dispatches on the interface FIELD (FT.V()) inside a method;
    CallLocal copies the field into a method-LOCAL interface var first (L := FT)
    then dispatches on it.  Both are value-returning; on native they used to
    resolve the receiver via bogus bare _obj/_itab labels. }
  Src = '''
    program P;
    type
      IThing = interface function V: Int; end;
      TThing = class(IThing) function V: Int; begin Result := 42 end; end;
      THold = class
      private
        FT: IThing;
      public
        procedure SetT(t: IThing);
        function CallField: Int;
        function CallLocal: Int;
      end;
    procedure THold.SetT(t: IThing); begin FT := t end;
    function THold.CallField: Int; begin Result := FT.V() end;
    function THold.CallLocal: Int;
    var L: IThing;
    begin L := FT; Result := L.V() end;
    var H: THold; T: TThing;
    begin
      T := TThing.Create();
      H := THold.Create();
      H.SetT(T);
      WriteLn('CallField=', H.CallField());
      WriteLn('CallLocal=', H.CallLocal())
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'CallField=42' + LE + 'CallLocal=42' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceMethod_SixArgs_SpillsToStack;
const
  Src = '''
    program p;
    type
      ISink = interface
        function Take(const AName: string; AA, AB, AC, AD, AE: Int): Int;
      end;
      TSink = class(TObject, ISink)
      public
        function Take(const AName: string; AA, AB, AC, AD, AE: Int): Int;
      end;
    function TSink.Take(const AName: string; AA, AB, AC, AD, AE: Int): Int;
    begin
      Result := Length(AName) + AA + AB * 10 + AC * 100 + AD * 1000 + AE * 10000
    end;
    var S: ISink;
    begin
      S := TSink.Create();
      { 3 + 1 + 20 + 300 + 4000 + 50000 = 54324 }
      WriteLn(S.Take('abc', 1, 2, 3, 4, 5))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '54324' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceFieldMethod_SixArgs_SpillsToStack;
const
  Src = '''
    program p;
    type
      ISink = interface
        function Take(const AName: string; AA, AB, AC, AD, AE: Int): Int;
      end;
      TSink = class(TObject, ISink)
      public
        function Take(const AName: string; AA, AB, AC, AD, AE: Int): Int;
      end;
      THold = class
      private
        FS: ISink;
      public
        procedure Bind(s: ISink);
        function Call: Int;
      end;
    function TSink.Take(const AName: string; AA, AB, AC, AD, AE: Int): Int;
    begin
      Result := Length(AName) + AA + AB * 10 + AC * 100 + AD * 1000 + AE * 10000
    end;
    procedure THold.Bind(s: ISink); begin FS := s end;
    function THold.Call: Int;
    begin
      Result := FS.Take('abcd', 5, 4, 3, 2, 1)
    end;
    var H: THold;
    begin
      H := THold.Create();
      H.Bind(TSink.Create());
      { 4 + 5 + 40 + 300 + 2000 + 10000 = 12349 }
      WriteLn(H.Call())
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '12349' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_DiscardedIntfReturn_FiveArgs_SpillsToStack;
const
  { A DISCARDED interface-returning itab call uses the sret convention:
    %rdi = buffer, %rsi = Self, visible args from %rdx — so five args
    already need seven integer slots and must spill one. }
  Src = '''
    program p;
    type
      ISink = interface
        function Note(AA, AB, AC, AD, AE: Int): ISink;
      end;
      TSink = class(TObject, ISink)
      public
        function Note(AA, AB, AC, AD, AE: Int): ISink;
      end;
    function TSink.Note(AA, AB, AC, AD, AE: Int): ISink;
    begin
      WriteLn(AA + AB * 10 + AC * 100 + AD * 1000 + AE * 10000);
      Result := Self
    end;
    var S: ISink;
    begin
      S := TSink.Create();
      { statement position: the returned interface is discarded }
      S.Note(5, 4, 3, 2, 1)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '12345' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceMethod_FloatArg;
const
  Src = '''
    program p;
    type
      IC = interface
        function AddHalf(X: Float64): Float64;
      end;
      TC = class(TObject, IC)
      public
        function AddHalf(X: Float64): Float64;
      end;
    function TC.AddHalf(X: Float64): Float64;
    begin
      Result := X + 0.5
    end;
    var
      C: IC;
      V: Float64;
    begin
      C := TC.Create();
      V := 1.5;
      WriteLn(C.AddHalf(1.5) = 2.0);   { literal arg }
      WriteLn(C.AddHalf(V) = 2.0)      { variable arg }
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'True' + LE + 'True' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceMethod_MixedIntFloatArgs;
const
  { The float sits BETWEEN integer args: integer slots must keep consuming
    %rsi.. across it while the float takes %xmm0 (independent sequences). }
  Src = '''
    program p;
    type
      IM = interface
        function Mix(A: Int; X: Float64; B: Int): Int;
      end;
      TM = class(TObject, IM)
      public
        function Mix(A: Int; X: Float64; B: Int): Int;
      end;
    function TM.Mix(A: Int; X: Float64; B: Int): Int;
    begin
      Result := A * 100 + Trunc(X * 10.0) + B
    end;
    var M: IM;
    begin
      M := TM.Create();
      { 700 + 25 + 9 = 734 }
      WriteLn(M.Mix(7, 2.5, 9))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '734' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceMethod_FloatArgAndIntSpill;
const
  { Self + string + five Integers = 7 integer slots (one spills) while the
    Double rides in %xmm0 — spill relocation must skip the float slot. }
  Src = '''
    program p;
    type
      IS2 = interface
        function Take(const AName: string; AA, AB, AC, AD: Int;
                      X: Float64; AE: Int): Int;
      end;
      TS = class(TObject, IS2)
      public
        function Take(const AName: string; AA, AB, AC, AD: Int;
                      X: Float64; AE: Int): Int;
      end;
    function TS.Take(const AName: string; AA, AB, AC, AD: Int;
                     X: Float64; AE: Int): Int;
    begin
      Result := Length(AName) + AA + AB * 10 + AC * 100 + AD * 1000
        + Trunc(X) * 10000 + AE * 100000
    end;
    var S: IS2;
    begin
      S := TS.Create();
      { 3 + 1 + 20 + 300 + 4000 + 70000 + 500000 = 574324 }
      WriteLn(S.Take('abc', 1, 2, 3, 4, 7.0, 5))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '574324' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceFieldMethod_FloatArg;
const
  Src = '''
    program p;
    type
      IC = interface
        function Scale(X: Float64; N: Int): Float64;
      end;
      TC = class(TObject, IC)
      public
        function Scale(X: Float64; N: Int): Float64;
      end;
      THold = class
      private
        FC: IC;
      public
        procedure Bind(c: IC);
        function Call: Float64;
      end;
    function TC.Scale(X: Float64; N: Int): Float64;
    begin
      Result := X * N
    end;
    procedure THold.Bind(c: IC); begin FC := c end;
    function THold.Call: Float64;
    begin
      Result := FC.Scale(2.5, 4)
    end;
    var H: THold;
    begin
      H := THold.Create();
      H.Bind(TC.Create());
      WriteLn(H.Call() = 10.0)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'True' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_NestedProc_DispatchOnCapturedInterface;
const
  Src = '''
    program p;
    type
      IThing = interface
        function V: Int;
      end;
      TThing = class(TObject, IThing)
      public
        function V: Int;
      end;
    function TThing.V: Int;
    begin
      Result := 42
    end;
    procedure Run;
    var
      T: IThing;
      N: Int;
      procedure Inner;
      begin
        WriteLn(T.V());      { statement position }
        N := T.V() + 1       { expression position }
      end;
    begin
      T := TThing.Create();
      N := 0;
      Inner();
      WriteLn(N)
    end;
    begin
      Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '42' + LE + '43' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_NestedProc_PassesCapturedInterfaceOn;
const
  Src = '''
    program p;
    type
      IThing = interface
        function V: Int;
      end;
      TThing = class(TObject, IThing)
      public
        function V: Int;
      end;
    function TThing.V: Int;
    begin
      Result := 7
    end;
    procedure Show(AThing: IThing);
    begin
      WriteLn(AThing.V())
    end;
    procedure Run;
    var
      T: IThing;
      procedure Inner;
      begin
        Show(T)      { captured interface forwarded as an argument }
      end;
    begin
      T := TThing.Create();
      Inner()
    end;
    begin
      Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '7' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_AbstractInterfaceMethod_ConcreteOverride;
const Src = '''
    program P;
    type
      IShape = interface
        function Area: Int;
      end;
      TBase = class(TObject, IShape)
        function Area: Int; virtual; abstract;
      end;
      TSquare = class(TBase)
        Side: Int;
        function Area: Int; override;
      end;
    function TSquare.Area: Int;
    begin Result := Side * Side end;
    var
      S: TSquare;
      Sh: IShape;
    begin
      S := TSquare.Create();
      S.Side := 4;
      Sh := S;
      WriteLn(Sh.Area())
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { the abstract base's IShape itab slot points at the abort stub; the concrete
    TSquare's dispatches to its override — 4*4=16 }
  AssertRunsOnAll(Src, '16' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_DynArrayOfInterface_ElementRead;
const
  Src =
    '''
    program Prg;
    type
      IGreet = interface function Name: string; end;
      TGreet = class(IGreet) FName: string; function Name: string; begin Result := FName end; end;
    procedure Use(G: IGreet);
    begin WriteLn('arg=', G.Name()) end;
    var Arr: array of IGreet; X: IGreet; G: TGreet;
    begin
      SetLength(Arr, 3);
      G := TGreet.Create(); G.FName := 'aaa'; Arr[0] := G;
      G := TGreet.Create(); G.FName := 'bbb'; Arr[1] := G;
      G := TGreet.Create(); G.FName := 'ccc'; Arr[2] := G;
      WriteLn('recv=', Arr[1].Name());   { method receiver }
      X := Arr[2];                        { assignment source }
      WriteLn('assign=', X.Name());
      Use(Arr[0])                         { call argument }
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'recv=bbb' + LE + 'assign=ccc' + LE + 'arg=aaa' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceAssign_FromMethodResult;
const
  Src = '''
    program P;
    type
      IGreeter = interface
        function Greet: Int;
      end;
      THi = class(TObject, IGreeter)
        function Greet: Int;
        function GetSelf: IGreeter;
      end;
    function THi.Greet: Int; begin Result := 7 end;
    function THi.GetSelf: IGreeter; begin Result := Self end;
    var H: THi; G: IGreeter;
    begin
      H := THi.Create();
      G := H.GetSelf();
      WriteLn(G.Greet());
      G := nil;
      H.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '7' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ClassDowncastOfIntfElement_FieldWrite;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      IGreet = interface
        function Name(): string;
      end;
      TGreet = class(TObject, IGreet)
      public
        FName: string;
        function Name(): string;
      end;
    function TGreet.Name(): string;
    begin
      Result := FName
    end;
    var
      Arr: array of IGreet;
      SA: array[0..0] of IGreet;
    begin
      SetLength(Arr, 1);
      Arr[0] := TGreet.Create();
      TGreet(Arr[0]).FName := 'zzz';
      WriteLn(Arr[0].Name());
      SA[0] := TGreet.Create();
      TGreet(SA[0]).FName := 'yyy';
      WriteLn(SA[0].Name());
      WriteLn(TGreet(Arr[0]).FName)
    end.
    ''', 'zzz' + LE + 'yyy' + LE + 'zzz' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ClassDowncastOfIntf_IdentShapes;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      IGreet = interface
        function Name(): string;
      end;
      TGreet = class(TObject, IGreet)
      public
        FName: string;
        function Name(): string;
      end;
      THolder = class(TObject)
      public
        FI: IGreet;
        procedure Poke();
        function GetI(): IGreet;
      end;
    function TGreet.Name(): string;
    begin
      Result := FName
    end;
    procedure THolder.Poke();
    begin
      TGreet(FI).FName := 'self'
    end;
    function THolder.GetI(): IGreet;
    begin
      Result := FI
    end;
    var
      G: IGreet;
      H: THolder;
    function MakeI(): IGreet;
    begin
      Result := G
    end;
    procedure PokeVar(var I: IGreet);
    begin
      TGreet(I).FName := 'varparam'
    end;
    function MakeAndPoke(): IGreet;
    begin
      Result := TGreet.Create();
      TGreet(Result).FName := 'sretresult'
    end;
    procedure PokeCaptured();
    var
      I: IGreet;
      procedure Inner();
      begin
        TGreet(I).FName := 'captured'
      end;
    begin
      I := TGreet.Create();
      Inner();
      WriteLn(I.Name())
    end;
    begin
      H := THolder.Create();
      H.FI := TGreet.Create();
      H.Poke();
      WriteLn(H.FI.Name());
      G := TGreet.Create();
      PokeVar(G);
      WriteLn(G.Name());
      TGreet(MakeI()).FName := 'call';
      WriteLn(TGreet(MakeI()).FName);
      TGreet(H.GetI()).FName := 'mcall';
      WriteLn(H.FI.Name());
      WriteLn(MakeAndPoke().Name());
      PokeCaptured()
    end.
    ''', 'self' + LE + 'varparam' + LE + 'call' + LE + 'mcall' + LE +
         'sretresult' + LE + 'captured' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceElem_OfArrayField;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      IGreet = interface
        function Hi(): Int;
      end;
      TG = class(TObject, IGreet)
      public
        FN: Int;
        function Hi(): Int;
      end;
      THold = class
      public
        FArr: array of IGreet;
        FSt: array[0..1] of IGreet;
        function ProbeSelf(): Int;
      end;
    function TG.Hi(): Int;
    begin
      Result := FN
    end;
    function THold.ProbeSelf(): Int;
    begin
      Result := FArr[0].Hi()         { implicit-Self field element read }
    end;
    function Mk(N: Int): IGreet;
    var G: TG;
    begin
      G := TG.Create();
      G.FN := N;
      Result := G
    end;
    procedure TakeIntf(AG: IGreet);
    begin
      WriteLn(AG.Hi())
    end;
    var
      H: THold;
      G2: IGreet;
      GC: TG;
    function MkGrow(N: Int): IGreet;
    begin
      { reallocates the SAME dyn-array field the caller stores into }
      SetLength(H.FArr, 4);
      Result := Mk(N)
    end;
    begin
      H := THold.Create();
      SetLength(H.FArr, 2);
      H.FArr[0] := Mk(3);            { interface-call RHS store }
      GC := TG.Create();
      GC.FN := 9;
      H.FArr[1] := GC;               { class RHS store (obj + static itab) }
      H.FSt[0] := Mk(4);             { static-array field element store }
      WriteLn(H.FArr[0].Hi());       { method receiver }
      WriteLn(H.FArr[1].Hi());
      G2 := H.FArr[0];               { assignment RHS }
      WriteLn(G2.Hi());
      WriteLn(H.FSt[0].Hi());
      WriteLn(H.ProbeSelf());
      TakeIntf(H.FArr[0]);           { interface-param arg pass, dyn }
      TakeIntf(H.FSt[0]);            { interface-param arg pass, static }
      WriteLn(TG(H.FArr[0]).FN);     { class downcast of the element }
      if H.FArr[0] <> nil then       { nil compare reads the obj half }
        WriteLn('nn');
      H.FArr[0] := nil;
      if H.FArr[0] = nil then
        WriteLn('nil');
      H.FArr[1] := MkGrow(7);        { RHS reallocs the field mid-store —
                                       value-first ordering required }
      WriteLn(H.FArr[1].Hi())
    end.
    ''', '3' + LE + '9' + LE + '3' + LE + '4' + LE + '3' + LE +
         '3' + LE + '4' + LE + '3' + LE + 'nn' + LE + 'nil' + LE +
         '7' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceElem_OfNestedFieldChainArray;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      IGreet = interface
        function Hi(): Int;
      end;
      TG = class(TObject, IGreet)
      public
        FN: Int;
        function Hi(): Int;
      end;
      TInner = record
        Arr: array[0..1] of IGreet;
        DArr: array of IGreet;
      end;
      TOuter = record Tag: Int64; B: TInner; end;
    function TG.Hi(): Int;
    begin
      Result := FN
    end;
    function Mk(N: Int): IGreet;
    var G: TG;
    begin
      G := TG.Create();
      G.FN := N;
      Result := G
    end;
    var
      O: TOuter;
      G2: IGreet;
    begin
      O.Tag := 1;
      O.B.Arr[0] := Mk(42);          { nested-chain store }
      O.B.Arr[1] := Mk(7);
      WriteLn(O.B.Arr[0].Hi());      { nested-chain method receiver }
      G2 := O.B.Arr[1];              { nested-chain assignment RHS }
      WriteLn(G2.Hi());
      SetLength(O.B.DArr, 2);        { same shapes over a DYN array field —
                                       the chained-base arm's dyn and static
                                       exit conditions drifted independently }
      O.B.DArr[0] := Mk(11);
      O.B.DArr[1] := Mk(13);
      WriteLn(O.B.DArr[0].Hi());
      G2 := O.B.DArr[1];
      WriteLn(G2.Hi())
    end.
    ''', '42' + LE + '7' + LE + '11' + LE + '13' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceElem_ViaIndexedProperty_ToLocal;
begin
  { `V := List[I]` where the element type is an INTERFACE.  The existing
    interface-element arms all assume an element ADDRESS (static/dyn/open
    arrays, record fields), but an indexed property's getter returns the fat
    pair BY VALUE through sret, so this fell to the fail-loud else on both
    backends: QBE "Unsupported interface expression form ... TStringSubscript
    Expr", native "unsupported interface-field assignment RHS".  Reached by
    any TList<IFoo> — found porting tools/blaise-guard. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(
    '''
    program P;
    uses SysUtils, Generics.Collections;
    type
      IThing = interface
        function Name: string;
      end;
      TThing = class(IThing)
        FN: string;
        function Name: string;
      end;
    function TThing.Name: string; begin Result := FN end;
    var L: TList<IThing>; V: IThing; T: TThing;
    begin
      L := TList<IThing>.Create();
      T := TThing.Create(); T.FN := 'alpha';
      L.Add(T);
      V := L[0];
      WriteLn(V.Name())
    end.
    ''', 'alpha' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceElem_ViaIndexedProperty_ToResult;
begin
  { The same read as a function RESULT — a separate codegen path from the
    local-variable case (sret Result assignment vs interface field slot), so
    both need pinning. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(
    '''
    program P;
    uses SysUtils, Generics.Collections;
    type
      IThing = interface
        function Name: string;
      end;
      TThing = class(IThing)
        FN: string;
        function Name: string;
      end;
    function TThing.Name: string; begin Result := FN end;
    var GL: TList<IThing>;
    function Pick(I: Int): IThing;
    begin
      Result := GL[I]
    end;
    var T: TThing;
    begin
      GL := TList<IThing>.Create();
      T := TThing.Create(); T.FN := 'beta';
      GL.Add(T);
      WriteLn(Pick(0).Name())
    end.
    ''', 'beta' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_Interfaces_Combined;
const
  {
    Interfaces end to end, leak-checked: the (obj, itab) pair in locals,
    array elements and a record field (SizeOf 24 -- the pair is 16 bytes),
    dispatch through each; is / as / Supports (two- and three-argument);
    interface arguments from an identifier, an as-cast and a method
    parameter; property read and write; nil compares on a local and on an interface Result; an
    interface-returning method assigned and discarded; a record and an out
    string through itab dispatch; and release timing -- reassigning the last
    reference destroys at once, Obj := nil and D := nil release theirs at
    once, and scope exit releases the last one. }
  Src = '''
    program P;
    type
      TOpts = record
        A, B, C: Int;
        Name: string;
      end;
      IFoo = interface
        function GetVal: Int;
        function GetValue(): Int;
        procedure SetValue(AValue: Int);
        property Value: Int read GetValue write SetValue;
        procedure Configure(const O: TOpts);
        procedure Describe(out S: string);
        function Again: IFoo;
      end;
      IBar = interface
        function Bar: string;
      end;
      TFoo = class(TObject, IFoo)
        FVal: Int;
        Tag: string;
        constructor Create(const ATag: string; AVal: Int);
        destructor Destroy; override;
        function GetVal: Int;
        function GetValue(): Int;
        procedure SetValue(AValue: Int);
        procedure Configure(const O: TOpts);
        procedure Describe(out S: string);
        function Again: IFoo;
      end;
      TPlain = class
      end;
      TRec = record
        F: IFoo;
        Tag: Int;
      end;
      THelper = class
        procedure Use(I: IFoo);
      end;
    constructor TFoo.Create(const ATag: string; AVal: Int);
    begin
      Tag := ATag;
      FVal := AVal
    end;
    destructor TFoo.Destroy;
    begin
      WriteLn('destroy ', Tag);
      inherited Destroy()
    end;
    function TFoo.GetVal(): Int; begin Result := FVal end;
    function TFoo.GetValue(): Int; begin Result := FVal * 10 end;
    procedure TFoo.SetValue(AValue: Int); begin FVal := AValue end;
    procedure TFoo.Configure(const O: TOpts);
    begin
      FVal := O.A + O.B + O.C;
      Tag := Tag + '/' + O.Name
    end;
    procedure TFoo.Describe(out S: string);
    begin
      S := 'desc-' + Tag
    end;
    function TFoo.Again: IFoo; begin Result := Self end;
    procedure THelper.Use(I: IFoo);
    begin
      WriteLn('helper ', I.GetVal())
    end;
    procedure UseIntf(I: IFoo);
    begin
      WriteLn('use ', I.GetVal())
    end;
    function MaybeFoo(Make: Boolean): IFoo;
    begin
      if Make then Result := TFoo.Create('m', 4);
      if Result = nil then WriteLn('result nil') else WriteLn('result set')
    end;
    procedure Run;
    var
      F, G, W: IFoo; D: IFoo; Arr: array[0..1] of IFoo; Obj, Pl: TObject;
      R: TRec; H: THelper; O: TOpts; S: string; B: Boolean;
    begin
      F := TFoo.Create('a', 1);
      WriteLn(F.GetVal());
      Arr[0] := F;
      Arr[1] := TFoo.Create('b', 2);
      WriteLn(Arr[1].GetVal(), ' ', Arr[0].GetVal());
      G := Arr[1];
      Arr[1] := nil;
      WriteLn('g ', G.GetVal());
      Obj := TFoo.Create('c', 3);
      Pl := TPlain.Create();
      WriteLn(Obj is IFoo, ' ', Pl is IFoo, ' ', Supports(Obj, IFoo), ' ', Supports(Pl, IFoo));
      B := Supports(Obj, IFoo, W);
      WriteLn(B, ' ', W.GetVal());
      UseIntf(Obj as IFoo);
      UseIntf(F);
      H := THelper.Create();
      H.Use(G);
      R.F := F;
      R.Tag := 5;
      WriteLn(SizeOf(TRec), ' ', R.Tag, ' ', R.F.GetVal());
      F.Value := 13;
      WriteLn(F.Value);
      if D = nil then WriteLn('local nil');
      D := MaybeFoo(False);
      D := MaybeFoo(True);
      W := F.Again();
      WriteLn('again ', W.GetVal());
      F.Again();
      O.A := 1; O.B := 2; O.C := 3; O.Name := 'cfg';
      G.Configure(O);
      G.Describe(S);
      WriteLn(G.GetVal(), ' ', S);
      G := F;
      WriteLn('reassigned');
      H.Free();
      Pl.Free();
      Obj := nil;
      D := nil
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1' + LE +
    '2 1' + LE +
    'g 2' + LE +
    'True False True False' + LE +
    'True 3' + LE +
    'use 3' + LE +
    'use 1' + LE +
    'helper 2' + LE +
    '24 5 1' + LE +
    '130' + LE +
    'local nil' + LE +
    'result nil' + LE +
    'result set' + LE +
    'again 13' + LE +
    '6 desc-b/cfg' + LE +
    'destroy b/cfg' + LE +
    'reassigned' + LE +
    'destroy c' + LE +
    'destroy m' + LE +
    'destroy a' + LE +
    'done' + LE, 0);
  AssertLeakFreeOnAll(Src, 'reassigned');
end;

procedure TE2EInterfaceTests.TestRun_InterfaceProperty_ThroughRecordField;
const
  {
    An interface property read through a record field (R.F.Value) dispatches
    the getter through the field's itab, like a method call through the same
    chain.  The semantic pass used to reject it ("requires a record or class
    base, got 'IFoo'").  Native only: the QBE backend, due for removal, does
    not support the chained receiver. }
  Src = '''
    program P;
    type
      IFoo = interface
        function GetValue(): Int;
        procedure SetValue(AValue: Int);
        property Value: Int read GetValue write SetValue;
      end;
      TFoo = class(TObject, IFoo)
        FVal: Int;
        function GetValue(): Int;
        procedure SetValue(AValue: Int);
      end;
      TRec = record
        F: IFoo;
        Tag: Int;
      end;
      THolder = class
        R: TRec;
      end;
    function TFoo.GetValue(): Int; begin Result := FVal * 10 end;
    procedure TFoo.SetValue(AValue: Int); begin FVal := AValue end;
    var R: TRec; H: THolder;
    begin
      R.F := TFoo.Create();
      R.F.SetValue(4);
      WriteLn(R.F.Value);
      H := THolder.Create();
      H.R.F := R.F;
      H.R.F.SetValue(7);
      WriteLn(H.R.F.Value, ' ', R.F.Value);
      H.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '40' + LE +
    '70 70' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceProperty_EveryKind;
const
  Src = '''
    program P;
    type
      IV = interface
        function GetN(I: Int): Int;
        procedure SetN(I: Int; V: Int);
        function GetD(I: Int): Float64;
        procedure SetD(I: Int; V: Float64);
        function GetS(): Float32;
        procedure SetS(V: Float32);
        function GetR(): Float64;
        procedure SetR(V: Float64);
        function GetT(const K: string): string;
        procedure SetT(const K: string; const V: string);
        property Ns[I: Int]: Int read GetN write SetN;
        property Ds[I: Int]: Float64 read GetD write SetD;
        property S: Float32 read GetS write SetS;
        property R: Float64 read GetR write SetR;
        property Ts[const K: string]: string read GetT write SetT;
      end;
      TV = class(TObject, IV)
        FN: array[0..3] of Int;
        FD: array[0..3] of Float64;
        FS: Float32;
        FR: Float64;
        FT: string;
        function GetN(I: Int): Int;
        procedure SetN(I: Int; V: Int);
        function GetD(I: Int): Float64;
        procedure SetD(I: Int; V: Float64);
        function GetS(): Float32;
        procedure SetS(V: Float32);
        function GetR(): Float64;
        procedure SetR(V: Float64);
        function GetT(const K: string): string;
        procedure SetT(const K: string; const V: string);
      end;
      THolder = class
        F: IV;
      end;
    function TV.GetN(I: Int): Int; begin Result := FN[I]; end;
    procedure TV.SetN(I: Int; V: Int); begin FN[I] := V; end;
    function TV.GetD(I: Int): Float64; begin Result := FD[I]; end;
    procedure TV.SetD(I: Int; V: Float64); begin FD[I] := V; end;
    function TV.GetS(): Float32; begin Result := FS; end;
    procedure TV.SetS(V: Float32); begin FS := V; end;
    function TV.GetR(): Float64; begin Result := FR; end;
    procedure TV.SetR(V: Float64); begin FR := V; end;
    function TV.GetT(const K: string): string; begin Result := K + '=' + FT; end;
    procedure TV.SetT(const K: string; const V: string); begin FT := K + V; end;
    var X: IV; H: THolder; I: Int;
    begin
      X := TV.Create();
      X.Ns[1] := 7;
      I := 2;
      X.Ns[I] := X.Ns[1] * 3;
      X.Ds[3] := 2.25;
      X.S := 1.5;
      X.R := X.Ds[3] * 2;
      X.Ts['k'] := 'v';
      WriteLn(X.Ns[1], ' ', X.Ns[I], ' ', X.Ds[3]:0:2, ' ', X.S:0:2, ' ',
        X.R:0:2, ' ', X.Ts['a']);
      H := THolder.Create();
      H.F := X;
      H.F.Ds[0] := H.F.R + 1;
      WriteLn(H.F.Ds[0]:0:2, ' ', H.F.Ns[2], ' ', X.Ds[0]:0:2);
      H.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '7 21 2.25 1.50 4.50 a=kv' + LE +
    '5.50 21 5.50' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfCall_ArgsByDeclaredParams;
const
  Src = '''
    program i1;
    type
      IG = interface
        function Scale(D: Float64; N: Int): Float64;
        function Half(S: Float32): Float32;
        function Many(A, B, C, D, E, F, G, H: Int; I: Int64; J: Int64): Int64;
        function Floats(A, B, C, D, E, F, G, H, I, J: Float64): Float64;
        procedure Txt(const S: string; N: Int);
      end;
      TG = class(TObject, IG)
        function Scale(D: Float64; N: Int): Float64;
        function Half(S: Float32): Float32;
        function Many(A, B, C, D, E, F, G, H: Int; I: Int64; J: Int64): Int64;
        function Floats(A, B, C, D, E, F, G, H, I, J: Float64): Float64;
        procedure Txt(const S: string; N: Int);
      end;
    function TG.Scale(D: Float64; N: Int): Float64; begin Result := D * N end;
    function TG.Half(S: Float32): Float32; begin Result := S / 2 end;
    function TG.Many(A, B, C, D, E, F, G, H: Int; I: Int64; J: Int64): Int64;
    begin Result := A + B + C + D + E + F + G + H + I * 1000 + J * 100000 end;
    function TG.Floats(A, B, C, D, E, F, G, H, I, J: Float64): Float64;
    begin Result := A + I * 100 + J * 1000 end;
    procedure TG.Txt(const S: string; N: Int); begin WriteLn(S, N) end;
    var G: IG; D: Float64;
    begin
      G := TG.Create();
      WriteLn(Trunc(G.Scale(2, 4)));
      D := 3.0;
      WriteLn(Trunc(G.Half(D) * 10));
      WriteLn(G.Many(1, 2, 3, 4, 5, 6, 7, 8, 9, 7));
      WriteLn(Trunc(G.Floats(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)));
      G.Txt('n=', 5);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '8' + LE + '15' + LE + '709036' + LE + '10901' + LE +
    'n=5' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfRecordReturn_FloatArgs_AllReceivers;
const
  Src = '''
    program i3;
    type
      TP = record X, Y, Z: Int64; end;
      IG = interface
        function Mk(D: Float64; N: Int): TP;
        function Other: IG;
      end;
      TG = class(TObject, IG)
        function Mk(D: Float64; N: Int): TP;
        function Other: IG;
      end;
      THolder = class
        F: IG;
        procedure Run;
      end;
    function TG.Mk(D: Float64; N: Int): TP; begin Result.X := Trunc(D * 10); Result.Y := N; Result.Z := 3 end;
    function TG.Other: IG; begin Result := Self end;
    procedure THolder.Run;
    var P: TP;
    begin P := F.Mk(2.5, 7); WriteLn(P.X, ' ', P.Y, ' ', P.Z) end;
    var G: IG; P: TP; H: THolder;
    begin
      G := TG.Create();
      P := G.Mk(1.5, 4); WriteLn(P.X, ' ', P.Y, ' ', P.Z);
      P := G.Mk(2, 5); WriteLn(P.X, ' ', P.Y, ' ', P.Z);
      WriteLn(G.Mk(3.5, 6).X);
      P := G.Other().Mk(4.5, 8); WriteLn(P.X, ' ', P.Y);
      H := THolder.Create(); H.F := G; H.Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '15 4 3' + LE + '20 5 3' + LE + '35' + LE + '45 8' + LE +
    '25 7 3' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ProgramGlobals_ReachedOnlyThroughVarArg;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      IGreet = interface
        function Hi(): string;
      end;
      TGreet = class(IGreet)
        function Hi(): string;
      end;
      TA = class end;
      TB = class(TA) end;
      TAClass = class of TA;
    function TGreet.Hi(): string; begin Result := 'hi' end;
    var
      G: IGreet;
      M: TAClass;
    procedure Fill(var X: IGreet); begin X := TGreet.Create() end;
    procedure Pick(var X: TAClass); begin X := TB end;
    begin
      Fill(G);
      WriteLn(G.Hi());
      Pick(M);
      WriteLn(M = TB)
    end.
    ''', 'hi' + LE + 'True' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceFromGettersAndStaticMembers;
const
  Src = '''
    program f;
    type
      TPt = record X, Y: Int; end;
      TBig = record A, B, C: Int64; S: string; end;
      TBFn = reference to function(A: Int): Int;
      IThing = interface
        function Name(): string;
        function GetNext(): IThing;
        function GetPos(): TPt;
        function GetBig(): TBig;
        function GetFn(): TBFn;
        property Next: IThing read GetNext;
        property Pos: TPt read GetPos;
        property Big: TBig read GetBig;
        property Fn: TBFn read GetFn;
      end;
      TThing = class(TObject, IThing)
        FN: string;
        constructor Create(const N: string);
        function Name(): string;
        function GetNext(): IThing;
        function GetPos(): TPt;
        function GetBig(): TBig;
        function GetFn(): TBFn;
      end;
      TC = class
      public static var
        SI: IThing;
      public
        T: IThing;
        function GetT(): IThing;
        static function GetST(): IThing;
        function GetFn(): TBFn;
        procedure Run();
        property PT: IThing read GetT;
        property PF: TBFn read GetFn;
        static property ST: IThing read GetST;
      end;
    constructor TThing.Create(const N: string); begin FN := N; end;
    function TThing.Name(): string; begin Result := FN; end;
    function TThing.GetNext(): IThing; begin Result := TThing.Create(FN + '+'); end;
    function TThing.GetPos(): TPt; begin Result.X := Length(FN); Result.Y := 5; end;
    function TThing.GetBig(): TBig; begin Result.C := 77; Result.S := FN + '!'; end;
    function TThing.GetFn(): TBFn; begin Result := function(A: Int): Int begin Result := A * 3; end; end;
    function TC.GetT(): IThing; begin Result := T; end;
    static function TC.GetST(): IThing; begin Result := TThing.Create('st'); end;
    function TC.GetFn(): TBFn; begin Result := function(A: Int): Int begin Result := A + 100; end; end;
    procedure TC.Run();
    var I: IThing;
    begin
      WriteLn('a ', PT.Name());
      WriteLn('b ', Self.PT.Name());
      I := PT;
      WriteLn('c ', I.Name());
      if PT <> nil then WriteLn('d nonnil');
      WriteLn('e ', GetFn()(1));
    end;
    procedure Show(const I: IThing); begin WriteLn('show ', I.Name()); end;
    var C: TC; I, J: IThing; P: TPt; B: TBig; Fv: TBFn;
    begin
      C := TC.Create();
      C.T := TThing.Create('thing');
      C.Run();
      WriteLn('f ', C.PT.Name());
      I := C.PT;
      WriteLn('g ', I.Name());
      Show(C.PT);
      WriteLn('h ', I.Next.Name());
      J := I.Next;
      WriteLn('i ', J.Next.Next.Name());
      Show(I.Next);
      WriteLn('j ', I.Pos.X, ' ', I.Pos.Y);
      P := I.Pos;
      WriteLn('k ', P.X);
      WriteLn('l ', I.Big.S, ' ', I.Big.C);
      B := I.Big;
      WriteLn('m ', B.S);
      Fv := I.Fn;
      WriteLn('o ', Fv(5));
      Fv := C.PF;
      WriteLn('p ', Fv(5));
      TC.SI := TThing.Create('si');
      WriteLn('q ', TC.SI.Name());
      I := TC.SI;
      WriteLn('r ', I.Name());
      WriteLn('s ', TC.ST.Name());
      I := TC.ST;
      WriteLn('t ', I.Name());
      Show(TC.ST);
      Show(TC.SI);
      if I.Next <> nil then WriteLn('u nonnil');
      WriteLn('v ', I.Next.Next.Name(), ' ', TC.ST.Name());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'a thing' + LineEnding +
    'b thing' + LineEnding +
    'c thing' + LineEnding +
    'd nonnil' + LineEnding +
    'e 101' + LineEnding +
    'f thing' + LineEnding +
    'g thing' + LineEnding +
    'show thing' + LineEnding +
    'h thing+' + LineEnding +
    'i thing+++' + LineEnding +
    'show thing+' + LineEnding +
    'j 5 5' + LineEnding +
    'k 5' + LineEnding +
    'l thing! 77' + LineEnding +
    'm thing!' + LineEnding +
    'o 15' + LineEnding +
    'p 105' + LineEnding +
    'q si' + LineEnding +
    'r si' + LineEnding +
    's st' + LineEnding +
    't st' + LineEnding +
    'show st' + LineEnding +
    'show si' + LineEnding +
    'u nonnil' + LineEnding +
    'v st++ st' + LineEnding, 0);
end;

procedure TE2EInterfaceTests.TestRun_ClassCastOfInterfaceCall_ReleasesTheCallRef;
const
  Src = '''
    program P;
    type
      IGreet = interface
        function Hi: Int;
      end;
      TGreet = class(TObject, IGreet)
        N: Int;
        S: string;
        function Hi: Int;
        procedure Bump;
        destructor Destroy; override;
      end;
    function TGreet.Hi: Int;
    begin
      Result := N;
    end;
    procedure TGreet.Bump;
    begin
      N := N + 1;
    end;
    destructor TGreet.Destroy;
    begin
      WriteLn('gone');
      inherited Destroy();
    end;
    var G: IGreet;
    function MakeI(): IGreet;
    begin
      Result := G;
    end;
    procedure Run;
    begin
      G := TGreet.Create();
      TGreet(MakeI()).N := 5;
      WriteLn(TGreet(MakeI()).N);
      TGreet(MakeI()).S := 'x';
      WriteLn(TGreet(MakeI()).S, TGreet(MakeI()).Hi());
      TGreet(MakeI()).Bump();
      WriteLn(G.Hi());
      G := nil;
      WriteLn('after nil');
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { every cast use leaked one reference to G's object, so G := nil never
    freed it (BUG-20261009-cast-of-owned-intf-call-leaks): 'gone' must come
    before 'after nil' }
  AssertRunsOnAll(Src,
    '5' + LE + 'x5' + LE + '6' + LE + 'gone' + LE + 'after nil' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfAndMetaclassFieldOfCallResult;
const
  Src = '''
    program P;
    type
      IThing = interface
        function Name(): string;
      end;
      TThing = class(TObject, IThing)
        N: string;
        function Name(): string;
        destructor Destroy(); override;
      end;
      TA = class end;
      TAC = class of TA;
      TObj = class
        FI: IThing;
        FC: TAC;
        destructor Destroy(); override;
      end;
    function TThing.Name(): string;
    begin
      Result := N
    end;
    destructor TThing.Destroy();
    begin
      WriteLn('thing gone');
      inherited Destroy()
    end;
    destructor TObj.Destroy();
    begin
      WriteLn('obj gone');
      inherited Destroy()
    end;
    function MkObj(): TObj;
    var T: TThing;
    begin
      Result := TObj.Create();
      T := TThing.Create();
      T.N := 'tn';
      Result.FI := T;
      Result.FC := TA
    end;
    var
      I: IThing;
      C: TAC;
    begin
      I := MkObj().FI;
      WriteLn(I.Name());
      C := MkObj().FC;
      WriteLn(C = TA);
      WriteLn(MkObj().FI <> nil, MkObj().FC = TA);
      I := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'obj gone' + LE + 'tn' + LE + 'obj gone' + LE + 'thing gone' + LE +
    'True' + LE + 'TrueTrue' + LE + 'obj gone' + LE + 'thing gone' + LE +
    'obj gone' + LE + 'thing gone' + LE + 'thing gone' + LE + 'end' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ProcFieldCall_AggregateResult;
const
  Src = '''
    program P;
    type
      IThing = interface
        function N(): Int;
      end;
      TThing = class(TObject, IThing)
        FN: Int;
        function N(): Int;
        destructor Destroy(); override;
      end;
      TBig = record A, B, C: Int64; end;
      TIFac = function(): IThing of object;
      TRFac = function(): TBig of object;
      THold = class
        FI: TIFac;
        FR: TRFac;
        FKeep: IThing;
        Count: Int;
        function MakeI(): IThing;
        function MakeR(): TBig;
        function Again(): IThing;
        procedure Run();
      end;
    function TThing.N(): Int;
    begin
      Result := FN
    end;
    destructor TThing.Destroy();
    begin
      WriteLn('gone ', FN);
      inherited Destroy()
    end;
    function THold.MakeI(): IThing;
    var T: TThing;
    begin
      Count := Count + 1;
      T := TThing.Create();
      T.FN := Count;
      Result := T
    end;
    function THold.MakeR(): TBig;
    begin
      Result.A := 1;
      Result.B := 2;
      Result.C := 3
    end;
    function THold.Again(): IThing;
    begin
      Result := FI()
    end;
    procedure Show(const I: IThing);
    begin
      WriteLn('show ', I.N())
    end;
    procedure THold.Run();
    var I: IThing; R: TBig; K: Int;
    begin
      I := FI();
      WriteLn('self local ', I.N());
      FKeep := FI();
      WriteLn('self field ', FKeep.N());
      Show(FI());
      K := FI().N();
      WriteLn('self recv ', K);
      R := FR();
      WriteLn('self rec ', R.A + R.B + R.C, ' ', FR().C)
    end;
    var
      H: THold;
      I: IThing;
      R: TBig;
      K: Int;
    begin
      H := THold.Create();
      H.FI := @H.MakeI;
      H.FR := @H.MakeR;
      I := H.FI();
      WriteLn('local ', I.N());
      Show(H.FI());
      K := H.FI().N();
      WriteLn('recv ', K);
      I := H.Again();
      WriteLn('result ', I.N());
      R := H.FR();
      WriteLn('rec ', R.A + R.B + R.C, ' ', H.FR().B);
      I := nil;
      H.Run();
      H.FKeep := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { every transient result is released at its statement's end: each object
    is gone before the next line prints }
  AssertRunsOnAll(Src,
    'local 1' + LE +
    'show 2' + LE + 'gone 2' + LE +
    'gone 3' + LE + 'recv 3' + LE +
    'gone 1' + LE + 'result 4' + LE +
    'rec 6 2' + LE +
    'gone 4' + LE +
    'self local 5' + LE +
    'self field 6' + LE +
    'show 7' + LE + 'gone 7' + LE +
    'gone 8' + LE + 'self recv 8' + LE +
    'self rec 6 3' + LE +
    'gone 5' + LE +
    'gone 6' + LE +
    'end' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ProcFieldCall_AggregateResult_DiscardedAndRepeated;
const
  Src = '''
    program P;
    type
      IThing = interface
        function N(): Int;
      end;
      TThing = class(TObject, IThing)
        FN: Int;
        function N(): Int;
        destructor Destroy(); override;
      end;
      TBig = record A, B, C: Int64; S: string; end;
      TIFac = function(): IThing of object;
      TRFac = function(): TBig of object;
      THold = class
        FI: TIFac;
        FR: TRFac;
        Count: Int;
        function MakeI(): IThing;
        function MakeR(): TBig;
        procedure Run();
      end;
    function TThing.N(): Int; begin Result := FN end;
    destructor TThing.Destroy(); begin WriteLn('gone ', FN); inherited Destroy() end;
    function THold.MakeI(): IThing;
    var T: TThing;
    begin Count := Count + 1; T := TThing.Create(); T.FN := Count; Result := T end;
    function THold.MakeR(): TBig;
    begin Result.A := 1; Result.B := 2; Result.C := 3; Result.S := 'x' + IntToStr(Count) end;
    procedure THold.Run();
    var K, Sum: Int;
    begin
      FI();
      Sum := 0;
      for K := 1 to 3 do Sum := Sum + FI().N();
      WriteLn('self sum ', Sum);
      FR();
      WriteLn(FR().S)
    end;
    var H: THold; K, Sum: Int; R: TBig;
    begin
      H := THold.Create(); H.FI := @H.MakeI; H.FR := @H.MakeR;
      H.FI();
      Sum := 0;
      for K := 1 to 3 do Sum := Sum + H.FI().N();
      WriteLn('sum ', Sum);
      WriteLn(Assigned(H.FI()));
      H.FR();
      R := H.FR(); WriteLn(R.S, ' ', R.A + R.C);
      H.Run();
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { a discarded result is released, and a call repeated in a loop hands the
    callee a clean result buffer each time (the callee releases what the
    buffer holds when it assigns Result) }
  AssertRunsOnAll(Src,
    'gone 1' + LE + 'gone 2' + LE + 'gone 3' + LE + 'gone 4' + LE +
    'sum 9' + LE + 'True' + LE + 'gone 5' + LE + 'x5 4' + LE +
    'gone 6' + LE + 'gone 7' + LE + 'gone 8' + LE + 'gone 9' + LE +
    'self sum 24' + LE + 'x9' + LE + 'end' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_AsCast_IntoEveryConsumer;
const
  Src = '''
    program P;
    uses sysutils;
    type
      IThing = interface
        function N(): Int;
      end;
      TThing = class(TObject, IThing)
        FN: Int;
        function N(): Int;
        destructor Destroy(); override;
      end;
      TPlain = class end;
      THold = class
        FS: IThing;
        procedure SetFrom(O: TObject);
        function Get(O: TObject): IThing;
      end;
    function TThing.N(): Int; begin Result := FN end;
    destructor TThing.Destroy(); begin WriteLn('gone ', FN); inherited Destroy() end;
    function Make(AN: Int): TObject;
    var T: TThing;
    begin T := TThing.Create(); T.FN := AN; Result := T end;
    procedure THold.SetFrom(O: TObject); begin FS := O as IThing end;
    function THold.Get(O: TObject): IThing; begin Result := O as IThing end;
    procedure ByVar(O: TObject; var X: IThing); begin X := O as IThing end;
    procedure ByOut(O: TObject; out X: IThing); begin X := O as IThing end;
    procedure Show(const X: IThing); begin WriteLn('show ', X.N()) end;
    var
      O: TObject; H: THold; I: IThing; A: array of IThing; K: Int;
    begin
      O := Make(1);
      H := THold.Create();
      H.SetFrom(O); WriteLn('field ', H.FS.N());
      ByVar(O, I); WriteLn('var ', I.N());
      I := nil; ByOut(O, I); WriteLn('out ', I.N());
      I := H.Get(O); WriteLn('result ', I.N());
      SetLength(A, 1); A[0] := O as IThing; WriteLn('elem ', A[0].N());
      Show(O as IThing);
      K := (O as IThing).N(); WriteLn('recv ', K);
      H.FS := Make(2) as IThing; WriteLn('owned ', H.FS.N());
      Show(Make(3) as IThing);
      try
        Show(TPlain.Create() as IThing);
        WriteLn('no raise')
      except
        on E: EInvalidCast do WriteLn('invalid cast')
      end;
      H.FS := nil; I := nil; SetLength(A, 0); O := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'field 1' + LE + 'var 1' + LE + 'out 1' + LE + 'result 1' + LE +
    'elem 1' + LE + 'show 1' + LE + 'recv 1' + LE + 'owned 2' + LE +
    'show 3' + LE + 'gone 3' + LE + 'invalid cast' + LE +
    'gone 2' + LE + 'gone 1' + LE + 'end' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InPlaceIntfSources_IntoEveryConsumer;
const
  Src = '''
    program Q;
    type
      IThing = interface
        function N(): Int;
        procedure Take(const X: IThing);
      end;
      TThing = class(TObject, IThing)
        FN: Int;
        function N(): Int;
        procedure Take(const X: IThing);
        destructor Destroy(); override;
      end;
      PThing = ^IThing;
      THold = class
        FS: IThing;
        FArr: array[0..1] of IThing;
        function First(): IThing;
        procedure Run(var V: IThing; out W: IThing);
      end;
    var Sum: Int;
    function TThing.N(): Int; begin Result := FN end;
    procedure TThing.Take(const X: IThing); begin Sum := Sum + X.N() end;
    destructor TThing.Destroy(); begin WriteLn('gone ', FN); inherited Destroy() end;
    function Mk(AN: Int): IThing;
    var T: TThing;
    begin T := TThing.Create(); T.FN := AN; Result := T end;
    procedure Take(const X: IThing); begin Sum := Sum + X.N() end;
    procedure Many(A, B, C, D, E: Int; X, Y, Z: IThing);
    begin Sum := Sum + A + B + C + D + E + X.N() + Y.N() + Z.N() end;
    type TMany = procedure(A, B, C, D, E: Int; X, Y, Z: IThing);
    function THold.First(): IThing; begin Result := FArr[0] end;
    procedure THold.Run(var V: IThing; out W: IThing);
    var IT: IThing;
    begin
      FS := FArr[1];
      V := FArr[0];
      W := FArr[1];
      IT := FArr[0];
      IT.Take(FArr[1]);
      Take(FArr[0])
    end;
    var
      H: THold; G: array of IThing; P: PThing; A, B, IT, L: IThing; F: TMany;
      T: TThing;
    begin
      H := THold.Create();
      H.FArr[0] := Mk(1); H.FArr[1] := Mk(2);
      SetLength(G, 2); G[0] := Mk(3); P := @G[0];
      L := H.First(); WriteLn('result ', L.N());
      H.Run(A, B); WriteLn('run ', A.N(), ' ', B.N(), ' ', H.FS.N(), ' ', Sum);
      H.FS := G[0]; WriteLn('dyn field ', H.FS.N());
      H.FS := P^; WriteLn('deref field ', H.FS.N());
      G[1] := P^; WriteLn('deref elem ', G[1].N());
      IT := H.FArr[0];
      Sum := 0; IT.Take(G[0]); IT.Take(P^); Take(P^); WriteLn('args ', Sum);
      T := TThing.Create(); T.FN := 4; F := @Many;
      Sum := 0; Many(0, 0, 0, 0, 0, T, H.FArr[1], G[0]); WriteLn('spill ', Sum);
      Sum := 0; F(0, 0, 0, 0, 0, P^, T, G[0]); WriteLn('spill pv ', Sum);
      H.FArr[0] := nil; H.FArr[1] := nil; H.FS := nil;
      A := nil; B := nil; L := nil; IT := nil;
      SetLength(G, 0); T := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { x86-64 rejected FArr[I] (inside a method) as Result, a field of Self
    and an interface-method argument; a dynamic-array element and P^ in
    several consumers; and passed a class value to a stack-spilled
    interface parameter through a nonexistent '<Name>_itab' symbol }
  AssertRunsOnAll(Src,
    'result 1' + LE + 'run 1 2 2 3' + LE + 'dyn field 3' + LE +
    'deref field 3' + LE + 'deref elem 3' + LE + 'args 9' + LE +
    'spill 9' + LE + 'spill pv 10' + LE +
    'gone 2' + LE + 'gone 1' + LE + 'gone 3' + LE + 'gone 4' + LE +
    'end' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceCast_IntoEveryConsumer;
const
  Src = '''
    program Q;
    type
      IBase = interface
        function A(): Int;
      end;
      IDer = interface(IBase)
        function B(): Int;
      end;
      TImp = class(TObject, IDer)
        FN: Int;
        function A(): Int;
        function B(): Int;
        destructor Destroy(); override;
      end;
      THold = class
        FB: IBase;
        function Get(O: TImp): IBase;
      end;
    function TImp.A(): Int; begin Result := FN end;
    function TImp.B(): Int; begin Result := FN * 10 end;
    destructor TImp.Destroy(); begin WriteLn('gone ', FN); inherited Destroy() end;
    function Mk(AN: Int): TImp; begin Result := TImp.Create(); Result.FN := AN end;
    function THold.Get(O: TImp): IBase; begin Result := IBase(O) end;
    procedure Show(const X: IBase); begin WriteLn('show ', X.A()) end;
    var O: TImp; D: IDer; B: IBase; H: THold; K: Int;
    begin
      O := Mk(1);
      B := IBase(O); WriteLn('class ', B.A());
      D := O;
      B := IBase(D); WriteLn('upcast ', B.A());
      WriteLn('recv ', IBase(D).A(), ' ', IDer(D).B(), ' ', IBase(O).A());
      Show(IBase(O)); Show(IBase(D));
      H := THold.Create();
      H.FB := IBase(D); WriteLn('field ', H.FB.A());
      B := H.Get(O); WriteLn('result ', B.A());
      Show(IBase(Mk(2)));
      B := IBase(Mk(3)); WriteLn('owned ', B.A());
      K := IBase(Mk(4)).A(); WriteLn('owned recv ', K);
      B := IBase(nil); WriteLn('nil ', Assigned(B));
      H.FB := nil; D := nil; O := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'class 1' + LE + 'upcast 1' + LE + 'recv 1 10 1' + LE + 'show 1' + LE +
    'show 1' + LE + 'field 1' + LE + 'result 1' + LE + 'show 2' + LE +
    'gone 2' + LE + 'owned 3' + LE + 'gone 4' + LE + 'owned recv 4' + LE +
    'gone 3' + LE + 'nil False' + LE + 'gone 1' + LE + 'end' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ExternalIntfReturningCall;
const
  Src = '''
    program Q;
    type
      IThing = interface
        function N(): Int;
      end;
      TThing = class(TObject, IThing)
        FN: Int;
        function N(): Int;
        destructor Destroy(); override;
      end;
    function TThing.N(): Int; begin Result := FN end;
    destructor TThing.Destroy(); begin WriteLn('gone ', FN); inherited Destroy() end;
    function RealMake(AN: Int): IThing;
    var T: TThing;
    begin T := TThing.Create(); T.FN := AN; Result := T end;
    function ExtMake(AN: Int32): IThing; external name 'RealMake';
    var I: IThing; K: Int;
    begin
      I := ExtMake(5); WriteLn('ext ', I.N());
      K := ExtMake(6).N(); WriteLn('ext recv ', K);
      I := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { 'external name' binds the declaration to a Blaise function linked in
    the same program, so both sides use the Blaise convention }
  AssertRunsOnAll(Src,
    'ext 5' + LE + 'gone 6' + LE + 'ext recv 6' + LE + 'gone 5' + LE +
    'end' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_NonOwningInterfaceFields;
const
  Src = '''
    program Q;
    type
      IThing = interface
        function N(): Int;
      end;
      TThing = class(TObject, IThing)
        FN: Int;
        function N(): Int;
        destructor Destroy(); override;
      end;
      THold = class
        [Weak] FW: IThing;
        [Unretained] FU: IThing;
        Inner: THold;
        procedure SetW(const X: IThing);
        procedure SetU(const X: IThing);
        destructor Destroy(); override;
      end;
    function TThing.N(): Int; begin Result := FN end;
    destructor TThing.Destroy(); begin WriteLn('gone ', FN); inherited Destroy() end;
    procedure THold.SetW(const X: IThing); begin FW := X end;
    procedure THold.SetU(const X: IThing); begin FU := X end;
    destructor THold.Destroy(); begin WriteLn('hold gone'); inherited Destroy() end;
    function Mk(AN: Int): TThing; begin Result := TThing.Create(); Result.FN := AN end;
    function MkI(AN: Int): IThing; begin Result := Mk(AN) end;
    var H: THold; I, J: IThing; T: TThing;
    begin
      H := THold.Create();
      H.FW := MkI(1);
      WriteLn('owned weak ', Assigned(H.FW));
      T := Mk(2);
      H.FW := T;
      WriteLn('class weak ', H.FW.N());
      T := nil;
      WriteLn('after class ', Assigned(H.FW));
      I := MkI(3); J := MkI(4);
      H.SetW(I);
      H.SetW(J);
      I := nil;
      WriteLn('reassigned ', H.FW.N());
      H.FW := nil;
      J := nil;
      H.Inner := THold.Create();
      I := MkI(5);
      H.Inner.FW := I;
      WriteLn('chained ', H.Inner.FW.N());
      H.Inner := nil;
      I := nil;
      I := MkI(6);
      H.SetU(I);
      WriteLn('unretained ', H.FU.N());
      H.FW := I;
      H := nil;
      WriteLn('holder freed ', I.N());
      I := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { an owned source dies at once; a class value, a reassignment and a
    chained store all leave the weak field nil once the object goes; the
    holder's teardown unregisters its weak slot (the object outlives it) }
  AssertRunsOnAll(Src,
    'gone 1' + LE + 'owned weak False' + LE + 'class weak 2' + LE +
    'gone 2' + LE + 'after class False' + LE + 'gone 3' + LE +
    'reassigned 4' + LE + 'gone 4' + LE + 'chained 5' + LE +
    'hold gone' + LE + 'gone 5' + LE + 'unretained 6' + LE +
    'hold gone' + LE + 'holder freed 6' + LE + 'gone 6' + LE +
    'end' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_WeakInterfaceLocal_AssignedByNestedRoutine;
const
  Src = '''
    program Q;
    type
      IThing = interface
        function N(): Int;
      end;
      TThing = class(TObject, IThing)
        function N(): Int;
        destructor Destroy(); override;
      end;
    function TThing.N(): Int; begin Result := 7 end;
    destructor TThing.Destroy(); begin WriteLn('gone'); inherited Destroy() end;
    procedure Outer();
    var [Weak] W: IThing; S: IThing;
      procedure Inner();
      begin
        W := S
      end;
      procedure InnerNil();
      begin
        W := nil
      end;
    begin
      S := TThing.Create();
      Inner();
      WriteLn('captured weak ', W.N());
      S := nil;
      WriteLn(Assigned(W));
      S := TThing.Create();
      Inner();
      InnerNil();
      WriteLn(Assigned(W));
      S := nil;
      WriteLn('end outer')
    end;
    procedure Plain();
    var [Weak] W: IThing; S: IThing;
    begin
      S := TThing.Create();
      W := S;
      S := nil;
      WriteLn('plain ', Assigned(W))
    end;
    begin
      Plain();
      Outer();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'gone' + LE + 'plain False' + LE + 'captured weak 7' + LE + 'gone' + LE +
    'False' + LE + 'False' + LE + 'gone' + LE + 'end outer' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_VarOutIntfParams_AfterFatParams;
const
  Src = '''
    program P;
    type
      IGr = interface function Hi(): Int; end;
      TCls = class(TObject, IGr)
      public
        V: Int;
        constructor Create(AV: Int);
        function Hi(): Int;
      end;
      THost = class
        procedure Swap(A: IGr; B: IGr; var C: IGr; out D: IGr);
      end;
    constructor TCls.Create(AV: Int); begin V := AV end;
    function TCls.Hi(): Int; begin Result := V end;
    procedure Swap(A: IGr; B: IGr; var C: IGr; out D: IGr);
    begin
      D := C;
      C := TCls.Create(A.Hi() + B.Hi())
    end;
    procedure THost.Swap(A: IGr; B: IGr; var C: IGr; out D: IGr);
    begin
      D := C;
      C := TCls.Create(A.Hi() * B.Hi())
    end;
    procedure Go();
    var G1, G2, G3, G4: IGr; H: THost;
    begin
      G1 := TCls.Create(2); G2 := TCls.Create(3); G3 := TCls.Create(4);
      Swap(G1, G2, G3, G4);
      WriteLn(G3.Hi(), ' ', G4.Hi());
      H := THost.Create();
      H.Swap(G1, G2, G3, G4);
      WriteLn(G3.Hi(), ' ', G4.Hi())
    end;
    begin
      Go();
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '5 4' + LE + '6 5' + LE + 'done' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EInterfaceTests.TestRun_Intf_LaterParent;
const
  Src1 = '''
    program w10;
    type
      IA = interface(IB) function A(): Int; end;
      IB = interface function B(): Int; end;
      TC = class(TObject, IA) public function A(): Int; function B(): Int; end;
    function TC.A(): Int; begin Result := 1 end;
    function TC.B(): Int; begin Result := 2 end;
    var V: IA; W: IB;
    begin V := TC.Create(); WriteLn(V.A()); W := V; WriteLn(W.B()) end.
    ''';
  Src2 = '''
    program a1;
    type
      TC = class(TObject, IA) function A(): Int; function B(): Int; end;
      IA = interface(IB) function A(): Int; end;
      IB = interface function B(): Int; end;
    function TC.A(): Int; begin Result := 1 end;
    function TC.B(): Int; begin Result := 2 end;
    var X: IA; W: IB;
    begin X := TC.Create(); W := X; WriteLn(X.A(), X.B(), W.B()); W := TC.Create(); WriteLn(W.B()) end.
    ''';
  Src3 = '''
    program a6;
    type
      IA = interface;
      IK = interface(IA) function K(): Int; end;
      IA = interface function A(): Int; end;
      TC = class(TObject, IK) function A(): Int; function K(): Int; end;
    function TC.A(): Int; begin Result := 1 end;
    function TC.K(): Int; begin Result := 2 end;
    var X: IK; W: IA;
    begin X := TC.Create(); W := X; WriteLn(X.A(), X.K(), W.A()) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '1' + LE + '2' + LE, 0);
  AssertRunsOnAll(Src2, '122' + LE + '2' + LE, 0);
  AssertRunsOnAll(Src3, '121' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_Intf_GenericLaterParent;
const
  Src1 = '''
    program q11;
    type
      IGen<T> = interface(IBase) function V(): T; end;
      TP<T> = class(TObject, IGen<T>) public
        X: T;
        function V(): T; function B(): Int;
      end;
      TR = record F: IGen<Int64>; P: TP<Int64>; X: Int64; end;
      TC = class public const Z = SizeOf(TR); end;
      IBase = interface function B(): Int; end;
    function TP<T>.V(): T; begin Result := X end;
    function TP<T>.B(): Int; begin Result := 8 end;
    var R: TR; Q: IBase;
    begin R.P := TP<Int64>.Create(); R.P.X := 3; R.F := R.P; Q := R.F; WriteLn(R.F.V(), R.F.B(), Q.B(), ' ', TC.Z) end.
    ''';
  Src2 = '''
    program a2;
    type
      IG<T> = interface(IB) function A(): T; end;
      TC = class(TObject, IG<Int>) function A(): Int; function B(): Int; end;
      IB = interface function B(): Int; end;
    function TC.A(): Int; begin Result := 1 end;
    function TC.B(): Int; begin Result := 2 end;
    var X: IG<Int>; W: IB;
    begin X := TC.Create(); W := X; WriteLn(X.A(), X.B(), W.B()) end.
    ''';
  Src3 = '''
    program a4;
    type
      IX = interface(IG<Int>) function X(): Int; property PX: Int read X; end;
      IG<T> = interface(IH<T>) function A(): T; end;
      TC = class(TObject, IX) function A(): Int; function B(): Int; function X(): Int; function H(): Int; end;
      IH<T> = interface(IB) function H(): T; end;
      IB = interface function B(): Int; property PB: Int read B; end;
    function TC.A(): Int; begin Result := 1 end;
    function TC.B(): Int; begin Result := 2 end;
    function TC.X(): Int; begin Result := 3 end;
    function TC.H(): Int; begin Result := 4 end;
    var X: IX; G: IG<Int>; H: IH<Int>; W: IB;
    begin X := TC.Create(); G := X; H := G; W := H; WriteLn(X.A(), X.B(), X.X(), X.H(), G.A(), G.B(), H.H(), H.B(), W.B(), X.PX, X.PB) end.
    ''';
  Src4 = '''
    program b8;
    type
      TG<T> = class public I: IA; function Go(): Int; begin Result := I.A() + I.B() end; end;
      TK = class(TG<Int>) end;
      IA = interface(IB) function A(): Int; end;
      IB = interface function B(): Int; end;
      TC = class(TObject, IA) function A(): Int; function B(): Int; end;
    function TC.A(): Int; begin Result := 1 end;
    function TC.B(): Int; begin Result := 2 end;
    var K: TK;
    begin K := TK.Create(); K.I := TC.Create(); WriteLn(K.Go()) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '388 32' + LE, 0);
  AssertRunsOnAll(Src2, '122' + LE, 0);
  AssertRunsOnAll(Src3, '12341242232' + LE, 0);
  AssertRunsOnAll(Src4, '3' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_Intf_GenericParentAndProperties;
const
  Src1 = '''
    program b1;
    type
      IG<T> = interface function G(): T; end;
      IK = interface(IG<Int>) function K(): Int; end;
      TC = class(TObject, IK) function G(): Int; function K(): Int; end;
    function TC.G(): Int; begin Result := 1 end;
    function TC.K(): Int; begin Result := 2 end;
    var X: IK; W: IG<Int>;
    begin X := TC.Create(); W := X; WriteLn(X.G(), X.K(), W.G()) end.
    ''';
  Src2 = '''
    program b2;
    type
      IB = interface function B(): Int; property P: Int read B; end;
      IA = interface(IB) function A(): Int; property P: Int read A; end;
      TC = class(TObject, IA) function A(): Int; function B(): Int; end;
    function TC.A(): Int; begin Result := 1 end;
    function TC.B(): Int; begin Result := 2 end;
    var X: IA; W: IB;
    begin X := TC.Create(); W := X; WriteLn(X.P, W.P) end.
    ''';
  Src3 = '''
    program b3;
    type
      IG<T> = interface function G(): T; property P: T read G; end;
      TC = class(TObject, IG<Int>) function G(): Int; end;
    function TC.G(): Int; begin Result := 5 end;
    var X: IG<Int>;
    begin X := TC.Create(); WriteLn(X.P) end.
    ''';
  Src4 = '''
    program b7;
    type
      TBase = class function A(): Int; end;
      IA = interface function A(): Int; end;
      TG<T> = class(TBase, IA) X: T; end;
    function TBase.A(): Int; begin Result := 1 end;
    var X: IA;
    begin X := TG<Int>.Create(); WriteLn(X.A()) end.
    ''';
  Src5 = '''
    program b9;
    type
      TH = class
       public type TN = record V: Int; end;
      end;
      IA = interface(IB) function A(): Int; end;
      IB = interface function B(N: TH.TN; const M: TH.TN): Int; property Q: TH.TN read GQ; function GQ(): TH.TN; end;
      TC = class(TObject, IA) function A(): Int; function B(N: TH.TN; const M: TH.TN): Int; function GQ(): TH.TN; end;
    function TC.A(): Int; begin Result := 1 end;
    function TC.B(N: TH.TN; const M: TH.TN): Int; begin Result := N.V + M.V end;
    function TC.GQ(): TH.TN; begin Result.V := 9 end;
    var X: IA; N: TH.TN;
    begin N.V := 3; X := TC.Create(); WriteLn(X.A(), X.B(N, N), X.Q.V, X.GQ().V) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src1, '121' + LE, 0);
  AssertRunsOnAll(Src2, '12' + LE, 0);
  AssertRunsOnAll(Src3, '5' + LE, 0);
  AssertRunsOnAll(Src4, '1' + LE, 0);
  AssertRunsOnAll(Src5, '1699' + LE, 0);
end;

{ BUG-20260920-cyclic-intf-inheritance-hangs: the compiler binary spun
  forever on a cyclic parent chain; it must exit with the diagnostic. }
procedure TE2EInterfaceTests.TestCompile_CyclicIntfInheritance_ReportsNotHangs;
const
  Src = '''
    program T;
    type
      IA = interface(IB)
        function GetA: Int;
      end;
      IB = interface(IA)
        function GetB: Int;
      end;
      TImpl = class(IA)
        function GetA: Int;
        begin Result := 1 end;
        function GetB: Int;
        begin Result := 2 end;
      end;
    var
      X: IA;
    begin
      X := TImpl.Create();
      WriteLn(X.GetA())
    end.
    ''';
var
  BinFile, ToolOut: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('the cycle is rejected',
    CompileNativeCLI(Src, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('names the chain: ' + ToolOut,
    Pos('Cyclic interface inheritance: IA -> IB -> IA', ToolOut) >= 0);
end;

{ Result := FSlots[I] -- an interface element of a static-array field --
  was "unsupported sret interface Result assignment RHS" on x86-64
  (BUG-20261011-x86-intf-result-from-field-elem).  It no longer
  reproduces on either ISA; no test held it. }
procedure TE2EInterfaceTests.TestRun_IntfResult_FromArrayFieldElement;
const
  Src = '''
    program P;
    type
      IThing = interface
        function Val: Int32;
      end;
      TThing = class(TObject, IThing)
        V: Int32;
        function Val: Int32;
      end;
      THolder = class
        FSlots: array[0..1] of IThing;
        function GetSlot(I: Int32): IThing;
        property Slot[I: Int32]: IThing read GetSlot;
      end;
    function TThing.Val: Int32; begin Result := V end;
    function THolder.GetSlot(I: Int32): IThing;
    begin
      Result := FSlots[I]
    end;
    var H: THolder; T: TThing; X: IThing;
    begin
      H := THolder.Create();
      T := TThing.Create();
      T.V := High(Int32);
      H.FSlots[1] := T;
      WriteLn(H.GetSlot(1).Val());
      X := H.Slot[1];
      WriteLn(X.Val() - 1, ' ', H.GetSlot(0) = nil)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, '2147483647');
  AssertRunsOnAll(Src, '2147483647' + LE + '2147483646 True' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfCall_ArgsTakeDeclaredParamType;
const
  Src = '''
    program P;
    type
      IName = interface
        function Name(): string;
      end;
      TNamed = class(TObject, IName)
        FTag: string;
        function Name(): string;
      end;
      ISvc = interface
        procedure Greet(N: IName);
        procedure Two(I: Int; N: IName; D: Float64);
        function Back(N: IName): IName;
        function Len(N: IName): Int;
      end;
      TSvc = class(TObject, ISvc)
        procedure Greet(N: IName);
        procedure Two(I: Int; N: IName; D: Float64);
        function Back(N: IName): IName;
        function Len(N: IName): Int;
      end;
      THolder = class
        FSvc: ISvc;
        procedure Run(N: TNamed);
      end;
    function TNamed.Name(): string; begin Result := FTag end;
    procedure TSvc.Greet(N: IName);
    begin
      if N = nil then WriteLn('hello nobody') else WriteLn('hello ', N.Name())
    end;
    procedure TSvc.Two(I: Int; N: IName; D: Float64);
    begin
      WriteLn(I, ' ', N.Name(), ' ', D:0:1)
    end;
    function TSvc.Back(N: IName): IName; begin Result := N end;
    function TSvc.Len(N: IName): Int; begin Result := Length(N.Name()) end;
    function MkN(const T: string): TNamed;
    begin
      Result := TNamed.Create(); Result.FTag := T
    end;
    function MkI(const T: string): IName; begin Result := MkN(T) end;
    procedure THolder.Run(N: TNamed);
    begin
      FSvc.Greet(N);
      FSvc.Greet(MkN('fld-tmp'));
      FSvc.Two(3, N, 1.5)
    end;
    procedure Go();
    var S: ISvc; N: TNamed; NI, R: IName; H: THolder;
    begin
      S := TSvc.Create();
      N := MkN('n'); NI := N;
      S.Greet(NI);
      S.Greet(MkI('i-tmp'));
      S.Greet(S.Back(NI));
      S.Greet(N);
      S.Greet(MkN('c-tmp'));
      S.Greet(nil);
      S.Two(1, N, 2.5);
      S.Two(2, MkN('c2'), 0.5);
      S.Back(N);
      S.Back(MkN('gone'));
      R := S.Back(MkN('xy'));
      WriteLn(R.Name());
      WriteLn(S.Back(N).Name(), ' ', S.Back(MkN('chain')).Name());
      WriteLn(S.Len(N), ' ', S.Len(MkN('four')), ' ', S.Len(MkI('fives')));
      H := THolder.Create(); H.FSvc := S;
      H.Run(N)
    end;
    begin
      Go();
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'hello n' + LE + 'hello i-tmp' + LE + 'hello n' + LE + 'hello n' + LE +
    'hello c-tmp' + LE + 'hello nobody' + LE + '1 n 2.5' + LE +
    '2 c2 0.5' + LE + 'xy' + LE + 'n chain' + LE + '1 4 5' + LE +
    'hello n' + LE + 'hello fld-tmp' + LE + '3 n 1.5' + LE + 'done' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EInterfaceTests.TestRun_IntfCall_ConstToUInt64Param;
const
  Src = '''
    program P;
    type
      IAdder = interface
        function Add(A, B: UInt64; Twice: Boolean; out R: UInt64): Boolean;
      end;
      TAdder = class(TObject, IAdder)
        function Add(A, B: UInt64; Twice: Boolean; out R: UInt64): Boolean;
      end;
    const
      Big = 4000000000;
    function TAdder.Add(A, B: UInt64; Twice: Boolean; out R: UInt64): Boolean;
    begin
      R := A + B;
      if Twice then
        R := R * 2;
      Result := R > 100;
    end;
    var
      G: IAdder;
      X: UInt64;
    begin
      G := TAdder.Create();
      X := 5;
      WriteLn(G.Add(X + 1, 100, False, X), ' ', X);
      WriteLn(G.Add(Big, 2 * 3, True, X), ' ', X);
      WriteLn(G.Add(0, 1, False, X), ' ', X)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True 106' + LE + 'True 8000000012' + LE + 'False 1' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_InterfaceResult_VarOutAndFloatParams;
const
  Src = '''
    program IntfVarArgs;
    type
      IPlatform = interface
        function Name(): string;
      end;
      THeadless = class(TObject, IPlatform)
        FN: Int;
        constructor Create(N: Int);
        function Name(): string;
      end;
    constructor THeadless.Create(N: Int);
    begin
      FN := N;
    end;
    function THeadless.Name(): string;
    begin
      Result := 'headless' + IntToStr(FN);
    end;
    function G(var S: string): IPlatform;
    begin
      S := 'x';
      Result := THeadless.Create(1);
    end;
    function H(out S: string; out N: Int): IPlatform;
    begin
      S := 'y';
      N := 7;
      Result := THeadless.Create(2);
    end;
    function F(A: Float64; B: Int; C: Float32): IPlatform;
    begin
      Result := THeadless.Create(Round(A * 10) + B + Round(C));
    end;
    var
      P: IPlatform;
      Q: string;
      N: Int;
    begin
      Q := '';
      P := G(Q);
      WriteLn(P.Name(), ' ', Q);
      P := H(Q, N);
      WriteLn(P.Name(), ' ', Q, ' ', N);
      P := F(1.5, 100, 3);
      WriteLn(P.Name());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'headless1 x' + LineEnding + 'headless2 y 7' +
    LineEnding + 'headless118' + LineEnding);
end;

procedure TE2EInterfaceTests.TestRun_IntfCall_DefaultArgsFilled;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    uses SysUtils;
    type
      IT = interface
        function Go(A: Int; B: Boolean = False; C: Int = 7; const S: string = 'd'): string;
        procedure Put(A: Int; B: Int = 9);
      end;
      TT = class(IT)
        function Go(A: Int; B: Boolean = False; C: Int = 7; const S: string = 'd'): string;
        procedure Put(A: Int; B: Int = 9);
      end;
      THolder = record
        F: IT;
      end;
    function TT.Go(A: Int; B: Boolean; C: Int; const S: string): string;
    begin
      if B then Result := 'T' else Result := 'F';
      Result := Result + ' ' + IntToStr(C) + ' ' + S;
    end;
    procedure TT.Put(A: Int; B: Int);
    begin
      WriteLn(A, ' ', B);
    end;
    var
      I: IT;
      H: THolder;
    begin
      I := TT.Create();
      H.F := I;
      WriteLn(I.Go(1));
      WriteLn(I.Go(1, True));
      WriteLn(I.Go(1, True, 3));
      WriteLn(H.F.Go(1));
      I.Put(1);
      H.F.Put(2);
    end.
    ''', 'F 7 d' + LE + 'T 7 d' + LE + 'T 3 d' + LE + 'F 7 d' + LE +
    '1 9' + LE + '2 9' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfCall_EnumSetGenericDefaults;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      TColour = (cRed, cGreen, cBlue);
      TColours = set of TColour;
      IT = interface
        function Go(A: Int; C: TColour = cBlue; S: TColours = [cRed, cBlue]): Int;
      end;
      IBox<T> = interface
        function Get(A: T; N: Int = 4): Int;
      end;
      TT = class(IT)
        function Go(A: Int; C: TColour; S: TColours): Int;
      end;
      TB = class(IBox<string>)
        function Get(A: string; N: Int): Int;
      end;
    function TT.Go(A: Int; C: TColour; S: TColours): Int;
    begin
      Result := Ord(C) * 100;
      if cRed in S then Result := Result + 10;
      if cGreen in S then Result := Result + 1;
    end;
    function TB.Get(A: string; N: Int): Int;
    begin
      Result := N;
    end;
    var
      I: IT;
      B: IBox<string>;
    begin
      I := TT.Create();
      WriteLn(I.Go(1));
      WriteLn(I.Go(1, cGreen));
      WriteLn(I.Go(1, cRed, [cGreen]));
      B := TB.Create();
      WriteLn(B.Get('x'));
    end.
    ''', '210' + LE + '110' + LE + '1' + LE + '4' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_PropertyHidesInheritedMethod_BareRead;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      IBase = interface
        function Size: Int;
      end;
      IShape = interface(IBase)
        function GetN: Int;
        property Size: Int read GetN;
      end;
      TImpl = class(TObject, IShape)
        function Size: Int;
        function GetN: Int;
      end;
      TBase = class
        function Size: Int;
      end;
      TShape = class(TBase)
        function GetN: Int;
        property Size: Int read GetN;
        function Twice: Int;
      end;
      THolder = record
        F: IShape;
      end;
    function TImpl.Size: Int; begin Result := 1 end;
    function TImpl.GetN: Int; begin Result := 2 end;
    function TBase.Size: Int; begin Result := 3 end;
    function TShape.GetN: Int; begin Result := 4 end;
    function TShape.Twice: Int; begin Result := Size * 2 end;
    var
      X: IShape;
      H: THolder;
      C: TShape;
    begin
      X := TImpl.Create();
      H.F := X;
      WriteLn(X.Size, ' ', X.Size(), ' ', H.F.Size);
      C := TShape.Create();
      WriteLn(C.Size, ' ', C.Size(), ' ', C.Twice());
      C.Free()
    end.
    ''', '2 1 2' + LE + '4 3 8' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_ImplicitSelfIntfField_PropertyRead;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      IShape = interface
        function Area: Int;
        function GetSides: Int;
        property Sides: Int read GetSides;
      end;
      TSq = class(TObject, IShape)
        function Area: Int;
        function GetSides: Int;
      end;
      THost = class
        FI: IShape;
        function Total: Int;
      end;
    function TSq.Area: Int; begin Result := 4 end;
    function TSq.GetSides: Int; begin Result := 5 end;
    function THost.Total: Int;
    var
      K, N: Int;
    begin
      N := 0;
      for K := 1 to FI.Sides do
        N := N + 1;
      if FI.Sides = 5 then
        N := N + 100;
      Result := FI.Area() + FI.Sides + N
    end;
    var
      H: THost;
    begin
      H := THost.Create();
      H.FI := TSq.Create();
      WriteLn(H.Total());
      H.Free()
    end.
    ''', '114' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfVirtual_ReachesOverride;
const
  Src = '''
    program IvdOverride;
    type
      TBig = record
        A, B, C: Int64;
      end;
      IThing = interface
        function Name(): string;
        function Kind(): string;
        function Plain(): string;
        function Big(N: Int64): TBig;
        procedure Shout(const S: string);
      end;
      TBase = class(TObject, IThing)
      public
        function Name(): string; virtual;
        function Kind(): string; virtual;
        function Plain(): string;
        function Big(N: Int64): TBig; virtual;
        procedure Shout(const S: string); virtual;
      end;
      TA = class(TBase)
      public
        function Name(): string; override;
        function Plain(): string;
        function Big(N: Int64): TBig; override;
        procedure Shout(const S: string); override;
      end;
      TAA = class(TA)
      public
        function Name(): string; override;
      end;
    function TBase.Name(): string; begin Result := 'Base'; end;
    function TBase.Kind(): string; begin Result := 'base-kind'; end;
    function TBase.Plain(): string; begin Result := 'base-plain'; end;
    function TBase.Big(N: Int64): TBig;
    begin
      Result.A := N;
      Result.B := 0;
      Result.C := 0;
    end;
    procedure TBase.Shout(const S: string); begin WriteLn('Base ', S); end;
    function TA.Name(): string; begin Result := 'A'; end;
    function TA.Plain(): string; begin Result := 'a-plain'; end;
    function TA.Big(N: Int64): TBig;
    begin
      Result.A := N;
      Result.B := N * 2;
      Result.C := N * 3;
    end;
    procedure TA.Shout(const S: string); begin WriteLn('A ', S); end;
    function TAA.Name(): string; begin Result := 'AA'; end;
    function Through(I: IThing): string;
    begin
      Result := I.Name();
    end;
    function MakeIntf(B: TBase): IThing;
    begin
      Result := B;
    end;
    var
      B: TBase;
      A: TA;
      I: IThing;
      R: TBig;
    begin
      B := TA.Create();
      I := B;
      WriteLn(I.Name(), ' ', I.Kind(), ' ', I.Plain());
      R := I.Big(5);
      WriteLn(R.A, ' ', R.B, ' ', R.C);
      I.Shout('hi');
      WriteLn(Through(B), ' ', MakeIntf(B).Name());
      B := TAA.Create();
      I := B;
      WriteLn(I.Name(), ' ', Through(B), ' ', MakeIntf(B).Name());
      A := TA.Create();
      I := A;
      WriteLn(I.Name(), ' ', I.Plain(), ' ', Through(A));
      B := TBase.Create();
      I := B;
      WriteLn(I.Name(), ' ', I.Plain());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'A base-kind base-plain' + LE +
    '5 10 15' + LE +
    'A hi' + LE +
    'A A' + LE +
    'AA AA AA' + LE +
    'A base-plain A' + LE +
    'Base base-plain' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfVirtual_AbstractReachesOverride;
const
  Src = '''
    program IvdAbstract;
    type
      IThing = interface
        function Name(): string;
        procedure Touch(N: Int);
      end;
      TBase = class(TObject, IThing)
      public
        function Name(): string; virtual; abstract;
        function Locked(): Boolean; virtual; abstract;
        procedure Touch(N: Int); virtual; abstract;
      end;
      TA = class(TBase)
      public
        function Name(): string; override;
        function Locked(): Boolean; override;
        procedure Touch(N: Int); override;
      end;
    function TA.Name(): string; begin Result := 'A'; end;
    function TA.Locked(): Boolean; begin Result := True; end;
    procedure TA.Touch(N: Int); begin WriteLn('touch ', N); end;
    var
      B: TBase;
      I: IThing;
    begin
      B := TA.Create();
      I := B;
      WriteLn(I.Name(), ' ', B.Locked());
      I.Touch(7);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'A True' + LE + 'touch 7' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfVirtual_RedeclaredOnDescendant;
const
  Src = '''
    program IvdRedeclared;
    type
      IThing = interface
        function Name(): string;
        function Plain(): string;
        function Tag(): string;
      end;
      TBase = class(TObject, IThing)
      public
        function Name(): string; virtual;
        function Plain(): string;
        function Tag(): string; virtual;
      end;
      TC = class(TBase, IThing)
      public
        function Name(): string; override;
        function Plain(): string;
        function Tag(): string; reintroduce; virtual;
      end;
      TD = class(TC)
      public
        function Tag(): string; override;
      end;
    function TBase.Name(): string; begin Result := 'Base'; end;
    function TBase.Plain(): string; begin Result := 'base-plain'; end;
    function TBase.Tag(): string; begin Result := 'base-tag'; end;
    function TC.Name(): string; begin Result := 'C'; end;
    function TC.Plain(): string; begin Result := 'c-plain'; end;
    function TC.Tag(): string; begin Result := 'c-tag'; end;
    function TD.Tag(): string; begin Result := 'd-tag'; end;
    procedure Show(I: IThing);
    begin
      WriteLn(I.Name(), ' ', I.Plain(), ' ', I.Tag());
    end;
    var
      B: TBase;
      C: TC;
    begin
      B := TC.Create();
      Show(B);
      Show(B as IThing);
      C := TC.Create();
      Show(C);
      C := TD.Create();
      Show(C);
      B := TD.Create();
      Show(B);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'C base-plain base-tag' + LE +
    'C c-plain c-tag' + LE +
    'C c-plain c-tag' + LE +
    'C c-plain d-tag' + LE +
    'C base-plain base-tag' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfVirtual_OverrideAcrossUnits;
const
  UnitSrc = '''
    unit IvdBase;
    interface
    type
      IThing = interface
        function Name(): string;
        function Kind(): string;
        function Plain(): string;
      end;
      TBase = class(TObject, IThing)
      public
        function Name(): string; virtual;
        function Kind(): string; virtual; abstract;
        function Plain(): string;
      end;
    function Describe(B: TBase): string;
    implementation
    function TBase.Name(): string; begin Result := 'Base'; end;
    function TBase.Plain(): string; begin Result := 'base-plain'; end;
    function Describe(B: TBase): string;
    var
      I: IThing;
    begin
      I := B;
      Result := I.Name() + ' ' + I.Kind() + ' ' + I.Plain();
    end;
    end.
    ''';
  Src = '''
    program IvdUnits;
    uses IvdBase;
    type
      TA = class(TBase)
      public
        function Name(): string; override;
        function Kind(): string; override;
      end;
    function TA.Name(): string; begin Result := 'A'; end;
    function TA.Kind(): string; begin Result := 'a-kind'; end;
    var
      B: TBase;
      I: IThing;
    begin
      B := TA.Create();
      I := B;
      WriteLn(I.Name(), ' ', I.Kind(), ' ', I.Plain());
      WriteLn(Describe(B));
    end.
    ''';
var
  Outp: string;
  Rc: Int;
  Pass: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  for Pass := 1 to 2 do
  begin
    AssertTrue('compiles and runs (build ' + IntToStr(Pass) + '): ' + Outp,
      CompileAndRunWithUnit('IvdBase', UnitSrc, Src, Outp, Rc));
    AssertEquals('exit code', 0, Rc);
    AssertEquals('stdout (build ' + IntToStr(Pass) + ')',
      'A a-kind base-plain' + LE + 'A a-kind base-plain' + LE, Outp);
  end;
end;

procedure TE2EInterfaceTests.TestRun_IntfVirtual_GenericBase;
const
  Src = '''
    program IvdGeneric;
    type
      IThing = interface
        function Name(): string;
      end;
      TGBase<T> = class(TObject, IThing)
      public
        function Name(): string; virtual;
      end;
      TGA = class(TGBase<Int>)
      public
        function Name(): string; override;
      end;
    function TGBase<T>.Name(): string; begin Result := 'GBase'; end;
    function TGA.Name(): string; begin Result := 'GA'; end;
    var
      B: TGBase<Int>;
      I: IThing;
    begin
      B := TGA.Create();
      I := B;
      WriteLn(I.Name());
      B := TGBase<Int>.Create();
      I := B;
      WriteLn(I.Name());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'GA' + LE + 'GBase' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_IntfResult_EveryArgumentShape;
const
  Src = '''
    program IntfResultArgs;
    type
      IRef = interface
        function Pass(A: Int; I: IRef; const O: array of Int; B: Int): IRef;
        function Id(): Int;
      end;
      TRef = class(TObject, IRef)
        FId: Int;
        constructor Create(AId: Int);
        destructor Destroy(); override;
        function Pass(A: Int; I: IRef; const O: array of Int; B: Int): IRef;
        function Id(): Int;
        function Twice(A: Int): IRef;
        static function Made(I: IRef; const O: array of Int): IRef;
      end;
    constructor TRef.Create(AId: Int);
    begin
      FId := AId
    end;
    destructor TRef.Destroy();
    begin
      WriteLn('free ', FId)
    end;
    function TRef.Id(): Int;
    begin
      Result := FId
    end;
    function Make(AId: Int): IRef;
    begin
      Result := TRef.Create(AId)
    end;
    function TRef.Pass(A: Int; I: IRef; const O: array of Int; B: Int): IRef;
    begin
      WriteLn(A, ' ', I.Id(), ' ', Length(O), ' ', O[High(O)], ' ', B);
      Result := I
    end;
    function TRef.Twice(A: Int): IRef;
    begin
      Result := Pass(A, Make(A + 1), [A, A * 2], A + 2)
    end;
    function TRef.Made(I: IRef; const O: array of Int): IRef;
    begin
      WriteLn(I.Id(), ' ', Length(O), ' ', O[High(O)]);
      Result := I
    end;
    procedure Run();
    var
      C: TRef;
      R: IRef;
    begin
      C := TRef.Create(1);
      R := C.Pass(2, Make(3), [4, 5], 6);
      WriteLn(R.Id());
      R := C.Twice(7);
      WriteLn(R.Id());
      R := TRef.Made(Make(10), [11, 12, 13]);
      WriteLn(R.Id())
    end;
    begin
      Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '2 3 2 5 6' + LE +
    '3' + LE +
    '7 8 2 14 9' + LE +
    'free 3' + LE +
    '8' + LE +
    '10 3 13' + LE +
    'free 8' + LE +
    '10' + LE +
    'free 1' + LE +
    'free 10' + LE, 0);
end;

procedure TE2EInterfaceTests.TestRun_NilArgument_EveryCallForm;
const
  Src = '''
    program NilInterface;
    type
      IRef = interface
        function V(A: Int; I: IRef; B: Int): Int;
      end;
      TProc = procedure(I: IRef; B: Int);
      TClosure = reference to procedure(I: IRef; B: Int);
      TObj = class(TObject, IRef)
        constructor Create(I: IRef; B: Int);
        function V(A: Int; I: IRef; B: Int): Int;
        function W(A, B, C, D, E, F: Int; I: IRef; G: Int): Int;
        static procedure S(I: IRef; B: Int);
      end;
    var
      O: TObj;
      X: IRef;
      P: TProc;
      C: TClosure;
    constructor TObj.Create(I: IRef; B: Int);
    begin
      WriteLn('create ', I = nil, ' ', B)
    end;
    function TObj.V(A: Int; I: IRef; B: Int): Int;
    begin
      WriteLn(A, ' ', I = nil, ' ', B);
      Result := B
    end;
    function TObj.W(A, B, C, D, E, F: Int; I: IRef; G: Int): Int;
    begin
      WriteLn(A + B + C + D + E + F, ' ', I = nil, ' ', G);
      Result := G
    end;
    procedure TObj.S(I: IRef; B: Int);
    begin
      WriteLn('static ', I = nil, ' ', B)
    end;
    procedure Plain(I: IRef; B: Int);
    begin
      WriteLn('plain ', I = nil, ' ', B)
    end;
    procedure Shared(const I: IRef; const B: Int);
    begin
      WriteLn('const ', I = nil, ' ', B)
    end;
    procedure Stacked(A, B, C, D, E, F, G: Int; I: IRef; H: Int);
    begin
      WriteLn('stack ', A + B + C + D + E + F + G, ' ', I = nil, ' ', H)
    end;
    begin
      O := TObj.Create(nil, 1);
      X := O;
      O.V(2, nil, 3);
      X.V(4, nil, 5);
      O.W(1, 2, 3, 4, 5, 6, nil, 7);
      Plain(nil, 8);
      Shared(nil, 9);
      Stacked(1, 2, 3, 4, 5, 6, 7, nil, 10);
      TObj.S(nil, 11);
      P := @Plain;
      P(nil, 12);
      C := procedure(I: IRef; B: Int) begin WriteLn('closure ', I = nil, ' ', B) end;
      C(nil, 13)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'create True 1' + LE +
    '2 True 3' + LE +
    '4 True 5' + LE +
    '21 True 7' + LE +
    'plain True 8' + LE +
    'const True 9' + LE +
    'stack 28 True 10' + LE +
    'static True 11' + LE +
    'plain True 12' + LE +
    'closure True 13' + LE, 0);
end;

initialization
  RegisterTest(TE2EInterfaceTests);

end.
