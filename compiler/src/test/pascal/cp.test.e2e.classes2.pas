{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.classes2;

{ E2E tests for class features: milestone programs, multi-type blocks,
  ToString, InheritsFrom, is/as, inheritance, interfaces, and Supports. }

interface

uses
  blaise.testing, classes, sysutils, cp.test.e2e.base;

type
  [Threaded]
  TE2EClasses2Tests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { a method call's receiver is evaluated before its arguments, as in FPC
      and on arm64: a receiver call that changes an argument's variable is
      seen by the argument, in a statement, an expression, the >6-slot path,
      a nested call and through a default-property setter (x86-64 evaluated
      the arguments first) }
    procedure TestRun_CallReceiverEvaluatedBeforeArgs;
    { methods named Write and WriteLn (and a static Write overload) called
      bare inside their class run the methods, beside the built-ins called
      as System.Write and bare outside (an internal error: "Write/WriteLn
      argument of a type with no text form") }
    procedure TestRun_MethodNamedWrite_CallsTheMethod;
    { metaclass values in static- and dynamic-array elements, written by
      element store and by a literal, read back and compared }
    procedure TestRun_MetaclassArrayElements;
    { nil in a class reference: assigned, passed, as a parameter's default,
      compared, and a field reset to it }
    procedure TestRun_MetaclassNil;
    { ClassName and ClassType on a class reference: the static class for a
      type name, the dynamic class for a metaclass value held in a global,
      a local, a parameter (value, var, const), a field, an element and a
      call result (BUG-20261214-metaclass-classname) }
    procedure TestRun_ClassNameOnClassRef;
    { Class and record array consts written with a named array type
      (const CA: TArr = (...), const CN: TNames = (...)), read qualified, bare
      inside a method, passed as an open array and iterated.  The declaration was
      rejected ("Unknown element type ''"), and a member const array passed as an
      open array or iterated failed to compile on both ISAs ("address of an
      unresolved field" / "var/out field argument has no resolved field info"). }
    procedure TestRun_MemberArrayConst_NamedArrayType;
    { Inside a method a record field shadows a same-named global for a field
      access, directly and inside a closure: R.N and R.A[1] read and wrote the
      GLOBAL R (while the deeper R.In1.N reached the field), on both ISAs. }
    procedure TestRun_RecordField_ShadowsGlobal_InFieldAccess;
    procedure TestRun_ClassARC_ReleaseTiming;
    procedure TestRun_ClassBasics_Combined;
    { method pointers ('of object'); moved from cp.test.proctypes_ofobject,
      where they ran through a private GenIR -> qbe -> link pipeline }
    procedure TestRun_MethodPtr_NoArgs;
    procedure TestRun_MethodPtr_WithArgs;
    procedure TestRun_MethodPtr_PreservesSelf;
    procedure TestRun_MethodPtrField_RoundTrip;
    procedure TestRun_MethodPtrField_DirectCall_StmtForm;
    procedure TestRun_MethodPtr_BothHalvesEveryShape;
    procedure TestRun_MethodAddress_PublishedTable;
    procedure TestRun_Metaclass_EqualityClassCreateAndFree;
    procedure TestRun_AliasConstructor_RunsUserCtor;
    procedure TestRun_Phase2Milestone_Stdout;
    procedure TestRun_Phase2Milestone_Valgrind;
    procedure TestRun_Phase3Milestone_Stdout;
    procedure TestRun_Phase3Milestone_Valgrind;
    procedure TestRun_MultiTypeBlock_BothClassesWork;
    procedure TestRun_ForwardClass_CaseDifferentSpelling_RunsClean;
    procedure TestRun_ForwardClass_InUnitImplementation_RunsClean;
    { a forward class or interface hides a used unit's type of its name, as
      a full declaration does ("Duplicate type name 'TNode'") }
    procedure TestRun_ForwardTypes_HideAUsedUnitsTypes;
    { A const, var or type section straight after a method heading in a class
      is the class's, unless a `begin` follows it (an inline body's locals). }
    procedure TestRun_ClassSectionsAfterMethod_RunsClean;
    procedure TestRun_ToString_DefaultReturnsClassName;
    procedure TestRun_ToString_OverrideDispatchedVirtually;
    procedure TestRun_ToString_InheritedOverrideStillReached;
    procedure TestRun_InheritsFrom_SameClass_ReturnsTrue;
    procedure TestRun_InheritsFrom_Parent_ReturnsTrue;
    procedure TestRun_InheritsFrom_GrandParent_ReturnsTrue;
    procedure TestRun_InheritsFrom_Unrelated_ReturnsFalse;
    procedure TestRun_InheritsFrom_Reverse_ReturnsFalse;
    procedure TestRun_InheritsFrom_ClassType_Works;
    procedure TestRun_Is_CorrectSubclass_True;
    procedure TestRun_Is_WrongClass_False;
    procedure TestRun_As_DowncastCallsMethod;
    procedure TestRun_Inherited_CallsParentMethod;
    { inherited call whose Self + args exceed 6 integer registers must spill
      the overflow args to the stack (native arg-register overflow). }
    procedure TestRun_Inherited_ManyArgs_SpillsToStack;
    procedure TestRun_Inherited_VarParam_PassesByReference;
    procedure TestRun_Virtual_OverrideDispatch;
    procedure TestRun_MultiLevel_Inheritance_Chain;
    procedure TestRun_Interface_Dispatch_CallsImpl;
    procedure TestRun_Interface_ARC_NoLeak;
    procedure TestRun_Interface_GlobalNil_LinksAndRuns;
    procedure TestRun_Interface_Is_As_Roundtrip;
    procedure TestRun_Interface_MethodParam_ByValue_Dispatches;
    procedure TestRun_Supports_TwoArg_BooleanResult;
    procedure TestRun_Supports_ThreeArg_AssignsAndCalls;
    procedure TestRun_ConstructorOverload_PicksCorrectArity;
    { A var class parameter aliases the caller's variable: the callee can
      allocate into it (store through the address with ARC) and the caller
      sees the new instance.  Exercises the var-class read (double deref)
      and the ARC store-through-address discipline. }
    procedure TestRun_VarClassParam_CalleeAllocatesForCaller;
    { Regression: native backend passed float args to methods/constructors via
      integer registers instead of the SysV xmm registers — a literal crashed
      codegen, a variable silently used the wrong register. }
    procedure TestRun_MethodFloatArg_Literal_PassedInXmm;
    procedure TestRun_MethodFloatArg_Variable_PassedInXmm;
    procedure TestRun_ConstructorFloatArg_Literal_StoredCorrectly;
    procedure TestRun_ConstructorFloatArg_Variable_StoredCorrectly;
    procedure TestRun_MethodMixedIntFloatString_RegistersInterleave;
    procedure TestRun_MethodMultipleFloats_UseXmm0AndXmm1;
    { >6-register-slot overflow path with float args: the integer args beyond
      the 6 integer registers spill to the stack while floats still take xmm
      registers, so the spill layout must classify by SysV class, not by
      argument position. }
    procedure TestRun_MethodOverflowFloatArgs_Pass;
    procedure TestRun_ConstructorOverflowFloatArgs_Pass;
    procedure TestRun_InheritedOverflowFloatArgs_Pass;
    { Regression: a virtual method called via implicit Self (unqualified
      Foo(), no Self. prefix) must dispatch through the vtable, exactly as
      Self.Foo() does — otherwise it binds the declaring class statically,
      silently breaking polymorphism (and link-failing for an abstract base). }
    procedure TestRun_ImplicitSelfVirtual_DispatchesOverride;
    procedure TestRun_ImplicitSelfAbstractVirtual_LinksAndDispatches;
    procedure TestRun_ImplicitSelfVirtual_NonVirtualStaysStatic;
    procedure TestRun_ImplicitSelfVirtual_IntfReturn_Dispatches;
    procedure TestRun_ImplicitSelfVirtual_RecordReturn_Dispatches;
    procedure TestRun_MethodReadsProgramGlobal;
    procedure TestRun_VarParam_ClassFields_WritebackVisible;
    { Name-resolution priority for unqualified calls inside a class
      method.  Adjacent-level distinctions, top wins:
        1. local vars / parameters
        2. implicit Self.member (incl. inherited via class chain)
        3. program-level / uses-clause unit exports
      Sub-distinctions inside level 2 (own vs parent), and level 3
      (program vs uses-clause), depend on orthogonal mechanisms
      (virtual dispatch; Blaise's duplicate-identifier rule for
      program-level shadowing of unit exports).  They're worth
      pinning separately when their own bugs surface.

      Cross-unit visibility (private skipped, protected accessible to
      subclasses) is a follow-up commit. }
    procedure TestRun_LocalVar_ShadowsOwnMethod;
    procedure TestRun_ParentMethod_ShadowsProgramProc;
    procedure TestRun_Field_ShadowsBuiltinAndProgramProc;
    { Explicit qualifiers are unambiguous paths — the priority order
      does not apply.  Self.X must hit a class member; inherited X
      must hit a parent method.  Neither falls through to unit-level. }
    procedure TestRun_ExplicitSelf_AlwaysClassMember;
    procedure TestRun_InheritedCall_AlwaysParent;
    { Regression (issue #64): interface-typed field with same name as a
      program-level global of a different type. }
    procedure TestRun_InterfaceField_ShadowsGlobal_Dispatches;

    { Regression for graemeg/blaise#111: a child class that inherits a
      method-backed property must dispatch the getter/setter to the parent
      that declares them, not to a never-emitted child-mangled symbol. }
    procedure TestRun_InheritedProperty_AccessorsResolveToParent;

    { Class const accessed via the type name (TThing.MaxCount): native
      backend lacked the IsConstant case (codegen error), QBE mis-emitted
      string class consts (invalid IR + phantom _StringRetain). }
    procedure TestRun_ClassConst_IntViaType;
    procedure TestRun_ClassConst_StringViaType;
    procedure TestRun_ClassConst_ViaInstanceAndType;
    { Every scalar member-const kind reads its value -- through the type,
      an instance and bare inside a method -- with float elements of a
      member const array.  Floats, Booleans and folded expressions read 0. }
    procedure TestRun_ClassConst_EveryScalarKind;
    { A float-returning call through a procedural FIELD of Self, bare
      inside a method (FFn(X) + 1), plain and method-pointer, Double and
      Single: arm64 refused it in a float context. }
    procedure TestRun_ProcField_FloatResult_ImplicitSelf;
    { Constructors by declaration, not by name: a static factory named
      Create* returned a fresh EMPTY object; `constructor Init` could not
      be called through its type or a metaclass variable. }
    procedure TestRun_CtorIdentity_ByKeyword;

    { Interface properties: read/write through the interface variable. }
    procedure TestRun_InterfaceProperty_ReadWrite;
    { Accessor names with non-declared casing must still link (symbols are
      case-sensitive; Pascal resolution is not), and program-level classes
      implementing interfaces must link when units are in the uses chain
      (program-scope symbols carry no unit prefix). }
    procedure TestRun_InterfaceProperty_CaseMismatchAndUses;

    { Statement-position method call through a non-Self interface field:
      H.S.Note(); — expression position already worked. }
    procedure TestRun_InterfaceFieldCall_StatementPosition;

    { var-param class: field reads/writes must double-deref (slot -> caller
      var -> instance); single-deref corrupted the caller frame. }
    procedure TestRun_VarParamClass_FieldReadWrite;
    { Nested proc with captured vars AND regular params: signature emission. }
    procedure TestRun_NestedProc_CaptureAndParams;
    { a nested routine reads and writes its enclosing function's Result --
      Integer, a static array and a managed sret record -- including two
      levels down and a nested function's own Result beside it }
    procedure TestRun_NestedRoutine_EnclosingResult;
    procedure TestRun_BareRecordFieldReceiver_InMethod;
    procedure TestRun_NestedPointerAlias_ToLaterRecord;
    { SizeOf, High and Low of a bare nested type inside a method and in
      a method's constant }
    procedure TestRun_NestedTypeIntrinsics_InMethod;
    { var Double param (pointer arrives in an int register, not xmm) and
      captured float read/write through the _cap_ slot. }
    procedure TestRun_VarParamFloat_CapturedFloat;
    { var-param dynamic array: element writes and SetLength must reach the
      caller's array (slot -> caller var -> data pointer). }
    procedure TestRun_VarParamDynArray_WriteAndGrow;
    { var-param static array element write and var-param PChar byte write. }
    procedure TestRun_VarParamStaticArray_PChar;
    { var-param interface: method dispatch and reassignment through the
      var param must reach the caller's variable. }
    procedure TestRun_VarParamInterface_DispatchAndReassign;
    procedure TestRun_DynArrayStore_VarOutParamAndSelfField;

    { Metaclass-var constructor dispatch: cls.Create() runs the most-derived
      ctor body via vtable (implicitly virtual), not the base ctor statically. }
    procedure TestRun_MetaclassCreate_DispatchesToDerived;
    { Metaclass-var ctor with args: cls.Create(N) passes args correctly. }
    procedure TestRun_MetaclassCreate_WithArgs;
    { Metaclass-var ctor in statement position (result discarded): allocates,
      dispatches the most-derived ctor, then frees the instance. }
    procedure TestRun_MetaclassCreate_StatementDiscardsResult;
    { Create through a class reference held in a field of Self, a field, an
      element, a call result and a var parameter, as a statement and as an
      expression: the derived virtual constructor runs with its arguments
      (and a defaulted one), and every instance is freed }
    procedure TestRun_MetaclassCreate_ExpressionReceivers;
    { TFoo.Create(args); discarded: the constructor runs and the object is
      freed, unless the constructor kept a reference (a self-registering
      object stays alive in its registry) }
    procedure TestRun_DiscardedTypeNameCreate;
    { a static method through a class reference held in a variable, a field,
      an element and a call result, as a statement and an expression: bound
      to the reference's declared class }
    procedure TestRun_StaticMethodViaClassRef;
    { one constructor calling another on Self, explicitly and bare }
    procedure TestRun_CtorChaining;
    { Direct TFoo.Create stays static (no vtable dispatch). }
    procedure TestRun_DirectCreate_StaysStatic;
    { ClassCreate builtin still works (backwards compat) and now dispatches
      the ctor body via vtable too. }
    procedure TestRun_ClassCreate_StillWorks;
    { Forward class declaration with a managed (string) field: the forward
      stub must complete into the same type so the full class — including its
      ARC field — compiles and runs correctly. }
    procedure TestRun_ForwardClass_MutualRefRuns;

    { Implicit Int64/Integer→float conversion when the assignment target is a
      class FIELD (both Self.Field and bare implicit-Self forms), for Double
      and Single fields.  Regression: QBE deposited the raw integer bits into
      the float slot; native stored a Double into a Single slot (movss of a
      double) without narrowing. }
    procedure TestRun_IntToFloatField_Converts;
    procedure TestRun_SelfIndexedRecordFieldAssign;
    { BUG-037: an unqualified call to a method must not be shadowed by a
      same-named PROGRAM-LEVEL variable (case-insensitive: global LOG vs
      method Log).  Locals/params still shadow methods. }
    procedure TestRun_UnqualifiedMethodCall_GlobalVarSameName;
    procedure TestRun_UnqualifiedFuncCall_GlobalVarSameName;
    { Inc/Dec on an explicit field RECEIVER: Inc(H.FCount) on a class instance,
      Inc(R.RI[1]) / Inc(R.RD[1],5) on static/dyn array fields.  The native
      EmitIncDec branch hand-rolled the slot address and dropped both
      IsClassAccess handling (wrote beside the receiver's pointer slot) and the
      IsArrayAccess subscript (BUG-20260723-native-incdec-field-receiver). }
    procedure TestRun_IncDec_FieldReceiver;
    { In-place l-value ops AND reads on an implicit-Self CLASS-typed field
      (FInner.Count, FInner.Dyn[0]) inside a method.  QBE's EmitLValueAddr and
      field-read arms tested IsClassAccess/whole-field before IsImplicitSelf,
      so it either emitted a load of a nonexistent %_var_<field> (l-value) or
      dropped the array subscript and returned the data pointer (read)
      (BUG-20260723-qbe-lvalue-implicitself-classfield). }
    procedure TestRun_ImplicitSelf_ClassField_LValueAndRead;
    { Address-of a subscripted array field of an implicit-Self class field:
      P := @FInner.Arr[1] / @FInner.Dyn[1] inside a method.  QBE's
      EmitAddrOfExpr tested IsClassAccess before IsImplicitSelf, loading a
      nonexistent %_var_<field> (BUG-20260723-qbe-addrof-implicitself-classfield-elem). }
    procedure TestRun_AddrOf_ImplicitSelf_ClassFieldElem;
    { a cast through an alias declared in a unit's implementation section:
      arm64 re-resolved the cast's name in the program's table, found
      nothing, and stopped with an internal error }
    procedure TestRun_CastThroughImplSectionAlias;
    { a method declared 'reintroduce; virtual;' takes a NEW slot that hides
      the ancestor's: a call through the descendant's type reaches it, an
      override below it fills that slot, and a call through the ancestor's
      type keeps the ancestor's slot.  Both resolved the name to the
      ancestor's slot, so the reintroduced method was unreachable and the
      override replaced the ancestor's method instead }
    procedure TestRun_ReintroducedVirtual_TakesNewSlot;
  end;

implementation

procedure TE2EClasses2Tests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-classes2');
end;

const
  LE = #10;

  SrcMultiTypeBlock =
    '''
        program Prg;
        type
          TCounter = class
            FN: Int32;
            procedure Inc;
            begin Self.FN := Self.FN + 1 end;
            property Value: Int32 read FN;
          end;
        var N: Int32;
        type
          TDoubler = class
            function Double(X: Int32): Int32;
            begin Result := X * 2 end;
          end;
        var
          C: TCounter;
          D: TDoubler;
        begin
          C := TCounter.Create();
          D := TDoubler.Create();
          C.Inc(); C.Inc(); C.Inc();
          N := D.Double(C.Value);
          WriteLn(N)
        end.
        ''';

  { Forward-declared TNode referenced by TEdge before its full definition,
    then completed with a managed (string) field and a back-reference. }
  SrcForwardClass =
    '''
        program Prg;
        type
          TNode = class;
          TEdge = class
            Target: TNode;
          end;
          TNode = class
            Name: string;
            Link: TEdge;
          end;
        var
          N: TNode;
          E: TEdge;
        begin
          N := TNode.Create();
          N.Name := 'hello';
          E := TEdge.Create();
          E.Target := N;
          N.Link := E;
          WriteLn(E.Target.Name);
          N.Free();
          E.Free()
        end.
        ''';

  SrcToStringDefault = '''
    program Prg;
    type
      TFoo = class end;
      TBar = class(TFoo) end;
    var F: TFoo; B: TBar;
    begin
      F := TFoo.Create();
      WriteLn(F.ToString());
      B := TBar.Create();
      WriteLn(B.ToString())
    end.
    ''';

  SrcToStringOverride = '''
    program Prg;
    type
      TFoo = class
        function ToString: string; override;
      end;
      TBar = class(TFoo)
        function ToString: string; override;
      end;
      function TFoo.ToString: string;
      begin Result := 'foo!' end;
      function TBar.ToString: string;
      begin Result := 'bar!' end;
    var F: TFoo; B: TFoo;
    begin
      F := TFoo.Create();
      WriteLn(F.ToString());
      B := TBar.Create();
      WriteLn(B.ToString())
    end.
    ''';

  SrcToStringInheritedOverride = '''
    program Prg;
    type
      TFoo = class
        function ToString: string; override;
      end;
      TBar = class(TFoo) end;
      function TFoo.ToString: string;
      begin Result := 'foo override' end;
    var F: TFoo; B: TFoo;
    begin
      F := TFoo.Create();
      WriteLn(F.ToString());
      B := TBar.Create();
      WriteLn(B.ToString())
    end.
    ''';

  SrcInheritsFromBase =
    '''
        program Prg;
        type TBase = class end;
        var B: TBase;
        begin
          B := TBase.Create();
          if B.InheritsFrom(TBase) then
            WriteLn('yes')
          else
            WriteLn('no');
          B.Free();
        end.
        ''';

  SrcInheritsFromParent =
    '''
        program Prg;
        type TBase = class end;
             TChild = class(TBase) end;
        var C: TChild;
        begin
          C := TChild.Create();
          if C.InheritsFrom(TBase) then
            WriteLn('yes')
          else
            WriteLn('no');
          C.Free();
        end.
        ''';

  SrcInheritsFromGrandParent =
    '''
        program Prg;
        type TBase = class end;
             TChild = class(TBase) end;
             TGrandChild = class(TChild) end;
        var G: TGrandChild;
        begin
          G := TGrandChild.Create();
          if G.InheritsFrom(TBase) then
            WriteLn('yes')
          else
            WriteLn('no');
          G.Free();
        end.
        ''';

  SrcInheritsFromUnrelated =
    '''
        program Prg;
        type TBase = class end;
             TUnrelated = class end;
        var B: TBase;
        begin
          B := TBase.Create();
          if B.InheritsFrom(TUnrelated) then
            WriteLn('yes')
          else
            WriteLn('no');
          B.Free();
        end.
        ''';

  SrcInheritsFromReverse =
    '''
        program Prg;
        type TBase = class end;
             TChild = class(TBase) end;
        var B: TBase;
        begin
          B := TBase.Create();
          if B.InheritsFrom(TChild) then
            WriteLn('yes')
          else
            WriteLn('no');
          B.Free();
        end.
        ''';

  SrcInheritsFromClassType =
    '''
        program Prg;
        type TBase = class end;
             TChild = class(TBase) end;
        var C: TChild;
            CT: Pointer;
        begin
          C := TChild.Create();
          CT := C.ClassType;
          if CT.InheritsFrom(TBase) then
            WriteLn('yes')
          else
            WriteLn('no');
          C.Free();
        end.
        ''';

  SrcIsTrue = '''
    program Prg;
    type
      TAnimal = class end;
      TDog = class(TAnimal) end;
    var D: TAnimal;
    begin
      D := TDog.Create();
      if D is TDog then WriteLn('yes');
      D.Free()
    end.
    ''';

  SrcIsFalse = '''
    program Prg;
    type
      TAnimal = class end;
      TDog = class(TAnimal) end;
      TCat = class(TAnimal) end;
    var D: TAnimal;
    begin
      D := TDog.Create();
      if D is TCat then WriteLn('yes') else WriteLn('no');
      D.Free()
    end.
    ''';

  SrcAsDowncast = '''
    program Prg;
    type
      TBase = class
        function Name: string; virtual;
      end;
      TChild = class(TBase)
        FVal: Int;
        function Name: string; override;
      end;
    function TBase.Name: string;
    begin Result := 'base' end;
    function TChild.Name: string;
    begin Result := 'child' end;
    var B: TBase;
    begin
      B := TChild.Create();
      WriteLn((B as TChild).Name());
      B.Free()
    end.
    ''';

  SrcInherited = '''
    program Prg;
    type
      TBase = class
        function Val: Int; virtual;
      end;
      TChild = class(TBase)
        function Val: Int; override;
      end;
    function TBase.Val: Int;
    begin Result := 10 end;
    function TChild.Val: Int;
    var B: Int;
    begin
      inherited Val();
      B := Result;
      Result := B + 5
    end;
    var C: TChild;
    begin
      C := TChild.Create();
      WriteLn(C.Val());
      C.Free()
    end.
    ''';

  { Regression: an `inherited Method(args)` call whose Self + args occupy more
    than the 6 integer argument registers.  The native inherited-call sequence
    only handled the all-in-registers case (it popped every slot into a
    register, walking past the 6 available), so an inherited call with 6+ args
    aborted codegen ("arg register index 6 out of range").  Here Self + 7 ints
    = 8 register slots, forcing the overflow to spill to the stack.  TBase.Sum
    = 1+..+7 = 28; TChild.Sum doubles it via inherited => 56. }
  SrcInheritedManyArgs = '''
    program Prg;
    type
      TBase = class
        function Sum(a, b, c, d, e, f, g: Int): Int; virtual;
      end;
      TChild = class(TBase)
        function Sum(a, b, c, d, e, f, g: Int): Int; override;
      end;
    function TBase.Sum(a, b, c, d, e, f, g: Int): Int;
    begin Result := a + b + c + d + e + f + g end;
    function TChild.Sum(a, b, c, d, e, f, g: Int): Int;
    begin Result := inherited Sum(a, b, c, d, e, f, g) * 2 end;
    var o: TChild;
    begin
      o := TChild.Create();
      WriteLn(o.Sum(1, 2, 3, 4, 5, 6, 7));
      o.Free()
    end.
    ''';

  { Regression: `inherited Foo(X)` where the parent method has a var/out param.
    The inherited-call arg loop had no var-param branch, so it passed the
    loaded VALUE (a `w`) where the callee expects an address (`l`) — the parent
    then dereferenced a small integer as a pointer and the program crashed. }
  SrcInheritedVarParam = '''
    program Prg;
    type
      TBase = class
        procedure Bump(var X: Int); virtual;
      end;
      TDer = class(TBase)
        procedure Bump(var X: Int); override;
      end;
    procedure TBase.Bump(var X: Int);
    begin X := X + 10 end;
    procedure TDer.Bump(var X: Int);
    begin
      inherited Bump(X);
      X := X + 1
    end;
    var
      D: TDer;
      N: Int;
    begin
      D := TDer.Create();
      N := 5;
      D.Bump(N);
      WriteLn(N);
      D.Free()
    end.
    ''';

  SrcVirtualOverride = '''
    program Prg;
    type
      TShape = class
        function Area: Int; virtual;
      end;
      TSquare = class(TShape)
        FSide: Int;
        function Area: Int; override;
      end;
    function TShape.Area: Int;
    begin Result := 0 end;
    function TSquare.Area: Int;
    begin Result := FSide * FSide end;
    var S: TShape;
    begin
      S := TSquare.Create();
      TSquare(S).FSide := 4;
      WriteLn(S.Area());
      S.Free()
    end.
    ''';

  SrcMultiLevelChain = '''
    program Prg;
    type
      TA = class
        function Lvl: Int; virtual;
      end;
      TB = class(TA)
        function Lvl: Int; override;
      end;
      TC = class(TB)
        function Lvl: Int; override;
      end;
    function TA.Lvl: Int; begin Result := 1 end;
    function TB.Lvl: Int; begin Result := 2 end;
    function TC.Lvl: Int; begin Result := 3 end;
    var A: TA;
    begin
      A := TC.Create();
      WriteLn(A.Lvl());
      A.Free()
    end.
    ''';

  SrcIntfDispatch = '''
    program Prg;
    type
      IGreeter = interface
        procedure Greet;
      end;
      THello = class(TObject, IGreeter)
        procedure Greet;
      end;
    procedure THello.Greet;
    begin WriteLn('hello') end;
    var G: IGreeter;
        H: THello;
    begin
      H := THello.Create();
      G := H;
      G.Greet();
      H.Free()
    end.
    ''';

  { Regression: assigning nil to an interface-typed GLOBAL variable.  An
    interface global is emitted as a fat-pointer pair ($G_obj / $G_itab); the
    `:= nil` path previously fell through to a scalar store against a bare $G
    symbol with no data definition, causing an undefined-reference link error.
    Must be an e2e test: the IR-only harness never links, so it cannot see it. }
  SrcIntfGlobalNil = '''
    program Prg;
    type
      ISpeaker = interface
        procedure Speak;
      end;
      TSpeaker = class(TObject, ISpeaker)
        procedure Speak;
      end;
    procedure TSpeaker.Speak;
    begin WriteLn('spoke') end;
    var G: ISpeaker;
    begin
      G := TSpeaker.Create();
      G.Speak();
      G := nil;
      WriteLn('after nil')
    end.
    ''';

  SrcIntfIsAs = '''
    program Prg;
    type
      IPrinter = interface
        procedure Print;
      end;
      TPrinter = class(TObject, IPrinter)
        procedure Print;
      end;
    procedure TPrinter.Print;
    begin WriteLn('printing') end;
    var
      Obj: TObject;
      P: IPrinter;
    begin
      Obj := TPrinter.Create();
      if Obj is IPrinter then
      begin
        P := Obj as IPrinter;
        P.Print()
      end;
      Obj.Free()
    end.
    ''';

  { Regression: a class METHOD taking a by-value interface parameter.  The
    method-codegen path emitted the param as a single `w` slot instead of the
    two-slot fat pointer the standalone-routine path uses, so QBE rejected the
    `storel %_par_X` ("invalid type for first operand") and the program failed
    to compile.  The method must receive obj+itab and dispatch through them. }
  SrcIntfMethodParam = '''
    program Prg;
    type
      IGreeter = interface
        function Greet: Int;
      end;
      THello = class(TObject, IGreeter)
        function Greet: Int;
      end;
      TUser = class
        function Use(G: IGreeter): Int;
      end;
    function THello.Greet: Int;
    begin Result := 42 end;
    function TUser.Use(G: IGreeter): Int;
    begin Result := G.Greet() + 1 end;
    var
      H: THello;
      I: IGreeter;
      U: TUser;
    begin
      H := THello.Create();
      I := H;
      U := TUser.Create();
      WriteLn(U.Use(I))
    end.
    ''';

  { Regression (issue #64): class has an interface-typed field 'im' AND the
    program declares a same-named global variable 'im' of the class type.
    Inside the constructor and a method, bare 'im' must resolve to the field
    (Iprinter), not the global (Tmi).  Previously the semantic analyser found
    the global first and reported a type-mismatch. }
  SrcIntfFieldShadowsGlobal = '''
    program Prg;
    type
      Iprinter = interface
        procedure print;
      end;
      Toutput = class(TObject, Iprinter)
        procedure print;
      end;
      Tmi = class
        im: Iprinter;
        constructor create(am: Iprinter);
        procedure use;
      end;
    procedure Toutput.print;
    begin
      WriteLn('printed');
    end;
    constructor Tmi.Create(am: Iprinter);
    begin
      im := am;
    end;
    procedure Tmi.use;
    begin
      im.print();
    end;
    var
      im: Tmi;
    begin
      im := Tmi.Create(Toutput.Create());
      im.use();
    end.
    ''';

  SrcSupportsTwoArgRun = '''
    program Prg;
    type
      IGreeter = interface
        procedure Greet;
      end;
      THello = class(TObject, IGreeter)
        procedure Greet;
      end;
    procedure THello.Greet;
    begin WriteLn('hello') end;
    var Obj: TObject;
    begin
      Obj := THello.Create();
      if Supports(Obj, IGreeter) then
        WriteLn('yes')
      else
        WriteLn('no');
      Obj.Free()
    end.
    ''';

  SrcSupportsThreeArgRun = '''
    program Prg;
    type
      IGreeter = interface
        procedure Greet;
      end;
      THello = class(TObject, IGreeter)
        procedure Greet;
      end;
    procedure THello.Greet;
    begin WriteLn('hello') end;
    var Obj: TObject;
        G: IGreeter;
    begin
      Obj := THello.Create();
      if Supports(Obj, IGreeter, G) then
        G.Greet()
      else
        WriteLn('no');
      Obj.Free()
    end.
    ''';

  { Constructor overload where the 2-arg variant is declared first.  The
    1-arg call site must resolve to the 1-arg constructor; otherwise the
    semantic pass rejects the program with "No default value for parameter
    'B' of 'Create'".  Picks the body via A only, so the output proves
    the 1-arg constructor body actually ran. }
  { Regression for issue #43: a class method body must be able to read and
    write a program-level global variable declared above the class type. }
  SrcMethodReadsProgramGlobal =
    '''
        program GlobalAccessBug;
        var
          gValue: Int;
        type
          TFoo = class
            function GetValue: Int;
          end;
        function TFoo.GetValue: Int;
        begin
          Result := gValue
        end;
        var
          Foo: TFoo;
        begin
          gValue := 42;
          Foo := TFoo.Create();
          WriteLn(Foo.GetValue());
          Foo.Free()
        end.
        ''';

  SrcVarParamClassFields =
    '''
        program VarParamClassFields;
        procedure Fill(var V: Int64; var F: Boolean);
        begin
          V := 4096;
          F := True
        end;
        type
          TNode = class
            Value: Int64;
            IsBig: Boolean;
          end;
        var N: TNode;
        begin
          N := TNode.Create();
          Fill(N.Value, N.IsBig);
          WriteLn(N.Value);
          WriteLn(N.IsBig);
          N.Free()
        end.
        ''';

  { ----- Name-resolution priority (Option A: single-program tests).
    Visibility (private / protected across units) is a follow-up. ----- }

  { Level 1 beats level 2: a local procedural-typed variable shadows a
    class method of the same name.  This is the use case in
    blaise.testing.TTestCase.RunTest (`var Run: TRunMethod`). }
  SrcResolve_LocalVar_OverOwnMethod =
    '''
        program ResLocalVar;
        function Helper: Int;
        begin Result := 42 end;
        type
          TFn  = function: Int;
          TFoo = class
            function Compute: Int;
            function Run: Int;
          end;
        function TFoo.Compute: Int;
        begin Result := 100 end;
        function TFoo.Run: Int;
        var Compute: TFn;
        begin
          Compute := @Helper;
          Result  := Compute()
        end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          WriteLn(F.Run());
          F.Free()
        end.
        ''';

  { Level 2 beats level 3: a class method shadows a program-level
    proc.  A subclass with no own method X but with an inherited X
    (and a program-level proc X also in scope) — the unqualified call
    inside the subclass binds to the inherited method, not the
    program-level proc.  Pre-fix, the global lookup ran first and
    bound to the program-level Tag (output '1'); post-fix the
    implicit-Self check finds parent.Tag and wins (output '2'). }
  { A class field shadows a built-in routine (Pos, Copy, Format, Trim,
    Length) and a program-level function (Count) of the same name inside
    the class's methods: written, read, as a method receiver (statement
    and expression), as a record base and as an array base.  A local
    variable still beats the field
    (BUG-20261103-field-named-like-builtin: "'Pos' is not a variable"). }
  SrcResolve_Field_OverBuiltin =
    '''
        program ResFieldOverBuiltin;
        function Count(): Int;
        begin Result := 99 end;
        type
          TRec = record N: Int; end;
          TBox = class
            V: Int;
            procedure Bump();
            function Get(): Int;
          end;
          TScan = class
            Pos: Int;
            Count: Int;
            Copy: string;
            Format: TBox;
            Trim: TRec;
            Length: array of Int;
            procedure Step();
            function Get(): Int;
          end;
        procedure TBox.Bump();
        begin V := V + 7 end;
        function TBox.Get(): Int;
        begin Result := V end;
        procedure TScan.Step();
        begin
          Pos := Pos + 1;
          Count := Pos * 10;
          Copy := 'c' + IntToStr(Count);
          Format := TBox.Create();
          Format.Bump();
          Trim.N := Format.Get() + Trim.N;
          SetLength(Length, 2);
          Length[1] := Trim.N * 2
        end;
        function TScan.Get(): Int;
        var Copy: Int;
        begin
          Copy := 5;
          Result := Pos + Count + Copy + Length[1]
        end;
        var S: TScan;
        begin
          S := TScan.Create();
          S.Step();
          WriteLn(S.Get(), ' ', S.Copy, ' ', Count(), ' ', S.Trim.N);
          S.Free()
        end.
        ''';

  SrcResolve_ParentMethod_OverProgramProc =
    '''
        program ResParentOverProgram;
        function Tag: Int;
        begin Result := 1 end;
        type
          TParent = class
            function Tag: Int;
            function Echo: Int;
          end;
          TChild = class(TParent)
          end;
        function TParent.Tag: Int;
        begin Result := 2 end;
        function TParent.Echo: Int;
        begin Result := Tag() end;
        var C: TChild;
        begin
          C := TChild.Create();
          WriteLn(C.Echo());
          C.Free()
        end.
        ''';

  { `inherited X;` is an explicit qualifier that calls the parent's X
    statically — does NOT go through subclass override, does NOT fall
    through to any program-level X.  Statement form is used because
    Blaise doesn't yet parse `inherited X` in expression context;
    parent's body sets Result, which Child.FromInh returns. }
  SrcResolve_InheritedAlwaysParent =
    '''
        program ResInherited;
        type
          TParent = class
            function Tag: Int;
          end;
          TChild = class(TParent)
            function Tag: Int;
            function FromInh: Int;
          end;
        function TParent.Tag: Int;
        begin Result := 1 end;
        function TChild.Tag: Int;
        begin Result := 2 end;
        function TChild.FromInh: Int;
        begin
          inherited Tag()
        end;
        var C: TChild;
        begin
          C := TChild.Create();
          WriteLn(C.FromInh());
          C.Free()
        end.
        ''';

  { Self.X is an explicit path: it MUST resolve to a member of Self's
    class hierarchy, regardless of any same-named local var that
    would otherwise win in the unqualified priority order. }
  SrcResolve_ExplicitSelf_AlwaysClassMember =
    '''
        program ResExplicitSelf;
        type
          TFoo = class
            function Compute: Int;
            function Run: Int;
          end;
        function TFoo.Compute: Int;
        begin Result := 200 end;
        function TFoo.Run: Int;
        var Compute: Int;
        begin
          Compute := 7;
          Result  := Self.Compute()
        end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          WriteLn(F.Run());
          F.Free()
        end.
        ''';


  SrcCtorOverloadArity =
    '''
        program Prg;
        type
          TFoo = class
            FA: Int;
            constructor Create(A: Int; B: Int); overload;
            constructor Create(A: Int); overload;
          end;
          constructor TFoo.Create(A: Int; B: Int);
          begin Self.FA := A + B end;
          constructor TFoo.Create(A: Int);
          begin Self.FA := A end;
        var F: TFoo;
        begin
          F := TFoo.Create(42);
          WriteLn(F.FA);
          F.Free()
        end.
        ''';

function LoadMilestoneFile(const APath: string; out ASrc: string): Boolean;
var Lst: TStringList;
begin
  Result := False;
  if not FileExists(APath) then Exit;
  Lst := TStringList.Create();
  try
    Lst.LoadFromFile(APath);
    ASrc := Lst.Text;
    Result := True;
  finally
    Lst.Free();
  end;
end;

procedure TE2EClasses2Tests.TestRun_Phase2Milestone_Stdout;
var
  Path, Src, Output: string;
  RCode: Int;
  Expected: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Path := GetCurrentDir();
  // Walk up to project root looking for tests/phase2_milestone.pas
  while (Path <> '') and
        (not FileExists(Path + '/tests/phase2_milestone.pas')) and
        (ExtractFileDir(Path) <> Path) do
    Path := ExtractFileDir(Path);
  Path := Path + '/tests/phase2_milestone.pas';
  if not LoadMilestoneFile(Path, Src) then
  begin
    Ignore('phase2_milestone.pas not found');
    Exit;
  end;
  AssertTrue('compile+run milestone', CompileAndRun(Src, Output, RCode));
  AssertEquals('milestone exit code', 0, RCode);
  Expected :=
    'count=4' + LE +
    '--- walk ---' + LE +
    '  value=40' + LE +
    '  tag=0' + LE +
    '  marked=False' + LE +
    '  value=30' + LE +
    '  tag=1' + LE +
    '  marked=True' + LE +
    '  value=20' + LE +
    '  tag=0' + LE +
    '  marked=False' + LE +
    '  value=10' + LE +
    '  tag=0' + LE +
    '  marked=False' + LE +
    'pop=40' + LE +
    'pop=30' + LE +
    'count_after_pops=2' + LE;
  AssertEquals('milestone stdout', Expected, Output);
end;

procedure TE2EClasses2Tests.TestRun_Phase2Milestone_Valgrind;
var
  Path, Src, Log: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Path := GetCurrentDir();
  while (Path <> '') and
        (not FileExists(Path + '/tests/phase2_milestone.pas')) and
        (ExtractFileDir(Path) <> Path) do
    Path := ExtractFileDir(Path);
  Path := Path + '/tests/phase2_milestone.pas';
  if not LoadMilestoneFile(Path, Src) then
  begin
    Ignore('phase2_milestone.pas not found');
    Exit;
  end;
  { real ARC-leak guard (valgrind is blind to the mmap allocator) — runs
    regardless of valgrind availability }
  AssertLeakFreeOnAll(Src, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  if not RunUnderValgrind(Src, Log) then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('valgrind reported errors or leaks:' + LE + Log);
  end;
end;

procedure TE2EClasses2Tests.TestRun_Phase3Milestone_Stdout;
var
  Path, Src, Output: string;
  RCode: Int;
  Expected: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Path := GetCurrentDir();
  while (Path <> '') and
        (not FileExists(Path + '/tests/phase3_milestone.pas')) and
        (ExtractFileDir(Path) <> Path) do
    Path := ExtractFileDir(Path);
  Path := Path + '/tests/phase3_milestone.pas';
  if not LoadMilestoneFile(Path, Src) then
  begin
    Ignore('phase3_milestone.pas not found');
    Exit;
  end;
  AssertTrue('compile+run milestone', CompileAndRun(Src, Output, RCode));
  AssertEquals('milestone exit code', 0, RCode);
  Expected :=
    'list.count=5' + LE +
    'list[0]=10' + LE +
    'list[4]=50' + LE +
    'count_after_delete=4' + LE +
    'list[1]_after_delete=30' + LE +
    'dict.count=4' + LE +
    'beta=2' + LE +
    'has_gamma=True' + LE +
    'beta_after_update=99' + LE +
    'count_after_remove=3' + LE +
    'has_alpha_after_remove=False' + LE;
  AssertEquals('milestone stdout', Expected, Output);
end;

procedure TE2EClasses2Tests.TestRun_Phase3Milestone_Valgrind;
var
  Path, Src, Log: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Path := GetCurrentDir();
  while (Path <> '') and
        (not FileExists(Path + '/tests/phase3_milestone.pas')) and
        (ExtractFileDir(Path) <> Path) do
    Path := ExtractFileDir(Path);
  Path := Path + '/tests/phase3_milestone.pas';
  if not LoadMilestoneFile(Path, Src) then
  begin
    Ignore('phase3_milestone.pas not found');
    Exit;
  end;
  { real ARC-leak guard (valgrind is blind to the mmap allocator) — runs
    regardless of valgrind availability }
  AssertLeakFreeOnAll(Src, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  if not RunUnderValgrind(Src, Log) then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('phase3 milestone has leaks or errors:' + LE + Log);
  end;
end;

procedure TE2EClasses2Tests.TestRun_MultiTypeBlock_BothClassesWork;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcMultiTypeBlock, Output, RCode));
  AssertEquals('TCounter(3).Float64 = 6', '6', Trim(Output));
end;

procedure TE2EClasses2Tests.TestRun_ForwardTypes_HideAUsedUnitsTypes;
const
  UnitSrc = '''
    unit forwardhideu;
    interface
    type
      TNode = class X: Int; end;
      IShow = interface procedure Hide(); end;
    implementation
    end.
    ''';
  Src = '''
    program P;
    uses forwardhideu;
    type
      IShow = interface;
      TNode = class;
      TView = class(TObject, IShow)
        Node: TNode;
        procedure Show();
      end;
      IShow = interface
        procedure Show();
      end;
      TNode = class
        A, B: Int;
        View: TView;
      end;

    procedure TView.Show();
    begin
      WriteLn(Node.B);
    end;

    var
      N: TNode;
      S: IShow;
      U: forwardhideu.TNode;
    begin
      N := TNode.Create();
      N.View := TView.Create();
      N.View.Node := TNode.Create();
      N.View.Node.B := 5;
      S := N.View;
      S.Show();
      U := forwardhideu.TNode.Create();
      U.X := 7;
      WriteLn(U.X);
    end.
    ''';
var
  Outp: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('no toolchain');
    Exit;
  end;
  AssertTrue('compile', CompileAndRunWithUnit('forwardhideu', UnitSrc, Src,
    Outp, Code));
  AssertEquals('exit code', 0, Code);
  AssertEquals('output', '5' + LineEnding + '7' + LineEnding, Outp);
end;

procedure TE2EClasses2Tests.TestRun_ForwardClass_CaseDifferentSpelling_RunsClean;
begin
  { Regression for issue #162: a forward class declaration whose completing
    full declaration differs only in case must link and run.  Before the fix
    the program aborted at load time with
    `undefined symbol: _FieldCleanup.TState`. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
        program P;
        type
          TState = class;
          Tstate = class
            FName: string;
          end;
        var S: Tstate;
        begin
          S := Tstate.Create();
          S.FName := 'hello';
          WriteLn(S.FName);
          S.Free()
        end.
        ''',
    'hello' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ForwardClass_InUnitImplementation_RunsClean;
var
  UnitSrc, ProgSrc, Output: string;
  RCode: Int;
begin
  { A forward class declaration in a unit's implementation section: the
    completing declaration must carry its descriptor to codegen, which runs
    after the implementation scope is gone.  Before the fix the unit failed
    with `internal error: class 'TA' with no class descriptor`. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  UnitSrc := '''
    unit mu_fwd;
    interface
    function Run(): Int;
    implementation
    type
      TA = class;
      IB = interface;
      TA = class
        N: Int;
      end;
      IB = interface
        function Get(): Int;
      end;
    function Run(): Int;
    var
      A: TA;
    begin
      A := TA.Create();
      A.N := 42;
      Result := A.N;
    end;
    end.
    ''';
  ProgSrc := '''
    program Prg;
    uses mu_fwd;
    begin WriteLn(Run()); end.
    ''';
  AssertTrue('compile+run', CompileAndRunWithUnitNative('mu_fwd', UnitSrc, ProgSrc, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('42' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_ClassSectionsAfterMethod_RunsClean;
const
  Src = '''
    program Prg;
    type
      TBox = class
        procedure Grow();
      const
        Limit = 3;
      var
        FSize: Int;
        function Twice(): Int;
        type
          TPair = record A: Int; end;
        var
          R: TPair;
        const
          K = 2;
        begin
          R.A := FSize;
          Result := R.A * K;
        end;
      type
        TSpot = record X: Int; end;
        procedure Show();
      end;
    procedure TBox.Grow();
    begin
      FSize := FSize + Limit;
    end;
    procedure TBox.Show();
    var
      S: TSpot;
    begin
      S.X := 1;
      WriteLn(S.X);
    end;
    var
      B: TBox;
    begin
      B := TBox.Create();
      B.Grow();
      WriteLn(B.Twice());
      WriteLn(TBox.Limit);
      B.Show();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '6' + LE + '3' + LE + '1' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ToString_DefaultReturnsClassName;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcToStringDefault, 'TFoo' + LE + 'TBar' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ToString_OverrideDispatchedVirtually;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcToStringOverride, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('override reached through static base type',
    'foo!' + LE + 'bar!' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_ToString_InheritedOverrideStillReached;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcToStringInheritedOverride, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('inherited override still reached',
    'foo override' + LE + 'foo override' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_InheritsFrom_SameClass_ReturnsTrue;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritsFromBase, 'yes' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_InheritsFrom_Parent_ReturnsTrue;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritsFromParent, 'yes' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_InheritsFrom_GrandParent_ReturnsTrue;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritsFromGrandParent, 'yes' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_InheritsFrom_Unrelated_ReturnsFalse;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritsFromUnrelated, 'no' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_InheritsFrom_Reverse_ReturnsFalse;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritsFromReverse, 'no' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_InheritsFrom_ClassType_Works;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritsFromClassType, 'yes' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_Is_CorrectSubclass_True;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIsTrue, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('yes', 'yes' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Is_WrongClass_False;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIsFalse, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('no', 'no' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_As_DowncastCallsMethod;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcAsDowncast, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('child', 'child' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Inherited_CallsParentMethod;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcInherited, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('15', '15' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Inherited_ManyArgs_SpillsToStack;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritedManyArgs, '56' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_Inherited_VarParam_PassesByReference;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcInheritedVarParam, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('5+10+1', '16' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Virtual_OverrideDispatch;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcVirtualOverride, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('16', '16' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_MultiLevel_Inheritance_Chain;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcMultiLevelChain, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('3', '3' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Interface_Dispatch_CallsImpl;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIntfDispatch, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('hello', 'hello' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Interface_ARC_NoLeak;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIntfDispatch, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
end;

procedure TE2EClasses2Tests.TestRun_Interface_GlobalNil_LinksAndRuns;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIntfGlobalNil, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('spoke then after nil',
    'spoke' + LE + 'after nil' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Interface_Is_As_Roundtrip;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIntfIsAs, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('printing', 'printing' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Interface_MethodParam_ByValue_Dispatches;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIntfMethodParam, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('greet+1', '43' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Supports_TwoArg_BooleanResult;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcSupportsTwoArgRun, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('yes', 'yes' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Supports_ThreeArg_AssignsAndCalls;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcSupportsThreeArgRun, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('hello', 'hello' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_ConstructorOverload_PicksCorrectArity;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcCtorOverloadArity, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('1-arg constructor body ran', '42' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_VarClassParam_CalleeAllocatesForCaller;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TThing = class
      public
        V: Int;
      end;
    procedure EnsureThing(var T: TThing);
    begin
      if T = nil then
        T := TThing.Create();
      T.V := 7
    end;
    var X: TThing;
    begin
      X := nil;
      EnsureThing(X);
      WriteLn(X.V);
      X.Free()
    end.
    ''',
    '7' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodFloatArg_Literal_PassedInXmm;
begin
  AssertRunsOnAll(
    '''
    program c;
    type TX = class procedure Take(d: Float64); end;
    procedure TX.Take(d: Float64); begin WriteLn(d); end;
    var x: TX;
    begin x := TX.Create(); x.Take(1.5); end.
    ''',
    '1.5' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodFloatArg_Variable_PassedInXmm;
begin
  AssertRunsOnAll(
    '''
    program f;
    type TX = class procedure Take(d: Float64); end;
    procedure TX.Take(d: Float64); begin WriteLn(d); end;
    var x: TX; y: Float64;
    begin x := TX.Create(); y := 1.5; x.Take(y); end.
    ''',
    '1.5' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ConstructorFloatArg_Literal_StoredCorrectly;
begin
  AssertRunsOnAll(
    '''
    program ctl;
    type TN = class V: Float64; constructor CreateFloat(d: Float64); end;
    constructor TN.CreateFloat(d: Float64); begin V := d; end;
    var n: TN;
    begin n := TN.CreateFloat(2.5); WriteLn(n.V); end.
    ''',
    '2.5' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ConstructorFloatArg_Variable_StoredCorrectly;
begin
  AssertRunsOnAll(
    '''
    program ct;
    type TN = class V: Float64; constructor CreateFloat(d: Float64); end;
    constructor TN.CreateFloat(d: Float64); begin V := d; end;
    var n: TN; y: Float64;
    begin y := 2.5; n := TN.CreateFloat(y); WriteLn(n.V); end.
    ''',
    '2.5' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodMixedIntFloatString_RegistersInterleave;
begin
  { Exercises int + float + string interleaving: the string and Int64 take
    integer arg registers, the Double takes an xmm register, independently. }
  AssertRunsOnAll(
    '''
    program mix;
    type TX = class procedure M(const s: string; i: Int64; d: Float64); end;
    procedure TX.M(const s: string; i: Int64; d: Float64);
    begin WriteLn('s=', s, ' i=', i, ' d=', d); end;
    var x: TX;
    begin x := TX.Create(); x.M('hi', 7, 3.5); end.
    ''',
    's=hi i=7 d=3.5' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodMultipleFloats_UseXmm0AndXmm1;
begin
  { Two Double/Single args must land in distinct xmm registers (xmm0, xmm1),
    interleaved with an integer arg that consumes an integer register. }
  AssertRunsOnAll(
    '''
    program mf;
    type TX = class procedure M(a: Float64; i: Int64; b: Float64; c: Float32); end;
    procedure TX.M(a: Float64; i: Int64; b: Float64; c: Float32);
    begin WriteLn('a=', a, ' i=', i, ' b=', b, ' c=', c); end;
    var x: TX;
    begin x := TX.Create(); x.M(1.5, 9, 2.5, 3.5); end.
    ''',
    'a=1.5 i=9 b=2.5 c=3.5' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodOverflowFloatArgs_Pass;
begin
  { 9 args (5 int register, 2 float xmm, 1 int spilled to stack) plus Self:
    exercises the >6-slot overflow path with floats. i6 is the 6th integer arg
    and must reach %r9, not the stack, since the two floats consumed xmm not
    integer registers. }
  AssertRunsOnAll(
    '''
    program ovm;
    type TX = class
      procedure M(i1,i2,i3,i4,i5: Int64; d1,d2: Float64; i6: Int64);
    end;
    procedure TX.M(i1,i2,i3,i4,i5: Int64; d1,d2: Float64; i6: Int64);
    begin WriteLn(i1,' ',i2,' ',i3,' ',i4,' ',i5,' ',d1,' ',d2,' ',i6); end;
    var x: TX;
    begin x := TX.Create(); x.M(1,2,3,4,5, 6.5, 7.5, 8); end.
    ''',
    '1 2 3 4 5 6.5 7.5 8' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ConstructorOverflowFloatArgs_Pass;
begin
  AssertRunsOnAll(
    '''
    program ovc;
    type TN = class
      R: Float64;
      constructor Create(i1,i2,i3,i4,i5: Int64; d1,d2: Float64; i6: Int64);
    end;
    constructor TN.Create(i1,i2,i3,i4,i5: Int64; d1,d2: Float64; i6: Int64);
    begin R := d1 + d2 + i6; end;
    var n: TN;
    begin n := TN.Create(1,2,3,4,5, 6.5, 7.5, 8); WriteLn(n.R); end.
    ''',
    '22' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_InheritedOverflowFloatArgs_Pass;
begin
  AssertRunsOnAll(
    '''
    program ovi;
    type
      TBase = class
        procedure M(i1,i2,i3,i4,i5: Int64; d1,d2: Float64; i6: Int64); virtual;
      end;
      TDer = class(TBase)
        procedure M(i1,i2,i3,i4,i5: Int64; d1,d2: Float64; i6: Int64); override;
      end;
    procedure TBase.M(i1,i2,i3,i4,i5: Int64; d1,d2: Float64; i6: Int64);
    begin WriteLn('base ',i1,' ',d1,' ',d2,' ',i6); end;
    procedure TDer.M(i1,i2,i3,i4,i5: Int64; d1,d2: Float64; i6: Int64);
    begin inherited M(i1,i2,i3,i4,i5,d1,d2,i6); WriteLn('der ',d1,' ',d2); end;
    var x: TDer;
    begin x := TDer.Create(); x.M(1,2,3,4,5, 6.5, 7.5, 9); end.
    ''',
    'base 1 6.5 7.5 9' + LE + 'der 6.5 7.5' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ImplicitSelfVirtual_DispatchesOverride;
begin
  { TBase.Run calls Emit() unqualified; Self is a TLeaf, so the override must
    run.  A static bind would print BASE. }
  AssertRunsOnAll(
    '''
    program a;
    type
      TBase = class
        procedure Emit; virtual;
        procedure Run;
      end;
      TLeaf = class(TBase)
        procedure Emit; override;
      end;
    procedure TBase.Emit; begin WriteLn('BASE'); end;
    procedure TBase.Run;  begin Emit(); end;
    procedure TLeaf.Emit; begin WriteLn('LEAF'); end;
    var b: TBase;
    begin b := TLeaf.Create(); b.Run(); end.
    ''',
    'LEAF' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ImplicitSelfAbstractVirtual_LinksAndDispatches;
begin
  { Abstract base method has no body; an unqualified Emit(x) must vtable-
    dispatch (else: undefined symbol TBase..Emit at link). }
  AssertRunsOnAll(
    '''
    program a;
    type
      TArg  = class end;
      TBase = class
      protected
        procedure Emit(A: TArg); virtual; abstract;
      public
        procedure Run;
      end;
      TLeaf = class(TBase)
      protected
        procedure Emit(A: TArg); override;
      end;
    procedure TBase.Run; var x: TArg; begin x := TArg.Create(); Emit(x); end;
    procedure TLeaf.Emit(A: TArg); begin WriteLn('leaf'); end;
    var b: TBase;
    begin b := TLeaf.Create(); b.Run(); end.
    ''',
    'leaf' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ImplicitSelfVirtual_NonVirtualStaysStatic;
begin
  { An unqualified call to a NON-virtual method must still resolve (a static
    direct call); this guards against over-eager vtable dispatch. }
  AssertRunsOnAll(
    '''
    program a;
    type TX = class
      procedure Helper;
      procedure Run;
    end;
    procedure TX.Helper; begin WriteLn('helper'); end;
    procedure TX.Run; begin Helper(); end;
    var x: TX;
    begin x := TX.Create(); x.Run(); end.
    ''',
    'helper' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ImplicitSelfVirtual_IntfReturn_Dispatches;
begin
  { Implicit-Self virtual method returning an interface (sret) must dispatch
    to the override. }
  AssertRunsOnAll(
    '''
    program a;
    type
      IFoo = interface
        function Name: String;
      end;
      TFoo = class(TObject, IFoo)
        function Name: String;
      end;
      TBase = class
        function MakeFoo: IFoo; virtual;
        function Run: String;
      end;
      TLeaf = class(TBase)
        function MakeFoo: IFoo; override;
      end;
    function TFoo.Name: String; begin Result := 'foo'; end;
    function TBase.MakeFoo: IFoo; begin Result := nil; end;
    function TBase.Run: String;
    var f: IFoo;
    begin f := MakeFoo(); if f = nil then Result := 'nil' else Result := f.Name(); end;
    function TLeaf.MakeFoo: IFoo; begin Result := TFoo.Create(); end;
    var b: TBase;
    begin b := TLeaf.Create(); WriteLn(b.Run()); end.
    ''',
    'foo' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ImplicitSelfVirtual_RecordReturn_Dispatches;
begin
  { Implicit-Self virtual method returning a record (sret) must dispatch to
    the override. }
  AssertRunsOnAll(
    '''
    program a;
    type
      TPt = record X: Int64; end;
      TBase = class
        function Make: TPt; virtual;
        function Run: Int64;
      end;
      TLeaf = class(TBase)
        function Make: TPt; override;
      end;
    function TBase.Make: TPt; begin Result.X := 100; end;
    function TBase.Run: Int64; var p: TPt; begin p := Make(); Result := p.X; end;
    function TLeaf.Make: TPt; begin Result.X := 200; end;
    var b: TBase;
    begin b := TLeaf.Create(); WriteLn(b.Run()); end.
    ''',
    '200' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodReadsProgramGlobal;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcMethodReadsProgramGlobal, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('global read by method', '42' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_VarParam_ClassFields_WritebackVisible;
var Output: string; RCode: Int;
begin
  { Regression for bugs.txt BUG-001 — Fill(N.Value, N.IsBig) where N is a
    class reference must address into the heap object, not into the storage
    slot of N itself.  Before the fix the writes landed in unrelated memory
    and the WriteLn calls printed 0 / False. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcVarParamClassFields, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('var-param writeback visible through class field', '4096' + LE + 'True' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_LocalVar_ShadowsOwnMethod;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcResolve_LocalVar_OverOwnMethod, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('local var wins over class method', '42' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_ParentMethod_ShadowsProgramProc;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcResolve_ParentMethod_OverProgramProc, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('inherited method wins over program-level proc', '2' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_Field_ShadowsBuiltinAndProgramProc;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcResolve_Field_OverBuiltin, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('fields win over Pos, Copy and Count; a local wins over a field',
    '30 c10 99 7' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_ExplicitSelf_AlwaysClassMember;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcResolve_ExplicitSelf_AlwaysClassMember, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('Self.X reaches class method despite local var X', '200' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_InheritedCall_AlwaysParent;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcResolve_InheritedAlwaysParent, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('inherited Tag reaches parent despite subclass override', '1' + LE, Output);
end;

procedure TE2EClasses2Tests.TestRun_InterfaceField_ShadowsGlobal_Dispatches;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIntfFieldShadowsGlobal, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('interface dispatch through field shadowing global', 'printed' + LE, Output);
end;

const
  SrcInterfaceProperty = '''
    program Prg;
    type
      IInter = interface
        function GetValue(): Int;
        procedure SetValue(AValue: Int);
        property Value: Int read GetValue write SetValue;
      end;
      IChild = interface(IInter)
        procedure Bump();
      end;
      TFace = class(TObject, IInter, IChild)
        FVal: Int;
        function GetValue(): Int;
        procedure SetValue(AValue: Int);
        procedure Bump();
        property Value: Int read GetValue write SetValue;
      end;
    function TFace.GetValue(): Int;
    begin
      Result := FVal;
    end;
    procedure TFace.SetValue(AValue: Int);
    begin
      FVal := AValue;
    end;
    procedure TFace.Bump();
    begin
      FVal := FVal + 1;
    end;
    var
      C: TFace;
      I: IInter;
      K: IChild;
    begin
      C := TFace.Create();
      C.Value := 13;
      writeln(C.Value);
      I := TFace.Create();
      I.Value := 21;
      writeln(I.Value);
      I.Value := I.Value + 1;
      writeln(I.Value);
      K := TFace.Create();
      K.Value := 40;
      K.Bump();
      writeln(K.Value);
    end.
    ''';

procedure TE2EClasses2Tests.TestRun_InterfaceProperty_ReadWrite;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInterfaceProperty,
    '13' + LE + '21' + LE + '22' + LE + '41' + LE, 0);
end;

const
  { graemeg/blaise#111 — Tchild inherits classValue (a method-backed
    property) from Tbase; the read and write must reach Tbase's accessors. }
  SrcInheritedProperty = '''
    program Prg;
    type
      Tbase = class
      private
        fValue: Int;
      public
        procedure setValue(AValue: Int);
        function getValue: Int;
        property classValue: Int read getValue write setValue;
      end;
      Tchild = class(Tbase)
        procedure childAct;
      end;
    procedure Tbase.setValue(AValue: Int);
    begin fValue := AValue end;
    function Tbase.getValue: Int;
    begin Result := fValue end;
    procedure Tchild.childAct;
    begin writeln('act') end;
    var child: Tchild;
    begin
      child := Tchild.Create();
      child.classValue := 12;
      writeln(child.classValue);
      child.Free()
    end.
    ''';

procedure TE2EClasses2Tests.TestRun_InheritedProperty_AccessorsResolveToParent;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcInheritedProperty, '12' + LE, 0);
end;

const
  SrcClassConstInt = '''
    program Prg;
    type TThing = class const MaxCount = 10; end;
    begin WriteLn(TThing.MaxCount) end.
    ''';

  SrcClassConstStr = '''
    program Prg;
    type TThing = class const Tag = 'hi'; end;
    var s: string;
    begin
      s := TThing.Tag + '!';
      WriteLn(s);
      WriteLn(TThing.Tag)
    end.
    ''';

  SrcClassConstInstAndType = '''
    program Prg;
    type
      TThing = class
        const MaxCount = 10;
        function Limit: Int; begin Result := MaxCount end;
      end;
    var t: TThing;
    begin
      t := TThing.Create;
      WriteLn(t.Limit());
      WriteLn(TThing.MaxCount);
      t := nil
    end.
    ''';

procedure TE2EClasses2Tests.TestRun_ClassConst_IntViaType;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClassConstInt, '10' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ClassConst_StringViaType;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClassConstStr, 'hi!' + LE + 'hi' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ClassConst_ViaInstanceAndType;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClassConstInstAndType, '10' + LE + '10' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ClassConst_EveryScalarKind;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TC = class
        const KF = 2.5;
        const KNeg = -0.75;
        const KQ = 1.0 / 4;
        const KS: Float32 = 1.25;
        const KD: Float64 = 3.5;
        const KSum = 2 + 3 * 4;
        const KB: Boolean = True;
        const KBig = 40000000000;
        const KA: array[0..2] of Float64 = (0.5, 1.5, 2.5);
        const KSA: array[0..1] of Float32 = (4.25, 8.5);
        function Total(): Float64;
      end;
    function TC.Total(): Float64;
    begin
      Result := KF + KD + KA[2] + KS;
    end;
    var C: TC; D: Float64; S: Float32; I: Int;
    begin
      C := TC.Create();
      D := TC.KF;
      S := TC.KS;
      WriteLn(D:0:2, ' ', S:0:2, ' ', TC.KD:0:2, ' ', C.KF:0:2);
      WriteLn(TC.KNeg:0:2, ' ', TC.KQ:0:2, ' ', TC.KF * 2 + C.KD:0:2);
      WriteLn(TC.KSum, ' ', TC.KB, ' ', TC.KBig);
      WriteLn(TC.KA[1]:0:2, ' ', C.KA[2]:0:2, ' ', TC.KSA[0]:0:2);
      I := 1;
      D := TC.KA[I] + TC.KSA[I];
      WriteLn(D:0:2, ' ', C.Total():0:2);
    end.
    ''',
    '2.50 1.25 3.50 2.50' + LE + '-0.75 0.25 8.50' + LE +
    '14 True 40000000000' + LE + '1.50 2.50 4.25' + LE +
    '10.00 9.75' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_CtorIdentity_ByKeyword;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TBase = class
        V: Int;
        constructor Init(A: Int);
        static function CreateDefault(): TBase;
        static function CreateCount(): Int;
      end;
      TDerived = class(TBase)
        constructor Init(A: Int);
      end;
      TBaseClass = class of TBase;
    var Made: Int;
    constructor TBase.Init(A: Int); begin V := A; Made := Made + 1; end;
    function TBase.CreateDefault(): TBase; begin Result := TBase.Init(42); end;
    function TBase.CreateCount(): Int; begin Result := Made * 10; end;
    constructor TDerived.Init(A: Int); begin V := A * 2; Made := Made + 1; end;
    var B: TBase; C: TBaseClass;
    begin
      B := TBase.CreateDefault();
      WriteLn(B.V, ' ', Made, ' ', TBase.CreateCount());
      B := TBase.Init(5);
      WriteLn(B.V, ' ', Made);
      C := TDerived;
      B := C.Init(6);
      WriteLn(B.V, ' ', B.ClassName, ' ', Made);
    end.
    ''', '42 1 10' + LE + '5 2' + LE + '12 TDerived 3' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ProcField_FloatResult_ImplicitSelf;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(
    '''
    program P;
    type
      TFn = function(A: Float64): Float64;
      TSFn = function(A: Float32): Float32;
      TObjFn = function(A: Float64): Float64 of object;
      TC = class
        FFn: TFn;
        FSFn: TSFn;
        FM: TObjFn;
        FBase: Float64;
        function Twice(A: Float64): Float64;
        function Use(): Float64;
      end;
    function Sq(A: Float64): Float64; begin Result := A * A; end;
    function Half(A: Float32): Float32; begin Result := A / 2; end;
    function TC.Twice(A: Float64): Float64; begin Result := A * 2 + FBase; end;
    function TC.Use(): Float64;
    begin
      Result := FFn(3.0) + 1;
      Result := Result + FM(1.5) + FSFn(5.0);
    end;
    var C: TC;
    begin
      C := TC.Create();
      C.FFn := @Sq;
      C.FSFn := @Half;
      C.FBase := 0.25;
      C.FM := @C.Twice;
      WriteLn(C.Use():0:2);
    end.
    ''', '15.75' + LE, 0);
end;

const
  SrcIntfPropCaseUses = '''
    program Prg;
    uses classes;
    type
      Iinter = interface
        function GetValue(): Int;
        procedure SetValue(AValue: Int);
        property prop: Int read getValue write setValue;
      end;
      Tface = class(TObject, Iinter)
        fProp: Int;
        function GetValue(): Int;
        procedure SetValue(AValue: Int);
        property prop: Int read getValue write setValue;
      end;
    function Tface.GetValue(): Int;
    begin
      Result := fProp;
    end;
    procedure Tface.SetValue(AValue: Int);
    begin
      fProp := AValue;
    end;
    var
      ift: Tface;
      iit: Iinter;
    begin
      ift := Tface.Create();
      ift.prop := 13;
      writeln(ift.prop);
      iit := Tface.Create();
      iit.prop := 29;
      writeln(iit.prop);
    end.
    ''';

procedure TE2EClasses2Tests.TestRun_InterfaceProperty_CaseMismatchAndUses;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcIntfPropCaseUses, Output, RCode, False));
  AssertEquals('exit code (native)', 0, RCode);
  AssertEquals('output (native)', '13' + LE + '29' + LE, Output);
end;

const
  SrcIntfFieldCallStmt = '''
    program Prg;
    type
      IShape = interface
        procedure Note();
        function Area(K: Int): Int;
      end;
      TSq = class(TObject, IShape)
        procedure Note();
        function Area(K: Int): Int;
      end;
      THolder = class
        S: IShape;
      end;
    procedure TSq.Note();
    begin
      writeln('note');
    end;
    function TSq.Area(K: Int): Int;
    begin
      Result := K * K;
    end;
    var H: THolder;
    begin
      H := THolder.Create();
      H.S := TSq.Create();
      writeln(H.S.Area(3));
      H.S.Note();
    end.
    ''';

procedure TE2EClasses2Tests.TestRun_InterfaceFieldCall_StatementPosition;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcIntfFieldCallStmt, '9' + LE + 'note' + LE, 0);
end;

const
  SrcVarParamClass = '''
    program Prg;
    type
      TBox = class
        V: Int;
        W: Int;
      end;
    procedure MutB(var B: TBox);
    begin
      B.V := B.V + 98;
      B.W := B.V * 2;
      writeln(B.V);
    end;
    procedure Swap(var B: TBox);
    var T: TBox;
    begin
      T := TBox.Create();
      T.V := 500;
      B := T;
    end;
    var
      Box: TBox;
    begin
      Box := TBox.Create();
      Box.V := 1;
      MutB(Box);
      writeln(Box.V);
      writeln(Box.W);
      Swap(Box);
      writeln(Box.V);
    end.
    ''';

  SrcNestedCaptureParams = '''
    program Prg;
    procedure Outer();
    var
      Total: Int;
      Name: string;
      procedure Inner(K: Int; Tag: string);
      begin
        Total := Total + K;
        Name := Name + Tag;
      end;
    begin
      Total := 5;
      Name := 'x';
      Inner(7, 'y');
      Inner(8, 'z');
      writeln(Total);
      writeln(Name);
    end;
    begin
      Outer();
    end.
    ''';

procedure TE2EClasses2Tests.TestRun_VarParamClass_FieldReadWrite;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcVarParamClass,
    '99' + LE + '99' + LE + '198' + LE + '500' + LE, 0);
end;

{ BUG-20260921-nested-forward-pointer-alias: a linked list declared with
  its pointer type ahead of the record, inside the class. }
procedure TE2EClasses2Tests.TestRun_NestedPointerAlias_ToLaterRecord;
const Src = '''
    program P;
    type
      TList1 = class
        type
          PNode = ^TNode;
          TNode = record
            Val: Int32;
            Next: PNode;
          end;
        var
          Head: PNode;
        function Sum: Int32;
      end;
    function TList1.Sum: Int32;
    var Q: PNode;
    begin
      Result := 0;
      Q := Head;
      while Q <> nil do
      begin
        Result := Result + Q^.Val;
        Q := Q^.Next
      end
    end;
    var
      L: TList1;
      N1, N2, N3: TList1.TNode;
    begin
      N3.Val := High(Int32) - 10; N3.Next := nil;
      N2.Val := 7; N2.Next := @N3;
      N1.Val := 3; N1.Next := @N2;
      L := TList1.Create();
      L.Head := @N1;
      WriteLn(L.Sum(), ' ', L.Head^.Next^.Next^.Val)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '2147483647 2147483637' + LE, 0);
end;

{ BUG-20261009-implicit-record-field-method-call: a bare record field as a
  method receiver gets Self + offset as the record method's Self, so the
  callee's writes land in the field. }
procedure TE2EClasses2Tests.TestRun_BareRecordFieldReceiver_InMethod;
const Src = '''
    program RF;
    type
      TInner = record
        A: Int32;
        function Get: Int32;
        procedure Bump(N: Int32);
      end;
      TBox = class
        R: TInner;
        function Peek: Int32;
        procedure Poke;
      end;
      TPair = record
        X: TInner;
        function Sum: Int32;
      end;
    function TInner.Get: Int32; begin Result := A end;
    procedure TInner.Bump(N: Int32); begin A := A + N end;
    function TBox.Peek: Int32; begin Result := R.Get() end;
    procedure TBox.Poke; begin R.Bump(5) end;
    function TPair.Sum: Int32; begin X.Bump(1); Result := X.Get() + 100 end;
    var B: TBox; P: TPair;
    begin
      B := TBox.Create();
      B.R.A := High(Int32) - 5;
      B.Poke();
      WriteLn(B.Peek());
      P.X.A := -1;
      WriteLn(P.Sum(), ' ', P.X.A)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '2147483647' + LE + '100 0' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_NestedRoutine_EnclosingResult;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program NR;
    type
      TArr = array[0..1] of Int;
      TBig = record A: array[0..9] of Int64; S: string; end;
    function G: Int;
      procedure Inner; begin result := result + 5 end;
    begin Result := 1; Inner(); Inner() end;
    function A1: TArr;
      procedure Inner; begin Result[0] := 1; Result[1] := 14 end;
    begin Inner() end;
    function B1: TBig;
      procedure Inner; begin Result.A[9] := 99; Result.S := 'big' end;
    begin Inner(); Result.A[0] := 1 end;
    function Deep: TArr;
      procedure Mid;
        procedure Leaf; begin Result[1] := 77 end;
      begin Result[0] := 66; Leaf() end;
    begin Mid() end;
    function Mix: Int;
      function Helper: Int;
        procedure Leaf; begin Result := 3 end;
      begin Leaf(); Result := Result * 10 end;
    begin Result := Helper() + 1 end;
    var a: TArr; b: TBig;
    begin
      WriteLn(G());
      a := A1(); WriteLn(a[0], ' ', a[1]);
      b := B1(); WriteLn(b.A[0], ' ', b.A[9], ' ', b.S);
      a := Deep(); WriteLn(a[0], ' ', a[1]);
      WriteLn(Mix())
    end.
    ''', '11' + LE + '1 14' + LE + '1 99 big' + LE + '66 77' + LE + '31' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_NestedProc_CaptureAndParams;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcNestedCaptureParams, '20' + LE + 'xyz' + LE, 0);
end;

const
  SrcVarParamFloat = '''
    program Prg;
    procedure SetD(var D: Float64);
    begin
      D := 2.5;
    end;
    procedure Outer();
    var
      X: Float64;
      procedure Bump(F: Float64);
      begin
        X := X + F;
      end;
    begin
      X := 1.0;
      SetD(X);
      writeln(X);
      Bump(0.5);
      Bump(1.0);
      writeln(X);
    end;
    begin
      Outer();
    end.
    ''';

procedure TE2EClasses2Tests.TestRun_VarParamFloat_CapturedFloat;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcVarParamFloat, '2.5' + LE + '4' + LE, 0);
end;

const
  SrcVarParamDynArr = '''
    program Prg;
    type
      TIntArr = array of Int;
    procedure MutArr(var A: TIntArr);
    begin
      writeln(A[1]);
      A[2] := 99;
    end;
    procedure GrowArr(var A: TIntArr);
    begin
      SetLength(A, 6);
      A[5] := 55;
    end;
    var
      Arr: TIntArr;
      I: Int;
    begin
      SetLength(Arr, 4);
      for I := 0 to 3 do
        Arr[I] := I * 10;
      MutArr(Arr);
      writeln(Arr[2]);
      GrowArr(Arr);
      writeln(Length(Arr), ' ', Arr[5]);
    end.
    ''';

  SrcVarParamSAPChar = '''
    program Prg;
    type
      TFive = array[0..4] of Int;
    procedure MutSA(var A: TFive);
    begin
      writeln(A[1]);
      A[2] := 77;
    end;
    procedure MutPC(var P: PChar);
    begin
      P[0] := Chr(88);
    end;
    var
      SA: TFive;
      Buf: string;
      PC: PChar;
      I: Int;
    begin
      for I := 0 to 4 do
        SA[I] := I * 10;
      MutSA(SA);
      writeln(SA[2]);
      Buf := Chr(97) + Chr(98) + Chr(99);
      PC := PChar(Buf);
      MutPC(PC);
      writeln(Buf);
    end.
    ''';

  SrcVarParamIntf = '''
    program Prg;
    type
      IGreeter = interface
        procedure Greet;
      end;
      THello = class(TObject, IGreeter)
        FCount: Int;
        procedure Greet;
        begin
          FCount := FCount + 1;
          writeln('hello ', FCount);
        end;
      end;
    procedure UseIntf(var G: IGreeter);
    begin
      G.Greet();
    end;
    procedure Swap(var G: IGreeter; H2: THello);
    begin
      G := H2;
    end;
    var
      H, HB: THello;
      G: IGreeter;
    begin
      H := THello.Create();
      HB := THello.Create();
      HB.FCount := 100;
      G := H;
      UseIntf(G);
      UseIntf(G);
      writeln(H.FCount);
      Swap(G, HB);
      UseIntf(G);
      writeln(HB.FCount);
    end.
    ''';

procedure TE2EClasses2Tests.TestRun_VarParamDynArray_WriteAndGrow;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcVarParamDynArr,
    '10' + LE + '99' + LE + '6 55' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_VarParamStaticArray_PChar;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcVarParamSAPChar,
    '10' + LE + '77' + LE + 'Xbc' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_VarParamInterface_DispatchAndReassign;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcVarParamIntf,
    'hello 1' + LE + 'hello 2' + LE + '2' + LE + 'hello 101' + LE + '101' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_DynArrayStore_VarOutParamAndSelfField;
const
  { Whole dyn-array stores into a var param, an out param and a bare field
    inside a method, with the ARC counts kept honest: Swap's three-way
    exchange only prints the right lengths if no store over- or
    under-releases.  arm64 rejected every one of these targets (GH #220). }
  Src = '''
    program Prg;
    type
      TBytes = array of Byte;
      TBox = class
        FData: TBytes;
        procedure Put(const A: TBytes);
        procedure Get(out A: TBytes);
        procedure Swap(var A: TBytes);
      end;
    procedure TBox.Put(const A: TBytes);
    begin
      FData := A;
    end;
    procedure TBox.Get(out A: TBytes);
    begin
      A := FData;
    end;
    procedure TBox.Swap(var A: TBytes);
    var T: TBytes;
    begin
      T := FData;
      FData := A;
      A := T;
    end;
    procedure Fill(var A: TBytes; N: Int);
    var B: TBytes; I: Int;
    begin
      SetLength(B, N);
      for I := 0 to N - 1 do
        B[I] := I + 1;
      A := B;
    end;
    var
      Box: TBox;
      X, Y: TBytes;
    begin
      Fill(X, 3);
      WriteLn(Length(X), ' ', X[2]);
      Box := TBox.Create();
      Box.Put(X);
      Box.Get(Y);
      WriteLn(Length(Y), ' ', Y[0]);
      Fill(Y, 5);
      Box.Swap(Y);
      WriteLn(Length(Y), ' ', Length(Box.FData), ' ', Box.FData[4]);
      Box.Free();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '3 3' + LE + '3 1' + LE + '3 5 5' + LE, 0);
end;

{ ---------- Metaclass-var constructor dispatch tests ---------- }

const SrcMetaclassCreateDerived = '''
    program Prg;
    type
      TAnimal = class(TObject)
        constructor Create;
      end;
      TDog = class(TAnimal)
        constructor Create;
      end;
      TAnimalClass = class of TAnimal;
    constructor TAnimal.Create;
    begin WriteLn('animal') end;
    constructor TDog.Create;
    begin WriteLn('dog') end;
    procedure MakeAndGreet(C: TAnimalClass);
    var A: TAnimal;
    begin
      A := C.Create();
      A.Free()
    end;
    begin
      MakeAndGreet(TAnimal);
      MakeAndGreet(TDog)
    end.
    ''';

const SrcMetaclassCreateArgs = '''
    program Prg;
    type
      TBase = class(TObject)
        FVal: Int;
        constructor Create(N: Int);
      end;
      TChild = class(TBase)
        constructor Create(N: Int);
      end;
      TBaseClass = class of TBase;
    constructor TBase.Create(N: Int);
    begin FVal := N end;
    constructor TChild.Create(N: Int);
    begin FVal := N * 10 end;
    procedure Run(C: TBaseClass; N: Int);
    var B: TBase;
    begin
      B := C.Create(N);
      WriteLn(B.FVal);
      B.Free()
    end;
    begin
      Run(TBase, 3);
      Run(TChild, 3)
    end.
    ''';

{ Metaclass-var constructor in STATEMENT position (result discarded):
  cls.Create(); must allocate, run the most-derived ctor for its side
  effects, then free the unreachable instance — not crash. Regression:
  the statement-call lowering used to treat the metaclass typeinfo pointer
  as the object and call a garbage vtable slot.  Destroy bumps gFreed, so
  the trailing '1' proves the discarded instance was freed, not leaked. }
const SrcMetaclassCreateStatement = '''
    program Prg;
    type
      TBase = class(TObject)
        constructor Create(N: Int); virtual;
        destructor Destroy; override;
      end;
      TChild = class(TBase)
        constructor Create(N: Int); override;
      end;
      TBaseClass = class of TBase;
    var gVal: Int;
    var gFreed: Int;
    constructor TBase.Create(N: Int);
    begin gVal := N end;
    destructor TBase.Destroy;
    begin gFreed := gFreed + 1; inherited Destroy() end;
    constructor TChild.Create(N: Int);
    begin inherited Create(N); gVal := gVal * 10 end;
    procedure Run(C: TBaseClass; N: Int);
    begin
      C.Create(N)
    end;
    begin
      Run(TBase, 4);   WriteLn(gVal);
      Run(TChild, 4);  WriteLn(gVal);
      WriteLn(gFreed)
    end.
    ''';

const SrcDirectCreateStatic = '''
    program Prg;
    type
      TBase = class(TObject)
        constructor Create;
      end;
      TChild = class(TBase)
        constructor Create;
      end;
    constructor TBase.Create;
    begin WriteLn('base') end;
    constructor TChild.Create;
    begin WriteLn('child') end;
    begin
      TBase.Create().Free();
      TChild.Create().Free()
    end.
    ''';

const SrcClassCreateStillWorks = '''
    program Prg;
    type
      TFoo = class(TObject)
        constructor Create;
      end;
      TBar = class(TFoo)
        constructor Create;
      end;
      TFooClass = class of TFoo;
    constructor TFoo.Create;
    begin WriteLn('foo') end;
    constructor TBar.Create;
    begin WriteLn('bar') end;
    var C: TFooClass;
    begin
      C := TBar;
      ClassCreate(C).Free();
      ClassCreate(TFoo).Free()
    end.
    ''';

procedure TE2EClasses2Tests.TestRun_MetaclassCreate_DispatchesToDerived;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcMetaclassCreateDerived,
    'animal' + LE + 'dog' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MetaclassCreate_WithArgs;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcMetaclassCreateArgs,
    '3' + LE + '30' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MetaclassCreate_StatementDiscardsResult;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcMetaclassCreateStatement,
    '4' + LE + '40' + LE + '2' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MetaclassCreate_ExpressionReceivers;
const
  Src = '''
    program P;
    type
      TBase = class
        N: Int;
        constructor Create(AN: Int; ATag: string = 'd'); virtual;
        destructor Destroy(); override;
      end;
      TDerived = class(TBase)
        constructor Create(AN: Int; ATag: string = 'd'); override;
      end;
      TBaseClass = class of TBase;
      THolder = class
        FCls: TBaseClass;
        procedure Run();
      end;
    var Frees: Int;
    constructor TBase.Create(AN: Int; ATag: string);
    begin
      N := AN;
      WriteLn('base ', AN, ATag)
    end;
    destructor TBase.Destroy();
    begin
      Frees := Frees + 1;
      inherited Destroy()
    end;
    constructor TDerived.Create(AN: Int; ATag: string);
    begin
      inherited Create(AN * 10, ATag);
      WriteLn('derived ', AN, ATag)
    end;
    function GetCls(): TBaseClass; begin Result := TDerived end;
    procedure THolder.Run();
    var X: TBase;
    begin
      FCls.Create(1);
      X := FCls.Create(2, 'x');
      WriteLn('self field ', X.N)
    end;
    procedure ViaVar(var C: TBaseClass);
    var X: TBase;
    begin
      C.Create(6);
      X := C.Create(7);
      WriteLn('var ', X.N)
    end;
    procedure Go();
    var
      H: THolder;
      A: array of TBaseClass;
      X: TBase;
      C: TBaseClass;
    begin
      H := THolder.Create();
      H.FCls := TDerived;
      H.Run();
      H.FCls.Create(3);
      X := H.FCls.Create(3, 'f');
      WriteLn('field ', X.N);
      SetLength(A, 1);
      A[0] := TDerived;
      A[0].Create(4);
      X := A[0].Create(4, 'e');
      WriteLn('element ', X.N);
      GetCls().Create(5);
      X := GetCls().Create(5, 'c');
      WriteLn('call ', X.N);
      C := TDerived;
      ViaVar(C)
    end;
    begin
      Go();
      WriteLn('frees ', Frees)
    end.
    ''';
  Expected =
    'base 10d' + LE + 'derived 1d' + LE +
    'base 20x' + LE + 'derived 2x' + LE + 'self field 20' + LE +
    'base 30d' + LE + 'derived 3d' + LE +
    'base 30f' + LE + 'derived 3f' + LE + 'field 30' + LE +
    'base 40d' + LE + 'derived 4d' + LE +
    'base 40e' + LE + 'derived 4e' + LE + 'element 40' + LE +
    'base 50d' + LE + 'derived 5d' + LE +
    'base 50c' + LE + 'derived 5c' + LE + 'call 50' + LE +
    'base 60d' + LE + 'derived 6d' + LE +
    'base 70d' + LE + 'derived 7d' + LE + 'var 70' + LE +
    'frees 10' + LE;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, Expected, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EClasses2Tests.TestRun_DiscardedTypeNameCreate;
const
  Src = '''
    program P;
    type
      TNote = class
        constructor Create(const S: string);
        destructor Destroy(); override;
      end;
      TPlugin = class
        Name: string;
        constructor Create(const AName: string);
        destructor Destroy(); override;
      end;
    var
      Registry: array of TPlugin;
    constructor TNote.Create(const S: string); begin WriteLn('note ', S) end;
    destructor TNote.Destroy(); begin WriteLn('note gone'); inherited Destroy() end;
    constructor TPlugin.Create(const AName: string);
    begin
      Name := AName;
      SetLength(Registry, Length(Registry) + 1);
      Registry[High(Registry)] := Self
    end;
    destructor TPlugin.Destroy(); begin WriteLn('plugin gone ', Name); inherited Destroy() end;
    begin
      TNote.Create('a');
      WriteLn('after note');
      TPlugin.Create('p1');
      TPlugin.Create('p2');
      WriteLn('plugins ', Length(Registry), ' ', Registry[0].Name, ' ', Registry[1].Name);
      SetLength(Registry, 0);
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'note a' + LE + 'note gone' + LE + 'after note' + LE +
    'plugins 2 p1 p2' + LE + 'plugin gone p1' + LE + 'plugin gone p2' + LE +
    'end' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EClasses2Tests.TestRun_StaticMethodViaClassRef;
const
  Src = '''
    program P;
    uses SysUtils;
    type
      TBase = class
        static function Kind(N: Int): string;
        static procedure Note(const S: string);
      end;
      TDerived = class(TBase) end;
      TBaseClass = class of TBase;
      THolder = class
        FCls: TBaseClass;
        procedure Run();
      end;
    static function TBase.Kind(N: Int): string; begin Result := 'base' + IntToStr(N) end;
    static procedure TBase.Note(const S: string); begin WriteLn('note ', S) end;
    function GetCls(): TBaseClass; begin Result := TDerived end;
    procedure THolder.Run();
    begin
      FCls.Note('self field');
      WriteLn(FCls.Kind(1))
    end;
    var
      C: TBaseClass;
      A: array of TBaseClass;
      H: THolder;
    begin
      C := TDerived;
      C.Note('var');
      WriteLn(C.Kind(2));
      SetLength(A, 1);
      A[0] := TDerived;
      A[0].Note('element');
      WriteLn(A[0].Kind(3));
      GetCls().Note('call');
      WriteLn(GetCls().Kind(4));
      H := THolder.Create();
      H.FCls := TDerived;
      H.FCls.Note('field');
      WriteLn(H.FCls.Kind(5));
      H.Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'note var' + LE + 'base2' + LE +
    'note element' + LE + 'base3' + LE + 'note call' + LE + 'base4' + LE +
    'note field' + LE + 'base5' + LE + 'note self field' + LE + 'base1' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EClasses2Tests.TestRun_CtorChaining;
const
  Src = '''
    program P;
    type
      TPt = class
        X, Y: Int;
        constructor Create(AX, AY: Int); overload;
        constructor Create(); overload;
        constructor CreateDiag(N: Int);
      end;
    constructor TPt.Create(AX, AY: Int); begin X := AX; Y := AY end;
    constructor TPt.Create(); begin Self.Create(1, 2); X := X + 10 end;
    constructor TPt.CreateDiag(N: Int); begin Create(N, N) end;
    var Pt: TPt;
    begin
      Pt := TPt.Create();
      WriteLn(Pt.X, ' ', Pt.Y);
      Pt := TPt.CreateDiag(7);
      WriteLn(Pt.X, ' ', Pt.Y)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '11 2' + LE + '7 7' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EClasses2Tests.TestRun_DirectCreate_StaysStatic;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcDirectCreateStatic,
    'base' + LE + 'child' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ClassCreate_StillWorks;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcClassCreateStillWorks,
    'bar' + LE + 'foo' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_SelfIndexedRecordFieldAssign;
const
  Src =
    'program test_self_idx_rec;' + LE +
    'type' + LE +
    '  TFrame = record' + LE +
    '    Count: Int;' + LE +
    '  end;' + LE +
    '  TThing = class' + LE +
    '    FStack: array of TFrame;' + LE +
    '    procedure Go;' + LE +
    '  end;' + LE +
    'procedure TThing.Go;' + LE +
    'begin' + LE +
    '  SetLength(Self.FStack, 1);' + LE +
    '  Self.FStack[0].Count := Self.FStack[0].Count + 1;' + LE +
    '  WriteLn(Self.FStack[0].Count)' + LE +
    'end;' + LE +
    'var t: TThing;' + LE +
    'begin' + LE +
    '  t := TThing.Create();' + LE +
    '  t.Go()' + LE +
    'end.';
  SrcDirect =
    'program test_self_idx_direct;' + LE +
    'type' + LE +
    '  TThing = class' + LE +
    '    FItems: array of Int;' + LE +
    '    procedure Go;' + LE +
    '  end;' + LE +
    'procedure TThing.Go;' + LE +
    'begin' + LE +
    '  SetLength(Self.FItems, 2);' + LE +
    '  Self.FItems[0] := 42;' + LE +
    '  Self.FItems[1] := 99;' + LE +
    '  WriteLn(Self.FItems[0]);' + LE +
    '  WriteLn(Self.FItems[1])' + LE +
    'end;' + LE +
    'var t: TThing;' + LE +
    'begin' + LE +
    '  t := TThing.Create();' + LE +
    '  t.Go()' + LE +
    'end.';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcDirect, '42' + LE + '99' + LE, 0);
  AssertRunsOnAll(Src, '1' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ForwardClass_MutualRefRuns;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcForwardClass, Output, RCode));
  AssertEquals('forward-declared TNode field read back', 'hello', Trim(Output));
end;

const
  SrcIntToFloatField =
    '''
        program Prg;
        type
          TFoo = class
            FD: Float64;
            FS: Float32;
            procedure SetD(AValue: Int64);
            begin Self.FD := AValue end;     { Int64 -> Double, Self.Field }
            procedure SetDBare(AValue: Int64);
            begin FD := AValue end;          { Int64 -> Double, implicit Self }
            procedure SetS(AValue: Int32);
            begin Self.FS := AValue end;     { Integer -> Single, Self.Field }
            procedure SetSBare(AValue: Int32);
            begin FS := AValue end;          { Integer -> Single, implicit Self }
          end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          F.SetD(7);
          WriteLn(Format('%g', [F.FD]));
          F.SetDBare(42);
          WriteLn(Format('%g', [F.FD]));
          F.SetS(5);
          WriteLn(Format('%g', [F.FS]));
          F.SetSBare(9);
          WriteLn(Format('%g', [F.FS]))
        end.
        ''';

procedure TE2EClasses2Tests.TestRun_IntToFloatField_Converts;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { All four forms convert the integer to the field's float width — including
    Integer->Single, where the native backend had stored a Double into the
    4-byte Single slot. }
  AssertTrue('compile+run', CompileAndRun(SrcIntToFloatField, Output, RCode));
  AssertEquals('Int64/Int32→float field stores convert',
    '7' + LE + '42' + LE + '5' + LE + '9', Trim(Output));
end;

procedure TE2EClasses2Tests.TestRun_UnqualifiedMethodCall_GlobalVarSameName;
const
  Src = '''
    program p;
    type
      TLogger = class
      public
        procedure Log(AMsg: string);
        procedure Info(AMsg: string);
      end;
    procedure TLogger.Log(AMsg: string);
    begin
      WriteLn(AMsg)
    end;
    procedure TLogger.Info(AMsg: string);
    begin
      Log(AMsg)   { must bind to TLogger.Log, not the global LOG }
    end;
    var
      LOG: TLogger;
    begin
      LOG := TLogger.Create();
      LOG.Info('hi')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'hi' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_UnqualifiedFuncCall_GlobalVarSameName;
const
  { expression position: the value-returning twin of the statement case }
  Src = '''
    program p;
    type
      TCalc = class
      public
        function Total(A: Int): Int;
        function Twice(A: Int): Int;
      end;
    function TCalc.Total(A: Int): Int;
    begin
      Result := A + 1
    end;
    function TCalc.Twice(A: Int): Int;
    begin
      Result := Total(A) * 2   { must bind to TCalc.Total, not global TOTAL }
    end;
    var
      TOTAL: Int;
      C: TCalc;
    begin
      TOTAL := 99;
      C := TCalc.Create();
      WriteLn(C.Twice(5))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '12' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_IncDec_FieldReceiver;
const
  Src = '''
    program P;
    type
      THold = class
      public
        FCount: Int;
        FArr: array[0..2] of Int;
        FDyn: array of Int;
      end;
      TRec = record
        RI: array[0..2] of Int;
        RD: array of Int;
      end;
    var
      H: THold;
      R: TRec;
    begin
      H := THold.Create();
      H.FCount := 40;
      Inc(H.FCount);
      Dec(H.FCount, 1);
      Inc(H.FCount, 5);
      H.FArr[0] := 7; H.FArr[1] := 40; Inc(H.FArr[1]);
      SetLength(H.FDyn, 3);
      H.FDyn[1] := 100; Inc(H.FDyn[1], 7);
      R.RI[0] := 3; R.RI[1] := 40; Inc(R.RI[1]);
      SetLength(R.RD, 3);
      R.RD[1] := 200; Inc(R.RD[1], 5);
      WriteLn(H.FCount, ' ', H.FArr[0], ' ', H.FArr[1], ' ', H.FDyn[1]);
      WriteLn(R.RI[0], ' ', R.RI[1], ' ', R.RD[1])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { A dropped subscript / missing IsClassAccess wrote the wrong slot: FArr[0]
    and RI[0] must be UNTOUCHED, the [1] elements incremented, and FCount must
    reach 45 without corrupting the receiver's own slot. }
  AssertRunsOnAll(Src, '45 7 41 107' + LE + '3 41 205' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ImplicitSelf_ClassField_LValueAndRead;
const
  Src = '''
    program P;
    type
      TInner = class
      public
        Count: Int;
        S: string;
        Arr: array[0..2] of Int;
        Dyn: array of Int;
      end;
      TOuter = class
      public
        FInner: TInner;
        procedure Go;
      end;
    procedure AddOne(var X: Int);
    begin X := X + 1 end;
    procedure TOuter.Go;
    begin
      FInner := TInner.Create();
      FInner.Count := 10;
      Inc(FInner.Count);            { implicit-Self class field as Inc l-value }
      AddOne(FInner.Count);         { same shape as a var argument }
      FInner.S := 'hi';
      FInner.Arr[1] := 42;
      SetLength(FInner.Dyn, 2);     { SetLength on implicit-Self class field }
      FInner.Dyn[0] := 7;
      FInner.Dyn[1] := 9;
      WriteLn(FInner.Count, ' ', FInner.S[1], ' ', FInner.Arr[1]);
      WriteLn(FInner.Dyn[0], ' ', FInner.Dyn[1])
    end;
    var O: TOuter;
    begin
      O := TOuter.Create();
      O.Go()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Count=12 (Inc+AddOne), S[1]='i'=105, Arr[1]=42, Dyn[0]=7 Dyn[1]=9.
    Both the l-value side (Inc/AddOne/SetLength) and the read side (subscripted
    Dyn/Arr, char S[1]) must be correct on both backends. }
  AssertRunsOnAll(Src, '12 105 42' + LE + '7 9' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_AddrOf_ImplicitSelf_ClassFieldElem;
const
  Src = '''
    program P;
    type
      PInt = ^Int;
      TInner = class
      public
        Arr: array[0..3] of Int;
        Dyn: array of Int;
      end;
      TOuter = class
      public
        FInner: TInner;
        procedure Go;
      end;
    procedure TOuter.Go;
    var P: PInt;
    begin
      FInner := TInner.Create();
      FInner.Arr[1] := 42;
      SetLength(FInner.Dyn, 2);
      FInner.Dyn[1] := 77;
      P := @FInner.Arr[1];
      WriteLn(P^);
      P := @FInner.Dyn[1];
      WriteLn(P^)
    end;
    var O: TOuter;
    begin
      O := TOuter.Create();
      O.Go()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { @FInner.Arr[1] and @FInner.Dyn[1] must resolve through Self, not a
    nonexistent %_var_FInner. }
  AssertRunsOnAll(Src, '42' + LE + '77' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_AliasConstructor_RunsUserCtor;
begin
  { constructing through a type alias must run the aliased class's user
    constructor (it used to silently skip the body -- fields stayed zero) }
  AssertRunsOnAll(
    '''
    program P;
    type
      TThing = class
      private
        FMagic: Int;
      public
        constructor Create();
        function Magic(): Int;
      end;
      TAlias = TThing;
    constructor TThing.Create();
    begin
      FMagic := 12345;
    end;
    function TThing.Magic(): Int;
    begin
      Result := FMagic;
    end;
    var A: TAlias;
    begin
      A := TAlias.Create();
      WriteLn(IntToStr(A.Magic()))
    end.
    ''', '12345' + Chr(10), 0);
end;

procedure TE2EClasses2Tests.TestRun_Metaclass_EqualityClassCreateAndFree;
const
  {
    Metaclass values: a class identifier is its typeinfo pointer, so metaclass
    equality is a pointer comparison (both outcomes); ClassCreate passes the
    constructor arguments to the most-derived constructor; a class with no
    constructor of its own still yields a live instance through a metaclass.
    Every instance built through a metaclass is freed: _ClassCreate hands back
    an owned reference, so the assignment must not add a second one
    (BUG-20261007-metaclass-create-leak). }
  Src = '''
    program P;
    type
      TBase = class(TObject)
        destructor Destroy; override;
      end;
      TOther = class(TObject) end;
      TFoo = class(TObject)
        Value: Int;
        constructor Create(N: Int); virtual;
        destructor Destroy; override;
      end;
      TBar = class(TFoo)
        constructor Create(N: Int); override;
      end;
      TBaseClass = class of TBase;
      TFooClass = class of TFoo;
    var
      Freed: Int;
    destructor TBase.Destroy;
    begin Freed := Freed + 1; inherited Destroy() end;
    constructor TFoo.Create(N: Int);
    begin Self.Value := N end;
    destructor TFoo.Destroy;
    begin Freed := Freed + 1; inherited Destroy() end;
    constructor TBar.Create(N: Int);
    begin Self.Value := N * 100 end;
    procedure Run;
    var
      C: TBaseClass;
      FC: TFooClass;
      F: TFoo;
      B: TBase;
    begin
      C := TBase;
      WriteLn(C = TBase, ' ', TBase = TBase, ' ', TBase = TOther);
      FC := TFoo;
      F := ClassCreate(FC, 7);
      WriteLn(F.Value);
      FC := TBar;
      F := ClassCreate(FC, 7);
      WriteLn(F.Value, ' ', F.ClassName);
      F := FC.Create(8);
      WriteLn(F.Value);
      B := ClassCreate(C);
      WriteLn(B.ClassName);
      B := C.Create();
      WriteLn(B <> nil)
    end;
    begin
      Run();
      WriteLn('freed ', Freed)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True True False' + LE +
    '7' + LE +
    '700 TBar' + LE +
    '800' + LE +
    'TBase' + LE +
    'True' + LE +
    'freed 5' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodAddress_PublishedTable;
const
  {
    The published-method table, read at run time by MethodAddress: every
    published method is found under its own name (each call proves the
    name/address pairing), a method that is only public and an unknown name are
    not, and the walk continues into the parent's table. }
  Src = '''
    program Prg;
    type
      TStep = procedure(N: Int) of object;
      TBase = class(TObject)
        FVal: Int;
      public
        procedure Hidden(N: Int);
      published
        procedure FromBase(N: Int);
      end;
      TCalc = class(TBase)
      published
        procedure Add(N: Int);
        procedure Mul(N: Int);
        procedure Neg(N: Int);
      end;
    procedure TBase.Hidden(N: Int); begin FVal := -1 end;
    procedure TBase.FromBase(N: Int); begin FVal := FVal + N * 1000 end;
    procedure TCalc.Add(N: Int); begin FVal := FVal + N end;
    procedure TCalc.Mul(N: Int); begin FVal := FVal * N end;
    procedure TCalc.Neg(N: Int); begin FVal := -FVal end;
    procedure Call(C: TCalc; const AName: string; N: Int);
    var M: TMethod; P: TStep;
    begin
      M.Code := MethodAddress(C, AName);
      if M.Code = nil then
      begin
        WriteLn(AName, ' nil');
        Exit
      end;
      M.Data := C;
      P := TStep(M);
      P(N);
      WriteLn(AName, ' -> ', C.FVal)
    end;
    var C: TCalc;
    begin
      C := TCalc.Create();
      Call(C, 'Add', 5);
      Call(C, 'Mul', 3);
      Call(C, 'Neg', 0);
      Call(C, 'FromBase', 2);
      Call(C, 'Hidden', 0);
      Call(C, 'NoSuch', 0);
      WriteLn(MethodAddress(C, 'Add') <> MethodAddress(C, 'Mul'));
      C.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'Add -> 5' + LE +
    'Mul -> 15' + LE +
    'Neg -> -15' + LE +
    'FromBase -> 1985' + LE +
    'Hidden nil' + LE +
    'NoSuch nil' + LE +
    'True' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodPtr_BothHalvesEveryShape;
const
  {
    Method pointers are 16-byte (Code, Data) values and every store and load
    must move both halves: into a record field from a TMethod cast, into an
    implicit-Self field from @Self.Method (once only Code was copied and a later
    call ran on a garbage Self), out of a function result (the return once
    dropped the Data half), and a virtual method captured as @A.Speak reaches
    the override through the receiver's vtable. }
  Src = '''
    program MethodPtrs;
    type
      TM = procedure of object;
      TBinOp = function(X, Y: Int): Int of object;
      TProc = procedure(const S: string) of object;
      TRec = record
        Handler: TM;
      end;
      TAnimal = class(TObject)
        FName: string;
        procedure Speak; virtual;
      end;
      TDog = class(TAnimal)
        procedure Speak; override;
      end;
      TCalc = class(TObject)
        FBias: Int;
        function Add(X, Y: Int): Int;
        function GetOp: TBinOp;
      end;
      TA = class(TObject)
        FTag: string;
        FFn: TProc;
        procedure DoIt(const S: string);
        procedure Fire;
      end;
    procedure TAnimal.Speak;
    begin WriteLn('animal ', FName) end;
    procedure TDog.Speak;
    begin WriteLn('dog ', FName) end;
    function TCalc.Add(X, Y: Int): Int;
    begin Result := X + Y + FBias end;
    function TCalc.GetOp: TBinOp;
    begin Result := @Self.Add end;
    procedure TA.DoIt(const S: string);
    begin WriteLn(FTag, ': ', S) end;
    procedure TA.Fire;
    begin
      FFn := @Self.DoIt;
      FFn('fired')
    end;
    var
      R: TRec;
      M: TMethod;
      A: TAnimal;
      S: TM;
      C: TCalc;
      Op: TBinOp;
      X: TA;
    begin
      A := TDog.Create();
      A.FName := 'rex';
      S := @A.Speak;
      S();
      M.Code := TMethod(S).Code;
      M.Data := TMethod(S).Data;
      R.Handler := TM(M);
      R.Handler();
      C := TCalc.Create();
      C.FBias := 100;
      Op := C.GetOp();
      WriteLn(Op(3, 4));
      X := TA.Create();
      X.FTag := 'tag';
      X.Fire();
      X.FFn('again')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'dog rex' + LE +
    'dog rex' + LE +
    '107' + LE +
    'tag: fired' + LE +
    'tag: again' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodPtr_NoArgs;
const
  Src =
    '''
    program P;
    type
      TFoo = class(TObject)
      published
        procedure SayHi;
      end;
      TGreet = procedure of object;
    procedure TFoo.SayHi;
    begin WriteLn('hi') end;
    var F: TFoo; M: TMethod; G: TGreet;
    begin
      F := TFoo.Create();
      M.Code := MethodAddress(F, 'SayHi');
      M.Data := F;
      G := TGreet(M);
      G();
      F.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'hi' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodPtr_WithArgs;
const
  Src =
    '''
    program P;
    type
      TFoo = class(TObject)
      published
        procedure Show(const S: string; N: Int);
      end;
      TShow = procedure (const S: string; N: Int) of object;
    procedure TFoo.Show(const S: string; N: Int);
    begin
      WriteLn(S);
      WriteLn(IntToStr(N))
    end;
    var F: TFoo; M: TMethod; G: TShow;
    begin
      F := TFoo.Create();
      M.Code := MethodAddress(F, 'Show');
      M.Data := F;
      G := TShow(M);
      G('hello', 42);
      F.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'hello' + LE + '42' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodPtr_PreservesSelf;
const
  Src =
    '''
    program P;
    type
      TCounter = class(TObject)
        Value: Int;
      published
        procedure Print;
      end;
      TPrintMethod = procedure of object;
    procedure TCounter.Print;
    begin WriteLn(IntToStr(Value)) end;
    var C: TCounter; M: TMethod; G: TPrintMethod;
    begin
      C := TCounter.Create();
      C.Value := 99;
      M.Code := MethodAddress(C, 'Print');
      M.Data := C;
      G := TPrintMethod(M);
      G();
      C.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '99' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodPtrField_RoundTrip;
const
  Src =
    '''
    program P;
    type
      TFoo = class(TObject)
      published
        procedure SayHi;
      end;
      TGreet = procedure of object;
      THolder = class(TObject)
        Handler: TGreet;
      end;
    procedure TFoo.SayHi;
    begin WriteLn('field-ok') end;
    var
      F: TFoo;
      H: THolder;
      M: TMethod;
      G: TGreet;
    begin
      F := TFoo.Create();
      H := THolder.Create();
      M.Code := MethodAddress(F, 'SayHi');
      M.Data := F;
      H.Handler := TGreet(M);
      { Read the field into a local and invoke — exercises the field-read
        path (which must return the field address, not a single loadl). }
      G := H.Handler;
      G();
      H.Free();
      F.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'field-ok' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodPtrField_DirectCall_StmtForm;
const
  Src =
    '''
    program P;
    type
      TGreet = procedure of object;
      TFoo = class(TObject)
        Handler: TGreet;
      published
        procedure SayHi;
      end;
    procedure TFoo.SayHi;
    begin WriteLn('field-direct') end;
    var F: TFoo; M: TMethod;
    begin
      F := TFoo.Create();
      M.Code := MethodAddress(F, 'SayHi');
      M.Data := F;
      F.Handler := TGreet(M);
      F.Handler();
      F.Handler();
      F.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'field-direct' + LE + 'field-direct' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ClassBasics_Combined;
const
  {
    Class basics end to end: a global object's field written and read, a method
    reading a program global, a separately implemented method called with a
    different-case spelling, the vtable installed by a no-arg and an argument
    constructor (a virtual call then dispatches), a constructor called through a
    type alias running the user body, a forward-declared class (one vtable), a
    forward declaration whose completing spelling differs in case, an overloaded
    destructor reached through Free, and a string parameter passed to a method
    (leak-checked). }
  Src = '''
    program P;
    var gValue: Int;
    type
      TBase = class
        X: Int;
        procedure SetX(AVal: Int);
        function GetValue: Int;
        function Kind: string; virtual;
        procedure Bar(S: string);
      end;
      TDer = class(TBase)
        FN: Int;
        constructor Create(N: Int);
        function Kind: string; override;
      end;
      TThing = class
        X: Int;
        constructor Create();
      end;
      TAlias = TThing;
      TFwd = class;
      TFwd = class
        Y: Int;
      end;
      TState = class;
      Tstate = class
        FName: string;
      end;
      TOv = class
      public
        Buf: string;
        destructor Destroy(Why: Int); overload;
        destructor Destroy; overload;
      end;
    procedure TBase.SetX(AVal: Int);
    begin
      Self.X := AVal
    end;
    function TBase.GetValue: Int;
    begin
      Result := gValue + X
    end;
    function TBase.Kind: string;
    begin
      Result := 'base'
    end;
    procedure TBase.Bar(S: string);
    begin
      WriteLn('bar ', S)
    end;
    constructor TDer.Create(N: Int);
    begin
      FN := N
    end;
    function TDer.Kind: string;
    begin
      Result := 'der'
    end;
    constructor TThing.Create();
    begin
      X := 7
    end;
    destructor TOv.Destroy(Why: Int);
    begin
      WriteLn('destroy ', Why)
    end;
    destructor TOv.Destroy;
    begin
      WriteLn('destroy')
    end;
    var
      F: TBase; D: TDer; B: TBase; A: TThing; W: TFwd; S: Tstate; O: TOv;
    begin
      F := TBase.Create();
      F.X := 42;
      WriteLn(F.X);
      gValue := 100;
      F.setx(5);
      WriteLn(F.GetValue(), ' ', F.Kind());
      D := TDer.Create(9);
      B := D;
      WriteLn(B.Kind(), ' ', D.FN);
      A := TAlias.Create();
      WriteLn(A.X);
      W := TFwd.Create();
      W.Y := 3;
      S := Tstate.Create();
      S.FName := 'st' + 'ate';
      WriteLn(W.Y, ' ', S.FName);
      F.Bar('heap-' + 'arg');
      O := TOv.Create();
      O.Buf := 'b';
      O.Free();
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '42' + LE +
    '105 base' + LE +
    'der 9' + LE +
    '7' + LE +
    '3 state' + LE +
    'bar heap-arg' + LE +
    'destroy' + LE +
    'end' + LE, 0);
  AssertLeakFreeOnAll(Src, 'bar heap-arg');
end;

procedure TE2EClasses2Tests.TestRun_ClassARC_ReleaseTiming;
const
  {
    ARC release timing for class references, made visible by destructors that
    print: assigning nil releases at once, Free releases immediately and nils the
    variable so scope exit does not release again, a constructor with arguments
    leaves exactly one reference (so nil-ing the only variable destroys it), a
    field holding a shared child keeps it alive until the last owner goes and
    the owner's field cleanup releases it, and scope exit releases what is left. }
  Src = '''
    program P;
    type
      TInner = class
        V: Int;
        destructor Destroy; override;
      end;
      TOuter = class
        Tag: string;
        Child: TInner;
        destructor Destroy; override;
      end;
      TCtor = class
        FN: Int;
        constructor Create(N: Int);
        destructor Destroy; override;
      end;
    destructor TInner.Destroy;
    begin
      WriteLn('inner ', V, ' gone');
      inherited Destroy()
    end;
    destructor TOuter.Destroy;
    begin
      WriteLn('outer ', Tag, ' gone');
      inherited Destroy()
    end;
    constructor TCtor.Create(N: Int);
    begin
      FN := N
    end;
    destructor TCtor.Destroy;
    begin
      WriteLn('ctor ', FN, ' gone');
      inherited Destroy()
    end;
    procedure Run;
    var A, B: TOuter; I: TInner; C: TCtor; Last: TInner;
    begin
      I := TInner.Create();
      I.V := 1;
      I := nil;
      WriteLn('after nil');
      I := TInner.Create();
      I.V := 2;
      I.Free();
      WriteLn('after free ', I = nil);
      C := TCtor.Create(3);
      C := nil;
      WriteLn('after ctor nil');
      A := TOuter.Create();
      A.Tag := 'a';
      B := TOuter.Create();
      B.Tag := 'b';
      A.Child := TInner.Create();
      A.Child.V := 4;
      B.Child := A.Child;
      A := nil;
      WriteLn('child shared');
      B := nil;
      WriteLn('child released');
      Last := TInner.Create();
      Last.V := 5
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'inner 1 gone' + LE +
    'after nil' + LE +
    'inner 2 gone' + LE +
    'after free True' + LE +
    'ctor 3 gone' + LE +
    'after ctor nil' + LE +
    'outer a gone' + LE +
    'child shared' + LE +
    'outer b gone' + LE +
    'inner 4 gone' + LE +
    'child released' + LE +
    'inner 5 gone' + LE +
    'done' + LE, 0);
  AssertLeakFreeOnAll(Src, 'child released');
end;

procedure TE2EClasses2Tests.TestRun_RecordField_ShadowsGlobal_InFieldAccess;
const
  Src = '''
    program Sc1;
    type
      TArr = array[0..3] of Int;
      TInner = record A: TArr; N: Int; end;
      TRec = record A: TArr; In1: TInner; N: Int; end;
      TObj = class
      public
        R: TRec;
        procedure Run;
        procedure Direct;
      end;
    var R: TRec;
    procedure ShowGlobal(I: Int); begin WriteLn('global ', R.N, ' ', R.A[I], ' ', R.In1.N, ' ', R.In1.A[I]); end;
    procedure TObj.Run;
    var F: reference to procedure;
    begin
      F := procedure begin R.N := 1; R.A[1] := 71; R.In1.N := 2; R.In1.A[1] := 72; end;
      F();
      WriteLn('field  ', Self.R.N, ' ', Self.R.A[1], ' ', Self.R.In1.N, ' ', Self.R.In1.A[1]);
      ShowGlobal(1);
    end;
    procedure TObj.Direct;
    begin
      R.N := 5; R.A[2] := 6; R.In1.N := 7; R.In1.A[2] := 8;
      WriteLn('field  ', Self.R.N, ' ', Self.R.A[2], ' ', Self.R.In1.N, ' ', Self.R.In1.A[2]);
      ShowGlobal(2);
    end;
    var O: TObj;
    begin
      O := TObj.Create(); O.Run(); O.Direct(); O.Free();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'field  1 71 2 72' + LineEnding +
    'global 0 0 0 0' + LineEnding +
    'field  5 6 7 8' + LineEnding +
    'global 0 0 0 0' + LineEnding, 0);
end;

procedure TE2EClasses2Tests.TestRun_MemberArrayConst_NamedArrayType;
const
  Src = '''
    program CC2;
    type
      TArr = array[0..3] of Int;
      TColour = (cRed, cGreen, cBlue);
      TNames = array[0..1] of string;
      TObj = class
      public
        const CI: array[0..3] of Int32 = (1, 2, 3, 4);
        const CA: TArr = (5, 6, 7, 8);
        const CN: TNames = ('ann', 'bob');
        procedure Show;
      end;
      TRec = record
        const RA: TArr = (20, 21, 22, 23);
      end;
    const GA: TArr = (9, 10, 11, 12);
    procedure TObj.Show; begin WriteLn(CA[1], ' ', CN[0]); end;
    procedure ShowOpen(const A: array of Int); var X: Int; begin for X in A do Write(X, ' '); WriteLn(); end;
    var O: TObj; X: Int;
    begin
      WriteLn(TObj.CI[2], ' ', TObj.CA[2], ' ', GA[2], ' ', TObj.CN[1], ' ', TRec.RA[3]);
      O := TObj.Create(); O.Show(); O.Free();
      ShowOpen(TObj.CA);
      for X in TObj.CA do Write(X, ' '); WriteLn();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '3 7 11 bob 23' + LineEnding +
    '6 ann' + LineEnding +
    '5 6 7 8 ' + LineEnding +
    '5 6 7 8 ' + LineEnding, 0);
end;

procedure TE2EClasses2Tests.TestRun_MetaclassArrayElements;
const
  Src = '''
    program P;
    type
      TA = class end;
      TB = class(TA) end;
      TAC = class of TA;
    var
      S: array[0..1] of TAC;
      D: array of TAC;
      C: TAC;
    begin
      S[1] := TB;
      S[0] := TA;
      SetLength(D, 1);
      D[0] := TB;
      WriteLn(S[1] = TB, S[0] = TA, D[0] = TB);
      D := [TA, TB, TB];
      for C in D do
        Write(C = TB, ' ');
      WriteLn()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'TrueTrueTrue' + LE + 'False True True ' + LE, 0);
end;


procedure TE2EClasses2Tests.TestRun_MetaclassNil;
const
  Src = '''
    program P;
    type
      TA = class end;
      TB = class(TA) end;
      TAC = class of TA;
      THolder = class
        Cls: TAC;
      end;
    var
      C: TAC;
      H: THolder;

    function Describe(AC: TAC = nil): string;
    begin
      if AC = nil then
        Result := 'nil'
      else if AC = TB then
        Result := 'TB'
      else
        Result := 'TA';
    end;

    begin
      C := TB;
      Write(Describe(C), ' ');
      C := nil;
      Write(Describe(C), ' ', C = nil, ' ');
      Write(Describe(nil), ' ', Describe(), ' ', Describe(TA), ' ');
      H := THolder.Create();
      H.Cls := TB;
      H.Cls := nil;
      WriteLn(H.Cls = nil)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'TB nil True nil nil TA True' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_ClassNameOnClassRef;
const
  Src = '''
    program P;
    type
      TA = class end;
      TB = class(TA) end;
      TC = class(TB) end;
      TAClass = class of TA;
      THolder = class
        Cls: TAClass;
        function Kind(): string;
      end;
    var
      C: TAClass;
      H: THolder;
      M: array[0..1] of TAClass;

    function THolder.Kind(): string;
    begin
      Result := Cls.ClassName + '/' + Self.Cls.ClassName;
    end;

    function Pick(AFirst: Boolean): TAClass;
    begin
      if AFirst then
        Result := TC
      else
        Result := TA;
    end;

    procedure Show(AC: TAClass; var AV: TAClass; const AK: TAClass);
    var
      L: TAClass;
    begin
      L := AK;
      WriteLn(AC.ClassName, ' ', AV.ClassName, ' ', AK.ClassName, ' ',
        L.ClassName);
    end;

    begin
      C := TB;
      WriteLn(TB.ClassName, ' ', TA.ClassName, ' ', C.ClassName, ' ',
        C.Create().ClassName);
      WriteLn(C.ClassType = TB, ' ', TB.ClassType = C, ' ',
        C.ClassType = TA);
      Show(C, C, TC);
      H := THolder.Create();
      H.Cls := TC;
      M[1] := TB;
      WriteLn(H.Cls.ClassName, ' ', M[1].ClassName, ' ',
        Pick(True).ClassName, ' ', Pick(False).ClassName);
      WriteLn('[' + C.ClassName + ']', Length(TC.ClassName), ' ', H.Kind())
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'TB TA TB TB' + LE +
    'True True False' + LE +
    'TB TB TC TC' + LE +
    'TC TB TC TA' + LE +
    '[TB]2 TC/TC' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_CallReceiverEvaluatedBeforeArgs;
const
  Src = '''
    program P;
    type
      TH = class
      private
        function GetI(I: Int): Int;
        procedure SetI(I: Int; A: Int);
      public
        V: Int;
        procedure Put(A: Int);
        function Get(A: Int): Int;
        procedure Put7(A, B, C, D, E, F, G: Int);
        property Items[I: Int]: Int read GetI write SetI; default;
      end;
    var G: TH; N: Int;
    function TH.GetI(I: Int): Int; begin Result := V; end;
    procedure TH.SetI(I: Int; A: Int); begin V := A; end;
    procedure TH.Put(A: Int); begin V := A; end;
    function TH.Get(A: Int): Int; begin Result := A; end;
    procedure TH.Put7(A, B, C, D, E, F, G: Int); begin V := G; end;
    function MkH(): TH; begin Inc(N); Result := G; end;
    begin
      G := TH.Create();
      N := 0; MkH().Put(N); WriteLn('stmt ', G.V);
      N := 0; WriteLn('expr ', MkH().Get(N));
      N := 0; MkH().Put7(0, 0, 0, 0, 0, 0, N); WriteLn('stmt7 ', G.V);
      N := 0; G.Put(MkH().Get(N) + N); WriteLn('nested ', G.V);
      N := 0; MkH()[0] := N; WriteLn('setter ', G.V);
    end.
    ''';
var
  LE: string;
begin
  LE := LineEnding;
  AssertRunsOnAll(Src,
    'stmt 1' + LE + 'expr 1' + LE + 'stmt7 1' + LE + 'nested 2' + LE +
    'setter 1' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_MethodNamedWrite_CallsTheMethod;
const
  Src = '''
    program P;
    type
      TJ = class
      public
        N: Int;
      end;
      TStore = class
      private
        procedure Write(ARoot: TJ); overload;
        procedure WriteLn(const A: string; B: Int);
        static procedure Write(A, B: TJ); overload;
      public
        procedure Save();
      end;
    procedure TStore.Write(ARoot: TJ);
    begin
      System.WriteLn('own write ', ARoot.N)
    end;
    procedure TStore.WriteLn(const A: string; B: Int);
    begin
      System.WriteLn('own writeln ', A, B)
    end;
    static procedure TStore.Write(A, B: TJ);
    begin
      System.WriteLn('static write ', A.N + B.N)
    end;
    procedure TStore.Save();
    var
      R: TJ;
    begin
      R := TJ.Create();
      R.N := 7;
      Write(R);
      WriteLn('x', 3);
      Write(R, R)
    end;
    begin
      TStore.Create().Save();
      Write('builtin ');
      WriteLn(1)
    end.
    ''';
var
  LE: string;
begin
  LE := LineEnding;
  AssertRunsOnAll(Src,
    'own write 7' + LE + 'own writeln x3' + LE + 'static write 14' + LE +
    'builtin 1' + LE, 0);
end;

procedure TE2EClasses2Tests.TestRun_NestedTypeIntrinsics_InMethod;
const
  Src =
    '''
    program NI;
    type
      TMap = class
      private
        type
          TSmall = UInt16;
          TSlot = record Key: UInt32; Occupied: Boolean; end;
        var
          FSlots: array of TSlot;
      public
        procedure Run();
      end;
    procedure TMap.Run();
    const
      N = SizeOf(TSlot) + High(TSmall);
    begin
      SetLength(FSlots, 3);
      WriteLn(SizeOf(TSlot), ' ', High(TSmall), ' ', Low(TSmall), ' ', N, ' ',
        Length(FSlots) * SizeOf(TSlot));
    end;
    var
      M: TMap;
    begin
      M := TMap.Create();
      M.Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '8 65535 0 65543 24' + LineEnding, 0);
end;

procedure TE2EClasses2Tests.TestRun_CastThroughImplSectionAlias;
const
  UnitSrc =
    '''
    unit CastU;
    interface
    function Check(ABuf: Pointer): string;
    implementation
    uses SysUtils;
    type
      TAddr = UInt64;
      TSmall = Int16;
      TObj = class
        function Addr(ABuf: Pointer): TAddr;
      end;
    function TObj.Addr(ABuf: Pointer): TAddr;
    begin
      Result := TAddr(ABuf);
    end;
    function Check(ABuf: Pointer): string;
    var
      O: TObj;
    begin
      O := TObj.Create();
      Result := BoolToStr(O.Addr(ABuf) = UInt64(ABuf), True) + ' ' +
        IntToStr(TSmall(70000));
    end;
    end.
    ''';
  Src =
    '''
    program CastP;
    uses CastU;
    var
      X: Int32;
    begin
      WriteLn(Check(@X));
    end.
    ''';
var
  Outp: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compiles and runs',
    CompileAndRunWithUnit('CastU', UnitSrc, Src, Outp, Rc));
  AssertEquals('exit code', 0, Rc);
  AssertEquals('stdout', 'True 4464' + LineEnding, Outp);
end;

procedure TE2EClasses2Tests.TestRun_ReintroducedVirtual_TakesNewSlot;
const
  Src =
    '''
    program Reint;
    type
      TBase = class
        function Tag(): string; virtual;
      end;
      TC = class(TBase)
        function Tag(): string; reintroduce; virtual;
      end;
      TD = class(TC)
        function Tag(): string; override;
      end;
    function TBase.Tag(): string; begin Result := 'Base'; end;
    function TC.Tag(): string; begin Result := 'C'; end;
    function TD.Tag(): string; begin Result := 'D'; end;
    var
      B: TBase;
      C: TC;
    begin
      C := TC.Create();
      Write(C.Tag(), ' ');
      C := TD.Create();
      Write(C.Tag(), ' ');
      B := TD.Create();
      Write(B.Tag(), ' ');
      B := TC.Create();
      WriteLn(B.Tag());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'C D Base Base' + LineEnding, 0);
end;

initialization
  RegisterTest(TE2EClasses2Tests);

end.
