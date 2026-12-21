{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.arc;

{ E2E tests for ARC (Automatic Reference Counting) — class and interface
  lifetime, weak references, and leak-freedom.  Leak-freedom is checked two
  ways: valgrind (catches native-level UAF / invalid access — but NOT ARC
  refcount leaks, since the Blaise allocator is mmap-backed and invisible to
  valgrind's malloc interception) and the --debug ARC leak tracker (reports
  Blaise objects still live at exit — the true refcount-leak signal). }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EArcTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { for-in over an array field of an OWNED transient instance (MkObj().Arr,
      MkObj().D): the instance is made once and outlives the loop -- a dyn-array
      field read released it inline, so the loop walked freed elements }
    procedure TestRun_ForIn_OwnedTransientArrayFields;
    { Every field kind read off an OWNED transient instance (MkObj().S,
      MkObj().D, MkObj().F, MkObj().P.A[2], MkObj().Arr[1], ...) -- and more such
      reads in one statement than the 8 deferred-release slots reserved up front.
      A string or dyn-array field was released inline with the instance, so
      S := MkObj().S read freed storage (garbage, then a crash, on both ISAs); an
      array-field element or float field never released the instance at all; and
      a ninth deferral was a NotYet on arm64. }
    procedure TestRun_OwnedTransientBase_EveryFieldKind;
    procedure TestRun_Arc_ClassRecordOwnership;
    procedure TestRun_Arc_StringsParamsPointers;
    procedure TestRun_WeakAndUnretained_NonOwning;
    { An [Unretained] or [Weak] global still naming a live object at program
      exit is not released there: the object dies once, with its owner.
      x86-64 released [Unretained] globals at exit, freeing the object its
      owner then released again (BUG-20261219-x86-unretained-global-exit). }
    procedure TestRun_NonOwningGlobals_NotReleasedAtExit;
    { X.Free() on a [Weak] or [Unretained] X -- a local, a global, a field
      of Self or of another object, a static var bare or qualified -- clears
      X and leaves the object to its owner.  Free released a reference X
      never held: the owner's object was destroyed while in use and released
      again later (BUG-20261219-weak-free-overrelease). }
    procedure TestRun_FreeOnNonOwningReference_ClearsOnly;
    { for W in C with W a [Weak] or [Unretained] variable -- a local, a
      global, an interface, one captured by a nested routine, in a generic
      method -- over an array, an open array and an enumerator: W names each
      element and owns none.  The loop stored an owning reference: with a
      [Weak] W it crashed, with an [Unretained] W the last element leaked. }
    procedure TestRun_ForIn_NonOwningLoopVariable;
    { Prop.Free() where Prop reads a [Weak] or [Unretained] field: the field
      is cleared and the object stays with its owner, inside a method (the
      object was destroyed) and through a read-only property ("has no
      field"); a setter is not run, as for an owning field. }
    procedure TestRun_FreeThroughNonOwningProperty_ClearsOnly;
    { Free through a cast, TC(X) or X as TC, nested to any depth, clears X
      and releases only what X owns: `as` and nested casts of a [Weak] or
      [Unretained] slot destroyed the owner's object, and a nested cast of
      an owning one left it dangling. }
    procedure TestRun_FreeThroughCasts_ClearsTheSlot;
    { Prop.Free() in a method, Prop a property or static property reading a
      field straight, clears that field.  An owning field was left naming
      the freed object, a non-owning one released its owner's object, and in
      a static method it was "Undeclared variable". }
    procedure TestRun_FreeOnBareProperty_ClearsItsField;
    { A field of the class hides a global of its name in @W.Run as in
      W.Run(), whichever of the two is [Weak] (it bound the global, or
      failed with "Undeclared identifier ''"). }
    procedure TestRun_MethodPointer_FieldHidesGlobal;
    { Prop := V in a method writes the property's field, also when a local
      shares that field's name (the local was written). }
    procedure TestRun_PropertyWrite_PastLocalNamedLikeItsField;
    { Weak references in bulk cost time in proportion to their number: many
      slots on one target (a tree's children naming their parent) and many
      targets.  Unregistering a slot scanned its target's whole slot list,
      and every release walked a chain of a fixed 256-bucket table, so
      releasing a large tree took seconds. }
    procedure TestRun_WeakRefs_InBulk_ScaleLinearly;
    { an [Unretained] / [Weak] field written through a CAST receiver
      (TSub(L.Items[0]).F := V) takes no reference: x86-64 retained the new
      value and RELEASED THE OLD one, which the field never owned -- an
      over-release that freed the compiler's own type descriptors }
    procedure TestRun_UnretainedFieldThroughCast_TakesNoReference;
    procedure TestRun_ClassArc_NoExplicitFree_Valgrind;
    procedure TestRun_InterfaceArc_CarriesLifetime_Valgrind;
    procedure TestRun_WeakRef_BreaksCycle_Valgrind;
    procedure TestRun_ClassDestroy_FreesBuffer_Valgrind;
    procedure TestRun_TListARC_Valgrind;
    procedure TestRun_IntfValueParam_Retained_Valgrind;
    { Regression: a const string param bound to a freshly-built TEMPORARY must
      stay alive for the whole call.  Under the const-param ARC elision the
      callee skips the retain, so the call site must keep the temporary alive
      (EnsureConstStringRef).  A string LITERAL hides this (it is immortal); a
      concatenation result does not. }
    procedure TestRun_ConstStringTemp_StaysAlive_Valgrind;
    { Caller-side companion to the elision: a +0 concat transient forwarded
      through nested const-string routines and read again afterwards. }
    procedure TestRun_ConstStringParam_TransientRetained_Valgrind;
    { Three instantiations of the same generic class: verifies the Pointer→class
      ARC coercion bug is fixed (the 3rd instantiation no longer uses freed memory). }
    procedure TestRun_ThreeGenericInstances_AllWork;
    { A Pointer-returning rvalue (TObjectList.Items[K]) assigned into a TObject
      local must retain, so the local's scope-exit release only balances that
      retain and does not drop the list-held object's refcount.  Guards against
      dispatching the assignment ARC on the RHS (Pointer) type instead of the
      LHS (class) slot type. }
    procedure TestRun_PtrRvalueToClassLocal_PreservesLifetime;
    procedure TestRun_ClassVarAssignNil_Destroys;
    { A method call whose receiver is a deep field chain rooted in a
      transient function result — MakeIt().A.B.Method() — must keep the
      transient alive until the call completes.  The native backend released
      the transient after the FIRST field hop, and _ClassRelease at refcount 0
      runs _FieldCleanup, freeing the intermediate objects (A, then B) the rest
      of the chain still dereferences — a use-after-free that crashed when the
      chain had two or more hops before the call.  Guards both backends. }
    procedure TestRun_TransientDeepChainMethodCall_NoUseAfterFree;
    { Free on a method-call-result receiver (B.Grab().Free()): the getter
      hands back an owned +1 temporary, so Free is a single balanced
      release — no leak, no double-free.  Guards the arm64 general-
      expression Free branch (mirrors x86-64). }
    procedure TestRun_FreeOnCallResult_NoLeak_Valgrind;
    { A retained managed field read off an owned-transient base:
      MakeThing().Name (string field) and MakeThing().Obj (class field).
      The base is released as part of the read; the loaded value must still
      be correct.  Both backends.  (Value correctness — the leak-freedom of
      the class arm is guarded separately by the valgrind test below.) }
    procedure TestRun_RetainedFieldReadOnTransient_Correct;
    { The class-field-on-transient read must be LEAK-FREE (BUG-048): both
      backends defer the transient's release to statement end rather than
      AddRef-pinning the borrowed field value.  Uses the --debug ARC leak
      tracker (NOT valgrind — the Blaise allocator is mmap-backed, so
      valgrind sees zero malloc traffic and cannot observe an ARC leak; the
      tracker reports surviving objects at exit).  The pre-fix pin left one
      TOuter + one TInner unreleased per such read on arm64. }
    procedure TestRun_ClassFieldReadOnTransient_NoLeak_Debug;
    { A dynamic-array function return (function MakeArr: TArr): the Result's
      +1 transfers to the caller, which releases the old value and stores the
      new one with no extra retain.  Must be leak-free and double-free-free —
      the transfer has to balance exactly. }
    procedure TestRun_DynArrayFunctionReturn_NoLeak_Valgrind;
    { A record-returning call stored into an array element where the element
      is a MANAGED record (string field): Arr[I] := MakeSpec().  The dest
      element's old managed refs are released and the callee's +1 refs
      transfer in — must be leak-free and double-free-free. }
    procedure TestRun_ManagedRecordCallIntoElement_NoLeak_Valgrind;
    { A record whose ONLY managed content is a static-array-of-class field
      must keep full ARC discipline on return + copy.  RecretManagedClean
      lacked a tyStaticArray case, so such a record register-returned and
      copied by bare memcpy — shared refs then double-released at scope exit
      (BUG-20260721-recretclean-static-array-of-managed). }
    procedure TestRun_RecordStaticArrayOfClassOnly_ReturnAndCopy_NoLeak;
    { Discarded calls to sret-returning functions: the call site must pass a
      hidden buffer (the bug had the callee writing through a garbage
      register) and release the discarded result's managed content
      (BUG-20260722-discarded-sret-call-no-buffer). }
    procedure TestRun_DiscardedSretCalls_NoLeak;
    { A deferred transient release under a short-circuit `and` that skips
      the deferring operand on some iterations: the statement-end flush must
      release nil, not an uninitialised slot (arm64 crashed) or the pointer an
      earlier iteration already released (x86-64 double release, a crash
      under --debug).  BUG-20261009-pendrel-stale-slot. }
    procedure TestRun_DeferredRelease_ShortCircuitSkip;
    { A field read off a record-returning call or a record-typed property
      (F(1).Value, B.Next(10).Kind, O.T.V, O[4].V) -- string, integer,
      float, class and short-circuited forms -- must not leak the record.
      BUG-20261009-recordcall-field-read-leak. }
    procedure TestRun_RecordCallFieldRead_NoLeak;
    procedure TestRun_RecordPropFieldRead_NoLeak;
    { A method called on an owned transient receiver -- a statement, a
      discarded function result, an expression -- frees the receiver
      (x86-64 leaked every one). }
    procedure TestRun_OwnedMethodReceiver_Freed;
    { TC(X).Free() on a variable, a field of Self, a field and an element:
      X is released AND nilled, so it no longer aliases the next allocation
      (the release left X dangling, and scope exit released the new owner's
      object early) }
    procedure TestRun_FreeThroughCast_NilsTheOperand;
    { statements on a parenthesised receiver: calls, a field and an element
      write, a failing as check raising, and (O as TChild).Free() nilling O }
    procedure TestRun_ParenReceiverStmt_CallWriteAndFree;
    { A by-value dyn-array param must keep the buffer alive even when the
      caller's own reference is dropped mid-call
      (BUG-20260721-byval-dynarray-param-no-arc). }
    procedure TestRun_ByValDynArrayParam_SurvivesCallerDrop;
    { Property-setter transient disposal must not over-release: the setter's
      stored copy stays valid after the caller disposes its transient
      (BUG-20260721-propsetter-owned-transient-str-leak). }
    procedure TestRun_PropSetterTransientValue_StoredCopySurvives;
    { A NON-storing by-value setter (the TStringList.SetText shape): the
      callee's param entry/exit cycle frees an unpinned rc=0 transient
      during the call — the disposal must pin BEFORE the call, or the
      post-call release double-frees
      (BUG-20260721-propsetter-owned-transient-str-leak). }
    procedure TestRun_PropSetterTransient_NonStoringSetter_NoDoubleFree;
    { a class FIELD of a record variable / var record param assigned a call
      result: each replaced object is freed (x86-64 leaked every one) }
    procedure TestRun_RecordVarField_OwnedStore_NoLeak;
    { a constructor call owns its instance from allocation: a retain /
      release pair inside the constructor (Self through a routine's local, a
      closure capturing Self then cleared) took the instance 0 -> 1 -> 0 --
      it was destroyed under the constructor and again when dropped
      (BUG-20261020-thread-exit-flaky-segv) }
    procedure TestRun_CtorSelfRetainRelease_NotFreedEarly;
    { a temporary constructed object (TFoo.Create(3).N) is released at the
      end of its statement -- it was never freed }
    procedure TestRun_CtorTemporary_Released;
    { the in-flight exception owns one reference: raise of an owned operand
      hands it over, of a variable retains it; a handler var takes it over,
      a handler without one releases it; re-raise and finally pass it on --
      every exception freed exactly once }
    procedure TestRun_ExceptionOwnership_EveryPath;
    { A method's receiver stays alive for the call when the caller does not
      own it: a global, a [Weak] variable, a var or const parameter, a field,
      an array element -- the method may drop the last reference to it
      (Holder.Close() doing Holder := nil) and used to run on freed memory.
      Also: an instance being destroyed is not destroyed again by a
      retain/release pair made through an [Unretained] back-pointer. }
    procedure TestRun_MethodReceiver_HeldForTheCall;
    procedure TestRun_StoreBeforeRelease_DestructorSeesNewValue;
    procedure TestRun_StoreBeforeRelease_ClosureTargets;
    { The same for an interface receiver, a method pointer's receiver, a
      getter's receiver and a closure's environment (a handler that clears
      the field it is stored in). }
    procedure TestRun_CallableReceiver_HeldForTheCall;
    { The shape Facet's shortcut dialog had: a dialog's result handler (a
      closure the dialog owns) clears the window's reference to the dialog --
      the last one -- and then calls a method that assigns strings in a case
      inside try ... except.  The closure's environment was freed under its
      own body, and the strings that followed were built over it: a
      segmentation fault, or "_StringRelease corrupted header (bad
      capacity)" later, depending on the heap's layout. }
    procedure TestRun_HandlerClearsItsOwner_StringsInCaseInTry;
    { A receiver held for a call in a LOOP CONDITION (while G.Next() do,
      repeat ... until not G.Next(), a getter, an interface call) is released
      every iteration: x86-64 took the fused compare-and-branch, which has no
      flush, and kept one reference per iteration. }
    procedure TestRun_HeldReceiver_InLoopCondition_NoLeak;
    { Free() on a class field of a RECORD that is not its first field --
      a global, a local, a var parameter, an array element, a record held
      in a class, through a cast: arm64 read the
      record's first field as the base and released through it
      (BUG-20261128-record-field-free-offset) }
    procedure TestRun_RecordField_Free_NilsTheField;
  end;

implementation

procedure TE2EArcTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-arc');
end;

const
  LE = #10;

  SrcClassArcNoFree = '''
    program P;
    type
      TInner = class
        V: Int;
      end;
      TOuter = class
        Child: TInner;
      end;
    var
      A, B: TOuter;
      I:    TInner;
    begin
      A       := TOuter.Create();
      I       := TInner.Create();
      I.V     := 42;
      A.Child := I;
      B       := A;
      WriteLn(B.Child.V)
    end.
    ''';

  SrcInterfaceArcLifetime = '''
    program P;
    type
      IThing = interface
        procedure Emit;
      end;
      TThing = class(TObject, IThing)
        FValue: Int;
        procedure Emit;
      end;
    procedure TThing.Emit;
    begin
      WriteLn(Self.FValue)
    end;
    var
      T: TThing;
      F: IThing;
    begin
      T        := TThing.Create();
      T.FValue := 17;
      F        := T;
      F.Emit()
    end.
    ''';

  SrcWeakCycle = '''
    program P;
    type
      TNode = class
        Value: Int;
        [Weak] Other: TNode;
      end;
    var
      A, B: TNode;
    begin
      A := TNode.Create();
      B := TNode.Create();
      A.Value := 1;
      B.Value := 2;
      A.Other := B;
      B.Other := A;
      WriteLn(A.Value);
      WriteLn(B.Value)
    end.
    ''';

  SrcDestroyFreesBuffer = '''
    program P;
    type
      TBuf = class
        FData: ^Int;
        procedure Init;
        procedure Destroy;
      end;
    procedure TBuf.Init;
    begin
      Self.FData := GetMem(4 * SizeOf(Int))
    end;
    procedure TBuf.Destroy;
    begin
      FreeMem(Self.FData);
      Self.FData := nil
    end;
    var B: TBuf;
    begin
      B := TBuf.Create();
      B.Init();
      WriteLn('ok')
    end.
    ''';

  SrcTListARCValgrind = '''
    program P;
    type
      TList = class
        FData:     ^Int32;
        FCount:    Int32;
        FCapacity: Int32;
        procedure Grow;
        procedure Add(V: Int32);
        function  Get(I: Int32): Int32;
        procedure Destroy;
        property Count: Int32 read FCount;
      end;
    procedure TList.Grow;
    var NewCap: Int32;
    begin
      if Self.FCapacity = 0 then NewCap := 4
      else NewCap := Self.FCapacity * 2;
      Self.FData     := ReallocMem(Self.FData, NewCap * SizeOf(Int32));
      Self.FCapacity := NewCap
    end;
    procedure TList.Add(V: Int32);
    var Dest: ^Int32;
    begin
      if Self.FCount = Self.FCapacity then Self.Grow();
      Dest  := Pointer(Self.FData) + Self.FCount * SizeOf(Int32);
      Dest^ := V;
      Self.FCount := Self.FCount + 1
    end;
    function TList.Get(I: Int32): Int32;
    var Src: ^Int32;
    begin
      Src    := Pointer(Self.FData) + I * SizeOf(Int32);
      Result := Src^
    end;
    procedure TList.Destroy;
    begin
      FreeMem(Self.FData);
      Self.FData := nil
    end;
    var L: TList;
    begin
      L := TList.Create();
      L.Add(10);
      L.Add(20);
      L.Add(30);
      WriteLn(L.Get(0));
      WriteLn(L.Get(1));
      WriteLn(L.Get(2));
      WriteLn(L.Count)
    end.
    ''';

  { Free on a method-call-result receiver: Grab returns a freshly-created
    (+1 owned) instance, Free balances that +1.  No leak (the instance is
    freed), no double-free (nothing else holds it). }
  SrcFreeOnCallResult = '''
    program P;
    type
      TThing = class
      public
        V: Int;
      end;
      TBox = class
      public
        function Grab: TThing;
      end;
    function TBox.Grab: TThing;
    begin
      Result := TThing.Create();
      Result.V := 9
    end;
    var
      B: TBox;
    begin
      B := TBox.Create();
      B.Grab().Free();
      WriteLn(1);
      B.Free()
    end.
    ''';

procedure TE2EArcTests.TestRun_ClassArc_NoExplicitFree_Valgrind;
var Output: string; RCode: Int; Log: string; OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(SrcClassArcNoFree, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('field reread', '42' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(SrcClassArcNoFree, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  OK := RunUnderValgrind(SrcClassArcNoFree, Log);
  if not OK then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('valgrind reported errors or leaks:' + LE + Log);
  end;
end;

procedure TE2EArcTests.TestRun_InterfaceArc_CarriesLifetime_Valgrind;
var Output: string; RCode: Int; Log: string; OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(SrcInterfaceArcLifetime, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('interface method result', '17' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(SrcInterfaceArcLifetime, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  OK := RunUnderValgrind(SrcInterfaceArcLifetime, Log);
  if not OK then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('valgrind reported errors or leaks:' + LE + Log);
  end;
end;

procedure TE2EArcTests.TestRun_WeakRef_BreaksCycle_Valgrind;
var Output: string; RCode: Int; Log: string; OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(SrcWeakCycle, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('values printed via A/B', '1' + LE + '2' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(SrcWeakCycle, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  OK := RunUnderValgrind(SrcWeakCycle, Log);
  if not OK then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('valgrind reported errors or leaks:' + LE + Log);
  end;
end;

procedure TE2EArcTests.TestRun_ClassDestroy_FreesBuffer_Valgrind;
var Output: string; RCode: Int; Log: string; OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcDestroyFreesBuffer, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('stdout', 'ok' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(SrcDestroyFreesBuffer, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  OK := RunUnderValgrind(SrcDestroyFreesBuffer, Log);
  if not OK then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('Destroy did not free buffer — valgrind reports:' + LE + Log);
  end;
end;

procedure TE2EArcTests.TestRun_TListARC_Valgrind;
var Output: string; RCode: Int; Log: string; OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcTListARCValgrind, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('stdout',
    '10' + LE + '20' + LE + '30' + LE + '3' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(SrcTListARCValgrind, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  OK := RunUnderValgrind(SrcTListARCValgrind, Log);
  if not OK then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('TList FData leaked — valgrind reports:' + LE + Log);
  end;
end;

const
  { Three instantiations of the same generic class implementing a generic
    interface.  The 3rd instantiation previously failed at link time because
    the Pointer→class coercion in FindGeneric emitted no _ClassAddRef, causing
    the template TObject to be prematurely destroyed on the 2nd call.  This
    test verifies all three compile, link, and produce correct output. }
  SrcThreeGenericInstances = '''
    program P;
    type
      IBox<T> = interface
        function  GetValue: T;
        procedure SetValue(V: T);
      end;
      TBox<T> = class(IBox<T>)
        FValue: T;
        function  GetValue: T;
        procedure SetValue(V: T);
        property Value: T read GetValue write SetValue;
      end;
    function TBox<T>.GetValue: T;
    begin
      Result := Self.FValue
    end;
    procedure TBox<T>.SetValue(V: T);
    begin
      Self.FValue := V
    end;
    var
      A: TBox<Int>;
      B: TBox<Boolean>;
      C: TBox<Int>;
    begin
      A := TBox<Int>.Create();
      A.Value := 10;
      B := TBox<Boolean>.Create();
      B.Value := True;
      C := TBox<Int>.Create();
      C.Value := 30;
      WriteLn(A.Value);
      if B.Value then WriteLn(1) else WriteLn(0);
      WriteLn(C.Value)
    end.
    ''';

const
  { By-value interface param: the callee must retain it on entry, because the
    caller's reference can be dropped during the call.  Here DoSomething nils
    the global F (the caller's sole owner) *before* using MyIntf again.  With
    the entry retain the object survives until DoSomething returns; without it
    the second MyIntf.Get would be a use-after-free.  Valgrind must report no
    error and no leak (the entry retain is balanced by the exit release). }
  SrcIntfValueParamRetained = '''
    program P;
    type
      IThing = interface
        function Get: Int;
      end;
      TThing = class(TObject, IThing)
        FValue: Int;
        function Get: Int;
      end;
    function TThing.Get: Int;
    begin
      Result := Self.FValue
    end;
    var
      F: IThing;
    procedure DoSomething(MyIntf: IThing);
    begin
      WriteLn(MyIntf.Get());
      F := nil;            { drop the caller's only other reference }
      WriteLn(MyIntf.Get())  { still valid: callee retained it on entry }
    end;
    var
      T: TThing;
    begin
      T := TThing.Create();
      T.FValue := 55;
      F := T;
      DoSomething(F)
    end.
    ''';

procedure TE2EArcTests.TestRun_IntfValueParam_Retained_Valgrind;
var Output: string; RCode: Int; Log: string; OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcIntfValueParamRetained, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('stdout', '55' + LE + '55' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(SrcIntfValueParamRetained, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  OK := RunUnderValgrind(SrcIntfValueParamRetained, Log);
  if not OK then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('interface value param not retained — valgrind reports:' + LE + Log);
  end;
end;

const
  { Pass a freshly-concatenated temporary as a const string param, then read
    it inside the callee.  Without the callee-side retain the temporary's
    refcount hits zero at the call site and the string is freed before Use
    reads it — a use-after-free valgrind catches.  A literal would not expose
    this (it is immortal), so the argument must be a built-at-runtime value. }
  SrcConstStringTemp = '''
    program P;
    procedure Use(const S: string);
    begin
      WriteLn(S);
      WriteLn(Length(S))
    end;
    var
      A, B: string;
    begin
      A := 'hello';
      B := 'world';
      Use(A + ' ' + B)
    end.
    ''';

procedure TE2EArcTests.TestRun_ConstStringTemp_StaysAlive_Valgrind;
var Output: string; RCode: Int; Log: string; OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcConstStringTemp, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('stdout', 'hello world' + LE + '11' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(SrcConstStringTemp, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  OK := RunUnderValgrind(SrcConstStringTemp, Log);
  if not OK then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('const string temp freed mid-call — valgrind reports:' + LE + Log);
  end;
end;

const
  { Caller-side companion to the const-param elision.  A string concat result
    leaves _StringConcat at rc=0 (a "+0 transient").  The callee no longer
    retains the const-string buffer, so the call site must keep it alive for
    the duration of the call.  Process forwards the borrowed buffer to a
    nested const-string routine and reads it again afterwards; without the
    caller-side retain inserted by EnsureConstStringRef the buffer is freed
    mid-call and the trailing WriteLn observes corrupted data (or aborts).

    Valgrind catches the converse regression: an over-retain that never gets
    released would leak the concat buffer. }
  SrcConstStrTransient = '''
    program P;
    procedure Inner(const T: string);
    begin
      WriteLn(T)
    end;
    procedure Process(const S: string);
    begin
      Inner(S);
      Inner(S);
      WriteLn(S)
    end;
    begin
      Process('foo' + 'bar')
    end.
    ''';

procedure TE2EArcTests.TestRun_ConstStringParam_TransientRetained_Valgrind;
var Output: string; RCode: Int; Log: string; OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcConstStrTransient, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('stdout', 'foobar' + LE + 'foobar' + LE + 'foobar' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(SrcConstStrTransient, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  OK := RunUnderValgrind(SrcConstStrTransient, Log);
  if not OK then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('const-string transient retain missing — valgrind reports:' + LE + Log);
  end;
end;

procedure TE2EArcTests.TestRun_ThreeGenericInstances_AllWork;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcThreeGenericInstances, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('all three instances produce correct output',
    '10' + LE + '1' + LE + '30' + LE, Output);
end;

const
  { Regression: assigning a Pointer-returning expression (TObjectList.Items[K])
    into a TObject local must retain.  Builds the list inside the program, walks
    it with a plain TObject local in Borrow, and tracks TThing.Destroy via a
    counter.  Asserts the object survives Borrow (counter 0) and is freed only
    when L.Free runs (counter 1).  If the assignment dispatched ARC on the RHS
    Pointer type it would skip the retain, and Borrow's scope-exit release would
    drop the list-held refcount to zero and run Destroy mid-program. }
  SrcPtrRvalueClassLocal = '''
    program P;
    uses contnrs;
    type
      TThing = class
        procedure Destroy; override;
      end;
    var
      L:     TObjectList;
      Freed: Int;
    procedure TThing.Destroy;
    begin
      Freed := Freed + 1
    end;
    procedure Borrow;
    var S: TObject;
    begin
      S := L.Items[0]
    end;
    begin
      Freed := 0;
      L := TObjectList.Create(True);
      L.Add(TThing.Create());
      Borrow();
      WriteLn(Freed);
      L.Free();
      WriteLn(Freed)
    end.
    ''';

procedure TE2EArcTests.TestRun_PtrRvalueToClassLocal_PreservesLifetime;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcPtrRvalueClassLocal, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('counter after Borrow then after L.Free()',
    '0' + LE + '1' + LE, Output);
end;

const
  SrcClassAssignNil = '''
    program P;
    type
      TThing = class
        destructor Destroy; override;
      end;
    destructor TThing.Destroy;
    begin
      WriteLn('destroyed');
      inherited Destroy()
    end;
    var O: TThing;
    begin
      O := TThing.Create();
      O := nil;
      WriteLn('done')
    end.
    ''';

procedure TE2EArcTests.TestRun_ClassVarAssignNil_Destroys;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRunWithRTL(SrcClassAssignNil, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('O := nil triggers destroy',
    'destroyed' + LE + 'done' + LE, Output);
end;

const
  SrcTransientDeepChain = '''
    program P;
    type
      TInner = class
        Val: Int;
        function GetVal: Int;
      end;
      TBlk = class
        Inner: TInner;
        constructor Create;
      end;
      TProg = class
        Blk: TBlk;
        constructor Create;
      end;
    function TInner.GetVal: Int;
    begin
      Result := Self.Val
    end;
    constructor TBlk.Create;
    begin
      Self.Inner := TInner.Create();
      Self.Inner.Val := 7
    end;
    constructor TProg.Create;
    begin
      Self.Blk := TBlk.Create()
    end;
    function MakeProg: TProg;
    begin
      Result := TProg.Create()
    end;
    var
      V, I: Int;
    begin
      { Two field hops (.Blk.Inner) before the method call, on a transient
        function result that is never explicitly freed.  The loop forces the
        freed-then-reused arena to surface a use-after-free deterministically. }
      V := 0;
      for I := 0 to 50 do
        V := V + MakeProg().Blk.Inner.GetVal();
      WriteLn(V)
    end.
    ''';

procedure TE2EArcTests.TestRun_TransientDeepChainMethodCall_NoUseAfterFree;
var Log: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { 51 iterations * 7 = 357.  Both backends must agree on the value. }
  AssertRunsOnAll(SrcTransientDeepChain, '357' + LE, 0);
  { The use-after-free is non-deterministic at the stdout level (a freed-then-
    not-yet-reused read returns the old value), so the value check above can
    pass even when the bug is present.  valgrind on the NATIVE binary detects
    the invalid read deterministically — this is the real regression guard. }
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  if not RunUnderValgrindNative(SrcTransientDeepChain, Log) then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('native valgrind reported an invalid access (use-after-free):' + LE + Log);
  end;
end;

procedure TE2EArcTests.TestRun_FreeOnCallResult_NoLeak_Valgrind;
var Output: string; RCode: Int; Log: string; OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(SrcFreeOnCallResult, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('ran', '1' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(SrcFreeOnCallResult, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  OK := RunUnderValgrind(SrcFreeOnCallResult, Log);
  if not OK then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('valgrind reported errors or leaks:' + LE + Log);
  end;
end;

procedure TE2EArcTests.TestRun_RetainedFieldReadOnTransient_Correct;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { string field off a transient base: base released inline, string survives }
  AssertRunsOnAll(
    '''
    program P;
    type
      TThing = class
      public
        Name: string;
      end;
    function MakeThing: TThing;
    begin
      Result := TThing.Create();
      Result.Name := 'hello'
    end;
    var S: string;
    begin
      S := MakeThing().Name;
      WriteLn(S)
    end.
    ''',
    'hello' + LE, 0);
  { class field off a transient base: the base release is DEFERRED (both
    backends, BUG-048) so the loaded object outlives the transient — valid }
  AssertRunsOnAll(
    '''
    program P;
    type
      TInner = class
      public
        N: Int;
      end;
      TThing = class
      public
        Obj: TInner;
      end;
    function MakeThing: TThing;
    begin
      Result := TThing.Create();
      Result.Obj := TInner.Create();
      Result.Obj.N := 7
    end;
    var X: TInner;
    begin
      X := MakeThing().Obj;
      WriteLn(X.N)
    end.
    ''',
    '7' + LE, 0);
end;

procedure TE2EArcTests.TestRun_DynArrayFunctionReturn_NoLeak_Valgrind;
const
  Src = '''
    program P;
    type TArr = array of Int;
    function MakeArr(N: Int): TArr;
    var I: Int;
    begin
      SetLength(Result, N);
      for I := 0 to N - 1 do
        Result[I] := I * 10
    end;
    var
      A: TArr;
      I, Sum: Int;
    begin
      A := MakeArr(4);
      Sum := 0;
      for I := 0 to 3 do
        Sum := Sum + A[I];
      WriteLn(Sum)
    end.
    ''';
var Output: string; RCode: Int; Log: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('0+10+20+30', '60' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(Src, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  if not RunUnderValgrind(Src, Log) then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('valgrind reported errors or leaks:' + LE + Log);
  end;
end;

procedure TE2EArcTests.TestRun_ManagedRecordCallIntoElement_NoLeak_Valgrind;
const
  Src = '''
    program P;
    type
      TSpec = record
        Name: string;
        Kind: Int;
      end;
      TArr = array of TSpec;
    function MakeSpec(N: Int): TSpec;
    begin
      Result.Name := 'tool';
      Result.Kind := N
    end;
    var
      Arr: TArr;
      I, Sum: Int;
    begin
      SetLength(Arr, 3);
      for I := 0 to 2 do
        Arr[I] := MakeSpec(I * 10);
      Sum := 0;
      for I := 0 to 2 do
        Sum := Sum + Arr[I].Kind;
      WriteLn(Arr[0].Name);
      WriteLn(Sum)
    end.
    ''';
var Output: string; RCode: Int; Log: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('name + 0+10+20', 'tool' + LE + '30' + LE, Output);
  { real ARC-leak guard (valgrind is blind to the mmap allocator) }
  AssertLeakFreeOnAll(Src, '');
  if not ValgrindAvailable() then begin Ignore('valgrind not installed'); Exit; end;
  if not RunUnderValgrind(Src, Log) then
  begin
    if Log = '' then Log := '(valgrind produced no output)';
    Fail('valgrind reported errors or leaks:' + LE + Log);
  end;
end;

procedure TE2EArcTests.TestRun_RecordStaticArrayOfClassOnly_ReturnAndCopy_NoLeak;
const
  Src = '''
    program P;
    type
      TThing = class
      public
        V: Int;
      end;
      TR = record
        Arr: array[0..1] of TThing;
      end;
    function Make(): TR;
    begin
      Result.Arr[0] := TThing.Create();
      Result.Arr[0].V := 7;
      Result.Arr[1] := TThing.Create();
      Result.Arr[1].V := 8
    end;
    var
      A, B: TR;
    begin
      A := Make();
      B := A;
      WriteLn(B.Arr[0].V + B.Arr[1].V)
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('field values survive copy', '15' + LE, Output);
  { the double-release from a bare-memcpy copy shows up here }
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_OwnedMethodReceiver_Freed;
const
  Src = '''
    program P;
    type
      TL = class
        procedure Hello();
        function Num(): Int;
        destructor Destroy(); override;
      end;
    var Frees: Int;
    procedure TL.Hello(); begin WriteLn('hi') end;
    function TL.Num(): Int; begin Result := 5 end;
    destructor TL.Destroy(); begin Frees := Frees + 1; inherited Destroy() end;
    function MakeL(): TL; begin Result := TL.Create() end;
    begin
      MakeL().Hello();
      MakeL().Num();
      WriteLn(MakeL().Num());
      WriteLn('frees ', Frees)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'hi' + LE + '5' + LE + 'frees 3' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_FreeThroughCast_NilsTheOperand;
const
  Src = '''
    program P;
    type
      TC = class
        Tag: Int;
        destructor Destroy(); override;
      end;
      THolder = class
        F: TObject;
        procedure Drop();
      end;
    var Frees: Int;
    destructor TC.Destroy(); begin Frees := Frees + 1; inherited Destroy() end;
    procedure THolder.Drop(); begin TC(F).Free() end;
    procedure Go();
    var
      O: TObject;
      Y: TC;
      H: THolder;
      A: array of TObject;
    begin
      O := TC.Create();
      TC(O).Free();
      Y := TC.Create();
      WriteLn('var ', O = nil, ' ', O = TObject(Y));
      H := THolder.Create();
      H.F := TC.Create();
      TC(H.F).Free();
      WriteLn('field ', H.F = nil);
      H.F := TC.Create();
      H.Drop();
      WriteLn('self field ', H.F = nil);
      SetLength(A, 1);
      A[0] := TC.Create();
      TC(A[0]).Free();
      WriteLn('element ', A[0] = nil);
      WriteLn('frees ', Frees)
    end;
    begin
      Go();
      WriteLn('frees ', Frees)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'var True False' + LE + 'field True' + LE +
    'self field True' + LE + 'element True' + LE + 'frees 4' + LE +
    'frees 5' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_ParenReceiverStmt_CallWriteAndFree;
const
  Src = '''
    program P;
    uses SysUtils;
    type
      TBase = class
      end;
      TChild = class(TBase)
        Tag: Int;
        Items: array[0..2] of Int;
        procedure Bump();
        destructor Destroy(); override;
      end;
    var
      Frees: Int;
    procedure TChild.Bump();
    begin
      Tag := Tag + 1
    end;
    destructor TChild.Destroy();
    begin
      Frees := Frees + 1;
      inherited Destroy()
    end;
    procedure Go();
    var
      O, B: TBase;
    begin
      O := TChild.Create();
      (O as TChild).Bump();
      (O as TChild).Bump();
      (O as TChild).Items[1] := 5;
      (TChild(O)).Tag := (O as TChild).Tag + 10;
      WriteLn((O as TChild).Tag, ' ', (O as TChild).Items[1]);
      (O as TChild).Free();
      WriteLn(O = nil, ' ', Frees);
      B := TBase.Create();
      try
        (B as TChild).Bump();
        WriteLn('no raise')
      except
        on E: Exception do WriteLn('bad cast')
      end
    end;
    begin
      Go();
      WriteLn('frees ', Frees)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '12 5' + LE + 'True 1' + LE + 'bad cast' + LE +
    'frees 1' + LE, 0);
  AssertLeakFreeOnAll(Src, 'bad cast');
end;

procedure TE2EArcTests.TestRun_RecordCallFieldRead_NoLeak;
const
  Src = '''
    program P;
    type
      TObj = class V: Int; end;
      IGreet = interface function Hi(): Int; end;
      TG = class(TObject, IGreet) public function Hi(): Int; end;
      TTok = record
        Kind: Int; Value: string; D: Float64; O: TObj; A: array of Int;
        G: IGreet;
      end;
      TBase = class
        function Next(N: Int): TTok; virtual;
      end;
    function TG.Hi(): Int; begin Result := 42 end;
    function F(N: Int): TTok;
    begin
      Result.Kind := N; Result.Value := 'f-' + IntToStr(N); Result.D := N + 0.5;
      Result.O := TObj.Create(); Result.O.V := N * 10;
      SetLength(Result.A, 3); Result.A[1] := N;
      Result.G := TG.Create()
    end;
    function TBase.Next(N: Int): TTok;
    begin
      Result := F(N)
    end;
    procedure Show(B: TBase);
    var S: string; K, I: Int; X: Float64; O: TObj; G: IGreet;
    begin
      WriteLn(F(1).Value);
      S := F(2).Value; WriteLn(S);
      K := F(3).Kind; WriteLn(K);
      X := F(4).D; WriteLn(X:0:1);
      WriteLn(F(5).Value + '!' + F(6).Value);
      O := F(7).O; WriteLn(O.V);
      WriteLn(F(8).O.V);
      WriteLn(B.Next(10).Value, ' ', B.Next(11).Kind);
      for I := 0 to 2 do
        if (I > 0) and (F(I).Value = 'f-2') then WriteLn('hit ', I);
      if Length(F(14).Value) > 2 then WriteLn('len')
    end;
    var B: TBase;
    begin
      B := TBase.Create();
      Show(B);
      B.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'f-1' + LE + 'f-2' + LE + '3' + LE + '4.5' + LE + 'f-5!f-6' + LE +
    '70' + LE + '80' + LE + 'f-10 11' + LE + 'hit 2' + LE + 'len' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_RecordPropFieldRead_NoLeak;
const
  Src = '''
    program P;
    type
      TT = record K: Int; V: string; end;
      TOb = class
        function GetT(): TT;
        function GetI(I: Int): TT;
        property T: TT read GetT;
        property Items[I: Int]: TT read GetI; default;
      end;
    function TOb.GetT(): TT;
    begin
      Result.K := 3; Result.V := 'p' + IntToStr(Result.K)
    end;
    function TOb.GetI(I: Int): TT;
    begin
      Result.K := I; Result.V := 'i' + IntToStr(I)
    end;
    var O: TOb; S: string;
    begin
      O := TOb.Create();
      WriteLn(O.T.V);
      S := O.T.V; WriteLn(S);
      WriteLn(O.T.K);
      WriteLn(O[4].V, ' ', O[5].K);
      O.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'p3' + LE + 'p3' + LE + '3' + LE + 'i4 5' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_DeferredRelease_ShortCircuitSkip;
const
  Src = '''
    program P;
    type
      TB = class V: Int; end;
      TA = class
        B: TB;
        constructor Create();
        destructor Destroy(); override;
      end;
    var Frees: Int;
    constructor TA.Create();
    begin
      B := TB.Create();
      B.V := 7
    end;
    destructor TA.Destroy();
    begin
      Frees := Frees + 1;
      inherited Destroy()
    end;
    function MakeA(): TA;
    begin
      Result := TA.Create()
    end;
    procedure Spoil();
    var A, B, C, D, E, F, G, H: Int64;
    begin
      A := -1; B := -1; C := -1; D := -1; E := -1; F := -1; G := -1; H := -1;
      if A + B + C + D + E + F + G + H = 0 then WriteLn('x')
    end;
    procedure Run(First: Boolean);
    var I, Hits: Int;
    begin
      Hits := 0;
      for I := 0 to 5 do
        if ((First and (I > 2)) or (not First and (I < 3))) and
           (MakeA().B.V = 7) then
          Hits := Hits + 1;
      WriteLn(Hits, ' ', Frees)
    end;
    begin
      Spoil();
      Run(True);
      Frees := 0;
      Spoil();
      Run(False)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '3 3' + LE + '3 3' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_DiscardedSretCalls_NoLeak;
const
  Src = '''
    program P;
    type
      TThing = class
      public
        V: Int;
      end;
      TR = record
        Arr: array[0..1] of TThing;
      end;
      IGreet = interface
        function Hi(): Int;
      end;
      TG = class(TObject, IGreet)
      public
        function Hi(): Int;
      end;
    function TG.Hi(): Int;
    begin
      Result := 1;
    end;
    function Make(): TR;
    begin
      Result.Arr[0] := TThing.Create();
      Result.Arr[1] := TThing.Create()
    end;
    function MakeI(): IGreet;
    begin
      Result := TG.Create();
    end;
    begin
      Make();
      MakeI();
      WriteLn('ok')
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('runs to completion', 'ok' + LE, Output);
  { the discarded results' objects must be released, not leaked }
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_ByValDynArrayParam_SurvivesCallerDrop;
const
  Src = '''
    program P;
    type
      TA = array of Int;
    var
      X: TA;
    procedure Drop();
    begin
      SetLength(X, 0)
    end;
    function Take(A: TA): Int;
    begin
      { Drop the caller's only other reference: without the callee's
        entry retain, A now dangles. }
      Drop();
      Result := A[1]
    end;
    begin
      SetLength(X, 3);
      X[1] := 42;
      WriteLn(Take(X))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('param buffer survives caller drop', '42' + LE, Output);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_PropSetterTransientValue_StoredCopySurvives;
const
  Src = '''
    program P;
    type
      TBox = class
      private
        FCur: string;
        FItems: array[0..3] of string;
        procedure SetCur(AValue: string);
        procedure SetItem(I: Int; AValue: string);
      public
        property Cur: string read FCur write SetCur;
        property Items[I: Int]: string write SetItem; default;
        function Item(I: Int): string;
      end;
    procedure TBox.SetCur(AValue: string);
    begin
      FCur := AValue
    end;
    procedure TBox.SetItem(I: Int; AValue: string);
    begin
      FItems[I] := AValue
    end;
    function TBox.Item(I: Int): string;
    begin
      Result := FItems[I]
    end;
    function MakeS(): string;
    begin
      Result := 'a' + 'b' + IntToStr(7)
    end;
    var
      B: TBox;
      X, Y: string;
    begin
      B := TBox.Create();
      X := 'he';
      Y := 'llo';
      B.Cur := X + Y;          { rc=0 concat transient }
      B.Items[1] := MakeS();   { rc=1 owned transient, indexed setter }
      B[2] := Y + X;           { rc=0 concat, DEFAULT property (SSA arm) }
      WriteLn(B.Cur);
      WriteLn(B.Item(1));
      WriteLn(B.Item(2))
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('stored copies survive the caller-side disposal',
    'hello' + LE + 'ab7' + LE + 'llohe' + LE, Output);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_PropSetterTransient_NonStoringSetter_NoDoubleFree;
const
  Src = '''
    program P;
    type
      TSink = class
      private
        FLen: Int;
        procedure SetText(AValue: string);
      public
        property Text: string write SetText;
        function Len(): Int;
      end;
    procedure TSink.SetText(AValue: string);
    begin
      { does NOT store AValue — only derives from it }
      FLen := Length(AValue)
    end;
    function TSink.Len(): Int;
    begin
      Result := FLen
    end;
    var
      S: TSink;
      A, B: string;
    begin
      S := TSink.Create();
      A := 'ab';
      B := 'cde';
      S.Text := A + B;           { rc=0 concat into a non-storing setter }
      WriteLn(S.Len());
      S.Text := Copy(A + B, 0, 4);
      WriteLn(S.Len())
    end.
    ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue(CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0 (no double-free abort)', 0, RCode);
  AssertEquals('derived lengths', '5' + LE + '4' + LE, Output);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EArcTests.TestRun_ClassFieldReadOnTransient_NoLeak_Debug;
const
  Src = '''
    program P;
    type
      TInner = class
      public
        N: Int;
      end;
      TThing = class
      public
        Obj: TInner;
      end;
    function MakeThing: TThing;
    begin
      Result := TThing.Create();
      Result.Obj := TInner.Create();
      Result.Obj.N := 7
    end;
    var X: TInner;
    begin
      X := MakeThing().Obj;
      WriteLn(X.N)
    end.
    ''';
begin
  { The transient TThing's release is deferred to the assignment's end,
    balancing its +1 — the leak tracker must report nothing on either
    backend.  Native is the arm regression path: the pre-fix AddRef-pin left
    the transient graph unreleased here. }
  AssertLeakFreeOnAll(Src, '7');
end;

procedure TE2EArcTests.TestRun_ForIn_NonOwningLoopVariable;
const
  Src = '''
    program ForInNonOwning;
    uses Generics.Collections;
    type
      INamed = interface
        function Id(): Int;
      end;
      TT = class(TObject, INamed)
        N: Int;
        constructor Create(AN: Int);
        destructor Destroy; override;
        function Id(): Int;
      end;
      TWalk<T> = class
        function Sum(L: TList<TT>): Int;
      end;
    var
      Dtors: Int;
      [Weak] GW: TT;
    constructor TT.Create(AN: Int);
    begin N := AN end;
    destructor TT.Destroy;
    begin Dtors := Dtors + 1; inherited Destroy() end;
    function TT.Id(): Int;
    begin Result := N end;
    function TWalk<T>.Sum(L: TList<TT>): Int;
    var [Weak] W: TT;
    begin
      Result := 0;
      for W in L do
        Result := Result + W.N
    end;
    procedure OpenArr(const A: array of TT);
    var
      [Weak] W: TT;
      [Unretained] U: TT;
      S: Int;
    begin
      S := 0;
      for W in A do S := S + W.N;
      for U in A do S := S + U.N;
      WriteLn('open ', S)
    end;
    function Find(L: TList<TT>; AN: Int): TT;
    var [Weak] W: TT;
    begin
      Result := nil;
      for W in L do
        if W.N = AN then
          Exit(W)
    end;
    procedure Nested(L: TList<TT>);
    var
      [Weak] W: TT;
      S: Int;
      procedure Go();
      begin
        for W in L do S := S + W.N
      end;
    begin
      S := 0;
      Go();
      WriteLn('nested ', S, ' ', W = L[1])
    end;
    procedure Run();
    var
      D: array of TT;
      F: array[0..1] of TT;
      ID: array of INamed;
      L: TList<TT>;
      [Weak] W: TT;
      [Weak] V: TT;
      [Unretained] U: TT;
      [Weak] WI: INamed;
      [Unretained] UI: INamed;
      G: TWalk<Int>;
      S: Int;
    begin
      SetLength(D, 2);
      SetLength(ID, 2);
      L := TList<TT>.Create();
      D[0] := TT.Create(1);
      D[1] := TT.Create(2);
      F[0] := D[0];
      F[1] := D[1];
      ID[0] := D[0];
      ID[1] := D[1];
      L.Add(D[0]);
      L.Add(D[1]);
      S := 0;
      for W in D do S := S + W.N;
      for W in F do S := S + W.N;
      for W in L do S := S + W.N;
      for U in D do S := S + U.N;
      for U in F do S := S + U.N;
      for U in L do S := S + U.N;
      for WI in ID do S := S + WI.Id();
      for UI in ID do S := S + UI.Id();
      for W in L do
        for V in D do
          if V = W then
            Continue
          else
            S := S + V.N;
      for W in L do
        if W.N = 1 then
          Break;
      WriteLn('sum ', S, ' ', W.N);
      OpenArr(D);
      WriteLn('find ', Find(L, 2).N);
      Nested(L);
      G := TWalk<Int>.Create();
      WriteLn('generic ', G.Sum(L));
      for W in L do
        WriteLn('last ', W.N);
      ID := nil;
      D := nil;
      F[0] := nil;
      F[1] := nil;
      WriteLn('alive ', Dtors);
      WI := nil;
      L := nil;
      WriteLn('dead ', Dtors, ' ', W = nil)
    end;
    var
      GL: TList<TT>;
    begin
      Run();
      GL := TList<TT>.Create();
      GL.Add(TT.Create(5));
      for GW in GL do
        WriteLn('global ', GW.N);
      GL := nil;
      WriteLn('end ', Dtors, ' ', GW = nil)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'sum 27 1' + LE +
    'open 6' + LE +
    'find 2' + LE +
    'nested 3 True' + LE +
    'generic 3' + LE +
    'last 1' + LE +
    'last 2' + LE +
    'alive 0' + LE +
    'dead 2 True' + LE +
    'global 5' + LE +
    'end 3 True' + LE, 0);
end;

procedure TE2EArcTests.TestRun_FreeThroughNonOwningProperty_ClearsOnly;
const
  Src = '''
    program FreeProp;
    type
      TT = class
        N: Int;
        destructor Destroy; override;
      end;
      THolder = class
      strict private
        [Weak] FW: TT;
        [Unretained] FU: TT;
        procedure SetVia(V: TT);
      public
        procedure Put(V: TT);
        procedure DropOwn();
        property W: TT read FW write FW;
        property U: TT read FU write FU;
        property RO: TT read FW;
        property Via: TT read FW write SetVia;
      end;
      TSub = class(THolder)
        procedure DropInherited();
      end;
    var
      Dtors: Int;
    destructor TT.Destroy;
    begin Dtors := Dtors + 1; inherited Destroy() end;
    procedure THolder.SetVia(V: TT);
    begin WriteLn('setter'); FW := V end;
    procedure THolder.Put(V: TT);
    begin FW := V; FU := V end;
    procedure THolder.DropOwn();
    var FW: TT;
    begin
      FW := Self.FW;
      W.Free();
      U.Free();
      WriteLn('own ', W = nil, ' ', U = nil, ' ', FW <> nil);
    end;
    procedure TSub.DropInherited();
    begin
      RO.Free();
      U.Free();
      WriteLn('inherited ', W = nil, ' ', U = nil)
    end;
    procedure Run();
    var S: TT; H: TSub;
    begin
      S := TT.Create();
      S.N := 7;
      H := TSub.Create();
      H.Put(S);
      H.DropOwn();
      H.Put(S);
      H.DropInherited();
      H.Put(S);
      H.RO.Free();
      WriteLn('read-only ', H.RO = nil);
      H.Put(S);
      H.Via.Free();
      WriteLn('via ', H.Via = nil);
      H.Put(S);
      H.W.Free();
      H.U.Free();
      WriteLn('other ', H.W = nil, ' ', H.U = nil);
      WriteLn('alive ', Dtors, ' ', S.N)
    end;
    begin
      Run();
      WriteLn('done ', Dtors)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'own True True True' + LE +
    'inherited True True' + LE +
    'read-only True' + LE +
    'via True' + LE +
    'other True True' + LE +
    'alive 0 7' + LE +
    'done 1' + LE, 0);
end;

procedure TE2EArcTests.TestRun_FreeThroughCasts_ClearsTheSlot;
const
  Src = '''
    program FreeCasts;
    type
      TT = class
        N: Int;
        destructor Destroy; override;
      end;
      THolder = class
        [Weak] FW: TT;
        [Unretained] FU: TT;
        FS: TT;
        static var [Weak] SW: TT;
        property W: TT read FW;
        property U: TT read FU;
      end;
    var
      Dtors: Int;
    destructor TT.Destroy;
    begin Dtors := Dtors + 1; inherited Destroy() end;
    procedure Run();
    var
      S, O: TT;
      H: THolder;
      [Weak] W: TT;
      [Unretained] U: TT;
    begin
      S := TT.Create();
      S.N := 7;
      H := THolder.Create();
      W := S;
      U := S;
      TObject(TObject(W)).Free();
      (TObject(U) as TT).Free();
      WriteLn('vars ', W = nil, ' ', U = nil);
      H.FW := S;
      H.FU := S;
      (H.FW as TObject).Free();
      TObject(H.FU as TObject).Free();
      WriteLn('fields ', H.FW = nil, ' ', H.FU = nil);
      H.FW := S;
      H.FU := S;
      TObject(H.W).Free();
      (H.U as TObject).Free();
      WriteLn('props ', H.W = nil, ' ', H.U = nil);
      THolder.SW := S;
      (THolder.SW as TObject).Free();
      WriteLn('static ', THolder.SW = nil);
      WriteLn('alive ', Dtors, ' ', S.N);
      O := TT.Create();
      TObject(TObject(O)).Free();
      WriteLn('owned ', O = nil, ' ', Dtors);
      H.FS := TT.Create();
      TObject(H.FS as TObject).Free();
      WriteLn('owned field ', H.FS = nil, ' ', Dtors)
    end;
    begin
      Run();
      WriteLn('done ', Dtors)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'vars True True' + LE +
    'fields True True' + LE +
    'props True True' + LE +
    'static True' + LE +
    'alive 0 7' + LE +
    'owned True 1' + LE +
    'owned field True 2' + LE +
    'done 3' + LE, 0);
end;

procedure TE2EArcTests.TestRun_FreeOnBareProperty_ClearsItsField;
const
  Src = '''
    program FreeBareProp;
    type
      TT = class
        destructor Destroy; override;
      end;
      TBase = class
      strict private
        FS: TT;
        static var [Weak] SW: TT;
        static var SS: TT;
      public
        property S: TT read FS write FS;
        static property W: TT read SW;
        static property G: TT read SS write SS;
        static procedure Put(V: TT);
        static procedure DropStatic();
        procedure Drop();
      end;
      TSub = class(TBase)
        procedure DropInherited();
      end;
    var
      Dtors: Int;
    destructor TT.Destroy;
    begin Dtors := Dtors + 1; inherited Destroy() end;
    static procedure TBase.Put(V: TT);
    begin SW := V end;
    static procedure TBase.DropStatic();
    begin
      W.Free();
      G.Free();
      WriteLn('static ', W = nil, ' ', G = nil, ' ', Dtors)
    end;
    procedure TBase.Drop();
    begin
      S.Free();
      W.Free();
      WriteLn('own ', S = nil, ' ', W = nil, ' ', Dtors)
    end;
    procedure TSub.DropInherited();
    begin
      TObject(S).Free();
      W.Free();
      WriteLn('inherited ', S = nil, ' ', W = nil, ' ', Dtors)
    end;
    procedure Run();
    var O: TT; H: TSub;
    begin
      O := TT.Create();
      H := TSub.Create();
      TBase.Put(O);
      H.S := TT.Create();
      H.Drop();
      TBase.Put(O);
      H.S := TT.Create();
      H.DropInherited();
      TBase.Put(O);
      TBase.G := TT.Create();
      TBase.DropStatic()
    end;
    begin
      Run();
      WriteLn('done ', Dtors)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'own True True 1' + LE +
    'inherited True True 2' + LE +
    'static True True 3' + LE +
    'done 4' + LE, 0);
end;

procedure TE2EArcTests.TestRun_MethodPointer_FieldHidesGlobal;
const
  Src = '''
    program AddrHidden;
    type
      TT = class
        N: Int;
        constructor Create(AN: Int);
        procedure Show();
      end;
      TProc = procedure of object;
      TC = class
        W: TT;
        S: TT;
        [Weak] F: TT;
        procedure Run();
      end;
    var
      [Weak] W: TT;
      S: TT;
      F: TT;
    constructor TT.Create(AN: Int);
    begin N := AN end;
    procedure TT.Show();
    begin WriteLn(N) end;
    procedure TC.Run();
    var M: TProc;
    begin
      M := @W.Show;
      M();
      M := @S.Show;
      M();
      M := @F.Show;
      M()
    end;
    procedure Go();
    var G, O: TT; C: TC; M: TProc;
    begin
      G := TT.Create(1);
      O := TT.Create(2);
      W := G;
      S := G;
      F := G;
      C := TC.Create();
      C.W := O;
      C.S := O;
      C.F := O;
      C.Run();
      M := @W.Show;
      M()
    end;
    begin
      Go()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '2' + LE + '2' + LE + '2' + LE + '1' + LE, 0);
end;

procedure TE2EArcTests.TestRun_PropertyWrite_PastLocalNamedLikeItsField;
const
  Src = '''
    program PropPastLocal;
    type
      TC = class
        FN: Int;
        FS: string;
        property N: Int read FN write FN;
        property S: string read FS write FS;
        procedure Run();
      end;
    procedure TC.Run();
    var FN: Int; FS: string;
    begin
      FN := 1;
      FS := 'local';
      N := 2;
      S := 'field';
      WriteLn(FN, ' ', FS, ' ', Self.FN, ' ', Self.FS)
    end;
    begin
      TC.Create().Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '1 local 2 field' + LE, 0);
end;

procedure TE2EArcTests.TestRun_WeakRefs_InBulk_ScaleLinearly;
const
  Src = '''
    program WeakBulk;
    uses SysUtils, Generics.Collections, async.fibers;
    type
      TNode = class
      public
        [Weak] Parent: TNode;
      end;
      TPlainNode = class
      public
        [Unretained] Parent: TPlainNode;
      end;

    { N children naming one parent, released before it (each slot
      unregistered); then N chained, each the target of the next.  The time
      taken, in nanoseconds. }
    function WeakCost(N: Int): Int64;
    var
      Root, X, Prev: TNode;
      L: TList<TNode>;
      I: Int;
      T0: Int64;
    begin
      T0 := MonotonicNowNs();
      Root := TNode.Create();
      L := TList<TNode>.Create();
      for I := 1 to N do
      begin
        X := TNode.Create();
        X.Parent := Root;
        L.Add(X);
      end;
      X := nil;
      L := nil;
      Root := nil;
      L := TList<TNode>.Create();
      Prev := nil;
      for I := 1 to N do
      begin
        X := TNode.Create();
        X.Parent := Prev;
        L.Add(X);
        Prev := X;
      end;
      X := nil;
      Prev := nil;
      L := nil;
      Result := MonotonicNowNs() - T0;
    end;

    { The same work through an unregistered back-reference: the baseline. }
    function PlainCost(N: Int): Int64;
    var
      Root, X, Prev: TPlainNode;
      L: TList<TPlainNode>;
      I: Int;
      T0: Int64;
    begin
      T0 := MonotonicNowNs();
      Root := TPlainNode.Create();
      L := TList<TPlainNode>.Create();
      for I := 1 to N do
      begin
        X := TPlainNode.Create();
        X.Parent := Root;
        L.Add(X);
      end;
      X := nil;
      L := nil;
      Root := nil;
      L := TList<TPlainNode>.Create();
      Prev := nil;
      for I := 1 to N do
      begin
        X := TPlainNode.Create();
        X.Parent := Prev;
        L.Add(X);
        Prev := X;
      end;
      X := nil;
      Prev := nil;
      L := nil;
      Result := MonotonicNowNs() - T0;
    end;

    { The parent released first: every child's slot reads nil. }
    function Nilled(N: Int): Int;
    var
      Root, X: TNode;
      L: TList<TNode>;
      I: Int;
    begin
      Root := TNode.Create();
      L := TList<TNode>.Create();
      for I := 1 to N do
      begin
        X := TNode.Create();
        X.Parent := Root;
        L.Add(X);
      end;
      X := nil;
      Root := nil;
      Result := 0;
      for I := 0 to N - 1 do
        if L[I].Parent = nil then
          Result := Result + 1;
    end;

    const
      N = 40000;
    var
      Weak, Plain, T: Int64;
      I: Int;
    begin
      WriteLn('nilled ', Nilled(1000));
      WeakCost(2000);
      PlainCost(2000);
      Weak := High(Int64);
      Plain := High(Int64);
      for I := 1 to 3 do
      begin
        T := WeakCost(N);
        if T < Weak then
          Weak := T;
        T := PlainCost(N);
        if T < Plain then
          Plain := T;
      end;
      if Weak < 30 * Plain then
        WriteLn('linear')
      else
        WriteLn('superlinear: weak refs cost ', Weak div (Plain + 1), 'x the plain run');
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  { The weak run is compared with an [Unretained] run at the SAME N, not
    with itself at a smaller N.  Timing one size against another measured
    the cache hierarchy as much as the algorithm: on a CI macOS runner the
    larger run fell out of cache and read 28x for 8x the references while
    being linear.  At one N every constant factor hits both runs alike.  The
    fixed tables cost ~3x the baseline at any N; the old quadratic ones
    cost ~260x at N = 40000, so the 30x bound sits far from both. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTL(Src, Output, RCode));
  AssertEquals('exit code', 0, RCode);
  AssertEquals('stdout', 'nilled 1000' + LE + 'linear' + LE, Output)
end;

procedure TE2EArcTests.TestRun_WeakAndUnretained_NonOwning;
const
  {
    [Weak] and [Unretained] are non-owning, and the destructor order shows it:
    dropping the only strong reference frees the target at once and nils a weak
    variable; a weak local deregisters at scope exit, so freeing its target later
    writes into no dead frame; an unretained field store takes no reference and
    holder cleanup releases none (inherited ones included), while an owned
    right-hand side stored into one is still released -- for a [Weak] field
    that frees it at once and nils the field (implicit Self and explicit
    receiver alike). }
  Src = '''
    program WeakRefs;
    type
      TTarget = class
        N: Int;
        constructor Create(AN: Int);
        destructor Destroy; override;
      end;
      THolder = class
        [Unretained] FRef: TTarget;
        procedure SetRef(AT: TTarget);
      end;
      TPool = class
        [Unretained] FCached: TTarget;
        function MakeTarget: TTarget;
        procedure CacheIt;
      end;
      TBase = class
        [Unretained] FRef: TTarget;
      end;
      TChild = class(TBase)
        FOwned: TTarget;
      end;
      TWatcher = class
        [Weak] FW: TTarget;
        procedure Grab;
      end;
    constructor TTarget.Create(AN: Int);
    begin N := AN end;
    destructor TTarget.Destroy;
    begin WriteLn('free ', N); inherited Destroy() end;
    procedure THolder.SetRef(AT: TTarget);
    begin FRef := AT end;
    function TPool.MakeTarget: TTarget;
    begin Result := TTarget.Create(3) end;
    procedure TPool.CacheIt;
    begin FCached := MakeTarget() end;
    function MakeT(AN: Int): TTarget;
    begin Result := TTarget.Create(AN) end;
    procedure TWatcher.Grab;
    begin FW := MakeT(6) end;
    procedure Peek(T: TTarget);
    var [Weak] W: TTarget;
    begin
      W := T;
      WriteLn('peek ', W.N)
    end;
    var
      Owner, T, X: TTarget;
      [Weak] Watch: TTarget;
      H: THolder;
      P: TPool;
      C: TChild;
      W: TWatcher;
    begin
      Owner := TTarget.Create(1);
      Watch := Owner;
      Owner := nil;
      WriteLn('watch nil ', Watch = nil);
      H := THolder.Create();
      T := TTarget.Create(2);
      H.SetRef(T);
      T := nil;
      WriteLn('after T nil');
      H := nil;
      P := TPool.Create();
      P.CacheIt();
      WriteLn('after CacheIt');
      P := nil;
      X := TTarget.Create(4);
      Peek(X);
      C := TChild.Create();
      C.FRef := X;
      C.FOwned := TTarget.Create(5);
      C := nil;
      WriteLn('X alive ', X.N);
      X := nil;
      W := TWatcher.Create();
      W.Grab();
      WriteLn('weak field nil ', W.FW = nil);
      W.FW := MakeT(7);
      WriteLn('weak field nil ', W.FW = nil);
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'free 1' + LE +
    'watch nil True' + LE +
    'free 2' + LE +
    'after T nil' + LE +
    'free 3' + LE +
    'after CacheIt' + LE +
    'peek 4' + LE +
    'free 5' + LE +
    'X alive 4' + LE +
    'free 4' + LE +
    'free 6' + LE +
    'weak field nil True' + LE +
    'free 7' + LE +
    'weak field nil True' + LE +
    'done' + LE, 0);
end;

procedure TE2EArcTests.TestRun_NonOwningGlobals_NotReleasedAtExit;
const
  Src = '''
    program NonOwningExit;
    type
      TT = class
        N: Int;
        constructor Create(AN: Int);
        destructor Destroy; override;
      end;
    var
      [Unretained] GU: TT;
      [Weak] GW: TT;
      O: TT;
    constructor TT.Create(AN: Int);
    begin N := AN end;
    destructor TT.Destroy;
    begin WriteLn('free ', N); inherited Destroy() end;
    begin
      O := TT.Create(1);
      GU := O;
      GW := O;
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'done' + LE + 'free 1' + LE, 0);
end;

procedure TE2EArcTests.TestRun_FreeOnNonOwningReference_ClearsOnly;
const
  Src = '''
    program FreeNonOwning;
    type
      TT = class
        N: Int;
        destructor Destroy; override;
      end;
      THolder = class
        [Weak] FW: TT;
        [Unretained] FU: TT;
        static var [Weak] SW: TT;
        static var [Unretained] SU: TT;
        procedure DropOwn();
      end;
    var
      Dtors: Int;
      [Weak] GW: TT;
      [Unretained] GU: TT;
    destructor TT.Destroy;
    begin Dtors := Dtors + 1; inherited Destroy() end;
    procedure THolder.DropOwn();
    begin
      FW.Free();
      FU.Free();
      SW.Free();
      SU.Free();
      WriteLn('own ', FW = nil, ' ', FU = nil, ' ', SW = nil, ' ', SU = nil)
    end;
    procedure Run();
    var
      S: TT;
      H: THolder;
      [Weak] W: TT;
      [Unretained] U: TT;
    begin
      S := TT.Create();
      S.N := 7;
      W := S;
      U := S;
      GW := S;
      GU := S;
      W.Free();
      U.Free();
      GW.Free();
      GU.Free();
      WriteLn('vars ', W = nil, ' ', U = nil, ' ', GW = nil, ' ', GU = nil);
      H := THolder.Create();
      H.FW := S;
      H.FU := S;
      THolder.SW := S;
      THolder.SU := S;
      H.DropOwn();
      H.FW := S;
      H.FU := S;
      THolder.SW := S;
      THolder.SU := S;
      H.FW.Free();
      H.FU.Free();
      THolder.SW.Free();
      THolder.SU.Free();
      WriteLn('other ', H.FW = nil, ' ', H.FU = nil, ' ', THolder.SW = nil, ' ',
        THolder.SU = nil);
      WriteLn('alive ', Dtors, ' ', S.N);
      S := nil;
      WriteLn('released ', Dtors)
    end;
    begin
      Run();
      WriteLn('done ', Dtors)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'vars True True True True' + LE +
    'own True True True True' + LE +
    'other True True True True' + LE +
    'alive 0 7' + LE +
    'released 1' + LE +
    'done 1' + LE, 0);
end;

procedure TE2EArcTests.TestRun_Arc_StringsParamsPointers;
const
  {
    ARC for strings, dynamic arrays and interfaces, leak-checked and compared
    line for line with x86-64: copy-on-assign strings and concatenation;
    by-value, const and var string / dyn-array / interface parameters with
    variable, concatenation and call-result arguments; an interface var
    parameter reassigned in the callee; property and default-property setters
    fed a concatenation or a call result; an owned string stored into a
    class's static-array field; interface and dyn-array values written and
    read through typed pointers; and a class reference recovered from a
    Pointer cast (it must take its own reference). }
  Src = '''
    program ArcA;
    type
      TArr = array of Int;
      IFoo = interface
        function Val: Int;
      end;
      TFoo = class(TObject, IFoo)
        Tag: Int;
        function Val: Int;
        destructor Destroy; override;
      end;
      TBox = class
      private
        FCur: string;
        FItems: array[0..3] of string;
        procedure SetCur(AValue: string);
        procedure SetItem(I: Int; AValue: string);
        function GetItem(I: Int): string;
      public
        Names: array[0..1] of string;
        property Cur: string read FCur write SetCur;
        property Items[I: Int]: string read GetItem write SetItem; default;
      end;
    function TFoo.Val: Int; begin Result := Tag end;
    destructor TFoo.Destroy;
    begin
      WriteLn('foo ', Tag, ' gone');
      inherited Destroy()
    end;
    procedure TBox.SetCur(AValue: string); begin FCur := AValue end;
    procedure TBox.SetItem(I: Int; AValue: string); begin FItems[I] := AValue end;
    function TBox.GetItem(I: Int): string; begin Result := FItems[I] end;
    function MakeS(): string; begin Result := 'm' + 'k' end;
    function MakeArr(): TArr; begin SetLength(Result, 2); Result[1] := 5 end;
    function MakeFoo(T: Int): IFoo;
    var F: TFoo;
    begin
      F := TFoo.Create();
      F.Tag := T;
      Result := F
    end;
    procedure ByVal(S: string); begin S := S + '!'; WriteLn(S) end;
    procedure ByConst(const S: string); begin WriteLn(S) end;
    procedure ByVar(var S: string); begin S := 'v-' + 'set' end;
    procedure DynVal(A: TArr); begin WriteLn(Length(A), ' ', A[1]) end;
    procedure DynConst(const A: TArr); begin WriteLn(A[1]) end;
    procedure IntfVal(I: IFoo); begin WriteLn('val ', I.Val()) end;
    procedure IntfConst(const I: IFoo); begin WriteLn('const ', I.Val()) end;
    procedure IntfVar(var I: IFoo); begin I := MakeFoo(9) end;
    procedure Run;
    var
      S, T, U: string; A, B: TArr; I, J: IFoo; Bx: TBox; PI: ^IFoo; PA: ^TArr;
      P: Pointer; F, G: TFoo; E: TArr;
    begin
      S := 'he' + 'llo';
      T := S;
      S := 'wor' + 'ld';
      WriteLn(T, ' ', S, ' ', T + S);
      ByVal(S);
      ByConst(S + '?');
      ByConst(MakeS());
      ByVar(U);
      WriteLn(S, ' ', U);
      A := MakeArr();
      B := A;
      DynVal(B);
      DynConst(MakeArr());
      I := MakeFoo(1);
      IntfVal(I);
      IntfConst(I);
      IntfConst(MakeFoo(2));
      IntfVar(I);
      WriteLn('now ', I.Val());
      Bx := TBox.Create();
      Bx.Cur := S + T;
      Bx[1] := S + '#';
      Bx.Cur := MakeS();
      Bx.Names[0] := MakeS();
      WriteLn(Bx.Cur, ' ', Bx[1], ' ', Bx.Names[0]);
      PI := GetMem(16);
      ZeroMem(PI, 16);
      PI^ := I;
      J := PI^;
      WriteLn('ptr ', J.Val());
      PI^ := nil;
      FreeMem(PI);
      PA := GetMem(8);
      ZeroMem(PA, 8);
      PA^ := A;
      WriteLn(Length(PA^));
      PA^ := E;
      FreeMem(PA);
      G := TFoo.Create();
      G.Tag := 7;
      P := Pointer(G);
      F := TFoo(P);
      G := nil;
      WriteLn('cast ', F.Tag);
      F := nil;
      I := nil;
      J := nil;
      Bx.Free();
      WriteLn('end run')
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'hello world helloworld' + LE +
    'world!' + LE +
    'world?' + LE +
    'mk' + LE +
    'world v-set' + LE +
    '2 5' + LE +
    '5' + LE +
    'val 1' + LE +
    'const 1' + LE +
    'const 2' + LE +
    'foo 2 gone' + LE +
    'foo 1 gone' + LE +
    'now 9' + LE +
    'mk world# mk' + LE +
    'ptr 9' + LE +
    '2' + LE +
    'cast 7' + LE +
    'foo 7 gone' + LE +
    'foo 9 gone' + LE +
    'end run' + LE +
    'done' + LE, 0);
  AssertLeakFreeOnAll(Src, 'end run');
end;

procedure TE2EArcTests.TestRun_Arc_ClassRecordOwnership;
const
  {
    ARC for class and record ownership, with destructors that print so the
    release timing shows, leak-checked: reassigning a class variable (first
    assignment, second, after a branch), a class without a destructor, a
    generic class's destructor, Free on a static-array element (the slot is
    nilled), static arrays of objects / strings / records released at scope
    exit, a record copy with a static-array-of-string field (deep), a
    discarded record call and a discarded interface call releasing their
    results at once, closures held in a record and in a class, and a method
    pointer that does not keep its object alive.  The two discarded calls
    leaked on arm64. }
  Src = '''
    program ArcB;
    type
      TNode = class
        Name: string;
        constructor Create(const N: string);
        destructor Destroy; override;
        procedure Hello;
      end;
      TPlain = class
        X: Int;
      end;
      TG<T> = class
        V: T;
        destructor Destroy; override;
      end;
      TRec = record
        S: string;
        N: TNode;
      end;
      TStrRec = record
        S: string;
      end;
      TArrRec = record
        A: array[0..1] of string;
      end;
      TFn = reference to procedure;
      TCR = record
        F: TFn;
      end;
      TCC = class
        F: TFn;
      end;
      TMP = procedure of object;
      TMR = record
        M: TMP;
      end;
      IFoo = interface
        function Val: Int;
      end;
      TFoo = class(TObject, IFoo)
        function Val: Int;
        destructor Destroy; override;
      end;
    constructor TNode.Create(const N: string);
    begin
      Name := N
    end;
    destructor TNode.Destroy;
    begin
      WriteLn(Name, ' gone');
      inherited Destroy()
    end;
    procedure TNode.Hello;
    begin
      WriteLn('hello ', Name)
    end;
    destructor TG<T>.Destroy;
    begin
      WriteLn('generic gone');
      inherited Destroy()
    end;
    function TFoo.Val: Int;
    begin
      Result := 1
    end;
    destructor TFoo.Destroy;
    begin
      WriteLn('foo gone');
      inherited Destroy()
    end;
    function MakeRec: TRec;
    begin
      Result.S := 'r' + 's';
      Result.N := TNode.Create('rec')
    end;
    function MakeIntf: IFoo;
    begin
      Result := TFoo.Create()
    end;
    procedure Run;
    var
      A, B: TNode; P: TPlain; G: TG<Int>; SA: array[0..1] of TNode;
      SS: array[0..1] of string; SR: array[0..1] of TStrRec;
      AR1, AR2: TArrRec; CR: TCR; CC: TCC; MR: TMR; S: string; Flag: Boolean;
    begin
      A := TNode.Create('a');
      A := TNode.Create('b');
      WriteLn('after second');
      Flag := True;
      if Flag then B := TNode.Create('c') else B := nil;
      B := TNode.Create('d');
      WriteLn('after branch');
      P := TPlain.Create();
      P := nil;
      G := TG<Int>.Create();
      G := nil;
      SA[0] := TNode.Create('sa0');
      SA[0].Free();
      WriteLn(SA[0] = nil);
      SA[1] := TNode.Create('sa1');
      SS[0] := 'x' + 'y';
      SR[0].S := 'p' + 'q';
      AR1.A[0] := 'arr' + '0';
      AR2 := AR1;
      AR1.A[0] := 'changed';
      WriteLn(AR2.A[0], ' ', AR1.A[0], ' ', SS[0], ' ', SR[0].S);
      MakeRec();
      WriteLn('after discard');
      MakeIntf();
      WriteLn('after intf discard');
      S := 'cap';
      CR.F := procedure begin WriteLn(S) end;
      CR.F();
      CC := TCC.Create();
      CC.F := procedure begin WriteLn(S + '2') end;
      CC.F();
      CC := nil;
      MR.M := @B.Hello;
      MR.M();
      B := nil;
      WriteLn('after method pointer');
      A := nil;
      WriteLn('end run')
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'a gone' + LE +
    'after second' + LE +
    'c gone' + LE +
    'after branch' + LE +
    'generic gone' + LE +
    'sa0 gone' + LE +
    'True' + LE +
    'arr0 changed xy pq' + LE +
    'rec gone' + LE +
    'after discard' + LE +
    'foo gone' + LE +
    'after intf discard' + LE +
    'cap' + LE +
    'cap2' + LE +
    'hello d' + LE +
    'd gone' + LE +
    'after method pointer' + LE +
    'b gone' + LE +
    'end run' + LE +
    'sa1 gone' + LE +
    'done' + LE, 0);
  AssertLeakFreeOnAll(Src, 'end run');
end;

procedure TE2EArcTests.TestRun_UnretainedFieldThroughCast_TakesNoReference;
const
  Src = '''
    program UnretCast;
    uses Contnrs;
    type
      PInteger = ^Int;
      TT = class N: Int; end;
      TBase = class public [Unretained] F: TT; [Weak] W: TT; end;
      TSub = class(TBase) G: Int; end;
    function RC(O: TObject): Int;
    begin
      { the count just past the header, minus this by-value parameter's own }
      Result := PInteger(PChar(Pointer(O)) - 16)^ - 1
    end;
    var L: TObjectList; S: TSub; V, W: TT; P: TObject;
    begin
      L := TObjectList.Create(True);
      S := TSub.Create(); L.Add(S); P := S;
      V := TT.Create(); W := TT.Create();
      S.F := V;                     { a plain store: no reference }
      TSub(L.Items[0]).F := W;      { through a cast: must not release V }
      TSub(P).F := V;               { through a cast: must not release W }
      TSub(P).W := V;
      TSub(L.Items[0]).W := W;
      WriteLn(RC(V), ' ', RC(W));
      V.N := 7; W.N := 8;
      WriteLn(S.F.N, ' ', S.W.N)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '1 1' + #10 + '7 8' + #10, 0);
end;

procedure TE2EArcTests.TestRun_OwnedTransientBase_EveryFieldKind;
const
  Src = '''
    program Owned;
    type
      IGreet = interface function Hi: string; end;
      TG = class(IGreet) function Hi: string; end;
      TColour = (cRed, cGreen, cBlue);
      TArr = array[0..3] of Int;
      TPt = record X, Y: Int; S: string; A: TArr; end;
      TObj = class
      public
        F: Float64; Sg: Float32; I64: Int64; G: IGreet; C: set of TColour; P: TPt;
        N: Int; S: string; D: array of string; Arr: TArr;
      end;
    function TG.Hi: string; begin Result := 'hi' + IntToStr(1); end;
    function MkObj: TObj;
    begin
      Result := TObj.Create(); Result.F := 2.5; Result.Sg := 1.5; Result.I64 := 40000000000;
      Result.G := TG.Create(); Result.C := [cGreen, cBlue];
      Result.P.X := 7; Result.P.S := 'p' + IntToStr(5); Result.P.A[2] := 9;
      Result.N := 3; Result.S := 's' + IntToStr(2);
      SetLength(Result.D, 2); Result.D[0] := 'a' + IntToStr(1); Result.D[1] := 'b';
      Result.Arr[1] := 77;
    end;
    procedure ShowPt(const P: TPt); begin WriteLn(P.X, ' ', P.S); end;
    var D: Float64; P: TPt; S: string; Ds: array of string; X: Int; Pi: ^Int;
    begin
      S := MkObj().S; WriteLn(S, ' ', MkObj().S, ' ', MkObj().N);
      Ds := MkObj().D; WriteLn(Length(Ds), ' ', Ds[0], ' ', Length(MkObj().D), ' ', MkObj().D[0]);
      WriteLn(MkObj().F:0:2, ' ', MkObj().Sg:0:2, ' ', MkObj().I64);
      D := MkObj().F + MkObj().F; WriteLn(D:0:2);
      WriteLn(MkObj().G.Hi(), ' ', cBlue in MkObj().C);
      P := MkObj().P; WriteLn(P.X, ' ', P.S);
      ShowPt(MkObj().P);
      WriteLn(MkObj().P.S, ' ', MkObj().P.X, ' ', MkObj().P.A[2]);
      WriteLn(MkObj().Arr[1]);
      MkObj().Arr[2] := 5; MkObj().D[0] := 'x';
      Pi := @MkObj().Arr[1]; WriteLn(Pi <> nil);
      X := MkObj().Arr[1] + MkObj().Arr[1] + MkObj().Arr[1] + MkObj().Arr[1] + MkObj().Arr[1] +
           MkObj().P.A[2] + MkObj().P.A[2] + MkObj().P.A[2] + MkObj().P.A[2] + MkObj().P.A[2] +
           MkObj().N + MkObj().N;
      WriteLn(X);
      S := MkObj().S + MkObj().D[0] + MkObj().P.S + MkObj().S + MkObj().D[1] + MkObj().P.S +
           MkObj().S + MkObj().D[0] + MkObj().P.S + MkObj().G.Hi();
      WriteLn(S);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    's2 s2 3' + LineEnding +
    '2 a1 2 a1' + LineEnding +
    '2.50 1.50 40000000000' + LineEnding +
    '5.00' + LineEnding +
    'hi1 True' + LineEnding +
    '7 p5' + LineEnding +
    '7 p5' + LineEnding +
    'p5 7 9' + LineEnding +
    '77' + LineEnding +
    'True' + LineEnding +
    '436' + LineEnding +
    's2a1p5s2bp5s2a1p5hi1' + LineEnding, 0);
end;

procedure TE2EArcTests.TestRun_ForIn_OwnedTransientArrayFields;
const
  Src = '''
    program ForInOwn;
    type
      TArr = array[0..3] of Int;
      TObj = class
      public
        Arr: TArr;
        D: array of string;
      end;
    var Calls: Int;
    function MkObj: TObj;
    begin
      Calls := Calls + 1;
      Result := TObj.Create(); Result.Arr[2] := 22;
      SetLength(Result.D, 2); Result.D[0] := 'x' + IntToStr(Calls); Result.D[1] := 'y';
    end;
    var X, Sum: Int; S, Acc: string;
    begin
      Sum := 0; for X in MkObj().Arr do Sum := Sum + X; WriteLn('Arr sum=', Sum, ' calls=', Calls);
      Calls := 0;
      Acc := ''; for S in MkObj().D do Acc := Acc + S; WriteLn('D ', Acc, ' calls=', Calls);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'Arr sum=22 calls=1' + LineEnding +
    'D x1y calls=1' + LineEnding, 0);
end;

procedure TE2EArcTests.TestRun_CtorSelfRetainRelease_NotFreedEarly;
const
  Src = '''
    program C1;
    type
      TC = reference to procedure;
      TFoo = class
        N: Int;
        constructor Create;
        destructor Destroy; override;
      end;
    procedure Touch(O: TFoo);
    var L: TFoo;
    begin
      L := O;
    end;
    constructor TFoo.Create;
    var P: TC;
    begin
      Touch(Self);
      P := procedure begin end;
      P := nil;
      N := 42;
    end;
    destructor TFoo.Destroy; begin WriteLn('destroyed ', N); inherited Destroy(); end;
    var F: TFoo;
    begin
      F := TFoo.Create();
      WriteLn('made ', F.N);
      F := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'made 42' + LineEnding + 'destroyed 42' + LineEnding +
    'end' + LineEnding, 0);
end;

procedure TE2EArcTests.TestRun_CtorTemporary_Released;
const
  Src = '''
    program C2;
    type
      TFoo = class
        N: Int;
        constructor Create(AN: Int);
        destructor Destroy; override;
      end;
    var Keep: TFoo;
    constructor TFoo.Create(AN: Int); begin N := AN; if AN = 2 then Keep := Self; end;
    destructor TFoo.Destroy; begin WriteLn('destroyed ', N); inherited Destroy(); end;
    begin
      Keep := TFoo.Create(2);
      WriteLn('after 2');
      WriteLn(TFoo.Create(3).N);
      WriteLn('after 3');
      Keep := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'after 2' + LineEnding + '3' + LineEnding +
    'destroyed 3' + LineEnding + 'after 3' + LineEnding + 'destroyed 2' +
    LineEnding + 'end' + LineEnding, 0);
end;

procedure TE2EArcTests.TestRun_ExceptionOwnership_EveryPath;
const
  Src = '''
    program C3;
    uses SysUtils;
    type
      EFoo = class(Exception)
        Tag: Int;
        destructor Destroy; override;
      end;
    destructor EFoo.Destroy; begin WriteLn('freed ', Tag); inherited Destroy(); end;
    function MkE(T: Int): EFoo; begin Result := EFoo.Create('m'); Result.Tag := T; end;
    procedure Inner;
    begin
      try
        raise MkE(3);
      except
        on X: EFoo do begin WriteLn('inner ', X.Tag); raise; end;
      end;
    end;
    var E: EFoo;
    begin
      E := EFoo.Create('b'); E.Tag := 1;
      try raise E; except on X: EFoo do WriteLn('caught ', X.Tag); end;
      WriteLn('still held ', E.Tag);
      E := nil;
      try raise MkE(2); except WriteLn('bare'); end;
      try Inner(); except on X: EFoo do WriteLn('outer ', X.Tag); end;
      try
        try raise MkE(4); finally WriteLn('finally'); end;
      except
        on X: EFoo do WriteLn('after finally ', X.Tag);
      end;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { A handler releases its exception when the handler is left, on every
    path (BUG-20260721-novar-handler-nonlocal-exit-leak) -- as Delphi frees
    it.  So E's object goes as soon as E := nil drops the last reference,
    and each caught exception goes at the end of its handler.  Before, a
    handler variable kept its exception until it was rebound or the routine
    ended ('freed 1' printed after 'inner 3', 'freed 4' after 'end'). }
  AssertRTLRunsOnAll(Src, 'caught 1' + LineEnding + 'still held 1' + LineEnding +
    'freed 1' + LineEnding + 'bare' + LineEnding + 'freed 2' + LineEnding +
    'inner 3' + LineEnding + 'outer 3' + LineEnding + 'freed 3' + LineEnding +
    'finally' + LineEnding + 'after finally 4' + LineEnding + 'freed 4' +
    LineEnding + 'end' + LineEnding, 0);
end;

procedure TE2EArcTests.TestRun_RecordVarField_OwnedStore_NoLeak;
const
  Src = '''
    program P;
    type
      TN = class
        Tag: Int;
        destructor Destroy; override;
      end;
      TRec = record O: TN; end;
    var G: TRec;
    destructor TN.Destroy; begin WriteLn('freed ', Tag); inherited Destroy(); end;
    function MkN(T: Int): TN; begin Result := TN.Create(); Result.Tag := T; end;
    procedure SetVar(var R: TRec; T: Int); begin R.O := MkN(T); end;
    begin
      G.O := MkN(1);
      G.O := MkN(2);
      SetVar(G, 3);
      G.O := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'freed 1' + LineEnding + 'freed 2' + LineEnding +
    'freed 3' + LineEnding + 'end' + LineEnding, 0);
end;

{ BUG-20261217-arc-store-releases-before-store: an assignment stores the
  new value before it releases the old one, so the old instance's
  destructor finds the new value (or nil) in the target, never the
  instance being destroyed.  One case per store shape whose codegen
  differs: global, field, implicit-Self field, static and dynamic element,
  interface element, pointer target, var parameter, record field, and a
  record returned by a call into a global, a field and an element. }
procedure TE2EArcTests.TestRun_StoreBeforeRelease_DestructorSeesNewValue;
const
  Src = '''
    program P;
    type
      IFoo = interface function Num: Int; end;
      TA = class(TObject, IFoo)
        Id: Int;
        constructor Create(AId: Int);
        destructor Destroy; override;
        function Num: Int;
      end;
      TRec = record A: TA; S: string; end;
      THold = class
        F: TA;
        R: TRec;
        procedure SetF(X: TA);
      end;
    var
      Look: function: Int;
      G: TA;
      H: THold;
      GS: array[0..1] of TA;
      GD: array of TA;
      GI: array of IFoo;
      PA: ^TA;
      GR: TRec;
      GRA: array[0..1] of TRec;
    function IdOf(X: TA): Int;
    begin
      if X = nil then Result := 0 else Result := X.Id;
    end;
    constructor TA.Create(AId: Int); begin Id := AId end;
    destructor TA.Destroy;
    begin
      if (Id = 1) and Assigned(Look) then WriteLn(' sees ', Look());
      inherited Destroy();
    end;
    function TA.Num: Int; begin Result := Id end;
    procedure THold.SetF(X: TA); begin F := X end;
    function MkRec(I: Int): TRec;
    begin
      Result.A := TA.Create(I);
      Result.S := 'r';
    end;
    procedure Assign2(var X: TA); begin X := TA.Create(2) end;
    function LG: Int; begin Result := IdOf(G) end;
    function LF: Int; begin Result := IdOf(H.F) end;
    function LS: Int; begin Result := IdOf(GS[1]) end;
    function LD: Int; begin Result := IdOf(GD[1]) end;
    function LI: Int; begin if GI[0] = nil then Result := 0 else Result := GI[0].Num() end;
    function LR: Int; begin Result := IdOf(GR.A) end;
    function LHR: Int; begin Result := IdOf(H.R.A) end;
    function LRA: Int; begin Result := IdOf(GRA[1].A) end;
    begin
      H := THold.Create();
      SetLength(GD, 2);
      SetLength(GI, 1);
      G := TA.Create(1); Look := @LG; Write('global'); G := TA.Create(2); Look := nil;
      G := TA.Create(1); Look := @LG; Write('global nil'); G := nil; Look := nil;
      H.F := TA.Create(1); Look := @LF; Write('field'); H.F := TA.Create(2); Look := nil;
      H.F := TA.Create(1); Look := @LF; Write('self field'); H.SetF(TA.Create(2)); Look := nil;
      GS[1] := TA.Create(1); Look := @LS; Write('static element'); GS[1] := TA.Create(2); Look := nil;
      GD[1] := TA.Create(1); Look := @LD; Write('dynamic element'); GD[1] := TA.Create(2); Look := nil;
      GI[0] := TA.Create(1); Look := @LI; Write('interface element'); GI[0] := TA.Create(2); Look := nil;
      PA := @G; G := TA.Create(1); Look := @LG; Write('pointer'); PA^ := TA.Create(2); Look := nil;
      G := TA.Create(1); Look := @LG; Write('var param'); Assign2(G); Look := nil;
      GR.A := TA.Create(1); Look := @LR; Write('record field'); GR.A := TA.Create(2); Look := nil;
      GR := MkRec(1); Look := @LR; Write('record call'); GR := MkRec(2); Look := nil;
      H.R := MkRec(1); Look := @LHR; Write('field record call'); H.R := MkRec(2); Look := nil;
      GRA[1] := MkRec(1); Look := @LRA; Write('element record call'); GRA[1] := MkRec(2); Look := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'global sees 2' + LineEnding +
    'global nil sees 0' + LineEnding +
    'field sees 2' + LineEnding +
    'self field sees 2' + LineEnding +
    'static element sees 2' + LineEnding +
    'dynamic element sees 2' + LineEnding +
    'interface element sees 2' + LineEnding +
    'pointer sees 2' + LineEnding +
    'var param sees 2' + LineEnding +
    'record field sees 2' + LineEnding +
    'record call sees 2' + LineEnding +
    'field record call sees 2' + LineEnding +
    'element record call sees 2' + LineEnding +
    'end' + LineEnding, 0);
end;

{ As TestRun_StoreBeforeRelease_DestructorSeesNewValue, for 'reference to'
  targets: the old closure's Env is released after the new pair is in, so
  the destructor of an instance it captured finds the new closure in the
  target.  A field assigned a closure call result had its old Env
  overwritten and leaked on x86-64, and arm64 released the old Env of an
  array-field element before storing the new pair. }
procedure TE2EArcTests.TestRun_StoreBeforeRelease_ClosureTargets;
const
  Src = '''
    program P;
    type
      TF = reference to function: Int;
      TA = class
        Id: Int;
        constructor Create(AId: Int);
        destructor Destroy; override;
      end;
      TObj = class
        C: array[0..1] of TF;
        F: TF;
        procedure SetF(X: TF);
      end;
    var
      Look: function: Int;
      GC: array[0..1] of TF;
      GD: array of TF;
      G, K: TF;
      O: TObj;
    constructor TA.Create(AId: Int); begin Id := AId end;
    destructor TA.Destroy;
    begin
      if (Id = 1) and Assigned(Look) then WriteLn(' sees ', Look());
      inherited Destroy();
    end;
    procedure TObj.SetF(X: TF); begin F := X end;
    function Mk(I: Int): TF;
    var A: TA;
    begin
      A := TA.Create(I);
      Result := function: Int begin Result := A.Id end;
    end;
    function Call(const F: TF): Int;
    begin
      if F = nil then Result := 0 else Result := F();
    end;
    function LC: Int; begin Result := Call(GC[1]) end;
    function LD: Int; begin Result := Call(GD[1]) end;
    function LG: Int; begin Result := Call(G) end;
    function LOC: Int; begin Result := Call(O.C[1]) end;
    function LOF: Int; begin Result := Call(O.F) end;
    begin
      O := TObj.Create();
      SetLength(GD, 2);
      GC[1] := Mk(1); Look := @LC; Write('static element'); GC[1] := Mk(2); Look := nil;
      GD[1] := Mk(1); Look := @LD; Write('dynamic element'); GD[1] := Mk(2); Look := nil;
      G := Mk(1); Look := @LG; Write('global'); G := Mk(2); Look := nil;
      G := Mk(1); Look := @LG; Write('global nil'); G := nil; Look := nil;
      O.C[1] := Mk(1); Look := @LOC; Write('field element'); O.C[1] := Mk(2); Look := nil;
      O.F := Mk(1); Look := @LOF; Write('field call'); O.F := Mk(2); Look := nil;
      O.F := Mk(1); K := Mk(2); Look := @LOF; Write('field var'); O.F := K; Look := nil;
      O.F := Mk(1); Look := @LOF; Write('self field'); O.SetF(Mk(2)); Look := nil;
      K := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'static element sees 2' + LineEnding +
    'dynamic element sees 2' + LineEnding +
    'global sees 2' + LineEnding +
    'global nil sees 0' + LineEnding +
    'field element sees 2' + LineEnding +
    'field call sees 2' + LineEnding +
    'field var sees 2' + LineEnding +
    'self field sees 2' + LineEnding +
    'end' + LineEnding, 0);
end;

procedure TE2EArcTests.TestRun_MethodReceiver_HeldForTheCall;
const
  Src = '''
    program P;
    type
      TPanel = class
        Name: string;
        Child: TPanel;
        [Unretained] Owner: TPanel;
        procedure Close;
        procedure DropChild;
        function Value: Int;
        function Half: Float64;
        function Text: string;
        procedure Bye;
        destructor Destroy; override;
      end;
    var
      Holder: TPanel;
      [Weak] W: TPanel;
      Arr: array of TPanel;
    destructor TPanel.Destroy;
    begin
      WriteLn('destroyed ', Name);
      if Child <> nil then Child.Bye();
      inherited Destroy();
    end;
    procedure TPanel.Bye;
    begin
      { called from the owner's destructor: Owner is being destroyed }
      if Owner <> nil then WriteLn('bye from ', Owner.Text());
    end;
    procedure TPanel.Close;
    begin
      Holder := nil;
      if Length(Arr) > 0 then Arr[0] := nil;
      WriteLn('in method: ', Name);
    end;
    procedure TPanel.DropChild;
    begin
      Owner.Child := nil;
      WriteLn('in child: ', Name);
    end;
    function TPanel.Value: Int;
    begin
      Holder := nil;
      WriteLn('in value: ', Name);
      Result := 7;
    end;
    function TPanel.Half: Float64;
    begin
      Holder := nil;
      WriteLn('in half: ', Name);
      Result := 0.5;
    end;
    function TPanel.Text: string;
    begin
      Holder := nil;
      Result := 'text of ' + Name;
    end;
    function Make(const N: string): TPanel;
    begin
      Result := TPanel.Create();
      Result.Name := N;
    end;
    procedure ViaWeakLocal;
    var [Weak] L: TPanel;
    begin
      Holder := Make('weaklocal');
      L := Holder;
      L.Close();
    end;
    procedure ViaVar(var P: TPanel);
    begin
      P.Close();
    end;
    procedure ViaConst(const P: TPanel);
    begin
      P.Close();
    end;
    procedure ViaValue(P: TPanel);
    begin
      P.Close();
    end;
    var
      D: Float64;
      I, K: Int;
    begin
      K := 0;
      Holder := Make('global'); Holder.Close();
      Holder := Make('weak'); W := Holder; W.Close();
      ViaWeakLocal();
      Holder := Make('var'); ViaVar(Holder);
      Holder := Make('const'); ViaConst(Holder);
      Holder := Make('value'); ViaValue(Holder);
      Holder := Make('parent'); Holder.Child := Make('child'); Holder.Child.Owner := Holder;
      Holder.Child.DropChild();
      Holder := nil;
      SetLength(Arr, 1); Arr[0] := Make('elem'); Arr[0].Close(); SetLength(Arr, 0);
      Holder := Make('int'); WriteLn(Holder.Value());
      Holder := Make('float'); D := Holder.Half(); if D = 0.5 then WriteLn('half ok');
      Holder := Make('str'); WriteLn(Holder.Text());
      for I := 1 to 3 do
      begin
        Holder := Make('loop');
        if (I > 1) and (Holder.Value() = 7) then K := K + 1;
        Holder := nil;
      end;
      Holder := Make('dying'); Holder.Child := Make('kid'); Holder.Child.Owner := Holder;
      Holder := nil;
      WriteLn('end ', K);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'in method: global' + LineEnding +
    'destroyed global' + LineEnding +
    'in method: weak' + LineEnding +
    'destroyed weak' + LineEnding +
    'in method: weaklocal' + LineEnding +
    'destroyed weaklocal' + LineEnding +
    'in method: var' + LineEnding +
    'destroyed var' + LineEnding +
    'in method: const' + LineEnding +
    'destroyed const' + LineEnding +
    'in method: value' + LineEnding +
    'destroyed value' + LineEnding +
    'in child: child' + LineEnding +
    'destroyed child' + LineEnding +
    'destroyed parent' + LineEnding +
    'in method: elem' + LineEnding +
    'destroyed elem' + LineEnding +
    'in value: int' + LineEnding +
    '7' + LineEnding +
    'destroyed int' + LineEnding +
    'in half: float' + LineEnding +
    'destroyed float' + LineEnding +
    'half ok' + LineEnding +
    'text of str' + LineEnding +
    'destroyed str' + LineEnding +
    'destroyed loop' + LineEnding +
    'in value: loop' + LineEnding +
    'destroyed loop' + LineEnding +
    'in value: loop' + LineEnding +
    'destroyed loop' + LineEnding +
    'destroyed dying' + LineEnding +
    'bye from text of dying' + LineEnding +
    'destroyed kid' + LineEnding +
    'end 2' + LineEnding, 0);
end;

procedure TE2EArcTests.TestRun_CallableReceiver_HeldForTheCall;
const
  Src = '''
    program P;
    type
      TEvent = procedure of object;
      TProc = reference to procedure;
      IThing = interface
        procedure Close;
      end;
      TPanel = class(TObject, IThing)
        Name: string;
        FVisible: Boolean;
        OnClick: TEvent;
        Handler: TProc;
        procedure Close;
        procedure SetVisible(V: Boolean);
        function GetTitle: string;
        procedure Wire;
        property Visible: Boolean read FVisible write SetVisible;
        property Title: string read GetTitle;
        destructor Destroy; override;
      end;
    var
      Holder: TPanel;
      Thing: IThing;
      E: TEvent;
      H: TProc;
    destructor TPanel.Destroy;
    begin
      WriteLn('destroyed ', Name);
      inherited Destroy();
    end;
    procedure TPanel.Close;
    begin
      Holder := nil;
      Thing := nil;
      WriteLn('in method: ', Name);
    end;
    procedure TPanel.SetVisible(V: Boolean);
    begin
      FVisible := V;
      Holder := nil;
      WriteLn('in setter: ', Name);
    end;
    function TPanel.GetTitle: string;
    begin
      Holder := nil;
      Result := 'title ' + Name;
    end;
    procedure TPanel.Wire;
    var S: string;
    begin
      S := 'env of ' + Name;
      Handler := procedure begin Holder.Handler := nil; WriteLn('in closure: ', S) end;
    end;
    function Make(const N: string): TPanel;
    begin
      Result := TPanel.Create();
      Result.Name := N;
    end;
    begin
      Thing := Make('intf'); Thing.Close();
      Holder := Make('methptr'); E := @Holder.Close; E();
      Holder := Make('procfield'); Holder.OnClick := @Holder.Close; Holder.OnClick();
      Holder := Make('setter'); Holder.Visible := False;
      Holder := Make('getter'); WriteLn(Holder.Title);
      Holder := Make('closure'); Holder.Wire(); Holder.Handler();
      Holder := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'in method: intf' + LineEnding +
    'destroyed intf' + LineEnding +
    'in method: methptr' + LineEnding +
    'destroyed methptr' + LineEnding +
    'in method: procfield' + LineEnding +
    'destroyed procfield' + LineEnding +
    'in setter: setter' + LineEnding +
    'destroyed setter' + LineEnding +
    'title getter' + LineEnding +
    'destroyed getter' + LineEnding +
    'in closure: env of closure' + LineEnding +
    'destroyed closure' + LineEnding +
    'end' + LineEnding, 0);
end;

procedure TE2EArcTests.TestRun_HandlerClearsItsOwner_StringsInCaseInTry;
const
  Src = '''
    program P;
    type
      TTarget = (stDesktop, stApplications, stOther);
      TResultProc = reference to procedure(AOk: Boolean);
      TRequest = class
        Target: TTarget;
        HasServer: Boolean;
      end;
      TDialog = class
        OnResult: TResultProc;
        FName: string;
        function Request: TRequest;
        procedure Done;
      end;
      TWindow = class
        FDialog: TDialog;
        FCount: Int;
        FLast: string;
        procedure Explain(const ATitle, AText: string);
        procedure CreateShortcut(const AId: string; ARequest: TRequest);
        procedure Open(const AId: string);
      end;
    function TDialog.Request: TRequest;
    begin
      Result := TRequest.Create();
      Result.Target := stApplications;
    end;
    procedure TDialog.Done;
    begin
      if Assigned(OnResult) then OnResult(True);
    end;
    procedure TWindow.Explain(const ATitle, AText: string);
    begin
      FCount := FCount + 1;
      FLast := ATitle + ': ' + AText;
    end;
    procedure TWindow.CreateShortcut(const AId: string; ARequest: TRequest);
    var
      What, Where: string;
    begin
      if ARequest = nil then Exit;
      if ARequest.HasServer then What := 'server' else What := 'instance';
      try
        Explain('Create', AId);
        case ARequest.Target of
          stDesktop: Where := ' on your desktop!';
          stApplications: Where := ' in your applications folder!';
        else
          Where := '!';
        end;
        Explain('Create Shortcut', 'Created a shortcut to this ' + What + Where);
      except
        Explain('Create Shortcut', 'Failed to create ' + What + ' shortcut');
      end;
    end;
    procedure TWindow.Open(const AId: string);
    var
      Self_: TWindow;
      Dialog: TDialog;
      Id: string;
    begin
      Self_ := Self;
      Id := AId + '-copy';
      Dialog := TDialog.Create();
      Dialog.FName := 'dialog for ' + Id;
      FDialog := Dialog;
      Dialog.OnResult := procedure(AOk: Boolean)
        begin
          Self_.FDialog := nil;
          if AOk then
            Self_.CreateShortcut(Id, Dialog.Request());
        end;
      Dialog := nil;
    end;
    var
      W: TWindow;
      I: Int;
    begin
      W := TWindow.Create();
      for I := 1 to 200 do
      begin
        W.Open('inst');
        W.FDialog.Done();
      end;
      WriteLn(W.FCount, ' ', W.FLast);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '400 Create Shortcut: Created a shortcut to this instance in your ' +
    'applications folder!' + LineEnding, 0);
end;

procedure TE2EArcTests.TestRun_HeldReceiver_InLoopCondition_NoLeak;
const
  Src = '''
    program P;
    type
      TEvent = procedure of object;
      IStep = interface
        function More: Boolean;
      end;
      TCounter = class(TObject, IStep)
        N: Int;
        OnTick: TEvent;
        function Next: Boolean;
        function More: Boolean;
        function GetLeft: Int;
        procedure Tick;
        property Left: Int read GetLeft;
      end;
    var
      G: TCounter;
      S: IStep;
      Ticks: Int;
    function TCounter.Next: Boolean;
    begin
      N := N - 1;
      Result := N >= 0;
    end;
    function TCounter.More: Boolean;
    begin
      Result := Next();
    end;
    function TCounter.GetLeft: Int;
    begin
      Result := N;
    end;
    procedure TCounter.Tick;
    begin
      Ticks := Ticks + 1;
    end;
    procedure Run;
    var
      K: Int;
    begin
      G.N := 3;
      K := 0;
      while G.Next() do K := K + 1;
      G.N := 3;
      repeat K := K + 1 until not G.Next();
      G.N := 3;
      while G.Left > 0 do begin G.N := G.N - 1; K := K + 1 end;
      G.N := 3;
      while S.More() do K := K + 1;
      for K := 1 to G.Left + 2 do G.OnTick();
      WriteLn(K);
    end;
    begin
      G := TCounter.Create();
      S := G;
      G.OnTick := @G.Tick;
      G.N := 3;
      while G.Next() do Ticks := Ticks + 1;
      G.N := 3;
      while S.More() do Ticks := Ticks + 1;
      Run();
      WriteLn(Ticks);
      G.OnTick := nil;
      S := nil;
      G := nil;
      WriteLn('done');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, '7' + LineEnding + 'done');
end;

procedure TE2EArcTests.TestRun_RecordField_Free_NilsTheField;
const
  Src = '''
    program P;
    type
      TC = class
        destructor Destroy(); override;
      end;
      TArgs = record
        Name: string;
        Count: Int;
        List: TC;
      end;
      THolder = class
        R: TArgs;
      end;
    var
      Frees: Int;
      G: TArgs;
    destructor TC.Destroy(); begin Frees := Frees + 1; inherited Destroy() end;
    procedure ViaVar(var R: TArgs);
    begin
      R.List.Free();
      WriteLn('var ', R.List = nil, ' ', R.Name)
    end;
    procedure Go();
    var
      L: TArgs;
      A: array[0..1] of TArgs;
      H: THolder;
    begin
      A[1].Name := 'elem';
      A[1].List := TC.Create();
      A[1].List.Free();
      WriteLn('elem ', A[1].List = nil, ' ', A[1].Name);
      H := THolder.Create();
      H.R.Name := 'held';
      H.R.List := TC.Create();
      H.R.List.Free();
      WriteLn('held ', H.R.List = nil, ' ', H.R.Name);
      L.Name := 'local';
      L.List := TC.Create();
      L.List.Free();
      WriteLn('local ', L.List = nil, ' ', L.Name);
      L.List := TC.Create();
      ViaVar(L);
      L.List := TC.Create();
      TC(L.List).Free();
      WriteLn('cast ', L.List = nil, ' ', L.Name)
    end;
    begin
      G.Name := 'global';
      G.List := TC.Create();
      G.List.Free();
      WriteLn('global ', G.List = nil, ' ', G.Name);
      Go();
      WriteLn('frees ', Frees)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'global True global' + LE + 'elem True elem' + LE +
    'held True held' + LE + 'local True local' + LE + 'var True local' + LE +
    'cast True local' + LE + 'frees 6' + LE, 0);
  AssertLeakFreeOnAll(Src, '');
end;

initialization
  RegisterTest(TE2EArcTests);

end.
