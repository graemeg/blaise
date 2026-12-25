{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.anonmethods;

{ E2E tests for anonymous-method capture (Phase 2 of
  docs/anonymous-methods-design.adoc): compile -> run on every backend
  (QBE + native), asserting stdout/exit code.  Covers the behaviour the
  IR-level tests in cp.test.anonmethods.pas cannot see: shared-environment
  mutation, escape past the creating frame, the by-reference loop-capture
  semantics, captured-parameter snapshots, and exception flow through a
  closure body. }

interface

uses
  classes, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EAnonMethodTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { a nested routine's own variable has the name of one an outer closure
      captures: it is a plain slot, not a field of the closure's record }
    procedure TestRun_NestedVariable_NamedAsCapturedOne;
    { of two enclosing constants of one name, the inner one
      (BUG-20261225-closure-outer-const) }
    procedure TestRun_InnerConstantHidesOuter_InClosure;
    { a closure's copy of a constant is the folded value, not analysed again:
      an untyped set, a cast outside the element type, a large set's data
      (BUG-20261225-closure-folded-consts) }
    procedure TestRun_FoldedConstants_InClosures;
    { Captured dyn-array, interface and string variables are shared with the
      declaring routine in both directions, and a for-in inside a closure may use
      the enclosing routine's variables as its loop variable.  x86-64 sent an
      interface assignment and a dyn-array element store in the DECLARING routine
      to its idle frame slot (G.Hi() then dispatched on the env's nil: a crash);
      arm64 refused the captured loop variable ("store to variable 'X'"). }
    procedure TestRun_CapturedManagedVars_SharedWithDeclaringRoutine;
    { The enclosing routines' constants are visible in a literal's body. }
    procedure TestRun_EnclosingLocalConsts_VisibleInClosure;
    { a [Weak] local (class or interface) captured by a closure or a nested
      routine stays weak: assigned in the body, in the declaring routine,
      and after the declaring routine has returned }
    procedure TestRun_CapturedWeakLocals_StayWeak;
    { BUG-20261217-closure-array-const: the typed, array and record
      constants of the routines around a literal (and a literal in a
      literal) read their declared values; a nested routine sees them too }
    procedure TestRun_EnclosingArrayConsts_VisibleInClosure;
    { an [Unretained] local (class or interface; plain, captured by a
      closure or a nested routine, global) takes no reference }
    procedure TestRun_UnretainedLocals_TakeNoReference;
    { A local RECORD captured by a closure is one variable, shared by the closure
      and the routine that declares it: each sees the other's field writes (plain,
      nested, array-field, string) and a whole-record assignment.  On arm64 the
      declaring routine read and wrote its own idle frame slot instead of the
      closure env, so the closure saw zeros and its writes were lost. }
    procedure TestRun_CapturedLocalRecord_SharedWithDeclaringRoutine;
    procedure TestRun_ClosureResult_FieldStoreAndImmediateCall;
    procedure TestRun_NestedSelfCapture_AndGenericClosurePerInstance;
    { moved from cp.test.anonmethods, where they ran through a private
      GenIR -> qbe -> link pipeline (QBE only) }
    procedure TestRun_CaptureFreeLiteral_AssignAndCall;
    procedure TestRun_FunctionLiteral_ReturnsValue;
    procedure TestRun_AdapterFromPlainRoutine;
    procedure TestRun_NilClosure_Assignable;
    procedure TestRun_Arrow_ExprBody_MultiParam_Captures;
    procedure TestRun_Arrow_SingleIdent_ProcedureTarget;
    procedure TestRun_Arrow_BlockBody;
    procedure TestRun_Arrow_MinusGreaterStaysDistinct;
    procedure TestRun_Arrow_ArgPosition_Standalone;
    procedure TestRun_Arrow_ArgPosition_MethodWithCapture;
    procedure TestRun_Arrow_ArgPosition_OverloadByShape;
    { BUG-20261106-lambda-in-generic-body: '->' lambdas inside methods of a
      generic class, with an unused parameter, a used one, and one typed by
      the class's own T, at two instantiations. }
    procedure TestRun_Arrow_InGenericMethodBody;
    { overloads differing only in the lambda's parameter type: the body
      picks the one it type-checks against }
    procedure TestRun_Arrow_OverloadByParamType_BodyPicks;
    { ...and for METHOD overloads, with a body that reads a captured local }
    procedure TestRun_Arrow_MethodOverloadByParamType_BodyPicks;
    { '->' lambdas into constructors (expression, statement, metaclass,
      inherited), static and interface methods, and a call result's call }
    procedure TestRun_Arrow_CtorStaticIntfIndirectArgs;
    procedure TestRun_Arrow_ArgPosition_ProcTypeCalls;
    procedure TestRun_GenericMethodOnGenericClass_Gate;
    procedure TestRun_CaptureLocal_ReadInClosure;
    procedure TestRun_ClosureWrite_VisibleInEnclosing;
    procedure TestRun_TwoClosures_ShareOneEnv;
    procedure TestRun_Escape_GlobalClosure_OutlivesFrame;
    procedure TestRun_FunctionReturnsClosure_IndependentEnvs;
    procedure TestRun_LoopCapture_SharesEnv_ByReference;
    procedure TestRun_CapturedParam_InitialValueCopied;
    procedure TestRun_FunctionLiteral_CapturesAccumulator;
    procedure TestRun_CapturedString_Concat;
    procedure TestRun_RaiseThroughFinally_InClosureBody;
    { Phase 3 }
    procedure TestRun_MethodLiteral_CapturesLocalAndSelf;
    procedure TestRun_MethodLiteral_ExplicitSelfCall;
    procedure TestRun_MethodLiteral_EscapesMethodFrame;
    procedure TestRun_MethodPtrCoercion_DispatchesWithReceiver;
    procedure TestRun_MethodPtrCoercion_VirtualDispatch;
    { @C.M where C is a var, out or captured var parameter binds the object
      C refers to, not the parameter's slot }
    procedure TestRun_MethodPtr_OnVarAndOutParamReceiver;
    { Phase 4 — block-scoped var + per-iteration capture }
    procedure TestRun_BlockVar_BasicScopeAndInit;
    procedure TestRun_BlockVar_InitRunsPerIteration;
    procedure TestRun_BlockVar_LoopSnapshotIdiom_012;
    procedure TestRun_LoopCapture_RoutineVar_Still333;
    { a record method called on a record captured by a nested routine or a
      closure reaches the captured record (x86-64 took the address of an
      undefined global), and a same-named global in a later routine is not
      taken for the captured one (the capture lists outlived their routine) }
    procedure TestRun_RecordMethodOnCapturedRecord;
    { Phase 5 }
    procedure TestRun_WeakSelf_ReadsNilAfterReceiverDies;
    procedure TestRun_WeakSelf_WorksWhileReceiverAlive;
    { Regression: a routine RETURNING a 'reference to' value must use the
      16-byte (Code, Env) aggregate-return ABI.  AggRetRec classified
      'of object' but not 'reference to', so the QBE definition returned a
      plain 'l' while call sites read rax:rdx — the env half was garbage and
      the assignment crashed in _ClassAddRef. }
    procedure TestRun_MethodReturnsClosure_FatReturnABI;
    { BUG-008 follow-up: nested routines inside METHOD bodies — the
      self-contained and captured-local forms must compile AND run on both
      backends (they previously miscompiled on v0.12.0 and segfaulted the
      native codegen afterwards). }
    procedure TestRun_NestedRoutineInMethod_CapturesLocal;
    { an anonymous method in a generic body names the type parameter in an
      expression (SizeOf(T)) and declares a local of it: its body is analysed
      after the instantiation, where T was no longer bound -- "Undeclared
      identifier 'T'" (found with BUG-20261119-warm-cache-generic-type-uses) }
    procedure TestRun_GenericBody_ClosureNamesTypeParam;
    { a nested routine or closure calls methods on captured class, record
      and var-param receivers with more arguments than the integer registers
      hold (BUG-20261119-x86-stackargs-captured-receiver: x86-64 loaded a
      captured class receiver as a global, which did not link) }
    procedure TestRun_NestedRoutine_StackArgsCall_CapturedReceivers;
    { BUG-032: a nested routine that uses nothing from its enclosing routine
      runs through a plain procedure pointer; one that captures is refused at
      compile time (it used to run and print garbage, or segfault). }
    procedure TestRun_NestedRoutineAddr_PlainRunsCapturingRejected;
    procedure TestRun_AnonMethod_CallsNestedRoutines;
    { BUG-008 remaining gap: Self inside a nested routine of a method —
      captured and threaded as a hidden by-pointer param like other outer
      vars.  Covers explicit Self.Field/Self.Method(), implicit member
      access, field writes, and record methods. }
    procedure TestRun_NestedRoutineInMethod_ExplicitSelf;
    procedure TestRun_NestedRoutineInMethod_ImplicitSelf;
    procedure TestRun_NestedRoutineInMethod_SelfInRecordMethod;
    procedure TestRun_NestedRoutineInMethod_SelfVirtualDispatch;
    procedure TestRun_NestedRoutineInMethod_InheritedCall;
    { a bare call through a procedural FIELD of Self from a nested routine
      (FFn(5), FProc(X)): Self was not captured, so arm64 refused the load
      and x86-64 linked against a global named 'Self' }
    procedure TestRun_NestedRoutineInMethod_ProcFieldCall;
    procedure TestRun_NestedRoutineInMethod_ExprCallCapture;
    procedure TestRun_NestedRoutineInMethod_BlockVarInitFromSelf;
    { Phase 6 — generics: reference-to aliases + closures in generic bodies }
    procedure TestRun_GenericRefAlias_ClosureAtInteger;
    procedure TestRun_GenericRefAlias_ClosureAtString;
    procedure TestRun_GenericBody_CapturesTTypedLocal;
    { arm64 leg 38a: a capture-free closure literal passed by value to a
      function that invokes it — the minimal closure param/arg/call shape. }
    procedure TestRun_CaptureFreeClosure_PassedAndCalled;
    { arm64 leg 38b(i): a closure call whose argument is an owned-transient
      string (a function result) — passed borrowed, disposed after the call. }
    procedure TestRun_Closure_OwnedTransientStringArg;
    { arm64 leg 38b(ii): a statement-position closure call (result discarded). }
    procedure TestRun_Closure_StatementPositionCall;
    { BUG-20260722-closure-record-field-direct-call: calling a closure
      stored in a RECORD field directly (R.F()) segfaulted on both
      backends.  Every record-receiver arm of the proc-field call path was
      gated on MDecl.IsRecordMethod, but a proc-field call has no method
      (ResolvedMethod is nil by design), so control fell through to the
      CLASS arm, which loaded the record's first 8 bytes as an instance
      POINTER and dispatched through it.  The workaround form
      (G := R.F; G()) always worked, which is the tell. }
    procedure TestRun_ClosureInRecordField_DirectCall;
    procedure TestRun_ClosureInRecordField_NonZeroOffset;
    procedure TestRun_ClosureInRecordField_WithArgs;
    procedure TestRun_ClosureInRecordField_VarParamReceiver;
    procedure TestRun_ClosureInRecordField_LocalRecord;
    procedure TestRun_ClosureInRecordField_NestedRecord;
    { a procedural field of a record reached through a pointer (P^.F(X)):
      the receiver base is the pointer's value.  x86-64 rejected the
      dereference as an "unsupported receiver expression" }
    procedure TestRun_ProcFieldInRecord_ThroughPointer;
    { for P in TList<TProc>, the closures capturing a local: the
      enumerator's Current returns a closure, a (code, env) pair.  arm64
      called it as a scalar function, so the getter wrote through a stale
      x8 and crashed; x86-64 stored only the code half, so a capturing
      closure ran with a garbage env and crashed. }
    procedure TestRun_ForInOverClosureList;
    { a literal nested in a literal of a method reaches the method's
      members bare (FName, FCount := ..., Greet()) as well as through
      Self.: it named no outer variable, so it took no Self, and without
      Self its body had no class context ("Undeclared identifier") }
    procedure TestRun_NestedLiteral_ImplicitMembers;
    { BUG-20260922-record-closure-field-not-managed: a record whose only
      managed member is a 'reference to' field was reported "managed clean",
      so a whole-record copy shared the env with NO retain and the scope-exit
      walk was elided.  On QBE the copy was a use-after-free (segfault on the
      second invocation); on native the env simply leaked.  The leak tracker
      cannot see closure envs, so this asserts on observable behaviour: the
      env must stay alive through both copies to program exit. }
    procedure TestRun_RecordCopy_ClosureField_EnvSurvivesCopy;
    { BUG-20260923-closure-call-via-byval-record-param: a BY-VALUE record
      parameter is passed BY REFERENCE, so its slot holds the caller's record
      address.  The method-call STATEMENT sites in uSemantic used the narrow
      skVarParameter test, so the call path used the SLOT address as the
      record base: a closure call through such a param segfaulted, and a
      record METHOD call silently read adjacent stack memory and printed
      garbage with exit code 0. }
    procedure TestRun_ByValRecordParam_ClosureFieldCall;
    procedure TestRun_ByValRecordParam_RecordMethodCall;
    { BUG-20260923-qbe-implicit-self-ref-field-call: an UNQUALIFIED call to a
      'reference to' field inside a method (FRun(1)) did not pass the
      closure's env as the hidden first argument on QBE, so every real
      argument landed one slot early: an Integer printed garbage (exit 0), a
      closure argument segfaulted.  Self.FRun(1) and 'of object' fields were
      fine; native was fine. }
    procedure TestRun_ImplicitSelfRefField_Call;
    { Native x86-64: a call through a method-pointer or closure VARIABLE had
      its own integer-only argument loop -- a var param received the value
      instead of its address (segfault) and a Double went through an integer
      register (codegen error).  It now shares EmitCallIndirect's marshalling
      (found with BUG-20260923-addr-of-openarray-proc). }
    procedure TestRun_MethodPtrClosureVar_VarAndDoubleArgs;
    { a closure held in an array element, a record field, a class field or
      behind a pointer, passed on as a by-value closure argument: the
      callee's 16-byte copy read through the loaded first WORD, a crash on
      both ISAs (P4-8) }
    procedure TestRun_ClosureArg_FromElementFieldAndDeref;
    { a closure RETURNED by a call, passed straight on (Use(MakeFn()),
      Use(Obj.Mk()), mixed with float args): x86-64 passed the Code word as
      the pair's address (exit 255); arm64 refused the form }
    procedure TestRun_ClosureCallResult_AsArgument;
    { closures passed as stack arguments, capturing and not: the 7th and
      8th (on the stack on x86-64) and the 9th and 10th (on both ISAs).
      x86-64 copied each pair into its 8-byte incoming slot, overwriting
      the next argument, and called G through F's environment (SIGSEGV)
      (BUG-20261214-x86-stack-closure-param-overwrites-next-arg) }
    procedure TestRun_ClosureArgs_OnTheStack;
    { capturing a parameter wider than a word -- closure, static array
      (by value and const), jumbo set, record (by value and const),
      interface, Single, Double, plain procedural.  x86-64 copied one word
      (an interface closure dispatched through a nil itab; a captured
      closure param was 'Undeclared function'); arm64 refused them all }
    procedure TestRun_Capture_WideParameters;
    { closure stores into a var param and into a captured variable
      (F := MakeFn() inside a closure, F() outside it) }
    procedure TestRun_ClosureStore_VarParamAndCapturedTargets;
    { F := MakeFn() over a live closure releases the old Env -- x86-64
      zeroed it first, leaking its captures, and F := Wrap(F) passed Wrap
      a nil F (exit 139) }
    procedure TestRun_ClosureReassignFromCall_ReleasesOldEnv;
    { P^ := V through a ^closure (call, var, literal, self, nil) and calls
      through an element / dereference / temporary receiver in expression
      position (BUG-20261013-closure-pointer-write,
      BUG-20261013-call-through-element-expr) }
    procedure TestRun_ClosurePointerWrite_AndExprCallForms;
    { block-scoped interface / closure / managed-record variables in a
      loop: each execution releases the previous value (x86-64 leaked all
      but the last; arm64 refused the declaration) }
    procedure TestRun_BlockVar_ManagedAggregatesPerIteration;
    { the per-iteration idiom inside a method of a generic class, at two
      instantiations: each closure keeps its own iteration's block-scoped
      variables (the compiler failed in CloneStmt) }
    procedure TestRun_BlockVar_InGenericMethod_PerIteration;
    { A record, jumbo-set or static-array call result assigned to a variable
      a closure (or nested routine) captures, through every call form -- a
      function, a method, an interface method, a property getter, inherited,
      a closure, a call that reads its own destination -- and from inside the
      closure and the nested routine.  x86-64 passed the captured variable's
      dead frame slot (or, inside the closure, an unbound global) as the
      result buffer, so the variable kept zeros and empty strings
      (BUG-20261130-x86-record-result-into-captured-local). }
    procedure TestRun_AggregateResult_IntoCapturedVariable;
    { A[I](args); and P^(args); as statements, over a bare procedural type,
      a 'reference to' and a method pointer; a discarded string result is
      released (BUG-20261012-call-element-statement) }
    procedure TestRun_ExprCallStmt_ElementAndDeref;
    { Cap.Free() inside a closure, Cap a captured local: the slot is freed and
      nilled through the _cap_ pointer (arm64 refused the shape: "load of
      variable 'Cap'") }
    procedure TestRun_FreeOfCapturedVariable;
    { a captured closure variable returning Double or Single, called from a
      nested routine and from an anonymous method, in float contexts --
      arm64 refused it ("float-returning call through a captured closure
      variable") }
    procedure TestRun_CapturedClosure_FloatResult;
    { a literal nested in another one that captures nothing, and a literal
      inside a static method (no Self) -- both were rejected at compile time }
    procedure TestRun_NestedNonCapturingLiteral;
    procedure TestRun_LiteralInStaticMethod;
    { a call through the procedural value a call returns, as a statement:
      GetFn()(X); and GetMaker()(X).Show(); }
    procedure TestRun_ExprCallStmt_CallResultCallee;
    { a method pointer / a closure copied from another field, an element or
      a procedural-field call into fields and arguments, nil and @Obj.M as
      arguments, with the closure Env's lifetime (arm64 lowered each
      consumer's own subset of sources; both ISAs crashed on a nil argument) }
    procedure TestRun_FatValue_MethodPointerSources;
    procedure TestRun_FatValue_ClosureSources;
    { a method pointer and '@Routine' into every 'reference to' target -- a
      field, an element, P^, an argument (only a variable converted); the
      receiver is retained by each closure and freed with the last one }
    procedure TestRun_ReferenceTargets_ConvertMethodsAndRoutines;
    { @Method and @FField.Method inside a method body (and a nested routine
      of it): Self, or that field of Self, is the receiver; a virtual
      method dispatches on the receiver's class }
    procedure TestRun_AddrOfImplicitSelfMethod;
    { @MkObj(N).M into an argument, a variable, a field and an element: the
      closure owns the receiver, which dies when the closure does }
    procedure TestRun_AddrOfCallResultMethod_OwnsReceiver;
    { a literal inside a record method capturing the method's local and
      parameter (x86-64 never emitted the env's cleanup and linked an
      undefined symbol; the conservatively captured Self corrupted the env),
      returned into a variable, an argument and an element (arm64 refused a
      record method's closure result) }
    procedure TestRun_RecordMethodClosure_CapturesLocals;
    { Obj.GetFn()(X); as a statement, a procedure and a function result, and
      a closure owning an object (released with the discarded closure) }
    procedure TestRun_MethodCallResultCallee_Stmt;
    { calls through a cast (TM(M)(5), TM(O.GetM())(3)), casts into variables
      (TM(call), TC(call), TC(nil), TM(nil)) and a 16-byte record result of a
      call-result closure }
    procedure TestRun_ExprCallee_CastsAndRecordResult;
    { TMethod(GetM()) / TMethod(L[0]) / TMethod(L.Get(0)): a method pointer
      from a call or a getter reinterpreted as the TMethod record (x86-64
      copied 16 bytes from the Code word as an address; arm64 took the
      getter read for a plain field) }
    procedure TestRun_TMethodCastOfCallResult;
    { a cast of a call result as a method-pointer / closure argument }
    procedure TestRun_FatCastOfCallResult_AsArgument;
    { variables a closure and nested routines both capture (one level down
      and two): the nested routines' assignments, Inc/Dec and for-loop
      counter store into the packed env fields at each variable's width
      (arm64 stored 8 bytes and clobbered the neighbouring fields) }
    procedure TestRun_NestedRoutineWritesClosureEnvFields;
    { A literal nested in another literal, using the variables of the routine
      around both (and Self): it shares the enclosing literal's environment,
      so writes from either level land in the same storage, also when the
      inner closure outlives both calls.  A name only the inner literal uses
      is captured by the outer one too.  It was "Undeclared variable". }
    procedure TestRun_NestedLiteral_SharesEnclosingEnvironment;
    { if U <> nil / if U = nil on a closure or method pointer as a branch
      condition.  x86-64's fused compare-and-branch compared the value's
      block ADDRESS, never nil, so `U <> nil` was taken for a nil closure. }
    procedure TestRun_ClosureNilCompare_AsCondition;
    { A captured local used only as the receiver of a method returning a
      record (D.Colour() inside a closure), as an argument, an assignment
      source and a field-read base; also a captured record's own method.
      The receiver was loaded by name instead of through the capture: arm64
      failed to compile ("neither a frame slot nor a global") and x86-64
      crashed. }
    procedure TestRun_ClosureCapturesRecordMethodReceiver;
    { Getter- and setter-backed properties (plain, indexed, default) and a
      field-array store on a local a closure captures, both inside the
      closure and in the declaring routine.  arm64 loaded the receiver by
      name: "neither a frame slot nor a global" inside the closure, a
      garbage Self and a segfault outside it
      (BUG-20261106-captured-property-getter). }
    procedure TestRun_PropertyOnCapturedLocal;
    { A literal in a STATIC method calls the type's static methods and reads
      its static vars bare, as the method itself may -- directly, from a
      literal nested in it, and from a nested routine's literal
      (BUG-20261128-static-call-in-closure). }
    procedure TestRun_StaticMethodClosure_BareStaticMembers;
    { A by-value or const record parameter (and a static-array parameter)
      that a literal captures is read and written in the declaring routine
      through the env copy the closure shares: string, Int32, class and
      nested-record fields, before and after the literal, small and large
      records, passed on, from a nested routine and a record method.
      x86-64 read garbage or crashed (BUG-20261217-x86-captured-record-param). }
    procedure TestRun_CapturedRecordParam_OwnerAccess;
    { The frame's own copy of such a parameter and the env's copy each hold
      one reference to its managed fields: a class field is freed once,
      when the last closure goes, also when an exception leaves the routine
      (BUG-20261217-x86-captured-record-param). }
    procedure TestRun_CapturedRecordParam_ArcBalance;
    { A captured jumbo-set value parameter, which also arrives by pointer,
      is tested and changed through the shared env copy (x86-64 crashed;
      BUG-20261217-x86-captured-record-param). }
    procedure TestRun_CapturedJumboSetParam_OwnerAccess;
    { A capturing closure in a generic routine or a generic method: on
      x86-64 the instance's environment cleanup was never emitted, an
      undefined symbol at load (BUG-20261223-x86-generic-closure-cleanup) }
    procedure TestRun_ClosureInGenericInstance_CleansUp;
  end;

implementation

procedure TE2EAnonMethodTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-anonmethods')
end;

procedure TE2EAnonMethodTests.TestRun_CaptureLocal_ReadInClosure;
const Src =
  '''
  program P;
  type
    TProc = reference to procedure;
  procedure Run;
  var
    Outer: Int;
    V: TProc;
  begin
    Outer := 41;
    V := procedure
    begin
      WriteLn(Outer + 1)
    end;
    V()
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_EnclosingLocalConsts_VisibleInClosure;
const Src =
  '''
  program P;
  uses SysUtils;
  type
    TFn = reference to function(): string;
  procedure Run;
  const
    Greeting = 'hello';
    Count = 3;
    Twice = Count * 2;
  var
    F: TFn;

    procedure Inner;
    const
      Mark = '!';
    var
      G: TFn;
    begin
      G := function (): string
      begin
        Result := Greeting + Mark + IntToStr(Twice)
      end;
      WriteLn(G())
    end;

  begin
    F := function (): string
    const
      Count = 7;
    begin
      Result := Greeting + ' ' + IntToStr(Count) + ' ' + IntToStr(Twice)
    end;
    WriteLn(F());
    Inner()
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'hello 7 6' + LineEnding + 'hello!6' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_EnclosingArrayConsts_VisibleInClosure;
const Src =
  '''
  program P;
  type
    TProc = reference to procedure;
    TColour = (cRed, cGreen, cBlue);
    TPt = record X, Y: Int; end;
  procedure Run(AProc: TProc);
  begin
    AProc()
  end;
  procedure Test;
  const
    VALUES: array[0..1] of Int = (10, 20);
    NAMES: array[0..2] of string = ('a', 'bb', 'ccc');
    BYCOL: array[TColour] of Int = (1, 2, 3);
    GRID: array[0..1, 0..1] of Int = ((1, 2), (3, 4));
    SCALAR = 7;
    TYPED: Int = 42;
    TSTR: string = 'ts';
    PT: TPt = (X: 5; Y: 6);

    procedure Nested;
    begin
      WriteLn('nested ', VALUES[0], ' ', NAMES[1], ' ', BYCOL[cBlue], ' ', PT.Y)
    end;
  begin
    Run(procedure begin WriteLn(SCALAR, ' ', VALUES[1], ' ', Length(VALUES)) end);
    Run(procedure begin WriteLn(NAMES[2], ' ', BYCOL[cGreen], ' ', GRID[1, 0]) end);
    Run(procedure begin WriteLn(TYPED, ' ', TSTR, ' ', PT.X) end);
    Run(procedure
        begin
          Run(procedure begin WriteLn('inner ', VALUES[0] + VALUES[1]) end)
        end);
    Nested()
  end;
  begin
    Test()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '7 20 2' + LineEnding + 'ccc 2 3' + LineEnding + '42 ts 5' + LineEnding +
    'inner 30' + LineEnding + 'nested 10 bb 3 6' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureWrite_VisibleInEnclosing;
const Src =
  '''
  program P;
  type
    TProc = reference to procedure;
  procedure Run;
  var
    Total: Int;
    V: TProc;
  begin
    Total := 10;
    V := procedure
    begin
      Total := Total + 32
    end;
    V();
    WriteLn(Total)
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_TwoClosures_ShareOneEnv;
const
  { Both literals in one frame capture the same 'Total' — by-reference
    semantics require ONE shared environment, so the second closure sees
    the first one's write. }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
  procedure Run;
  var
    Total: Int;
    Inc10: TProc;
    Show: TProc;
  begin
    Total := 32;
    Inc10 := procedure
    begin
      Total := Total + 10
    end;
    Show := procedure
    begin
      WriteLn(Total)
    end;
    Inc10();
    Show()
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Escape_GlobalClosure_OutlivesFrame;
const
  { The closure is stored in a global and invoked AFTER Make has returned:
    the captured local must live on in the heap env, not the dead frame. }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
  var
    G: TProc;
  procedure Make;
  var
    Secret: Int;
  begin
    Secret := 42;
    G := procedure
    begin
      WriteLn(Secret)
    end
  end;
  begin
    Make();
    G()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_FunctionReturnsClosure_IndependentEnvs;
const
  { A plain function returning a capturing closure: each call builds its own
    env, so two adders/counters must not share state.  Also a closure passed
    in and returned unchanged, and a DISCARDED closure-returning call, which
    still needs its result buffer and must drop the env it was handed.  On
    arm64 the result travels through the caller's x8 buffer. }
  Src =
  '''
  program P;
  type
    TIntFn = reference to function(A: Int): Int;
    TProc0 = reference to procedure;
  function MakeAdder(N: Int): TIntFn;
  begin
    Result := function(A: Int): Int begin Result := A + N end
  end;
  function Counter(Start: Int; const Tag: string): TProc0;
  var C: Int;
  begin
    C := Start;
    Result := procedure begin C := C + 1; WriteLn(Tag, C) end
  end;
  function Pass(F: TIntFn): TIntFn;
  begin
    Result := F
  end;
  var Add3, Add10, G: TIntFn; A, B: TProc0;
  begin
    Add3 := MakeAdder(3);
    Add10 := MakeAdder(10);
    WriteLn(Add3(4), ' ', Add10(4));
    A := Counter(5, 'a='); B := Counter(100, 'b=');
    A(); A(); B();
    G := Pass(Add3);
    WriteLn(G(1));
    MakeAdder(99);
    Add3 := Add10;
    WriteLn(Add3(1))
  end.
  ''';
  Expected = '7 14' + LineEnding + 'a=6' + LineEnding + 'a=7' + LineEnding +
    'b=101' + LineEnding + '4' + LineEnding + '11' + LineEnding;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, Expected, 0);
  AssertLeakFreeOnAll(Src, 'b=101');
end;

procedure TE2EAnonMethodTests.TestRun_LoopCapture_SharesEnv_ByReference;
const
  { The documented Delphi-compatible trap: one env per FRAME, so all three
    closures share the same 'I' and print its post-loop value 3.  Phase 4
    (block-scoped environments) adds the fresh-binding idiom. }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
  procedure Run;
  var
    A: TProc;
    B: TProc;
    C: TProc;
    I: Int;
  begin
    for I := 0 to 2 do
    begin
      if I = 0 then A := procedure begin WriteLn(I) end;
      if I = 1 then B := procedure begin WriteLn(I) end;
      if I = 2 then C := procedure begin WriteLn(I) end
    end;
    A();
    B();
    C()
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '3' + LineEnding + '3' + LineEnding + '3' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CapturedParam_InitialValueCopied;
const
  { A captured VALUE parameter: its incoming value must be copied into the
    env field at frame entry before any closure runs. }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
  procedure Run(Base: Int);
  var
    V: TProc;
  begin
    V := procedure
    begin
      Base := Base + 2;
      WriteLn(Base)
    end;
    V()
  end;
  begin
    Run(40)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_FunctionLiteral_CapturesAccumulator;
const Src =
  '''
  program P;
  type
    TStep = reference to function(AInc: Int): Int;
  procedure Run;
  var
    Acc: Int;
    Step: TStep;
  begin
    Acc := 0;
    Step := function(AInc: Int): Int
    begin
      Acc := Acc + AInc;
      Result := Acc
    end;
    WriteLn(Step(20));
    WriteLn(Step(22))
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '20' + LineEnding + '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CapturedString_Concat;
const
  { A captured ARC-managed string: env field must go through the string
    retain/release store path, and the env cleanup must release it. }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
  procedure Run;
  var
    Prefix: string;
    V: TProc;
  begin
    Prefix := 'item-';
    V := procedure
    begin
      Prefix := Prefix + '42';
      WriteLn(Prefix)
    end;
    V()
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'item-42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_RaiseThroughFinally_InClosureBody;
const
  { A raise inside the closure body must run the body's finally block and
    propagate to the invoker's except handler (design doc, Closures and
    exceptions). }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
    Exception = class
    private
      FMessage: string;
    public
      constructor Create(AMsg: string);
      property Message: string read FMessage;
    end;
  constructor Exception.Create(AMsg: string);
  begin
    FMessage := AMsg;
  end;
  procedure Run;
  var
    Flag: Int;
    V: TProc;
  begin
    Flag := 0;
    V := procedure
    begin
      try
        raise Exception.Create('boom')
      finally
        Flag := Flag + 1
      end
    end;
    try
      V()
    except
      on E: Exception do WriteLn('caught ', E.Message)
    end;
    WriteLn(Flag)
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'caught boom' + LineEnding + '1' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_MethodLiteral_CapturesLocalAndSelf;
const
  { A literal inside an instance method: implicit member access (FCount)
    goes through the captured Self; the method local Step is env-promoted. }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
    TCounter = class
      FCount: Int;
      procedure Bump;
    end;
  procedure TCounter.Bump;
  var
    Step: Int;
    V: TProc;
  begin
    Step := 40;
    V := procedure
    begin
      FCount := FCount + Step + 2
    end;
    V()
  end;
  var C: TCounter;
  begin
    C := TCounter.Create();
    C.Bump();
    WriteLn(C.FCount)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_MethodLiteral_ExplicitSelfCall;
const
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
    TGreeter = class
      FName: string;
      procedure Say;
      procedure Run;
    end;
  procedure TGreeter.Say;
  begin
    WriteLn('hello ', FName)
  end;
  procedure TGreeter.Run;
  var
    V: TProc;
  begin
    V := procedure
    begin
      Self.Say()
    end;
    V()
  end;
  var G: TGreeter;
  begin
    G := TGreeter.Create();
    G.FName := 'world';
    G.Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'hello world' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_MethodLiteral_EscapesMethodFrame;
const
  { The closure escapes the method frame via a global; the env's strong Self
    reference keeps the receiver alive and members readable after Wire
    returned. }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
    TBox = class
      FValue: Int;
      procedure Wire;
    end;
  var
    G: TProc;
  procedure TBox.Wire;
  begin
    G := procedure
    begin
      WriteLn(FValue)
    end
  end;
  var B: TBox;
  begin
    B := TBox.Create();
    B.FValue := 42;
    B.Wire();
    G()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_MethodPtrCoercion_DispatchesWithReceiver;
const
  Src =
  '''
  program P;
  type
    TShow = reference to procedure(AValue: Int);
    TScaler = class
      FFactor: Int;
      procedure Show(AValue: Int);
    end;
  procedure TScaler.Show(AValue: Int);
  begin
    WriteLn(AValue * FFactor)
  end;
  var
    S: TScaler;
    V: TShow;
  begin
    S := TScaler.Create();
    S.FFactor := 2;
    V := @S.Show;
    V(21)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_MethodPtr_OnVarAndOutParamReceiver;
const
  Src = '''
  program P;
  type
    TSend = procedure(const S: string) of object;
    TCap = class
      Tag: Int;
      procedure Send(const S: string);
      procedure Shout(const S: string); virtual;
    end;
    THolder = class
      FSend: TSend;
    end;
  procedure TCap.Send(const S: string);
  begin
    WriteLn(S, ' ', Tag)
  end;
  procedure TCap.Shout(const S: string);
  begin
    WriteLn(S, '! ', Tag)
  end;
  procedure ViaOut(out C: TCap; out M: TSend);
  begin
    C := TCap.Create();
    C.Tag := 42;
    M := @C.Send
  end;
  procedure ViaVar(var C: TCap; H: THolder);
  var
    Arr: array[0..0] of TSend;
  begin
    H.FSend := @C.Shout;
    Arr[0] := @C.Send;
    Arr[0]('element')
  end;
  procedure ViaCapture(var C: TCap);
    procedure Inner;
    var
      M: TSend;
    begin
      M := @C.Send;
      M('captured')
    end;
  begin
    Inner()
  end;
  procedure Take(M: TSend);
  begin
    M('argument')
  end;
  procedure ViaArg(var C: TCap);
  begin
    Take(@C.Send)
  end;
  var
    C: TCap;
    M: TSend;
    H: THolder;
  begin
    ViaOut(C, M);
    M('out');
    C.Tag := 7;
    H := THolder.Create();
    ViaVar(C, H);
    H.FSend('field');
    ViaCapture(C);
    ViaArg(C)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'out 42' + LineEnding + 'element 7' + LineEnding +
    'field! 7' + LineEnding + 'captured 7' + LineEnding + 'argument 7' +
    LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_MethodPtrCoercion_VirtualDispatch;
const
  { @Obj.M on a virtual method must capture the DYNAMIC override, matching a
    direct Obj.M() call (same rule as method-pointer assignment). }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
    TBase = class
      procedure Speak; virtual;
    end;
    TLoud = class(TBase)
      procedure Speak; override;
    end;
  procedure TBase.Speak;
  begin
    WriteLn('base')
  end;
  procedure TLoud.Speak;
  begin
    WriteLn('LOUD')
  end;
  var
    B: TBase;
    V: TProc;
  begin
    B := TLoud.Create();
    V := @B.Speak;
    V()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'LOUD' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_BlockVar_BasicScopeAndInit;
const
  Src =
  '''
  program P;
  procedure Run;
  begin
    begin
      var X: Int := 40;
      X := X + 2;
      WriteLn(X)
    end
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_BlockVar_InitRunsPerIteration;
const
  { The declaration statement re-initialises on every execution — each
    iteration starts from 10, so the accumulating += prints 11 three times. }
  Src =
  '''
  program P;
  procedure Run;
  var
    I: Int;
  begin
    for I := 0 to 2 do
    begin
      var Acc: Int := 10;
      Acc := Acc + 1;
      WriteLn(Acc)
    end
  end;
  begin
    Run()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '11' + LineEnding + '11' + LineEnding + '11' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_BlockVar_LoopSnapshotIdiom_012;
const
  { THE Phase-4 headline (design doc, Capture): a block-scoped var inside
    the loop body is a fresh binding per iteration — each closure gets its
    own environment, so the stored closures print 0, 1, 2. }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
  var
    A: TProc;
    B: TProc;
    C: TProc;
  procedure Run;
  var
    I: Int;
  begin
    for I := 0 to 2 do
    begin
      var Snapshot: Int := I;
      if I = 0 then A := procedure begin WriteLn(Snapshot) end;
      if I = 1 then B := procedure begin WriteLn(Snapshot) end;
      if I = 2 then C := procedure begin WriteLn(Snapshot) end
    end
  end;
  begin
    Run();
    A();
    B();
    C()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '0' + LineEnding + '1' + LineEnding + '2' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_LoopCapture_RoutineVar_Still333;
const
  { Capturing the ROUTINE-level loop variable still shares one env — the
    documented Delphi-compatible behaviour is unchanged by Phase 4. }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
  var
    A: TProc;
    B: TProc;
  procedure Run;
  var
    I: Int;
  begin
    for I := 0 to 2 do
    begin
      if I = 0 then A := procedure begin WriteLn(I) end;
      if I = 1 then B := procedure begin WriteLn(I) end
    end
  end;
  begin
    Run();
    A();
    B()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '3' + LineEnding + '3' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_WeakSelf_ReadsNilAfterReceiverDies;
const
  { [Weak Self]: the env's Self slot is registered in the weak table and
    auto-nil'd when the receiver dies — the closure observes nil instead of
    a dangling pointer (same contract as a [Weak] field). }
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
    TBox = class
      FValue: Int;
      procedure Wire;
    end;
  var
    G: TProc;
  procedure TBox.Wire;
  begin
    G := procedure [Weak Self]
    begin
      if Self = nil then
        WriteLn('gone')
      else
        WriteLn(FValue)
    end
  end;
  procedure Run;
  var
    B: TBox;
  begin
    B := TBox.Create();
    B.FValue := 42;
    B.Wire();
    G()
  end;
  begin
    Run();
    G()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding + 'gone' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_WeakSelf_WorksWhileReceiverAlive;
const
  Src =
  '''
  program P;
  type
    TProc = reference to procedure;
    TCounter = class
      FCount: Int;
      procedure Wire;
    end;
  var
    G: TProc;
    C: TCounter;
  procedure TCounter.Wire;
  begin
    G := procedure [Weak Self]
    begin
      FCount := FCount + 21;
      WriteLn(FCount)
    end
  end;
  begin
    C := TCounter.Create();
    C.Wire();
    G();
    G()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '21' + LineEnding + '42' + LineEnding, 0);
end;

{ BUG-20261022-anon-calls-nested-routine: an anonymous method calls the
  nested routines in scope where it is written -- capture-free and
  capturing ones, from a closure that outlives its routine, one with a var
  parameter, a nested routine of a METHOD (arm64 linked a bare '_Scaled'),
  and through '@Nested' adapters. }
procedure TE2EAnonMethodTests.TestRun_AnonMethod_CallsNestedRoutines;
const Src = '''
    program P;
    type
      TF = reference to function(X: Int32): Int32;
      TBox = class
        V: Int32;
        function Make: TF;
      end;

    procedure Outer;
    var
      R: TF;
      K: Int32;
      function Twice(X: Int32): Int32;
      begin
        Result := X * 2
      end;
      function AddK(X: Int32): Int32;
      begin
        Result := X + K
      end;
    begin
      K := 100;
      R := function(X: Int32): Int32
           begin
             Result := Twice(X) + 1
           end;
      WriteLn(R(20));
      R := function(X: Int32): Int32
           begin
             Result := AddK(X)
           end;
      K := High(Int32) - 5;
      WriteLn(R(5))
    end;

    function MakeAdder(Base: Int32): TF;
    var
      Count: Int32;
      function Step(X: Int32): Int32;
      begin
        Count := Count + 1;
        Result := X + Base + Count
      end;
      procedure Bump(var N: Int32);
      begin
        N := N * 10
      end;
    begin
      Count := 0;
      Result := function(X: Int32): Int32
                var T: Int32;
                begin
                  T := X;
                  Bump(T);
                  Result := Step(T)
                end
    end;

    function TBox.Make: TF;
      function Scaled(X: Int32): Int32;
      begin
        Result := X * V
      end;
    begin
      Result := function(X: Int32): Int32
                begin
                  Result := Scaled(X) + 1
                end
    end;

    function Adapt(K: Int32): TF;
      function AddK(X: Int32): Int32;
      begin
        Result := X + K
      end;
      function Twice(X: Int32): Int32;
      begin
        Result := X * 2
      end;
    var R: TF;
    begin
      R := @Twice;
      WriteLn(R(21));
      Result := @AddK
    end;

    var F: TF; B: TBox;
    begin
      Outer();
      F := MakeAdder(100);
      WriteLn(F(1), ' ', F(2));
      B := TBox.Create();
      B.V := 3;
      F := B.Make();
      B.V := 4;
      WriteLn(F(5));
      F := Adapt(1000);
      WriteLn(F(5))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '41' + LineEnding + '2147483647' + LineEnding + '111 122' + LineEnding +
    '21' + LineEnding + '42' + LineEnding + '1005' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineAddr_PlainRunsCapturingRejected;
const
  SrcOk = '''
    program P;
    type
      TF = function(X: Int): Int;
    procedure Apply(F: TF; X: Int);
    begin
      WriteLn(F(X))
    end;
    procedure Outer();
      function Twice(X: Int): Int;
      begin
        Result := X * 2
      end;
    var Fn: TF;
    begin
      Fn := @Twice;
      WriteLn(Fn(21));
      Apply(@Twice, 50)
    end;
    begin
      Outer()
    end.
    ''';
  SrcCapture = '''
    program P;
    type
      TP = procedure;
    procedure Outer();
    var V: Int;
      procedure Inner();
      begin
        WriteLn(V)
      end;
    var Pr: TP;
    begin
      V := 42;
      Pr := @Inner;
      Pr()
    end;
    begin
      Outer()
    end.
    ''';
var
  BinFile, ToolOut: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcOk, '42' + LineEnding + '100' + LineEnding, 0);
  AssertTrue('@Inner of a capturing nested routine is rejected',
    CompileNativeCLI(SrcCapture, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('explains the capture: ' + ToolOut,
    Pos('''Inner'' uses variables of its enclosing routine', ToolOut) >= 0);
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutine_StackArgsCall_CapturedReceivers;
const Src =
  '''
  program P;
  type
    TP = class
      N: Int;
      procedure C6(A, B, C, D, E, F: Int);
      function F6(A, B, C, D, E, F: Int): Int;
      procedure V6(A, B, C, D, E, F: Int); virtual;
    end;
    TR = record
      N: Int;
      procedure R6(A, B, C, D, E, F: Int);
      function G6(A, B, C, D, E, F: Int): Int;
    end;
    TProc = reference to procedure;
  procedure TP.C6(A, B, C, D, E, F: Int);
  begin
    WriteLn('C6 ', N + A + B + C + D + E + F)
  end;
  function TP.F6(A, B, C, D, E, F: Int): Int;
  begin
    Result := N + A + B + C + D + E + F
  end;
  procedure TP.V6(A, B, C, D, E, F: Int);
  begin
    WriteLn('V6 ', N + A + B + C + D + E + F)
  end;
  procedure TR.R6(A, B, C, D, E, F: Int);
  begin
    WriteLn('R6 ', N + A + B + C + D + E + F)
  end;
  function TR.G6(A, B, C, D, E, F: Int): Int;
  begin
    Result := N + A + B + C + D + E + F
  end;
  procedure Outer(var VP: TP; var VR: TR);
  var
    Obj: TP;
    R: TR;
    Q: TProc;
    procedure Inner();
    begin
      Obj.C6(1, 2, 3, 4, 5, 6);
      WriteLn('F6 ', Obj.F6(1, 2, 3, 4, 5, 6));
      Obj.V6(1, 2, 3, 4, 5, 6);
      R.R6(1, 2, 3, 4, 5, 6);
      WriteLn('G6 ', R.G6(1, 2, 3, 4, 5, 6));
      VP.C6(1, 2, 3, 4, 5, 6);
      WriteLn('VF6 ', VP.F6(1, 2, 3, 4, 5, 6));
      VR.R6(1, 2, 3, 4, 5, 6);
      WriteLn('VG6 ', VR.G6(1, 2, 3, 4, 5, 6))
    end;
  begin
    Obj := TP.Create();
    Obj.N := 100;
    R.N := 200;
    Inner();
    Q := procedure
      begin
        Obj.C6(2, 2, 3, 4, 5, 6);
        WriteLn('QF6 ', Obj.F6(2, 2, 3, 4, 5, 6))
      end;
    Q()
  end;
  var
    GP: TP;
    GR: TR;
  begin
    GP := TP.Create();
    GP.N := 300;
    GR.N := 400;
    Outer(GP, GR)
  end.
  ''';
begin
  AssertRunsOnAll(Src,
    'C6 121' + LineEnding + 'F6 121' + LineEnding + 'V6 121' + LineEnding +
    'R6 221' + LineEnding + 'G6 221' + LineEnding + 'C6 321' + LineEnding +
    'VF6 321' + LineEnding + 'R6 421' + LineEnding + 'VG6 421' + LineEnding +
    'C6 122' + LineEnding + 'QF6 122' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_GenericBody_ClosureNamesTypeParam;
const Src =
  '''
  program P;
  type
    TP = reference to procedure;
    TB<T> = class
      function Step(): TP;
    end;
  function TB<T>.Step(): TP;
  begin
    Result := procedure()
      var
        X: T;
      begin
        WriteLn(SizeOf(X), ' ', SizeOf(T))
      end
  end;
  var
    B8: TB<Int64>;
    B2: TB<Int16>;
    Q: TP;
  begin
    B8 := TB<Int64>.Create();
    Q := B8.Step();
    Q();
    B2 := TB<Int16>.Create();
    Q := B2.Step();
    Q()
  end.
  ''';
begin
  AssertRunsOnAll(Src, '8 8' + LineEnding + '2 2' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineInMethod_CapturesLocal;
const Src =
  '''
  program P;
  type
    TC = class
      procedure M();
    end;
  procedure TC.M();
  var X: Int;
    procedure Inner(K: Int);
    begin
      WriteLn(X + K)
    end;
  begin
    X := 40;
    Inner(2)
  end;
  var C: TC;
  begin
    C := TC.Create();
    C.M()
  end.
  ''';
begin
  AssertRunsOnAll(Src, '42' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineInMethod_ExplicitSelf;
const Src =
  '''
  program P;
  type
    TC = class
      FVal: Int;
      procedure Bump();
      procedure M();
    end;
  procedure TC.Bump();
  begin
    FVal := FVal + 1
  end;
  procedure TC.M();
    procedure Inner();
    begin
      Self.FVal := Self.FVal + 10;
      Self.Bump()
    end;
  begin
    Inner();
    Inner();
    WriteLn(FVal)
  end;
  var C: TC;
  begin
    C := TC.Create();
    C.FVal := 5;
    C.M()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '27' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineInMethod_ImplicitSelf;
const Src =
  '''
  program P;
  type
    TC = class
      FVal: Int;
      FName: string;
      function Suffix(): string;
      procedure M();
    end;
  function TC.Suffix(): string;
  begin
    Result := '!'
  end;
  procedure TC.M();
  var K: Int;
    procedure Inner();
    begin
      FVal := FVal + K;
      FName := FName + Suffix()
    end;
  begin
    K := 3;
    Inner();
    Inner();
    WriteLn(FName, FVal)
  end;
  var C: TC;
  begin
    C := TC.Create();
    C.FVal := 1;
    C.FName := 'ok';
    C.M()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'ok!!7' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineInMethod_SelfInRecordMethod;
const Src =
  '''
  program P;
  type
    TR = record
      X: Int;
      procedure M();
    end;
  procedure TR.M();
    procedure Inner();
    begin
      Self.X := Self.X + 20;
      X := X + 1
    end;
  begin
    Inner();
    WriteLn(X)
  end;
  var R: TR;
  begin
    R.X := 4;
    R.M();
    WriteLn(R.X)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '25' + LineEnding + '25' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineInMethod_SelfVirtualDispatch;
const Src =
  '''
  program P;
  type
    TBase = class
      function Tag(): string; virtual;
      procedure M();
    end;
    TSub = class(TBase)
      function Tag(): string; override;
    end;
  function TBase.Tag(): string;
  begin
    Result := 'base'
  end;
  function TSub.Tag(): string;
  begin
    Result := 'sub'
  end;
  procedure TBase.M();
    procedure Inner();
    begin
      WriteLn(Self.Tag())
    end;
  begin
    Inner()
  end;
  var B: TBase;
  begin
    B := TSub.Create();
    B.M()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'sub' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineInMethod_InheritedCall;
const Src =
  '''
  program P;
  type
    TBase = class
      FVal: Int;
      function Tag(): string; virtual;
      procedure Bump();
    end;
    TSub = class(TBase)
      function Tag(): string; override;
      procedure M();
    end;
  function TBase.Tag(): string;
  begin
    Result := 'base' + IntToStr(FVal)
  end;
  procedure TBase.Bump();
  begin
    FVal := FVal + 1
  end;
  function TSub.Tag(): string;
  begin
    Result := 'sub'
  end;
  procedure TSub.M();
    procedure Inner();
    begin
      inherited Bump();
      WriteLn(inherited Tag())
    end;
  begin
    Inner()
  end;
  var S: TSub;
  begin
    S := TSub.Create();
    S.FVal := 4;
    S.M()
  end.
  ''';
begin
  { 'inherited' inside a nested routine dispatches on the captured Self —
    the capture walker must register it (statement AND expression forms). }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'base5' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineInMethod_ExprCallCapture;
const Src =
  '''
  program P;
  type
    TC = class
      FVal: Int;
      procedure M();
    end;
  procedure TC.M();
  var X: Int;
    function GetVal(): Int;
    var I: Int;
    begin
      Result := 0;
      I := 0;
      while I < 2 do
      begin
        Result := Result + Self.FVal;
        I := I + 1
      end
    end;
  begin
    X := GetVal() + 2;
    WriteLn(X)
  end;
  var C: TC;
  begin
    C := TC.Create();
    C.FVal := 20;
    C.M()
  end.
  ''';
begin
  { Expression-position call to a NON-INLINABLE (loop body) nested function
    that captures Self — the QBE TFuncCallExpr path must prepend the hidden
    capture args just like statement calls do. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineInMethod_BlockVarInitFromSelf;
const Src =
  '''
  program P;
  type
    TC = class
      FVal: Int;
      procedure M();
    end;
  procedure TC.M();
    procedure Inner();
    begin
      var K: Int := Self.FVal + 1;
      WriteLn(K)
    end;
  begin
    Inner()
  end;
  var C: TC;
  begin
    C := TC.Create();
    C.FVal := 8;
    C.M()
  end.
  ''';
begin
  { Block-scoped 'var K := <expr referencing Self>' inside a nested routine:
    the capture walker must descend the synthesised initialiser assignment. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '9' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_MethodReturnsClosure_FatReturnABI;
const Src =
  '''
  program P;
  type
    TGetter = reference to function(): string;
    TBox = class
      FVal: string;
      function Make(): TGetter;
      begin
        Result := function(): string
          begin
            Result := FVal
          end;
      end;
    end;
  var
    B: TBox;
    G: TGetter;
  begin
    B := TBox.Create();
    B.FVal := 'x' + 'y';
    G := B.Make();
    B := nil;
    WriteLn(G())
  end.
  ''';
begin
  AssertRunsOnAll(Src, 'xy' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_GenericRefAlias_ClosureAtInteger;
const Src =
  '''
  program P;
  type
    TGetter<T> = reference to function(): T;
    TBox<T> = class
      FVal: T;
      function Make(): TGetter<T>;
      begin
        Result := function(): T
          begin
            Result := FVal
          end;
      end;
    end;
  var
    B: TBox<Int>;
    G: TGetter<Int>;
  begin
    B := TBox<Int>.Create();
    B.FVal := 41;
    G := B.Make();
    WriteLn(G() + 1)
  end.
  ''';
begin
  AssertRunsOnAll(Src, '42' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_GenericRefAlias_ClosureAtString;
const Src =
  '''
  program P;
  type
    TGetter<T> = reference to function(): T;
    TBox<T> = class
      FVal: T;
      function Make(): TGetter<T>;
      begin
        Result := function(): T
          begin
            Result := FVal
          end;
      end;
    end;
  var
    B: TBox<string>;
    G: TGetter<string>;
  begin
    B := TBox<string>.Create();
    B.FVal := 'mono' + 'morphised';
    G := B.Make();
    B := nil;
    WriteLn(G())
  end.
  ''';
begin
  { The string instance's env holds a managed T — the closure must keep the
    value alive after the box itself is released. }
  AssertRunsOnAll(Src, 'monomorphised' + LineEnding, 0)
end;

procedure TE2EAnonMethodTests.TestRun_GenericBody_CapturesTTypedLocal;
const Src =
  '''
  program P;
  type
    TGetter<T> = reference to function(): T;
    TDup<T> = class
      function Snapshot(AVal: T): TGetter<T>;
      var Copy: T;
      begin
        Copy := AVal;
        Result := function(): T
          begin
            Result := Copy
          end;
      end;
    end;
  var
    DI: TDup<Int>;
    DS: TDup<string>;
    GI: TGetter<Int>;
    GS: TGetter<string>;
  begin
    DI := TDup<Int>.Create();
    DS := TDup<string>.Create();
    GI := DI.Snapshot(7);
    GS := DS.Snapshot('seven');
    WriteLn(GI());
    WriteLn(GS())
  end.
  ''';
begin
  { A T-typed LOCAL captured inside a generic method body: the env field is
    typed T and monomorphised per instantiation (value at Integer, managed
    at string). }
  AssertRunsOnAll(Src, '7' + LineEnding + 'seven' + LineEnding, 0)
end;


procedure TE2EAnonMethodTests.TestRun_CaptureFreeClosure_PassedAndCalled;
const
  Src = '''
    program P;
    type TIntFn = reference to function(x: Int): Int;
    function Apply(P: TIntFn; v: Int): Int;
    begin
      Result := P(v)
    end;
    begin
      WriteLn(Apply(function(x: Int): Int begin Result := x * 2 end, 5))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '10' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Closure_OwnedTransientStringArg;
const
  Src = '''
    program P;
    type TStrFn = reference to function(s: string): Int;
    function MakeStr: string; begin Result := 'hello' end;
    function Apply(P: TStrFn): Int;
    begin
      Result := P(MakeStr())
    end;
    begin
      WriteLn(Apply(function(s: string): Int begin Result := Length(s) end))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '5' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Closure_StatementPositionCall;
const
  Src = '''
    program P;
    type TProc = reference to procedure(x: Int);
    procedure Run(P: TProc; v: Int);
    begin
      P(v)
    end;
    begin
      Run(procedure(x: Int) begin WriteLn(x) end, 42)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureInRecordField_DirectCall;
const
  { The exact bug repro: a capturing closure in a record field, called
    directly.  The G := R.F; G() form is asserted alongside it so a
    regression that breaks only the direct form is unambiguous. }
  Src = '''
    program P;
    type
      TFn = reference to procedure;
      TR = record F: TFn; end;
    var
      S: string;
      R: TR;
      G: TFn;
    begin
      S := 'hello';
      R.F := procedure begin WriteLn(S) end;
      G := R.F;
      G();
      R.F()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'hello' + LineEnding + 'hello' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureInRecordField_NonZeroOffset;
const
  { Offset 0 is the easy case (the slot address IS the record address).
    A field behind a leading member exercises the 'add Offset' arm too. }
  Src = '''
    program P;
    type
      TFn = reference to procedure;
      TR = record
        Pad: Int;
        F: TFn;
      end;
    var
      S: string;
      R: TR;
    begin
      S := 'world';
      R.Pad := 7;
      R.F := procedure begin WriteLn(S) end;
      R.F();
      WriteLn(R.Pad)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'world' + LineEnding + '7' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureInRecordField_WithArgs;
const
  { Arguments must still land in the right registers once the env is
    threaded as the hidden first argument. }
  Src = '''
    program P;
    type
      TFn = reference to procedure(A: Int; B: Int);
      TR = record F: TFn; end;
    var
      Base: Int;
      R: TR;
    begin
      Base := 100;
      R.F := procedure(A: Int; B: Int)
             begin WriteLn(Base + A + B) end;
      R.F(20, 3)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '123' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureInRecordField_VarParamReceiver;
const
  { A var-param record receiver: the slot holds the caller's ADDRESS, so
    the field slot is one dereference further than a plain local. }
  Src = '''
    program P;
    type
      TFn = reference to procedure;
      TR = record F: TFn; end;
    procedure Run(var R: TR);
    begin
      R.F()
    end;
    var
      S: string;
      Rec: TR;
    begin
      S := 'viavar';
      Rec.F := procedure begin WriteLn(S) end;
      Run(Rec)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'viavar' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureInRecordField_LocalRecord;
const
  { A record LOCAL rather than a global: VarOperand addresses a frame slot,
    so the leaq/address form must be right for locals too. }
  Src = '''
    program P;
    type
      TFn = reference to procedure;
      TR = record F: TFn; end;
    procedure Run;
    var
      S: string;
      R: TR;
    begin
      S := 'localrec';
      R.F := procedure begin WriteLn(S) end;
      R.F()
    end;
    begin
      Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'localrec' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureInRecordField_NestedRecord;
const
  { A chained record base (Outer.Inner.F()) goes through the ObjExpr
    receiver path rather than the bare-name path. }
  Src = '''
    program P;
    type
      TFn = reference to procedure;
      TInner = record F: TFn; end;
      TOuter = record Inner: TInner; end;
    var
      S: string;
      O: TOuter;
    begin
      S := 'nested';
      O.Inner.F := procedure begin WriteLn(S) end;
      O.Inner.F()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'nested' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ProcFieldInRecord_ThroughPointer;
const
  Src = '''
    program P;
    type
      TShow = procedure(N: Int);
      TFn = reference to function(N: Int): Int;
      TRec = record Tag: Int; Show: TShow; Fn: TFn; end;
      PRec = ^TRec;
    procedure ShowIt(N: Int); begin WriteLn('show ', N) end;
    var
      R: TRec;
      Ptr: PRec;
      K: Int;
    begin
      K := 10;
      R.Tag := 3;
      R.Show := @ShowIt;
      R.Fn := function(N: Int): Int begin Result := N + K end;
      Ptr := @R;
      Ptr^.Show(Ptr^.Tag);
      WriteLn('fn ', Ptr^.Fn(5))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'show 3' + LineEnding + 'fn 15' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ForInOverClosureList;
const
  Src = '''
    program P;
    uses Generics.Collections;
    type
      TProc = reference to procedure;
      TFn = reference to function(N: Int): Int;
    procedure Run(K: Int);
    var
      L: TList<TProc>;
      F: TList<TFn>;
      Pr: TProc;
      Fn: TFn;
    begin
      L := TList<TProc>.Create();
      L.Add(procedure begin WriteLn('a') end);
      L.Add(procedure begin WriteLn('b ', K) end);
      for Pr in L do
        Pr();
      F := TList<TFn>.Create();
      F.Add(function(N: Int): Int begin Result := N + K end);
      F.Add(function(N: Int): Int begin Result := N * K end);
      for Fn in F do
        WriteLn(Fn(3))
    end;
    begin
      Run(10)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'a' + LineEnding + 'b 10' + LineEnding + '13' + LineEnding +
    '30' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_NestedLiteral_ImplicitMembers;
const
  Src = '''
    program P;
    type
      TProc = reference to procedure;
      THolder = class
        FName: string;
        FCount: Int;
        procedure Greet();
        procedure Run();
      end;
    procedure THolder.Greet(); begin WriteLn('greet ', FName, ' ', FCount) end;
    procedure THolder.Run();
    var Outer: TProc;
    begin
      Outer := procedure
        var Inner: TProc;
        begin
          Inner := procedure
            begin
              FCount := FCount + 2;
              WriteLn('inner ', FName);
              Greet()
            end;
          Inner()
        end;
      Outer()
    end;
    var H: THolder;
    begin
      H := THolder.Create();
      H.FName := 'x';
      H.Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'inner x' + LineEnding + 'greet x 2' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_RecordCopy_ClosureField_EnvSurvivesCopy;
const
  Src = '''
    program P;
    type
      TFn = reference to procedure;
      TR = record
        Tag: Int;
        F: TFn;
      end;
    var
      S: string;
      A: TR;
      B: TR;
    function Make(const Msg: string): TR;
    begin
      Result.Tag := 7;
      Result.F := procedure begin WriteLn(Msg) end;
    end;
    begin
      S := 'env-alive';
      A := Make(S);
      WriteLn(A.Tag);
      A.F();
      B := A;
      B.F();
      A.F();
      WriteLn('done')
    end.
    ''';
begin
  { Make() returns the record (the sret/register-return path), then B := A
    copies it (the whole-record copy path).  Invoking through BOTH copies
    after the copy proves the env was retained, and reaching 'done' with exit
    0 proves it was not over-released.  Before the fix the QBE build printed
    'env-alive' once and segfaulted here. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '7' + LineEnding +
    'env-alive' + LineEnding +
    'env-alive' + LineEnding +
    'env-alive' + LineEnding +
    'done' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ByValRecordParam_ClosureFieldCall;
const
  Src = '''
    program P;
    type
      TFn = reference to procedure;
      TR = record
        Tag: Int;
        F: TFn;
      end;
    var
      S: string;
      A: TR;
    procedure Take(V: TR);
    begin
      WriteLn('tag=', V.Tag);
      V.F()
    end;
    begin
      S := 'env-alive';
      A.Tag := 7;
      A.F := procedure begin WriteLn(S) end;
      Take(A);
      WriteLn('done')
    end.
    ''';
begin
  { V.Tag reads correctly (the field-access path already used the full
    by-ref predicate) while V.F() segfaulted — the asymmetry inside a single
    function is the tell. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'tag=7' + LineEnding +
    'env-alive' + LineEnding +
    'done' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ByValRecordParam_RecordMethodCall;
const
  Src = '''
    program P;
    type
      TR = record
        Tag: Int;
        procedure Show();
      end;
    procedure TR.Show();
    begin
      WriteLn('Show tag=', Tag)
    end;
    procedure Take(V: TR);
    begin
      V.Show()
    end;
    var
      A: TR;
    begin
      A.Tag := 7;
      Take(A);
      WriteLn('done')
    end.
    ''';
begin
  { Worse than the closure crash: this exited 0 and printed a garbage Tag,
    so nothing flagged it.  Self was the parameter SLOT's address, so the
    method read adjacent stack memory. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'Show tag=7' + LineEnding +
    'done' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ImplicitSelfRefField_Call;
const
  Src = '''
    program P;
    type
      TSel = reference to function(N: Int): Int;
      TRun = reference to procedure(N: Int);
      TApply = reference to function(N: Int; F: TSel): Int;
      TBox = class
      public
        FBase: Int;
        FRun: TRun;
        FApply: TApply;
        procedure Drv();
      end;
    procedure TBox.Drv();
    begin
      FRun(1);                          { stmt, value arg }
      WriteLn(FApply(2, function(X: Int): Int
        begin
          Result := X + FBase
        end))                           { expr, closure arg }
    end;
    var
      B: TBox;
      K: Int;
    begin
      K := 100;
      B := TBox.Create();
      B.FBase := 40;
      B.FRun := procedure(N: Int)
        begin
          WriteLn(N + K)
        end;
      B.FApply := function(N: Int; F: TSel): Int
        begin
          Result := F(N) + K
        end;
      B.Drv();
      B.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '101' + LineEnding +
    '142' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_MethodPtrClosureVar_VarAndDoubleArgs;
const
  Src = '''
    program P;
    type
      TBump = procedure(var N: Int) of object;
      TScale = function(X: Float64; K: Int): Float64 of object;
      TRefBump = reference to procedure(var N: Int);
      TC = class
      public
        procedure Bump(var N: Int);
        function Scale(X: Float64; K: Int): Float64;
      end;
    procedure TC.Bump(var N: Int);
    begin
      N := N + 10
    end;
    function TC.Scale(X: Float64; K: Int): Float64;
    begin
      Result := X * K
    end;
    var
      O: TC;
      B: TBump;
      S: TScale;
      R: TRefBump;
      N: Int;
    begin
      O := TC.Create();
      B := @O.Bump;
      S := @O.Scale;
      N := 1;
      B(N);                             { var through 'of object' }
      WriteLn(N);
      WriteLn(Trunc(S(1.5, 4) * 100));  { Double through 'of object' }
      R := procedure(var M: Int)
        begin
          M := M * 3
        end;
      R(N);                             { var through 'reference to' }
      WriteLn(N);
      R := nil;
      O.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '11' + LineEnding +
    '600' + LineEnding +
    '33' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CaptureFreeLiteral_AssignAndCall;
const
  Src =
    '''
    program P;
    type
      TIntProc = reference to procedure(AValue: Int);
    var
      V: TIntProc;
    begin
      V := procedure(AValue: Int)
      begin
        WriteLn(AValue * 2)
      end;
      V(21)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '42' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_FunctionLiteral_ReturnsValue;
const
  Src =
    '''
    program P;
    type
      TAdd = reference to function(const A, B: Int): Int;
    var
      F: TAdd;
    begin
      F := function(const A, B: Int): Int
      begin
        Result := A + B
      end;
      WriteLn(F(19, 23))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '42' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_AdapterFromPlainRoutine;
const
  Src =
    '''
    program P;
    type
      TIntProc = reference to procedure(AValue: Int);
    procedure Show(AValue: Int);
    begin
      WriteLn(AValue + 1)
    end;
    var
      V: TIntProc;
    begin
      V := @Show;
      V(41)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '42' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_NilClosure_Assignable;
const
  Src =
    '''
    program P;
    type
      TProc = reference to procedure;
    var
      V: TProc;
    begin
      V := procedure
      begin
        WriteLn('lived')
      end;
      V();
      V := nil;
      WriteLn('done')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'lived' + #10 + 'done' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_ExprBody_MultiParam_Captures;
const
  Src =
    '''
    program P;
    type
      TAdd = reference to function(A, B: Int): Int;
    var
      F: TAdd;
      Base: Int;
    begin
      Base := 40;
      F := (A, B) -> A + B + Base;
      WriteLn(F(1, 1))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '42' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_SingleIdent_ProcedureTarget;
const
  Src =
    '''
    program P;
    type
      TShow = reference to procedure(N: Int);
    var
      P1: TShow;
    begin
      P1 := N -> WriteLn(N * 2);
      P1(21)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '42' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_BlockBody;
const
  Src =
    '''
    program P;
    type
      TAdd = reference to function(A, B: Int): Int;
    var
      F: TAdd;
    begin
      F := (A, B) -> begin
        Result := A * B
      end;
      WriteLn(F(6, 7))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '42' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_MinusGreaterStaysDistinct;
const
  Src =
    '''
    program P;
    type
      TF = reference to function(A: Int): Int;
    var
      F: TF;
      X: Int;
    begin
      F := (A) -> A - 1;
      X := F(43);
      if X > 41 then
        WriteLn(X)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '42' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_ArgPosition_Standalone;
const
  Src =
    '''
    program P;
    type
      TSel = reference to function(N: Int): Int;
    function Twice(N: Int; F: TSel): Int;
    begin
      Result := F(F(N))
    end;
    begin
      WriteLn(Twice(10, X -> X + 6))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '22' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_ArgPosition_MethodWithCapture;
const
  Src =
    '''
    program P;
    type
      TPred = reference to function(N: Int): Boolean;
      TC = class
        function CountIf(A, B, C: Int; P: TPred): Int;
        begin
          Result := 0;
          if P(A) then Result := Result + 1;
          if P(B) then Result := Result + 1;
          if P(C) then Result := Result + 1
        end;
      end;
    var
      C: TC;
      Limit: Int;
    begin
      C := TC.Create();
      Limit := 10;
      WriteLn(C.CountIf(5, 11, 20, N -> N > Limit))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '2' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_ArgPosition_OverloadByShape;
const
  Src =
    '''
    program P;
    type
      TSel = reference to function(N: Int): Int;
    function Pick(N: Int; V: Int): string; overload;
    begin
      Result := 'int:' + IntToStr(V)
    end;
    function Pick(N: Int; F: TSel): string; overload;
    begin
      Result := 'fn:' + IntToStr(F(N))
    end;
    begin
      WriteLn(Pick(20, 7));
      WriteLn(Pick(20, X -> X * 2 + 2))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'int:7' + #10 + 'fn:42' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_InGenericMethodBody;
const
  Src =
    '''
    program P;
    type
      TPred = reference to function(A: string): Boolean;
      TPredOf<T> = reference to function(A: T): Boolean;
      TBox<T> = class
        V: T;
        function Unused(): Boolean;
        function Used(): Boolean;
        function OfT(): Boolean;
      end;
    function Test(F: TPred): Boolean;
    begin
      Result := F('x')
    end;
    function TBox<T>.Unused(): Boolean;
    begin
      Result := Test((P) -> False)
    end;
    function TBox<T>.Used(): Boolean;
    begin
      Result := Test((P) -> Length(P) = 1)
    end;
    function TBox<T>.OfT(): Boolean;
    var F: TPredOf<T>;
    begin
      F := (X) -> X = V;
      Result := F(V)
    end;
    var B: TBox<string>; C: TBox<Int>;
    begin
      B := TBox<string>.Create();
      B.V := 'q';
      C := TBox<Int>.Create();
      C.V := 7;
      WriteLn(B.Unused(), ' ', B.Used(), ' ', B.OfT(), ' ', C.OfT(), ' ', C.Unused());
      B.Free();
      C.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'False True True True False' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_OverloadByParamType_BodyPicks;
const
  Src =
    '''
    program P;
    type
      TPS = reference to function(S: string): Boolean;
      TPI = reference to function(N: Int): Boolean;
    function Pick(F: TPS): string; overload;
    begin
      if F('ab') then Result := 'str:yes' else Result := 'str:no'
    end;
    function Pick(F: TPI): string; overload;
    begin
      if F(5) then Result := 'int:yes' else Result := 'int:no'
    end;
    begin
      WriteLn(Pick((P) -> Length(P) = 2));
      WriteLn(Pick((P) -> P * 2 > 3));
      WriteLn(Pick((P) -> P + 'x' = 'abx'))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'str:yes' + #10 + 'int:yes' + #10 + 'str:yes' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_MethodOverloadByParamType_BodyPicks;
const
  Src =
    '''
    program Mo;
    type
      TPS = reference to function(S: string): Boolean;
      TPI = reference to function(N: Int): Boolean;
      TC = class
        function Pick(F: TPS): string; overload;
        function Pick(F: TPI): string; overload;
        procedure Go();
      end;
    function TC.Pick(F: TPS): string; begin if F('ab') then Result := 's1' else Result := 's0' end;
    function TC.Pick(F: TPI): string; begin if F(5) then Result := 'i1' else Result := 'i0' end;
    procedure TC.Go();
    var K: Int;
    begin
      K := 4;
      WriteLn(Pick((P) -> P > K));
      WriteLn(Self.Pick((P) -> Length(P) = 2));
    end;
    var C: TC;
    begin C := TC.Create(); C.Go(); C.Free() end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'i1' + #10 + 's1' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_CtorStaticIntfIndirectArgs;
const
  Src =
    '''
    program P;
    type
      TR = reference to function(): string;
      TRProc = reference to procedure(F: TR);
      IUse = interface
        procedure Use(F: TR);
        function Get(F: TR): string;
      end;
      TC = class(TObject, IUse)
        S: string;
        constructor Create(F: TR; const X: string); overload;
        constructor Create(); overload;
        procedure Use(F: TR);
        function Get(F: TR): string; virtual;
        static function SGet(F: TR): string;
      end;
      TCClass = class of TC;
      TD = class(TC)
        constructor Create(F: TR; const X: string);
        function Get(F: TR): string; override;
      end;
    constructor TC.Create(F: TR; const X: string); begin S := F() + X; end;
    constructor TC.Create(); begin S := ''; end;
    procedure TC.Use(F: TR); begin S := F(); end;
    function TC.Get(F: TR): string; begin Result := F(); end;
    static function TC.SGet(F: TR): string; begin Result := F(); end;
    constructor TD.Create(F: TR; const X: string);
    begin
      inherited Create(() -> 'inh:' + F(), X);
    end;
    function TD.Get(F: TR): string;
    begin
      Result := inherited Get(() -> 'iget:' + F());
    end;
    function GetP(): TRProc;
    begin
      Result := procedure(F: TR) begin WriteLn('ind:', F()) end;
    end;
    var C: TC; D: TD; K: TCClass; I: IUse; L: string;
    begin
      L := 'loc';
      C := TC.Create(() -> L, '/x');
      WriteLn('ctor:', C.S);
      C.Free();
      TC.Create(() -> L, '/y').Free();
      K := TC;
      C := K.Create(() -> 'meta', '/z');
      WriteLn('meta:', C.S);
      C.Free();
      D := TD.Create(() -> L, '/w');
      WriteLn(D.S, ' ', D.Get(() -> L));
      D.Free();
      WriteLn('static:', TC.SGet(() -> L));
      I := TC.Create();
      I.Use(() -> 'intf');
      WriteLn('intf:', I.Get(() -> L));
      GetP()(() -> L);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'ctor:loc/x' + #10 + 'meta:meta/z' + #10 + 'inh:loc/w iget:loc' + #10 + 'static:loc' + #10 + 'intf:loc' + #10 + 'ind:loc' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_Arrow_ArgPosition_ProcTypeCalls;
const
  Src =
    '''
    program P;
    type
      TSel = reference to function(N: Int): Int;
      TRun = reference to procedure(N: Int; F: TSel);
      TApply = reference to function(N: Int; F: TSel): Int;
      TBox = class
      public
        FRun: TRun;
        FApply: TApply;
        procedure Drv();
      end;
    procedure TBox.Drv();
    begin
      FRun(1, X -> X + 10);
      WriteLn(FApply(2, X -> X * 3))
    end;
    var
      Run: TRun;
      Apply: TApply;
      B: TBox;
    begin
      Run := procedure(N: Int; F: TSel)
        begin
          WriteLn(F(N))
        end;
      Apply := function(N: Int; F: TSel): Int
        begin
          Result := F(N)
        end;
      Run(4, X -> X + 1);
      WriteLn(Apply(5, X -> X * 2));
      B := TBox.Create();
      B.FRun := Run;
      B.FApply := Apply;
      B.Drv();
      B.FRun(6, X -> X - 1);
      WriteLn(B.FApply(7, X -> X + 100));
      B.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '5' + #10 + '10' + #10 + '11' + #10 + '6' + #10 + '5' + #10 + '107' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_GenericMethodOnGenericClass_Gate;
const
  Src =
    '''
    program P;
    type
      TSel<T, R> = reference to function(AVal: T): R;
      TBox<T> = class
      public
        FVal: T;
        function MapTo<R>(F: TSel<T, R>): R;
      end;
    function TBox<T>.MapTo<R>(F: TSel<T, R>): R;
    begin
      Result := F(FVal)
    end;
    var
      B: TBox<Int>;
    begin
      B := TBox<Int>.Create();
      B.FVal := 42;
      WriteLn(B.MapTo<string>(N -> 'v' + IntToStr(N)));
      WriteLn(B.MapTo<Int>(N -> N + 1))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'v42' + #10 + '43' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_NestedSelfCapture_AndGenericClosurePerInstance;
const
  {
    Self reaches nested routines through the hidden _cap_Self pointer: a nested
    procedure writing Self.FVal, and a nested RECORD-returning (sret) function
    reading it (the sret call path once omitted the capture argument).  A
    closure in a generic class body is monomorphised per instance, each
    capturing its own Self. }
  Src = '''
    program NestedSelf;
    type
      TBig = record
        A, B, C, D, E: Int64;
      end;
      TC = class
        FVal: Int64;
        procedure M();
      end;
      TGetter<T> = reference to function(): T;
      TBox<T> = class
        FVal: T;
        function Make(): TGetter<T>;
        begin
          Result := function(): T
            begin
              Result := FVal
            end;
        end;
      end;
    procedure TC.M();
      procedure Inner();
      begin
        Self.FVal := 7
      end;
      function MakeBig(): TBig;
      begin
        Result.A := Self.FVal * 10;
        Result.E := Self.FVal + 1
      end;
    var B: TBig;
    begin
      Inner();
      B := MakeBig();
      WriteLn(Self.FVal, ' ', B.A, ' ', B.E)
    end;
    var
      C: TC;
      BI: TBox<Int>;
      BS: TBox<string>;
      GI: TGetter<Int>;
      GS: TGetter<string>;
    begin
      C := TC.Create();
      C.M();
      BI := TBox<Int>.Create();
      BS := TBox<string>.Create();
      BI.FVal := 42;
      BS.FVal := 'forty-two';
      GI := BI.Make();
      GS := BS.Make();
      BI.FVal := 43;
      WriteLn(GI(), ' ', GS())
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '7 70 8' + #10 +
    '43 forty-two' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureResult_FieldStoreAndImmediateCall;
const
  {
    A closure returned by a call is stored straight into a field, and a closure
    returned by a call is called on the spot -- MakeAdder(1)(41), H.Make(7)(6),
    including a Double result.  Each call hands over its Env at +1; the field
    store moves it in without a retain and the immediate call drops it after the
    call, so the program is leak-free. }
  Src = '''
    program RefClo;
    type
      TF = reference to function(X: Int): Int;
      TD = reference to function(X: Float64): Float64;
      THolder = class
        FF: TF;
        function Make(N: Int): TF;
      end;
    function MakeAdder(N: Int): TF;
    begin
      Result := function(X: Int): Int begin Result := X + N end;
    end;
    function MakeScale(K: Float64): TD;
    begin
      Result := function(X: Float64): Float64 begin Result := X * K end;
    end;
    function THolder.Make(N: Int): TF;
    begin
      Result := function(X: Int): Int begin Result := X * N end;
    end;
    var H: THolder;
    begin
      H := THolder.Create();
      H.FF := MakeAdder(10);
      WriteLn(H.FF(5));
      H.FF := MakeAdder(3);
      WriteLn(H.FF(5));
      WriteLn(MakeAdder(1)(41));
      WriteLn(H.Make(7)(6));
      WriteLn(MakeScale(2.5)(4.0):0:2);
      H.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '15' + #10 +
    '8' + #10 +
    '42' + #10 +
    '42' + #10 +
    '10.00' + #10, 0);
  AssertLeakFreeOnAll(Src, '10.00');
end;

procedure TE2EAnonMethodTests.TestRun_ClosureArg_FromElementFieldAndDeref;
const
  Src = '''
    program ClosArgs;
    uses SysUtils;
    type
      TF = reference to function: Int;
      TSA = array[0..1] of TF;
      TR = record F: TF; end;
      TOb = class F: TF; end;
      PF = ^TF;
    function V(N: Int): TF; begin Result := function: Int begin Result := N end end;
    function Pr(E: TF): String; begin Result := 'v' + IntToStr(E()) end;
    procedure Run;
    var L: TSA; R: TR; O: TOb; P: PF; F: TF; DA: array of TF;
    begin
      L[1] := V(3);
      R.F := V(4);
      O := TOb.Create();
      O.F := V(5);
      F := V(6);
      P := @F;
      SetLength(DA, 2);
      DA[1] := V(7);
      WriteLn(Pr(L[1]), ' ', Pr(R.F), ' ', Pr(O.F), ' ', Pr(P^), ' ', Pr(F), ' ', Pr(DA[1]));
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'v3 v4 v5 v6 v6 v7');
end;

procedure TE2EAnonMethodTests.TestRun_ClosureCallResult_AsArgument;
const
  Src = '''
    program CallArgs;
    type
      TF = reference to function: Int;
      TOb = class
        N: Int;
        function Mk: TF;
      end;
    function TOb.Mk: TF; begin Result := function: Int begin Result := N end end;
    function Plain: TF; begin Result := function: Int begin Result := 3 end end;
    function Cap(K: Int): TF; begin Result := function: Int begin Result := K end end;
    function Use(F: TF): Int; begin Result := F() end;
    function Use3(A: Int; F: TF; B: Float64): Int; begin Result := A + F() + Trunc(B) end;
    procedure Run;
    var O: TOb;
    begin
      O := TOb.Create();
      O.N := 4;
      WriteLn('arg ', Use(Plain()), ' ', Use(Cap(6)), ' ', Use(O.Mk()), ' ',
        Use3(1, Cap(6), 2.5));
      O.Free();
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'arg 3 6 4 9');
end;

procedure TE2EAnonMethodTests.TestRun_ClosureArgs_OnTheStack;
const
  Src = '''
    program StackClosures;
    type
      TF = reference to function: Int;
    function Seven(A1, A2, A3, A4, A5, A6: Int; F, G: TF): Int;
    begin
      Result := F() * 10 + G() + A6
    end;
    function Nine(A1, A2, A3, A4, A5, A6, A7, A8: Int; F, G: TF): Int;
    begin
      Result := F() * 10 + G() + A8
    end;
    procedure Run;
    var N, M: Int;
    begin
      N := 4;
      M := 2;
      WriteLn('seven ', Seven(1, 2, 3, 4, 5, 100, function: Int begin Result := N end,
        function: Int begin Result := M end));
      WriteLn('nine ', Nine(1, 2, 3, 4, 5, 6, 7, 200, function: Int begin Result := N end,
        function: Int begin Result := 3 end));
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'seven 142'#10'nine 243');
end;

procedure TE2EAnonMethodTests.TestRun_Capture_WideParameters;
const
  Src = '''
    program WideCaps;
    uses SysUtils;
    type
      TF = reference to function: Int;
      TA = array[0..2] of string;
      TBig = set of 0..99;
      TRec = record A, B: Int; S: string; end;
      IThing = interface function Get: Int; end;
      TThing = class(TObject, IThing) function Get: Int; end;
      TPlain = function(X: Int): Int;
    function TThing.Get: Int; begin Result := 42 end;
    function Dbl(X: Int): Int; begin Result := X * 2 end;
    function Cap(K: Int): TF; begin Result := function: Int begin Result := K end end;
    function CapFn(G: TF): TF; begin Result := function: Int begin Result := G() + 100 end end;
    function CapArr(A: TA): TF; begin Result := function: Int begin Result := Length(A[0]) + Length(A[2]) end end;
    function CapCArr(const A: TA): TF; begin Result := function: Int begin Result := Length(A[1]) end end;
    function CapSet(S: TBig): TF; begin Result := function: Int begin if 77 in S then Result := 1 else Result := 0 end end;
    function CapRec(R: TRec): TF; begin Result := function: Int begin Result := R.A + R.B + Length(R.S) end end;
    function CapCRec(const R: TRec): TF; begin Result := function: Int begin Result := R.A * 10 + Length(R.S) end end;
    function CapIntf(I: IThing): TF; begin Result := function: Int begin Result := I.Get() end end;
    function CapSingle(S: Float32): TF; begin Result := function: Int begin Result := Trunc(S * 10) end end;
    function CapDouble(S: Float64): TF; begin Result := function: Int begin Result := Trunc(S * 10) end end;
    function CapPlain(P: TPlain): TF; begin Result := function: Int begin Result := P(21) end end;
    procedure Run;
    var F: TF; A: TA; S: TBig; R: TRec; T: IThing; Line: string;
    begin
      F := CapFn(Cap(1)); Line := IntToStr(F());
      A[0] := 'ab'; A[1] := 'xyz'; A[2] := 'c';
      F := CapArr(A); A[0] := ''; Line := Line + ' ' + IntToStr(F());
      F := CapCArr(A); Line := Line + ' ' + IntToStr(F());
      S := [3, 77]; F := CapSet(S); S := []; Line := Line + ' ' + IntToStr(F());
      R.A := 1; R.B := 2; R.S := 'abcd'; F := CapRec(R); R.S := ''; Line := Line + ' ' + IntToStr(F());
      R.S := 'zz'; F := CapCRec(R); R.S := ''; Line := Line + ' ' + IntToStr(F());
      T := TThing.Create(); F := CapIntf(T); T := nil; Line := Line + ' ' + IntToStr(F());
      F := CapSingle(1.5); Line := Line + ' ' + IntToStr(F());
      F := CapDouble(2.5); Line := Line + ' ' + IntToStr(F());
      F := CapPlain(@Dbl); Line := Line + ' ' + IntToStr(F());
      WriteLn('caps ', Line);
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'caps 101 3 3 1 7 12 42 15 25 42');
end;

procedure TE2EAnonMethodTests.TestRun_ClosureStore_VarParamAndCapturedTargets;
const
  Src = '''
    program Targets;
    type
      TF = reference to function: Int;
      TPI = reference to procedure(X: Int);
    function Cap(K: Int): TF; begin Result := function: Int begin Result := K end end;
    procedure SetLit(var F: TF); begin F := function: Int begin Result := 9 end end;
    procedure SetCall(var F: TF); begin F := Cap(10) end;
    procedure SetNil(var F: TF); begin F := nil end;
    procedure Run;
    var F, G: TF; P: TPI;
    begin
      SetLit(F); Write('var ', F());
      SetCall(F); Write(' ', F());
      SetNil(F); Write(' ', Assigned(F));
      P := procedure(X: Int) begin G := Cap(X) end;
      P(5);
      WriteLn(' captured ', G());
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'var 9 10 False captured 5');
end;

procedure TE2EAnonMethodTests.TestRun_ClosureReassignFromCall_ReleasesOldEnv;
const
  Src = '''
    program Reassign;
    type
      TF = reference to function: Int;
      TOb = class N: Int; end;
    function CapO(O: TOb): TF; begin Result := function: Int begin Result := O.N end end;
    function Wrap(G: TF): TF; begin Result := function: Int begin Result := G() * 2 end end;
    procedure Run;
    var F: TF; O: TOb;
    begin
      O := TOb.Create(); O.N := 1;
      F := CapO(O);
      O := TOb.Create(); O.N := 2;
      F := CapO(O);
      O := nil;
      F := Wrap(F);
      WriteLn('re ', F());
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 're 4');
end;

procedure TE2EAnonMethodTests.TestRun_ClosurePointerWrite_AndExprCallForms;
const
  Src = '''
    program PtrForms;
    type
      TF = reference to function: Int;
      PF = ^TF;
      TOb = class
        N: Int;
        function Mk: TF;
      end;
    function TOb.Mk: TF; begin Result := function: Int begin Result := N end end;
    function Cap(K: Int): TF; begin Result := function: Int begin Result := K end end;
    function CapO(O: TOb): TF; begin Result := function: Int begin Result := O.N + 1 end end;
    function MkOb: TOb; begin Result := TOb.Create(); Result.N := 13 end;
    procedure Run;
    var F, G: TF; P: PF; L: array[0..1] of TF; D: array of TF; O: TOb;
    begin
      P := @F;
      P^ := Cap(4); Write('p ', F());
      O := TOb.Create(); O.N := 10;
      P^ := CapO(O); O := nil; Write(' ', F(), ' ', P^());
      G := Cap(9); P^ := G; Write(' ', F());
      P^ := function: Int begin Result := 77 end; Write(' ', P^());
      P^ := P^; Write(' ', F());
      P^ := nil; Write(' ', Assigned(F));
      L[0] := CapO(TOb.Create()); Write(' e ', L[0]());
      SetLength(D, 1); D[0] := Cap(6); Write(' ', D[0]());
      F := MkOb().Mk(); WriteLn(' t ', F());
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'p 4 11 11 9 77 77 False e 1 6 t 13');
end;

procedure TE2EAnonMethodTests.TestRun_BlockVar_ManagedAggregatesPerIteration;
const
  Src = '''
    program BlockVars;
    uses SysUtils;
    type
      TF = reference to function: Int;
      IThing = interface function Get: Int; end;
      TThing = class(TObject, IThing) N: Int; function Get: Int; end;
      TRec = record S: string; N: Int; end;
    function TThing.Get: Int; begin Result := N end;
    function Cap(K: Int): TF; begin Result := function: Int begin Result := K end end;
    procedure Run;
    var I, Sum: Int; Fs: array[0..2] of TF;
    begin
      Sum := 0;
      for I := 0 to 2 do
      begin
        var G: TF := Cap(I * 10);
        var T: IThing := TThing.Create();
        var R: TRec;
        R.S := 'x' + IntToStr(I); R.N := I;
        Sum := Sum + G() + Length(R.S) + R.N + T.Get();
        var J: Int := I;
        Fs[I] := function: Int begin Result := J * 100 end;
      end;
      WriteLn('blockvars ', Sum, ' ', Fs[0](), ' ', Fs[2]());
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'blockvars 39 0 200');
end;

procedure TE2EAnonMethodTests.TestRun_ExprCallStmt_ElementAndDeref;
const
  Src = '''
    program ExprCalls;
    uses SysUtils;
    type
      TP = procedure(X: Int);
      TR = reference to procedure(X: Int);
      TS = reference to function: string;
      PR = ^TR;
      TM = procedure of object;
      TOb = class N: Int; procedure Hi; end;
    procedure TOb.Hi; begin Write(' hi', N) end;
    procedure Show(X: Int); begin Write(' show', X) end;
    var
      A: array[0..1] of TP;
      R: array[0..1] of TR;
      S: array[0..0] of TS;
      M: array[0..0] of TM;
      P: PR;
      F: TR;
      O: TOb;
      Total: Int;
    begin
      A[1] := @Show;
      A[1](7);
      R[0] := procedure(X: Int) begin Total := Total + X end;
      R[0](5); R[0](6);
      Write(' total', Total);
      F := procedure(X: Int) begin Write(' deref', X) end;
      P := @F;
      P^(9);
      S[0] := function: string begin Result := 'x' + IntToStr(Total) end;
      S[0]();
      O := TOb.Create(); O.N := 3;
      M[0] := @O.Hi;
      M[0]();
      O.Free();
      WriteLn()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, ' show7 total11 deref9 hi3');
end;

procedure TE2EAnonMethodTests.TestRun_FreeOfCapturedVariable;
const Src =
  '''
  program P;
  type
    TProc = reference to procedure;
    TN = class destructor Destroy; override; end;
  destructor TN.Destroy; begin WriteLn('freed') end;
  var Q: TProc;
  procedure Make();
  var Cap: TN;
  begin
    Cap := TN.Create();
    Q := procedure begin Cap.Free(); WriteLn(Cap = nil) end;
  end;
  begin
    Make();
    Q();
    Q := nil;
    WriteLn('done')
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'freed'#10'True'#10'done'#10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CapturedClosure_FloatResult;
const Src =
  '''
  program P;
  type
    TRef = reference to function(X: Float64): Float64;
    TRefS = reference to function(X: Float32): Float32;
    TP = reference to procedure;
  function Sum(const A: array of Float64): Float64;
  var I: Int;
  begin Result := 0; for I := 0 to High(A) do Result := Result + A[I] end;
  procedure Outer();
  var R: TRef; RS: TRefS; Q: TP;
    procedure Inner();
    begin
      WriteLn('nested ', R(1):0:2, ' ', RS(1):0:2, ' ', R(2) + 1:0:2)
    end;
  begin
    R := function(X: Float64): Float64 begin Result := X * 3 end;
    RS := function(X: Float32): Float32 begin Result := X * 3 end;
    Inner();
    Q := procedure
      begin
        WriteLn('anon ', R(4):0:2, ' ', RS(4):0:2, ' ', Sum([R(1), R(2)]):0:2)
      end;
    Q();
  end;
  begin
    Outer()
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'nested 3.00 3.00 7.00'#10'anon 12.00 12.00 9.00'#10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_NestedNonCapturingLiteral;
const
  Src = '''
    program P;
    type
      TKFn = reference to function(A: Int): Int;
      TCFn = reference to function(): TKFn;
    function GetC(): TCFn;
    begin
      Result := function(): TKFn
        begin
          Result := function(A: Int): Int begin Result := A + 1000; end;
        end;
    end;
    var C: TCFn; K: TKFn;
    begin
      C := GetC();
      K := C();
      WriteLn(K(6), ' ', K(5));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '1006 1005' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_LiteralInStaticMethod;
const
  Src = '''
    program P;
    type
      TKFn = reference to function(A: Int): Int;
      TC = class
        static function MakeFn(N: Int): TKFn;
      end;
    static function TC.MakeFn(N: Int): TKFn;
    begin
      Result := function(A: Int): Int begin Result := A * N; end;
    end;
    var K: TKFn;
    begin
      K := TC.MakeFn(3);
      WriteLn(K(7));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '21' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ExprCallStmt_CallResultCallee;
const
  Src = '''
    program P;
    type
      TShow = reference to procedure(N: Int);
      TKFn = reference to function(A: Int): Int;
      TBox = class
        V: Int;
        procedure Show(Tag: string);
      end;
      TMaker = reference to function(N: Int): TBox;
    procedure TBox.Show(Tag: string); begin WriteLn(Tag, ' ', V); end;
    function GetShow(): TShow;
    begin
      Result := procedure(N: Int) begin WriteLn('show ', N); end;
    end;
    function GetFn(): TKFn;
    begin
      Result := function(A: Int): Int begin WriteLn('fn ', A); Result := A; end;
    end;
    function GetMaker(): TMaker;
    begin
      Result := function(N: Int): TBox
        begin
          Result := TBox.Create();
          Result.V := N * 10;
        end;
    end;
    begin
      GetShow()(5);
      GetFn()(6);
      GetMaker()(7).Show('box');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'show 5' + LineEnding + 'fn 6' + LineEnding +
    'box 70' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CapturedLocalRecord_SharedWithDeclaringRoutine;
const
  Src = '''
    program CapRec;
    type
      TArr = array[0..3] of Int;
      TInner = record A: TArr; N: Int; end;
      TRec = record A: TArr; In1: TInner; N: Int; S: string; end;
    procedure Run;
    var L, L2: TRec; K: Int; F: reference to procedure;
    begin
      L.N := 3; L.S := 'outer'; L.A[2] := 20;
      F := procedure
           begin
             WriteLn('closure sees ', L.N, ' ', L.S, ' ', L.A[2]);
             L.N := L.N + 1; L.In1.N := 2; L.A[1] := 81; L.In1.A[1] := 82; L.S := L.S + '+';
             K := 5;
           end;
      F();
      WriteLn(L.N, ' ', L.In1.N, ' ', L.A[1], ' ', L.In1.A[1], ' ', L.S, ' ', K);
      L2 := L; L2.N := 99; L2.S := 'copy';
      F := procedure begin L := L2; end;
      F();
      WriteLn(L.N, ' ', L.S, ' ', L.A[1]);
    end;
    var G: TRec; F: reference to procedure;
    begin
      Run();
      F := procedure begin G.N := 1; G.In1.N := 2; G.A[1] := 81; G.In1.A[1] := 82; end;
      F();
      WriteLn(G.N, ' ', G.In1.N, ' ', G.A[1], ' ', G.In1.A[1]);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'closure sees 3 outer 20' + LineEnding +
    '4 2 81 82 outer+ 5' + LineEnding +
    '99 copy 81' + LineEnding +
    '1 2 81 82' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CapturedManagedVars_SharedWithDeclaringRoutine;
const
  Src = '''
    program CapMgd;
    type
      IGreet = interface function Hi: string; end;
      TG = class(IGreet) FN: string; constructor Create(const N: string); function Hi: string; end;
    constructor TG.Create(const N: string); begin FN := N; end;
    function TG.Hi: string; begin Result := 'hi ' + FN; end;
    procedure Run;
    var G: IGreet; D: array of Int; SD: array of string; S, Acc: string; X, Sum: Int; B: Byte;
        F: reference to procedure;
    begin
      SetLength(D, 2); D[1] := 10; G := TG.Create('a'); S := 'x' + IntToStr(1);
      F := procedure begin WriteLn(Length(D), ' ', D[1], ' ', G.Hi(), ' ', S); end;
      F();
      F := procedure
           begin
             SetLength(D, 3); D[0] := 5; D[2] := 7;
             G := TG.Create('b'); S := S + 'y';
           end;
      F();
      WriteLn(Length(D), ' ', D[0], D[1], D[2], ' ', G.Hi(), ' ', S);
      D[1] := 4; G := nil;
      F := procedure begin WriteLn(D[1], ' ', G = nil); end;
      F();
      SetLength(SD, 2); SD[0] := 'p' + IntToStr(1); SD[1] := 'q';
      Sum := 0; Acc := '';
      F := procedure
           begin
             for X in D do Sum := Sum + X;
             for S in SD do Acc := Acc + S;
             for B in D do Sum := Sum + B;
           end;
      F();
      WriteLn(Sum, ' ', X, ' ', Acc, ' ', S, ' ', B);
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '2 10 hi a x1' + LineEnding +
    '3 5107 hi b x1y' + LineEnding +
    '4 True' + LineEnding +
    '32 7 p1q q 7' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CapturedWeakLocals_StayWeak;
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
      TProc = reference to procedure;
    function TThing.N(): Int; begin Result := FN end;
    destructor TThing.Destroy(); begin WriteLn('gone ', FN); inherited Destroy() end;
    procedure WithIntf();
    var [Weak] W: IThing; S: IThing; P: TProc;
    begin
      S := TThing.Create();
      P := procedure begin W := S end;
      P();
      WriteLn('intf ', W.N());
      S := nil;
      WriteLn('intf after ', Assigned(W));
      P := nil
    end;
    procedure WithClass();
    var [Weak] W: TThing; S: TThing; P: TProc;
    begin
      S := TThing.Create(); S.FN := 2;
      P := procedure begin W := S end;
      P();
      WriteLn('class ', W.N());
      S := nil;
      WriteLn('class after ', Assigned(W));
      P := nil
    end;
    function MakeProbe(const S: IThing): TProc;
    var [Weak] W: IThing;
    begin
      W := S;
      Result := procedure begin WriteLn('probe ', Assigned(W)) end
    end;
    procedure Declaring();
    var [Weak] W: IThing; S: IThing; P: TProc;
    begin
      P := procedure begin WriteLn('decl sees ', Assigned(W)) end;
      S := TThing.Create();
      W := S;
      P();
      S := nil;
      P()
    end;
    procedure NestedClass();
    var [Weak] W: TThing; S: TThing;
      procedure Inner(); begin W := S end;
    begin
      S := TThing.Create(); S.FN := 9;
      Inner();
      WriteLn('nested class ', W.N());
      S := nil;
      WriteLn('nested class after ', Assigned(W))
    end;
    var Pr: TProc; Keep: IThing;
    begin
      Keep := TThing.Create();
      Pr := MakeProbe(Keep);
      Pr();
      Keep := nil;
      Pr();
      Pr := nil;
      Declaring();
      NestedClass();
      WithIntf();
      WriteLn('--');
      WithClass();
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { the closure env's field for a [Weak] local was a strong field and the
    lifted body's symbol was not weak: the object never died while the
    closure lived, and the env released it at teardown }
  AssertRunsOnAll(Src,
    'probe True' + LineEnding + 'gone 0' + LineEnding + 'probe False' + LineEnding +
    'decl sees True' + LineEnding + 'gone 0' + LineEnding + 'decl sees False' + LineEnding +
    'nested class 9' + LineEnding + 'gone 9' + LineEnding + 'nested class after False' + LineEnding +
    'intf 0' + LineEnding + 'gone 0' + LineEnding + 'intf after False' + LineEnding + '--' + LineEnding +
    'class 2' + LineEnding + 'gone 2' + LineEnding + 'class after False' + LineEnding +
    'end' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_UnretainedLocals_TakeNoReference;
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
      TProc = reference to procedure;
    function TThing.N(): Int; begin Result := FN end;
    destructor TThing.Destroy(); begin WriteLn('gone ', FN); inherited Destroy() end;
    function Mk(AN: Int): TThing; begin Result := TThing.Create(); Result.FN := AN end;
    procedure PlainClass();
    var [Unretained] U: TThing; S: TThing;
    begin
      S := Mk(1);
      U := S;
      WriteLn('class ', U.N());
      S := nil;
      WriteLn('class after')
    end;
    procedure PlainIntf();
    var [Unretained] U: IThing; S: IThing;
    begin
      S := Mk(2);
      U := S;
      WriteLn('intf ', U.N());
      S := nil;
      WriteLn('intf after')
    end;
    procedure OwnedSource();
    var [Unretained] U: TThing;
    begin
      U := Mk(3);
      WriteLn('owned after')
    end;
    procedure InClosure();
    var [Unretained] U: TThing; S: TThing; P: TProc;
    begin
      S := Mk(4);
      P := procedure begin U := S end;
      P();
      WriteLn('closure ', U.N());
      S := nil;
      WriteLn('closure after');
      P := nil
    end;
    procedure InNested();
    var [Unretained] U: IThing; S: IThing;
      procedure Inner(); begin U := S end;
    begin
      S := Mk(5);
      Inner();
      WriteLn('nested ', U.N());
      S := nil;
      WriteLn('nested after')
    end;
    var [Unretained] GU: TThing; GS: TThing;
    begin
      PlainClass(); PlainIntf(); OwnedSource(); InClosure(); InNested();
      GS := Mk(6); GU := GS; WriteLn('global ', GU.N()); GS := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { each object dies as soon as its strong holder lets go; an owned source
    dies at once (BUG-20261019-unretained-local-strong: the attribute was
    never resolved on a variable, so every store retained) }
  AssertRunsOnAll(Src,
    'class 1' + LineEnding + 'gone 1' + LineEnding + 'class after' + LineEnding +
    'intf 2' + LineEnding + 'gone 2' + LineEnding + 'intf after' + LineEnding +
    'gone 3' + LineEnding + 'owned after' + LineEnding +
    'closure 4' + LineEnding + 'gone 4' + LineEnding + 'closure after' + LineEnding +
    'nested 5' + LineEnding + 'gone 5' + LineEnding + 'nested after' + LineEnding +
    'global 6' + LineEnding + 'gone 6' + LineEnding + 'end' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_FatValue_MethodPointerSources;
const
  Src = '''
    program P;
    type
      TM = procedure(A: Int) of object;
      TGet = function: TM of object;
      TImp = class
        N: Int;
        procedure M(A: Int);
      end;
      TRec = record F: TM; end;
      THold = class
        FS, FS2: TM;
        FArr: array[0..1] of TM;
        FDyn: array of TM;
        FGet: TGet;
        FR: TRec;
        function Mk(): TM;
        procedure Run();
      end;
    var TI: TImp; Sum: Int; GArr: array of TM; H: THold;
    procedure TImp.M(A: Int); begin Sum := Sum + A * N; end;
    function THold.Mk(): TM; begin Result := @TI.M; end;
    procedure Take(X: TM); begin X(100); end;
    procedure TakeC(const X: TM); begin X(1000); end;
    procedure TakeOpt(X: TM); begin if Assigned(X) then X(10000) else WriteLn('none'); end;
    procedure THold.Run();
    var L: TM; LR: TRec;
    begin
      FS := FS2; FS(1);
      FS := FArr[0]; FS(2);
      FS := GArr[0]; FS(3);
      LR.F := FDyn[0]; LR.F(4);
      FR.F := FS2; FR.F(5);
      L := FGet(); L(6);
      FS := FGet(); FS(7);
      Take(FS2);
      TakeC(FGet());
      TakeOpt(nil);
      TakeOpt(@TI.M);
      WriteLn(Sum);
    end;
    begin
      TI := TImp.Create(); TI.N := 1;
      H := THold.Create();
      H.FS2 := @TI.M; H.FArr[0] := @TI.M;
      SetLength(H.FDyn, 1); H.FDyn[0] := @TI.M;
      SetLength(GArr, 1); GArr[0] := @TI.M;
      H.FGet := @H.Mk;
      H.Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'none' + LineEnding + '11128' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_FatValue_ClosureSources;
const
  Src = '''
    program P;
    type
      TC = reference to procedure(A: Int);
      TGet = function: TC of object;
      TBox = class
        N: Int;
        destructor Destroy; override;
      end;
      TRec = record F: TC; end;
      THold = class
        FS, FS2: TC;
        FArr: array[0..1] of TC;
        FGet: TGet;
        function Mk(): TC;
        procedure Run();
      end;
    var Sum: Int; H: THold;
    destructor TBox.Destroy; begin WriteLn('freed ', N); inherited Destroy(); end;
    function MkC(N: Int): TC;
    var B: TBox;
    begin
      B := TBox.Create(); B.N := N;
      Result := procedure(A: Int) begin Sum := Sum + A * B.N; end;
    end;
    function THold.Mk(): TC; begin Result := MkC(2); end;
    procedure Take(X: TC); begin X(100); end;
    procedure THold.Run();
    var LR: TRec;
    begin
      FS := FS2; FS(1);
      FArr[1] := FArr[0]; FArr[1](1);
      LR.F := FS2; LR.F(1);
      FS := FGet(); FS(1);
      Take(FGet());
      WriteLn('mid ', Sum);
      FS := nil;
      WriteLn('cleared');
    end;
    begin
      H := THold.Create();
      H.FS2 := MkC(1); H.FArr[0] := H.FS2;
      H.FGet := @H.Mk;
      H.Run();
      H := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'freed 2' + LineEnding + 'mid 205' + LineEnding + 'freed 2' + LineEnding +
    'cleared' + LineEnding + 'freed 1' + LineEnding + 'end' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineInMethod_ProcFieldCall;
const
  Src = '''
    program P;
    type
      TFn = function(A: Int): Int of object;
      TProc = procedure(A: Int) of object;
      THold = class
        N: Int;
        FFn: TFn;
        FProc: TProc;
        function Twice(A: Int): Int;
        procedure Show(A: Int);
        procedure Run();
      end;
    function THold.Twice(A: Int): Int; begin Result := A * 2 * N; end;
    procedure THold.Show(A: Int); begin WriteLn('show ', A * N); end;
    procedure THold.Run();
    var X: Int;
      procedure Inner();
      begin
        X := FFn(5);
        FProc(X);
      end;
    begin
      Inner();
    end;
    var H: THold;
    begin
      H := THold.Create(); H.N := 3;
      H.FFn := @H.Twice; H.FProc := @H.Show;
      H.Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'show 90' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ReferenceTargets_ConvertMethodsAndRoutines;
const
  Src = '''
    program P;
    type
      TM = procedure(A: Int) of object;
      TC = reference to procedure(A: Int);
      TRec = record F: TC; end;
      TImp = class
        N: Int;
        destructor Destroy; override;
        procedure M(A: Int);
      end;
      THold = class
        FS: TC;
        FArr: array[0..1] of TC;
        FR: TRec;
        procedure Run(O: TImp; L: TM);
      end;
    var Sum: Int; H: THold; GArr: array of TC; PC: ^TC;
    destructor TImp.Destroy; begin WriteLn('freed ', N); inherited Destroy(); end;
    procedure TImp.M(A: Int); begin Sum := Sum + A * N; end;
    procedure Plain(A: Int); begin Sum := Sum + A * 1000; end;
    procedure Take(X: TC); begin X(1); end;
    procedure THold.Run(O: TImp; L: TM);
    begin
      FS := @O.M; FS(1);
      FArr[1] := L; FArr[1](10);
      FR.F := @Plain; FR.F(1);
      Take(@O.M);
      Take(L);
      Take(@Plain);
      GArr[0] := @Plain; GArr[0](2);
      PC := @FArr[0]; PC^ := @O.M; FArr[0](100);
    end;
    var O: TImp;
    begin
      SetLength(GArr, 1);
      H := THold.Create();
      O := TImp.Create(); O.N := 3;
      H.Run(O, @O.M);
      O := nil;
      WriteLn('sum ', Sum);
      H := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'sum 4339' + LineEnding + 'freed 3' + LineEnding +
    'end' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_AddrOfImplicitSelfMethod;
const
  Src = '''
    program Own;
    type
      TM = procedure(A: Int) of object;
      TC = reference to procedure(A: Int);
      TImp = class
        N: Int;
        destructor Destroy; override;
        procedure M(A: Int); virtual;
      end;
      TSub = class(TImp)
        procedure M(A: Int); override;
      end;
      THold = class
        N: Int;
        FO: TImp;
        FS: TM;
        FC: TC;
        destructor Destroy; override;
        procedure Own(A: Int);
        procedure Run;
      end;
    var Sum: Int;
    destructor TImp.Destroy; begin WriteLn('imp freed'); inherited Destroy(); end;
    procedure TImp.M(A: Int); begin Sum := Sum + A * N; end;
    procedure TSub.M(A: Int); begin Sum := Sum + A * N * 2; end;
    destructor THold.Destroy; begin WriteLn('hold freed'); inherited Destroy(); end;
    procedure THold.Own(A: Int); begin Sum := Sum + A * N; end;
    procedure Take(X: TM); begin X(1000); end;
    procedure THold.Run;
    var L: TM;
      procedure Inner;
      begin
        L := @Own;
      end;
    begin
      L := @Own; L(1);
      FS := @Own; FS(2);
      Take(@Own);
      L := @FO.M; L(10);
      FS := @FO.M; FS(20);
      Take(@FO.M);
      Inner(); L(3);
      FC := @FO.M; FC(100);
      WriteLn(Sum);
    end;
    var H: THold;
    begin
      H := THold.Create(); H.N := 1; H.FO := TSub.Create(); H.FO.N := 5;
      H.Run();
      H.FO := nil;
      WriteLn('fo cleared');
      H.FC := nil;
      H := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '12306' + LineEnding + 'fo cleared' + LineEnding +
    'imp freed' + LineEnding + 'hold freed' + LineEnding + 'end' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_AddrOfCallResultMethod_OwnsReceiver;
const
  Src = '''
    program P;
    type
      TC = reference to procedure(A: Int);
      TImp = class
        N: Int;
        destructor Destroy; override;
        procedure M(A: Int);
      end;
      THold = class FS: TC; end;
    var Sum: Int; H: THold; L: TC; A: array of TC;
    destructor TImp.Destroy; begin WriteLn('freed ', N); inherited Destroy(); end;
    procedure TImp.M(A: Int); begin Sum := Sum + A * N; end;
    function MkObj(N: Int): TImp; begin Result := TImp.Create(); Result.N := N; end;
    procedure Take(X: TC); begin X(1); end;
    begin
      Take(@MkObj(1).M);
      WriteLn('after take');
      L := @MkObj(2).M; L(1); WriteLn('held'); L := nil;
      H := THold.Create(); H.FS := @MkObj(3).M; H.FS(1); H := nil;
      SetLength(A, 1); A[0] := @MkObj(4).M; A[0](1); SetLength(A, 0);
      WriteLn(Sum);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'freed 1' + LineEnding + 'after take' + LineEnding +
    'held' + LineEnding + 'freed 2' + LineEnding + 'freed 3' + LineEnding +
    'freed 4' + LineEnding + '10' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_RecordMethodClosure_CapturesLocals;
const
  Src = '''
    program P;
    type
      TC = reference to procedure(A: Int);
      TRec = record
        N: Int;
        function Mk(Z: Int): TC;
      end;
    var Sum: Int; C: TC; R: TRec; A: array of TC;
    function TRec.Mk(Z: Int): TC;
    var K: Int;
    begin
      K := N;
      Result := procedure(A: Int) begin Sum := Sum + A * K * Z end;
    end;
    procedure Take(X: TC); begin X(10); end;
    function MkLocal(): TC;
    var L: TRec;
    begin
      L.N := 7;
      C := L.Mk(2);
      Result := C;
    end;
    begin
      C := MkLocal();
      C(1);
      WriteLn(Sum);
      R.N := 3;
      Take(R.Mk(1));
      SetLength(A, 1);
      A[0] := R.Mk(5);
      A[0](100);
      WriteLn(Sum);
      C := nil;
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '14' + LineEnding + '1544' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_MethodCallResultCallee_Stmt;
const
  Src = '''
    program P;
    type
      TShow = reference to procedure(N: Int);
      TKFn = reference to function(A: Int): Int;
      TBox = class
        Tag: Int;
        destructor Destroy; override;
      end;
      THold = class
        function MkShow(): TShow;
        function MkFn(K: Int): TKFn;
        function MkOwned(): TShow;
      end;
    destructor TBox.Destroy; begin WriteLn('box freed ', Tag); inherited Destroy(); end;
    function THold.MkShow(): TShow;
    begin
      Result := procedure(N: Int) begin WriteLn('show ', N); end;
    end;
    function THold.MkFn(K: Int): TKFn;
    begin
      Result := function(A: Int): Int begin WriteLn('fn ', A * K); Result := A * K; end;
    end;
    function THold.MkOwned(): TShow;
    var B: TBox;
    begin
      B := TBox.Create(); B.Tag := 9;
      Result := procedure(N: Int) begin WriteLn('owned ', N + B.Tag); end;
    end;
    var H: THold;
    begin
      H := THold.Create();
      H.MkShow()(5);
      H.MkFn(3)(4);
      H.MkOwned()(1);
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'show 5' + LineEnding + 'fn 12' + LineEnding +
    'owned 10' + LineEnding + 'box freed 9' + LineEnding + 'end' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ExprCallee_CastsAndRecordResult;
const
  Src = '''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TC = reference to procedure(A: Int);
      TPair = record A, B: Int64; end;
      TPF = reference to function(N: Int): TPair;
      TImp = class N: Int; procedure M(A: Int); function GetM(): TM; end;
    var Sum: Int; O: TImp; L: TM; C: TC; MR: TMethod; P: TPair; K: Int;
    procedure TImp.M(A: Int); begin Sum := Sum + A * N; end;
    function TImp.GetM(): TM; begin Result := @Self.M; end;
    function GetC(): TC; begin Result := procedure(A: Int) begin Sum := Sum + A end; end;
    function GetPF(): TPF;
    begin
      K := 100;
      Result := function(N: Int): TPair begin Result.A := N + K; Result.B := N * K; end;
    end;
    begin
      O := TImp.Create(); O.N := 2;
      L := @O.M; MR := TMethod(L);
      TM(MR)(5);
      TM(O.GetM())(3);
      L := TM(O.GetM()); L(1);
      C := TC(GetC()); C(1);
      WriteLn(Sum);
      C := TC(nil); L := TM(nil);
      WriteLn(Assigned(C), ' ', Assigned(L));
      P := GetPF()(3);
      WriteLn(P.A, ' ', P.B);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '19' + LineEnding + 'False False' + LineEnding +
    '103 300' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_TMethodCastOfCallResult;
const
  Src = '''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TImp = class N: Int; procedure M(A: Int); end;
      TList = class
        FA: array[0..1] of TM;
        function Get(I: Int): TM;
        property Items[I: Int]: TM read Get; default;
      end;
    var Sum: Int; O: TImp; L: TList; MR: TMethod; X: TM;
    procedure TImp.M(A: Int); begin Sum := Sum + A * N; end;
    function TList.Get(I: Int): TM; begin Result := FA[I]; end;
    function GetM(): TM; begin Result := @O.M; end;
    begin
      O := TImp.Create(); O.N := 2; L := TList.Create(); L.FA[0] := @O.M;
      MR := TMethod(GetM()); WriteLn(MR.Data = Pointer(O));
      X := TM(MR); X(1);
      MR := TMethod(L[0]); X := TM(MR); X(10);
      MR := TMethod(L.Get(0)); X := TM(MR); X(100);
      WriteLn(Sum);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'True' + LineEnding + '222' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_FatCastOfCallResult_AsArgument;
const
  Src = '''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TC = reference to procedure(A: Int);
      TImp = class N: Int; procedure M(A: Int); end;
    var Sum: Int; O: TImp;
    procedure TImp.M(A: Int); begin Sum := Sum + A * N; end;
    function GetM(): TM; begin Result := @O.M; end;
    function GetC(): TC; begin Result := procedure(A: Int) begin Sum := Sum + A end; end;
    procedure Take(X: TM); begin X(10); end;
    procedure TakeC(const X: TC); begin X(1000); end;
    begin
      O := TImp.Create(); O.N := 3;
      Take(TM(GetM()));
      TakeC(TC(GetC()));
      TakeC(TC(GetM()));
      WriteLn(Sum);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '4030' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_RecordMethodOnCapturedRecord;
const
  Src = '''
    program P;
    type
      TVec = record
        FX: Int;
        procedure SetX(AV: Int);
      end;
    procedure TVec.SetX(AV: Int); begin FX := AV; end;
    procedure Captures;
    var
      V: TVec;
      F: reference to procedure;
      procedure Nested;
      begin
        V.SetX(7);
      end;
    begin
      Nested();
      WriteLn('nested ', V.FX);
      F := procedure begin V.SetX(8); end;
      F();
      WriteLn('anon ', V.FX);
    end;
    var
      V: TVec;
    begin
      Captures();
      V.SetX(1);
      WriteLn('global ', V.FX);
    end.
    ''';
var
  LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'nested 7' + LE +
    'anon 8' + LE +
    'global 1' + LE, 0);
end;

procedure TE2EAnonMethodTests.TestRun_NestedRoutineWritesClosureEnvFields;
const
  Src = '''
    program P;
    procedure Outer;
    var
      B: Byte;
      S: Int16;
      I, J: Int;
      L: Int64;
      Ok: Boolean;
      K: Int;
      Cl: reference to procedure;
      procedure Init;
      begin
        B := 200; S := -3; I := -1; J := 2; L := -5; Ok := True
      end;
      procedure Bump;
      begin
        Inc(I); Dec(J, 4); Inc(B, 100); S := S * 1000
      end;
      procedure Loop;
      begin
        for K := 1 to 3 do
          L := L + K
      end;
      procedure Mid;
        procedure Deep;
        begin
          Inc(I, 10); J := J * 3
        end;
      begin
        Deep()
      end;
    begin
      Init();
      Cl := procedure
        begin
          WriteLn(B, ' ', S, ' ', I, ' ', J, ' ', L, ' ', Ok)
        end;
      Cl();
      Bump();
      Loop();
      Mid();
      Cl();
      WriteLn(B, ' ', S, ' ', I, ' ', J, ' ', L, ' ', Ok)
    end;
    begin
      Outer()
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    '200 -3 -1 2 -5 True' + LineEnding +
    '44 -3000 10 -6 1 True' + LineEnding +
    '44 -3000 10 -6 1 True' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_NestedLiteral_SharesEnclosingEnvironment;
const
  Src = '''
    program P;
    uses Functional;
    type
      TIntFn = TFunc<Int, Int>;
      TMaker = reference to function(Z: Int): TIntFn;
      TS = class
        FCount: Int;
        FKeep: TAction<Int>;
        procedure Connect(H: TAction<Int>);
        procedure Bump();
        procedure Test();
      end;
    procedure TS.Connect(H: TAction<Int>); begin H(1); end;
    procedure TS.Bump(); begin FCount := FCount + 1; end;
    procedure TS.Test();
    var
      Log: string;
      OnlyInner: Int;
    begin
      Log := '';
      OnlyInner := 5;
      Connect(procedure(V: Int)
        begin
          Log := Log + 'o';
          Connect(procedure(W: Int)
            begin
              Log := Log + 'n';
              OnlyInner := OnlyInner + W;
              Bump();
              FCount := FCount + 10;
            end);
        end);
      WriteLn(Log, ' ', OnlyInner, ' ', FCount);
      Connect(procedure(V: Int)
        begin
          FKeep := procedure(W: Int) begin Log := Log + 'k'; end;
        end);
      FKeep(0);
      FKeep(0);
      WriteLn(Log);
    end;
    procedure Standalone();
    var
      N: Int;
      F: TIntFn;
      G: TMaker;
    begin
      N := 1;
      G := function(Z: Int): TIntFn
        begin
          Result := function(Z: Int): Int begin N := N * 3; Result := N; end;
        end;
      F := G(0);
      WriteLn(F(0), ' ', F(0), ' ', N);
    end;
    var
      T: TS;
    begin
      T := TS.Create();
      T.Test();
      T.FKeep := nil;
      T.Free();
      Standalone();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'on 6 11' + LineEnding + 'onkk' + LineEnding +
    '3 9 9' + LineEnding);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureNilCompare_AsCondition;
const
  Src = '''
    program P;
    type
      TProcX = reference to procedure(A: TObject);
      TNotify = procedure(A: TObject) of object;
      THolder = class
        F: TProcX;
        procedure Handle(A: TObject);
      end;
    procedure THolder.Handle(A: TObject);
    begin
      WriteLn('handled');
    end;
    var
      U: TProcX;
      M: TNotify;
      H: THolder;
      N: Int;
    begin
      U := nil;
      if U <> nil then WriteLn('wrong: nil <> nil');
      if U = nil then WriteLn('nil = nil');
      N := 0;
      while (U <> nil) and (N < 3) do N := N + 1;
      if N <> 0 then WriteLn('wrong: while');
      N := 5;
      U := procedure(A: TObject) begin WriteLn('called ', N); end;
      if U <> nil then U(nil);
      if U = nil then WriteLn('wrong: set = nil');
      H := THolder.Create();
      if H.F <> nil then WriteLn('wrong: field');
      H.F := U;
      if H.F <> nil then H.F(nil);
      M := nil;
      if M <> nil then WriteLn('wrong: method pointer');
      M := @H.Handle;
      if M <> nil then M(nil);
      H.F := nil;
      H.Free();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'nil = nil' + LineEnding + 'called 5' + LineEnding +
    'called 5' + LineEnding + 'handled' + LineEnding);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureCapturesRecordMethodReceiver;
const
  Src = '''
    program P;
    type
      TColor = record
        R, G, B, A: UInt8;
      end;
      TBig = record
        X, Y, Z, W: Int;
        function Twice(): TBig;
      end;
      TDone = reference to procedure(Ok: Boolean; C: TColor);
      TCb = reference to procedure;
      TObj = class
        Cb: TCb;
        FC: TColor;
        function Colour(): TColor;
      end;
    function TObj.Colour(): TColor;
    begin
      Result := FC;
    end;
    function TBig.Twice(): TBig;
    begin
      Result.X := X * 2; Result.Y := Y * 2; Result.Z := 0; Result.W := 0;
    end;
    procedure Show(C: TColor);
    begin
      WriteLn('show ', C.R);
    end;
    function Make(AOnDone: TDone): TObj;
    var
      D: TObj;
    begin
      D := TObj.Create();
      D.FC.R := 7; D.FC.G := 8;
      D.Cb := procedure
        var
          C: TColor;
        begin
          AOnDone(True, D.Colour());
          Show(D.Colour());
          C := D.Colour();
          WriteLn(C.G, ' ', D.Colour().R);
        end;
      Result := D;
    end;
    procedure Nested(const M: TBig; var V: TBig);
      function Via(): Int;
      begin
        Result := M.Twice().X + V.Twice().Y;
      end;
    begin
      WriteLn(Via());
    end;
    procedure Run();
    var
      R: TBig;
      L: TCb;
    begin
      R.X := 3; R.Y := 4;
      L := procedure
        var
          E: TBig;
        begin
          E := R.Twice();
          WriteLn(E.X, ' ', E.Y, ' ', R.Twice().X);
        end;
      L();
      Nested(R, R);
    end;
    var
      O: TObj;
    begin
      O := Make(procedure (Ok: Boolean; C: TColor)
        begin
          WriteLn(Ok, ' ', C.R, ' ', C.G);
        end);
      O.Cb();
      O.Cb := nil;
      O.Free();
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'True 7 8' + LineEnding + 'show 7' + LineEnding +
    '8 7' + LineEnding + '6 8 6' + LineEnding + '14' + LineEnding);
end;

procedure TE2EAnonMethodTests.TestRun_PropertyOnCapturedLocal;
const
  Src = '''
    program c9;
    type
      TProc0 = reference to procedure;
      TFoo = class
      private
        FBase: Int;
        FArr: array[0..3] of Int;
        function GetItem(AIndex: Int): Int;
        procedure SetItem(AIndex: Int; AValue: Int);
        function GetCount: Int;
        procedure SetCount(AValue: Int);
      public
        property Items[AIndex: Int]: Int read GetItem write SetItem; default;
        property Count: Int read GetCount write SetCount;
      end;
    function TFoo.GetItem(AIndex: Int): Int;
    begin
      Result := Self.FBase + AIndex;
    end;
    procedure TFoo.SetItem(AIndex: Int; AValue: Int);
    begin
      Self.FBase := AValue - AIndex;
    end;
    function TFoo.GetCount: Int;
    begin
      Result := Self.FBase;
    end;
    procedure TFoo.SetCount(AValue: Int);
    begin
      Self.FBase := AValue;
    end;
    procedure Run(AProc: TProc0);
    begin
      AProc();
    end;
    procedure Test;
    var
      Z: TFoo;
    begin
      Z := TFoo.Create();
      Z.Count := 10;
      Z.FArr[1] := 7;
      WriteLn('a ', Z.Count, ' ', Z[1], ' ', Z.FArr[1]);
      Run(procedure
        begin
          Z.Count := 20;
          Z.FArr[2] := 8;
          WriteLn('b ', Z.Count, ' ', Z[1], ' ', Z.Items[2], ' ', Z.FArr[2]);
          Z[3] := 33;
          Z.Items[3] := 34;
          WriteLn('c ', Z.Count);
        end);
      Z[1] := 51;
      WriteLn('d ', Z.Count, ' ', Z.FArr[2]);
    end;
    begin
      Test();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertLeakFreeOnAll(Src, 'a 10 11 7' + LineEnding + 'b 20 21 22 8' +
    LineEnding + 'c 31' + LineEnding + 'd 50 8' + LineEnding);
end;

procedure TE2EAnonMethodTests.TestRun_BlockVar_InGenericMethod_PerIteration;
const
  Src = '''
    program P;
    type
      TProc = reference to procedure;
      TBox<T> = class
        Items: array[0..2] of T;
        Procs: array[0..2] of TProc;
        procedure Fill;
        procedure Show;
      end;
    procedure TBox<T>.Fill;
    var
      I: Int;
    begin
      for I := 0 to 2 do
      begin
        var N: Int := I * 10;
        var Twice: Int := N * 2;
        Procs[I] := procedure begin WriteLn(N, ' ', Twice) end;
      end;
    end;
    procedure TBox<T>.Show;
    var
      I: Int;
    begin
      for I := 0 to 2 do Procs[I]();
    end;
    var
      B: TBox<Int>;
      S: TBox<string>;
    begin
      B := TBox<Int>.Create();
      B.Fill(); B.Show();
      S := TBox<string>.Create();
      S.Fill(); S.Show();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '0 0' + LineEnding + '10 20' + LineEnding + '20 40' + LineEnding +
    '0 0' + LineEnding + '10 20' + LineEnding + '20 40' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_AggregateResult_IntoCapturedVariable;
const
  Src = '''
    program P;
    type
      TRes = record Code: Int; Text: string; end;
      TBig = (b00,b01,b02,b03,b04,b05,b06,b07,b08,b09,b10,b11,b12,b13,b14,b15,
              b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,
              b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,
              b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,
              b64,b65,b66,b67,b68,b69);
      TBigSet = set of TBig;
      TArr = array[0..3] of Int;
      TProc = reference to procedure;
      TMakeFn = reference to function(N: Int): TRes;
      IMaker = interface
        function Make(N: Int): TRes;
      end;
      TBase = class(IMaker)
        function Make(N: Int): TRes; virtual;
        function GetProp(): TRes;
        property Prop: TRes read GetProp;
      end;
      TDerived = class(TBase)
        function Make(N: Int): TRes; override;
        procedure Probe();
      end;
    function MakeRes(N: Int): TRes;
    begin Result.Code := N; Result.Text := 'r' + IntToStr(N) end;
    function Bump(const R: TRes): TRes;
    begin Result.Code := R.Code + 1; Result.Text := R.Text + '+' end;
    function MakeSet(): TBigSet;
    begin Result := [b02, b67] end;
    function MakeArr(): TArr;
    begin Result[0] := 10; Result[3] := 13 end;
    function TBase.Make(N: Int): TRes;
    begin Result.Code := N * 10; Result.Text := 'base' end;
    function TBase.GetProp(): TRes;
    begin Result.Code := 42; Result.Text := 'prop' end;
    function TDerived.Make(N: Int): TRes;
    begin Result.Code := N * 100; Result.Text := 'derived' end;
    procedure TDerived.Probe();
    var R: TRes; P: TProc;
    begin
      R := inherited Make(3);
      P := procedure () begin WriteLn('inherited ', R.Code, ' ', R.Text) end;
      P();
    end;
    procedure Show(const ATag: string; const R: TRes);
    begin WriteLn(ATag, ' ', R.Code, ' ', R.Text) end;
    procedure Forms(O: TBase);
    var R1, R2, R3, R4, R5, R6: TRes; S: TBigSet; A: TArr; P: TProc; I: IMaker; F: TMakeFn;
    begin
      I := O;
      F := function (N: Int): TRes begin Result.Code := N + 1000; Result.Text := 'fn' end;
      R1 := MakeRes(1);
      R2 := O.Make(2);
      R3 := I.Make(4);
      R4 := O.Prop;
      R5 := F(5);
      R6 := MakeRes(6);
      R6 := Bump(R6);
      S := MakeSet();
      A := MakeArr();
      P := procedure ()
        begin
          Show('func', R1); Show('method', R2); Show('intf', R3); Show('prop', R4);
          Show('closure', R5); Show('alias', R6);
          WriteLn('set ', b67 in S, ' ', b03 in S);
          WriteLn('arr ', A[0], ' ', A[3]);
        end;
      P();
    end;
    procedure Inside;
    var R: TRes; P: TProc; I: Int;
      procedure Nested;
      begin R := MakeRes(8) end;
    begin
      R := MakeRes(0);
      P := procedure () begin R := MakeRes(7) end;
      P();
      Show('in-closure', R);
      Nested();
      Show('in-nested', R);
      for I := 1 to 3 do
        R := MakeRes(I);
      Show('loop', R);
    end;
    procedure ViaVar(var R: TRes);
      procedure Nested;
      begin R := MakeRes(9) end;
    begin
      Nested();
      Show('varparam', R);
    end;
    var D: TDerived; X: TRes;
    begin
      D := TDerived.Create();
      Forms(D);
      D.Probe();
      Inside();
      ViaVar(X);
      Show('after-var', X);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'func 1 r1' + LineEnding +
    'method 200 derived' + LineEnding +
    'intf 400 derived' + LineEnding +
    'prop 42 prop' + LineEnding +
    'closure 1005 fn' + LineEnding +
    'alias 7 r6+' + LineEnding +
    'set True False' + LineEnding +
    'arr 10 13' + LineEnding +
    'inherited 30 base' + LineEnding +
    'in-closure 7 r7' + LineEnding +
    'in-nested 8 r8' + LineEnding +
    'loop 3 r3' + LineEnding +
    'varparam 9 r9' + LineEnding +
    'after-var 9 r9' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_StaticMethodClosure_BareStaticMembers;
const
  Src = '''
    program sc2;
    uses SysUtils;
    type
      TProc = reference to procedure();
      TFunc = reference to function(X: Int): Int;
      TU = class
        static var Count: Int;
        static procedure Say(const S: string);
        static function Twice(X: Int): Int;
        static procedure Run();
      end;
    static procedure TU.Say(const S: string); begin Count := Count + 1; WriteLn(S); end;
    static function TU.Twice(X: Int): Int; begin Result := X * 2; end;
    static procedure TU.Run();
    var
      P: TProc;
      F: TFunc;
      Tag: string;
      procedure Nested();
      var Q: TProc;
      begin
        Q := procedure() begin Say('nested ' + IntToStr(Twice(4))); end;
        Q();
      end;
    begin
      Tag := 'tag';
      P := procedure()
           var Inner: TProc;
           begin
             Say('closure ' + Tag);
             Inner := procedure() begin Say('inner ' + IntToStr(Count)); end;
             Inner();
           end;
      P();
      F := function(X: Int): Int begin Result := Twice(X) + Count; end;
      WriteLn(F(10));
      Nested();
    end;
    begin
      TU.Run();
      WriteLn(TU.Count);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'closure tag' + LineEnding + 'inner 1' + LineEnding +
    '22' + LineEnding + 'nested 8' + LineEnding + '3' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CapturedRecordParam_OwnerAccess;
const
  Src = '''
    program caprec;
    uses SysUtils;
    type
      TBox = class
        N: Int;
        constructor Create(AN: Int);
      end;
      TInner = record A, B: Int32; end;
      TRec = record
        Tag: string;
        K: Int32;
        J: Int32;
        Box: TBox;
        Sub: TInner;
      end;
      TSmall = record K, J: Int32; end;
      TBig = record A, B, C, D: Int64; S: string; end;
      TArr = array[0..2] of Int32;
      TPt = record
        X, Y: Int32;
        procedure Show(Q: TPt);
      end;
      TProc = reference to procedure;

    constructor TBox.Create(AN: Int); begin N := AN; end;

    procedure ShowRec(const R: TRec);
    begin
      WriteLn('show ', R.Tag, ' ', R.K, ' ', R.J, ' ', R.Box.N, ' ', R.Sub.A, ' ', R.Sub.B);
    end;

    procedure ByVal(R: TRec);
    var F: TProc;
    begin
      WriteLn('v1 ', R.K, ' ', R.J, ' ', R.Box.N, ' ', R.Sub.B, ' ', R.Tag);
      F := procedure
           begin
             WriteLn('vc ', R.Tag, ' ', R.J, ' ', R.Box.N, ' ', R.Sub.A);
             R.K := R.K + 100;
           end;
      F();
      WriteLn('v2 ', R.K);
      R.J := 77;
      R.Sub.A := 88;
      R.Tag := 'changed';
      F();
      ShowRec(R);
    end;

    procedure ByConst(const R: TRec);
    var F: TProc;
      procedure Nested();
      begin
        WriteLn('cn ', R.K, ' ', R.Tag);
      end;
    begin
      WriteLn('c1 ', R.K, ' ', R.J, ' ', R.Box.N, ' ', R.Tag);
      F := procedure begin WriteLn('cc ', R.Tag, ' ', R.J); end;
      F();
      ShowRec(R);
      Nested();
      WriteLn('c2 ', R.Sub.A + R.Sub.B);
    end;

    procedure Small(S: TSmall);
    var F: TProc;
    begin
      WriteLn('s1 ', S.K, ' ', S.J);
      F := procedure begin WriteLn('sc ', S.J); S.J := S.J + 1; end;
      F();
      WriteLn('s2 ', S.J);
    end;

    procedure SmallC(const S: TSmall);
    var F: TProc;
    begin
      WriteLn('t1 ', S.K, ' ', S.J);
      F := procedure begin WriteLn('tc ', S.K + S.J); end;
      F();
    end;

    procedure Big(B: TBig);
    var F: TProc;
    begin
      WriteLn('b1 ', B.A, ' ', B.D, ' ', B.S);
      F := procedure begin WriteLn('bc ', B.C, ' ', B.S); end;
      F();
      B.D := 44;
      WriteLn('b2 ', B.D);
    end;

    procedure Arr(A: TArr);
    var F: TProc;
    begin
      WriteLn('a1 ', A[0], ' ', A[2]);
      F := procedure begin WriteLn('ac ', A[1]); A[2] := 99; end;
      F();
      WriteLn('a2 ', A[2]);
    end;

    procedure TPt.Show(Q: TPt);
    var F: TProc;
    begin
      WriteLn('m1 ', X, ' ', Q.Y);
      F := procedure begin WriteLn('mc ', Q.X + Q.Y); end;
      F();
      WriteLn('m2 ', Self.Y + Q.X);
    end;

    var
      R: TRec;
      S: TSmall;
      B: TBig;
      A: TArr;
      P: TPt;
    begin
      R.Tag := 'yz';
      R.K := 5;
      R.J := 6;
      R.Box := TBox.Create(42);
      R.Sub.A := 1;
      R.Sub.B := 2;
      ByVal(R);
      WriteLn('main ', R.K, ' ', R.J, ' ', R.Tag);
      ByConst(R);
      S.K := 3; S.J := 4;
      Small(S);
      SmallC(S);
      WriteLn('main ', S.J);
      B.A := 10; B.C := 30; B.D := 40; B.S := 'big';
      Big(B);
      A[0] := 7; A[1] := 8; A[2] := 9;
      Arr(A);
      P.X := 11; P.Y := 12;
      P.Show(P);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'v1 5 6 42 2 yz' + LineEnding +
    'vc yz 6 42 1' + LineEnding +
    'v2 105' + LineEnding +
    'vc changed 77 42 88' + LineEnding +
    'show changed 205 77 42 88 2' + LineEnding +
    'main 5 6 yz' + LineEnding +
    'c1 5 6 42 yz' + LineEnding +
    'cc yz 6' + LineEnding +
    'show yz 5 6 42 1 2' + LineEnding +
    'cn 5 yz' + LineEnding +
    'c2 3' + LineEnding +
    's1 3 4' + LineEnding +
    'sc 4' + LineEnding +
    's2 5' + LineEnding +
    't1 3 4' + LineEnding +
    'tc 7' + LineEnding +
    'main 4' + LineEnding +
    'b1 10 40 big' + LineEnding +
    'bc 30 big' + LineEnding +
    'b2 44' + LineEnding +
    'a1 7 9' + LineEnding +
    'ac 8' + LineEnding +
    'a2 99' + LineEnding +
    'm1 11 12' + LineEnding +
    'mc 23' + LineEnding +
    'm2 23' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CapturedRecordParam_ArcBalance;
const
  Src = '''
    program arcprobe;
    type
      TBox = class
        N: Int;
        destructor Destroy(); override;
      end;
      TRec = record Tag: string; K: Int32; Box: TBox; end;
      TArr = array[0..1] of TBox;
      TProc = reference to procedure;
    destructor TBox.Destroy(); begin WriteLn('free ', N); inherited Destroy(); end;
    var Keep: TProc;
    procedure ByVal(R: TRec);
    begin
      WriteLn('in ', R.Box.N);
      Keep := procedure begin WriteLn('keep ', R.Box.N, ' ', R.Tag); end;
      R.Tag := 'local';
      WriteLn('set local');
    end;
    procedure ByConst(const R: TRec);
    var F: TProc;
    begin
      F := procedure begin WriteLn('c ', R.Box.N); end;
      F();
      WriteLn('c-out ', R.K);
    end;
    procedure Arr(A: TArr);
    var F: TProc;
    begin
      F := procedure begin WriteLn('a ', A[1].N); end;
      F();
      WriteLn('a-out ', A[0].N);
    end;
    procedure Raiser(R: TRec);
    var F: TProc;
    begin
      F := procedure begin WriteLn('r ', R.K); end;
      F();
      raise TObject.Create();
    end;
    var R: TRec; A: TArr; B: TBox;
    begin
      B := TBox.Create(); B.N := 1;
      R.Tag := 'x' + Copy('yz', 0, 2); R.K := 3; R.Box := B; B := nil;
      ByVal(R);
      Keep();
      ByConst(R);
      try Raiser(R); except WriteLn('caught'); end;
      R.Box := nil;
      WriteLn('main nil-ed');
      Keep := nil;
      WriteLn('keep dropped');
      A[0] := TBox.Create(); A[0].N := 5;
      A[1] := TBox.Create(); A[1].N := 6;
      Arr(A);
      A[0] := nil; A[1] := nil;
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'in 1' + LineEnding +
    'set local' + LineEnding +
    'keep 1 local' + LineEnding +
    'c 1' + LineEnding +
    'c-out 3' + LineEnding +
    'r 3' + LineEnding +
    'caught' + LineEnding +
    'main nil-ed' + LineEnding +
    'free 1' + LineEnding +
    'keep dropped' + LineEnding +
    'a 6' + LineEnding +
    'a-out 5' + LineEnding +
    'free 5' + LineEnding +
    'free 6' + LineEnding +
    'end' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_CapturedJumboSetParam_OwnerAccess;
const
  Src = '''
    program js;
    type
      TJ = set of 0..200;
      TProc = reference to procedure;
    procedure Q(S: TJ);
    var F: TProc;
    begin
      WriteLn(150 in S, ' ', 3 in S);
      F := procedure begin WriteLn('c ', 150 in S); Include(S, 3); end;
      F();
      WriteLn(3 in S);
    end;
    var S: TJ;
    begin
      S := [150, 7];
      Q(S);
      WriteLn(3 in S);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True False' + LineEnding +
    'c True' + LineEnding +
    'True' + LineEnding +
    'False' + LineEnding, 0);
end;

procedure TE2EAnonMethodTests.TestRun_ClosureInGenericInstance_CleansUp;
const
  Src = '''
    program GenericClosures;
    uses SysUtils;
    type
      TProc0 = reference to procedure;
      TBox = class
        N: Int;
        procedure Show<T>(const A: T; const S: string);
      end;
    procedure G<T>(const A: T);
    var
      P: TProc0;
      S: string;
      V: T;
    begin
      S := 'gen';
      V := A;
      P := procedure
        begin
          WriteLn('closure ', S, ' ', V);
        end;
      P();
    end;
    procedure TBox.Show<T>(const A: T; const S: string);
    var
      P: TProc0;
      V: T;
    begin
      V := A;
      P := procedure
        begin
          WriteLn('method ', S, ' ', V, ' ', N);
        end;
      P();
    end;
    var
      B: TBox;
    begin
      G<Int>(5);
      G<string>('five' + IntToStr(5));
      B := TBox.Create();
      B.N := 9;
      B.Show<Int>(1, 'a' + 'b');
      B.Show<string>('x' + IntToStr(2), 'c');
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    'closure gen 5' + #10 + 'closure gen five5' + #10 +
    'method ab 1 9' + #10 + 'method c x2 9' + #10, 0);
  AssertLeakFreeOnAll(Src, 'method c x2 9');
end;

procedure TE2EAnonMethodTests.TestRun_FoldedConstants_InClosures;
const
  Src = '''
    program P;
    type
      TE = (a, b, c);
      TS = set of TE;
      TB = set of Byte;
      TSub = 0..5;
      TC = class
        function M(): Int;
      end;
    const
      X: TS = [a];
      K: TB = [5, 200];
      None: TE = TE(-1);

    function F(): Int;
    const
      Y = X; Z = X + [c]; Q: TB = [5]; J = K - [200];
      Arr: array[0..1] of TE = (None, b);
      D: array[0..1] of TSub = (TSub(9), 1);
    var
      G: reference to function(): Int;
    begin
      G := function(): Int
      type
        TS = set of Boolean;
      const
        W = 3;
      begin
        WriteLn(TE.a in Y, TE.c in Z, 5 in Q, 200 in J, Ord(Arr[0]), D[0]);
        Result := Ord(TE.a in Y) + W - W
      end;
      WriteLn(a in Y, c in Z, 5 in Q, 200 in J, Ord(Arr[0]), D[0]);
      Result := G()
    end;

    function G<T>(V: T): Int;
    const
      Y = X; Z = X + [c]; Q: TB = [5]; J = K - [200];
      Arr: array[0..1] of TE = (None, b);
      D: array[0..1] of TSub = (TSub(9), 1);
    var
      H: reference to function(): Int;
    begin
      H := function(): Int
      type
        TS = set of Boolean;
      const
        W = 3;
      begin
        WriteLn(TE.a in Y, TE.c in Z, 5 in Q, 200 in J, Ord(Arr[0]), D[0]);
        Result := Ord(TE.a in Y) + W - W
      end;
      WriteLn(a in Y, c in Z, 5 in Q, 200 in J, Ord(Arr[0]), D[0]);
      Result := H()
    end;

    function TC.M(): Int;
    const
      Y = X; Z = X + [c]; Q: TB = [5]; J = K - [200];
      Arr: array[0..1] of TE = (None, b);
      D: array[0..1] of TSub = (TSub(9), 1);
    var
      G: reference to function(): Int;
    begin
      G := function(): Int
      type
        TS = set of Boolean;
      const
        W = 3;
      begin
        WriteLn(TE.a in Y, TE.c in Z, 5 in Q, 200 in J, Ord(Arr[0]), D[0]);
        Result := Ord(TE.a in Y) + W - W
      end;
      WriteLn(a in Y, c in Z, 5 in Q, 200 in J, Ord(Arr[0]), D[0]);
      Result := G()
    end;

    begin
      WriteLn(F() + G<Byte>(1) + TC.Create().M())
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'TrueTrueTrueFalse-19' + #10 +
    'TrueTrueTrueFalse-19' + #10 +
    'TrueTrueTrueFalse-19' + #10 +
    'TrueTrueTrueFalse-19' + #10 +
    'TrueTrueTrueFalse-19' + #10 +
    'TrueTrueTrueFalse-19' + #10 +
    '3' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_InnerConstantHidesOuter_InClosure;
const
  Src = '''
    program P;
    type TB = set of Byte; TR = record N: Int; end;
    procedure Outer();
    const N = 1; A: array[0..1] of Int = (1, 2); S: TB = [1]; R: TR = (N: 1); X = 'x';
      procedure Q();
      const N = 'n'; A: array[0..0] of string = ('in'); S: TB = [2]; R: TR = (N: 2); X = 2.5;
      var G: reference to procedure();
      begin
        G := procedure() begin WriteLn(N, A[0], Ord(2 in S), R.N, X) end; G()
      end;
    begin Q(); WriteLn(N, A[1], Ord(1 in S), R.N, X) end;
    begin Outer() end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'nin122.5' + #10 +
    '1211x' + #10, 0);
end;

procedure TE2EAnonMethodTests.TestRun_NestedVariable_NamedAsCapturedOne;
const
  Src = '''
    program P;
    procedure Outer();
    var
      X: Int8;
      G: reference to procedure();
      procedure Mid();
      var
        X: Int8;
        procedure Inner();
        begin
          X := -1
        end;
      begin
        X := 5;
        Inner();
        WriteLn(X, X < 0)
      end;
    begin
      X := 7;
      G := procedure() begin WriteLn(X) end;
      Mid();
      G()
    end;
    begin
      Outer()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '-1True' + #10 +
    '7' + #10, 0);
end;

initialization
  RegisterTest(TE2EAnonMethodTests);

end.
