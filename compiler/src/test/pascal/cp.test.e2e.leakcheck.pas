{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.leakcheck;

{ E2E tests for the --debug leak tracker.
  Verifies that _LeakTrackerEnable is activated in debug builds,
  that leaked objects are reported on exit, and that cleanly-released
  objects produce no report. }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2ELeakCheckTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { A fresh constructor result as the receiver of a method returning an
      aggregate -- TT.Create().GetB() (a record), .GetI() (an interface), .GetFn()
      (a closure) -- read, assigned or discarded, frees the instance after the
      call.  It has no owner but the call, so it must be pinned and released;
      arm64 leaked it for a record result, x86-64 for an interface result. }
    procedure TestDebug_CtorResultReceiver_AggregateResults_NoLeak;
    { a managed static array from a getter passed as an open array releases its
      elements }
    procedure TestDebug_StaticArrayGetterOpenArrayArg_NoLeak;
    { captured managed variables assigned in the declaring routine and in a
      closure keep exactly one owner: nothing leaks and nothing is freed twice }
    procedure TestDebug_CapturedManagedVars_NoLeak;
    { every field kind read off an owned transient instance releases the
      instance exactly once, however many such reads one statement holds }
    procedure TestDebug_OwnedTransientBase_EveryFieldKind_NoLeak;
    { for-in over collections reached through calls releases every result and
      the reference it holds on a borrowed array }
    procedure TestDebug_ForInThroughCall_NoLeak;
    { record call results (string and dyn-array fields) as address bases in every
      call form release what they own: a getter's result (O.R.A[1]) leaked a
      string on arm64 }
    procedure TestDebug_RecordCallAddressBases_NoLeak;
    procedure TestDebug_DiscardedResultsEveryKind_NoLeak;
    procedure TestDebug_StaticAggregateMembers_NoLeak;
    procedure TestDebug_InterfaceGettersStatics_NoLeak;
    procedure TestDebug_AggregateScalarContexts_NoLeak;
    { the P6 aggregate forms above under the --debug leak tracker }
    procedure TestDebug_ExprCalleeAggregates_NoLeak;
    { owned transients only tested or passed on: an implicit-Self procedural
      FIELD call's result, and an object compared, is-tested or Assigned }
    procedure TestDebug_ImplicitSelfProcFieldResult_NoLeak;
    { owned transients written through property SETTERS -- a class, an
      interface and a class-narrowed-to-interface value, plain / indexed /
      default / bare, and an owned-transient RECEIVER (P3-1,
      BUG-20261011-intf-prop-setter): each +1 is released after the call }
    procedure TestDebug_OwnedTransientSetterValues_NoLeak;
    { a string-returning function called as a statement releases the result
      it discards (x86-64 released only a class result) }
    procedure TestDebug_DiscardedStringResult_NoLeak;
    { GH #280: a case over an owned string (a call result) releases it whether
      a branch matches, the else block runs, or the body leaves by Exit,
      Continue or a raise.  x86-64 never released it; arm64 missed the early
      exits. }
    procedure TestDebug_CaseOnOwnedString_NoLeak;
    { P3 owned-transient corners, each leaked or was NotYet:
      ClassName / ClassType / Supports / is-free `as` and hard casts of a
      call result; a constructor result as a receiver; Free of a getter read
      and through an owned base; a var argument through an owned base;
      OrdAt of a string transient; an owned value into [Weak] targets }
    procedure TestDebug_OwnedTransientCastsAndTests_NoLeak;
    procedure TestDebug_CtorResultReceiver_NoLeak;
    procedure TestDebug_FreeAndVarArgThroughOwnedBase_NoLeak;
    procedure TestDebug_OrdAtStringTransient_NoLeak;
    procedure TestDebug_OwnedIntoWeakTargets_NoLeak;
    { @MakeObj().N: the owned base is released at the statement end
      (x86-64 leaked it; arm64 was NotYet) }
    procedure TestDebug_AddrOfOwnedTransientField_NoLeak;
    { method pointers and closures copied between locals, globals, fields,
      record fields, elements, P^, captures and var params -- both halves,
      closures retaining their env (x86-64 copied the source ADDRESS or one
      half and crashed; arm64 refused most sources and every element store) }
    procedure TestDebug_MethodPtrAndClosureCopies_NoLeak;
    { MakeObj().S := V / MakeObj().P := @Hello release the owned receiver
      (x86-64 leaked it); A := G with A a static-array field of Self (x86-64
      crashed the compiler); R.F := [a, b] into a record field of Self }
    procedure TestDebug_FieldStoresThroughCallsAndSelf_NoLeak;
    { method pointers, closures (literals included), dyn arrays and floats
      stored into ARRAY-FIELD elements, through Self and through an owned
      call receiver (both ISAs refused or miscompiled most of them) }
    procedure TestDebug_ArrayFieldElementStores_NoLeak;
    { for-in over every collection form -- fields, Self fields, var params,
      captures, P^, elements, dyn-array / string / class CALL results, jumbo
      sets, float and HFA-record enumerator Currents, an empty string --
      with String, interface, closure and jumbo-set elements (arm64 refused
      most; x86-64 crashed on a global interface loop variable and on an
      empty string, read a float Current as 0.0, and leaked or re-evaluated
      call collections) }
    procedure TestDebug_ForInForms_NoLeak;
    procedure TestDebug_ForInStaticArrayElem_NoLeak;
    procedure TestDebug_ForInStaticArrayElem_MoreForms_NoLeak;
    { for X in Call() do over a class collection, left by Exit, Exit(X),
      Break, or an exception caught inside the routine with the loop run
      again: the collection the call returned is released on every path (it
      was released only at the loop's end, so leaving the routine from
      inside the loop leaked it and everything it held).  An exception
      propagating out of the routine is BUG-20261028-money-mismatch-raise-
      leaks. }
    procedure TestDebug_ForInOwnedCollection_ExitPaths_NoLeak;
    { a literal written in a method that never uses Self, kept in the
      object's own graph (a signal wrapping its handlers in its own
      methods): the closures do not keep the object alive.  Self was
      captured strongly whatever the body used, a reference cycle. }
    { BUG-20261105-leaktrack-setlength-dynarray: a dynamic array built by
      SetLength (or Copy, +, Concat, Delete, Insert) is tracked, so a leaked
      one is reported and every released one is not }
    procedure TestDebug_DynArray_LeakReported;
    procedure TestDebug_DynArray_EveryBuildPath_NoLeak;
    { a discarded dynamic-array result of a method called on a receiver or
      through an interface is released (the tracker made it visible) }
    procedure TestDebug_DiscardedResults_ReceiverAndInterface_NoLeak;
    { a [Weak] or [Unretained] class field of a record -- a local, through a
      var parameter -- takes no reference: its target is freed when its last
      owner goes, and the [Weak] field then reads nil }
    procedure TestDebug_NonOwningRecordField_TakesNoReference;
    procedure TestDebug_MethodLiteral_SelfUnused_NoCycle;
    { every way a literal reaches its method's Self -- field read and
      write, method call as statement and expression, property, explicit
      Self, inherited, @Method, a nested literal, for-in over a field, a
      field as a var argument, an array field, Self as an argument, a
      field as receiver, a function literal's Result -- still keeps the
      object alive while only the closure holds it }
    procedure TestDebug_MethodLiteral_SelfUses_KeepAlive;
    { an interface-returning call as a scalar operand (GetI() <> nil,
      Assigned(O.GetI()), O.GetI() = L) and an interface read through an
      owned transient receiver (MkObj().GetI(), MkObj().FIntf, MkObj().P[I]):
      x86-64 crashed on the operand (no sret buffer) and leaked the
      receiver; arm64 leaked the operand's result and rejected an itab
      receiver (L.Me() <> nil); x86-64 rejected Result := G.FIntf }
    procedure TestDebug_IntfCallOperands_NoLeak;
    { an owned class call result narrowed to an interface -- into a local, a
      field, an implicit-Self field, a function Result and an interface
      argument -- is consumed, not retained a second time (x86-64 leaked one
      object per store, and passed the argument without its itab) }
    procedure TestDebug_OwnedClassToInterface_NoLeak;
    procedure TestDebug_OwnedClassTested_NoLeak;
    procedure TestDebug_NoLeak_NoReport;
    procedure TestDebug_ExceptionHandlerVar_NoLeakNoOverRelease;
    { BUG-20260720-exception-object-leak: a handler with NO bound variable (bare
      except, on-Type-no-var, else branch) left the raised exception orphaned
      (created rc=0, only borrowed, never released) — leaking Exception (rc=0). }
    { BUG-20260720-managed-record-self-assign: R := R must be leak-free (the
      native release-dest step used to zero + orphan the +1-retained field). }
    procedure TestDebug_ManagedRecordSelfAssign_NoLeak;
    procedure TestDebug_ExceptionNoVarHandler_NoLeak;
    procedure TestDebug_ExceptionNoVarHandler_NonLocalExit_NoLeak;
    procedure TestRun_BareReraise_AfterNestedHandledException;
    procedure TestDebug_ConstructorWithArgs_NoDoubleAddRef;
    procedure TestDebug_LeakedObject_ReportedOnExit;
    procedure TestDebug_MultipleLeaks_AllReported;
    procedure TestDebug_CycleRetained_Reported;
    procedure TestRelease_NoReport_WhenDebugOff;
    procedure TestDebug_LeakReport_IncludesUnitAndLine_Native;
    procedure TestDebug_StringLeak_Reported;
    procedure TestDebug_StringClean_NoReport;

    { obj.Field := MakeClass() consumes the call's +1 — no leak per store. }
    procedure TestDebug_ClassFieldFromCall_NoLeak;

    { local := MakeClass() consumes the call's +1 — no leak per assignment.
      Pins the native class-assignment AddRef elision. }
    procedure TestDebug_FuncReturnAssign_NoLeak;
    { MakeClass() called in statement position discards its +1 result — it must
      be released or one object leaks per call. }
    procedure TestDebug_DiscardedClassReturn_NoLeak;
    { X := Call().ClassField must keep the field value valid past the base
      release (a use-after-free before the deferred-base-release fix) and not
      leak.  The correct output (42) is asserted, not just the leak report. }
    procedure TestDebug_CallResultClassFieldRead_NoUseAfterFree;
    { BUG-049: a class-field read off an owned transient in an UNBRACKETED
      statement context (a call argument, an if condition, and — per iteration
      — a loop condition) must still release the transient.  Every statement is
      flush-bracketed, and loop conditions flush per iteration, so none leak. }
    procedure TestDebug_TransientFieldInCallArg_NoLeak;
    { owned string transients as call arguments: a call nested in an argument
      parks its own transients above the enclosing call's, and a call may
      take more than eight of them }
    procedure TestDebug_NestedOwnedStringTransientArgs_NoLeak;
    { a string appended in place, moved by the allocator as it grows, is
      tracked at its new address: nothing is reported }
    procedure TestDebug_SelfAppend_NoLeak;
    { the string a for-in iterates is held for the loop and released after
      it, by Exit from inside the loop and by a raise out of it }
    procedure TestDebug_ForInStringSnapshot_NoLeak;
    { owned class transients (call results) as call arguments are released
      after the call }
    procedure TestDebug_OwnedClassTransientArgs_NoLeak;
    { a record or interface result discarded through a procedural value (a
      method pointer, closure, plain pointer or procedural field) lands in a
      scratch buffer and its managed contents are released }
    procedure TestDebug_DiscardedAggregateThroughProcValue_NoLeak;
    { an interface returned through a plain procedural variable or a closure,
      assigned, passed on, used as a receiver and discarded: every position
      takes the owned (+1) reference and lets go of it }
    procedure TestDebug_InterfaceThroughProcValue_NoLeak;
    { a discarded string, object, interface or closure result of a method
      called on a NAMED receiver (C.Make();) is released -- the statement's
      return type was recorded only for a record, so every other kind leaked
      and a closure had no x8 buffer }
    procedure TestDebug_DiscardedResultOnNamedReceiver_NoLeak;
    { closures RETURNED by calls -- an implicit-Self method, a procedural
      variable, a plain function -- called, kept and discarded }
    procedure TestDebug_ClosureReturningCalls_NoLeak;
    procedure TestDebug_TransientFieldInIfCond_NoLeak;
    procedure TestDebug_TransientFieldInWhileCond_NoLeak;
    { A deep chain MakeIt().A.B.N reads a scalar off a base that is itself two
      field-reads off an owned transient.  Each intermediate owned transient's
      release must be deferred to statement end so none leak, while the value
      still survives (no UAF) (BUG-003). }
    procedure TestDebug_DeepChainFieldRead_NoLeak;
    { Multiple same-named typed handlers share one slot — no over-release. }
    procedure TestDebug_MultiHandlerVar_NoOverRelease;
    { for-in over a TList: GetEnumerator's +1 result must be transferred
      into the loop slot, not re-retained — one enumerator leaked per
      loop otherwise. }
    procedure TestDebug_ForInEnumerator_NoLeak;
    procedure TestDebug_ForInEnumerator_NoLeak_Native;
    { Objects allocated inside generic method bodies must be attributed
      to the unit that DECLARES the template (the line number already
      refers to the template source), not the instantiating unit. }
    procedure TestDebug_GenericAllocSite_ReportsDefiningUnit_Native;
    { The same for generic RECORD methods and generic FUNCTIONS
      (BUG-014) }
    procedure TestDebug_GenericRecordAndFuncAllocSite_ReportsDefiningUnit;
    { An interface-returning call passed directly as an argument — Show(Make())
      — hands the callee an owned (+1) fat pointer it borrows; the caller must
      release it after the call or one instance leaks. }
    procedure TestDebug_IntfCallResultArg_NoLeak_Native;
    { A call/getter result used as a field-access receiver must be released
      after the field load.  L[I].HitPoints — the TList<T>.Get getter returns
      +1, the field is read, then the transient base must be released. }
    procedure TestDebug_ReceiverFieldAccess_NoLeak;
    { A static array of interfaces (array[0..N] of IFoo): the elements are
      ARC-managed but the scope-exit cleanup previously skipped tyStaticArray
      locals entirely, so every stored element leaked on BOTH backends.  The
      fix releases each element at scope exit. }
    procedure TestDebug_StaticArrayOfInterface_NoLeak;
    { BUG-016 stage 2: static-array-of-CLASS/STRING/RECORD locals are
      released at scope exit (previously only interface elements were). }
    procedure TestDebug_StaticArrayOfClass_NoLeak;
    procedure TestDebug_StaticArrayOfString_NoLeak;
    procedure TestDebug_StaticArrayOfRecord_NoLeak;
    { Same, when the block is left via an exception caught in-function:
      the handler completes, the epilogue walk must still release. }
    procedure TestDebug_StaticArrayOfClass_ExceptionExit_NoLeak;
    { THE double-free guard for BUG-016: a static array whose elements are
      constructed and then MANUALLY .Free'd (the elfwriter RelaBuf shape),
      freed a second time (simulating the scope-exit release landing on top
      of a manual free), then 16 further allocations churned through the
      free list writing/reading a sentinel.  Without the allocation churn a
      double-free passes vacuously.  Requires A[I].Free() to NIL the element
      slot; must pass at EVERY stage of the BUG-016/017 work. }
    procedure TestDebug_StaticArrayManualFree_NoDoubleFree;
    { PROGRAM-LEVEL static arrays of managed elements.  Every test above
      wraps its array in a `procedure Run()`, so they all exercise the
      procedure-frame ARC walk (which drives off Body.Decls).  A
      program-level var is registered as a GLOBAL instead, and the native
      x86-64 main-body cleanup (EmitGlobalReleases) walks FDataGlobals with
      a kind chain that covered string/class/dyn-array/interface/record but
      NOT tyStaticArray — so a program-level managed array leaked every
      element on native while QBE (one shared cleanup routine) was correct.
      These pin the global-addressing arm. }
    procedure TestDebug_ProgramLevelStaticArrayOfClass_NoLeak;
    procedure TestDebug_ProgramLevelStaticArrayOfString_NoLeak;
    procedure TestDebug_ProgramLevelStaticArrayOfInterface_NoLeak;
    procedure TestDebug_ProgramLevelStaticArrayOfRecord_NoLeak;
    { The program-level twin of TestDebug_StaticArrayManualFree_NoDoubleFree,
      including the 16-allocation sentinel churn: without the churn a
      double-free at main_exit would pass vacuously. }
    procedure TestDebug_ProgramLevelStaticArrayManualFree_NoDoubleFree;
    { Program-level array live across a caught exception.  NOTE: a caught
      exception currently leaks its `Exception (rc=0)` object on BOTH
      backends (filed separately), so this test matches on the ELEMENT class
      name rather than the bare word 'leak'. }
    procedure TestDebug_ProgramLevelStaticArray_ExceptionExit_NoLeak;
    { BUG-017: static-array-of-managed FIELDS — record local, by-value
      record param (copy must retain), and class field (cleanup fn). }
    procedure TestDebug_RecordStaticArrayField_NoLeak;
    procedure TestDebug_RecordStaticArrayField_ByValueParam_NoLeak;
    procedure TestDebug_ClassStaticArrayField_NoLeak;
    { A string-returning call result passed DIRECTLY to a BY-VALUE string
      parameter — SinkVal(MakeStr(I)) — hands the callee an owned (+1) temp it
      only co-owns (entry retain / exit release nets to zero); the CALLER must
      release the temp after the call or one string leaks per call.  Covers
      plain procedure calls and method calls (the TList<string>.Add shape that
      leaked ~10 strings per directory-watcher poll in luhmann).  QBE already
      balances this via EmitOwnedArgReleases; pins the native fix. }
    procedure TestDebug_ValueStrCallResultArg_NoLeak_Native;
    { An owned (+1) string temp passed to a BUILT-IN — FileAge(PathOf()),
      Trim(Get()), Length(Make()), StrToInt(Make()), nested
      LowerCase(Trim(Make())) — the built-in emission paths call straight into
      the RTL and historically never released the argument temp (both
      backends).  One string leaked per call; the luhmann directory watcher
      hit this once per note per poll via FileAge(AbsPathOf(Id)). }
    procedure TestDebug_BuiltinOwnedStrArg_NoLeak_Native;
    { rc=0 string transients (built-in results, _StringConcat results — all
      StrAlloc buffers with RefCount = 0) leak INVISIBLY: a bare
      _StringRelease drives the count to -1 = IMMORTAL, and the leak tracker
      never saw the block (it registers on the 0 -> 1 AddRef).  Disposal must
      be AddRef + Release.  Because the tracker is blind to a regression
      here, this test pins the fix through the ALLOCATOR instead: 50k
      iterations of the shapes that used to leak one 48-byte buffer each
      (inline concat operand, user-call concat operand, nested built-in arg,
      concat-as-built-in-arg) would grow the arena count by ~150; the fixed
      compiler keeps it flat. }
    procedure TestDebug_StrTransientDispose_NoArenaGrowth_Native;
    { A string-returning call/getter used DIRECTLY as a Write/WriteLn argument
      (WriteLn(GetBar)) returns a fresh +1 string that _SysWriteStr only borrows.
      EmitWrite previously never released it, leaking one string per call.  The
      fix releases the owned string transient after the write. }
    procedure TestDebug_WriteLnCallArg_NoLeak;
    { Anonymous-method capture (Phase 2): the heap environment record must be
      allocated once and released exactly once — the enclosing frame drops its
      reference at exit and the escaped closure drops the last one when the
      closure slot is released. }
    procedure TestDebug_ClosureEnv_ReleasedExactlyOnce;
    procedure TestDebug_ClosureArgBalance_NoLeak;
    procedure TestDebug_LinqLite_ProducedLists_NoLeak;
    { Phase 3: a closure capturing Self stored in the receiver's OWN field
      forms the documented strong cycle Self -> field -> env -> Self.  It
      MUST leak (asserted) until [Weak] capture (Phase 5) provides the
      break; this pins the behaviour as intentional. }
    procedure TestDebug_ClosureSelfCycle_LeaksByDesign;
    { Phase 3: a coerced method pointer strong-retains its receiver; when
      the closure slot dies, the receiver must be released — no leak. }
    procedure TestDebug_MethodPtrCoercion_NoLeak;
    { Phase 4: every loop iteration allocates a fresh BLOCK env; each must
      be released exactly once (overwritten closure slot releases the
      previous env; the tracking slot releases the last). }
    procedure TestDebug_BlockEnvPerIteration_NoLeak;
    { Phase 5: the same self-storing closure as the leaks-by-design test,
      but with [Weak Self] — the cycle is broken, zero leaks. }
    procedure TestDebug_ClosureWeakSelfCycle_NoLeak;
    { A captured string is an ARC slot inside the env record: the env cleanup
      proc must release it, and closure-body reassignment must go through the
      string retain/release store path. }
    procedure TestDebug_ClosureCapturedString_NoLeak;

    { ---- Per-unit ARC teardown (<Unit>_fini) ----
      Managed UNIT-scope globals must be released at program exit.  These
      tests shell out to the REAL compiler binary and build with the DEFAULT
      incremental separate-compilation path (`--output`, no --no-incremental):
      that is the path where unit globals never reach the program TU's data
      globals, so main used to emit no release walk for them (and QBE emitted
      none in any mode).  The in-process harnesses (CompileAndRunWithRTLDebugOn)
      take the whole-program path, where native looked correct — verifying
      there would pass vacuously.  Allocation happens in a procedure called
      from main, never in an initialization section (_LeakTrackerEnable runs
      after unit inits, so init-time allocations are invisible to the
      tracker). }
    procedure TestDebug_UnitGlobalStaticArrayOfString_NoLeak;
    procedure TestDebug_UnitGlobalScalarString_NoLeak;
    procedure TestDebug_UnitGlobalClass_NoLeak;
    { Implementation-section private global: invisible to main's TU even in
      whole-program mode — only the unit's own <Unit>_fini can reach it.
      This is the case that justifies the per-unit fini design. }
    procedure TestDebug_UnitImplementationGlobal_NoLeak;
    { Two units, each holding a global object whose destructor prints:
      finalisation must run in REVERSE init order (last initialised, first
      finalised). }
    procedure TestDebug_TwoUnits_FiniReverseOrder;
    { A unit's user `finalization` block must run at exit — before the unit's
      globals are released, so it can still read them. }
    procedure TestDebug_FinalizationSection_RunsBeforeRelease;
    { The program's own globals are released FIRST at exit, before any unit
      is finalised: the program body runs after every unit's initialisation,
      so it is torn down before them (reverse initialisation order, as in
      FPC).  An object held by a program global -- an
      application, and a thread it owns -- used to outlive the units it
      uses, and its destructor read their already-released globals. }
    procedure TestDebug_ProgramGlobals_ReleasedBeforeUnitFinalization;
    { the program's variables are released in the order they are declared,
      whatever their types, and its static variables after them; a static
      array of objects is among those }
    procedure TestDebug_ProgramGlobals_ReleasedInDeclarationOrder;
    { BUG-20261214-halt-skips-finalization: Halt(N) runs the same teardown
      as the end of the program -- the program's globals, then every unit's
      finalization section and globals in reverse initialisation order --
      before it exits with N.  It used to call exit() directly, so no
      finalization ran and every global leaked. }
    procedure TestDebug_Halt_RunsTeardown;
    { Halt called from a finalization section ends the program with its
      code; the teardown already in progress is not started again. }
    procedure TestDebug_Halt_InFinalization_RunsTeardownOnce;
    { BUG-20260720-sret-assign-old-fields-leak: repeatedly assigning a record-
      returning call into the SAME destination leaked the destination's OLD
      managed fields (one string per overwrite) on native, because the sret
      write overwrote them without releasing.  Covers the static-function,
      free-function, and method-call arms, plus the aliasing forms (dest = arg /
      dest = receiver) which must stay correct AND leak-free. }
    procedure TestDebug_SretReassign_NoLeak;
    { BUG-20261219-weak-read-race: every weak read form -- local, field,
      implicit-Self, global, interface, captured, as value, receiver, base,
      argument, cast, compare -- takes and drops its _WeakLoad reference
      evenly, and the objects die when their last owner goes }
    procedure TestDebug_WeakReadsEveryConstruct_NoLeak;
    { a weak read in a loop condition, a for bound, a for-in source or a
      case selector releases its reference on every iteration }
    procedure TestDebug_WeakReadsInLoops_NoLeak;
    { a raise operand's deferred releases -- a weak read (a variable, a field
      of Self, a field of an object), a base a field is read off (a call
      result, BUG-049) -- are released before _Raise: the target is not kept
      alive, the transient dies, and the exception survives its handler }
    procedure TestDebug_RaiseOperandReads_NoLeak;
    { a method pointer bound to a [Weak] receiver -- a variable, a global, a
      field of Self, a field of an object -- reads it through _WeakLoad,
      calls the right virtual method, and leaves no reference behind }
    procedure TestDebug_WeakMethodPointerReceivers_NoLeak;
    procedure TestDebug_LeakAfterManyLiveObjects_Reported;
    { the managed result of inherited F(...) is owned like any call's: stored,
      returned, passed, concatenated, compared, a receiver, or dropped }
    procedure TestDebug_InheritedCallResult_NoLeak;
    { Exit from a for-in releases the base its collection was read off, once,
      through nested loops and finally blocks, after the finally ran }
    procedure TestDebug_ExitFromForIn_NoLeak;
    { a case selector is still right after the release of the object it was
      read off, whose destructor uses every scratch register }
    procedure TestDebug_CaseSelectorOffTransient;
    procedure TestDebug_VarPathBaseBeforeRaisingArgument_NoLeak;
    { a managed record of more than 32 bytes from an inherited call, through
      Exit or by the statement form fills a buffer of its own size, and its
      fields are released once, whatever it is stored in }
    procedure TestDebug_LargeRecordResults;
    { a record, interface or closure returned through a procedural field,
      through a captured procedural variable or through a var parameter one:
      owned once, whatever takes it }
    procedure TestDebug_RecordThroughProcFields;
    { a dynamic array a for-in walks, from a call or held while the loop
      runs, is released once by the end of the loop, Exit, Break and a raise }
    procedure TestDebug_ForInArrayFromCall_NoLeak;
    { a raise statement in the body of a for-in leaves what the loop holds
      to the unwinder, which releases it once: raised there, from a call
      after it, in a case, nested, caught or re-raised in the loop }
    procedure TestDebug_RaiseInForIn_NoLeak;
    { a loop condition reading a field of any type off a call result releases
      the object on every pass (x86-64 leaked one per pass for fields that are
      not objects) }
    procedure TestDebug_LoopConditionFieldOfTransient;
    { Static arrays from inherited calls, as values, arguments, subscripts,
      in a for-in and discarded: the elements leaked on arm64, and on
      x86-64 an argument got no result buffer and crashed }
    procedure TestDebug_StaticArrayFromInheritedCall;
    { A string key from a call in an indexed property read, D[K()].N,
      D[Self.T()], D[inherited T()] and D.Items[K()]: the key leaked }
    procedure TestDebug_PropertyKeyFromCall;
    { A destructor that raises: the instance's fields are released and its
      memory freed, and the exception propagates (the fields of the
      instance leaked, children included).  Plain release, a discarded
      call result, a release in a try..finally, during another
      exception's unwinding (which the new exception replaces), at Exit
      from a for-in, and caught next to the release }
    procedure TestDebug_RaisingDestructorFreesInstance;
    { A temporary open across a try inside its statement (a for-in's array
      around a try in the loop body) is released when a handler outside
      the statement, in the same routine, catches (it leaked), and kept
      when the inner handler lets the loop go on }
    procedure TestDebug_RangeSpanningInnerTryReleased;
    { A finally body that raises on the exception path replaces the
      exception in flight, which is released (it leaked): a raise in the
      finally, one replaced again by a handler, one caught inside the
      finally, Exit and Continue out of the finally, nested finally
      bodies, and a loop }
    procedure TestDebug_FinallyReplacesException;
    { An element whose destructor raises while a dynamic array is released:
      the other elements are released, the array freed, and the exception
      propagates (the rest leaked).  Arrays of objects, of records holding
      objects, of interfaces and of arrays, and a local array released at
      the routine's end }
    procedure TestDebug_RaisingElementDestructors;
    { Many destructors raising in one release -- elements, records,
      nested arrays, an owner's fields, a closure's captures: each exception
      but the last is replaced and released (a walk started inside another
      forgot the outer one's exception), and the stack stays flat }
    procedure TestDebug_ManyRaisingDestructors;
    { A loop variable, a block-scoped variable or a closure environment whose old
      value raises in its destructor kept a pointer to the freed instance }
    procedure TestDebug_LoopVariablesOfRaisingItems;
    { ... and an enumerator, an owned collection, the variable Supports sets }
    procedure TestDebug_EnumeratorsThatRaise;
    { SetLength and Delete released the dropped items while the variable still
      held the array: a destructor that cleared it freed the block twice }
    procedure TestDebug_ArrayVariableClearedByItsItems;
    { ... and one that raised left the variable with a freed block }
    procedure TestDebug_ArrayVariableOfRaisingItems;
    { A record temporary or an overwritten record lost the fields after the one
      that raised, a record or interface result the whole value (x86-64) }
    procedure TestDebug_RecordsOfRaisingFields;
    { A collection stopped at the first item that raised }
    procedure TestDebug_CollectionsOfRaisingItems;
    { SetLength released dropped strings twice, and wrote to the owner of an
      array field that a dropped item's destructor had freed; a length whose
      size wraps was accepted }
    procedure TestDebug_ShrunkArrays;
    { An object that is no Exception, raised by an item or in a task group }
    procedure TestDebug_RaisedPlainObjects;
    { An indexed property keyed by a class or an interface is read through
      its getter, and an owned interface key from a call is released:
      arm64 refused the read and x86-64 crashed }
    procedure TestDebug_IndexedPropertyKeyedByReference;
    { A destructor that raises while a routine releases its locals at its
      end leaves the locals not yet released to the unwind, which releases
      them: they leaked, the epilogue was outside the frame's coverage }
    procedure TestDebug_EpilogueReleaseRaises;
    { A static array from a procedural value crashed (arm64: assigned, x86-64:
      discarded), and a discarded owned result of one leaked }
    procedure TestDebug_ResultsOfProceduralValues;
    { More argument slots than registers (x86-64): a small record or closure
      result was refused, and discarding a record or interface result left the
      stack pointer wrong }
    procedure TestDebug_ManyArgumentsAndAggregateResult;
    procedure TestDebug_ManyArgumentsAndDiscardedResult;
    { A floating-point result was lost to the destructor of the owned object
      its method was called on (arm64) }
    procedure TestDebug_FloatResultOfOwnedReceiver;
    { arm64: parameters that arrive on the stack and live deep in the frame }
    procedure TestDebug_StackParametersDeepInFrame;
    { x86-64: closures and method pointers passed through an interface or a
      procedural value }
    procedure TestDebug_FatArgumentsOfIndirectCalls;
    { x86-64: Self of a record method that returns an interface }
    procedure TestDebug_RecordMethodReturningInterface;
    { x86-64: 'X := P(N)' was read as a cast to a method pointer }
    procedure TestDebug_MethodPointerFromProceduralCall;
    { Every kind of result by every form of call, kept and discarded: with
      nothing raised, with an argument or receiver that raises while it is
      released after the call (the result leaked), and with a raise in the
      callee }
    procedure TestDebug_ResultsAndRaisingReleases;
    { A record a method was called on leaked when the call or an argument
      raised }
    procedure TestDebug_RecordReceiverOfRaisingCall;
  protected
    { Compile AUnit1Src/AUnit2Src (either may be '') + AProgSrc with the real
      compiler binary on the DEFAULT incremental path (--debug --output),
      run the binary, and return its exit code (or the compiler's exit code,
      negated, on compile failure).  AOutput carries the binary's stdout
      (or the compiler diagnostics on compile failure).  ABackend is the
      --backend argument.  A fresh scratch subdirectory is
      used per call so the unit cache is always cold (avoids the separate
      warm-rebuild .bif round-trip bug for unit-interface static arrays). }
    function RunUnitFiniDebug(const ABackend, AUnit1Src, AUnit2Src,
                              AProgSrc: string;
                              out AOutput: string): Int;
  end;

implementation

uses
  classes, sysutils, strutils, process;

procedure TE2ELeakCheckTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-leakcheck');
end;

const
  LE = #10;

  { A clean program: object is created and properly released by ARC at scope exit. }
  SrcNoLeak = '''
    program P;
    uses runtime.arc;
    type
      TBox = class
        Value: Int;
      end;
    var
      B: TBox;
    begin
      B := TBox.Create();
      B.Value := 99;
      WriteLn(B.Value)
    end.
    ''';

  { Exception handler variable: `on E: T do` binds the caught exception to E.
    E is a class local that scope-exit ARC releases, so the handler must retain
    the exception on bind.  Without that AddRef the exception (created at rc=0
    by `raise EFoo.Create`) is over-released to a negative refcount — a
    use-after-free.  With the fix it is freed exactly once: no leak, no crash. }
  SrcExceptionHandlerVar = '''
    program P;
    uses runtime.arc;
    type
      Exception = class
        FMessage: string;
      end;
      EFoo = class(Exception) end;
    procedure DoIt;
    begin
      try
        raise EFoo.Create()
      except
        on E: EFoo do
          WriteLn('caught')
      end
    end;
    begin
      DoIt();
      WriteLn('done')
    end.
    ''';

  { Constructor with args — must not double-AddRef; object must be clean after scope. }
  SrcConstructorWithArgs = '''
    program P;
    uses runtime.arc;
    type
      TBox = class
        Value: Int;
        constructor Create(V: Int);
      end;
    constructor TBox.Create(V: Int);
    begin
      Self.Value := V
    end;
    var
      B: TBox;
    begin
      B := TBox.Create(42);
      WriteLn(B.Value)
    end.
    ''';

  { Deliberately leaked: object assigned to a raw Pointer, bypassing ARC release. }
  SrcOneLeak = '''
    program P;
    uses runtime.arc;
    type
      TBox = class
        Value: Int;
      end;
    var
      B: TBox;
    begin
      B := TBox.Create();
      B.Value := 7;
      _ClassAddRef(Pointer(B));
      { Artificial extra addref: rc=2.  Scope-exit releases B (rc=1),
        but the unbalanced addref keeps the object alive — leak. }
      WriteLn('done')
    end.
    ''';

  { Two distinct classes leaked to verify count and class-name reporting. }
  SrcTwoLeaks = '''
    program P;
    uses runtime.arc;
    type
      TAlpha = class
        X: Int;
      end;
      TBeta = class
        Y: Int;
      end;
    var
      A: TAlpha;
      B: TBeta;
    begin
      A := TAlpha.Create();
      B := TBeta.Create();
      _ClassAddRef(Pointer(A));
      _ClassAddRef(Pointer(B));
      { Artificial extra addref on each: scope-exit releases both
        (rc 2->1) but the unbalanced addref keeps them alive. }
      WriteLn('done')
    end.
    ''';

  { Reference cycle: each object holds the other — both leak. }
  SrcCycleLeak = '''
    program P;
    uses runtime.arc;
    type
      TNode = class
        Other: TNode;
      end;
    var
      X, Y: TNode;
    begin
      X := TNode.Create();
      Y := TNode.Create();
      X.Other := Y;
      Y.Other := X;
      { X and Y each hold refcount >= 2 due to the cycle; when the local
        vars go out of scope the refcount drops to 1, not 0 — both leak. }
      WriteLn('done')
    end.
    ''';

  { Leak with allocation-site info: the report must include the unit name and
    line number where the leaking TBox.Create() call was made. }
  SrcLeakWithSite = '''
    program LeakSite;
    uses runtime.arc;
    type
      TBox = class
        Value: Int;
      end;
    var
      B: TBox;
    begin
      B := TBox.Create();
      _ClassAddRef(Pointer(B));
      WriteLn('done')
    end.
    ''';

  { Leaked string: concatenation produces a heap-allocated string (non-immortal).
    Extra AddRef prevents scope-exit release from freeing it. }
  SrcStringLeak = '''
    program P;
    uses runtime.arc;
    var
      S: string;
    begin
      S := 'hel' + 'lo';
      _StringAddRef(Pointer(S));
      WriteLn('done')
    end.
    ''';

  { Clean string usage: no leak expected — scope-exit ARC releases properly. }
  SrcStringClean = '''
    program P;
    uses runtime.arc;
    var
      S: string;
    begin
      S := 'hello';
      WriteLn(S)
    end.
    ''';

{ ------------------------------------------------------------------ }

const
  SrcForInEnum = '''
    program P;
    uses generics.collections;
    var
      L: TList<Int>;
      I, Total: Int;
    begin
      L := TList<Int>.Create;
      L.Add(5);
      L.Add(4);
      Total := 0;
      for I in L do
        Total := Total + I;
      WriteLn(Total);
    end.
    ''';

const
  SrcNestedStrTransArgs = '''
    program NestTrans;
    uses SysUtils;
    function A(I: Int): string; begin Result := 'a' + IntToStr(I) end;
    function G(const S: string): string; begin Result := S + '!' end;
    procedure F(const X, Y: string); begin WriteLn(X, ' ', Y) end;
    procedure Ten(const S0, S1, S2, S3, S4, S5, S6, S7, S8, S9: string);
    begin WriteLn(S0, S1, S2, S3, S4, S5, S6, S7, S8, S9) end;
    var K: Int;
    begin
      for K := 1 to 3 do
        F(A(K), G(A(K + 10)));
      Ten(A(0), A(1), A(2), A(3), A(4), A(5), A(6), A(7), G(A(8)), G(G(A(9))))
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_NestedOwnedStringTransientArgs_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcNestedStrTransArgs, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    'a1 a11!' + LE + 'a2 a12!' + LE + 'a3 a13!' + LE +
    'a0a1a2a3a4a5a6a7a8!a9!!' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

const
  SrcSelfAppendLeak = '''
    program SelfAppend;
    procedure Main();
    var
      S, T: string;
      I: Int;
    begin
      S := '';
      for I := 0 to 4999 do
        S := S + IntToStr(I);
      T := S;
      S := S + '!';
      WriteLn(Length(S), ' ', Length(T))
    end;
    begin
      Main()
    end.
    ''';

const
  SrcForInStrLeak = '''
    program ForInStr;
    uses SysUtils;
    function Find(const ATail: string; AWant: Byte): Int;
    var
      S: string;
      B: Byte;
      I: Int;
    begin
      Result := -1;
      S := 'k' + ATail;
      I := 0;
      for B in S do
      begin
        S := S + 'z';
        if B = AWant then
          Exit(I);
        I := I + 1;
      end;
    end;
    procedure Boom(const ATail: string);
    var
      S: string;
      B: Byte;
    begin
      S := 'k' + ATail;
      for B in S do
        if B = 120 then
          raise Exception.Create('x');
    end;
    var
      K: Int;
    begin
      for K := 1 to 3 do
      begin
        WriteLn(Find('abc' + IntToStr(K), 99));
        try
          Boom('wx' + IntToStr(K));
        except
          on E: Exception do WriteLn(E.Message);
        end;
      end
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_ForInStringSnapshot_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcForInStrLeak, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '3' + LE + 'x' + LE + '3' + LE + 'x' + LE + '3' + LE + 'x' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_SelfAppend_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcSelfAppendLeak, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '18891 18890' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

const
  SrcClassTransArgs = '''
    program ClsTrans;
    uses generics.collections;
    type
      TFoo = class
        N: Int;
        function Me: TFoo;
      end;
    function TFoo.Me: TFoo; begin Result := Self end;
    function O(I: Int): TObject; begin Result := TObject.Create() end;
    function MkF(I: Int): TFoo; begin Result := TFoo.Create(); Result.N := I end;
    procedure One(O0: TObject); begin Write(O0 <> nil, ' ') end;
    procedure OneC(const O0: TObject); begin Write(O0 <> nil, ' ') end;
    procedure ShowF(F: TFoo); begin Write(F.N, ' ') end;
    procedure TenO(O0, O1, O2, O3, O4, O5, O6, O7, O8, O9: TObject);
    begin Write(O9 <> nil, ' ') end;
    var L: TList<TFoo>; I: Int;
    begin
      One(O(1));
      OneC(O(2));
      TenO(O(0), O(1), O(2), O(3), O(4), O(5), O(6), O(7), O(8), O(9));
      L := TList<TFoo>.Create();
      for I := 1 to 3 do L.Add(MkF(I));
      L.Add(TFoo.Create());
      ShowF(L[1]);
      for I := 0 to L.Count - 1 do ShowF(L[I].Me());
      L.Free();
      WriteLn()
    end.
    ''';

const
  SrcDiscardedAggProc = '''
    program da;
    type
      TBig = record A, B, C: Int64; end;
      TSt = record N: Int; S: string; end;
      IFoo = interface procedure Hi; end;
      TFoo = class(TObject, IFoo) procedure Hi; end;
      TBigM = function: TBig of object;
      TStC = reference to function(X: Int): TSt;
      TIfP = function: IFoo;
      TIfC = reference to function: IFoo;
      THost = class
        BigF: TBigM; StF: TStC;
        function Big: TBig;
        procedure Run;
      end;
    procedure TFoo.Hi; begin end;
    function THost.Big: TBig;
    begin WriteLn('big'); Result.A := 1; Result.B := 2; Result.C := 3 end;
    function MkIf: IFoo; begin Result := TFoo.Create() end;
    procedure THost.Run;
    begin
      BigF(); StF(5)
    end;
    var H: THost; M: TBigM; SC: TStC; IP: TIfP; IC: TIfC; R: TBig; K: Int;
    begin
      H := THost.Create(); K := 40;
      M := @H.Big;
      SC := function(X: Int): TSt
        begin Result.N := X + K; Result.S := 'str' + IntToStr(X) end;
      IP := @MkIf;
      IC := function: IFoo begin Result := TFoo.Create() end;
      M(); R := M(); WriteLn(R.C);
      SC(1); WriteLn(SC(2).S);
      IP(); IC();
      H.BigF := M; H.StF := SC;
      H.Run(); H.BigF(); H.StF(3)
    end.
    ''';

const
  SrcIntfThroughProc = '''
    program intfproc;
    type
      IFoo = interface procedure Hi; function N: Int; end;
      TFoo = class(TObject, IFoo) V: Int; procedure Hi; function N: Int; end;
      TIfP = function(X: Int): IFoo;
      TIfC = reference to function(X: Int): IFoo;
    procedure TFoo.Hi; begin WriteLn('hi', V) end;
    function TFoo.N: Int; begin Result := V end;
    function MkIf(X: Int): IFoo;
    var F: TFoo;
    begin F := TFoo.Create(); F.V := X; Result := F end;
    procedure Show(const I: IFoo); begin WriteLn('show', I.N()) end;
    var IP: TIfP; IC: TIfC; I: IFoo;
    begin
      IP := @MkIf;
      IC := function(X: Int): IFoo
        var F: TFoo;
        begin F := TFoo.Create(); F.V := X + 100; Result := F end;
      IP(1);
      WriteLn('a');
      IC(2);
      WriteLn('b');
      I := IP(3); I.Hi();
      WriteLn('c');
      I := IC(4); I.Hi();
      WriteLn('d');
      Show(IP(5));
      Show(IC(6));
      WriteLn('e');
      WriteLn(IP(7).N());
      WriteLn(IC(8).N());
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_InterfaceThroughProcValue_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcIntfThroughProc, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('output, got: ' + Output,
    Pos('a' + LE + 'b' + LE + 'hi3' + LE + 'c' + LE + 'hi104' + LE + 'd' + LE +
        'show5' + LE + 'show106' + LE + 'e' + LE + '7' + LE + '108' + LE, Output) >= 0);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

const
  SrcNamedRecvDiscard = '''
    program namedrecv;
    uses SysUtils;
    type
      IFoo = interface procedure Hi; end;
      TFoo = class(TObject, IFoo) procedure Hi; end;
      TFn = reference to function: Int;
      TCls = class
        function MkS(X: Int): string;
        function MkO: TObject;
        function MkI: IFoo;
        function MkFn(X: Int): TFn;
      end;
    procedure TFoo.Hi; begin end;
    function TCls.MkS(X: Int): string; begin Result := 'v' + IntToStr(X) end;
    function TCls.MkO: TObject; begin Result := TObject.Create() end;
    function TCls.MkI: IFoo; begin Result := TFoo.Create() end;
    function TCls.MkFn(X: Int): TFn;
    begin Result := function: Int begin Result := X * 2 end end;
    var C: TCls;
    begin
      C := TCls.Create();
      C.MkS(1);
      C.MkO();
      C.MkI();
      C.MkFn(1);
      WriteLn('done');
    end.
    ''';
  SrcClosureReturning = '''
    program closret;
    type
      TFn = reference to function: Int;
      TMk = function(X: Int): TFn;
      TCls = class
        function MkFn(X: Int): TFn;
        procedure Go;
      end;
    function TCls.MkFn(X: Int): TFn;
    begin
      Result := function: Int begin Result := X * 2 end;
    end;
    procedure TCls.Go;
    begin
      MkFn(5);
      WriteLn(MkFn(6)());
    end;
    function PlainMk(X: Int): TFn;
    begin
      Result := function: Int begin Result := X + 1 end;
    end;
    var C: TCls; P: TMk; F: TFn;
    begin
      C := TCls.Create();
      C.MkFn(1);
      C.Go();
      P := @PlainMk;
      P(3);
      F := P(4);
      WriteLn(F());
      WriteLn(P(7)());
      PlainMk(2);
      WriteLn('done');
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_DiscardedResultOnNamedReceiver_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcNamedRecvDiscard, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('output, got: ' + Output, Pos('done' + LE, Output) >= 0);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ClosureReturningCalls_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcClosureReturning, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('output, got: ' + Output,
    Pos('12' + LE + '5' + LE + '8' + LE + 'done' + LE, Output) >= 0);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_DiscardedAggregateThroughProcValue_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcDiscardedAggProc, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', 'big' + LE + 'big' + LE + '3' + LE + 'str2' + LE +
    'big' + LE + 'big' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_OwnedClassTransientArgs_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcClassTransArgs, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', 'True True True 2 1 2 3 0 ' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

const
  SrcProcFieldResult = '''
    program pl3;
    uses SysUtils;
    type
      TC = reference to function(X: Int): string;
      TO1 = reference to function: TObject;
      TS = function(X: Int): string;
      THost = class
        C: TC; O: TO1; P: TS; S: string;
        procedure Take(const A: string);
        procedure Run;
      end;
    function SF(X: Int): string; begin Result := 'p' + IntToStr(X) end;
    procedure THost.Take(const A: string); begin WriteLn('take ', A) end;
    procedure THost.Run;
    var L: string; Ob: TObject;
    begin
      WriteLn(C(2));
      L := C(3); WriteLn(L);
      S := C(4); WriteLn(S);
      Take(C(5));
      WriteLn(C(6) + C(7));
      Ob := O(); WriteLn(Ob <> nil);
      WriteLn(O() <> nil);
      WriteLn(P(8));
      L := P(9) + '!'; WriteLn(L);
    end;
    var H: THost;
    begin
      H := THost.Create();
      H.C := function(X: Int): string begin Result := IntToStr(X) end;
      H.O := function: TObject begin Result := TObject.Create() end;
      H.P := @SF;
      H.Run();
    end.
    ''';
  SrcOwnedClassTested = '''
    program OwnTest;
    function MkO: TObject; begin Result := TObject.Create() end;
    var B: Boolean; O: TObject;
    begin
      WriteLn(MkO() <> nil);
      B := MkO() = nil; WriteLn(B);
      if MkO() <> nil then WriteLn('yes');
      WriteLn(MkO() is TObject);
      WriteLn(Assigned(MkO()));
      if Assigned(MkO()) and (MkO() is TObject) then WriteLn('ok');
      WriteLn(MkO() = MkO());
      O := MkO(); WriteLn(Assigned(O), ' ', O is TObject, ' ', O <> nil)
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_ImplicitSelfProcFieldResult_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcProcFieldResult, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '2' + LE + '3' + LE + '4' + LE + 'take 5' + LE +
    '67' + LE + 'True' + LE + 'True' + LE + 'p8' + LE + 'p9!' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_OwnedClassTested_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcOwnedClassTested, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', 'True' + LE + 'False' + LE + 'yes' + LE + 'True' + LE +
    'True' + LE + 'ok' + LE + 'False' + LE + 'True True True' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ForInEnumerator_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcForInEnum, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '9' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ForInEnumerator_NoLeak_Native;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, SrcForInEnum, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '9' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

const
  { The enumerator is allocated INSIDE TList<T>.GetEnumerator — a generic
    method body declared in generics.collections.pas.  The extra AddRef
    keeps it alive past scope exit, so the leak report must show its
    allocation site as 'generics.collections:<line>', not '<program>:<line>'. }
  SrcGenericAllocSite = '''
    program LeakGen;
    uses runtime.arc, generics.collections;
    var
      L: TList<Int>;
      E: TListEnumerator<Int>;
    begin
      L := TList<Int>.Create();
      L.Add(1);
      E := L.GetEnumerator();
      _ClassAddRef(Pointer(E));
      WriteLn('done')
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_GenericAllocSite_ReportsDefiningUnit_Native;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, SrcGenericAllocSite, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('leak header', Pos('Blaise leak report', Output) >= 0);
  AssertTrue('enumerator class reported', Pos('TListEnumerator', Output) >= 0);
  AssertTrue('defining unit in report, got: ' + Output,
    Pos(' at Generics.Collections:', Output) >= 0);
  AssertTrue('instantiating program NOT in report, got: ' + Output,
    Pos(' at LeakGen:', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_GenericRecordAndFuncAllocSite_ReportsDefiningUnit;
const
  UnitSrc = '''
    unit gleaks;
    interface
    uses runtime.arc;
    type
      TRecLeak = class
        V: Int;
      end;
      TFnLeak = class
        V: Int;
      end;
      TMaker<T> = record
        X: T;
        function Make(): Int;
      end;
    function Spawn<T>(A: T): Int;
    implementation
    function TMaker<T>.Make(): Int;
    var
      O: TRecLeak;
    begin
      O := TRecLeak.Create();
      _ClassAddRef(Pointer(O));
      Result := 1
    end;
    function Spawn<T>(A: T): Int;
    var
      O: TFnLeak;
    begin
      O := TFnLeak.Create();
      _ClassAddRef(Pointer(O));
      Result := 2
    end;
    end.
    ''';
  ProgSrc = '''
    program UseGLeaks;
    uses gleaks;
    var
      M: TMaker<Int>;
    begin
      WriteLn(M.Make() + Spawn<Int>(5))
    end.
    ''';
var
  Output: string;
  ExitCode, P: Int;
begin
  { Both instances are monomorphised in the program, but their bodies (and
    the line numbers in the report) are the unit's source. }
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', UnitSrc, '', ProgSrc, Output);
  AssertEquals('exit 0, got: ' + Output, 0, ExitCode);
  AssertTrue('leak header, got: ' + Output,
    Pos('Blaise leak report', Output) >= 0);
  AssertTrue('record-method allocation under the unit, got: ' + Output,
    Pos('TRecLeak', Output) >= 0);
  AssertTrue('function allocation reported, got: ' + Output,
    Pos('TFnLeak', Output) >= 0);
  P := Pos(' at gleaks:', Output);
  AssertTrue('first under the declaring unit, got: ' + Output, P >= 0);
  AssertTrue('second under the declaring unit, got: ' + Output,
    Pos(' at gleaks:', Copy(Output, P + 1, Length(Output))) >= 0);
  AssertTrue('instantiating program NOT in report, got: ' + Output,
    Pos(' at UseGLeaks:', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_NoLeak_NoReport;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcNoLeak, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '99' + LE, Output);
  AssertTrue('no leak report', Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ExceptionHandlerVar_NoLeakNoOverRelease;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcExceptionHandlerVar, Output, ExitCode, True));
  { Clean exit (no abort from a negative-refcount free), expected stdout, and
    no leak report (the exception is freed exactly once). }
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', 'caught' + LE + 'done' + LE, Output);
  AssertTrue('no leak report', Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ConstructorWithArgs_NoDoubleAddRef;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcConstructorWithArgs, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '42' + LE, Output);
  AssertTrue('no leak report', Pos('Blaise leak report', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_LeakedObject_ReportedOnExit;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcOneLeak, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('leak header present', Pos('Blaise leak report', Output) >= 0);
  AssertTrue('count 1', Pos('1 leak(s)', Output) >= 0);
  AssertTrue('class name', Pos('TBox', Output) >= 0);
end;

procedure TE2ELeakCheckTests.TestDebug_MultipleLeaks_AllReported;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcTwoLeaks, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('leak header present', Pos('Blaise leak report', Output) >= 0);
  AssertTrue('count 2', Pos('2 leak(s)', Output) >= 0);
  AssertTrue('TAlpha reported', Pos('TAlpha', Output) >= 0);
  AssertTrue('TBeta reported', Pos('TBeta', Output) >= 0);
end;

procedure TE2ELeakCheckTests.TestDebug_CycleRetained_Reported;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcCycleLeak, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('leak header present', Pos('Blaise leak report', Output) >= 0);
  AssertTrue('count 2', Pos('2 leak(s)', Output) >= 0);
  AssertTrue('TNode reported', Pos('TNode', Output) >= 0);
end;

procedure TE2ELeakCheckTests.TestRelease_NoReport_WhenDebugOff;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { Same leaking source but compiled without debug mode — no report expected. }
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcOneLeak, Output, ExitCode, False));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('no leak report', Pos('Blaise leak report', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_LeakReport_IncludesUnitAndLine_Native;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, SrcLeakWithSite, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('leak header', Pos('Blaise leak report', Output) >= 0);
  AssertTrue('class name', Pos('TBox', Output) >= 0);
  AssertTrue('unit name in report', Pos('LeakSite', Output) >= 0);
  AssertTrue('at separator', Pos(' at ', Output) >= 0);
end;

procedure TE2ELeakCheckTests.TestDebug_StringLeak_Reported;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcStringLeak, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('leak header', Pos('Blaise leak report', Output) >= 0);
  AssertTrue('string tag', Pos('string', Output) >= 0);
end;

procedure TE2ELeakCheckTests.TestDebug_StringClean_NoReport;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(SrcStringClean, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('no leak report', Pos('Blaise leak report', Output) < 0);
end;

const
  SrcClassFieldFromCall = '''
    program P;
    type
      TThing = class N: Int; end;
      THolder = class Item: TThing; end;
    function MakeThing(): TThing;
    begin
      Result := TThing.Create();
      Result.N := 7;
    end;
    var
      H: THolder;
      I: Int;
    begin
      H := THolder.Create();
      for I := 1 to 100 do
        H.Item := MakeThing();
      WriteLn(H.Item.N);
    end.
    ''';

  { A function returning a class leaves Result at +1 (the callee's `Result := x`
    AddRef'd and the epilogue did not release it).  Assigning that call result to
    a local consumes the transferred reference — the assignment site must NOT
    AddRef again, or one object leaks per call.  The native backend used to
    AddRef class assignments unconditionally; this pins the elision. }
  SrcFuncReturnAssign = '''
    program P;
    type
      TThing = class N: Int; end;
    function MakeThing(): TThing;
    begin
      Result := TThing.Create();
      Result.N := 9;
    end;
    var
      T: TThing;
      I, Sum: Int;
    begin
      Sum := 0;
      for I := 1 to 100 do
      begin
        T := MakeThing();
        Sum := Sum + T.N;
        T := nil;
      end;
      WriteLn(Sum);
    end.
    ''';

  { A class-returning function called in STATEMENT position discards its
    result.  The callee transferred a +1 reference (Result was AddRef'd on
    `Result := x` and not released at scope exit); the discard must release it
    or one object leaks per call.  This is the same transient-release rule the
    assignment path applies (SrcFuncReturnAssign above), for the discarded case.
    Regressed on BOTH backends before the discarded-class-call release landed in
    EmitProcCall (qbe) / EmitStmt's TProcCall tail (native). }
  SrcDiscardedClassReturn = '''
    program P;
    type
      TThing = class N: Int; end;
    function MakeThing(): TThing;
    begin
      Result := TThing.Create();
      Result.N := 7;
    end;
    var
      I: Int;
    begin
      for I := 1 to 100 do
        MakeThing();
      WriteLn(100);
    end.
    ''';

  { X := Call().ClassField — reading a managed-class field off an OWNED
    call-result base.  The loaded value aliases into the base's object graph, so
    releasing the transient base (whose Destroy nils+frees the field) must not
    happen until the field value has been stored, or the stored reference
    dangles.  On QBE this was a use-after-free (the base was released inline);
    the program must print 42, not garbage, after allocation churn that would
    reuse the freed block.  (Guards the deferred-base-release fix.) }
  SrcCallResultClassFieldRead = '''
    program P;
    type
      TInner = class N: Int; end;
      TOuter = class
        Inner: TInner;
        destructor Destroy; override;
      end;
    destructor TOuter.Destroy;
    begin
      Inner := nil;
      inherited Destroy();
    end;
    function MakeOuter(): TOuter;
    begin
      Result := TOuter.Create();
      Result.Inner := TInner.Create();
      Result.Inner.N := 42;
    end;
    var
      X: TInner;
      I: Int;
      Junk: TInner;
    begin
      X := MakeOuter().Inner;
      for I := 0 to 100 do
        Junk := TInner.Create();
      WriteLn(X.N);
      X := nil;
    end.
    ''';

  { BUG-049: transient-field read as a CALL ARGUMENT (Take(MakeBox().Inner)).
    A statement-level call is not one of the four leaf-assignment kinds; before
    the every-statement flush the deferred base leaked. }
  SrcTransientFieldInCallArg = '''
    program P;
    type
      TBox = class Inner: TObject; constructor Create; end;
    constructor TBox.Create;
    begin
      Inner := TObject.Create();
    end;
    function MakeBox: TBox;
    begin
      Result := TBox.Create();
    end;
    procedure Take(O: TObject);
    begin
    end;
    begin
      Take(MakeBox().Inner);
      WriteLn('done')
    end.
    ''';

  { BUG-049: transient-field read in an IF CONDITION. }
  SrcTransientFieldInIfCond = '''
    program P;
    type
      TBox = class Inner: TObject; constructor Create; end;
    constructor TBox.Create;
    begin
      Inner := TObject.Create();
    end;
    function MakeBox: TBox;
    begin
      Result := TBox.Create();
    end;
    begin
      if MakeBox().Inner <> nil then
        WriteLn('yes')
      else
        WriteLn('no')
    end.
    ''';

  { BUG-049: transient-field read in a WHILE CONDITION, evaluated per iteration.
    The loop runs several times; a single post-loop flush would release only
    the last iteration's transient — the per-iteration flush releases each. }
  SrcTransientFieldInWhileCond = '''
    program P;
    type
      TBox = class Inner: TObject; Val: Int; constructor Create(V: Int); end;
    constructor TBox.Create(V: Int);
    begin
      Inner := TObject.Create();
      Val := V;
    end;
    function MakeBox(V: Int): TBox;
    begin
      Result := TBox.Create(V);
    end;
    var I: Int;
    begin
      I := 0;
      while (I < 5) and (MakeBox(I).Inner <> nil) do
        I := I + 1;
      WriteLn(I)
    end.
    ''';

  { A DEEP chain field read: MakeIt().A.B.N reads a scalar field off a base that
    is itself two field-reads-off-an-owned-transient.  EmitInstancePtr resolved
    each intermediate hop's owned transient (the MakeIt() result, then .A, .B)
    without releasing it, leaking every intermediate on QBE (3) and native (2).
    The value 7 must still print (no use-after-free), and — once the base
    releases are deferred to statement end — no transient should leak. }
  SrcDeepChainFieldRead = '''
    program P;
    type
      TB = class N: Int; end;
      TA = class B: TB; destructor Destroy; override; end;
      TOuter = class A: TA; destructor Destroy; override; end;
    destructor TA.Destroy; begin B := nil; inherited Destroy(); end;
    destructor TOuter.Destroy; begin A := nil; inherited Destroy(); end;
    function MakeIt(): TOuter;
    begin
      Result := TOuter.Create();
      Result.A := TA.Create();
      Result.A.B := TB.Create();
      Result.A.B.N := 7;
    end;
    var
      V: Int;
      I: Int;
      Junk: TB;
    begin
      V := MakeIt().A.B.N;
      for I := 0 to 100 do
        Junk := TB.Create();
      WriteLn(V);
    end.
    ''';

  SrcMultiHandlerVar = '''
    program P;
    type
      EBase = class
        FMessage: string;
      end;
      EFoo = class(EBase) end;
    var X: Int;
    begin
      X := 0;
      try
        raise EFoo.Create()
      except
        on E: EFoo do X := 42;
        on E: EBase do X := 1
      end;
      WriteLn(X)
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_ClassFieldFromCall_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcClassFieldFromCall, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', '7' + LE, Output);
  AssertTrue('no leak report (native)', Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_FuncReturnAssign_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcFuncReturnAssign, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', '900' + LE, Output);
  AssertTrue('no leak report (native)', Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_DiscardedClassReturn_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcDiscardedClassReturn, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', '100' + LE, Output);
  AssertTrue('no leak report (native)', Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_CallResultClassFieldRead_NoUseAfterFree;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { The CORRECTNESS guard: the stored field value must survive the base
    release + allocation churn and still read 42. }
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcCallResultClassFieldRead, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertTrue('field value survives base release, prints 42 (native)',
    Pos('42' + LE, Output) >= 0);
  { Native now defers the owned base release to statement end (BUG-003 native
    half), so the field value's +1 no longer leaks. }
  AssertTrue('no leak report (native)', Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_TransientFieldInCallArg_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcTransientFieldInCallArg, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_TransientFieldInIfCond_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcTransientFieldInIfCond, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_TransientFieldInWhileCond_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { the loop runs 5 iterations; per-iteration flush releases each transient —
    a single post-loop flush would leak 4. }
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcTransientFieldInWhileCond, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertTrue('loop count (native)', Pos('5' + LE, Output) >= 0);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_DeepChainFieldRead_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcDeepChainFieldRead, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertTrue('deep-chain value survives, prints 7 (native)',
    Pos('7' + LE, Output) >= 0);
  AssertTrue('no leak report (native)', Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_MultiHandlerVar_NoOverRelease;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcMultiHandlerVar, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', '42' + LE, Output);
  AssertTrue('no leak report (native)', Pos('leak', Output) < 0);
end;

const
  { Interface-returning call result passed positionally — Show(MakeFoo(42)).
    MakeFoo returns an owned (+1) interface; the borrowing parameter does not
    release it, so the caller must.  One TFoo leaked on native before the
    akIntfConsume hoist released it after the call. }
  SrcIntfCallResultArg = '''
    program P;
    type
      IFoo = interface
        function Val: Int;
      end;
      TFoo = class(TObject, IFoo)
        FN: Int;
        function Val: Int;
      end;
    function TFoo.Val: Int;
    begin Result := FN end;
    function MakeFoo(N: Int): IFoo;
    var F: TFoo;
    begin
      F := TFoo.Create();
      F.FN := N;
      Result := F
    end;
    procedure Show(F: IFoo);
    begin
      WriteLn(F.Val())
    end;
    begin
      Show(MakeFoo(42))
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_IntfCallResultArg_NoLeak_Native;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, SrcIntfCallResultArg, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '42' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

const
  { Call result used as a field-access receiver — the getter's +1 must be
    released after the field read, otherwise one object leaks per access.
    Uses TList<T>[I].HitPoints which is the most common trigger. }
  SrcReceiverFieldAccess = '''
    program P;
    type
      TCreature = class
        HitPoints: Int;
      end;
    function MakeCreature(): TCreature;
    begin
      Result := TCreature.Create();
      Result.HitPoints := 42;
    end;
    var
      X: Int;
    begin
      X := MakeCreature().HitPoints;
      WriteLn(X);
    end.
    ''';

  { Static array of interfaces: three IGreet elements stored into a local
    array[0..2].  Scope-exit cleanup must release each element.  Prints the
    three greetings, then exits with no leak report. }
  SrcStaticArrayOfInterface = '''
    program P;
    type
      IGreet = interface
        function Name(): string;
      end;
      TGreet = class(IGreet)
        FName: string;
        function Name(): string;
      end;
    function TGreet.Name(): string;
    begin
      Result := Self.FName;
    end;
    procedure MakeInto(var G: IGreet; const N: string);
    var
      T: TGreet;
    begin
      T := TGreet.Create();
      T.FName := N;
      G := T;
    end;
    procedure Run();
    var
      Arr: array[0..2] of IGreet;
      I: Int;
    begin
      MakeInto(Arr[0], 'a');
      MakeInto(Arr[1], 'b');
      MakeInto(Arr[2], 'c');
      for I := 0 to 2 do
        Write(Arr[I].Name());
      WriteLn('');
    end;
    begin
      Run();
    end.
    ''';

  { A string-returning getter used directly as a WriteLn argument.  The getter
    returns a fresh +1 string (Copy result); WriteLn only borrows it, so the
    caller must release it after the write.  Three calls => three leaks before
    the fix. }
  SrcWriteLnCallArg = '''
    program P;
    type
      TFoo = class
      private
        function GetBar: String;
      public
        property Bar: String read GetBar;
      end;
    function TFoo.GetBar: String;
    begin
      Result := Copy('abcd', 1, 3);
    end;
    var
      X: TFoo;
    begin
      X := TFoo.Create;
      WriteLn(X.Bar);
      WriteLn(X.Bar);
      WriteLn(X.Bar);
      X := nil;
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_ReceiverFieldAccess_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcReceiverFieldAccess, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', '42' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_StaticArrayOfInterface_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcStaticArrayOfInterface, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'abc' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

const
  SrcStaticArrayOfClass = '''
    program P;
    type
      TObjX = class
      public
        Tag: Int;
        constructor Create(ATag: Int);
      end;
    constructor TObjX.Create(ATag: Int);
    begin
      Tag := ATag;
    end;
    procedure Run();
    var
      A: array[0..2] of TObjX;
      I: Int;
    begin
      for I := 0 to 2 do
        A[I] := TObjX.Create(I * 10);
      WriteLn(A[2].Tag);
    end;
    begin
      Run();
    end.
    ''';

  SrcStaticArrayOfString = '''
    program P;
    procedure Run();
    var
      A: array[0..2] of string;
      I: Int;
    begin
      for I := 0 to 2 do
        A[I] := 'val' + IntToStr(I);
      WriteLn(A[2]);
    end;
    begin
      Run();
    end.
    ''';

  SrcStaticArrayOfRecord = '''
    program P;
    type
      TRecX = record
        Name: string;
      end;
    procedure Run();
    var
      A: array[0..2] of TRecX;
      R: TRecX;
      I: Int;
    begin
      for I := 0 to 2 do
      begin
        R.Name := 'val' + IntToStr(I);
        A[I] := R;
      end;
      WriteLn(A[2].Name);
    end;
    begin
      Run();
    end.
    ''';

  SrcStaticArrayOfClassExcExit = '''
    program P;
    uses SysUtils;
    type
      TObjX = class
      public
        Tag: Int;
        constructor Create(ATag: Int);
      end;
    constructor TObjX.Create(ATag: Int);
    begin
      Tag := ATag;
    end;
    procedure Run();
    var
      A: array[0..2] of TObjX;
      I: Int;
    begin
      try
        for I := 0 to 2 do
          A[I] := TObjX.Create(I);
        raise Exception.Create('boom');
      except
        on E: Exception do
          WriteLn('caught');
      end;
    end;
    begin
      Run();
    end.
    ''';

  SrcStaticArrayManualFree = '''
    program P;
    type
      TBuf = class
      public
        Tag: Int;
        constructor Create(ATag: Int);
      end;
    constructor TBuf.Create(ATag: Int);
    begin
      Tag := ATag;
    end;
    procedure Run();
    var
      A: array[0..3] of TBuf;
      B: array[0..15] of TBuf;
      I: Int;
      Bad: Boolean;
    begin
      for I := 0 to 3 do
        A[I] := TBuf.Create(100 + I);
      for I := 0 to 3 do
        A[I].Free();
      { second round simulates a scope-exit release on top of a manual
        free: it MUST be a nil no-op, not a second decrement }
      for I := 0 to 3 do
        A[I].Free();
      Bad := False;
      for I := 0 to 15 do
      begin
        B[I] := TBuf.Create(1000 + I);
        B[I].Tag := 2000 + I;
      end;
      for I := 0 to 15 do
        if B[I].Tag <> 2000 + I then
          Bad := True;
      for I := 0 to 15 do
        B[I].Free();
      if Bad then
        WriteLn('CORRUPT')
      else
        WriteLn('CLEAN');
    end;
    begin
      Run();
    end.
    ''';

  SrcRecordStaticArrayField = '''
    program P;
    type
      TRecX = record
        Names: array[0..2] of string;
      end;
    procedure Run();
    var
      R: TRecX;
      I: Int;
    begin
      for I := 0 to 2 do
        R.Names[I] := 'val' + IntToStr(I);
      WriteLn(R.Names[2]);
    end;
    begin
      Run();
    end.
    ''';

  SrcRecordStaticArrayFieldByVal = '''
    program P;
    type
      TRecX = record
        Names: array[0..2] of string;
      end;
    procedure Show(R: TRecX);
    begin
      WriteLn(R.Names[1]);
    end;
    procedure Run();
    var
      R: TRecX;
      I: Int;
    begin
      for I := 0 to 2 do
        R.Names[I] := 'val' + IntToStr(I);
      Show(R);
    end;
    begin
      Run();
    end.
    ''';

  SrcClassStaticArrayField = '''
    program P;
    type
      TBox = class
      public
        Names: array[0..2] of string;
      end;
    procedure Run();
    var
      B: TBox;
      I: Int;
    begin
      B := TBox.Create();
      for I := 0 to 2 do
        B.Names[I] := 'val' + IntToStr(I);
      WriteLn(B.Names[2]);
      B.Free();
    end;
    begin
      Run();
    end.
    ''';

  { --- PROGRAM-LEVEL static arrays -------------------------------------
    Same shapes as the Src*StaticArray* consts above, but with the array
    declared in the PROGRAM var block and filled by the main body, so the
    array is a GLOBAL rather than a procedure-frame local.  That routes the
    cleanup through the native EmitGlobalReleases walk instead of the
    procedure-frame walk. }

  SrcProgStaticArrayOfClass = '''
    program P;
    type
      TObjX = class
      public
        Tag: Int;
        constructor Create(ATag: Int);
      end;
    constructor TObjX.Create(ATag: Int);
    begin
      Tag := ATag;
    end;
    var
      A: array[0..2] of TObjX;
      I: Int;
    begin
      for I := 0 to 2 do
        A[I] := TObjX.Create(I * 10);
      WriteLn(A[2].Tag);
    end.
    ''';

  SrcProgStaticArrayOfString = '''
    program P;
    var
      A: array[0..2] of string;
      I: Int;
    begin
      for I := 0 to 2 do
        A[I] := 'val' + IntToStr(I);
      WriteLn(A[2]);
    end.
    ''';

  SrcProgStaticArrayOfInterface = '''
    program P;
    type
      IGreet = interface
        function Name(): string;
      end;
      TGreet = class(IGreet)
        FName: string;
        function Name(): string;
      end;
    function TGreet.Name(): string;
    begin
      Result := Self.FName;
    end;
    procedure MakeInto(var G: IGreet; const N: string);
    var
      T: TGreet;
    begin
      T := TGreet.Create();
      T.FName := N;
      G := T;
    end;
    var
      Arr: array[0..2] of IGreet;
      I: Int;
    begin
      MakeInto(Arr[0], 'a');
      MakeInto(Arr[1], 'b');
      MakeInto(Arr[2], 'c');
      for I := 0 to 2 do
        Write(Arr[I].Name());
      WriteLn('');
    end.
    ''';

  SrcProgStaticArrayOfRecord = '''
    program P;
    type
      TRecX = record
        Name: string;
      end;
    var
      A: array[0..2] of TRecX;
      R: TRecX;
      I: Int;
    begin
      for I := 0 to 2 do
      begin
        R.Name := 'val' + IntToStr(I);
        A[I] := R;
      end;
      WriteLn(A[2].Name);
    end.
    ''';

  { Program-level twin of SrcStaticArrayManualFree: manual .Free of every
    element, a second Free round that must be a nil no-op, then 16 further
    allocations churned through the free list with a sentinel check.  If the
    new main-exit release double-freed a manually-freed element, the churn
    would read back a corrupted Tag (or crash). }
  SrcProgStaticArrayManualFree = '''
    program P;
    type
      TBuf = class
      public
        Tag: Int;
        constructor Create(ATag: Int);
      end;
    constructor TBuf.Create(ATag: Int);
    begin
      Tag := ATag;
    end;
    var
      A: array[0..3] of TBuf;
      B: array[0..15] of TBuf;
      I: Int;
      Bad: Boolean;
    begin
      for I := 0 to 3 do
        A[I] := TBuf.Create(100 + I);
      for I := 0 to 3 do
        A[I].Free();
      { second round simulates the main-exit release landing on top of a
        manual free: it MUST be a nil no-op, not a second decrement }
      for I := 0 to 3 do
        A[I].Free();
      Bad := False;
      for I := 0 to 15 do
      begin
        B[I] := TBuf.Create(1000 + I);
        B[I].Tag := 2000 + I;
      end;
      for I := 0 to 15 do
        if B[I].Tag <> 2000 + I then
          Bad := True;
      for I := 0 to 15 do
        B[I].Free();
      if Bad then
        WriteLn('CORRUPT')
      else
        WriteLn('CLEAN');
    end.
    ''';

  SrcProgStaticArrayExcExit = '''
    program P;
    uses SysUtils;
    type
      TObjX = class
      public
        Tag: Int;
        constructor Create(ATag: Int);
      end;
    constructor TObjX.Create(ATag: Int);
    begin
      Tag := ATag;
    end;
    var
      A: array[0..2] of TObjX;
      I: Int;
    begin
      try
        for I := 0 to 2 do
          A[I] := TObjX.Create(I);
        raise Exception.Create('boom');
      except
        on E: Exception do
          WriteLn('caught');
      end;
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_StaticArrayOfClass_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcStaticArrayOfClass, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', '20' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_StaticArrayOfString_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcStaticArrayOfString, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'val2' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_StaticArrayOfRecord_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcStaticArrayOfRecord, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'val2' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_StaticArrayOfClass_ExceptionExit_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcStaticArrayOfClassExcExit, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'caught' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_StaticArrayManualFree_NoDoubleFree;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcStaticArrayManualFree, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'CLEAN' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_RecordStaticArrayField_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcRecordStaticArrayField, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'val2' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_RecordStaticArrayField_ByValueParam_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcRecordStaticArrayFieldByVal, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'val1' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ClassStaticArrayField_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcClassStaticArrayField, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'val2' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ProgramLevelStaticArrayOfClass_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcProgStaticArrayOfClass, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', '20' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ProgramLevelStaticArrayOfString_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcProgStaticArrayOfString, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'val2' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ProgramLevelStaticArrayOfInterface_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcProgStaticArrayOfInterface, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'abc' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ProgramLevelStaticArrayOfRecord_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcProgStaticArrayOfRecord, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'val2' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ProgramLevelStaticArrayManualFree_NoDoubleFree;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcProgStaticArrayManualFree, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'CLEAN' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ProgramLevelStaticArray_ExceptionExit_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { A caught exception leaks its `Exception (rc=0)` object on BOTH backends
    (pre-existing, filed separately), so assert on the ELEMENT class name
    instead of the bare word 'leak'. }
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcProgStaticArrayExcExit, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'caught' + LE, Output);
  AssertTrue('no TObjX leaked (native), got: ' + Output, Pos('TObjX', Output) < 0);
end;

const
  { Owned (+1) string temporaries passed to BY-VALUE string parameters: a
    plain procedure call, a method call, and a bare implicit-Self method-call
    ident.  The callee's entry-retain/exit-release pair nets to zero, so the
    caller must release each call-result temp after the call — 3 x 20 strings
    leak otherwise. }
  SrcValueStrCallResultArg = '''
    program P;
    type
      TSink = class
        Total: Int;
        function Tag(): string;
        procedure Push(S: string);
        procedure PushTag();
      end;
    function TSink.Tag(): string;
    begin
      Result := 'tag-' + IntToStr(Self.Total);
    end;
    procedure TSink.Push(S: string);
    begin
      Total := Total + Length(S);
    end;
    procedure TSink.PushTag();
    begin
      Push(Tag());
    end;
    function MakeStr(I: Int): string;
    begin
      Result := 'value-' + IntToStr(I);
    end;
    procedure SinkVal(S: string);
    begin
      if Length(S) = 0 then WriteLn('never');
    end;
    var
      K: TSink;
      I: Int;
    begin
      K := TSink.Create();
      for I := 1 to 20 do
      begin
        SinkVal(MakeStr(I));
        K.Push(MakeStr(I));
        K.PushTag();
      end;
      if K.Total > 0 then
        WriteLn('done');
      K := nil;
    end.
    ''';

const
  { Owned (+1) string temporaries as BUILT-IN arguments.  Each shape leaked
    one string per call before the built-in arg-release fix:
      - int-returning file built-in:   FileAge(MakePath(I))
      - string-returning built-in:     Trim(MakeStr(I))  (result consumed by
                                       assignment; the ARG temp is the leak)
      - inline built-in (no RTL call): Length(MakeStr(I))
      - checked-routed built-in:       StrToInt(MakeNum(I))
      - nested built-ins:              LowerCase(Trim(MakeStr(I))) — the inner
                                       result is an owned temp of the outer. }
  SrcBuiltinOwnedStrArg = '''
    program P;
    function MakeStr(I: Int): string;
    begin
      Result := '  v-' + IntToStr(I) + '  ';
    end;
    function MakePath(I: Int): string;
    begin
      Result := '/nonexistent/dir/f' + IntToStr(I) + '.txt';
    end;
    function MakeNum(I: Int): string;
    begin
      Result := IntToStr(1000 + I);
    end;
    var
      I, N: Int;
      A: Int64;
      S: string;
    begin
      N := 0;
      for I := 1 to 20 do
      begin
        A := FileAge(MakePath(I));
        if A < -1 then WriteLn('never');
        S := Trim(MakeStr(I));
        N := N + Length(S);
        N := N + Length(MakeStr(I));
        N := N + StrToInt(MakeNum(I));
        S := LowerCase(Trim(MakeStr(I)));
        N := N + Length(S);
      end;
      if N > 0 then
        WriteLn('done');
    end.
    ''';

const
  { Every shape that used to leak an rc=0 (or unreleased rc=1) string
    transient, hammered enough that a regression visibly grows the arena
    registry.  Warm-up first so free-list steady state is reached before
    the baseline arena count is taken. }
  SrcStrTransientDispose = '''
    program P;
    uses runtime.mem;
    function MakeStr(I: Int): string;
    begin
      Result := 'value-' + IntToStr(I);
    end;
    procedure SinkVal(S: string);
    begin
      if Length(S) = 0 then WriteLn('never');
    end;
    var
      I, A0, A1: Int;
      S: string;
    begin
      for I := 1 to 200 do
      begin
        S := 'x' + IntToStr(I) + 'y';
        S := MakeStr(I) + 'y';
      end;
      A0 := _MemArenaCount();
      for I := 1 to 50000 do
      begin
        S := 'x' + IntToStr(I) + 'y';          { rc=0 concat operands }
        S := MakeStr(I) + 'y';                 { rc=1 user-call operand }
        S := LowerCase(Trim(MakeStr(I)));      { rc=0 built-in result as arg }
        SinkVal('v-' + IntToStr(I));           { rc=0 concat as value arg }
        if FileExists('/nonexistent/' + IntToStr(I)) then
          WriteLn('never');                    { rc=0 concat as built-in arg }
      end;
      A1 := _MemArenaCount();
      if A1 - A0 <= 2 then
        WriteLn('done')
      else
        WriteLn('arena growth: ', A1 - A0);
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_StrTransientDispose_NoArenaGrowth_Native;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcStrTransientDispose, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'done' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_BuiltinOwnedStrArg_NoLeak_Native;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcBuiltinOwnedStrArg, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'done' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ValueStrCallResultArg_NoLeak_Native;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcValueStrCallResultArg, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'done' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_WriteLnCallArg_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, SrcWriteLnCallArg, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)', 'bcd' + LE + 'bcd' + LE + 'bcd' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

const
  { Phase 7 closure-argument ABI: a capturing LITERAL passed as an argument
    (by-address, borrow), stored into an object field (retain), invoked, then
    nil'd and freed.  Guards the literal-temp transient release (pending
    flush / value-slot scope release) + the field's retain/release balance —
    the exact ARC choreography behind TTaskGroup.Spawn(closure). }
  SrcClosureArgBalance = '''
    program P;
    type
      TP = reference to procedure;
      TBox = class
      public
        Proc: TP;
      end;
    procedure Stash(AProc: TP; ABox: TBox);
    begin
      ABox.Proc := AProc
    end;
    procedure Driver;
    var
      B: TBox;
      N: Int;
    begin
      B := TBox.Create();
      N := 6;
      Stash(procedure begin WriteLn(N + 1) end, B);
      B.Proc();
      B.Proc := nil;
      B.Free()
    end;
    begin
      Driver();
      WriteLn('done')
    end.
    ''';

  { Escaping closure: env allocated in Make, last release when the global
    closure slot is released at program exit. }
  SrcClosureEnvOnce = '''
    program P;
    uses runtime.arc;
    type
      TProc = reference to procedure;
    var
      G: TProc;
    procedure Make;
    var
      Secret: Int;
    begin
      Secret := 7;
      G := procedure
      begin
        WriteLn(Secret)
      end
    end;
    begin
      Make();
      G();
      G := nil;
      WriteLn('done')
    end.
    ''';

  { Captured string reassigned inside the closure body: the old value must be
    released on reassignment and the final value by the env cleanup proc. }
  SrcClosureCapturedString = '''
    program P;
    uses runtime.arc;
    type
      TProc = reference to procedure;
    procedure Run;
    var
      S: string;
      V: TProc;
    begin
      S := 'alpha';
      V := procedure
      begin
        S := S + '-beta';
        WriteLn(S)
      end;
      V()
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''';

const
  SrcClosureSelfCycle = '''
    program P;
    uses runtime.arc;
    type
      TProc = reference to procedure;
      TButton = class
        FOnClick: TProc;
        procedure Wire;
      end;
    procedure TButton.Wire;
    begin
      FOnClick := procedure
      begin
        Self.Wire()
      end
    end;
    procedure Make;
    var
      B: TButton;
    begin
      B := TButton.Create();
      B.Wire()
    end;
    begin
      Make();
      WriteLn('done')
    end.
    ''';

  SrcMethodPtrCoercionClean = '''
    program P;
    uses runtime.arc;
    type
      TProc = reference to procedure;
      TObj = class
        procedure Ping;
      end;
    procedure TObj.Ping;
    begin
      WriteLn('ping')
    end;
    procedure Run;
    var
      O: TObj;
      V: TProc;
    begin
      O := TObj.Create();
      V := @O.Ping;
      V()
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''';

const
  SrcBlockEnvLoop = '''
    program P;
    uses runtime.arc;
    type
      TProc = reference to procedure;
    procedure Run;
    var
      I: Int;
      V: TProc;
    begin
      for I := 0 to 2 do
      begin
        var S: Int := I;
        V := procedure begin WriteLn(S) end
      end;
      V();
      V := nil
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_BlockEnvPerIteration_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcBlockEnvLoop, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '2' + LE + 'done' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

const
  SrcClosureWeakSelfCycle = '''
    program P;
    uses runtime.arc;
    type
      TProc = reference to procedure;
      TButton = class
        FOnClick: TProc;
        procedure Wire;
      end;
    procedure TButton.Wire;
    begin
      FOnClick := procedure [Weak Self]
      begin
        if Self <> nil then Self.Wire()
      end
    end;
    procedure Make;
    var
      B: TButton;
    begin
      B := TButton.Create();
      B.Wire()
    end;
    begin
      Make();
      WriteLn('done')
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_ClosureWeakSelfCycle_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcClosureWeakSelfCycle, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', 'done' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ClosureSelfCycle_LeaksByDesign;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcClosureSelfCycle, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('strong Self-capture cycle leaks (documented until [Weak], ' +
    'got: ' + Output + ')', Pos('leak', Output) >= 0);
end;

procedure TE2ELeakCheckTests.TestDebug_MethodPtrCoercion_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcMethodPtrCoercionClean, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', 'ping' + LE + 'done' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ClosureEnv_ReleasedExactlyOnce;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcClosureEnvOnce, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '7' + LE + 'done' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_LinqLite_ProducedLists_NoLeak;
const
  { Phase 10: Map/Where allocate NEW lists; a string-producing Map's
    elements are ARC-managed.  Everything must balance once the produced
    lists are freed. }
  SrcLinqLeak = '''
    program P;
    uses Generics.Collections, Functional;
    var
      L: TList<Int>;
      M: TList<string>;
      W: TList<Int>;
    begin
      L := TList<Int>.Create();
      L.Add(1);
      L.Add(2);
      L.Add(3);
      M := L.Map<string>(N -> 'v' + IntToStr(N));
      W := L.Where(N -> N > 1);
      WriteLn(M[2], ':', W.Count);
      M.Clear();
      M.Free();
      W.Free();
      L.Free();
      WriteLn('done')
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcLinqLeak, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', 'v3:2' + LE + 'done' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ClosureArgBalance_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcClosureArgBalance, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', '7' + LE + 'done' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ClosureCapturedString_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRunWithRTLDebug(SrcClosureCapturedString, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout', 'alpha-beta' + LE + 'done' + LE, Output);
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

{ ---- Per-unit ARC teardown (<Unit>_fini) ---- }

{ Local copy of the base unit's implementation-private UnitNameOf: extract the
  unit name from a 'unit <name>;' header so the source can be written to the
  matching <name>.pas the unit loader expects. }
function FiniUnitNameOf(const ASrc: string): string;
var
  P, Q: Int;
begin
  P := Pos('unit ', ASrc);
  if P < 0 then begin Result := ''; Exit; end;
  P := P + 5;
  Q := P;
  while (Q < Length(ASrc)) and (ASrc[Q] <> Ord(';')) and (ASrc[Q] <> Ord(' '))
        and (ASrc[Q] <> 10) and (ASrc[Q] <> 13) do
    Q := Q + 1;
  Result := Copy(ASrc, P, Q - P);
end;

procedure FiniWriteFile(const APath, AContent: string);
var
  SL: TStringList;
begin
  SL := TStringList.Create();
  try
    SL.Text := AContent;
    SL.SaveToFile(APath);
  finally
    SL.Free();
  end;
end;

{ Delete a stale per-unit artefact set so every compile is COLD-cache. }
procedure FiniDeleteUnitArtefacts(const ADir, AUnitName: string);
begin
  if AUnitName = '' then Exit;
  DeleteFile(ADir + '/' + LowerCase(AUnitName) + '.pas');
  DeleteFile(ADir + '/' + LowerCase(AUnitName) + '.o');
  DeleteFile(ADir + '/' + LowerCase(AUnitName) + '.bif');
end;

function FiniRunProc(const AExe: string; AArgs: TStringList;
                     out AStdout: string): Int;
var
  Proc:  TProcess;
  I:     Int;
  Chunk: string;
begin
  Proc := TProcess.Create(nil);
  try
    Proc.Executable := AExe;
    if AArgs <> nil then
      for I := 0 to AArgs.Count - 1 do
        Proc.Parameters.Add(AArgs.Strings[I]);
    Proc.Execute();
    AStdout := '';
    repeat
      Chunk := Proc.ReadOutput();
      AStdout := AStdout + Chunk
    until (Chunk = '') and not Proc.Running;
    Proc.WaitOnExit();
    Result := Proc.ExitCode
  finally
    Proc.Free()
  end
end;

function TE2ELeakCheckTests.RunUnitFiniDebug(const ABackend, AUnit1Src,
  AUnit2Src, AProgSrc: string; out AOutput: string): Int;
var
  Dir, ProgPas, BinPath, CompOut: string;
  Args: TStringList;
  Rc: Int;
  NoArgs: TStringList;
begin
  Inc(FCounter);
  Dir := FScratch + '/unitfini' + IntToStr(FCounter) + '_' + ABackend;
  ForceDirectories(Dir);
  { Stale artefacts from a previous TestRunner invocation would warm the unit
    cache — delete them so the compile is cold and deterministic. }
  FiniDeleteUnitArtefacts(Dir, FiniUnitNameOf(AUnit1Src));
  FiniDeleteUnitArtefacts(Dir, FiniUnitNameOf(AUnit2Src));
  ProgPas := Dir + '/prog.pas';
  BinPath := Dir + '/prog';
  DeleteFile(ProgPas);
  DeleteFile(BinPath);
  if AUnit1Src <> '' then
    FiniWriteFile(Dir + '/' + LowerCase(FiniUnitNameOf(AUnit1Src)) + '.pas',
      AUnit1Src);
  if AUnit2Src <> '' then
    FiniWriteFile(Dir + '/' + LowerCase(FiniUnitNameOf(AUnit2Src)) + '.pas',
      AUnit2Src);
  FiniWriteFile(ProgPas, AProgSrc);
  Args := TStringList.Create();
  try
    Args.Add('--source');
    Args.Add(ProgPas);
    Args.Add('--unit-path');
    Args.Add(Dir);
    Args.Add('--unit-path');
    Args.Add(FRTLUnitPath);
    Args.Add('--unit-path');
    Args.Add(FStdlibUnitPath);
    Args.Add('--debug');
    Args.Add('--backend');
    Args.Add(ABackend);
    Args.Add('--output');
    Args.Add(BinPath);
    Rc := FiniRunProc(ProjectRoot() + 'compiler/target/blaise', Args, CompOut);
  finally
    Args.Free();
  end;
  if Rc <> 0 then
  begin
    AOutput := 'COMPILE FAILED (' + ABackend + '): ' + CompOut;
    Result := -Rc;
    if Result = 0 then Result := -1;
    Exit;
  end;
  NoArgs := TStringList.Create();
  try
    Result := FiniRunProc(BinPath, NoArgs, AOutput);
  finally
    NoArgs.Free();
  end;
end;

const
  SrcUnitFiniArrayUnit = '''
    unit UFinA;
    interface
    var
      UA: array[0..2] of string;
    procedure Fill();
    implementation
    procedure Fill();
    var
      I: Int;
    begin
      for I := 0 to 2 do
        UA[I] := 'u' + IntToStr(I);
    end;
    end.
    ''';
  SrcUnitFiniArrayProg = '''
    program P;
    uses UFinA;
    begin
      Fill();
      WriteLn(UA[1]);
    end.
    ''';

  SrcUnitFiniScalarUnit = '''
    unit UFinS;
    interface
    var
      US: string;
    procedure SetIt();
    implementation
    procedure SetIt();
    begin
      US := 'sca' + 'lar';
    end;
    end.
    ''';
  SrcUnitFiniScalarProg = '''
    program P;
    uses UFinS;
    begin
      SetIt();
      WriteLn(US);
    end.
    ''';

  SrcUnitFiniClassUnit = '''
    unit UFinC;
    interface
    type
      TThing = class
        Name: string;
        destructor Destroy; override;
      end;
    var
      GT: TThing;
    procedure MakeIt();
    implementation
    destructor TThing.Destroy;
    begin
      WriteLn('down ', Name);
      inherited Destroy();
    end;
    procedure MakeIt();
    begin
      GT := TThing.Create();
      GT.Name := 'thing';
    end;
    end.
    ''';
  SrcUnitFiniClassProg = '''
    program P;
    uses UFinC;
    begin
      MakeIt();
      WriteLn('run');
    end.
    ''';

  SrcUnitFiniImplUnit = '''
    unit UFinP;
    interface
    procedure Bump();
    function Get(): string;
    implementation
    var
      Hidden: string;
    procedure Bump();
    begin
      Hidden := Hidden + 'x';
    end;
    function Get(): string;
    begin
      Result := Hidden;
    end;
    end.
    ''';
  SrcUnitFiniImplProg = '''
    program P;
    uses UFinP;
    begin
      Bump();
      Bump();
      Bump();
      WriteLn(Get());
    end.
    ''';

  SrcUnitFiniOrderUnitX = '''
    unit UFinX;
    interface
    type
      TX = class
        Tag: string;
        destructor Destroy; override;
      end;
    var
      GX: TX;
    procedure MakeX();
    implementation
    destructor TX.Destroy;
    begin
      WriteLn('down ', Tag);
      inherited Destroy();
    end;
    procedure MakeX();
    begin
      GX := TX.Create();
      GX.Tag := 'X';
    end;
    end.
    ''';
  SrcUnitFiniOrderUnitY = '''
    unit UFinY;
    interface
    type
      TY = class
        Tag: string;
        destructor Destroy; override;
      end;
    var
      GY: TY;
    procedure MakeY();
    implementation
    destructor TY.Destroy;
    begin
      WriteLn('down ', Tag);
      inherited Destroy();
    end;
    procedure MakeY();
    begin
      GY := TY.Create();
      GY.Tag := 'Y';
    end;
    end.
    ''';
  SrcUnitFiniOrderProg = '''
    program P;
    uses UFinX, UFinY;
    begin
      MakeX();
      MakeY();
      WriteLn('run');
    end.
    ''';

  SrcUnitFiniProgFirstUnit = '''
    unit UProgFirst;
    interface
    type
      TApp = class
      public
        destructor Destroy; override;
      end;
    var
      Table: string;
    procedure Fill();
    implementation
    procedure Fill();
    begin
      Table := 'table-' + 'live';
    end;
    destructor TApp.Destroy;
    begin
      WriteLn('app down sees ', Table);
      inherited Destroy();
    end;
    initialization
      Fill();
    finalization
      WriteLn('unit final');
    end.
    ''';
  SrcUnitFiniProgFirstProg = '''
    program P;
    uses UProgFirst;
    var
      App: TApp;
    begin
      App := TApp.Create();
      WriteLn('run');
    end.
    ''';

  SrcHaltProg = '''
    program P;
    uses UProgFirst;
    var
      App: TApp;
      Msg: string;
    procedure Quit(ACode: Int);
    begin
      Halt(ACode);
    end;
    begin
      App := TApp.Create();
      Msg := 'held-' + 'string';
      WriteLn('run');
      Quit(3);
      WriteLn('after halt');
    end.
    ''';
  SrcHaltInFiniUnit = '''
    unit UHaltFin;
    interface
    var
      Count: Int;
    procedure Touch();
    implementation
    procedure Touch();
    begin
    end;
    finalization
      Count := Count + 1;
      WriteLn('fini ', Count);
      Halt(5);
    end.
    ''';
  SrcHaltInFiniProg = '''
    program P;
    uses UHaltFin;
    begin
      Touch();
      WriteLn('run');
    end.
    ''';

  SrcUnitFiniFinalUnit = '''
    unit UFinF;
    interface
    var
      FS: string;
    procedure SetF();
    implementation
    procedure SetF();
    begin
      FS := 'fin-' + 'live';
    end;
    finalization
      WriteLn('final sees ', FS);
    end.
    ''';
  SrcUnitFiniFinalProg = '''
    program P;
    uses UFinF;
    begin
      SetF();
      WriteLn('run');
    end.
    ''';

procedure TE2ELeakCheckTests.TestDebug_UnitGlobalStaticArrayOfString_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', SrcUnitFiniArrayUnit, '',
    SrcUnitFiniArrayProg, Output);
  AssertEquals('exit 0 (native), got: ' + Output, 0, ExitCode);
  AssertTrue('stdout has u1 (native), got: ' + Output, Pos('u1', Output) >= 0);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_UnitGlobalScalarString_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', SrcUnitFiniScalarUnit, '',
    SrcUnitFiniScalarProg, Output);
  AssertEquals('exit 0 (native), got: ' + Output, 0, ExitCode);
  AssertTrue('stdout has scalar (native), got: ' + Output,
    Pos('scalar', Output) >= 0);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_UnitGlobalClass_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', SrcUnitFiniClassUnit, '',
    SrcUnitFiniClassProg, Output);
  AssertEquals('exit 0 (native), got: ' + Output, 0, ExitCode);
  AssertTrue('destructor ran at exit (native), got: ' + Output,
    Pos('down thing', Output) >= 0);
  AssertTrue('run before down (native), got: ' + Output,
    Pos('run', Output) < Pos('down thing', Output));
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_UnitImplementationGlobal_NoLeak;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', SrcUnitFiniImplUnit, '',
    SrcUnitFiniImplProg, Output);
  AssertEquals('exit 0 (native), got: ' + Output, 0, ExitCode);
  AssertTrue('stdout has xxx (native), got: ' + Output, Pos('xxx', Output) >= 0);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_TwoUnits_FiniReverseOrder;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', SrcUnitFiniOrderUnitX,
    SrcUnitFiniOrderUnitY, SrcUnitFiniOrderProg, Output);
  AssertEquals('exit 0 (native), got: ' + Output, 0, ExitCode);
  AssertTrue('Y destroyed (native), got: ' + Output, Pos('down Y', Output) >= 0);
  AssertTrue('X destroyed (native), got: ' + Output, Pos('down X', Output) >= 0);
  AssertTrue('Y down before X down (native), got: ' + Output,
    Pos('down Y', Output) < Pos('down X', Output));
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_FinalizationSection_RunsBeforeRelease;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', SrcUnitFiniFinalUnit, '',
    SrcUnitFiniFinalProg, Output);
  AssertEquals('exit 0 (native), got: ' + Output, 0, ExitCode);
  AssertTrue('finalization ran and saw the global (native), got: ' + Output,
    Pos('final sees fin-live', Output) >= 0);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_Halt_RunsTeardown;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', SrcUnitFiniProgFirstUnit, '',
    SrcHaltProg, Output);
  AssertEquals('Halt''s exit code, got: ' + Output, 3, ExitCode);
  AssertTrue('the program body stopped at Halt, got: ' + Output,
    Pos('after halt', Output) < 0);
  AssertTrue('the program global was released while the unit was alive, got: ' +
    Output, Pos('app down sees table-live', Output) >= 0);
  AssertTrue('the unit''s finalization ran, got: ' + Output,
    Pos('unit final', Output) >= 0);
  AssertTrue('program globals before unit finalization, got: ' + Output,
    Pos('app down sees', Output) < Pos('unit final', Output));
  AssertTrue('no leak report, got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_Halt_InFinalization_RunsTeardownOnce;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', SrcHaltInFiniUnit, '',
    SrcHaltInFiniProg, Output);
  AssertEquals('the finalization''s Halt code, got: ' + Output, 5, ExitCode);
  AssertTrue('finalization ran, got: ' + Output, Pos('fini 1', Output) >= 0);
  AssertTrue('finalization ran once, got: ' + Output, Pos('fini 2', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ProgramGlobals_ReleasedBeforeUnitFinalization;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  ExitCode := RunUnitFiniDebug('native', SrcUnitFiniProgFirstUnit, '',
    SrcUnitFiniProgFirstProg, Output);
  AssertEquals('exit 0 (native), got: ' + Output, 0, ExitCode);
  AssertTrue('the program global object sees the unit still alive, got: ' +
    Output, Pos('app down sees table-live', Output) >= 0);
  AssertTrue('program global released before the unit is finalised, got: ' +
    Output, (Pos('unit final', Output) >= 0) and
    (Pos('app down', Output) < Pos('unit final', Output)));
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_SretReassign_NoLeak;
const
  Src =
    '''
    program P;
    type
      TTag = record
        Name: string;
        static function Cat(const A, C: TTag): TTag;
        function Grow(const C: TTag): TTag;
      end;
    static function TTag.Cat(const A, C: TTag): TTag;
    begin Result.Name := A.Name + C.Name end;
    function TTag.Grow(const C: TTag): TTag;
    begin Result.Name := Self.Name + C.Name end;
    function MakeTag(const S: string): TTag;
    begin Result.Name := S end;
    var X, Y, Z, M: TTag; I: Int;
    begin
      X.Name := 'a'; Y.Name := 'b';
      for I := 0 to 4 do Z := TTag.Cat(X, Y);   { static func, distinct dest }
      WriteLn('cat ', Z.Name);
      for I := 0 to 4 do Z := MakeTag('m');      { free func, distinct dest }
      WriteLn('make ', Z.Name);
      for I := 0 to 2 do X := TTag.Cat(X, Y);    { dest aliases ARG }
      WriteLn('alias-arg ', X.Name);
      M.Name := 'm';
      for I := 0 to 2 do M := M.Grow(Y);         { dest aliases RECEIVER }
      WriteLn('alias-recv ', M.Name)
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run (native)',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (native)', 0, ExitCode);
  AssertEquals('stdout (native)',
    'cat ab' + LE + 'make m' + LE + 'alias-arg abbb' + LE +
    'alias-recv mbbb' + LE, Output);
  AssertTrue('no leak report (native), got: ' + Output, Pos('leak', Output) < 0);
end;

procedure TE2ELeakCheckTests.TestDebug_ManagedRecordSelfAssign_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program P;
    uses SysUtils;
    type TRec = record A, B: string; N: Int; end;
    var R: TRec;
    begin
      R.A := IntToStr(1) + 'x'; R.B := IntToStr(2) + 'y'; R.N := 7;
      R := R;
      WriteLn(R.A, R.B)
    end.
    ''', '1x2y');
end;

procedure TE2ELeakCheckTests.TestDebug_ExceptionNoVarHandler_NoLeak;
begin
  { Bare catch-all — no handler variable owns the exception. }
  AssertLeakFreeOnAll(
    '''
    program P;
    uses SysUtils;
    begin
      try raise Exception.Create('x') except WriteLn('caught') end
    end.
    ''', 'caught');
  { on Type do — no variable. }
  AssertLeakFreeOnAll(
    '''
    program P;
    uses SysUtils;
    begin
      try raise Exception.Create('x') except on Exception do WriteLn('caught') end
    end.
    ''', 'caught');
  { else branch handles an unmatched exception without a variable. }
  AssertLeakFreeOnAll(
    '''
    program P;
    uses SysUtils;
    type EFoo = class(Exception) end;
    begin
      try raise Exception.Create('x')
      except on E: EFoo do WriteLn('foo') else WriteLn('else') end
    end.
    ''', 'else');
  { derived class caught by a no-variable base handler (guards concrete-class
    registration/deregistration). }
  AssertLeakFreeOnAll(
    '''
    program P;
    uses SysUtils;
    type EFoo = class(Exception) end;
    begin
      try raise EFoo.Create('x') except on Exception do WriteLn('caught') end
    end.
    ''', 'caught');
end;

{ BUG-20260721-novar-handler-nonlocal-exit-leak: a handler with no
  variable whose body leaves by Exit, or by raising a NEW exception, leaked
  the caught one -- every form: bare except, on T do, else. }
procedure TE2ELeakCheckTests.TestDebug_ExceptionNoVarHandler_NonLocalExit_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program P;
    uses SysUtils;
    type
      E1 = class(Exception);
      E2 = class(Exception);
    procedure BareExit;
    begin
      try raise E1.Create('a') except Exit end;
      WriteLn('not here')
    end;
    procedure TypedExit;
    begin
      try raise E1.Create('b') except on E1 do Exit; end;
      WriteLn('not here')
    end;
    function ElseExit: Int;
    begin
      Result := 1;
      try
        raise E2.Create('c')
      except
        on E1 do Result := 2;
      else
        begin Result := 3; Exit end;
      end;
      Result := 4
    end;
    procedure RaiseNew;
    begin
      try raise E1.Create('d') except raise E2.Create('e') end
    end;
    procedure TypedRaiseNew;
    begin
      try raise E1.Create('f') except on E1 do raise E2.Create('g'); end
    end;
    var I: Int;
    begin
      BareExit();
      TypedExit();
      WriteLn(ElseExit());
      for I := 1 to 3 do
        try RaiseNew() except on E: E2 do WriteLn(E.Message) end;
      try TypedRaiseNew() except on E: E2 do WriteLn(E.Message) end
    end.
    ''', '3' + LineEnding + 'e' + LineEnding + 'e' + LineEnding + 'e' +
      LineEnding + 'g');
end;

{ A bare `raise;` re-raised the RTL's current exception -- the LAST one
  raised.  After a nested try/except in the handler body had handled its
  own exception, that was the inner one, already released, and the program
  aborted (rc 134), with or without a handler variable. }
procedure TE2ELeakCheckTests.TestRun_BareReraise_AfterNestedHandledException;
const
  Src = '''
    program P;
    uses SysUtils;
    type
      E1 = class(Exception);
      E2 = class(Exception);
    procedure Inner;
    begin
      try raise E2.Create('inner') except on E2 do ; end
    end;
    procedure NoVar;
    begin
      try
        raise E1.Create('no var')
      except
        on E1 do
        begin
          try raise E2.Create('x') except on E2 do WriteLn('inner handled') end;
          raise
        end;
      end
    end;
    procedure WithVar;
    begin
      try
        raise E1.Create('with var')
      except
        on X: E1 do
        begin
          Inner();
          raise
        end;
      end
    end;
    procedure CatchAll;
    begin
      try
        raise E1.Create('catch-all')
      except
        try raise E2.Create('y') except WriteLn('inner handled') end;
        raise
      end
    end;
    begin
      try NoVar() except on E: E1 do WriteLn('outer got ', E.Message) end;
      try WithVar() except on E: E1 do WriteLn('outer got ', E.Message) end;
      try CatchAll() except on E: E1 do WriteLn('outer got ', E.Message) end
    end.
    ''';
begin
  AssertLeakFreeOnAll(Src, 'outer got catch-all');
  AssertRunsOnAll(Src,
    'inner handled' + LineEnding + 'outer got no var' + LineEnding +
    'outer got with var' + LineEnding + 'inner handled' + LineEnding +
    'outer got catch-all' + LineEnding, 0);
end;

procedure TE2ELeakCheckTests.TestDebug_OwnedTransientSetterValues_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program P;
    type
      IThing = interface
        function Val: Int;
      end;
      TThing = class(TObject, IThing)
        N: Int;
        function Val: Int;
      end;
      TFoo = class
        N: Int;
      end;
      THolder = class
        FFoo: TFoo;
        FArr: array[0..1] of TFoo;
        FThing: IThing;
        procedure SetFoo(V: TFoo);
        function GetItem(I: Int): TFoo;
        procedure SetItem(I: Int; V: TFoo);
        procedure SetThing(V: IThing);
        property Foo: TFoo read FFoo write SetFoo;
        property Items[I: Int]: TFoo read GetItem write SetItem; default;
        property Thing: IThing read FThing write SetThing;
        procedure Fill;
      end;
    function TThing.Val: Int; begin Result := N end;
    procedure THolder.SetFoo(V: TFoo); begin FFoo := V end;
    function THolder.GetItem(I: Int): TFoo; begin Result := FArr[I] end;
    procedure THolder.SetItem(I: Int; V: TFoo); begin FArr[I] := V end;
    procedure THolder.SetThing(V: IThing); begin FThing := V end;
    function MakeFoo(N: Int): TFoo;
    begin
      Result := TFoo.Create();
      Result.N := N
    end;
    function MakeTThing(N: Int): TThing;
    begin
      Result := TThing.Create();
      Result.N := N
    end;
    function MakeThing(N: Int): IThing;
    begin
      Result := MakeTThing(N)
    end;
    function MakeHolder: THolder;
    begin
      Result := THolder.Create()
    end;
    procedure THolder.Fill;
    begin
      Foo := MakeFoo(9);
      Thing := MakeThing(9)
    end;
    procedure Run;
    var H: THolder;
    begin
      H := THolder.Create();
      H.Foo := MakeFoo(1);
      H.Foo := MakeFoo(2);
      H.Items[0] := MakeFoo(3);
      H[1] := MakeFoo(4);
      H[1] := MakeFoo(5);
      H.Thing := MakeThing(6);
      H.Thing := MakeTThing(7);
      H.Fill();
      MakeHolder().Foo := MakeFoo(8);
      MakeHolder().Thing := MakeThing(8);
      WriteLn(H.Foo.N, H[0].N, H[1].N, H.Thing.Val())
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''', '9359' + #10 + 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_OwnedClassToInterface_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program t4;
    type
      IThing = interface
        function Val: Int;
      end;
      TThing = class(TObject, IThing)
        N: Int;
        function Val: Int;
      end;
      THolder = class
        FThing: IThing;
        procedure Fill;
      end;
    function TThing.Val: Int; begin Result := N end;
    function MakeTThing(N: Int): TThing;
    begin
      Result := TThing.Create();
      Result.N := N
    end;
    function AsThing(N: Int): IThing;
    begin
      Result := MakeTThing(N)
    end;
    procedure THolder.Fill;
    begin
      FThing := MakeTThing(3)
    end;
    function Use(T: IThing): Int;
    begin
      Result := T.Val()
    end;
    procedure Run;
    var
      H: THolder;
      T: IThing;
    begin
      T := MakeTThing(1);
      H := THolder.Create();
      H.FThing := MakeTThing(2);
      H.Fill();
      WriteLn(T.Val(), H.FThing.Val(), AsThing(4).Val(), Use(MakeTThing(5)))
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''', '1345' + #10 + 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_DiscardedStringResult_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program P;
    uses SysUtils;
    function MakeStr(N: Int): string;
    begin
      Result := 'x' + IntToStr(N)
    end;
    procedure Run;
    var I: Int;
    begin
      for I := 1 to 3 do
        MakeStr(I)
    end;
    begin
      Run();
      WriteLn('done')
    end.
    ''', 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_OwnedTransientCastsAndTests_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program p34;
    uses SysUtils;
    type
      IThing = interface
        function Val: Int;
      end;
      TThing = class(TObject, IThing)
        function Val: Int;
      end;
    function TThing.Val: Int; begin Result := 3 end;
    function MakeThing: TThing; begin Result := TThing.Create() end;
    function MakeObj: TObject; begin Result := TThing.Create() end;
    procedure Run;
    var I: IThing; T: TThing;
    begin
      WriteLn(MakeThing().ClassName);
      if MakeThing().ClassType = TThing then WriteLn('type ok');
      if Supports(MakeObj(), IThing) then WriteLn('supports');
      T := MakeObj() as TThing;
      WriteLn(T.Val());
      I := MakeObj() as IThing;
      WriteLn(I.Val());
      WriteLn((MakeObj() as TThing).Val());
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', 'TThing' + #10 + 'type ok' + #10 + 'supports' + #10 + '3' + #10 + '3' + #10 + '3' + #10 + 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_CtorResultReceiver_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program q17;
    type
      TC = class
        procedure Go;
        function Val: Int;
      end;
    procedure TC.Go;
    begin
      WriteLn('go');
    end;
    function TC.Val: Int;
    begin
      Result := 7;
    end;
    begin
      TC.Create().Go();
      WriteLn(TC.Create().Val());
    end.
    ''', 'go' + #10 + '7');
end;

procedure TE2ELeakCheckTests.TestDebug_FreeAndVarArgThroughOwnedBase_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program p33;
    type
      TFoo = class
        N: Int;
        destructor Destroy; override;
      end;
      THolder = class
        FFoo: TFoo;
        function GetFoo: TFoo;
        property Foo: TFoo read GetFoo;
      end;
    destructor TFoo.Destroy;
    begin
      WriteLn('destroy ', N);
      inherited Destroy();
    end;
    function THolder.GetFoo: TFoo; begin Result := FFoo end;
    function MakeFoo(N: Int): TFoo;
    begin
      Result := TFoo.Create();
      Result.N := N;
    end;
    function MakeHolder: THolder;
    begin
      Result := THolder.Create();
      Result.FFoo := MakeFoo(9);
    end;
    var
      H: THolder;
    begin
      MakeFoo(1).Free();
      H := MakeHolder();
      H.Foo.Free();
      WriteLn('mid');
      MakeHolder().FFoo.Free();
      WriteLn('done');
    end.
    ''', 'destroy 1' + #10 + 'mid' + #10 + 'destroy 9' + #10 + 'done');
  AssertLeakFreeOnAll(
    '''
    program p38;
    type
      TPt = record
        X, Y: Int;
        function Sum: Int;
      end;
      THolder = class
        P: TPt;
        N: Int;
      end;
    function TPt.Sum: Int; begin Result := X + Y end;
    function MakeHolder: THolder;
    begin
      Result := THolder.Create();
      Result.P.X := 2;
      Result.P.Y := 5;
      Result.N := 4;
    end;
    procedure Bump(var V: Int); begin V := V + 1 end;
    procedure Run;
    var
      Q: ^TPt;
    begin
      WriteLn(MakeHolder().P.Sum());
      Bump(MakeHolder().N);
      WriteLn('ok');
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', '7' + #10 + 'ok' + #10 + 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_OrdAtStringTransient_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program p32;
    uses SysUtils;
    function MakeStr(N: Int): string;
    begin
      Result := 'ab' + IntToStr(N);
    end;
    procedure Run;
    var I, S: Int;
    begin
      S := 0;
      for I := 1 to 3 do
        S := S + OrdAt(MakeStr(I), 1) + OrdAt('x' + IntToStr(I), 0);
      WriteLn(S);
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', '654' + #10 + 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_AddrOfOwnedTransientField_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program p37;
    type
      TObj = class
        N: Int;
        destructor Destroy; override;
      end;
      PInt = ^Int;
    destructor TObj.Destroy;
    begin
      WriteLn('destroy');
      inherited Destroy();
    end;
    function MakeObj: TObj; begin Result := TObj.Create() end;
    procedure Run;
    var P: PInt;
    begin
      P := @MakeObj().N;
      WriteLn(Assigned(P));
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', 'destroy' + #10 + 'True' + #10 + 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_OwnedIntoWeakTargets_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program p36;
    type
      IThing = interface
        function Val: Int;
      end;
      TThing = class(TObject, IThing)
        function Val: Int;
        destructor Destroy; override;
      end;
    function TThing.Val: Int; begin Result := 3 end;
    destructor TThing.Destroy;
    begin
      WriteLn('destroy');
      inherited Destroy();
    end;
    function MakeThing: TThing; begin Result := TThing.Create() end;
    function MakeI: IThing; begin Result := TThing.Create() end;
    procedure Run;
    var
      [Weak] W: TThing;
      [Weak] WI: IThing;
      S: TThing;
    begin
      W := MakeThing();
      WriteLn(Assigned(W));
      S := MakeThing();
      W := S;
      WriteLn(Assigned(W));
      S := nil;
      WriteLn(Assigned(W));
      WI := MakeI();
      WriteLn(Assigned(WI));
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', 'destroy' + #10 + 'False' + #10 + 'True' + #10 + 'destroy' + #10 + 'False' + #10 + 'destroy' + #10 + 'False' + #10 + 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_MethodPtrAndClosureCopies_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program FatCopies;
    type
      TMeth = procedure of object;
      TClos = reference to procedure;
      THold = class N: Int; procedure Hi; end;
      TRec = record M: TMeth; C: TClos; end;
      PRec = ^TRec;
      TObj = class M: TMeth; C: TClos; R: TRec; procedure Run; end;
    procedure THold.Hi; begin WriteLn('hi ', N) end;
    var GM: TMeth; GC: TClos; GR: TRec; AM: array[0..1] of TMeth; AC: array of TClos; PR: PRec;
    procedure TObj.Run;
    var LM: TMeth; LC: TClos;
    begin
      LM := M; LM(); LM := Self.R.M; LM();
      LC := C; LC(); LC := Self.R.C; LC();
      M := GM; M(); C := GC; C();
      R.M := LM; R.M(); R.C := LC; R.C();
    end;
    procedure VarTargets(var VM: TMeth; var VC: TClos);
    var LM: TMeth; LC: TClos;
      procedure Inner;
      begin
        LM := VM; LM(); VM := GR.M; VM();
        LC := VC; LC(); VC := GR.C; VC();
      end;
    begin
      Inner(); VM := AM[1]; VM(); VC := AC[0]; VC(); LM := PR^.M; LM(); LC := PR^.C; LC();
    end;
    procedure Run;
    var H: THold; O: TObj; LM: TMeth; LC: TClos;
    begin
      H := THold.Create(); H.N := 7;
      GM := @H.Hi; GC := procedure begin WriteLn('clos ', H.N) end;
      GR.M := GM; GR.C := GC; AM[1] := GM; SetLength(AC, 1); AC[0] := GC; PR := @GR;
      O := TObj.Create(); O.M := GM; O.C := GC; O.R.M := GM; O.R.C := GC;
      O.Run();
      LM := GM; LC := GC;
      VarTargets(LM, LC); LM(); LC();
      GC := nil; SetLength(AC, 0); GR.C := nil; LC := nil;
      O.C := nil; O.R.C := nil;
      AM[0] := LM; LM := AM[0]; LM();
      LC := procedure begin WriteLn('e ', H.N) end; SetLength(AC, 2); AC[1] := LC; LC := nil;
      LC := AC[1]; LC(); AC[1] := nil; LC := nil; SetLength(AC, 0);
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', 'hi 7' + #10 +
    'hi 7' + #10 +
    'clos 7' + #10 +
    'clos 7' + #10 +
    'hi 7' + #10 +
    'clos 7' + #10 +
    'hi 7' + #10 +
    'clos 7' + #10 +
    'hi 7' + #10 +
    'hi 7' + #10 +
    'clos 7' + #10 +
    'clos 7' + #10 +
    'hi 7' + #10 +
    'clos 7' + #10 +
    'hi 7' + #10 +
    'clos 7' + #10 +
    'hi 7' + #10 +
    'clos 7' + #10 +
    'hi 7' + #10 +
    'e 7' + #10 +
    'done');
end;

procedure TE2ELeakCheckTests.TestDebug_FieldStoresThroughCallsAndSelf_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program FieldStores;
    type
      TColor = (cRed, cGreen, cBlue);
      TSmallSet = set of TColor;
      TBig = set of 0..127;
      TSA = array[0..1] of Int;
      TProc = procedure;
      TRec = record F: TSmallSet; B: TBig; end;
      TObj = class
        S: String; P: TProc; A: TSA; R: TRec;
        procedure Run(const G: TSA);
      end;
    var GO: TObj;
    procedure Hello; begin WriteLn('hello') end;
    function MakeObj: TObj; begin Result := GO end;
    procedure TObj.Run(const G: TSA);
    begin
      A := G; R.F := [cRed, cBlue]; R.B := [3, 100];
      WriteLn(A[0], ' ', A[1], ' ', cBlue in R.F, ' ', 100 in R.B);
    end;
    procedure Run;
    var G: TSA; I: Int;
    begin
      GO := TObj.Create();
      for I := 1 to 3 do
      begin
        MakeObj().S := 'abc'; MakeObj().P := @Hello;
        G[0] := I; G[1] := Length(GO.S); GO.Run(G);
      end;
      GO.P(); WriteLn(GO.S);
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', '1 3 True True' + #10 +
    '2 3 True True' + #10 +
    '3 3 True True' + #10 +
    'hello' + #10 +
    'abc' + #10 +
    'done');
end;

procedure TE2ELeakCheckTests.TestDebug_ArrayFieldElementStores_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program ArrayFieldElems;
    type
      TDyn = array of Int;
      TClos = reference to function: Int;
      TMeth = procedure of object;
      THold = class N: Int; procedure Hi; end;
      TObj = class
        M: array[0..1] of TMeth; C: array of TClos; D: array[0..1] of TDyn;
        F: array[0..2] of Float64; S: array of Float32;
        procedure Run;
      end;
    var H: THold; GO: TObj;
    procedure THold.Hi; begin WriteLn('hi ', N) end;
    function MakeObj: TObj; begin Result := GO end;
    function Mk(N: Int): TDyn; begin SetLength(Result, 2); Result[1] := N end;
    procedure TObj.Run;
    var L: TMeth; K: TClos; X: TDyn;
    begin
      M[1] := @H.Hi; L := M[1]; L();
      C[0] := function: Int begin Result := 77 end; K := C[0]; WriteLn(K());
      X := Mk(5); D[0] := X; SetLength(X, 0); X := Mk(9); WriteLn(D[0][1], ' ', X[1]);
      F[2] := 2.5; S[1] := F[2] / 2; WriteLn(F[2]:0:2, ' ', S[1]:0:2);
    end;
    procedure Run;
    var I: Int; K: TClos; L: TMeth;
    begin
      H := THold.Create(); H.N := 7; GO := TObj.Create(); SetLength(GO.C, 1); SetLength(GO.S, 2);
      for I := 1 to 2 do
      begin
        GO.Run();
        MakeObj().M[0] := GO.M[1]; L := GO.M[0]; L();
        MakeObj().C[0] := nil; K := GO.C[0]; WriteLn(Assigned(K));
        MakeObj().F[0] := I * 1.5; WriteLn(GO.F[0]:0:2);
      end;
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', 'hi 7' + #10 +
    '77' + #10 +
    '5 9' + #10 +
    '2.50 1.25' + #10 +
    'hi 7' + #10 +
    'False' + #10 +
    '1.50' + #10 +
    'hi 7' + #10 +
    '77' + #10 +
    '5 9' + #10 +
    '2.50 1.25' + #10 +
    'hi 7' + #10 +
    'False' + #10 +
    '3.00' + #10 +
    'done');
end;

procedure TE2ELeakCheckTests.TestDebug_ForInOwnedCollection_ExitPaths_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program ForInExits;
    uses SysUtils, Generics.Collections;
    type
      TItem = class
        Tag: Int;
        constructor Create(ATag: Int);
        destructor Destroy; override;
      end;
      TOwner = class
        FItems: TList<TItem>;
        constructor Create();
        function Items(): TList<TItem>;
        function FindValue(ATag: Int): TItem;
        function FindPlain(ATag: Int): TItem;
        function FindBreak(ATag: Int): TItem;
        function Retries(): Int;
      end;
    var Alive: Int;
    constructor TItem.Create(ATag: Int); begin Tag := ATag; Alive := Alive + 1 end;
    destructor TItem.Destroy; begin Alive := Alive - 1; inherited Destroy() end;
    constructor TOwner.Create();
    var I: Int;
    begin
      FItems := TList<TItem>.Create();
      for I := 1 to 5 do FItems.Add(TItem.Create(I));
    end;
    function TOwner.Items(): TList<TItem>; begin Result := FItems end;
    function TOwner.FindValue(ATag: Int): TItem;
    var C: TItem;
    begin
      for C in Items() do
        if C.Tag = ATag then
          Exit(C);
      Result := nil;
    end;
    function TOwner.FindPlain(ATag: Int): TItem;
    var C: TItem;
    begin
      Result := nil;
      for C in Items() do
        if C.Tag = ATag then
        begin
          Result := C;
          Exit;
        end;
    end;
    function TOwner.FindBreak(ATag: Int): TItem;
    var C: TItem;
    begin
      Result := nil;
      for C in Items() do
        if C.Tag = ATag then
        begin
          Result := C;
          Break;
        end;
    end;
    function TOwner.Retries(): Int;
    var C: TItem; Pass: Int;
    begin
      Result := 0;
      for Pass := 1 to 3 do
        try
          for C in Items() do
            if C.Tag = 2 then
              raise Exception.Create('again');
        except
          on E: Exception do Result := Result + 1;
        end;
    end;
    procedure Check(const AName: string; AMode: Int);
    var O: TOwner; F: TItem; N: Int;
    begin
      Alive := 0;
      N := 0;
      O := TOwner.Create();
      case AMode of
        0: F := O.FindValue(3);
        1: F := O.FindValue(99);
        2: F := O.FindPlain(3);
        3: F := O.FindBreak(3);
        4: N := O.Retries();
      end;
      if F <> nil then N := F.Tag;
      F := nil;
      O := nil;
      WriteLn(AName, ' ', N, ' alive=', Alive);
    end;
    begin
      Check('exit-value', 0);
      Check('not-found', 1);
      Check('exit', 2);
      Check('break', 3);
      Check('retries', 4);
    end.
    ''',
    'exit-value 3 alive=0' + #10 +
    'not-found 0 alive=0' + #10 +
    'exit 3 alive=0' + #10 +
    'break 3 alive=0' + #10 +
    'retries 3 alive=0');
end;

procedure TE2ELeakCheckTests.TestDebug_NonOwningRecordField_TakesNoReference;
begin
  AssertLeakFreeOnAll(
    '''
    program WeakRecField;
    type
      TTrack = class
      end;
      TRec = record
        [Weak] Peer: TTrack;
        [Unretained] Raw: TTrack;
      end;
    procedure SetVia(var R: TRec; T: TTrack);
    begin
      R.Peer := T;
      R.Raw := T;
    end;
    procedure Local;
    var
      R, R2: TRec;
      K: TTrack;
    begin
      K := TTrack.Create();
      R.Peer := K;
      R.Raw := K;
      SetVia(R2, K);
      K := nil;
      WriteLn(R.Peer = nil, ' ', R2.Peer = nil);
    end;
    begin
      Local();
    end.
    ''', 'True True');
end;

procedure TE2ELeakCheckTests.TestDebug_DiscardedResults_ReceiverAndInterface_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program Discards;
    type
      TArr = array of Int;
      IA = interface
        function GetA(): TArr;
        function GetS(): string;
        function GetO(): TObject;
      end;
      TC = class(IA)
        Inner: TC;
        function GetA(): TArr;
        function GetS(): string;
        function GetO(): TObject;
      end;
    function TC.GetA(): TArr; begin SetLength(Result, 3); end;
    function TC.GetS(): string; begin Result := 's' + Chr(49); end;
    function TC.GetO(): TObject; begin Result := TObject.Create(); end;
    function MkC(): TC; begin Result := TC.Create(); end;
    procedure InRoutine(L: TC; J: IA);
    begin
      L.GetA(); L.Inner.GetA(); J.GetA(); J.GetS(); J.GetO();
    end;
    var C: TC; I: IA;
    begin
      C := TC.Create();
      C.Inner := TC.Create();
      I := TC.Create();
      C.GetA(); C.Inner.GetA(); MkC().GetA();
      I.GetA(); I.GetS(); I.GetO();
      InRoutine(C, I);
      WriteLn('done');
    end.
    ''', 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_DynArray_LeakReported;
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { a node that holds itself in an array of nodes: a cycle that keeps the
    node and its array alive }
  AssertTrue('compile+run', CompileAndRunWithRTLDebugOn(beNative,
    '''
    program DynLeak;
    type
      TNode = class
        Kids: array of TNode;
      end;
    var N: TNode;
    begin
      N := TNode.Create();
      SetLength(N.Kids, 1);
      N.Kids[0] := N;
      N := nil;
      WriteLn('end');
    end.
    ''', Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertTrue('the leaked array is reported, got: ' + Output,
    Pos('- dynarray (rc=1)', Output) >= 0);
  AssertTrue('and its node, got: ' + Output, Pos('- TNode (rc=1)', Output) >= 0);
end;

procedure TE2ELeakCheckTests.TestDebug_DynArray_EveryBuildPath_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program DynPaths;
    type
      TRec = record S: string; N: Int; end;
    var
      A, B, C: array of string;
      R: array of TRec;
      I: Int;
    begin
      SetLength(A, 3);
      for I := 0 to 2 do A[I] := 'a' + Chr(48 + I);
      SetLength(A, 5);             { grow, uniquely owned }
      SetLength(A, 2);             { shrink }
      B := A;
      SetLength(B, 4);             { copy-on-write }
      C := Copy(A, 0, 1) + B;
      C := Concat(C, A);
      Delete(C, 1, 2);
      Insert(A, C, 1);
      SetLength(R, 2);
      R[1].S := 'r';
      SetLength(R, 0);
      WriteLn(Length(A), ' ', Length(B), ' ', Length(C));
    end.
    ''', '2 4 7');
end;

procedure TE2ELeakCheckTests.TestDebug_MethodLiteral_SelfUnused_NoCycle;
begin
  AssertLeakFreeOnAll(
    '''
    program Unused;
    uses SysUtils, Generics.Collections;
    type
      TProc = reference to procedure;
      { a signal that wraps handlers in its own methods, as TNotifySignal does }
      TSig = class
        Slots: TList<TProc>;
        constructor Create();
        destructor Destroy; override;
        procedure Connect(const AMsg: string);
        procedure ConnectN(N: Int);
        procedure Emit();
      end;
    var Alive: Int;
    constructor TSig.Create(); begin Slots := TList<TProc>.Create(); Alive := Alive + 1 end;
    destructor TSig.Destroy; begin Alive := Alive - 1; inherited Destroy() end;
    procedure TSig.Connect(const AMsg: string);
    begin
      Slots.Add(procedure begin WriteLn(AMsg) end);
    end;
    procedure TSig.ConnectN(N: Int);
    var K: Int;
    begin
      K := N * 2;
      Slots.Add(procedure begin WriteLn(K) end);
      Slots.Add(procedure begin WriteLn(K + 1) end);
    end;
    procedure TSig.Emit();
    var P: TProc;
    begin
      for P in Slots do P();
    end;
    var S: TSig;
    begin
      Alive := 0;
      S := TSig.Create();
      S.Connect('one');
      S.ConnectN(5);
      S.Emit();
      S := nil;
      WriteLn('alive=', Alive);
    end.
    ''',
    'one' + #10 + '10' + #10 + '11' + #10 + 'alive=0');
end;

procedure TE2ELeakCheckTests.TestDebug_MethodLiteral_SelfUses_KeepAlive;
begin
  AssertLeakFreeOnAll(
    '''
    program Forms;
    uses SysUtils, Generics.Collections;
    type
      TProc = reference to procedure;
      TFn = reference to function: Int;
      TMeth = procedure of object;
      TOther = class
        procedure Foo(N: Int);
      end;
      TBase = class
        procedure Hello(); virtual;
      end;
      THolder = class(TBase)
      private
        FName: string;
        FCount: Int;
        FItems: TList<Int>;
        FArr: array[0..1] of Int;
        FOther: TOther;
        function GetName(): string;
      public
        constructor Create(const AName: string);
        destructor Destroy; override;
        procedure Hello(); override;
        procedure Greet();
        function Twice(N: Int): Int;
        property Name: string read GetName;
        procedure FieldRead();
        procedure FieldWrite();
        procedure CallStmt();
        procedure CallExpr();
        procedure PropRead();
        procedure ExplicitSelf();
        procedure Inherited_();
        procedure AddrOfMethod();
        procedure Nested();
        procedure ForInField();
        procedure VarArg();
        procedure ArrayField();
        procedure SelfAsArg();
        procedure FieldReceiver();
        procedure FuncResult();
      end;
    var
      Alive: Int;
      G: TList<TProc>;
      GF: TList<TFn>;
    procedure TOther.Foo(N: Int); begin WriteLn('foo ', N, ' alive=', Alive) end;
    procedure TBase.Hello(); begin WriteLn('base hello alive=', Alive) end;
    procedure Bump(var N: Int); begin N := N + 1 end;
    procedure Show(H: THolder); begin WriteLn('show ', H.FName, ' alive=', Alive) end;
    constructor THolder.Create(const AName: string);
    begin
      FName := AName; FItems := TList<Int>.Create(); FItems.Add(7);
      FArr[0] := 5; FOther := TOther.Create(); Alive := Alive + 1;
    end;
    destructor THolder.Destroy; begin Alive := Alive - 1; inherited Destroy() end;
    function THolder.GetName(): string; begin Result := 'n:' + FName end;
    procedure THolder.Hello(); begin WriteLn('hello') end;
    procedure THolder.Greet(); begin WriteLn('greet ', FName, ' alive=', Alive) end;
    function THolder.Twice(N: Int): Int; begin Result := 2 * N end;
    procedure THolder.FieldRead(); begin G.Add(procedure begin WriteLn('read ', FName, ' alive=', Alive) end) end;
    procedure THolder.FieldWrite(); begin G.Add(procedure begin FCount := FCount + 3; WriteLn('write ', FCount, ' alive=', Alive) end) end;
    procedure THolder.CallStmt(); begin G.Add(procedure begin Greet() end) end;
    procedure THolder.CallExpr(); begin G.Add(procedure begin WriteLn('twice ', Twice(4), ' alive=', Alive) end) end;
    procedure THolder.PropRead(); begin G.Add(procedure begin WriteLn('prop ', Name, ' alive=', Alive) end) end;
    procedure THolder.ExplicitSelf(); begin G.Add(procedure begin WriteLn('self ', Self.FName, ' alive=', Alive) end) end;
    procedure THolder.Inherited_(); begin G.Add(procedure begin inherited Hello() end) end;
    procedure THolder.AddrOfMethod();
    begin
      G.Add(procedure var M: TMeth; begin M := @Greet; M() end);
    end;
    procedure THolder.Nested();
    begin
      G.Add(procedure var Q: TProc; begin Q := procedure begin WriteLn('nested ', FName, ' alive=', Alive) end; Q() end);
    end;
    procedure THolder.ForInField();
    begin
      G.Add(procedure var X: Int; begin for X in FItems do WriteLn('forin ', X, ' alive=', Alive) end);
    end;
    procedure THolder.VarArg(); begin G.Add(procedure begin Bump(FCount); WriteLn('vararg ', FCount, ' alive=', Alive) end) end;
    procedure THolder.ArrayField(); begin G.Add(procedure begin WriteLn('array ', FArr[0], ' alive=', Alive) end) end;
    procedure THolder.SelfAsArg(); begin G.Add(procedure begin Show(Self) end) end;
    procedure THolder.FieldReceiver(); begin G.Add(procedure begin FOther.Foo(9) end) end;
    procedure THolder.FuncResult(); begin GF.Add(function: Int begin Result := FCount + 100 end) end;

    procedure Run(AForm: Int);
    var H: THolder; P: TProc; F: TFn;
    begin
      H := THolder.Create('h' + IntToStr(AForm));
      case AForm of
        0: H.FieldRead(); 1: H.FieldWrite(); 2: H.CallStmt(); 3: H.CallExpr();
        4: H.PropRead(); 5: H.ExplicitSelf(); 6: H.Inherited_(); 7: H.AddrOfMethod();
        8: H.Nested(); 9: H.ForInField(); 10: H.VarArg(); 11: H.ArrayField();
        12: H.SelfAsArg(); 13: H.FieldReceiver(); 14: H.FuncResult();
      end;
      H := nil;
      for P in G do P();
      for F in GF do WriteLn('func ', F(), ' alive=', Alive);
      G.Clear(); GF.Clear();
    end;

    var I: Int;
    begin
      G := TList<TProc>.Create(); GF := TList<TFn>.Create();
      for I := 0 to 14 do
      begin
        Run(I);
        WriteLn('  after run alive=', Alive);
      end;
    end.
    ''',
    'read h0 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'write 3 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'greet h2 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'twice 8 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'prop n:h4 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'self h5 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'base hello alive=1' + #10 +
    '  after run alive=0' + #10 +
    'greet h7 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'nested h8 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'forin 7 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'vararg 1 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'array 5 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'show h12 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'foo 9 alive=1' + #10 +
    '  after run alive=0' + #10 +
    'func 100 alive=1' + #10 +
    '  after run alive=0');
end;

procedure TE2ELeakCheckTests.TestDebug_ForInStaticArrayElem_NoLeak;
begin
  { BUG-023: a for..in loop variable that is a static array of managed
    values (TPair, TOne) is a value copy of each element.  The copy retained
    nothing while the variable's scope-exit release released its last
    value, so the array's own strings were over-released; on arm64 the
    16-byte element was also loaded as one 8-byte word.  Every collection
    form: dynamic array, static array, a one-element (8-byte) static array,
    and class elements. }
  AssertLeakFreeOnAll(
    '''
    program ForInSAElem;
    uses SysUtils;
    type
      TPair = array[0..1] of String;
      TOne = array[0..0] of String;
      TBox = class N: Int32; constructor Create(AN: Int32); end;
      TBoxes = array[0..1] of TBox;
    var DA: array of TPair; SA: array[0..1] of TPair; D1: array of TOne;
      DB: array of TBoxes;
    constructor TBox.Create(AN: Int32); begin N := AN end;
    procedure Run;
    var E: TPair; O: TOne; B: TBoxes; Acc: String;
    begin
      SetLength(DA, 2);
      DA[0][0] := IntToStr(10) + 'a'; DA[0][1] := IntToStr(11) + 'b';
      DA[1][0] := IntToStr(20) + 'c'; DA[1][1] := IntToStr(21) + 'd';
      SA[0] := DA[0]; SA[1] := DA[1];
      SetLength(D1, 2); D1[0][0] := IntToStr(1) + 'x'; D1[1][0] := IntToStr(2) + 'y';
      SetLength(DB, 2);
      DB[0][0] := TBox.Create(5); DB[0][1] := TBox.Create(6);
      DB[1][0] := TBox.Create(7); DB[1][1] := TBox.Create(8);
      Acc := '';
      for E in DA do Acc := Acc + E[0] + E[1] + ' ';
      for E in SA do Acc := Acc + E[0] + E[1] + ' ';
      for O in D1 do Acc := Acc + O[0] + ' ';
      for B in DB do Acc := Acc + IntToStr(B[0].N + B[1].N) + ' ';
      WriteLn(Acc);
      WriteLn(DA[0][0], ' ', DA[1][1], ' ', SA[1][0], ' ', D1[1][0], ' ', DB[1][1].N)
    end;
    begin
      Run();
      DA := nil; D1 := nil; DB := nil;
      SA[0][0] := ''; SA[0][1] := ''; SA[1][0] := ''; SA[1][1] := '';
      WriteLn('done')
    end.
    ''', '10a11b 20c21d 10a11b 20c21d 1x 2y 11 15 ' + #10 +
      '10a 21d 20c 2y 8' + #10 + 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_ForInStaticArrayElem_MoreForms_NoLeak;
begin
  { BUG-023, the remaining shapes: an enumerator whose Current returns a
    static array (both ISAs took the scalar path: one word stored, no
    ARC), an open-array parameter, a global and a captured loop variable,
    a record element holding a static array, and an unmanaged element. }
  AssertLeakFreeOnAll(
    '''
    program ForInSAMore;
    uses SysUtils;
    type
      TPair = array[0..1] of String;
      TQuad = array[0..3] of Byte;
      TRec = record P: TPair; K: Int32; end;
      TPairEnum = class I: Int32; function MoveNext: Boolean;
        function GetCurrent: TPair; property Current: TPair read GetCurrent; end;
      TPairs = class function GetEnumerator: TPairEnum; end;
    var GE: TPair; DA: array of TPair; RA: array of TRec; QA: array of TQuad;
      Acc: String;
    function TPairEnum.MoveNext: Boolean; begin I := I + 1; Result := I <= 2 end;
    function TPairEnum.GetCurrent: TPair;
    begin Result[0] := 'e' + IntToStr(I); Result[1] := 'f' + IntToStr(I) end;
    function TPairs.GetEnumerator: TPairEnum; begin Result := TPairEnum.Create() end;
    procedure Open(const A: array of TPair);
    var E: TPair;
    begin for E in A do Acc := Acc + E[1] + ' ' end;
    procedure Captured;
    var E: TPair;
      procedure Inner; begin for E in DA do Acc := Acc + E[0] + ' ' end;
    begin Inner(); Acc := Acc + E[1] + ' ' end;
    procedure Run;
    var E: TPair; R: TRec; Q: TQuad; Ps: TPairs; N: Int32;
    begin
      SetLength(DA, 2);
      DA[0][0] := IntToStr(1) + 'a'; DA[0][1] := IntToStr(1) + 'b';
      DA[1][0] := IntToStr(2) + 'a'; DA[1][1] := IntToStr(2) + 'b';
      SetLength(RA, 1); RA[0].P := DA[1]; RA[0].K := 7;
      SetLength(QA, 2); QA[0][3] := 9; QA[1][0] := 4;
      Ps := TPairs.Create();
      for E in Ps do Acc := Acc + E[0] + E[1] + ' ';
      Ps.Free();
      Open(DA);
      for GE in DA do Acc := Acc + GE[0] + ' ';
      Captured();
      for R in RA do Acc := Acc + R.P[0] + IntToStr(R.K) + ' ';
      N := 0;
      for Q in QA do N := N + Q[0] + Q[3];
      WriteLn(Acc, N)
    end;
    begin
      Run();
      DA := nil; RA := nil; QA := nil; GE[0] := ''; GE[1] := ''; Acc := '';
      WriteLn('done')
    end.
    ''', 'e1f1 e2f2 1b 2b 1a 2a 1a 2a 2b 2a7 13' + #10 + 'done');
end;

procedure TE2ELeakCheckTests.TestDebug_ForInForms_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program ForInForms;
    uses SysUtils, Generics.Collections;
    type
      TBig = set of 0..127;
      TClos = reference to function: Int32;
      IFoo = interface function Get: Int32; end;
      THold = class(TObject, IFoo) N: Int32; function Get: Int32; end;
      TSA = array[0..1] of String;
      TDA = array of IFoo;
      TCA = array of TClos;
      TJA = array[0..1] of TBig;
      PSA = ^TSA;
      TRec = record S: TSA; D: TDA; end;
      TObj = class S: TSA; D: TDA; C: TCA; J: TJA; R: TRec; procedure Run; end;
      TPt = record X, Y: Float64; end;
      TPtEnum = class I: Int32; function MoveNext: Boolean; function GetCurrent: TPt;
        property Current: TPt read GetCurrent; end;
      TPts = class function GetEnumerator: TPtEnum; end;
      TDEnum = class I: Int32; function MoveNext: Boolean; function GetCurrent: Float64;
        property Current: Float64 read GetCurrent; end;
      TDs = class function GetEnumerator: TDEnum; end;
    var Hold: THold; GO: TObj; PS: PSA; AR: array[0..1] of TRec;
    function THold.Get: Int32; begin Result := N end;
    function TPtEnum.MoveNext: Boolean; begin I := I + 1; Result := I <= 2 end;
    function TPtEnum.GetCurrent: TPt; begin Result.X := I; Result.Y := I * 0.5 end;
    function TPts.GetEnumerator: TPtEnum; begin Result := TPtEnum.Create() end;
    function TDEnum.MoveNext: Boolean; begin I := I + 1; Result := I <= 3 end;
    function TDEnum.GetCurrent: Float64; begin Result := I * 1.25 end;
    function TDs.GetEnumerator: TDEnum; begin Result := TDEnum.Create() end;
    function MkD: TDA; begin Result := GO.D end;
    function MkObj: TObj; begin Result := GO end;
    function MkStr(N: Int32): String; begin Result := 'ab' + IntToStr(N) end;
    function MkList: TList<Int32>; begin Result := TList<Int32>.Create(); Result.Add(4); Result.Add(5) end;
    procedure TObj.Run;
    var E: String; F: IFoo; K: TClos; B: TBig; I: Int32;
    begin
      for E in S do Write(E, ' '); for F in D do Write(F.Get(), ' ');
      for K in C do Write(K(), ' '); for B in J do Write(100 in B, ' ');
      for E in Self.R.S do Write(E, ' '); WriteLn();
    end;
    procedure VarS(var A: TSA; var B: TDA);
    var E: String; F: IFoo;
    begin
      for E in A do Write(E, ' '); for F in B do Write(F.Get(), ' '); WriteLn();
    end;
    procedure Cap;
    var A: TSA; F: IFoo;
      procedure Inner; var E: String; begin for E in A do Write(E, ' '); for F in GO.D do Write(F.Get(), ' ') end;
    begin A[0] := 'c'; A[1] := 'd'; Inner(); WriteLn() end;
    procedure Run;
    var E: String; F: IFoo; C, I: Int32; P: TPt; D: Float64; Pts: TPts; Ds: TDs; B: TBig;
    begin
      Hold := THold.Create(); Hold.N := 9;
      GO := TObj.Create(); GO.S[0] := 'a'; GO.S[1] := 'b'; SetLength(GO.D, 2); GO.D[0] := Hold; GO.D[1] := Hold;
      SetLength(GO.C, 1); GO.C[0] := function: Int32 begin Result := 77 end;
      GO.J[1] := [100]; GO.R.S[0] := 'x'; GO.R.S[1] := 'y'; GO.R.D := GO.D; AR[1] := GO.R; PS := @GO.S;
      GO.Run(); VarS(GO.S, GO.D); Cap();
      for E in PS^ do Write(E, ' '); for E in AR[1].S do Write(E, ' ');
      for F in MkD() do Write(F.Get(), ' '); for F in MkObj().D do Write(F.Get(), ' '); WriteLn();
      for C in MkStr(7) do Write(C, ' '); WriteLn();
      B := [1, 70, 127]; for I in B do Write(I, ' '); WriteLn();
      for I in MkList() do Write(I, ' '); WriteLn();
      Pts := TPts.Create(); for P in Pts do Write(P.X:0:1, ',', P.Y:0:1, ' '); WriteLn();
      Ds := TDs.Create(); for D in Ds do Write(D:0:2, ' '); WriteLn();
      E := ''; for C in E do Write('!'); WriteLn('empty');
      GO.C[0] := nil;
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', 'a b 9 9 77 False True x y ' + #10 +
    'a b 9 9 ' + #10 +
    'c d 9 9 ' + #10 +
    'a b x y 9 9 9 9 ' + #10 +
    '97 98 55 ' + #10 +
    '1 70 127 ' + #10 +
    '4 5 ' + #10 +
    '1.0,0.5 2.0,1.0 ' + #10 +
    '1.25 2.50 3.75 ' + #10 +
    'empty' + #10 +
    'done');
end;

procedure TE2ELeakCheckTests.TestDebug_IntfCallOperands_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program IntfOps;
    type
      IFoo = interface
        function Get: Int;
        function Me: IFoo;
      end;
      THold = class(TObject, IFoo)
        N: Int;
        function Get: Int;
        function Me: IFoo;
      end;
      TObj = class
        FV: IFoo;
        function GetP(I: Int): IFoo;
        property P[I: Int]: IFoo read GetP;
      end;
    var G: TObj; L: IFoo;
    function THold.Get: Int; begin Result := N end;
    function THold.Me: IFoo; begin Result := Self end;
    function TObj.GetP(I: Int): IFoo; begin Result := FV end;
    function MkObj: TObj; begin Result := G end;
    function MkI: IFoo; begin Result := L end;
    function MkF: IFoo; begin Result := G.FV end;
    procedure Run;
    var H: THold; K: IFoo;
    begin
      H := THold.Create();
      H.N := 7;
      G := TObj.Create();
      G.FV := H;
      L := H;
      WriteLn(MkI() <> nil, ' ', G.GetP(0) = L, ' ', Assigned(G.GetP(1)),
        ' ', L.Me() <> nil, ' ', MkF().Get());
      if G.P[0] = nil then WriteLn('nil');
      K := MkObj().GetP(0);
      Write(K.Get(), ' ');
      K := MkObj().FV;
      Write(K.Get(), ' ');
      K := MkObj().P[2];
      WriteLn(K.Get(), ' ', MkObj().GetP(0).Get(), ' ', MkObj().FV.Get());
      L := nil;
      G := nil
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''', 'True True True True 7' + #10 +
    '7 7 7 7 7' + #10 +
    'done');
end;

procedure TE2ELeakCheckTests.TestDebug_ExprCalleeAggregates_NoLeak;
const
  Src = '''
    program g;
    type
      TPt = record X, Y: Int; end;
      TBig = record A, B, C: Int64; S: string; end;
      IThing = interface
        function Name(): string;
      end;
      TThing = class(TObject, IThing)
        FN: string;
        constructor Create(const N: string);
        function Name(): string;
      end;
      TBFn = reference to function(A: Int): TBig;
      TPFn = reference to function(A: Int): TPt;
      TIFn = reference to function(): IThing;
      TKFn = reference to function(A: Int): Int;
      TCFn = reference to function(): TKFn;
    constructor TThing.Create(const N: string); begin FN := N; end;
    function TThing.Name(): string; begin Result := FN; end;
    function GetB(): TBFn; begin Result := function(A: Int): TBig begin Result.A := A; Result.S := 'B' + IntToStr(A); end; end;
    function GetP(): TPFn; begin Result := function(A: Int): TPt begin Result.X := A; Result.Y := A * 2; end; end;
    function GetI(): TIFn; begin Result := function(): IThing begin Result := TThing.Create('I'); end; end;
    function GetC(): TCFn; begin Result := function(): TKFn begin Result := function(A: Int): Int begin Result := A + 1000; end; end; end;
    procedure ShowB(const B: TBig); begin WriteLn('showB ', B.S); end;
    procedure ShowBv(B: TBig); begin WriteLn('showBv ', B.S); end;
    procedure ShowP(P: TPt); begin WriteLn('showP ', P.Y); end;
    procedure ShowI(const I: IThing); begin WriteLn('showI ', I.Name()); end;
    procedure ShowK(K: TKFn); begin WriteLn('showK ', K(1)); end;
    var B: TBig; P: TPt; I: IThing; K: TKFn;
    begin
      WriteLn('1 ', GetB()(5).S);
      B := GetB()(6); WriteLn('2 ', B.S);
      ShowB(GetB()(7));
      ShowBv(GetB()(8));
      GetB()(9);
      WriteLn('3 ', GetP()(5).Y);
      P := GetP()(6); WriteLn('4 ', P.X);
      ShowP(GetP()(7));
      GetP()(9);
      WriteLn('5 ', GetI()().Name());
      I := GetI()(); WriteLn('6 ', I.Name());
      ShowI(GetI()());
      GetI()();
      WriteLn('7 ', GetC()()(5));
      K := GetC()(); WriteLn('8 ', K(6));
      ShowK(GetC()());
      GetC()();
      if GetI()() <> nil then WriteLn('9 nonnil');
      if GetP()(3).X = 3 then WriteLn('10 eq');
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    '1 B5' + LineEnding +
    '2 B6' + LineEnding +
    'showB B7' + LineEnding +
    'showBv B8' + LineEnding +
    '3 10' + LineEnding +
    '4 6' + LineEnding +
    'showP 14' + LineEnding +
    '5 I' + LineEnding +
    '6 I' + LineEnding +
    'showI I' + LineEnding +
    '7 1005' + LineEnding +
    '8 1006' + LineEnding +
    'showK 1001' + LineEnding +
    '9 nonnil' + LineEnding +
    '10 eq' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_AggregateScalarContexts_NoLeak;
const
  Src = '''
    program h;
    type
      TPt = record X, Y: Int; end;
      TBig = record A, B, C: Int64; S: string; end;
      TKFn = reference to function(A: Int): Int;
      TMFn = function(A: Int): Int of object;
      IThing = interface
        function GetFn(): TKFn;
        function GetB(): TBig;
      end;
      TC = class(TObject, IThing)
        function GetFn(): TKFn;
        function GetM(): TMFn;
        function GetB(): TBig;
        function GetP(): TPt;
        function Dbl(A: Int): Int;
        procedure Run();
      end;
      TD = class(TC)
        function GetFn(): TKFn;
        function GetB(): TBig;
        procedure Run2();
      end;
    function MkFn(): TKFn; begin Result := function(A: Int): Int begin Result := A + 1; end; end;
    function MkP(A: Int): TPt; begin Result.X := A; Result.Y := A * 10; end;
    function MkC(): TC; begin Result := TC.Create(); end;
    function TC.GetFn(): TKFn; begin Result := function(A: Int): Int begin Result := A * 2; end; end;
    function TC.GetM(): TMFn; begin Result := @Self.Dbl; end;
    function TC.GetB(): TBig; begin Result.S := 'cb'; Result.A := 1; end;
    function TC.GetP(): TPt; begin Result.X := 4; Result.Y := 9; end;
    function TC.Dbl(A: Int): Int; begin Result := A * 4; end;
    procedure TC.Run();
    var Fv: TKFn;
    begin
      if Assigned(GetFn()) then WriteLn('r1 assigned');
      WriteLn('r2 ', GetP().Y);
      WriteLn('r3 ', GetM()(5));
      Fv := GetFn();
      WriteLn('r4 ', Fv(2));
      GetFn();
      GetM();
      GetB();
    end;
    function TD.GetFn(): TKFn; begin inherited GetFn(); end;
    function TD.GetB(): TBig; begin inherited GetB(); Result.B := 5; end;
    procedure TD.Run2();
    begin
      inherited GetFn();
      inherited GetB();
      WriteLn('d1 ', GetFn()(7), ' ', GetB().S, GetB().B);
    end;
    var C: TC; I: IThing; Fv: TKFn; Mv: TMFn; D: TD;
    begin
      C := TC.Create();
      C.Run();
      if Assigned(MkFn()) then WriteLn('1 assigned');
      if Assigned(C.GetFn()) then WriteLn('2 assigned');
      WriteLn('3 ', MkP(3).Y);
      WriteLn('4 ', C.GetP().X);
      WriteLn('5 ', C.GetM()(3));
      Mv := C.GetM(); WriteLn('6 ', Mv(1));
      I := C;
      WriteLn('7 ', I.GetFn()(4));
      Fv := I.GetFn(); WriteLn('8 ', Fv(5));
      I.GetFn();
      I.GetB();
      MkC().GetFn();
      MkC().GetB();
      MkC().GetM();
      if Assigned(I.GetFn()) then WriteLn('9 assigned');
      WriteLn('10 ', TMethod(C.GetM()).Code <> nil);
      D := TD.Create();
      D.Run2();
      WriteLn('11 ', I.GetB().S);
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    'r1 assigned' + LineEnding +
    'r2 9' + LineEnding +
    'r3 20' + LineEnding +
    'r4 4' + LineEnding +
    '1 assigned' + LineEnding +
    '2 assigned' + LineEnding +
    '3 30' + LineEnding +
    '4 4' + LineEnding +
    '5 12' + LineEnding +
    '6 4' + LineEnding +
    '7 8' + LineEnding +
    '8 10' + LineEnding +
    '9 assigned' + LineEnding +
    '10 True' + LineEnding +
    'd1 14 cb5' + LineEnding +
    '11 cb' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_InterfaceGettersStatics_NoLeak;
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
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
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
    'v st++ st' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_StaticAggregateMembers_NoLeak;
const
  Src = '''
    program k;
    type
      TBig = record A, B, C: Int64; S: string; end;
      TKFn = reference to function(A: Int): Int;
      IThing = interface
        function Name(): string;
      end;
      TC = class(TObject, IThing)
      public static var
        SB: TBig;
      public
        FN: string;
        function Name(): string;
        function GetT(): IThing; virtual;
        procedure Touch(); virtual;
        static function GetSB(): TBig;
        static function GetSF(): TKFn;
        static property PSB: TBig read GetSB;
        static property PSF: TKFn read GetSF;
      end;
      TD = class(TC)
        function GetT(): IThing; override;
        procedure Touch(); override;
      end;
    function TC.Name(): string; begin Result := FN; end;
    function TC.GetT(): IThing; var C: TC; begin C := TC.Create(); C.FN := 'base'; Result := C; end;
    procedure TC.Touch(); begin end;
    static function TC.GetSB(): TBig; begin Result.S := 'sb' + IntToStr(1); Result.B := 9; end;
    static function TC.GetSF(): TKFn; begin Result := function(A: Int): Int begin Result := A * 7; end; end;
    function TD.GetT(): IThing; begin inherited GetT(); end;
    procedure TD.Touch(); begin inherited GetT(); end;
    procedure Show(const B: TBig); begin WriteLn('show ', B.S, ' ', B.B); end;
    var D: TD; I: IThing; B: TBig; F: TKFn;
    begin
      D := TD.Create();
      I := D.GetT();
      WriteLn('1 ', I.Name());
      WriteLn('2 ', D.GetT().Name());
      D.Touch();
      WriteLn('3 ', TC.PSB.S, ' ', TC.PSB.B);
      B := TC.PSB;
      WriteLn('4 ', B.S);
      Show(TC.PSB);
      F := TC.PSF;
      WriteLn('5 ', F(2), ' ', TC.GetSF()(3));
      TC.SB.S := 'svar';
      WriteLn('6 ', TC.SB.S);
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    '1 base' + LineEnding +
    '2 base' + LineEnding +
    '3 sb1 9' + LineEnding +
    '4 sb1' + LineEnding +
    'show sb1 9' + LineEnding +
    '5 14 21' + LineEnding +
    '6 svar' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_DiscardedResultsEveryKind_NoLeak;
const
  Src = '''
    program j;
    type
      TBig = record A, B, C: Int64; S: string; end;
      TPt = record X, Y: Int; end;
      TKFn = reference to function(A: Int): Int;
      TArr = array of Int;
      IThing = interface
        function Name(): string;
      end;
      TC = class(TObject, IThing)
        Inner: TC;
        function Name(): string;
        function GetS(): string;
        function GetC(): TC;
        function GetA(): TArr;
        function GetI(): IThing;
        function GetFn(): TKFn;
        function GetB(): TBig;
        function GetP(): TPt;
        static function SGetS(): string;
        static function SGetI(): IThing;
        static function SGetFn(): TKFn;
        static function SGetB(): TBig;
        procedure Run();
      end;
    function TC.Name(): string; begin Result := 'n'; end;
    function TC.GetS(): string; begin Result := 'abc' + IntToStr(1); end;
    function TC.GetC(): TC; begin Result := TC.Create(); end;
    function TC.GetA(): TArr; begin SetLength(Result, 3); end;
    function TC.GetI(): IThing; begin Result := TC.Create(); end;
    function TC.GetFn(): TKFn; begin Result := function(A: Int): Int begin Result := A; end; end;
    function TC.GetB(): TBig; begin Result.S := 'x' + IntToStr(2); end;
    function TC.GetP(): TPt; begin Result.X := 1; end;
    static function TC.SGetS(): string; begin Result := 'q' + IntToStr(3); end;
    static function TC.SGetI(): IThing; begin Result := TC.Create(); end;
    static function TC.SGetFn(): TKFn; begin Result := function(A: Int): Int begin Result := A; end; end;
    static function TC.SGetB(): TBig; begin Result.S := 'y' + IntToStr(4); end;
    procedure TC.Run();
    begin
      GetS(); GetC(); GetA(); GetI(); GetFn(); GetB(); GetP();
      Inner.GetS(); Inner.GetC(); Inner.GetA(); Inner.GetI(); Inner.GetFn(); Inner.GetB(); Inner.GetP();
    end;
    function MkC(): TC; begin Result := TC.Create(); end;
    function MkFn(): TKFn; begin Result := function(A: Int): Int begin Result := A; end; end;
    function MkI(): IThing; begin Result := TC.Create(); end;
    function MkB(): TBig; begin Result.S := 'z' + IntToStr(5); end;
    function MkS(): string; begin Result := 'z' + IntToStr(6); end;
    type TSA = array[0..1] of string;
    function MkSA(): TSA; begin Result[0] := 'w' + IntToStr(7); end;
    var C: TC;
    begin
      C := TC.Create();
      C.Inner := TC.Create();
      C.Run();
      C.GetS(); C.GetC(); C.GetA(); C.GetI(); C.GetFn(); C.GetB(); C.GetP();
      MkC().GetS(); MkC().GetC(); MkC().GetA(); MkC().GetI(); MkC().GetFn(); MkC().GetB(); MkC().GetP();
      C.Inner.GetS(); C.Inner.GetC(); C.Inner.GetA(); C.Inner.GetI(); C.Inner.GetFn(); C.Inner.GetB(); C.Inner.GetP();
      TC.SGetS(); TC.SGetI(); TC.SGetFn(); TC.SGetB();
      MkFn(); MkI(); MkB(); MkS(); MkSA();
      WriteLn('done');
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    'done' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RecordCallAddressBases_NoLeak;
const
  Src = '''
    program P;
    type
      TArr = array[0..3] of Int;
      TRec = record
        A: TArr; S: string; D: array of Int;
        function Clone: TRec;
      end;
      TRecFn = reference to function(N: Int): TRec;
      IMk = interface
        function Mk(N: Int): TRec;
      end;
      TBase = class(IMk)
      public
        function Mk(N: Int): TRec; virtual;
      end;
      TObj = class(TBase)
      private
        FR: TRec;
        function GetR: TRec;
        function GetRI(I: Int): TRec;
        static function GetSR: TRec;
      public
        function Mk(N: Int): TRec; override;
        procedure Run;
        static function SMk(N: Int): TRec;
        property R: TRec read GetR;
        property RI[I: Int]: TRec read GetRI;
        static property SR: TRec read GetSR;
      end;
    function F(N: Int): TRec;
    var I: Int;
    begin
      for I := 0 to 3 do Result.A[I] := N + I;
      Result.S := 's' + IntToStr(N);
      SetLength(Result.D, 3); Result.D[1] := N * 10;
    end;
    function TRec.Clone: TRec; begin Result := Self; Result.A[0] := Result.A[0] + 1000; end;
    function TBase.Mk(N: Int): TRec; begin Result := F(N); end;
    function TObj.Mk(N: Int): TRec; begin Result := F(N + 1); end;
    function TObj.GetR: TRec; begin Result := F(40); end;
    function TObj.GetRI(I: Int): TRec; begin Result := F(I); end;
    static function TObj.GetSR: TRec; begin Result := F(50); end;
    static function TObj.SMk(N: Int): TRec; begin Result := F(N); end;
    function MkFn: TRecFn; begin Result := function(N: Int): TRec begin Result := F(N * 2); end; end;
    procedure ShowOpen(const A: array of Int); var X: Int; begin for X in A do Write(X, ' '); WriteLn(); end;
    procedure TObj.Run; begin WriteLn(Mk(4).A[1], ' ', Mk(4).D[1], ' ', inherited Mk(4).A[2], ' ', Self.Mk(4).A[3]); end;
    var O: TObj; I: IMk; Fn: TRecFn; R: TRec; Pi: ^Int; X: Int;
    begin
      O := TObj.Create(); I := O; Fn := MkFn();
      WriteLn(F(1).A[1], ' ', F(1).S[1], ' ', F(1).D[1]);
      WriteLn(O.Mk(1).A[1], ' ', O.Mk(1).S[1], ' ', O.Mk(1).D[1]);
      WriteLn(TObj.SMk(2).A[1], ' ', TObj.SMk(2).D[1]);
      WriteLn(I.Mk(3).A[1], ' ', I.Mk(3).S[1], ' ', I.Mk(3).D[1]);
      O.Run();
      WriteLn(Fn(5).A[1], ' ', MkFn()(5).A[2], ' ', Fn(5).D[1]);
      WriteLn(O.R.A[1], ' ', O.R.D[1], ' ', O.RI[7].A[2], ' ', TObj.SR.A[3]);
      R := F(8); WriteLn(R.Clone().A[0], ' ', F(8).Clone().A[1], ' ', R.Clone().D[1]);
      O.Free();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    '2 49 10' + LineEnding +
    '3 50 20' + LineEnding +
    '3 20' + LineEnding +
    '5 52 40' + LineEnding +
    '6 50 6 8' + LineEnding +
    '11 12 100' + LineEnding +
    '41 400 9 53' + LineEnding +
    '1008 9 80' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ForInThroughCall_NoLeak;
const
  Src = '''
    program P;
    type
      TArr = array[0..3] of Int;
      TRec = record A: TArr; D: array of Int; end;
      TObj = class
      public
        Arr: TArr;
        D: array of string;
        function GetR: TRec;
        property R: TRec read GetR;
      end;
    var Calls: Int; Pool: array of TRec; Keep: TObj;
    function F(N: Int): TRec;
    begin
      Calls := Calls + 1;
      Result.A[1] := N; SetLength(Result.D, 2); Result.D[1] := N * 10;
    end;
    function TObj.GetR: TRec; begin Result := F(7); end;
    function MkArr: TArr; begin Calls := Calls + 1; Result[3] := 33; end;
    function G: Int; begin Calls := Calls + 1; Result := 1; end;
    function MkObj: TObj;
    begin
      Calls := Calls + 1;
      Result := TObj.Create(); Result.Arr[2] := 22;
      SetLength(Result.D, 2); Result.D[0] := 'x' + IntToStr(Calls); Result.D[1] := 'y';
    end;
    function GetKeep: TObj; begin Calls := Calls + 1; Result := Keep; end;
    procedure Report(const AWhat: string; ASum: Int);
    begin
      WriteLn(AWhat, ' sum=', ASum, ' calls=', Calls);
      Calls := 0;
    end;
    var O: TObj; X, Sum: Int; S, Acc: string;
    begin
      O := TObj.Create();
      SetLength(Pool, 2); Pool[1].A[0] := 5;
      Sum := 0; for X in F(3).A do Sum := Sum + X; Report('F(3).A', Sum);
      Sum := 0; for X in F(3).D do Sum := Sum + X; Report('F(3).D', Sum);
      Sum := 0; for X in O.R.A do Sum := Sum + X; Report('O.R.A', Sum);
      Sum := 0; for X in MkArr() do Sum := Sum + X; Report('MkArr()', Sum);
      Sum := 0; for X in Pool[G()].A do Sum := Sum + X; Report('Pool[G()].A', Sum);
      Keep := TObj.Create(); SetLength(Keep.D, 3); Keep.D[0] := 'a'; Keep.D[1] := 'b'; Keep.D[2] := 'c';
      Acc := '';
      for S in GetKeep().D do
      begin
        SetLength(Keep.D, 0);
        Acc := Acc + S;
      end;
      WriteLn(Acc, ' ', Length(Keep.D)); Report('GetKeep().D', 0);
      O.Free(); Keep.Free();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    'F(3).A sum=3 calls=1' + LineEnding +
    'F(3).D sum=30 calls=1' + LineEnding +
    'O.R.A sum=7 calls=1' + LineEnding +
    'MkArr() sum=33 calls=1' + LineEnding +
    'Pool[G()].A sum=5 calls=1' + LineEnding +
    'abc 0' + LineEnding +
    'GetKeep().D sum=0 calls=1' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_OwnedTransientBase_EveryFieldKind_NoLeak;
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
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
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
    's2a1p5s2bp5s2a1p5hi1' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_CapturedManagedVars_NoLeak;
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
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    '2 10 hi a x1' + LineEnding +
    '3 5107 hi b x1y' + LineEnding +
    '4 True' + LineEnding +
    '32 7 p1q q 7' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_StaticArrayGetterOpenArrayArg_NoLeak;
const
  Src = '''
    program OA2;
    type
      TSArr = array[0..1] of string;
      TObj = class
      private
        function GetS: TSArr;
      public
        property SG: TSArr read GetS;
      end;
    function TObj.GetS: TSArr; begin Result[0] := 'a' + IntToStr(1); Result[1] := 'b' + IntToStr(2); end;
    procedure ShowOpen(const A: array of string); var X: string; begin for X in A do Write(X, ' '); WriteLn(); end;
    var O: TObj;
    begin
      O := TObj.Create();
      ShowOpen(O.SG); ShowOpen(O.GetS());
      O.Free();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    'a1 b2 ' + LineEnding +
    'a1 b2 ' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_CtorResultReceiver_AggregateResults_NoLeak;
const
  Src = '''
    program CtorRecv;
    type
      IThing = interface function Name: string; end;
      TThing = class(IThing) function Name: string; end;
      TFn = reference to function(A: Int): Int;
      TBig = record A, B, C: Int64; S: string; end;
      TT = class
        function GetI: IThing;
        function GetFn: TFn;
        function GetB: TBig;
        function GetN: Int;
      end;
    function TThing.Name: string; begin Result := 'thing'; end;
    function TT.GetI: IThing; begin Result := TThing.Create(); end;
    function TT.GetFn: TFn; begin Result := function(A: Int): Int begin Result := A * 3; end; end;
    function TT.GetB: TBig; begin Result.S := 'big' + IntToStr(1); Result.C := 7; end;
    function TT.GetN: Int; begin Result := 3; end;
    var I: IThing; F: TFn; B: TBig;
    begin
      WriteLn(TT.Create().GetI().Name());
      I := TT.Create().GetI(); WriteLn(I.Name());
      WriteLn(TT.Create().GetFn()(4));
      F := TT.Create().GetFn(); WriteLn(F(5));
      WriteLn(TT.Create().GetB().S, ' ', TT.Create().GetB().C);
      B := TT.Create().GetB(); WriteLn(B.S);
      TT.Create().GetB();
      TT.Create().GetI();
      WriteLn(TT.Create().GetN());
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebug(Src, Output, ExitCode, True));
  AssertEquals('exit 0', 0, ExitCode);
  AssertEquals('stdout',
    'thing' + LineEnding +
    'thing' + LineEnding +
    '12' + LineEnding +
    '15' + LineEnding +
    'big1 7' + LineEnding +
    'big1' + LineEnding +
    '3' + LineEnding, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_CaseOnOwnedString_NoLeak;
begin
  AssertLeakFreeOnAll(
    '''
    program P;
    uses SysUtils;
    function Pick(N: Int): string;
    begin
      Result := 'v' + IntToStr(N)
    end;
    function Leave(N: Int): Int;
    begin
      Result := 0;
      case Pick(N) of
        'v1': Exit(10);
        'v2': raise Exception.Create('two');
      else
        Result := 1;
      end;
    end;
    procedure Run;
    var
      I, T: Int;
    begin
      T := 0;
      for I := 0 to 4 do
      begin
        case Pick(I) of
          'v0': T := T + 1;
          'v1', 'v3': Continue;
        end;
        case Pick(I) + 'x' of
          'v4x': T := T + 100;
        end;
      end;
      for I := 0 to 2 do
        try
          T := T + Leave(I);
        except
          on E: Exception do
            T := T + 1000;
        end;
      WriteLn('total ', T);
    end;
    begin
      Run();
    end.
    ''', 'total 1112');
end;

procedure TE2ELeakCheckTests.TestDebug_WeakReadsEveryConstruct_NoLeak;
const
  Src = '''
    program m1;
    type
      IThing = interface
        function Val: Int;
      end;
      TNode = class(TObject, IThing)
        N: Int;
        Name: string;
        [Weak] Next: TNode;
        [Weak] FPeer: TNode;
        [Weak] WI: IThing;
        constructor Create(AN: Int);
        destructor Destroy; override;
        function Val: Int;
        function Twice(): Int;
        function GetPeerN: Int;
        procedure SelfReads;
        property Peer: TNode read FPeer;
        property PeerN: Int read GetPeerN;
      end;
    var
      GW: TNode;
      [Weak] GWeak: TNode;
    constructor TNode.Create(AN: Int);
    begin
      N := AN;
      Name := 'n' + IntToStr(AN);
    end;
    destructor TNode.Destroy;
    begin
      WriteLn('destroy ', N);
      inherited Destroy();
    end;
    function TNode.Val: Int; begin Result := N * 100 end;
    function TNode.Twice(): Int; begin Result := N * 2 end;
    function TNode.GetPeerN: Int;
    begin
      if FPeer = nil then Result := -1 else Result := FPeer.N;
    end;
    procedure TNode.SelfReads;
    var S: TNode;
    begin
      { implicit-Self weak field reads }
      WriteLn('self peer ', FPeer.N, ' ', FPeer.Twice(), ' ', Assigned(FPeer), ' ', FPeer <> nil);
      S := FPeer;
      WriteLn('self s ', S.N);
      FPeer.N := FPeer.N + 1;
      WriteLn('self peer2 ', Peer.N, ' ', PeerN, ' ', Self.FPeer.Name);
      if WI <> nil then WriteLn('self wi ', WI.Val());
    end;
    procedure Show(A: TNode); begin if A = nil then WriteLn('show nil') else WriteLn('show ', A.N) end;
    procedure ShowC(const A: TNode); begin WriteLn('showc ', A.N) end;
    procedure ShowI(A: IThing); begin WriteLn('showi ', A.Val()) end;
    function Ret(H: TNode): TNode; begin Result := H.Next end;
    function RetW(): TNode;
    var [Weak] W: TNode;
    begin
      W := GW;
      Result := W;
    end;
    procedure Run;
    var
      A, B, C, S: TNode;
      [Weak] W, W2: TNode;
      [Weak] WIt: IThing;
      It: IThing;
      P: Pointer;
      F: reference to function: Int;
      procedure Nested;
      begin
        WriteLn('nested ', W.N, ' ', W.Twice());
      end;
    begin
      A := TNode.Create(1);
      B := TNode.Create(2);
      C := TNode.Create(3);
      A.Next := B;
      B.Next := C;
      A.FPeer := C;
      W := B;
      { local weak }
      WriteLn('w ', W.N, ' ', W.Name, ' ', W.Twice(), ' ', W.Next.N);
      S := W;
      W2 := W;
      WriteLn('w2 ', W2.N, ' s ', S.N);
      Show(W); ShowC(W); Show(A.Next); ShowC(A.Next.Next);
      WriteLn('cmp ', W = nil, ' ', W <> nil, ' ', Assigned(W), ' ', W = B, ' ', W = S);
      WriteLn('is ', W is TNode, ' ', (W as TNode).N, ' ', TNode(W).N);
      P := Pointer(W);
      WriteLn('ptr ', P = Pointer(B));
      W.N := 22;
      Inc(W.N);
      W.Next.N := 33;
      WriteLn('wr ', B.N, ' ', C.N);
      WriteLn('chain ', A.Next.Next.N, ' ', Ret(A).N, ' ', A.Next.Next.Twice());
      if W.Next <> nil then WriteLn('if ok');
      while (W <> nil) and (W.N < 25) do W.N := W.N + 1;
      WriteLn('loop ', B.N);
      case W.N of
        25: WriteLn('case 25');
      else WriteLn('case other');
      end;
      WriteLn('cls ', W.ClassName, ' ', W.ToString());
      F := function: Int begin Result := W.N + 1000 end;
      WriteLn('closure ', F());
      Nested();
      { interfaces }
      A.WI := C;
      WIt := C;
      WriteLn('wi ', WIt.Val(), ' ', A.WI.Val(), ' ', Assigned(WIt), ' ', WIt <> nil);
      It := WIt;
      ShowI(WIt); ShowI(A.WI);
      WriteLn('it ', It.Val());
      It := nil;
      { property reads through weak field }
      A.SelfReads();
      WriteLn('peer ', A.Peer.N, ' ', A.PeerN);
      { global weak }
      GW := TNode.Create(9);
      GWeak := GW;
      WriteLn('g ', GWeak.N, ' ', GWeak.Twice(), ' ', RetW().N);
      S := nil;
      { death: B goes away; reads see nil }
      B := nil;
      WriteLn('after B ', W = nil, ' ', A.Next = nil, ' ', Assigned(W2));
      Show(W); Show(A.Next);
      C := nil;
      WriteLn('after C ', WIt = nil, ' ', A.WI = nil, ' ', A.FPeer = nil);
    end;
    begin
      Run();
      GW := nil;
      WriteLn('g after ', GWeak = nil);
      WriteLn('done');
    end.
    ''';
begin
  AssertLeakFreeOnAll(Src,
    'w 2 n2 4 3'#10 +
    'w2 2 s 2'#10 +
    'show 2'#10 +
    'showc 2'#10 +
    'show 2'#10 +
    'showc 3'#10 +
    'cmp False True True True True'#10 +
    'is True 2 2'#10 +
    'ptr True'#10 +
    'wr 23 33'#10 +
    'chain 33 23 66'#10 +
    'if ok'#10 +
    'loop 25'#10 +
    'case 25'#10 +
    'cls TNode TNode'#10 +
    'closure 1025'#10 +
    'nested 25 50'#10 +
    'wi 3300 3300 True True'#10 +
    'showi 3300'#10 +
    'showi 3300'#10 +
    'it 3300'#10 +
    'self peer 33 66 True True'#10 +
    'self s 33'#10 +
    'self peer2 34 34 n3'#10 +
    'self wi 3400'#10 +
    'peer 34 34'#10 +
    'g 9 18 9'#10 +
    'destroy 25'#10 +
    'after B True True False'#10 +
    'show nil'#10 +
    'show nil'#10 +
    'destroy 34'#10 +
    'after C True True True'#10 +
    'destroy 1'#10 +
    'destroy 9'#10 +
    'g after True'#10 +
    'done');
end;

procedure TE2ELeakCheckTests.TestDebug_RaiseOperandReads_NoLeak;
const
  Src = '''
    program raiseops;
    uses SysUtils;
    type
      TFactory = class
        Exc: Exception;
        destructor Destroy; override;
      end;
      TNode = class
        Name: string;
        [Weak] FOwner: TNode;
        destructor Destroy; override;
        procedure RaiseOwner();
      end;
    destructor TFactory.Destroy;
    begin
      WriteLn('factory gone');
      inherited Destroy();
    end;
    destructor TNode.Destroy;
    begin
      WriteLn('destroy ', Name);
      inherited Destroy();
    end;
    procedure TNode.RaiseOwner();
    begin
      raise Exception.Create(FOwner.Name);
    end;
    function MkNode(): TNode;
    begin
      Result := TNode.Create();
      Result.Name := 'mk';
    end;
    function MakeFactory(): TFactory;
    begin
      Result := TFactory.Create();
      Result.Exc := Exception.Create('owned');
    end;
    procedure Run();
    var
      H, C: TNode;
      [Weak] W: TNode;
    begin
      H := TNode.Create();
      H.Name := 'h';
      W := H;
      try
        raise Exception.Create(W.Name);
      except
        on E: Exception do WriteLn('weak var ', E.Message);
      end;
      C := TNode.Create();
      C.Name := 'c';
      C.FOwner := H;
      try
        C.RaiseOwner();
      except
        on E: Exception do WriteLn('weak self field ', E.Message);
      end;
      try
        raise Exception.Create(C.FOwner.Name);
      except
        on E: Exception do WriteLn('weak field ', E.Message);
      end;
      try
        raise Exception.Create(MkNode().Name);
      except
        on E: Exception do WriteLn('transient ', E.Message);
      end;
      try
        raise MakeFactory().Exc;
      except
        on E: Exception do WriteLn('factory ', E.Message, ' ', E.ClassName);
      end;
      C := nil;
      H := nil;
      WriteLn('after ', W = nil);
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''';
begin
  AssertLeakFreeOnAll(Src,
    'weak var h'#10 +
    'weak self field h'#10 +
    'weak field h'#10 +
    'destroy mk'#10 +
    'transient mk'#10 +
    'factory gone'#10 +
    'factory owned Exception'#10 +
    'destroy c'#10 +
    'destroy h'#10 +
    'after True'#10 +
    'done');
end;

procedure TE2ELeakCheckTests.TestDebug_WeakMethodPointerReceivers_NoLeak;
const
  Src = '''
    program wmp;
    type
      TMeth = procedure of object;
      TNode = class
        N: Int;
        [Weak] Peer: TNode;
        destructor Destroy; override;
        procedure Run(); virtual;
        procedure BindPeer();
      end;
      TSub = class(TNode)
        procedure Run(); override;
      end;
    var
      [Weak] GW: TNode;
    destructor TNode.Destroy;
    begin
      WriteLn('destroy ', N);
      inherited Destroy();
    end;
    procedure TNode.Run();
    begin
      WriteLn('node ', N);
    end;
    procedure TSub.Run();
    begin
      WriteLn('sub ', N);
    end;
    procedure TNode.BindPeer();
    var
      M: TMeth;
    begin
      M := @Peer.Run;
      M();
    end;
    procedure Run();
    var
      A, B: TNode;
      [Weak] W: TNode;
      M: TMeth;
    begin
      A := TNode.Create();
      A.N := 1;
      B := TSub.Create();
      B.N := 2;
      A.Peer := B;
      W := B;
      M := @W.Run;
      M();
      GW := A;
      M := @GW.Run;
      M();
      A.BindPeer();
      M := @A.Peer.Run;
      M();
      M := nil;
      B := nil;
      WriteLn('after ', W = nil, ' ', A.Peer = nil);
    end;
    begin
      Run();
      WriteLn('done ', GW = nil);
    end.
    ''';
begin
  AssertLeakFreeOnAll(Src,
    'sub 2'#10 +
    'node 1'#10 +
    'sub 2'#10 +
    'sub 2'#10 +
    'destroy 2'#10 +
    'after True True'#10 +
    'destroy 1'#10 +
    'done True');
end;

procedure TE2ELeakCheckTests.TestDebug_WeakReadsInLoops_NoLeak;
const
  Src = '''
    program loops;
    type
      TNode = class
        N: Int;
        Arr: array of Int;
        [Weak] Next: TNode;
        constructor Create(AN: Int);
        destructor Destroy; override;
      end;
    constructor TNode.Create(AN: Int);
    begin
      N := AN;
      SetLength(Arr, 3);
      Arr[0] := 1; Arr[1] := 2; Arr[2] := 3;
    end;
    destructor TNode.Destroy;
    begin
      WriteLn('destroy ', N);
      inherited Destroy();
    end;
    procedure Run;
    var
      A, B: TNode;
      [Weak] W: TNode;
      I, T: Int;
    begin
      A := TNode.Create(1);
      B := TNode.Create(2);
      A.Next := B;
      W := B;
      while (W <> nil) and (W.N < 10) do W.N := W.N + 1;
      WriteLn('while ', B.N);
      repeat W.N := W.N + 1 until W.N >= 20;
      WriteLn('repeat ', B.N);
      T := 0;
      for I := W.N to W.N + 3 do Inc(T);
      for I := A.Next.N downto A.Next.N - 2 do Inc(T);
      WriteLn('for ', T);
      T := 0;
      for I in W.Arr do Inc(T, I);
      for I in A.Next.Arr do Inc(T, I);
      WriteLn('forin ', T);
      for I := 1 to 3 do
        case W.N of
          20: WriteLn('case 20');
        else WriteLn('case else');
        end;
      I := 0;
      while A.Next.N > 15 do begin A.Next.N := A.Next.N - 1; Inc(I) end;
      WriteLn('while2 ', I);
      while W.Next = nil do W.Next := A;
      WriteLn('while3 ', W.Next.N);
      W.Next := nil;
      B := nil;
      WriteLn('after ', W = nil, ' ', A.Next = nil);
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''';
begin
  AssertLeakFreeOnAll(Src,
    'while 10'#10 +
    'repeat 20'#10 +
    'for 7'#10 +
    'forin 12'#10 +
    'case 20'#10 +
    'case 20'#10 +
    'case 20'#10 +
    'while2 5'#10 +
    'while3 1'#10 +
    'destroy 15'#10 +
    'after True True'#10 +
    'destroy 1'#10 +
    'done');
end;

{ The --debug tracker with more live objects than its first table holds
  (BUG-20261222-leak-tracker-fixed-table): the table had 4096 buckets
  and never grew, so a leak made while it was full went unreported, and
  every insert and miss probed the whole table. }
procedure TE2ELeakCheckTests.TestDebug_LeakAfterManyLiveObjects_Reported;
const
  Src = '''
    program manylive;
    type
      TBox = class
        V: Int;
      end;
      TLost = class
        Me: TLost;
      end;
    var
      Boxes: array of TBox;
      I: Int;
      L: TLost;
    begin
      SetLength(Boxes, 10000);
      for I := 0 to 9999 do
        Boxes[I] := TBox.Create();
      L := TLost.Create();
      L.Me := L;
      L := nil;
      Boxes := nil;
      for I := 0 to 20000 do
        TBox.Create().V := I;
      WriteLn('done');
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertTrue('one leak, got: ' + Output, Pos('  1 leak(s)', Output) >= 0);
  AssertTrue('TLost named, got: ' + Output, Pos('TLost', Output) >= 0);
end;

procedure TE2ELeakCheckTests.TestDebug_InheritedCallResult_NoLeak;
const
  Src = '''
    program InhLeak;
    uses SysUtils;
    type
      TNode = class
        N: Int;
        function Twice(): Int;
      end;
      INamed = interface
        function Name(): string;
      end;
      TNamed = class(TObject, INamed)
        function Name(): string;
      end;
      TBase = class
        function Make(A: Int): TNode; virtual;
        function Text(A: Int): string; virtual;
        function Nums(A: Int): array of Int; virtual;
        function Intf(): INamed; virtual;
      end;
      TSub = class(TBase)
        FNode: TNode;
        function Make(A: Int): TNode; override;
        function Text(A: Int): string; override;
        function Nums(A: Int): array of Int; override;
        function Intf(): INamed; override;
        procedure Uses_();
      end;
    function TNode.Twice(): Int; begin Result := N * 2 end;
    function TNamed.Name(): string; begin Result := 'named' + IntToStr(1) end;
    function TBase.Make(A: Int): TNode;
    begin Result := TNode.Create(); Result.N := A end;
    function TBase.Text(A: Int): string; begin Result := IntToStr(A) + 'x' end;
    function TBase.Nums(A: Int): array of Int;
    begin SetLength(Result, 2); Result[1] := A end;
    function TBase.Intf(): INamed; begin Result := TNamed.Create() end;
    function TSub.Make(A: Int): TNode; begin Result := inherited Make(A) end;
    function TSub.Text(A: Int): string; begin Result := inherited Text(A) end;
    function TSub.Nums(A: Int): array of Int; begin Result := inherited Nums(A) end;
    function TSub.Intf(): INamed; begin Result := inherited Intf() end;
    procedure Show(const S: string); begin WriteLn(S) end;
    procedure ShowNode(A: TNode); begin WriteLn(A.N) end;
    procedure TSub.Uses_();
    var
      L: TNode;
      S: string;
    begin
      L := inherited Make(1);
      FNode := inherited Make(2);
      FNode := inherited Make(3);
      ShowNode(inherited Make(4));
      WriteLn((inherited Make(5)).N, ' ', (inherited Make(6)).Twice());
      WriteLn(inherited Make(7) = nil);
      inherited Make(8);
      inherited Text(9);
      Show(inherited Text(10));
      S := 'a' + inherited Text(11) + inherited Text(12);
      WriteLn(S, Length(inherited Text(13)), inherited Text(14) = '14x');
      WriteLn(L.N, FNode.N, (inherited Nums(15))[1]);
      case inherited Text(16) of
        '16x': WriteLn('case');
      end;
    end;
    var
      T: TSub;
      K: Int;
    begin
      T := TSub.Create();
      for K := 1 to 2 do
        WriteLn(T.Make(K).N, T.Text(K), T.Nums(K)[1], T.Intf().Name());
      T.Uses_();
      T := nil;
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '11x1named1' + LE + '22x2named1' + LE + '4' + LE +
    '5 12' + LE + 'False' + LE + '10x' + LE + 'a11x12x3True' + LE +
    '1315' + LE + 'case' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ExitFromForIn_NoLeak;
const
  Src = '''
    program ForInExit;
    uses SysUtils, Generics.Collections;
    type
      TItem = class
        V: Int;
        destructor Destroy; override;
      end;
      TMaker = class
        FList: TList<TItem>;
        FFixed: array[0..2] of TItem;
        constructor Create;
        destructor Destroy; override;
        function Oids(): TList<Int>;
      end;
      THold = class
        FM: TMaker;
        function Find(A: Int): string;
        procedure Leave(A: Int);
      end;
    destructor TItem.Destroy; begin inherited Destroy() end;
    constructor TMaker.Create;
    var K: Int;
    begin
      FList := TList<TItem>.Create();
      for K := 0 to 2 do
      begin
        FFixed[K] := TItem.Create();
        FFixed[K].V := K;
        FList.Add(FFixed[K]);
      end;
    end;
    destructor TMaker.Destroy; begin WriteLn('gone'); inherited Destroy() end;
    function TMaker.Oids(): TList<Int>;
    begin
      Result := TList<Int>.Create();
      Result.Add(1); Result.Add(2); Result.Add(3);
    end;
    function Mk(): TMaker; begin Result := TMaker.Create() end;
    function THold.Find(A: Int): string;
    var O: Int;
    begin
      for O in FM.Oids() do
        if O = A then Exit('found' + IntToStr(O));
      Result := 'none';
    end;
    procedure THold.Leave(A: Int);
    var O, P: Int; X: TItem;
    begin
      for O in FM.Oids() do
        for X in Mk().FList do
          for P in FM.Oids() do
            try
              if O + X.V + P = A then Exit;
            finally
              if O + X.V + P = A then WriteLn('finally ', X.V);
            end;
    end;
    function Fixed(A: Int): Int;
    var X: TItem;
    begin
      for X in Mk().FFixed do
        if X.V = A then Exit(X.V * 10);
      Result := -1;
    end;
    function Field(A: Int): Int;
    var X: TItem;
    begin
      for X in Mk().FList do
        if X.V = A then Exit(X.V * 10);
      Result := -1;
    end;
    procedure Go();
    var H: THold; K: Int;
    begin
      H := THold.Create();
      H.FM := Mk();
      WriteLn(H.Find(2), H.Find(9));
      H.Leave(3);
      H.Leave(99);
      for K := 1 to 2 do
        WriteLn(Fixed(K), ' ', Field(K));
      WriteLn(Fixed(7), ' ', Field(7));
      WriteLn('end');
    end;
    begin
      Go();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  { WriteLn writes each argument as it is evaluated }
  AssertEquals('stdout', 'found2none' + LE + 'finally 0' + LE + 'gone' + LE +
    'gone' + LE + 'gone' + LE + 'gone' + LE +
    'gone' + LE + '10 gone' + LE + '10' + LE +
    'gone' + LE + '20 gone' + LE + '20' + LE +
    'gone' + LE + '-1 gone' + LE + '-1' + LE + 'end' + LE + 'gone' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_CaseSelectorOffTransient;
const
  Src = '''
    program CaseTemp;
    uses SysUtils;
    type
      TE = class
        S: Int64;
        T: string;
        constructor Create(A: Int64);
        destructor Destroy; override;
        function M(): Int64;
        function Name(): string;
      end;
    var Gone: Int;
    constructor TE.Create(A: Int64); begin S := A; T := 'n' + IntToStr(A) end;
    destructor TE.Destroy;
    begin
      Gone := Gone + Length(Format('%d %s', [S, T])) * 0 + 1;
      inherited Destroy();
    end;
    function TE.M(): Int64; begin Result := S end;
    function TE.Name(): string; begin Result := T + '!' end;
    function F(A: Int64): Int64; begin Result := A end;
    procedure Go();
    begin
      case TE.Create(-1).M() of -1: WriteLn('1 ok') else WriteLn('1 wrong') end;
      case F(TE.Create(-1).M()) of -5..-1: WriteLn('2 ok') else WriteLn('2 wrong') end;
      case TE.Create(7).S of 1, 7: WriteLn('3 ok') else WriteLn('3 wrong') end;
      case TE.Create(8).Name() of 'n8!': WriteLn('4 ok') else WriteLn('4 wrong') end;
      case TE.Create(9).T of 'n9': WriteLn('5 ok') else WriteLn('5 wrong') end;
      WriteLn(Gone);
    end;
    begin
      Go();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '1 ok' + LE + '2 ok' + LE + '3 ok' + LE + '4 ok' + LE +
    '5 ok' + LE + '5' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_VarPathBaseBeforeRaisingArgument_NoLeak;
begin
  { an owned call result read early as the base of a var argument's path
    is released when a later argument raises }
  AssertLeakFreeOnAll(
    '''
    program VarPathRaise;
    uses SysUtils;
    type
      THolder = class
        FV: Int64;
        Arr: array of Int64;
        destructor Destroy(); override;
      end;
    destructor THolder.Destroy(); begin WriteLn('destroy ', FV); inherited Destroy(); end;
    function MkH(AV: Int64): THolder; begin Result := THolder.Create(); Result.FV := AV; SetLength(Result.Arr, 2); end;
    function MkA(): array of Int64; begin SetLength(Result, 3); end;
    function Boom(): string; begin raise EConvertError.Create('boom'); end;
    function Fine(): string; begin Result := 'x'; end;
    procedure P(var X: Int64; S: string); begin X := 42; end;
    begin
      try
        P(MkH(1).FV, Boom());
      except
        on E: EConvertError do WriteLn('caught 1');
      end;
      try
        P(MkH(2).Arr[1], Boom());
      except
        on E: EConvertError do WriteLn('caught 2');
      end;
      try
        P(MkA()[1], Boom());
      except
        on E: EConvertError do WriteLn('caught 3');
      end;
      P(MkH(4).FV, Fine());
      P(MkA()[1], Fine());
      WriteLn('end');
    end.
    ''', 'caught 1' + LE + 'destroy 2' + LE + 'caught 2');
end;

procedure TE2ELeakCheckTests.TestDebug_LargeRecordResults;
const
  Src = '''
    program BigRec;
    uses SysUtils;
    type
      TNode = class N: Int; end;
      TRec = record
        S: string; A, B, C: Int; O: TNode; D: array of string; E: Int;
      end;
      TBox = class
        R: TRec;
        Arr: array[0..1] of TRec;
      end;
      TBase = class
        FR: TRec;
        function Rec(A: Int): TRec; virtual;
        function Two(A: Int): TRec; virtual;
        static function GetOne(): TRec;
        static property One: TRec read GetOne;
      end;
      TSub = class(TBase)
        function Rec(A: Int): TRec; override;
        function Two(A: Int): TRec; override;
        function Leave(A: Int): TRec;
        procedure Stores();
      end;
    function TBase.Rec(A: Int): TRec;
    begin
      Result.S := 'r' + IntToStr(A);
      Result.O := TNode.Create();
      Result.O.N := A;
      SetLength(Result.D, 1);
      Result.D[0] := 'd' + IntToStr(A);
      Result.E := A
    end;
    function TBase.Two(A: Int): TRec; begin Result := Rec(A * 2) end;
    static function TBase.GetOne(): TRec; begin Result.S := 'one' + IntToStr(1); Result.O := TNode.Create(); SetLength(Result.D, 1); Result.E := 1 end;
    function TSub.Rec(A: Int): TRec; begin Result := inherited Rec(A) end;
    function TSub.Two(A: Int): TRec; begin inherited Two(A) end;
    function TSub.Leave(A: Int): TRec;
    begin
      if A > 5 then Exit(Rec(A));
      try
        Exit(inherited Rec(A + 1))
      finally
        A := 0
      end
    end;
    procedure Show(const R: TRec); begin Write(R.S, R.O.N, R.D[0], R.E, ' ') end;
    procedure SetVar(var R: TRec; X: TSub); begin R := X.Leave(6); R := X.Leave(1) end;
    procedure TSub.Stores();
    var
      L: TRec;
      B: TBox;
      P: ^TRec;
    begin
      B := TBox.Create();
      B.R := inherited Rec(10); B.R := inherited Rec(11); Show(B.R);
      B.R := TBase.One; B.R := TBase.One; Show(B.R);
      B.Arr[1] := inherited Rec(14); B.Arr[1] := inherited Two(15); Show(B.Arr[1]);
      FR := inherited Rec(16); FR := inherited Two(17); Show(FR);
      P := @L; P^ := inherited Rec(18); P^ := inherited Rec(19); Show(L);
      L := inherited Two(21); Show(L);
      WriteLn()
    end;
    function Two_(X: TSub): TRec; begin if X <> nil then begin Result := X.Rec(20); Exit(X.Two(12)) end end;
    var
      X: TSub;
      G: TRec;
    begin
      X := TSub.Create();
      Show(X.Rec(1)); Show(X.Two(2)); Show(X.Leave(3)); Show(X.Leave(7));
      G := X.Leave(4); G := X.Leave(8); Show(G);
      SetVar(G, X); Show(G); Show(Two_(X));
      WriteLn();
      X.Stores();
      X := nil
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'r11d11 r44d44 r44d44 r77d77 r88d88 r22d22 r2424d2424 ' + LE +
    'r1111d1111 one101 r3030d3030 r3434d3434 r1919d1919 r4242d4242 ' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RecordThroughProcFields;
const
  Src = '''
    program RecProcValues;
    uses SysUtils;
    type TRec = record S: string; A, B, C: Int; end;
      TSm = record A, B: Int; end;
      INm = interface function Nm(): string; end;
      TNm = class(TObject, INm) S: string; function Nm(): string; end;
      TFn = reference to function(const A: string): TRec;
      TFi = reference to function(const A: string): INm;
      TFs = reference to function(A: Int): TSm;
      TFc = reference to function(A: Int): TFn;
      TFp = function(const A: string): TRec;
      TMp = function(const A: string): TRec of object;
      TP = reference to procedure();
      TO_ = class S: string; function M(const A: string): TRec; end;
    function TNm.Nm(): string; begin Result := S end;
    function TO_.M(const A: string): TRec; begin Result.S := S + A; Result.C := 3 end;
    function Fr(const A: string): TRec; begin Result.S := 'f' + A; Result.C := 7 end;
    function MkF(A: Int): TFn; begin Result := function(const B: string): TRec begin Result.S := B + IntToStr(A) end end;
    procedure ByVar(var F: TFn; var P: TFp; var M: TMp; var I: TFi; var C: TFc; var Z: TFs);
    var R: TRec; Q: TSm;
    begin
      R := F('v' + IntToStr(1)); Write(R.S, R.C, ' '); R := P('p' + IntToStr(1)); Write(R.S, R.C, ' '); R := M('m' + IntToStr(1)); Write(R.S, R.C, ' ');
      F('x' + IntToStr(1)); P('y' + IntToStr(1)); M('z' + IntToStr(1)); I('w' + IntToStr(1)); C(1);
      Write(I('i' + IntToStr(1)).Nm(), ' ', C(4)('c' + IntToStr(1)).S, ' '); Q := Z(5); WriteLn(Q.A, Q.B, F('g' + IntToStr(1)).S)
    end;
    procedure Go();
    var F: TFn; P: TFp; M: TMp; I: TFi; C: TFc; Z: TFs; H: TP; O: TO_;
    begin
      O := TO_.Create(); O.S := 'o' + IntToStr(1);
      F := function(const A: string): TRec begin Result.S := 'c' + A; Result.C := 9 end;
      P := @Fr; M := @O.M;
      I := function(const A: string): INm var X: TNm; begin X := TNm.Create(); X.S := A; Result := X end;
      C := function(A: Int): TFn begin Result := MkF(A) end;
      Z := function(A: Int): TSm begin Result.A := A; Result.B := A + 1 end;
      ByVar(F, P, M, I, C, Z);
      H := procedure() begin
        ByVar(F, P, M, I, C, Z);
        Write(F('v' + IntToStr(1)).S, P('p' + IntToStr(1)).S, M('m' + IntToStr(1)).S, I('i' + IntToStr(1)).Nm(), C(4)('c' + IntToStr(1)).S, Z(8).B);
        F('x' + IntToStr(1)); P('y' + IntToStr(1)); M('z' + IntToStr(1)); I('w' + IntToStr(1)); C(1); Z(1);
        WriteLn(F(F('n').S).S);
      end;
      H(); F('u'); WriteLn(F('t').S)
    end;
    type
      TBox = class
        F: TFn;
        N: reference to function(A: Int): Int;
        R: TRec;
        procedure Own();
      end;
    function MkBox(): TBox;
    begin
      Result := TBox.Create();
      Result.F := function(const A: string): TRec begin Result.S := 'b' + A; Result.C := 4 end;
      Result.N := function(A: Int): Int begin Result := A + 1 end
    end;
    procedure Show(const R: TRec); begin Write(R.S, R.C, ' ') end;
    procedure ByValue(R: TRec); begin R.S := R.S + '!'; Show(R) end;
    procedure TBox.Own();
    var L: TRec;
    begin
      L := F('1'); L := F('2'); R := F('3'); Show(L); Show(R);
      Show(F('4')); ByValue(F('5')); F('6'); WriteLn(F('7').S, F('8').C)
    end;
    procedure VarBox(var B: TBox);
    var L: TRec;
    begin L := B.F('v'); Show(L); Write(B.N(1), ' ') end;
    procedure Boxes();
    var
      B: TBox;
      L: TRec;
      A: array[0..1] of TRec;
      P: ^TRec;
      H: TP;
    begin
      B := MkBox();
      L := B.F('1'); L := B.F('2'); Show(L);
      B.R := B.F('3'); B.R := B.F('4'); Show(B.R);
      A[1] := B.F('5'); A[1] := B.F('6'); Show(A[1]);
      P := @L; P^ := B.F('7'); Show(L);
      Show(B.F('8')); ByValue(B.F('9')); B.F('0');
      WriteLn(B.F('a').S, B.F('b').C);
      B.Own();
      VarBox(B);
      H := procedure() begin L := B.F('c'); Show(L); Show(B.F('d')); Write(B.N(2), ' '); VarBox(B) end;
      H();
      WriteLn(L.S)
    end;
    begin Go(); Boxes() end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'cv19 fp17 o1m13 i1 c14 56cg1' + LE +
    'cv19 fp17 o1m13 i1 c14 56cg1' + LE +
    'cv1fp1o1m1i1c149ccn' + LE +
    'ct' + LE +
    'b24 b44 b64 b74 b84 b9!4 ba4' + LE +
    'b24 b34 b44 b5!4 b74' + LE +
    'bv4 2 bc4 bd4 3 bv4 2 bc' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ForInArrayFromCall_NoLeak;
const
  Src = '''
    program ForInArray;
    uses SysUtils;
    type
      TItem = class
        N: Int;
        destructor Destroy; override;
      end;
      TBox = class
        FA: array of TItem;
        destructor Destroy; override;
        function Copies(): array of TItem;
      end;
    var Gone: Int;
    destructor TItem.Destroy; begin Gone := Gone + 1; inherited Destroy() end;
    destructor TBox.Destroy; begin Write('box '); inherited Destroy() end;
    function Item(A: Int): TItem; begin Result := TItem.Create(); Result.N := A end;
    function MkArr(): array of TItem; begin Result := [Item(1), Item(2), Item(3)] end;
    function Strs(): array of string; begin Result := ['a' + IntToStr(1), 'b' + IntToStr(2)] end;
    function MkBox(): TBox; begin Result := TBox.Create(); Result.FA := MkArr() end;
    function TBox.Copies(): array of TItem; begin Result := FA end;
    procedure Bang(A: Int); begin if A = 2 then raise Exception.Create('bang') end;
    function Own(A: Int): Int;
    var X: TItem;
    begin
      for X in MkArr() do
        if X.N = A then Exit(X.N * 10);
      Result := -1
    end;
    function Lent(A: Int): TItem;
    var X: TItem;
    begin
      for X in MkBox().FA do
        if X.N = A then Exit(X);
      Result := nil
    end;
    function Texts(const A: string): string;
    var S, T: string;
    begin
      for S in Strs() do
        for T in Strs() do
          try
            if S + T = A then Exit(T + S)
          finally
            for T in Strs() do if T = 'a1' then Break
          end;
      Result := 'none'
    end;
    procedure Raising(A: Int);
    var X: TItem;
    begin
      for X in MkBox().Copies() do Bang(X.N * A)
    end;
    procedure Caught();
    var X, Y: TItem; K: Int;
    begin
      for K := 1 to 2 do
        try
          for X in MkArr() do for Y in MkArr() do Bang(X.N + Y.N - 3)
        except
          on E: Exception do Write(E.Message, X.N, ' ')
        end;
      WriteLn()
    end;
    procedure Again();
    var X: TItem; K, N: Int;
    begin
      for K := 1 to 3 do
        for X in MkArr() do
        begin
          if X.N = 2 then Continue;
          N := N + X.N;
          if K = 2 then Break
        end;
      WriteLn(N)
    end;
    procedure Go();
    var L: TItem;
    begin
      WriteLn(Own(2), ' ', Own(9));
      L := Lent(3); WriteLn(L.N);
      WriteLn(Lent(9) = nil);
      WriteLn(Texts('b2a1'), Texts('zz'));
      try Raising(1) except on E: Exception do WriteLn(E.Message) end;
      Caught();
      Again();
    end;
    begin
      Go();
      WriteLn(Gone)
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '20 -1' + LE +
    'box 3' + LE +
    'box True' + LE +
    'a1b2none' + LE +
    'box bang' + LE +
    'bang2 bang2 ' + LE +
    '9' + LE +
    '42' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RaiseInForIn_NoLeak;
const
  Src = '''
    program RaiseInForIn;
    uses SysUtils, Generics.Collections;
    type
      TProc = reference to procedure();
      TItem = class
        T: string;
        FL: TList<Int>;
        Err: Exception;
        constructor Create(const A: string);
        destructor Destroy; override;
      end;
    var Live: Int;
    constructor TItem.Create(const A: string);
    begin
      T := A; Inc(Live);
      FL := TList<Int>.Create(); FL.Add(1); FL.Add(2);
      Err := Exception.Create('err ' + A)
    end;
    destructor TItem.Destroy; begin Dec(Live); Write('~', T, ' '); inherited Destroy() end;
    procedure Bang(); begin raise Exception.Create('b') end;
    procedure R1(); var X: Int; begin for X in TItem.Create('a').FL do raise Exception.Create('r') end;
    procedure R2(A: Int); var X: Int;
    begin
      for X in TItem.Create('b').FL do
      begin
        if A = X then raise Exception.Create('r');
        Bang()
      end
    end;
    procedure R3(); var X, Y: Int;
    begin
      for X in TItem.Create('c').FL do
        for Y in TItem.Create('d').FL do
          case X + Y of 3: raise TItem.Create('e').Err end
    end;
    procedure R4(); var X, K: Int;
    begin
      for K := 1 to 2 do
        try
          for X in TItem.Create('f').FL do raise Exception.Create('r')
        except
          on E: Exception do Write('c ')
        end;
    end;
    procedure R5(); var X: Int;
    begin
      for X in TItem.Create('g').FL do
        try
          raise Exception.Create('in')
        except
          on E: Exception do if X = 2 then raise
        end
    end;
    procedure R6(); var X: Int;
    begin
      for X in TItem.Create('h').FL do
        try
          raise Exception.Create('fin')
        finally
          Write('f ')
        end
    end;
    procedure Run(const N: string; P: TProc);
    begin
      try P() except on E: Exception do Write(N, ':', E.Message, ' ') end;
      WriteLn(Live)
    end;
    begin
      Run('1', @R1);
      Run('2a', procedure() begin R2(1) end);
      Run('2b', procedure() begin R2(5) end);
      Run('3', @R3);
      Run('4', @R4);
      Run('5', @R5);
      Run('6', @R6)
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '~a 1:r 0' + LE +
    '~b 2a:r 0' + LE +
    '~b 2b:b 0' + LE +
    '~e ~c ~d 3:err e 0' + LE +
    '~f c ~f c 0' + LE +
    '~g 5:in 0' + LE +
    'f ~h 6:fin 0' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_LoopConditionFieldOfTransient;
const
  Src = '''
    program LoopConditions;
    uses SysUtils;
    type
      TE = (eA, eB, eC);
      TObj = class
        I8: Int8; I16: Int16; I32: Int32; I64: Int; U8: Byte; U16: UInt16; U32: UInt32;
        U64: UInt64; F: Float64; B: Boolean; E: TE; S: string;
        constructor Create();
        destructor Destroy; override;
        function Me(): TObj;
      end;
    var Live: Int;
    constructor TObj.Create(); begin Inc(Live); I8 := -1; B := True; E := eC; S := 'abc' end;
    destructor TObj.Destroy; begin Dec(Live); inherited Destroy() end;
    function TObj.Me(): TObj; begin Result := Self end;
    function Mk(): TObj; begin Result := TObj.Create() end;
    procedure Check(const N: string; A: Int);
    begin
      Write(N, A, ':', Live, ' ');
      Live := 0
    end;
    procedure Go();
    var A: Int;
    begin
      A := 3; while Mk().I8 < A do A := A - 1; Check('i8 ', A);
      A := 3; while Mk().I16 < A do A := A - 1; Check('i16 ', A);
      A := 3; while Mk().I32 < A do A := A - 1; Check('i32 ', A);
      A := 3; while Mk().I64 < A do A := A - 1; Check('i64 ', A);
      A := 3; while Mk().U8 < A do A := A - 1; Check('u8 ', A);
      A := 3; while Mk().U16 < A do A := A - 1; Check('u16 ', A);
      A := 3; while Mk().U32 < A do A := A - 1; Check('u32 ', A);
      A := 3; while Mk().U64 < UInt64(A) do A := A - 1; Check('u64 ', A);
      A := 3; while Mk().F < A do A := A - 1; Check('f ', A);
      A := 3; while Mk().B and (A > 0) do A := A - 1; Check('b ', A);
      A := 3; while (Mk().E = eC) and (A > 0) do A := A - 1; Check('e ', A);
      A := 3; while Length(Mk().S) < A do A := A - 1; Check('s ', A);
      A := 3; while Mk().Me().I8 < A do A := A - 1; Check('me ', A);
      A := 3; repeat A := A - 1 until Mk().I8 >= A; Check('rep ', A);
      WriteLn()
    end;
    begin
      Go()
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'i8 -1:0 i16 0:0 i32 0:0 i64 0:0 u8 0:0 u16 0:0 u32 0:0 u64 0:0 f 0:0 b 0:0 e 0:0 s 3:0 me -1:0 rep -1:0 ' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_StaticArrayFromInheritedCall;
const
  Src = '''
    program StaticInherited;
    uses SysUtils;
    type
      TFix = array[0..2] of string;
      TNum = array[0..4] of Int;
      TBase = class
        function Fix(A: Int): TFix; virtual;
        function Num(A: Int): TNum; virtual;
      end;
      TSub = class(TBase)
        function Fix(A: Int): TFix; override;
        function Num(A: Int): TNum; override;
        procedure Uses_();
      end;
    procedure Show(const F: TFix); begin Write(F[0], F[1], F[2], ' ') end;
    procedure ShowV(F: TFix); begin F[0] := 'v'; Write(F[0], F[1], ' ') end;
    function TBase.Fix(A: Int): TFix;
    begin
      Result[0] := 'a' + IntToStr(A); Result[1] := 'b' + IntToStr(A); Result[2] := 'c' + IntToStr(A)
    end;
    function TBase.Num(A: Int): TNum; begin Result[0] := A; Result[4] := A * 2 end;
    function TSub.Fix(A: Int): TFix; begin Result := inherited Fix(A) end;
    function TSub.Num(A: Int): TNum; begin Result := inherited Num(A + 1) end;
    procedure TSub.Uses_();
    var
      F: TFix;
      N: TNum;
      S: string;
      X: string;
    begin
      F := inherited Fix(1); F := inherited Fix(2); Show(F);
      N := inherited Num(3); Write(N[0], N[4], ' ');
      Show(inherited Fix(4)); ShowV(inherited Fix(5));
      S := (inherited Fix(6))[1]; Write(S, (inherited Fix(7))[2], (inherited Num(8))[4], ' ');
      for X in inherited Fix(9) do Write(X);
      WriteLn();
      inherited Fix(10);
      F[1] := (inherited Fix(11))[0]; Show(F);
      WriteLn(Length((inherited Fix(12))[0]))
    end;
    var
      T: TSub;
    begin
      T := TSub.Create();
      Show(T.Fix(1)); Write(T.Num(2)[4], ' ');
      T.Uses_();
      T := nil
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'a1b1c1 6 a2b2c2 36 a4b4c4 vb5 b6c716 a9b9c9' + LE +
    'a2a11c2 3' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_PropertyKeyFromCall;
const
  Src = '''
    program StringKeyFromCall;
    uses SysUtils, Generics.Collections;
    type
      TN = class
        N: Int;
      end;
      TB = class
        function T(A: Int): string; virtual;
      end;
      TS = class(TB)
        function T(A: Int): string; override;
        procedure P();
      end;
    function K(A: Int): string;
    begin
      Result := IntToStr(A) + 'x'
    end;
    function TB.T(A: Int): string; begin Result := K(A) end;
    function TS.T(A: Int): string; begin Result := inherited T(A) end;
    procedure TS.P();
    var
      D: TDictionary<string, TN>;
      I: Int;
    begin
      D := TDictionary<string, TN>.Create();
      D.Add('26x', TN.Create());
      D['26x'].N := 5;
      for I := 1 to 3 do
      begin
        Write(D[Self.T(26)].N, ' ');
        Write(D[inherited T(26)].N, ' ');
        Write(D[K(26)].N, ' ');
        D[K(26)].N := D[K(26)].N + 1
      end;
      WriteLn(D[T(26)].N, ' ', D.Items[K(26)].N)
    end;
    var
      X: TS;
    begin
      X := TS.Create();
      X.P();
      X := nil
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '5 5 5 6 6 6 7 7 7 8 8' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RaisingDestructorFreesInstance;
const
  Src = '''
    program r1;
    uses SysUtils, Generics.Collections;
    type
      EBoom = class(Exception) end;
      TKid = class
        N: Int;
        destructor Destroy; override;
      end;
      TBase = class
        BS: string;
        BK: TKid;
        destructor Destroy; override;
      end;
      TObj = class(TBase)
        S: string;
        K: TKid;
        L: TList<TKid>;
        A: array of string;
        Mode: Int;
        destructor Destroy; override;
      end;
    var Kids: Int;
    destructor TKid.Destroy; begin Dec(Kids); inherited Destroy() end;
    destructor TBase.Destroy; begin Write('base '); inherited Destroy() end;
    destructor TObj.Destroy;
    var T: string;
    begin
      T := 'local' + IntToStr(Mode);
      Write('dtor ');
      if Mode = 1 then raise EBoom.Create('boom ' + T);
      inherited Destroy();
    end;
    function Mk(AMode: Int): TObj;
    begin
      Result := TObj.Create();
      Result.Mode := AMode;
      Result.S := 'abc' + IntToStr(AMode);
      Result.BS := 'base' + IntToStr(AMode);
      Result.K := TKid.Create(); Inc(Kids);
      Result.BK := TKid.Create(); Inc(Kids);
      Result.L := TList<TKid>.Create();
      Result.L.Add(TKid.Create()); Inc(Kids);
      SetLength(Result.A, 2); Result.A[0] := 'x' + IntToStr(AMode);
    end;
    procedure Run(C: Int);
    var O: TObj; K: TKid;
    begin
      case C of
      1: begin O := Mk(1); O := nil end;
      2: Mk(1);
      3: begin O := Mk(1); try O := nil; finally Write('fin ') end end;
      4: begin O := Mk(1); raise Exception.Create('first') end;
      5: for K in Mk(1).L do if K <> nil then Exit;
      6: begin O := Mk(1); try O := nil except on E: EBoom do Write('inner ') end end;
      end;
    end;
    var C: Int;
    begin
      for C := 1 to 6 do
      begin
        try
          Run(C);
          WriteLn('no raise');
        except
          on E: EBoom do WriteLn(C, ' caught ', E.Message, ' kids=', Kids);
        end;
      end;
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'dtor 1 caught boom local1 kids=0' + LE +
    'dtor 2 caught boom local1 kids=0' + LE +
    'dtor fin 3 caught boom local1 kids=0' + LE +
    'dtor 4 caught boom local1 kids=0' + LE +
    'dtor 5 caught boom local1 kids=0' + LE +
    'dtor inner no raise' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RangeSpanningInnerTryReleased;
const
  Src = '''
    program SpanningRanges;
    uses SysUtils;
    type EA = class(Exception) end; EB = class(Exception) end;
    function Mk(): array of string;
    begin
      SetLength(Result, 2); Result[0] := 'a' + IntToStr(1); Result[1] := 'b' + IntToStr(2)
    end;
    procedure Outer();
    var X: string;
    begin
      try
        for X in Mk() do
          try raise EB.Create('b') except on E: EA do WriteLn('a') end;
      except on E: EB do WriteLn('caught outside the loop') end;
    end;
    procedure Inner();
    var X: string;
    begin
      try
        for X in Mk() do
          try raise EB.Create(X) except on E: EB do Write(E.Message, ' ') end;
        WriteLn('loop done');
      except on E: EB do WriteLn('not reached') end;
    end;
    begin
      Outer();
      Inner();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'caught outside the loop' + LE +
    'a1 b2 loop done' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_FinallyReplacesException;
const
  Src = '''
    program FinallyReplaced;
    uses SysUtils;
    function Run(C: Int): string;
    var I: Int;
    begin
      Result := 'r';
      case C of
      1: try raise Exception.Create('first') finally raise Exception.Create('second') end;
      2: try try raise Exception.Create('first') finally raise Exception.Create('second') end
         except on E: Exception do raise Exception.Create('third') end;
      3: try raise Exception.Create('first') finally try raise Exception.Create('inner') except end end;
      4: try raise Exception.Create('first') finally Exit('exit') end;
      5: for I := 1 to 3 do
           try raise Exception.Create('first' + IntToStr(I)) finally if I < 3 then Continue end;
      6: try
           try raise Exception.Create('first') finally
             try raise Exception.Create('mid') finally raise Exception.Create('last') end
           end
         finally Result := 'outer' end;
      7: for I := 1 to 3 do
           try
             try raise Exception.Create('a' + IntToStr(I)) finally raise Exception.Create('b' + IntToStr(I)) end
           except on E: Exception do Result := Result + E.Message end;
      end;
    end;
    var C: Int;
    begin
      for C := 1 to 7 do
        try WriteLn(C, ' ', Run(C)) except on E: Exception do WriteLn(C, ' caught ', E.Message) end;
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '1 1 caught second' + LE +
    '2 2 caught third' + LE +
    '3 3 caught first' + LE +
    '4 exit' + LE +
    '5 5 caught first3' + LE +
    '6 6 caught last' + LE +
    '7 rb1b2b3' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RaisingElementDestructors;
const
  Src = '''
    program RaisingElements;
    uses SysUtils;
    type
      IThing = interface function N(): Int; end;
      TKid = class(IThing)
        Id: Int;
        Boom: Boolean;
        function N(): Int;
        destructor Destroy; override;
      end;
      TRec = record S: string; K: TKid; end;
    var Live: Int;
    function TKid.N(): Int; begin Result := Id end;
    destructor TKid.Destroy;
    begin
      Dec(Live);
      if Boom then raise Exception.Create('kid ' + IntToStr(Id));
      inherited Destroy();
    end;
    function K(AId: Int; ABoom: Boolean): TKid;
    begin
      Result := TKid.Create(); Result.Id := AId; Result.Boom := ABoom; Inc(Live)
    end;
    procedure Run(C: Int);
    var
      A: array of TKid;
      R: array of TRec;
      I: array of IThing;
      N: array of array of TKid;
      J: Int;
    begin
      case C of
      1: begin SetLength(A, 4); for J := 0 to 3 do A[J] := K(J, J in [1, 2]); A := nil end;
      2: begin SetLength(R, 3); for J := 0 to 2 do begin R[J].S := 's' + IntToStr(J); R[J].K := K(J, J = 0) end; R := nil end;
      3: begin SetLength(I, 3); for J := 0 to 2 do I[J] := K(J, J = 1); I := nil end;
      4: begin SetLength(N, 2); for J := 0 to 1 do begin SetLength(N[J], 2); N[J][0] := K(J, J = 0); N[J][1] := K(J + 10, False) end; N := nil end;
      5: begin SetLength(A, 3); for J := 0 to 2 do A[J] := K(J, J = 2) end;
      end;
    end;
    var C: Int;
    begin
      for C := 1 to 5 do
        try
          Run(C);
          WriteLn(C, ' no raise live=', Live);
        except
          on E: Exception do WriteLn(C, ' caught ', E.Message, ' live=', Live);
        end;
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '1 caught kid 2 live=0' + LE +
    '2 caught kid 0 live=0' + LE +
    '3 caught kid 1 live=0' + LE +
    '4 caught kid 0 live=0' + LE +
    '5 caught kid 2 live=0' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ManyRaisingDestructors;
const
  Src = '''
    program ManyRaise;
    uses SysUtils, Generics.Collections;
    type
      TKid = class
        Id: Int;
        Name: string;
        destructor Destroy; override;
      end;
      TPair = record
        A: TKid;
        S: string;
        B: TKid;
      end;
      TOwner = class
        A, B, C: TKid;
        L: array of TKid;
        destructor Destroy; override;
      end;
      TProc0 = reference to procedure;
    var
      Gone: Int;
    destructor TKid.Destroy;
    begin
      Gone := Gone + 1;
      raise Exception.Create('kid ' + IntToStr(Id));
    end;
    destructor TOwner.Destroy;
    begin
      raise Exception.Create('owner');
    end;
    function Kid(I: Int): TKid;
    begin
      Result := TKid.Create();
      Result.Id := I;
      Result.Name := 'n' + IntToStr(I);
    end;
    procedure Elems(N: Int);
    var L: array of TKid; I: Int;
    begin
      SetLength(L, N);
      for I := 0 to N - 1 do L[I] := Kid(I);
    end;
    procedure Recs(N: Int);
    var L: array of TPair; I: Int;
    begin
      SetLength(L, N);
      for I := 0 to N - 1 do begin L[I].A := Kid(I); L[I].S := IntToStr(I); L[I].B := Kid(I); end;
    end;
    procedure Nested(N: Int);
    var L: array of array of TKid; I: Int;
    begin
      SetLength(L, N);
      for I := 0 to N - 1 do begin SetLength(L[I], 2); L[I][0] := Kid(I); L[I][1] := Kid(I); end;
    end;
    procedure Owner;
    var O: TOwner;
    begin
      O := TOwner.Create();
      O.A := Kid(1); O.B := Kid(2); O.C := Kid(3);
      SetLength(O.L, 2); O.L[0] := Kid(4); O.L[1] := Kid(5);
    end;
    procedure Env;
    var K, M: TKid; P: TProc0;
    begin
      K := Kid(1); M := Kid(2);
      P := procedure begin K.Id := K.Id + M.Id; end;
      P();
    end;
    procedure Chain;
    var O, Q: TOwner;
    begin
      O := TOwner.Create(); O.A := Kid(9);
      Q := TOwner.Create(); Q.B := Kid(8);
      raise Exception.Create('body');
    end;
    procedure Run(K: Int);
    begin
      Gone := 0;
      try
        case K of
          0: Elems(20000);
          1: Recs(20000);
          2: Nested(5000);
          3: Owner();
          4: Env();
          5: Chain();
        end;
        WriteLn(K, ' no raise');
      except
        on E: Exception do WriteLn(K, ' ', E.Message, ' gone ', Gone);
      end;
    end;
    var I: Int;
    begin
      for I := 0 to 5 do Run(I);
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '0 kid 19999 gone 20000' + LE +
    '1 kid 19999 gone 40000' + LE +
    '2 kid 4999 gone 10000' + LE +
    '3 kid 5 gone 5' + LE +
    '4 kid 2 gone 2' + LE +
    '5 kid 8 gone 2' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_LoopVariablesOfRaisingItems;
const
  Src = '''
    program RaiseForIn;
    uses SysUtils;
    type
      IFoo = interface function V: Int; end;
      TR = class(TObject, IFoo) N: Int; constructor Create(AN: Int); destructor Destroy; override; function V: Int; end;
      TArr = array of TR;
      TRec = record A, B: TR; S: string; end;
      TE<T> = class
        I: Int; Cur: function(I: Int): T;
        function MoveNext: Boolean;
        function GetCurrent: T;
        property Current: T read GetCurrent;
      end;
      TC<T> = class F: function(I: Int): T; function GetEnumerator: TE<T>; end;
    constructor TR.Create(AN: Int); begin Self.N := AN; end;
    destructor TR.Destroy; begin if Self.N mod 10 = 0 then raise Exception.Create('d' + IntToStr(Self.N)); end;
    function TR.V: Int; begin Result := Self.N; end;
    function TE<T>.MoveNext: Boolean; begin Self.I := Self.I + 1; Result := Self.I < 4; end;
    function TE<T>.GetCurrent: T; begin Result := Self.Cur(Self.I); end;
    function TC<T>.GetEnumerator: TE<T>; begin Result := TE<T>.Create(); Result.I := -1; Result.Cur := Self.F; end;
    function FO(I: Int): TR; begin Result := TR.Create(I); end;
    function FI(I: Int): IFoo; begin Result := TR.Create(I); end;
    function FA(I: Int): TArr; begin SetLength(Result, 2); Result[0] := TR.Create(I); Result[1] := TR.Create(I + 1); end;
    function FR(I: Int): TRec; begin Result.A := TR.Create(I); Result.B := TR.Create(I + 1); Result.S := 's' + IntToStr(I); end;
    procedure L(K: Int);
    var CO: TC<TR>; CI: TC<IFoo>; CA: TC<TArr>; CR: TC<TRec>; O: TR; F: IFoo; A: TArr; R: TRec; AA: array of TArr; G: TR; P: reference to procedure;
    begin
      case K of
        1: begin CO := TC<TR>.Create(); CO.F := @FO; for O in CO do Write(O.N, ' '); end;
        2: begin CI := TC<IFoo>.Create(); CI.F := @FI; for F in CI do Write(F.V(), ' '); end;
        3: begin CA := TC<TArr>.Create(); CA.F := @FA; for A in CA do Write(A[0].N, ' '); end;
        4: begin CR := TC<TRec>.Create(); CR.F := @FR; for R in CR do Write(R.A.N, ' '); end;
        5: begin SetLength(AA, 2); AA[1] := FA(1); A := FA(0); for A in AA do Write(Length(A), ' '); end;
        6: begin O := TR.Create(10); for O in FA(1) do Write(O.N, ' '); end;
        7: begin G := TR.Create(10); P := procedure begin if G <> nil then Write(G.N, ' '); end; P(); for G in FA(1) do P(); end;
        8: begin R := FR(0); SetLength(AA, 0); R := FR(3); end;
      end;
    end;
    procedure Loop;
    var I: Int;
    begin
      for I := 0 to 3 do begin var O: TR; O := TR.Create(I); Write(O.N, ' '); end;
    end;
    procedure LoopArr;
    var I: Int;
    begin
      for I := 0 to 3 do begin var A: TArr; A := FA(I); Write(A[1].N, ' '); end;
    end;
    procedure LoopIntf;
    var I: Int;
    begin
      for I := 0 to 3 do begin var F: IFoo; F := TR.Create(I); Write(F.V(), ' '); end;
    end;
    procedure Check;
    var A: array[0..19] of TR; X, Y: array of Int; I: Int;
    begin
      for I := 0 to 19 do A[I] := TR.Create(I * 10 + 1);
      SetLength(X, 2); SetLength(Y, 2);
      if Pointer(X) = Pointer(Y) then WriteLn('one block handed out twice');
      for I := 0 to 19 do if A[I].N <> I * 10 + 1 then WriteLn('overwritten');
    end;
    var K: Int;
    begin
      for K := 1 to 11 do
      begin
        Write(K, ': ');
        try
          case K of
            9: Loop();
            10: LoopArr();
            11: LoopIntf();
          else
            L(K);
          end;
          WriteLn('no raise');
        except
          on E: Exception do WriteLn('caught ', E.Message);
        end;
        Check();
      end;
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '1: 0 caught d0' + LE +
    '2: 0 caught d0' + LE +
    '3: 0 caught d0' + LE +
    '4: 0 caught d0' + LE +
    '5: caught d0' + LE +
    '6: caught d10' + LE +
    '7: 10 caught d10' + LE +
    '8: caught d0' + LE +
    '9: 0 caught d0' + LE +
    '10: 1 caught d0' + LE +
    '11: 0 caught d0' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_EnumeratorsThatRaise;
const
  Src = '''
    program RaiseEnum;
    uses SysUtils;
    type
      IFoo = interface function V: Int; end;
      TR = class(TObject, IFoo) N: Int; constructor Create(AN: Int); destructor Destroy; override; function V: Int; end;
      TE = class
        I: Int;
        function MoveNext: Boolean;
        function GetCurrent: Int;
        property Current: Int read GetCurrent;
        destructor Destroy; override;
      end;
      TC = class X: Int; function GetEnumerator: TE; destructor Destroy; override; end;
    var Mode: Int;
    constructor TR.Create(AN: Int); begin Self.N := AN; end;
    destructor TR.Destroy; begin if Self.N = 0 then raise Exception.Create('d' + IntToStr(Self.N)); end;
    function TR.V: Int; begin Result := Self.N; end;
    function TE.MoveNext: Boolean; begin Self.I := Self.I + 1; Result := Self.I < 3; end;
    function TE.GetCurrent: Int; begin Result := Self.I; end;
    destructor TE.Destroy; begin if Mode in [2, 4, 5] then raise Exception.Create('enum'); end;
    destructor TC.Destroy; begin if Mode in [3, 4] then raise Exception.Create('coll'); end;
    function TC.GetEnumerator: TE; begin Result := TE.Create(); end;
    procedure L(K: Int);
    var F, G: IFoo; O: TR; I, J: Int; C: TC;
    begin
      case K of
        1: begin F := TR.Create(0); O := TR.Create(5); if Supports(O, IFoo, F) then WriteLn(F.V()); end;
        2, 3, 4: begin for I in TC.Create() do Write(I, ' '); end;
        5: begin C := TC.Create(); for J := 0 to 1 do for I in C do Write(I, ' '); end;
        6: begin F := TR.Create(0); G := TR.Create(1); F := G; end;
        7: begin F := TR.Create(0); F := TR.Create(3) as IFoo; end;
      end;
    end;
    { the loop variable shares the array with nobody else once AA is gone }
    procedure Kept;
    var AA: array of array of Int; V, B: array of Int;
    begin
      SetLength(AA, 1); SetLength(AA[0], 2); AA[0][0] := 7;
      for V in AA do ;
      AA := nil;
      SetLength(B, 2); B[0] := 99;
      WriteLn('kept ', V[0]);
    end;
    procedure Check;
    var A: array[0..19] of TR; X, Y: array of Int; I: Int;
    begin
      for I := 0 to 19 do A[I] := TR.Create(I * 10 + 1);
      SetLength(X, 2); SetLength(Y, 2);
      if Pointer(X) = Pointer(Y) then WriteLn('one block handed out twice');
      for I := 0 to 19 do if A[I].N <> I * 10 + 1 then WriteLn('overwritten');
    end;
    var K: Int;
    begin
      for K := 1 to 7 do
      begin
        Mode := K;
        Write(K, ': ');
        try L(K); WriteLn('no raise'); except on E: Exception do WriteLn('caught ', E.Message); end;
        Mode := 0;
        Check();
      end;
      Kept();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '1: caught d0' + LE +
    '2: 1 2 caught enum' + LE +
    '3: 1 2 caught coll' + LE +
    '4: 1 2 caught enum' + LE +
    '5: 1 2 caught enum' + LE +
    '6: caught d0' + LE +
    '7: caught d0' + LE +
    'kept 7' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ArrayVariableClearedByItsItems;
const
  Src = '''
    program ArrVars;
    uses SysUtils;
    type
      TItem = class
        S: string;
        destructor Destroy; override;
      end;
      TArr = array of TItem;
      TOwn = class;
      TKid = class
        [Unretained] O: TOwn;
        destructor Destroy; override;
      end;
      TOwn = class
        Kids: array of TKid;
        Mode: Int;
        destructor Destroy; override;
      end;
    var
      G: TArr;
      Mode, Dead: Int;
    destructor TItem.Destroy;
    var L: TArr;
    begin
      Inc(Dead);
      if Mode = 1 then G := nil;
      if Mode = 2 then SetLength(G, 0);
      if Mode = 3 then begin L := G; L := nil; end;
      if Mode = 4 then SetLength(G, Length(G) + 1);
    end;
    destructor TKid.Destroy;
    begin Inc(Dead); if Self.O.Mode = 1 then Self.O.Kids := nil else SetLength(Self.O.Kids, 0); end;
    destructor TOwn.Destroy;
    begin end;
    procedure Fill;
    var I: Int;
    begin
      Mode := 0; G := nil; SetLength(G, 4);
      for I := 0 to 3 do begin G[I] := TItem.Create(); G[I].S := 's' + IntToStr(I); end;
    end;
    procedure Use;
    var A, B: array of Int; I: Int;
    begin
      SetLength(A, 4); SetLength(B, 4);
      WriteLn('fresh arrays alias: ', Pointer(A) = Pointer(B));
      for I := 0 to 3 do B[I] := I;
    end;
    procedure One(K: Int);
    var I: Int; W: TOwn;
    begin
      case K of
        1..4: begin Fill(); Mode := K; Dead := 0; SetLength(G, 0); WriteLn('dead ', Dead, ' len ', Length(G)); end;
        5: begin Fill(); Mode := 1; Dead := 0; Delete(G, 0, 4); WriteLn('dead ', Dead, ' len ', Length(G)); end;
        6: begin Fill(); Mode := 1; Dead := 0; G := nil; WriteLn('dead ', Dead, ' len ', Length(G)); end;
        7, 8: begin W := TOwn.Create(); W.Mode := K - 6; SetLength(W.Kids, 3); for I := 0 to 2 do begin W.Kids[I] := TKid.Create(); W.Kids[I].O := W; end; W := nil; WriteLn('dead ', Dead); end;
        9: begin W := TOwn.Create(); W.Mode := 1; SetLength(W.Kids, 3); for I := 0 to 2 do begin W.Kids[I] := TKid.Create(); W.Kids[I].O := W; end; SetLength(W.Kids, 0); WriteLn('dead ', Dead); end;
      end;
      Use();
    end;
    var K: Int;
    begin
      for K := 1 to 9 do One(K);
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'dead 4 len 0' + LE +
    'fresh arrays alias: False' + LE +
    'dead 4 len 0' + LE +
    'fresh arrays alias: False' + LE +
    'dead 4 len 0' + LE +
    'fresh arrays alias: False' + LE +
    'dead 4 len 4' + LE +
    'fresh arrays alias: False' + LE +
    'dead 4 len 0' + LE +
    'fresh arrays alias: False' + LE +
    'dead 4 len 0' + LE +
    'fresh arrays alias: False' + LE +
    'dead 7' + LE +
    'fresh arrays alias: False' + LE +
    'dead 10' + LE +
    'fresh arrays alias: False' + LE +
    'dead 13' + LE +
    'fresh arrays alias: False' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ArrayVariableOfRaisingItems;
const
  Src = '''
    program ArrRaise;
    uses SysUtils;
    type
      ERD = class(Exception)
        destructor Destroy; override;
      end;
      TX = class
        S: string;
        destructor Destroy; override;
      end;
      TH = class
        A, B, C: TX;
        S: string;
      end;
      TR = class
        N: Int;
        constructor Create(AN: Int);
        destructor Destroy; override;
      end;
      TV = class
        N: Int;
        constructor Create(AN: Int);
      end;
      TArr = array of TR;
      TArrV = array of TV;
      TRecV = record P: array of TR; end;
      THold = class
        F: TArr;
        procedure Go;
      end;
    var
      GA: TArr;
      GB: TArrV;
    constructor TR.Create(AN: Int); begin Self.N := AN; end;
    constructor TV.Create(AN: Int); begin Self.N := AN; end;
    destructor TR.Destroy; begin raise Exception.Create('d' + IntToStr(Self.N)); end;
    destructor ERD.Destroy; begin raise Exception.Create('erd'); end;
    destructor TX.Destroy; begin raise ERD.Create('tx'); end;
    procedure ArrERD;
    var A: array of TX; I: Int;
    begin
      SetLength(A, 6); for I := 0 to 5 do begin A[I] := TX.Create(); A[I].S := 's' + IntToStr(I); end;
    end;
    procedure ObjERD;
    var H: TH;
    begin
      H := TH.Create(); H.A := TX.Create(); H.B := TX.Create(); H.C := TX.Create(); H.S := 'h' + IntToStr(1);
    end;
    procedure Uaf;
    var A: TArr; B: TArrV; C: TArrV;
    begin
      SetLength(A, 2); A[0] := TR.Create(1); A[1] := TR.Create(2);
      try SetLength(A, 0); except on E: Exception do WriteLn('set ', E.Message, ' ', Length(A)); end;
      SetLength(B, 2); B[0] := TV.Create(7); B[1] := TV.Create(8);
      C := B;
      WriteLn('A aliases B: ', Pointer(A) = Pointer(B), ' len ', Length(A));
      A := nil; A := nil;
      WriteLn('B[0] ', B[0].N);
      C := nil;
      SetLength(C, 2);
      WriteLn('C aliases B: ', Pointer(C) = Pointer(B));
      if B[0] = nil then WriteLn('B clobbered') else WriteLn('B[0] ', B[0].N);
    end;
    procedure Uaf2;
    begin
      SetLength(GA, 2); GA[0] := TR.Create(1); GA[1] := TR.Create(2);
      try Delete(GA, 0, 2); except on E: Exception do WriteLn('del ', E.Message, ' ', Length(GA)); end;
      SetLength(GB, 2); GB[0] := TV.Create(7); GB[1] := TV.Create(8);
      GA := nil;
      if Pointer(GB) <> nil then WriteLn('GB len ', Length(GB));
      WriteLn(GB[0].N);
    end;
    procedure THold.Go;
    begin
      SetLength(Self.F, 2); Self.F[0] := TR.Create(1);
      SetLength(Self.F, 0);
    end;
    procedure FieldU;
    var H: THold;
    begin
      H := THold.Create(); H.Go();
    end;
    procedure DelPart;
    var A: TArr; I: Int;
    begin
      SetLength(A, 4); for I := 0 to 3 do A[I] := TR.Create(I);
      try Delete(A, 1, 1); except on E: Exception do WriteLn('del ', E.Message, ' ', Length(A)); end;
      if A[0] = nil then WriteLn('A[0] nil');
    end;
    procedure One(K: Int);
    begin
      try
        case K of
          1: ArrERD();
          2: ObjERD();
          3: Uaf();
          4: Uaf2();
          5: FieldU();
          6: DelPart();
        end;
        WriteLn(K, ' none');
      except on E: Exception do WriteLn(K, ' ', E.Message);
      end;
    end;
    var K: Int;
    begin
      for K := 1 to 6 do One(K);
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '1 erd' + LE +
    '2 erd' + LE +
    'set d2 0' + LE +
    'A aliases B: False len 0' + LE +
    'B[0] 7' + LE +
    'C aliases B: False' + LE +
    'B[0] 7' + LE +
    '3 none' + LE +
    'del d2 0' + LE +
    'GB len 2' + LE +
    '7' + LE +
    '4 none' + LE +
    '5 d1' + LE +
    'del d1 3' + LE +
    '6 d3' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RecordsOfRaisingFields;
const
  Src = '''
    program RecRaise;
    uses SysUtils;
    type
      IFoo = interface function V: Int; end;
      TR = class(TObject, IFoo)
        N: Int;
        constructor Create(AN: Int);
        destructor Destroy; override;
        function V: Int;
      end;
      TArr = array of TR;
      TRec = record A, B: TR; S: string; function Sum: Int; end;
      TProc = reference to procedure;
    var Armed: Boolean; Dead: Int;
    constructor TR.Create(AN: Int); begin Self.N := AN; end;
    destructor TR.Destroy; begin Inc(Dead); if Armed then raise Exception.Create('d' + IntToStr(Self.N)); end;
    function TR.V: Int; begin Result := Self.N; end;
    function TRec.Sum: Int; begin Result := Self.A.N + Self.B.N; end;
    function MkRec: TRec; begin Result.A := TR.Create(1); Result.B := TR.Create(2); Result.S := 's' + IntToStr(3); end;
    function MkArr: TArr; begin SetLength(Result, 2); Result[0] := TR.Create(1); Result[1] := TR.Create(2); end;
    procedure TakeRec(R: TRec); begin end;
    procedure CTakeRec(const R: TRec); begin end;
    procedure TakeObj(R: TR; S: TR); begin end;
    procedure L6;
    var R: TRec;
    begin R := MkRec(); R := MkRec(); end;
    procedure L7;
    var R: array[0..1] of TRec; Q: array[0..1] of TRec;
    begin R[0] := MkRec(); R[1] := MkRec(); R := Q; end;

    type TG = class(TObject, IFoo) S: string; function V: Int; end;
    function TG.V: Int; begin Result := 1; end;
    function FI: IFoo;
    begin Result := TG.Create(); raise Exception.Create('intf'); end;
    function FR: TRec;
    begin Result.S := 'a' + IntToStr(1); Result.A := TR.Create(3); raise Exception.Create('rec'); end;
    procedure Intf; var I: IFoo; begin I := FI(); end;
    procedure Rec; var R: TRec; begin R := FR(); end;
    procedure One(K: Int);
    begin
      Dead := 0;
      try
        case K of
          1: L6();
          2: L7();
          3: WriteLn(MkRec().Sum());
          4: MkRec();
          5: TakeRec(MkRec());
          6: CTakeRec(MkRec());
          7: WriteLn(MkRec().A.N);
          8: Intf();
          9: FI();
          10: Rec();
          11: FR();
        end;
        WriteLn(K, ' no raise');
      except
        on E: Exception do WriteLn(K, ' caught, ', Dead, ' gone');
      end;
    end;
    var K: Int;
    begin
      Armed := True;
      for K := 1 to 11 do One(K);
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '1 caught, 4 gone' + LE +
    '2 caught, 4 gone' + LE +
    '3 caught, 2 gone' + LE +
    '4 caught, 2 gone' + LE +
    '5 caught, 2 gone' + LE +
    '6 caught, 2 gone' + LE +
    '7 caught, 2 gone' + LE +
    '8 caught, 0 gone' + LE +
    '9 caught, 0 gone' + LE +
    '10 caught, 1 gone' + LE +
    '11 caught, 1 gone' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_CollectionsOfRaisingItems;
const
  Src = '''
    program ListRaise;
    uses SysUtils, Generics.Collections;
    type
      TR = class
        N: Int;
        S: string;
        constructor Create(AN: Int);
        destructor Destroy; override;
      end;
      TPair = record A: TR; S: string; B: TR; end;
    var
      Dead: Int;
    constructor TR.Create(AN: Int);
    begin
      Self.N := AN;
      Self.S := 'x' + IntToStr(AN);
    end;
    destructor TR.Destroy;
    begin
      Dead := Dead + 1;
      raise Exception.Create('d' + IntToStr(Self.N));
    end;
    procedure One(K: Int);
    var
      I: Int;
      L: TList<TR>;
      St: TStack<TR>;
      Q: TQueue<TR>;
      D: TDictionary<string, TR>;
      O: TOrderedDictionary<string, TR>;
      E: TSet<TR>;
      P: TList<TPair>;
      R: TPair;
      M: TDictionary<TR, TR>;
    begin
      case K of
        0, 1: begin L := TList<TR>.Create(); for I := 0 to 4 do L.Add(TR.Create(I)); if K = 1 then L.Clear(); end;
        2, 3: begin St := TStack<TR>.Create(); for I := 0 to 4 do St.Push(TR.Create(I)); if K = 3 then St.Clear(); end;
        4, 5: begin Q := TQueue<TR>.Create(); for I := 0 to 4 do Q.Enqueue(TR.Create(I)); if K = 5 then Q.Clear(); end;
        6, 7: begin D := TDictionary<string, TR>.Create(); for I := 0 to 4 do D.Add('k' + IntToStr(I), TR.Create(I)); if K = 7 then D.Clear(); end;
        8: begin O := TOrderedDictionary<string, TR>.Create(); for I := 0 to 4 do O.Add('k' + IntToStr(I), TR.Create(I)); end;
        9, 10: begin E := TSet<TR>.Create(); for I := 0 to 4 do E.Include(TR.Create(I)); if K = 10 then E.Clear(); end;
        11: begin P := TList<TPair>.Create(); for I := 0 to 1 do begin R.A := TR.Create(I); R.S := IntToStr(I); R.B := TR.Create(I); P.Add(R); R.A := nil; R.B := nil; end; end;
        12: begin M := TDictionary<TR, TR>.Create(); for I := 0 to 2 do M.Add(TR.Create(I), TR.Create(I)); end;
      end;
    end;
    procedure Reuse;
    var L: TList<TR>;
    begin
      L := TList<TR>.Create();
      L.Add(TR.Create(1));
      L.Add(TR.Create(2));
      try L.Clear(); except on E: Exception do Write('cleared ', L.Count, ' '); end;
      L.Add(TR.Create(3));
      WriteLn(L[0].N, ' of ', L.Count);
    end;
    var K: Int;
    begin
      for K := 0 to 12 do
      begin
        Dead := 0;
        try One(K); WriteLn(K, ' no raise'); except on E: Exception do WriteLn(K, ' caught, ', Dead, ' gone'); end;
      end;
      try Reuse(); except on E: Exception do WriteLn('caught ', E.Message); end;
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '0 caught, 5 gone' + LE +
    '1 caught, 5 gone' + LE +
    '2 caught, 5 gone' + LE +
    '3 caught, 5 gone' + LE +
    '4 caught, 5 gone' + LE +
    '5 caught, 5 gone' + LE +
    '6 caught, 5 gone' + LE +
    '7 caught, 5 gone' + LE +
    '8 caught, 5 gone' + LE +
    '9 caught, 5 gone' + LE +
    '10 caught, 5 gone' + LE +
    '11 caught, 4 gone' + LE +
    '12 caught, 6 gone' + LE +
    'cleared 0 3 of 1' + LE +
    'caught d3' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ShrunkArrays;
const
  Src = '''
    program ArrShrink;
    uses SysUtils, Generics.Collections;
    type
      TKid = class
        N: Int;
        destructor Destroy; override;
      end;
      TOwner = class
        Items: array of TKid;
      end;
      TBad = class
        destructor Destroy; override;
      end;
    var
      Owner: TOwner;
      Gone: Int;
    destructor TKid.Destroy;
    begin
      Owner := nil;
    end;
    destructor TBad.Destroy;
    begin
      Gone := Gone + 1;
      raise Exception.Create('bad');
    end;
    { the dropped strings were released twice, which freed S }
    procedure Strings;
    var A: array of string; S, T, U: string; I: Int;
    begin
      S := 'shared ' + IntToStr(12345);
      SetLength(A, 6);
      for I := 0 to 5 do A[I] := S;
      SetLength(A, 1);
      A := nil;
      T := 'other  ' + IntToStr(67890);
      U := 'third  ' + IntToStr(11111);
      WriteLn(S, ', ', T, ', ', U);
    end;
    { the destructor of a dropped element frees the object the array is in }
    procedure OwnerGoes;
    var A, B: array of Int;
    begin
      Owner := TOwner.Create();
      SetLength(Owner.Items, 3);
      Owner.Items[2] := TKid.Create();
      SetLength(Owner.Items, 1);
      WriteLn('owner gone: ', Owner = nil);
      SetLength(A, 2); SetLength(B, 2);
      if Pointer(A) = Pointer(B) then WriteLn('one block handed out twice');
    end;
    { the length is the new one, also when a dropped element raises }
    procedure Raising;
    var A: array of TBad; I: Int;
    begin
      SetLength(A, 4);
      for I := 1 to 3 do A[I] := TBad.Create();
      Gone := 0;
      try SetLength(A, 1); except on E: Exception do WriteLn(E.Message, ' ', Gone, ' gone, length ', Length(A)); end;
    end;
    { the size in bytes wrapped, and a tiny block had this length }
    procedure Huge;
    var A: array of Int;
    begin
      try
        SetLength(A, High(Int64) div 4);
        WriteLn('length ', Length(A));
      except
        on E: EOutOfMemory do WriteLn('refused');
      end;
    end;
    procedure Many;
    var L: TList<TBad>; I: Int;
    begin
      L := TList<TBad>.Create();
      for I := 1 to 50000 do L.Add(TBad.Create());
    end;
    begin
      Strings();
      OwnerGoes();
      Raising();
      Huge();
      Gone := 0;
      try Many(); except on E: Exception do WriteLn(E.Message, ' ', Gone, ' gone'); end;
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'shared 12345, other  67890, third  11111' + LE +
    'owner gone: True' + LE +
    'bad 3 gone, length 1' + LE +
    'refused' + LE +
    'bad 50000 gone' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RaisedPlainObjects;
const
  Src = '''
    program NonEx;
    uses SysUtils, Async.Fibers, Async.Sync, Generics.Collections;
    type
      TOdd = class end;
      TR = class destructor Destroy; override; end;
    var Gone: Int;
    destructor TR.Destroy; begin Gone := Gone + 1; raise TOdd.Create(); end;
    procedure L; var A: TList<TR>; I: Int;
    begin A := TList<TR>.Create(); for I := 1 to 5 do A.Add(TR.Create()); end;
    procedure Sp(G: TTaskGroup); var C: TR;
    begin C := TR.Create(); G.Spawn(procedure begin if C = nil then WriteLn('?'); end); end;
    procedure F(Arg: Pointer); var G: TTaskGroup;
    begin
      G := TTaskGroup.Create(0); Sp(G); WriteLn(G.Wait(), ' ', G.FailMessage);
      G := TTaskGroup.Create(0); G.Spawn(procedure begin raise TOdd.Create(); end); WriteLn(G.Wait(), ' ', G.FailMessage);
    end;
    begin
      try L(); except on E: TObject do WriteLn(E.ClassName, ' ', Gone); end;
      SpawnFiber(@F, nil); RunScheduler();
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'TOdd 5' + LE + 'False TOdd' + LE + 'False TOdd' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_IndexedPropertyKeyedByReference;
const
  Src = '''
    program IdxKeys;
    type
      TKey = class N: Int; end;
      IKey = interface function N(): Int; end;
      TIKey = class(TObject, IKey) function N(): Int; end;
      TStore = class
        function GetO(K: TKey): Int;
        function GetI(const K: IKey): Int;
        function GetS(const K: IKey): string;
        property O[K: TKey]: Int read GetO;
        property I[const K: IKey]: Int read GetI;
        property S[const K: IKey]: string read GetS;
      end;
    function TIKey.N(): Int; begin Result := 3 end;
    function TStore.GetO(K: TKey): Int; begin Result := K.N end;
    function TStore.GetI(const K: IKey): Int; begin Result := K.N() end;
    function TStore.GetS(const K: IKey): string; begin Result := 'k' + IntToStr(K.N()) end;
    function MkKey(A: Int): TKey; begin Result := TKey.Create(); Result.N := A end;
    function MkI(): IKey; begin Result := TIKey.Create() end;
    var
      D: TStore;
      K: TKey;
      IK: IKey;
    begin
      D := TStore.Create();
      K := TKey.Create();
      K.N := 4;
      IK := TIKey.Create();
      WriteLn(D.O[K]);
      WriteLn(D.O[MkKey(5)]);
      WriteLn(D.I[IK]);
      WriteLn(D.I[MkI()]);
      WriteLn(D.I[TIKey.Create() as IKey]);
      WriteLn(D.S[MkI()]);
      WriteLn(D.O[MkKey(6)] + D.I[MkI()])
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '4' + LE +
    '5' + LE +
    '3' + LE +
    '3' + LE +
    '3' + LE +
    'k3' + LE +
    '9' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_EpilogueReleaseRaises;
const
  Src = '''
    program EpiRaise;
    uses SysUtils;
    type
      TKid = class Id: Int; Boom: Boolean; destructor Destroy; override; end;
      IThing = interface function Id(): Int; end;
      TThing = class(TObject, IThing) function Id(): Int; end;
      TRec = record A, B: TKid; S: string; end;
    var Live: Int;
    destructor TKid.Destroy; begin Dec(Live); if Boom then raise Exception.Create('kid ' + IntToStr(Id)); inherited Destroy() end;
    function TThing.Id(): Int; begin Result := 7 end;
    function K(AId: Int; ABoom: Boolean): TKid; begin Result := TKid.Create(); Result.Id := AId; Result.Boom := ABoom; Inc(Live) end;
    procedure Run(C: Int; P: string);
    var
      O1, O2, O3: TKid;
      R: TRec;
      S: string;
      A: array of TKid;
      St: array[0..1] of TKid;
      I: IThing;
      F: reference to function: Int;
    begin
      S := 'x' + IntToStr(C) + P;
      I := TThing.Create();
      case C of
      1: begin O1 := K(1, False); O2 := K(2, True); O3 := K(3, False) end;
      2: begin R.A := K(1, True); R.B := K(2, False); R.S := S end;
      3: begin O1 := K(1, True); O2 := K(2, True) end;
      4: begin SetLength(A, 2); A[0] := K(1, True); A[1] := K(2, False); O3 := K(3, False) end;
      5: begin St[0] := K(1, False); St[1] := K(2, True); O1 := K(3, False);
           F := function: Int begin Result := Length(S) + O1.Id end end;
      end;
    end;
    var C: Int;
    begin
      for C := 1 to 5 do
        try Run(C, 'p' + IntToStr(C)); WriteLn(C, ' no raise live=', Live)
        except on E: Exception do WriteLn(C, ' caught ', E.Message, ' live=', Live) end;
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '1 caught kid 2 live=0' + LE +
    '2 caught kid 1 live=0' + LE +
    '3 caught kid 2 live=0' + LE +
    '4 caught kid 1 live=0' + LE +
    '5 caught kid 2 live=0' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ResultsOfProceduralValues;
const
  Src = '''
    program StaPv;
    uses SysUtils;
    type
      TSta = array[0..3] of string;
      TBits = array[0..5] of Int;
      TArr = array of string;
      TF = function(N: Int): TSta;
      TG = reference to function(N: Int): TBits;
      TOb = function(N: Int): TObject;
      TA = function(N: Int): TArr;
      TRO = reference to function(N: Int): TObject;
      TH = class F: TF; G: TG; O: TOb; A: TA; R: TRO; end;
    function Mk(N: Int): TSta; begin Result[0] := 'a'; Result[3] := Result[0] + 'b'; end;
    function MkO(N: Int): TObject; begin Result := TObject.Create(); end;
    function MkA(N: Int): TArr; begin SetLength(Result, 2); Result[1] := IntToStr(N); end;
    type TMk = reference to function: TG;
    procedure Go;
    var F: TF; G: TG; X: TSta; Y: TBits; H: TH; K: TMk; O: TOb; A: TA; R: TRO;
    begin
      F := @Mk; G := function(N: Int): TBits begin Result[5] := N; end;
      H := TH.Create(); H.F := F; H.G := G;
      O := @MkO; A := @MkA; R := function(N: Int): TObject begin Result := MkO(N); end;
      H.O := O; H.A := A; H.R := R;
      X := F(1); WriteLn(X[0], X[3]);
      Y := G(2); WriteLn(Y[5]);
      X := H.F(1); WriteLn(X[0], X[3]);
      Y := H.G(3); WriteLn(Y[5]);
      F(1); G(1); H.F(1); H.G(1); H.O(1); O(1); H.A(1); A(1); H.R(1); R(1);
      K := function: TG begin Result := H.G; end;
      Y := K()(9); WriteLn(Y[5]);
    end;
    begin Go(); end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'aab' + LE +
    '2' + LE +
    'aab' + LE +
    '3' + LE +
    '9' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ManyArgumentsAndAggregateResult;
const
  Src = '''
    program Many2;
    uses ClassicPascalTypes;
    type
      TSm = record A, B: Int; end;
      TFl = record X, Y: Double; end;
      TFn = reference to function: Int;
      TM = class
        K: Int;
        function Sm(A, B, C, D, E, F, G: Int): TSm; virtual;
        function Fl(A, B, C, D, E, F, G: Int; H: Double): TFl;
        function Fn(A, B, C, D, E, F, G: Int; const S: string): TFn;
        function Own(A, B, C, D, E, F, G: Int): TSm;
      end;
      TD = class(TM) function Sm(A, B, C, D, E, F, G: Int): TSm; override; end;
      TV = record K: Int; function Sm(A, B, C, D, E, F, G: Int): TSm; end;
    function TM.Sm(A, B, C, D, E, F, G: Int): TSm; begin Result.A := A + B * 10 + C * 100; Result.B := F + G * 10 + Self.K; end;
    function TD.Sm(A, B, C, D, E, F, G: Int): TSm; begin Result := inherited Sm(A, B, C, D, E, F, G); Result.A := Result.A + 5000; end;
    function TM.Fl(A, B, C, D, E, F, G: Int; H: Double): TFl; begin Result.X := A + G; Result.Y := H + F; end;
    function TM.Fn(A, B, C, D, E, F, G: Int; const S: string): TFn;
    begin Result := function: Int begin Result := A + G * 10 + Length(S) * 100 + Self.K; end; end;
    function TM.Own(A, B, C, D, E, F, G: Int): TSm; begin Result := Sm(A, B, C, D, E, F, G); end;
    function TV.Sm(A, B, C, D, E, F, G: Int): TSm; begin Result.A := A; Result.B := G + Self.K; end;
    function MkV(): TV; begin Result.K := 70; end;
    var M: TM; R: TSm; L: TFl; N: TFn; V: TV; H: string;
    begin
      M := TD.Create(); M.K := 1000; V.K := 50; H := 'ab';
      R := M.Sm(1,2,3,4,5,6,7); WriteLn(R.A, ' ', R.B);
      R := M.Own(1,2,3,4,5,6,7); WriteLn(R.A, ' ', R.B);
      R := V.Sm(1,2,3,4,5,6,7); WriteLn(R.A, ' ', R.B);
      R := MkV().Sm(1,2,3,4,5,6,7); WriteLn(R.A, ' ', R.B);
      L := M.Fl(1,2,3,4,5,6,7,1.5); WriteLn(L.X:0:1, ' ', L.Y:0:1);
      N := M.Fn(1,2,3,4,5,6,7,H + 'c'); WriteLn(N());
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '5321 1076' + LE +
    '5321 1076' + LE +
    '1 57' + LE +
    '1 77' + LE +
    '8.0 7.5' + LE +
    '1371' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ManyArgumentsAndDiscardedResult;
const
  Src = '''
    program Disc;
    type
      IFoo = interface function V: Int; end;
      TBig = record A, B, C: Int; S: string; end;
      TM = class(TObject, IFoo)
        K: Int;
        function V: Int;
        function B5(A, B, C, D, E: Int): TBig;
        function B7(A, B, C, D, E, F, G: Int; const S: string): TBig; virtual;
        function I5(A, B, C, D, E: Int): IFoo;
        function I7(A, B, C, D, E, F, G: Int; const S: string): IFoo;
        procedure Inner;
      end;
    var Log: string;
    function TM.V: Int; begin Result := Self.K; end;
    function TM.B5(A, B, C, D, E: Int): TBig; begin Self.K := Self.K + E; Result.A := 1; Result.S := Log; end;
    function TM.B7(A, B, C, D, E, F, G: Int; const S: string): TBig; begin Self.K := Self.K + G * 10 + F; Result.C := 1; Result.S := S + 'z'; end;
    function TM.I5(A, B, C, D, E: Int): IFoo; begin Self.K := Self.K + E; Result := Self; end;
    function TM.I7(A, B, C, D, E, F, G: Int; const S: string): IFoo; begin Self.K := Self.K + Length(S) * 100 + G; Result := Self; end;
    procedure TM.Inner; var A, B: Int; begin A := 7; B := 8; B7(1,2,3,4,5,6,7,'in'); I7(1,2,3,4,5,6,7,'in'); B5(1,2,3,4,5); I5(1,2,3,4,5); WriteLn(A, B, ' ', Self.K); end;
    procedure Go;
    var M: TM; A, B, C: Int; H: string;
    begin
      A := 11; B := 22; C := 33; H := 'q'; Log := 'l' + H;
      M := TM.Create();
      M.B5(1,2,3,4,5); WriteLn(M.K, ' ', A, B, C);
      M.B7(1,2,3,4,5,6,7,H + 'w'); WriteLn(M.K, ' ', A, B, C);
      M.I5(1,2,3,4,5); WriteLn(M.K, ' ', A, B, C);
      M.I7(1,2,3,4,5,6,7,H + 'w'); WriteLn(M.K, ' ', A, B, C);
      M.Inner(); WriteLn(M.K, ' ', A, B, C, H);
    end;
    begin Go(); end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '5 112233' + LE +
    '81 112233' + LE +
    '86 112233' + LE +
    '293 112233' + LE +
    '78 586' + LE +
    '586 112233q' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_FloatResultOfOwnedReceiver;
const
  Src = '''
    program FltRecv;
    uses ClassicPascalTypes;
    type
      IFl = interface function F(A: Double): Double; end;
      TM = class(TObject, IFl)
        N: Double; G: Int;
        destructor Destroy; override;
        function F(A: Double): Double;
        function S(A: Double): Single;
      end;
    var Acc: Double;
    destructor TM.Destroy; begin Acc := Acc * 3.5 + Self.N; Self.N := Acc / 7.0; end;
    function TM.F(A: Double): Double; begin Result := A * 2.0; end;
    function TM.S(A: Double): Single; begin Result := A * 2.0; end;
    function MkM(): TM; begin Result := TM.Create(); Result.N := 1.25; end;
    function MkI(): IFl; begin Result := TM.Create(); end;
    function Fa(O: TM; A: Double): Double; begin Result := A + 0.5; end;
    begin
      Acc := 9.0;
      WriteLn(MkM().F(21.0):0:2);
      WriteLn(MkM().S(21.0):0:2);
      WriteLn(MkI().F(21.0):0:2);
      WriteLn(Fa(MkM(), 41.5):0:2);
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '42.00' + LE +
    '42.00' + LE +
    '42.00' + LE +
    '42.00' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_StackParametersDeepInFrame;
const
  Src = '''
    program Deep;
    type
      TB = record X: array[0..39] of Int; end;
    var G: Int;
    function F(A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22,
      A23, A24, A25, A26, A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44: Int): Int;
    begin Result := A0 + A44 * 2 + A35 * 1000 + A20 * 100000; end;
    function H(A, B, C: Int; const S: string; R1, R2, R3, R4, R5, R6, R7, R8: TB; Z: Int): Int;
    var Pad: array[0..99] of Int;
    begin
      Pad[0] := 1;
      Result := R1.X[0] + R5.X[1] * 10 + R8.X[39] * 100 + Z * 1000 + Length(S);
    end;
    var R: TB; I: Int;
    begin
      for I := 0 to 39 do R.X[I] := I + 1;
      WriteLn(F(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
        23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44));
      WriteLn(H(1, 2, 3, 'x', R, R, R, R, R, R, R, R, 7));
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '2035088' + LE +
    '11022' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_FatArgumentsOfIndirectCalls;
const
  Src = '''
    program FatNil;
    type TFn = reference to function: Int;
      TMeth = function: Int of object;
      TO1 = class N: Int; function V: Int; end;
      TPF = function(A: Int; P: TFn; const S: string): Int;
      TPM = function(M: TMeth; B: Int): Int;
      IM = interface function C(P: TFn): Int; function E(M: TMeth; B: Int): Int; end;
      TM = class(TObject, IM) F: TFn; function C(P: TFn): Int; function E(M: TMeth; B: Int): Int; end;
    function TO1.V: Int; begin Result := Self.N; end;
    function TM.C(P: TFn): Int; begin if Assigned(P) then Result := P() else Result := -1; end;
    function TM.E(M: TMeth; B: Int): Int; begin if Assigned(M) then Result := M() + B else Result := -2; end;
    function PF1(A: Int; P: TFn; const S: string): Int; begin if Assigned(P) then Result := A + P() + Length(S) else Result := -1; end;
    function PM1(M: TMeth; B: Int): Int; begin if Assigned(M) then Result := M() + B else Result := -2; end;
    function Seven: Int; begin Result := 7; end;
    function MkFn(N: Int): TFn; begin Result := function: Int begin Result := N; end; end;
    function MkO(N: Int): TO1; begin Result := TO1.Create(); Result.N := N; end;
    procedure Go;
    var I: IM; T: TM; O: TO1; PF: TPF; PM: TPM; D: array[0..1] of TFn; H: string;
    begin
      T := TM.Create(); I := T; O := MkO(5); PF := @PF1; PM := @PM1; D[1] := MkFn(20); T.F := D[1]; H := 'x';
      WriteLn(I.C(nil), ' ', I.C(D[1]), ' ', I.C(T.F), ' ', I.C(MkFn(3)), ' ', I.C(function: Int begin Result := O.N; end));
      WriteLn(I.E(nil, 1), ' ', I.E(@O.V, 1));
      WriteLn(PF(1, nil, H), ' ', PF(1, D[1], H + 'y'), ' ', PF(1, MkFn(3), H + 'y'));
      WriteLn(PM(nil, 1), ' ', PM(@O.V, MkO(9).V()));
    end;
    begin Go(); end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '-1 20 20 3 5' + LE +
    '-2 6' + LE +
    '-1 23 6' + LE +
    '-2 14' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RecordMethodReturningInterface;
const
  Src = '''
    program p5;
    type IFoo = interface function V: Int; end;
      TR = class(TObject, IFoo) N: Int; function V: Int; end;
      TV = record K: Int; function R: IFoo; function R7(A, B, C, D, E, F, G: Int): IFoo; end;
    function TR.V: Int; begin Result := Self.N; end;
    function TV.R: IFoo; var T: TR; begin T := TR.Create(); T.N := Self.K; Result := T; end;
    function TV.R7(A, B, C, D, E, F, G: Int): IFoo; var T: TR; begin T := TR.Create(); T.N := Self.K + G; Result := T; end;
    procedure P(var W: TV); var I: IFoo; begin I := W.R(); WriteLn('var ', I.V()); I := W.R7(1,2,3,4,5,6,7); WriteLn('var7 ', I.V()); end;
    var G: TV;
    procedure Go;
    var V: TV; I: IFoo;
    begin
      V.K := 77; G.K := 66;
      I := V.R(); WriteLn(I.V());
      I := V.R7(1,2,3,4,5,6,7); WriteLn(I.V());
      I := G.R(); WriteLn(I.V());
      P(V);
    end;
    begin Go(); end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '77' + LE +
    '84' + LE +
    '66' + LE +
    'var 77' + LE +
    'var7 84' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_MethodPointerFromProceduralCall;
const
  Src = '''
    program p6;
    type T = class N: Int; function V: Int; end;
      TMp = function: Int of object;
      TH = class X: TMp; end;
      TPF = function(A: Int): TMp;
      TK = class F: TPF; function M(A: Int): TMp; static function S(A: Int): TMp; end;
    function T.V: Int; begin Result := Self.N; end;
    var O: T;
    function F(A: Int): TMp; begin O.N := A; Result := @O.V; end;
    function TK.M(A: Int): TMp; begin Result := F(A); end;
    static function TK.S(A: Int): TMp; begin Result := F(A); end;
    procedure Go;
    var X: TMp; H: TH; D: array of TMp; K: TK; P: TPF; N: Int;
    begin
      O := T.Create(); K := TK.Create(); H := TH.Create(); SetLength(D, 2);
      X := F(1); WriteLn(X());
      K.F := @F;
      X := K.M(2); WriteLn(X());
      X := TK.S(3); WriteLn(X());
      P := @F; N := 6;
      X := P(N); WriteLn(X());
    X := P(4); WriteLn(X());
    X := K.F(5); WriteLn(X());
      F(1); K.M(1); TK.S(1); 
    P(1);
    K.F(1);
    H.X := F(7); WriteLn(H.X());
    D[1] := K.M(8); X := D[1]; WriteLn(X());
    end;
    begin Go(); end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', '1' + LE +
    '2' + LE +
    '3' + LE +
    '6' + LE +
    '4' + LE +
    '5' + LE +
    '7' + LE +
    '8' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ResultsAndRaisingReleases;
const
  Head = '''
    program ResMx;
    uses SysUtils;
    type
      IFoo = interface function V: Int; end;
      TR = class(TObject, IFoo)
        N: Int;
        constructor Create(AN: Int);
        destructor Destroy; override;
        function V: Int;
      end;
      TArr = array of TR;
      TRec = record A, B: TR; S: string; C: TR; end;
      TProc = reference to procedure;
      TSta = array[0..1] of TR;
    var Born, Died, RaiseN: Int; Bang: Boolean;
    constructor TR.Create(AN: Int); begin Self.N := AN; Born := Born + 1; end;
    destructor TR.Destroy;
    begin
      Died := Died + 1;
      if (RaiseN <> 0) and (Self.N = RaiseN) then raise Exception.Create('d1');
    end;
    function TR.V: Int; begin Result := Self.N; end;
    procedure Boom; begin if Bang then begin Bang := False; raise Exception.Create('d1'); end; end;
    function MkRec(N: Int): TRec;
    begin Result.A := TR.Create(N); Result.B := TR.Create(N + 1); Result.S := 's' + IntToStr(N); Result.C := TR.Create(N + 2); end;
    function MkArr(N: Int): TArr;
    begin SetLength(Result, 2); Result[0] := TR.Create(N); Result[1] := TR.Create(N + 1); end;

    ''';
  { $N names the kind of result, $T is its type and $B a body that builds one }
  Kind = '''
    type
      TB$N = class(TR) function V$N(O: TR): $T; virtual; end;
      I$N = interface
        function I$N(O: TR): $T;
        function N$N(): $T;
      end;
      TM$N = class(TB$N, I$N)
        function V$N(O: TR): $T; override;
        function I$N(O: TR): $T;
        function N$N(): $T;
        property L$N: $T read N$N;
        function W$N(A, B, C, D, E, F: Int; O: TR): $T;
        static function S$N(O: TR): $T;
        procedure P$N;
      end;
      TQ$N = record
        A: TR; S: string; B: TR;
        function R$N(O: TR): $T;
      end;
      TF$N = function(O: TR): $T;
      TC$N = reference to function(O: TR): $T;
      TH$N = class P: TF$N; C: TC$N; end;
    var M$N: TM$N; J$N: I$N;
    function F$N(O: TR): $T; $B
    function G$N(A, B, C, D, E, F: Int; O: TR): $T; $B
    function Q$N(const R: TRec): $T; $B
    function TB$N.V$N(O: TR): $T; $B
    function TM$N.V$N(O: TR): $T; $B
    function TM$N.I$N(O: TR): $T; $B
    function TM$N.N$N(): $T; $B
    function TM$N.W$N(A, B, C, D, E, F: Int; O: TR): $T; $B
    static function TM$N.S$N(O: TR): $T; $B
    function TQ$N.R$N(O: TR): $T; $B
    procedure TM$N.P$N; var X: $T; begin X := inherited V$N(TR.Create(1)); end;
    function MkM$N(N: Int): TM$N; begin Result := TM$N.Create(N); end;
    function MkI$N(N: Int): I$N; begin Result := TM$N.Create(N); end;
    function MkQ$N(N: Int): TQ$N; begin Result.A := TR.Create(N); Result.S := 's' + IntToStr(N); Result.B := TR.Create(N + 1); end;
    function Eat$N(const X: $T): Int; begin Result := 1; end;
    { a large local: the slots of the temporaries are far from the frame's base }
    procedure Far$N(K: Int);
    var Pad: array[0..79] of Int; X: $T;
    begin
      Pad[0] := 1;
      case K of
        37: Pad[1] := Eat$N(F$N(TR.Create(1)));
        38: X := MkM$N(1).L$N;
        39: Pad[1] := Eat$N(MkM$N(1).L$N);
      end;
    end;
    procedure Go$N(K: Int);
    var X: $T; PF: TF$N; PC: TC$N; H: TH$N;
    begin
      PF := @F$N; PC := function(O: TR): $T begin Result := F$N(nil); end;
      H := TH$N.Create(); H.P := PF; H.C := PC;
      case K of
        0: X := F$N(TR.Create(1));
        18: F$N(TR.Create(1));
        1: X := G$N(1, 2, 3, 4, 5, 6, TR.Create(1));
        19: G$N(1, 2, 3, 4, 5, 6, TR.Create(1));
        2: X := Q$N(MkRec(1));
        20: Q$N(MkRec(1));
        3: X := M$N.V$N(TR.Create(1));
        21: M$N.V$N(TR.Create(1));
        4: X := M$N.W$N(1, 2, 3, 4, 5, 6, TR.Create(1));
        22: M$N.W$N(1, 2, 3, 4, 5, 6, TR.Create(1));
        5: X := TM$N.S$N(TR.Create(1));
        23: TM$N.S$N(TR.Create(1));
        6: X := J$N.I$N(TR.Create(1));
        24: J$N.I$N(TR.Create(1));
        7: X := PF(TR.Create(1));
        25: PF(TR.Create(1));
        8: X := PC(TR.Create(1));
        26: PC(TR.Create(1));
        9: X := H.P(TR.Create(1));
        27: H.P(TR.Create(1));
        10: X := H.C(TR.Create(1));
        28: H.C(TR.Create(1));
        11: X := MkM$N(1).N$N();
        29: MkM$N(1).N$N();
        12: X := MkM$N(20).V$N(TR.Create(1));
        30: MkM$N(20).V$N(TR.Create(1));
        13: X := MkI$N(1).N$N();
        31: MkI$N(1).N$N();
        14: X := MkI$N(20).I$N(TR.Create(1));
        32: MkI$N(20).I$N(TR.Create(1));
        15: X := TM$N.Create(1).N$N();
        33: TM$N.Create(1).N$N();
        16: X := MkQ$N(1).R$N(TR.Create(20));
        34: MkQ$N(1).R$N(TR.Create(20));
        17: X := MkQ$N(20).R$N(TR.Create(1));
        35: MkQ$N(20).R$N(TR.Create(1));
        36: M$N.P$N();
      else
        Far$N(K);
      end;
    end;

    ''';
  One = '''
        M$N := TM$N.Create(900); J$N := M$N;
        for M := 0 to 2 do
          for K := 0 to 39 do
          begin
            Born := 0; Died := 0; RaiseN := 0; Bang := False;
            if M = 1 then RaiseN := 1;
            if M = 2 then Bang := True;
            Raised := False;
            try Go$N(K); except on E: Exception do Raised := E.Message = 'd1'; end;
            if Raised <> (M > 0) then WriteLn('$N ', M, ' ', K, ': raised ', Raised);
            if Born <> Died then WriteLn('$N ', M, ' ', K, ': ', Born - Died, ' left');
          end;
        RaiseN := 0; J$N := nil; M$N := nil;

    ''';
  Names: array[0..6] of string = ('Str', 'Obj', 'Itf', 'Arr', 'Rec', 'Clo', 'Sta');
  Types: array[0..6] of string = ('string', 'TR', 'IFoo', 'TArr', 'TRec',
    'TProc', 'TSta');
  Bodies: array[0..6] of string = (
    'begin Result := ''r'' + IntToStr(Born); Boom(); end;',
    'begin Result := TR.Create(50); Boom(); end;',
    'begin Result := TR.Create(50); Boom(); end;',
    'begin Result := MkArr(50); Boom(); end;',
    'begin Result := MkRec(50); Boom(); end;',
    'var X: TR; begin X := TR.Create(50); Result := procedure begin if X = nil then Halt(1); end; Boom(); end;',
    'begin Result[0] := TR.Create(50); Result[1] := TR.Create(51); Boom(); end;');

  function Fill(const ASrc: string; AKind: Int): string;
  begin
    Result := ReplaceAll(ASrc, '$N', Names[AKind]);
    Result := ReplaceAll(Result, '$T', Types[AKind]);
    Result := ReplaceAll(Result, '$B', Bodies[AKind]);
  end;

var
  Src, Main, Output: string;
  ExitCode, I: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := Head;
  Main := '';
  for I := 0 to High(Names) do
  begin
    Src := Src + Fill(Kind, I) + LE;
    Main := Main + Fill(One, I) + LE;
  end;
  Src := Src + 'var M, K: Int; Raised: Boolean;' + LE + 'begin' + LE + Main +
    '  WriteLn(''done'');' + LE + 'end.';
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'done' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_RecordReceiverOfRaisingCall;
const
  Src = '''
    program Chain;
    uses SysUtils;
    type
      TT = class S: string; destructor Destroy; override; end;
      TRM = record
        A, B: TT; S: string;
        function Next(N: Int): TRM;
        function Sum(N: Int): Int;
        procedure Go(N: Int);
      end;
      TH = class F: array of TRM; G: array[0..2] of TRM; end;
    var Live: Int;
    destructor TT.Destroy; begin Live := Live - 1; end;
    procedure Bang(N: Int); begin if N = 1 then raise Exception.Create('x'); end;
    function MkT(N: Int): TT; begin Result := TT.Create(); Result.S := 't' + IntToStr(N); Live := Live + 1; end;
    function Mk(N: Int): TRM; begin Result.A := MkT(N); Result.B := MkT(N); Result.S := 'q' + IntToStr(N); Bang(N); end;
    function TRM.Next(N: Int): TRM; begin Result.A := MkT(N); Result.B := MkT(N); Result.S := Self.S + 'n'; Bang(N); end;
    function TRM.Sum(N: Int): Int; begin Result := N; Bang(N); end;
    procedure TRM.Go(N: Int); begin Bang(N); end;
    function Arg(N: Int): Int; begin Result := N; Bang(N); end;
    procedure Run(K: Int);
    var R: TRM; J: Int; H: TH;
    begin
      H := TH.Create(); SetLength(H.F, 3); J := 1;
      case K of
        0: R := Mk(10).Next(1);
        1: J := Mk(10).Sum(1);
        2: Mk(10).Go(1);
        3: R := Mk(10).Next(20).Next(1);
        4: J := Mk(10).Next(20).Sum(1);
        5: R := Mk(10).Next(Arg(1));
        6: J := Mk(10).Sum(Arg(1));
        7: Mk(10).Next(1);
        8: begin H.F[J] := Mk(5); H.F[J] := Mk(1); end;
        9: begin H.G[J] := Mk(5); H.G[J] := Mk(1); end;
      end;
    end;
    var K: Int;
    begin
      for K := 0 to 9 do
      begin
        try Run(K); WriteLn(K, ' did not raise'); except on E: Exception do; end;
        if Live <> 0 then begin WriteLn(K, ': ', Live, ' left'); Live := 0; end;
      end;
      WriteLn('done');
    end.
    ''';
var
  Output: string;
  ExitCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run',
    CompileAndRunWithRTLDebugOn(beNative, Src, Output, ExitCode, True));
  AssertEquals('exit 0 (output: ' + Output + ')', 0, ExitCode);
  AssertEquals('stdout', 'done' + LE, Output);
end;

procedure TE2ELeakCheckTests.TestDebug_ProgramGlobals_ReleasedInDeclarationOrder;
begin
  AssertLeakFreeOnAll('''
    program ReleaseOrder;
    type
      II = interface function Id(): Int; end;
      T = class(TObject, II)
        N: Int;
        static var SA: array[0..1] of T;
        static var SO: T;
        static var SS: string;
        function Id(): Int;
        destructor Destroy; override;
      end;
      TR = record O: T; end;
      TRf = reference to procedure;
    function T.Id(): Int; begin Result := N; end;
    destructor T.Destroy; begin Write('~', N, ' '); end;
    function Mk(N: Int): T; begin Result := T.Create(); Result.N := N; end;
    function Cap(O: T): TRf; begin Result := procedure() begin Write(O.N) end; end;
    var
      A: T; S: string; C: array of T; D: II;
      [Weak] W: T;
      [Weak] WI: II;
      [Unretained] U: T;
      E: TR; R: TRf; F: array[0..1] of T; Z: T;
    begin
      A := Mk(1); S := 'a'; S := S + 'b'; SetLength(C, 1); C[0] := Mk(3); D := Mk(4); E.O := Mk(5); R := Cap(Mk(6)); F[0] := Mk(7); F[1] := Mk(8); Z := Mk(9);
      W := Z; WI := D; U := Z;
      T.SA[0] := Mk(10); T.SA[1] := Mk(11); T.SO := Mk(12); T.SS := S + 'c';
    end.
    ''', '~1 ~3 ~4 ~5 ~6 ~7 ~8 ~9 ~10 ~11 ~12 ');
end;

initialization
  RegisterTest(TE2ELeakCheckTests);

end.
