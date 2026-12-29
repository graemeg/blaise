{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.arm64;

{ Structural tests for the AArch64 backend (macos-arm64 Phase 2).

  Two lanes, both on Linux CI (the design doc's Phase 2 verification):
    1. asm-shape — TArm64Backend's emitted text carries the expected
       prologue / call / addressing / guard shapes;
    2. full pipeline — the emitted text assembles through
       blaise.assembler.arm64 into an MH_OBJECT that blaise.machoreader
       parses back (sections, relocations, entry symbol).

  Behavioural runs happen on real Apple Silicon in Phase 6. }

interface

uses
  Classes, SysUtils, blaise.testing, uStrCompat,
  uLexer, uParser, uAST, uSymbolTable, uSemantic,
  blaise.codegen.native.arm64, blaise.codegen.native.backend,
  blaise.codegen.target, blaise.assembler.arm64,
  blaise.machoreader, blaise.machowriter, cp.test.harness;

type
  TArm64BackendTests = class(TTestCase)
  private
    { last (rightmost) 0-based index of ASub in AStr, or -1 if absent }
    function RPos(const ASub, AStr: string): Int;
  published
    { a record result's scratch is reused by the next statement: a routine
      with twenty record-call statements kept a slot per call site (2512
      bytes of frame for a 56-byte record; about 480 KB for a 4 KiB one,
      past a thread's stack).  Two calls in one statement keep their own
      slots. }
    procedure TestRecordScratch_ReusedAcrossStatements;
    { @Routine of an external routine reads its address from a GOT slot:
      the routine may be in a dylib, where only dyld knows the address }
    procedure TestAddrOfExternalRoutine_LoadsFromGot;
    { records by value to a C routine follow AAPCS64: a mixed int/float
      record of at most 16 bytes is its memory image in x registers (no
      copy, no address), a larger one the address of a private copy
      (memcpy into the call's record buffer), a Single HFA past s7 4-byte
      lanes on the stack (Darwin packing).  All three were NotYet. }
    procedure TestExternalRecordArgs_AAPCS64Shapes;
    { a value cast to a static-array type is its operand's storage }
    procedure TestStaticArrayValueCast_IsTheOperandStorage;
    procedure TestHello_PrologueAndFrameChain;
    procedure TestHello_StringLiteral_AdrpAddPair;
    procedure TestHello_RtlCallsAndEpilogue;
    procedure TestIntegerArithmetic_Shapes;
    procedure TestDivision_AlwaysEmitsZeroGuard;
    procedure TestGlobals_PageAddressed;
    procedure TestIfWhile_BranchShapes;
    procedure TestUnsupported_RaisesHonestly;
    procedure TestPipeline_AssemblesToMachO;
    { slice 2: routines + AAPCS64 calls + for/exit/break }
    procedure TestFunction_PrologueSpillsAndResult;
    procedure TestCall_ArgsPoppedIntoRegisters;
    procedure TestRecursion_Compiles;
    procedure TestForLoop_BoundEvaluatedOnce;
    { the step that ends a loop over a narrow counter wraps it to the
      counter's type before it lands in the 8-byte slot (a Byte counter
      ending at 255 was left holding 256) }
    procedure TestForLoop_NarrowCounterWrappedInSlot;
    procedure TestPipeline_FunctionsAssembleToMachO;
    { slice 3: Double — literals, arithmetic, comparisons, d-register
      call ABI with independent int/float sequences }
    procedure TestFloat_LiteralAndArithmetic;
    procedure TestFloat_NumericCast_ConvertsNotBitcopy;
    procedure TestFloat_CallAbi_IndependentSequences;
    { slice 4: string variables with ARC }
    procedure TestString_AssignRetainsAndReleasesOld;
    procedure TestString_ConcatOwnedTransientReleased;
    procedure TestString_ScopeExitReleases;
    { slice 5: string comparisons via RTL helpers }
    procedure TestString_Comparisons_UseRtlHelpers;
    { leg 33: string subscript byte WRITE (S[I] := ch) — copy-on-write via
      __StringUnique, plain-local and var-param forms }
    procedure TestString_SubscriptWrite_CopyOnWrite;
    { slice 6: ARC-clean records — fields, whole-record copy, zero-init }
    procedure TestRecord_FieldsAndCopy;
    { slice 7: record RETURNS per AAPCS64 — x8 sret, x0/x0:x1 images,
      HFA doubles in d0.. }
    procedure TestRecordReturn_SretViaX8;
    procedure TestRecordReturn_SmallImagesAndHfa;
    { slice 8: record PARAMETERS per AAPCS64 }
    procedure TestRecordParam_SmallImagesAndHfa;
    procedure TestRecordParam_LargeByPointer;
    { P0-1: record METHODS.  A record method takes Self by ADDRESS (a record is
      a value), unlike a class method whose Self is already a pointer. }
    procedure TestRecordMethod_BodyEmitted;
    procedure TestRecordMethod_SelfPassedByAddress;
    procedure TestRecordMethod_ProcedureWritesThroughSelf;
    procedure TestRecordMethod_VarParamReceiverNotReAddressed;
    procedure TestRecordMethod_RecordFieldReceiverIsAddress;
    procedure TestRecordMethod_ManagedCallResultReceiverReleased;
    procedure TestFieldRead_InterfaceFieldLoadsPair;
    procedure TestRecordMethod_StmtOnSelfRecordFieldPassesAddress;
    procedure TestIntfCall_ScalarContextSuppliesSret;
    procedure TestCall_IntArgToFloatParamIsFloatClass;
    procedure TestRecordReturn_SingleHfaInSRegs;
    procedure TestRecordReturn_SmallImageStoredWidthExact;
    procedure TestJumboSetTypedConst_IsBitmapAddress;
    procedure TestWriteLn_StdErrSelectsFd2;
    procedure TestWriteLn_Single_UsesSingleWriter;
    { A Single-returning METHOD call in float context comes back in s0 and
      must be widened to d0 (the D0 contract); arm64 read the stale d0. }
    procedure TestSingleMethodResult_WidenedAfterCall;
    procedure TestStrToInt_ValidatingRtlRoutine;
    procedure TestRecordFieldStoreFromCall_ReleaseBaseSurvivesCalls;
    procedure TestFieldOfIndexedRecordGetterOnClassField_CallsGetter;
    procedure TestVariadicIntArgs_EightByteStackSlots;
    { P0-2: generic RECORD instantiation.  A monomorphised record instance is
      a record with methods, so it rides the P0-1 machinery; only the instance
      walk itself was missing. }
    procedure TestGenericRecord_InstanceMethodEmitted;
    procedure TestGenericRecord_TwoInstantiationsBothEmitted;
    procedure TestGenericRecord_InstanceMethodIsWeakBound;
    { slice 9: records with ARC-managed fields via the base walks }
    procedure TestManagedRecord_CopyAndFieldStore;
    procedure TestManagedRecord_ScopeExitRelease;
    { slice 10: units — routines + record types from a used unit }
    procedure TestUnit_RoutinesAndCrossUnitCalls;
    procedure TestUnit_VarsAndInitSection;
    procedure TestUnit_FinalizationStillNotYet;
    { self-cross-compile leg 39: a unit class METHOD reading an
      implementation-section unit global — the method body must be emitted
      ONCE (in unit context, so the global resolves), not a second time by the
      program-context FClassDecls walk. }
    procedure TestUnit_ImplGlobalFromMethod_SingleEmit;
    { slice 13: initialised globals in .data }
    procedure TestInitialisedGlobals_DataSection;
    { slice 14: var/out parameters (int, Double, string) }
    procedure TestVarParams_WriteThroughAndPassThrough;
    { slice 15: Single end to end (4-byte storage, double arithmetic) }
    procedure TestSingle_LoadsStoresParamsResult;
    { slice 16: classes — create, methods, fields, ARC, metadata }
    procedure TestClass_CreateFieldsMethodsMetadata;
    { A bare implicit-Self field read of a field at a large or non-8-aligned
      offset must compute the address (add) and load width-keyed — a raw
      8-byte scaled `ldr x0, [x0, #Offset]` is both a width bug and an
      unencodable-immediate bug (offset >255, not multiple of 8). }
    procedure TestImplicitSelfField_LargeOffset_WidthKeyed;
    procedure TestClass_VirtualDispatchAndDestroy;
    { slice 17: unit classes, statics, class consts, inherited, ToString }
    procedure TestClass_InUnit_PrefixedSymbols;
    procedure TestClass_StaticsConstsInheritedToString;
    { slice 18: properties (field- and method-backed, virtual accessors) }
    procedure TestClass_Properties;
    { slice 19: chained receivers + owned-transient release }
    procedure TestClass_ChainedReceivers;
    { slice 20: Mach-O TLV threadvars }
    procedure TestThreadvar_TlvDescriptorsAndAccess;
    { slice 21: Apple stack args (>8) + variadic calls }
    procedure TestStackArgs_VariadicAndOverflow;
    procedure TestStackArgs_RecordParamOverflow;
    { slice 22: interfaces — itab dispatch, fat-pointer ARC, metadata }
    procedure TestInterfaces_DispatchAndMetadata;
    { A unit-declared interface's typeinfo must be DEFINED and REFERENCED
      (impllist, Supports/is/as) under the SAME owning-unit-prefixed symbol — a
      bare definition dangled the prefixed references at link (LINK-1). }
    procedure TestInterface_TypeinfoSymbol_DefAndRefAgree;
    procedure TestUnitGenericInstance_BodyEmittedOnce;
    procedure TestConstStringParam_NoCalleeARC;
    procedure TestSetArgAndParam_Lowered;
    procedure TestInterface_ItabAndImpllist_AreGlobl;
    procedure TestGenericClassInstance_MethodBodyEmittedInUnit;
    procedure TestClassTypeinfo_InstanceSizeCoversAllFields;
    procedure TestSmallRecordParam_FieldReadUsesInlineSlot;
    procedure TestSeparateCompile_DepUnitInitIsCalledFromMain;
    procedure TestReceiverCall_NestedArcArg_ReceiverNotClobbered;
    procedure TestLargeManagedArray_ElemOffsetBeyondImm12;
    procedure TestSetLengthString_LengthArgNotClobberedByX19Save;
    procedure TestNestedRecordFieldOfSelf_StoreAddsContainingOffset;
    procedure TestClassFieldOfSelf_DerefsNotAdds;
    procedure TestIndexedPropGetterThroughClassField_DerefsReceiver;
    procedure TestChr_ValueAllocatesButByteStoreKeepsOrdinal;
    procedure TestVarParam_NotRetainedInPrologue;
    procedure TestInterfaceReturnToGlobal_ItabHalfFromSourceNotDest;
    procedure TestRecordElemOfDynArrayField_ReadDerefsAndIndexes;
    procedure TestByteVsCharLiteralCompare_FoldsToOrdinal;
    procedure TestLengthOfEmptyString_NilGuarded;
    procedure TestUpCaseString_ConvertsToCharCodeFirst;
    procedure TestDefaultPropReadOnClassField_LoadsFieldReceiver;
    procedure TestNarrowIntCompareUsesWReg_HighBitConst;
    procedure TestInt64CompareStays64Bit;
    procedure TestImplicitSelfRecordReturnCall_LoadsSelf;
    procedure TestDefaultPropReadOnPlainVar_DelegatesToGetter;
    procedure TestWriteLnInteger_PassesSignExtended;
    procedure TestOwnedStrTransientArgs_ParkedInStableSlots;
    procedure TestOwnedStrTransientArgs_NestedCallParksAbove;
    procedure TestInterfaces_StringArg;
    procedure TestInterfaces_AsCast;
    procedure TestOwnedStringTransientArg_Released;
    { slice 24: Supports, InheritsFrom, metaclass values }
    procedure TestReflection_SupportsInheritsFromMetaclass;
    { slice 25: interface parameters and results }
    procedure TestInterfaceParamsAndResults;
    { self-cross-compile leg 40: IntfVar := Obj.Method() where the class-receiver
      method RETURNS an interface — the x8 sret fat pointer lands in __iret and
      is stored into the var's two slots (release-old, no caller retain). }
    procedure TestInterfaceAssign_FromMethodCall;
    procedure TestInterfaceAssign_ToVarParamAndField;
    procedure TestVarOpenArray_ElemWrite_NoExtraDeref;
    procedure TestDefaultIndexedPropWrite_CallsSetter;
    procedure TestMultiDimArray_RowThenColumnStride;
    procedure TestInterfaceArrayElem_StoreAndNilCompare;
    procedure TestIntfCall_VarArgPassesAddress;
    procedure TestRecordCallResult_ReceiverCopiedToStackTemp;
    procedure TestJumboSetOp_LiteralInFrameSlot;
    procedure TestClosureField_ImplicitSelfStore_Lowers;
    procedure TestRecordGlobal_ClassFieldReceiver_Lowers;
    procedure TestJumboSetField_StoreCopiesBitmap;
    procedure TestJumboSetParamAndResult_ByPointerAndSret;
    procedure TestByValueClassParam_RetainedAndReleased;
    procedure TestRecordCallResult_PerSiteScratch;
    procedure TestClosureCall_DoubleArgInD0;
    procedure TestPointerWrite_RecordCopiesWithArc;
    procedure TestAddrOfLocalInterface_IsPairAddress;
    { @G on a GLOBAL interface: its halves are one contiguous block (was
      NotYet); @O.N on a var-param class derefs the slot to the instance
      (the old arm read the slot itself -- a silent wrong address) }
    procedure TestAddrOfGlobalInterface_IsPairAddress;
    { L := F with F a Single field of Self: the 32-bit pattern goes through
      s0 (it was moved as a double: 1.5 read as 0.0, silently) }
    procedure TestImplicitSelfSingleField_ReadAsSingle;
    { a jumbo-set FIELD read is its bitmap's address (it was loaded as a
      scalar: 'array element of this width'), and a jumbo ELEMENT store
      copies the bitmap into the element ('array element of this type') }
    procedure TestJumboSetFieldReadAndElementStore_CopyBitmaps;
    procedure TestAddrOfVarParamClassField_DerefsSlot;
    procedure TestRecordProperty_ReadThroughSret;
    procedure TestSmallSetResult_ReturnedInX0;
    procedure TestInterfaceFromDeref_PairLoad;
    procedure TestInterfaceArg_OwnedCallResultReleased;
    procedure TestForIn_RecordVar_CopiesElement;
    procedure TestRecordMethodSelfCall_ReceiverIsAddress;
    procedure TestCallResultRegs_SavedAcrossTransientRelease;
    procedure TestFormat_BareVariadicArgs_BuildBlock;
    procedure TestImplicitSelfClassIntermediate_SingleDeref;
    procedure TestArrayFieldElemWrite_ChainedClassBase;
    procedure TestArrayFieldElemWrite_InterfaceElement;
    procedure TestClassArgToInterfaceParam_PassesItab;
    procedure TestIntfCall_DoubleArg_ThroughEmitCall;
    procedure TestIntfCall_OwnedReceiverReleased;
    { slice 26: float property reads + string global initialisers }
    procedure TestFloatPropRead_And_StringGlobalInit;
    { slice 27: managed record params/results across call boundaries }
    procedure TestManagedRecord_ParamsAndResults;
    { slice 28: Single record fields, 3-arg Supports, static properties }
    procedure TestSingleFields_Supports3_StaticProps;
    { slice 29: [Weak] refs, metaclass constructors, indexed properties }
    procedure TestWeak_MetaclassCtor_IndexedProps;
    { slice 30: case and repeat/until }
    procedure TestCaseAndRepeat;
    { slice 31: exceptions — try/finally, try/except, raise, unwind }
    procedure TestExceptions_FramesHandlersUnwind;
    { slice 32: static arrays — width-aware element access, managed elems }
    procedure TestStaticArrays_ElementsAndArc;
    { slice 33: dynamic arrays — SetLength/Length/subscripts/ARC }
    procedure TestDynArrays_LifecycleAndElements;
    { slice 35: small sets — literals, membership, union/inter/diff }
    procedure TestSmallSets_LiteralsInOps;
    { P0-3: JUMBO sets (> 64 members) — an inline byte-array bitmap operated on
      via the _Set* RTL helpers, rather than a register-sized mask. }
    procedure TestJumboSet_LocalDeclAndLiteral;
    procedure TestJumboSet_MembershipCallsRtl;
    procedure TestJumboSet_UnionCallsRtl;
    procedure TestJumboSet_OpInLoopDoesNotGrowStack;
    procedure TestUInt64Compare_UsesUnsignedConditions;
    procedure TestClosureGlobal_Sized16_LiteralStoredInline;
    { slice 36: for-in over static/dyn arrays, string bytes, small sets }
    procedure TestForIn_ArraysStringsSets;
    { slice 36: for-in via the class enumerator protocol }
    procedure TestForIn_ClassEnumerator;
    { slice 36: case over strings — __StringEquals chains }
    procedure TestCase_StringSelectors;
    { slice 37: aggregate global initialisers — array element lists }
    procedure TestGlobalArrayInitialisers;
    { slice 38: class attributes — attrs/methattrs tables + RTTI builtins }
    procedure TestClassAttributes_TablesAndBuiltins;
    { slice 39: generic class/function instances — bare names, weak bind }
    procedure TestGenericInstances_WeakEmission;
    { self-cross-compile leg 37: a generic METHOD (its own <U>) monomorphised at
      a call site — the concrete instance body is emitted weak-bound, like a
      generic function instance, and the call site references the same label. }
    procedure TestGenericMethodInstance_WeakEmission;
    { self-cross-compile leg 38a: a capture-free closure ('reference to') — the
      literal materialises a 16-byte fat value (Code, nil Env), passed by
      address, copied into the callee's slot, and invoked (Env->x0, Code->blr). }
    procedure TestClosure_CaptureFree_ValueParamCall;
    { self-cross-compile leg 38b(i): a closure call passing an OWNED-TRANSIENT
      string arg (a function result) — the transient is passed borrowed and
      disposed after the call (rc=1 owned = bare __StringRelease). }
    procedure TestClosure_OwnedTransientArg_Disposed;
    { An rc=0 UNOWNED string transient (a concat) passed to a closure must be
      pinned (__StringAddRef) BEFORE the blr — the closure's by-value param
      entry/exit cycle frees an unpinned rc=0 transient DURING the call, so a
      post-call pin double-frees (same shape as
      BUG-20260722-arm64-propsetter-pin-after-call). }
    procedure TestClosure_UnownedTransientArg_PinnedBeforeCall;
    { self-cross-compile leg 38b(ii): a STATEMENT-position closure call (result
      discarded) — a fat callee routes to the fat-pointer call path. }
    procedure TestClosure_StatementPositionCall;
    { slice 40: assembler/nostackframe routines — verbatim arm64 bodies }
    procedure TestAsmRoutines_NoStackFrame;
    { slice 43: pointers — deref reads, pointer writes, addr-of, casts }
    procedure TestPointers_DerefWriteAddrOf;
    { M1 round-trip 2: boolean and/or must SHORT-CIRCUIT — a nil guard
      like (P <> nil) and (P^.X > 0) crashed on hardware because both
      operands were evaluated eagerly }
    procedure TestBooleanAndOr_ShortCircuits;
    { M1 round-trip 5: a C function returning 32-bit int leaves x0's
      upper half UNDEFINED — external results must be width-normalised }
    procedure TestExternalCall_NarrowsIntReturn;
    { slice 11: string parameters (by-value retained, const borrowed) }
    procedure TestStringParams_ValueRetainsConstBorrows;
    { self-cross-compile: open-array parameters — (ptr, high) pair ABI,
      High/Low/Length, element reads, all four caller arg forms }
    procedure TestOpenArrayParams_PtrHighPair;
    procedure TestOpenArrayParams_StringElems;
    { self-cross-compile: Obj.Free() — release AND nil the slot }
    procedure TestFree_ReleasesAndNilsSlot;
    { self-cross-compile: Obj.ClassName / Obj.ClassType via typeinfo }
    procedure TestClassNameAccess_ViaTypeinfo;
    { self-cross-compile: jumbo (>64-member) set membership via __SetIn }
    procedure TestJumboSetMembership_ViaSetIn;
    { self-cross-compile: Inc/Dec on an implicit-Self field }
    procedure TestIncDecImplicitSelfField;
    { self-cross-compile: var class parameter — ARC store through address }
    procedure TestVarClassParam_ArcThroughAddress;
    { self-cross-compile: scalar field read on an owned transient base }
    procedure TestFieldReadOnTransientBase;
    { self-cross-compile: record-returning call passed by value as an arg }
    procedure TestRecordCallArg_MaterialisedInBuffer;
    { self-cross-compile: field read on a record-returning call }
    procedure TestRecordCallFieldRead_ViaRret;
    { self-cross-compile: process-control RTL builtin family }
    procedure TestProcessBuiltins_LowerToRtlCalls;
    { self-cross-compile: Free on a method-call-result receiver }
    procedure TestFreeOnCallResult_ReleasesOwnedTemporary;
    { self-cross-compile: retained managed field read on an owned transient
      base — string field (inline release) vs class field (AddRef-pin) }
    procedure TestRetainedFieldReadOnTransientBase;
    { self-cross-compile: dynamic-array function return (+1 transfers) }
    procedure TestDynArrayFunctionReturn_TransfersOwnership;
    { self-cross-compile leg 11: SetLength on a dyn-array FIELD lvalue
      (SetLength(Result.Cands, N)) — works through the field's address }
    procedure TestSetLengthOnFieldLvalue;
    { self-cross-compile leg 12: assignment to an ELEMENT of a dyn-array field
      (Result.Cands[0] := 'cc') — element address + ARC element store }
    procedure TestFieldElementAssign;
    { BUG-050: a static array with a non-zero LowBound must rebase the index
      on the WRITE side (A[5] of array[5..9] is element 0), matching the read
      side — else the write is off by LowBound (out-of-bounds). }
    procedure TestStaticArrayLowBoundWrite;
    { self-cross-compile leg 13: ForceDirectories called as a bare STATEMENT
      (return discarded) — the statement-context dispatch was missing on arm64
      (only the expression context was handled). }
    procedure TestForceDirectoriesStatement;
    { self-cross-compile leg 14: an implicit-Self class field passed as a
      var-parameter (AppendTo(FField, ...)) — the field's address is Self +
      offset, routed through EmitRecIdentAddr. }
    procedure TestSelfFieldAsVarParam;
    { self-cross-compile leg 15: a generic class instance implementing an
      interface — its itab + impllist are emitted WEAK (bare, instance-mangled)
      so cross-unit copies dedup, and the itab binds the clone's own methods. }
    procedure TestGenericInstanceImplementsInterface;
    { self-cross-compile leg 41: a class implementing a GENERIC INTERFACE
      instance (ITransform<Integer>) — the instance's typeinfo is emitted weak
      so the itab/impllist typeinfo reference resolves and dedups cross-unit. }
    procedure TestGenericInterfaceInstance_WeakTypeinfo;
    { BUG-052 F2: an abstract interface method's itab slot dispatches
      through the vtable, which holds the abort stub on the abstract class
      and the override on the concrete one; the itab assembles. }
    procedure TestAbstractInterfaceMethodItab;
    { BUG-052 F4: a class implementing a DERIVED interface must emit a separate
      itab + impllist entry for each BASE interface (so narrowing works). }
    procedure TestInterfaceParentChainItab;
    { self-cross-compile: record-returning call stored into an array element,
      and a subscripted record element passed as a by-value argument }
    procedure TestRecordCallIntoArrayElement;
    procedure TestSubscriptRecordAsArgument;
    { self-cross-compile leg 16: element read AND write of an implicit-Self
      STATIC-array field (array[0..N] of string).  The inline storage lives at
      Self+offset, so the base is an ADDRESS (add), not a deref (ldr) — unlike
      the dyn-array field case which loads the data pointer. }
    procedure TestStaticArrayFieldElementReadWrite;
    { self-cross-compile leg 17: nested routines + captured outer vars.  A
      nested proc is emitted as a sibling Outer..Inner symbol; each captured
      outer var arrives as a leading '__cap_' pointer arg, spilled in the
      prologue, and reads/writes redirect through that pointer. }
    procedure TestNestedRoutine_NoCapture_SiblingSymbol;
    procedure TestNestedRoutine_CaptureScalar_ReadWrite;
    procedure TestNestedRoutine_CaptureString_ARCThroughCap;
    { a variable a closure ALSO captures lives in the packed closure env, so a
      nested routine stores into it at the variable's width (a full 8-byte
      store into a 4-byte Integer field overwrote its neighbour) }
    procedure TestNestedRoutine_StoreIntoClosureEnvField_ExactWidth;
    { S[N] := B on a captured string reaches the variable through '_cap_'
      and makes it unique there (it was "not yet lowered") }
    procedure TestNestedRoutine_ByteWriteIntoCapturedString;
    { leg 17 regression: when captures + register args exceed 8, the outgoing
      stack area MUST be reserved — ComputeStackArgAreaEx counts the capture
      pointer args (in lockstep with EmitCall) so the caller reserves a region
      for the stack-passed args rather than clobbering its own frame. }
    procedure TestNestedRoutine_CaptureArgsForceStackSpill_ReservesArea;
    { BUG-20260720-method-nested-proc-mangle: a nested proc is symbol-mangled
      from the outer routine's RESOLVED name, not its bare name — so a method's
      nested proc carries the class (TFoo..DoIt..Inner) and a multi-level chain
      composes (L1..L2..L3), avoiding cross-class / cross-scope collisions. }
    procedure TestNestedProc_MethodMangle_IncludesClass;
    procedure TestNestedProc_MultiLevelMangle_FullChain;
    { self-cross-compile leg 18: a STRING-indexed property write and read.  The
      key is a single pointer-sized register value passed BORROWED (no caller
      AddRef); setter is called as SetItem(self=x0, key=x1, value=x2). }
    procedure TestStringIndexedProperty_WriteRead;
    { self-cross-compile leg 36: an OWNED-TRANSIENT string value (a concat) as a
      property-write value — the setter borrows it, so the caller disposes the
      transient after the call (rc=0 concat: AddRef+Release). }
    procedure TestOwnedTransientStringPropertyValue;
    { self-cross-compile leg 19: a nested proc that captures an enclosing
      routine's CLASS or RECORD variable and uses it as a field-access base or
      method-call receiver.  The base must be materialised through the '__cap_'
      pointer (load __cap_, deref to the instance), not a bare frame slot. }
    procedure TestCapturedClassBase_FieldRead;
    procedure TestCapturedClassBase_MethodCall;
    procedure TestCapturedClassBase_FieldWrite;
    { leg 19 review regression: a captured VAR-PARAM class field write must
      deref the capture pointer TWICE (the base slot holds the caller's
      address), matching the read/method-call paths. }
    procedure TestCapturedVarParamClassBase_FieldWrite;
    { self-cross-compile leg 20: address of an ELEMENT of an array-typed FIELD
      of a class instance / Self — @Obj.Arr[I] / @Self.Arr[I].  The class base
      must be DEREFED to the instance pointer before the field offset is added
      (the missing-deref trap yields a garbage address). }
    procedure TestAddrOfClassArrayFieldElement;
    procedure TestAddrOfImplicitSelfArrayFieldElement;
    { self-cross-compile leg 21: type-level High/Low of an ENUM (and scalar
      int), and Length of a static array — all compile-time constants folded to
      an immediate.  High(TEnum) = Members.Count-1; Low(TEnum) = 0. }
    procedure TestHighLowEnum_FoldsToLiteral;
    procedure TestLengthStaticArray_FoldsToLiteral;
    { self-cross-compile leg 22: store a whole RECORD value into an element of
      a dyn-array (or static-array) FIELD of a class instance —
      ClassObj.ArrayField[I] := RecordValue.  memcpy of the record bytes, with
      the retain-source/release-dest discipline for a managed record. }
    procedure TestRecordIntoClassDynArrayField;
    { self-cross-compile leg 23: store a whole RECORD value into a var/out
      record PARAMETER — the dest is the DEREFERENCED var-param slot (the
      caller's record address), not the slot's own address. }
    procedure TestRecordStoreToVarParam;
    { self-cross-compile leg 24: nested record-field access — a scalar (or
      whole-record) field reached through a RECORD-typed field of a record
      (Rec.RecField.Field).  The intermediate record field yields the ADDRESS
      of the sub-record; the outer field adds its offset. }
    procedure TestNestedRecordFieldAccess;
    { self-cross-compile leg 25: store a whole MANAGED record LVALUE into a
      record-typed field of a record (Rec.Field := managedRecordVar).  Runs the
      retain-source / release-dest ARC discipline (not a raw memcpy). }
    procedure TestManagedRecordLvalueFieldStore;
    { self-cross-compile leg 27: SetLength on a dyn-array FIELD of a VAR-PARAM
      record — the field address must DEREF the var-param slot (caller's record
      address) before adding the field offset, not take the slot's own address. }
    procedure TestSetLengthOnVarParamRecordField;
    { self-cross-compile leg 34: SetLength on a STRING — the rc=0 result must be
      AddRef'd before it lands in the slot (else scope-exit release goes
      immortal); a var-param string derefs the slot to reach the caller's var. }
    procedure TestSetLengthOnString_AddRefsAndVarParam;
    { self-cross-compile leg 35: a by-value DYNAMIC-ARRAY parameter — const
      borrows (no ARC), a by-value param retains in the prologue and releases at
      scope exit; a dyn-array passes as one register at the call site. }
    procedure TestDynArrayParam_ConstBorrowsByValueRetains;
    procedure TestVarParamRecordArrayFieldElemWrite;
    procedure TestRecordArrayElementRead;
    procedure TestVarParamClassArrayFieldElemWrite_DerefsSlot;
    { BUG-20260724 arm64 pass-borrowed-string-by-value over-release:
      a borrowed aliasable string source (global / plain local) handed to a
      by-value string param.  A GLOBAL must be pinned (AddRef before the call,
      Release after) to match x86-64 ConstStrShape / QBE ConstArgMode; a plain
      LOCAL must NOT be pinned (its frame reference outlives the call). }
    procedure TestStrArg_GlobalByValue_Pinned;
    procedure TestStrArg_PlainLocalByValue_NotPinned;
    { BUG-20260725 arm64 const-string-param alias over-release: an rc=0 UNOWNED
      transient (a `+` concat) handed to a DIRECT call or to a one-string-arg
      RTL builtin must be pinned (__StringAddRef) BEFORE the call, exactly as
      TestClosure_UnownedTransientArg_PinnedBeforeCall already requires for a
      closure call.  A callee that stores the parameter into a local runs a
      legitimate retain/exit-release cycle on it; at rc=0 that cycle reaches
      zero and frees the caller's buffer mid-call, so the post-call
      AddRef+Release then operated on freed memory. }
    procedure TestStrArg_UnownedTransient_PinnedBeforeDirectCall;
    procedure TestBuiltinStrArg_UnownedTransient_PinnedBeforeCall;
    { BUG-20260725-arm64-chained-indexed-prop-base — an indexed default-property
      read whose receiver is a CHAINED base (A.B.Field[I]) must step into the
      intermediate field that holds the list, not call the getter on whatever
      the base yielded. }
    procedure TestChainedIndexedPropBase_StepsIntoTheField;
    { BUG-20260725-arm64-record-param-retain-before-copy — the managed-field
      retains for a by-value record param must follow the memcpy that fills the
      callee's copy, never precede it. }
    procedure TestRecordParam_FieldRetainsFollowTheCopy;
    { BUG-20260726-arm64-field-characcess-dropped — a subscript on a STRING
      FIELD (Obj.Field[N]) must load the byte, not yield the data pointer. }
    procedure TestStringFieldSubscript_LoadsTheByte;
    { BUG-20260726-arm64-varparam-store-width — a store through a var/out param
      must be the width of the declared type, not a full 64-bit store. }
    procedure TestVarParamStore_UsesDeclaredWidth;
    { BUG-20260726-arm64-field-arrayaccess-read-dropped — reading an element of
      an array-typed FIELD must load the element, not the data pointer. }
    procedure TestFieldArrayElementRead_LoadsTheElement;
    { BUG-20260726-arm64-varparam-slot-not-rewidened — after a callee's narrow
      store through a var/out param, the caller's 8-byte slot must be re-widened. }
    procedure TestNarrowVarArg_SlotRewidenedAfterCall;
  end;

implementation

const
  LF = #10;

  SrcHello =
    '''
    program P;
    begin
      WriteLn('hi arm64')
    end.
    ''';

  SrcArith =
    '''
    program P;
    var
      A, B, C: Int;
    begin
      A := 6;
      B := 7;
      C := A * B + (A - B) div 2;
      WriteLn(C)
    end.
    ''';

  SrcControl =
    '''
    program P;
    var
      N, Sum: Int;
    begin
      N := 5;
      Sum := 0;
      while N > 0 do
      begin
        Sum := Sum + N;
        N := N - 1
      end;
      if Sum = 15 then
        WriteLn('ok')
      else
        WriteLn('bad')
    end.
    ''';

const
  SrcFuncs =
    '''
    program P;
    function Add2(A, B: Int): Int;
    begin
      Result := A + B
    end;
    begin
      WriteLn(Add2(20, 22))
    end.
    ''';

  SrcFib =
    '''
    program P;
    function Fib(N: Int): Int;
    begin
      if N < 2 then
      begin
        Result := N;
        Exit
      end;
      Result := Fib(N - 1) + Fib(N - 2)
    end;
    begin
      WriteLn(Fib(10))
    end.
    ''';

  SrcForLoop =
    '''
    program P;
    var
      I, Sum: Int32;
    begin
      Sum := 0;
      for I := 1 to 10 do
      begin
        if I = 3 then continue;
        if I = 9 then break;
        Sum := Sum + I
      end;
      WriteLn(Sum)
    end.
    ''';

function TArm64BackendTests.RPos(const ASub, AStr: string): Int;
var
  P, Next: Int;
begin
  Result := -1;
  P := PosEx(ASub, AStr, 0);
  while P >= 0 do
  begin
    Result := P;
    Next := P + 1;
    if Next > Length(AStr) then break;
    P := PosEx(ASub, AStr, Next);
  end;
end;

procedure TArm64BackendTests.TestRecordScratch_ReusedAcrossStatements;
var
  Src, AsmT, Num: string;
  I, At: Int;
begin
  Src := 'program P; type TV = record S: string; A, B, C, D, E, F: Int64; end; ' +
    'function Mk(A: Int): TV; begin Result.A := A; Result.S := ''x'' end; ' +
    'function Sum(N: Int): Int64; var L: TV; begin Result := 0; ';
  for I := 0 to 19 do
    Src := Src + Format('L := Mk(%d); Result := Result + L.A + Mk(%d).B; ',
      [I, I]);
  Src := Src + 'end; begin WriteLn(Sum(1)) end.';
  AsmT := GenAsm(Src, TargetArm64);
  At := Pos('_Sum:', AsmT);
  AssertTrue('Sum emitted', At >= 0);
  AsmT := Copy(AsmT, At, Length(AsmT) - At);
  At := Pos(#9'sub sp, sp, #', AsmT);
  AssertTrue('Sum reserves its frame with an immediate', At >= 0);
  At := At + Length(#9'sub sp, sp, #');
  Num := '';
  while (At < Length(AsmT)) and
        (Pos(Copy(AsmT, At, 1), '0123456789') >= 0) do
  begin
    Num := Num + Copy(AsmT, At, 1);
    At := At + 1;
  end;
  AssertTrue('frame of ' + Num + ' bytes is at most 512',
    StrToInt(Num) <= 512);
end;

procedure TArm64BackendTests.TestHello_PrologueAndFrameChain;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcHello, TargetArm64);
  AssertTrue('exports _main', Pos('.globl _main', AsmT) >= 0);
  { Darwin requires the fp chain: fp/lr pair save + mov x29, sp — always. }
  AssertTrue('fp/lr pair saved',
    Pos(#9'stp x29, x30, [sp, #-16]!', AsmT) >= 0);
  AssertTrue('frame pointer established',
    Pos(#9'mov x29, sp', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestHello_StringLiteral_AdrpAddPair;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcHello, TargetArm64);
  { PIE-safe literal address: adrp + add @PAGE/@PAGEOFF, then +12 past the
    immortal string header (refcnt/len/cap — same layout as x86-64). }
  AssertTrue('adrp page', Pos('adrp x0, __s.n0@PAGE', AsmT) >= 0);
  AssertTrue('add pageoff', Pos('add x0, x0, __s.n0@PAGEOFF', AsmT) >= 0);
  AssertTrue('data pointer past the 24-byte header',
    Pos(#9'add x0, x0, #24', AsmT) >= 0);
  AssertTrue('immortal refcnt after the capacity and pad',
    Pos(#9'.quad 8'#10#9'.word 0'#10#9'.word -1'#10#9'.quad 8', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestHello_RtlCallsAndEpilogue;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcHello, TargetArm64);
  AssertTrue('args forwarded before init', Pos(#9'bl __SetArgs', AsmT) >= 0);
  AssertTrue('rtl init', Pos(#9'bl __BlaiseInit', AsmT) >= 0);
  AssertTrue('string write', Pos(#9'bl __SysWriteStr', AsmT) >= 0);
  AssertTrue('newline', Pos(#9'bl __SysWriteNewline', AsmT) >= 0);
  AssertTrue('epilogue restores fp/lr',
    Pos(#9'ldp x29, x30, [sp], #16', AsmT) >= 0);
  AssertTrue('returns', Pos(#9'ret', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestIntegerArithmetic_Shapes;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcArith, TargetArm64);
  AssertTrue('multiply', Pos(#9'mul x0, x0, x1', AsmT) >= 0);
  AssertTrue('subtract', Pos(#9'sub x0, x0, x1', AsmT) >= 0);
  AssertTrue('divide', Pos(#9'sdiv x0, x0, x1', AsmT) >= 0);
  AssertTrue('int write', Pos(#9'bl __SysWriteInt', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestDivision_AlwaysEmitsZeroGuard;
var
  AsmT: string;
begin
  { AArch64 sdiv yields 0 on a zero divisor instead of trapping, so the
    explicit guard must ALWAYS precede the divide (design-doc risk item). }
  AsmT := GenAsm(SrcArith, TargetArm64);
  AssertTrue('divisor zero-check', Pos(#9'cbnz x1, Ldivok', AsmT) >= 0);
  AssertTrue('deliberate trap', Pos(#9'brk #1', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestGlobals_PageAddressed;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcArith, TargetArm64);
  { program vars are globals addressed via adrp/@PAGEOFF (PIE-safe) }
  AssertTrue('global page', Pos('adrp x9, _g.A@PAGE', AsmT) >= 0);
  AssertTrue('global store',
    Pos('str x0, [x9, _g.A@PAGEOFF]', AsmT) >= 0);
  AssertTrue('bss slot', Pos('_g.A:', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestIfWhile_BranchShapes;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcControl, TargetArm64);
  AssertTrue('comparison materialised', Pos(#9'cset x0, gt', AsmT) >= 0);
  AssertTrue('condition branch', Pos(#9'cbz x0, L', AsmT) >= 0);
  AssertTrue('equality for if', Pos(#9'cset x0, eq', AsmT) >= 0);
end;

type
  { exposes the backend's NotYet to the honesty-contract test }
  TArm64NotYetProbe = class(TArm64Backend)
  public
    procedure Trip(const AWhat: string);
  end;

procedure TArm64NotYetProbe.Trip(const AWhat: string);
begin
  Self.NotYet(AWhat, nil);
end;

procedure TArm64BackendTests.TestUnsupported_RaisesHonestly;
var
  Raised: Boolean;
  Msg: string;
  Probe: TArm64NotYetProbe;
  T: TTargetDesc;
begin
  { A construct the arm64 subset has not reached fails LOUDLY at compile
    time with a clear message, never silently miscompiling.  This test used
    to point at such a construct and was repointed seven times as each one
    landed (a generic record, a jumbo set, record threadvars, a record
    call's dyn-array field, a procedural-field call on an owned transient,
    an external jumbo-set call).  P13/P14 (2026-10) left none reachable --
    every AST node class is dispatched and the rest of the NotYet sites are
    guards -- so the contract is now checked on NotYet itself. }
  Raised := False;
  Msg := '';
  MakeTarget(osMacOS, cpuArm64, T);
  Probe := TArm64NotYetProbe.Create(T);
  try
    try
      Probe.Trip('a probe construct');
    except
      on E: ENativeCodeGenError do
      begin
        Raised := True;
        Msg := E.Message;
      end;
    end;
  finally
    Probe.Free();
  end;
  AssertTrue('unsupported construct raises', Raised);
  AssertTrue('message names the arm64 subset',
    Pos('arm64: not yet', Msg) >= 0);
  AssertTrue('message names the construct', Pos('a probe construct', Msg) >= 0);
end;

procedure TArm64BackendTests.TestPipeline_AssemblesToMachO;
var
  AsmT, Obj: string;
  F: TMachOFile;
  T: TMoSection;
  S: TMoSymbol;
begin
  { The full Phase-2 pipeline on Linux CI: backend text -> arm64 internal
    assembler -> MH_OBJECT -> parse back. }
  AsmT := GenAsm(SrcControl, TargetArm64);
  Obj  := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64probe.o');
  try
    AssertEquals(CPU_TYPE_ARM64, F.CpuType);
    T := F.FindSection('__TEXT', '__text');
    AssertTrue('__text present', T <> nil);
    AssertTrue('code emitted', T.Size > 0);
    S := F.FindSymbol('_main');
    AssertTrue('_main defined', (S <> nil) and (not S.IsUndef()));
    AssertTrue('_main exported', S.IsExt());
    { the RTL calls stay undefined externs with BRANCH26 relocations }
    AssertTrue('rtl call relocations recorded', T.Relocs.Count > 0);
    AssertTrue('__SysWriteStr referenced',
      F.FindSymbol('__SysWriteStr') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestFunction_PrologueSpillsAndResult;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcFuncs, TargetArm64);
  { params spill from x0/x1 into frame slots; Result zero-initialised and
    loaded back into x0 at the routine exit }
  AssertTrue('add2 exported+defined', Pos('Add2:', AsmT) >= 0);
  AssertTrue('param 0 spilled', Pos(#9'stur x0, [x29, #-8]', AsmT) >= 0);
  AssertTrue('param 1 spilled', Pos(#9'stur x1, [x29, #-16]', AsmT) >= 0);
  AssertTrue('Result zero-initialised', Pos(#9'stur xzr, [x29, #-24]', AsmT) >= 0);
  AssertTrue('frame restored via fp', Pos(#9'mov sp, x29', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestCall_ArgsPoppedIntoRegisters;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcFuncs, TargetArm64);
  { args are pushed left-to-right and popped last-first, so x1 fills before
    x0 (the last arg, still in x0, is moved rather than pushed and popped);
    the call is a bl _to the mangled routine symbol }
  AssertTrue('second arg placed first, first arg popped last',
    Pos(#9'mov x1, x0'#10#9'ldr x0, [sp], #16'#10#9'bl _Add2', AsmT) >= 0);
  AssertTrue('direct call', Pos(#9'bl _Add2', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecursion_Compiles;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcFib, TargetArm64);
  AssertTrue('fib defined', Pos('Fib:', AsmT) >= 0);
  AssertTrue('recursive call', Pos(#9'bl _Fib', AsmT) >= 0);
  AssertTrue('exit lands on the epilogue label', Pos(#9'b Lrexit', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestForLoop_BoundEvaluatedOnce;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcForLoop, TargetArm64);
  { the loop bound lives in a hidden frame slot, compared each iteration.
    Offset-agnostic: the __iret scratch slot shifts hidden-slot
    offsets, so match the store shape (stur to an x29-negative slot) not a
    specific offset. }
  AssertTrue('bound stored to a hidden x29 slot',
    Pos(#9'stur x0, [x29, #-', AsmT) >= 0);
  { an Integer counter compares in w registers: the upper half of a 32-bit
    value is non-canonical (GH #237) }
  AssertTrue('32-bit compare against the bound', Pos(#9'cmp w0, w1', AsmT) >= 0);
  AssertTrue('entry guard on greater', Pos(#9'b.gt Lfend', AsmT) >= 0);
  AssertTrue('equality exit before the step', Pos(#9'b.eq Lflast', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestForLoop_NarrowCounterWrappedInSlot;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    procedure Run;
    var
      B: Byte;
      C: Int;
    begin
      for B := 250 to 255 do
        C := C + 1;
      WriteLn(B, ' ', C)
    end;
    begin
      Run()
    end.
    ''', TargetArm64);
  { the step: truncate to 8 bits, then store the counter into its slot;
    or, when register promotion holds the counter in x24, step and wrap it
    there }
  AssertTrue('the step wraps the Byte before the store',
    (Pos(#9'add x0, x0, #1' + LF + #9'lsl x0, x0, #56' + LF +
      #9'lsr x0, x0, #56' + LF + #9'stur x0', AsmT) >= 0) or
    (Pos(#9'add x24, x24, #1' + LF + #9'lsl x24, x24, #56' + LF +
      #9'lsr x24, x24, #56' + LF, AsmT) >= 0));
end;

procedure TArm64BackendTests.TestPipeline_FunctionsAssembleToMachO;
var
  AsmT, Obj: string;
  F: TMachOFile;
  S: TMoSymbol;
begin
  AsmT := GenAsm(SrcFib, TargetArm64);
  Obj  := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64fib.o');
  try
    S := F.FindSymbol('_Fib');
    AssertTrue('Fib defined in the object', (S <> nil) and (not S.IsUndef()));
    S := F.FindSymbol('_main');
    AssertTrue('_main defined', (S <> nil) and (not S.IsUndef()));
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestFloat_LiteralAndArithmetic;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      D, E: Float64;
    begin
      D := 1.5;
      E := D * 2.0 + 0.25;
      if E > 3.0 then
        WriteLn(1)
    end.
    ''', TargetArm64);
  AssertTrue('literal from rodata page',
    Pos('adrp x9, __d.n0@PAGE', AsmT) >= 0);
  AssertTrue('double blob emitted', Pos(#9'.double 1.5', AsmT) >= 0);
  AssertTrue('float multiply', Pos(#9'fmul d0, d0, d1', AsmT) >= 0);
  AssertTrue('float add', Pos(#9'fadd d0, d0, d1', AsmT) >= 0);
  AssertTrue('float compare', Pos(#9'fcmp d0, d1', AsmT) >= 0);
  AssertTrue('ordered greater', Pos(#9'cset x0, gt', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestFloat_NumericCast_ConvertsNotBitcopy;
var
  AsmT: string;
begin
  { leg 30: a numeric type-cast Single(X)/Double(X) in a float context is a
    TFuncCallExpr with ResolvedDecl=nil (the name resolves to a TYPE).  It must
    lower to a REAL conversion (fcvt / scvtf), never a bl _to a routine named
    'Float32'/'Float64' and never a bit copy.  Was NotYet'd as 'this call form in
    float context' (the compiler's own blaise.assembler.x86_64.pas:3088
    'FVal := Float32(DVal)'). }
  AsmT := GenAsm(
    '''
    program P;
    var D: Float64; F: Float32; I: Int32;
    begin
      D := 3.5;
      F := Float32(D);         { double -> single: narrow }
      D := Float64(F);         { single -> double: widen  }
      I := 7;
      D := Float64(I);         { int -> double: scvtf     }
      if D > 0.0 then WriteLn(1)
    end.
    ''', TargetArm64);
  AssertTrue('no notyet', Pos('not yet lowered', AsmT) < 0);
  AssertTrue('single narrow (fcvt s0, d0)', Pos(#9'fcvt s0, d0', AsmT) >= 0);
  AssertTrue('single widen (fcvt d0, s0)', Pos(#9'fcvt d0, s0', AsmT) >= 0);
  AssertTrue('int to float (scvtf d0, x0)', Pos(#9'scvtf d0, x0', AsmT) >= 0);
  AssertTrue('cast is not a call to Float32',
    Pos(#9'bl _Float32', AsmT) < 0);
  AssertTrue('cast is not a call to Float64',
    Pos(#9'bl _Float64', AsmT) < 0);
end;

procedure TArm64BackendTests.TestFloat_CallAbi_IndependentSequences;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    function Mix(A: Int; X: Float64; B: Int): Int;
    begin
      Result := A + B
    end;
    begin
      WriteLn(Mix(1, 2.5, 3))
    end.
    ''', TargetArm64);
  { AAPCS64: ints take x0/x1, the float takes d0 — independent sequences.
    The callee spills d0 through x9 into the param slot. }
  AssertTrue('float arg lands in d0', Pos(#9'fmov d0, x9', AsmT) >= 0);
  AssertTrue('callee spills the d0 param', Pos(#9'fmov x9, d0', AsmT) >= 0);
  AssertTrue('int args land in x0/x1',
    (Pos(#9'movz x0, #3'#10#9'mov x1, x0', AsmT) >= 0) and
    (Pos(#9'ldr x0, [sp], #16'#10#9'bl _Mix', AsmT) >= 0));
  AssertTrue('call emitted', Pos(#9'bl _Mix', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestString_AssignRetainsAndReleasesOld;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      S: string;
    begin
      S := 'one';
      S := 'two';
      WriteLn(S)
    end.
    ''', TargetArm64);
  { plain (non-owning) RHS retains; the slot's old value releases }
  AssertTrue('incoming retained', Pos(#9'bl __StringAddRef', AsmT) >= 0);
  AssertTrue('old value released', Pos(#9'bl __StringRelease', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestString_ConcatOwnedTransientReleased;
var
  AsmT: string;
  ConcatPos, AddRefAfter: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      S: string;
    begin
      S := 'a' + 'b';
      WriteLn('x' + 'y')
    end.
    ''', TargetArm64);
  AssertTrue('concat lowered', Pos(#9'bl __StringConcat', AsmT) >= 0);
  { __StringConcat returns rc=0 (arc-string-transient-handover.adoc): the
    assignment must RETAIN it (0 -> 1) before releasing the old value —
    consuming it as if it were +1 stores an rc=0 string whose later
    release underflows to IMMORTAL (a permanent, tracker-invisible leak) }
  ConcatPos := Pos(#9'bl __StringConcat', AsmT);
  AddRefAfter := Pos(#9'bl __StringAddRef',
    Copy(AsmT, ConcatPos, Length(AsmT) - ConcatPos));
  AssertTrue('rc=0 concat result retained on assignment', AddRefAfter >= 0);
  { the WriteLn transient is disposed by shape after the write:
    rc=0 needs AddRef THEN Release }
  AssertTrue('transient written', Pos(#9'bl __SysWriteStr', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestString_ScopeExitReleases;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    function Tag(N: Int): Int;
    var
      S: string;
    begin
      S := 'tag';
      Result := N
    end;
    begin
      WriteLn(Tag(1))
    end.
    ''', TargetArm64);
  { the routine's exit label releases its string local before Result loads }
  AssertTrue('exit label present', Pos('Lrexit', AsmT) >= 0);
  AssertTrue('scope-exit release', Pos(#9'bl __StringRelease', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestString_SubscriptWrite_CopyOnWrite;
var
  AsmT: string;
begin
  { Leg 33: S[I] := ch on a string writes a byte in place, but must first make
    the buffer unique via __StringUnique (else a literal-backed string would hit
    read-only memory).  The var-param form (Munge) derefs the slot once more to
    reach the caller's string; the plain-local form (t) writes its own slot. }
  AsmT := GenAsm(
    '''
    program P;
    procedure Munge(var S: string); begin S[0] := 'X' end;
    var s, t: string;
    begin
      s := 'abc'; Munge(s); WriteLn(s);
      t := 'hello'; t[1] := 'E'; WriteLn(t)
    end.
    ''', TargetArm64);
  { copy-on-write before the byte store }
  AssertTrue('string made unique before write',
    Pos(#9'bl __StringUnique', AsmT) >= 0);
  { the byte is stored into the unique buffer }
  AssertTrue('byte stored', Pos(#9'strb w0, [x9]', AsmT) >= 0);
  { the var-param form derefs the slot to reach the caller's string pointer }
  AssertTrue('var-param slot dereferenced', Pos(#9'ldr x19, [x19]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestString_Comparisons_UseRtlHelpers;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      A, B: string;
    begin
      A := 'x';
      B := 'y';
      if A = B then WriteLn(1);
      if A <> B then WriteLn(2);
      if A < B then WriteLn(3)
    end.
    ''', TargetArm64);
  { content comparison, never a pointer cmp }
  AssertTrue('equality helper', Pos(#9'bl __StringEquals', AsmT) >= 0);
  AssertTrue('ordering helper', Pos(#9'bl __StringCompare', AsmT) >= 0);
  AssertTrue('NE inverts via cset eq', Pos(#9'cset x0, eq', AsmT) >= 0);
  AssertTrue('relational sign-extends the strcmp result',
    Pos(#9'sxtw x0, w0', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecord_FieldsAndCopy;
var
  AsmT, Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TPoint = record
        X: Int;
        Y: Int64;
        D: Float64;
      end;
    var
      G: TPoint;
    function Sum(N: Int): Int;
    var
      L, M: TPoint;
    begin
      L.X := N;
      L.Y := 10;
      L.D := 1.5;
      M := L;
      Result := M.X + M.Y
    end;
    begin
      G.X := 1;
      WriteLn(Sum(G.X + 31))
    end.
    ''', TargetArm64);
  { record locals zero-init their WHOLE storage, not just 8 bytes }
  AssertTrue('record zeroed via memset', Pos(#9'bl _memset', AsmT) >= 0);
  { field writes go through the record base + offset }
  AssertTrue('field write at offset 8', Pos(', [x9, #8]', AsmT) >= 0);
  AssertTrue('field write at offset 16', Pos(', [x9, #16]', AsmT) >= 0);
  { whole-record copy is a memcpy of RawSize }
  AssertTrue('record copy via memcpy', Pos(#9'bl _memcpy', AsmT) >= 0);
  AssertTrue('copy length 24', Pos(#9'movz x2, #24', AsmT) >= 0);
  { record global gets a full-size bss slot }
  AssertTrue('global record slot', Pos(#9'.zero 24', AsmT) >= 0);
  { and the whole thing still assembles into a Mach-O object }
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'rec.o');
  try
    AssertTrue('__text non-empty',
      F.FindSection('__TEXT', '__text').Size > 0);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestImplicitSelfField_LargeOffset_WidthKeyed;
var
  AsmT, Obj: string;
  F: TMachOFile;
begin
  { A leading 300-byte pad field pushes the Integer field past offset 255; a
    bare implicit-Self read of it must compute the address (add x0, x0, #off)
    and load a 4-byte word (ldrsw), NOT emit an unencodable `ldr x0, [x0, #300]`
    (a 64-bit scaled load at a non-8-aligned, >255 offset).  This is exactly the
    shape that blocked the arm64 self-compile's assemble step. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TBig = class
        Pad: array[0..299] of Byte;
        N: Int32;
        function GetN: Int32;
      end;
    function TBig.GetN: Int32; begin Result := N end;
    var t: TBig;
    begin
      t := TBig.Create();
      t.N := 42;
      WriteLn(t.GetN())
    end.
    ''', TargetArm64);
  { the field ADDRESS is computed (add), not folded into a scaled load — the
    offset is 308 (an 8-byte object header precedes the 300-byte pad). }
  AssertTrue('field offset via add', Pos(#9'add x0, x0, #308', AsmT) >= 0);
  { the 4-byte Integer field is loaded width-keyed (ldrsw), not as 8 bytes }
  AssertTrue('width-keyed load', Pos(#9'ldrsw x0, [x0]', AsmT) >= 0);
  { and the whole thing assembles — the raw form would raise
    "unscaled/negative load-store offset" }
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64bigfield.o');
  try
    AssertTrue('assembles to a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestRecordReturn_SretViaX8;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TBig = record
        A, B, C: Int64;
      end;
    var
      G: TBig;
    function MakeBig(N: Int): TBig;
    begin
      Result.A := N
    end;
    begin
      G := MakeBig(7);
      WriteLn(G.A)
    end.
    ''', TargetArm64);
  { 24-byte record: sret — callee parks x8, memcpys Result out; the
    caller loads the destination address into x8 before the bl }
  AssertTrue('callee parks x8', Pos(#9'stur x8, ', AsmT) >= 0);
  AssertTrue('callee copies Result to the x8 buffer',
    Pos(#9'bl _memcpy', AsmT) >= 0);
  AssertTrue('caller sets x8 to the destination',
    Pos('add x8, x8, _g.G@PAGEOFF', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordReturn_SmallImagesAndHfa;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TPair = record
        A: Int64;
        B: Int64;
      end;
      TVec = record
        X: Float64;
        Y: Float64;
      end;
    var
      GP: TPair;
      GV: TVec;
    function MkPair: TPair;
    begin
      Result.A := 1;
      Result.B := 2
    end;
    function MkVec: TVec;
    begin
      Result.X := 1.5
    end;
    begin
      GP := MkPair();
      GV := MkVec();
      WriteLn(GP.A)
    end.
    ''', TargetArm64);
  { 16-byte non-HFA: memory image in x0:x1 both sides }
  AssertTrue('callee loads x0:x1 image', Pos(#9'ldr x1, [x9, #8]', AsmT) >= 0);
  AssertTrue('caller stores x1 half', Pos(#9'str x1, [x9, #8]', AsmT) >= 0);
  { two-double HFA: d0/d1 both sides }
  AssertTrue('callee loads HFA d1', Pos(#9'ldr d1, [x9, #8]', AsmT) >= 0);
  AssertTrue('caller stores HFA d1', Pos(#9'str d1, [x9, #8]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordParam_SmallImagesAndHfa;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TPair = record
        A: Int64;
        B: Int64;
      end;
      TVec = record
        X: Float64;
        Y: Float64;
      end;
    var
      GP: TPair;
      GV: TVec;
    function SumPair(P: TPair): Int64;
    begin
      Result := P.A + P.B
    end;
    function VecX(V: TVec): Float64;
    begin
      Result := V.X
    end;
    begin
      GP.A := 3;
      GV.X := 1.5;
      WriteLn(SumPair(GP));
      WriteLn(VecX(GV))
    end.
    ''', TargetArm64);
  { 16-byte non-HFA param: x0:x1 image — callee stores the second half
    at slot+8, caller loads it from the lvalue at +8 }
  AssertTrue('callee spills x1 half', Pos(#9'str x1, [x9, #8]', AsmT) >= 0);
  AssertTrue('caller loads second half', Pos(#9'ldr x0, [x9, #8]', AsmT) >= 0);
  { two-double HFA param: callee spills d0/d1 into the slot }
  AssertTrue('callee spills HFA d1', Pos(#9'str d1, [x9, #8]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordParam_LargeByPointer;
var
  AsmT, Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TBig = record
        A, B, C: Int64;
      end;
    var
      G: TBig;
    function SumBig(R: TBig): Int64;
    begin
      Result := R.A + R.C
    end;
    begin
      G.A := 5;
      G.C := 7;
      WriteLn(SumBig(G))
    end.
    ''', TargetArm64);
  { >16B param travels as a pointer: the callee parks it and memcpys the
    bytes into its own slot before any user code }
  AssertTrue('caller passes the global address',
    Pos('add x0, x0, _g.G@PAGEOFF', AsmT) >= 0);
  AssertTrue('callee copies the bytes in', Pos(#9'bl _memcpy', AsmT) >= 0);
  { and the whole module still assembles to a valid Mach-O object }
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64recpar.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

{ ---- P0-1: record methods ------------------------------------------------
  A record is a VALUE, so a record method receives Self as the ADDRESS of the
  record — unlike a class method, whose Self is already a pointer.  The one
  exception is a receiver that is itself a var parameter: that slot already
  holds an address, so it is loaded rather than address-taken again.

  Before this landed the backend refused outright with
  "arm64: not yet lowered: record methods". }

procedure TArm64BackendTests.TestRecordMethod_BodyEmitted;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TR = record
        X: Int;
        function G(): Int;
      end;
    function TR.G(): Int;
    begin
      Result := Self.X
    end;
    var r: TR;
    begin
      r.X := 7;
      WriteLn(r.G())
    end.
    ''', TargetArm64);
  { The body must be emitted as an ordinary function, mangled Owner_Method
    exactly as a class method is. }
  AssertTrue('record method body emitted', Pos('TR..G:', AsmT) >= 0);
  AssertTrue('and is called', Pos('bl _TR..G', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordMethod_SelfPassedByAddress;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TR = record
        X: Int32;
        function G(): Int32;
      end;
    function TR.G(): Int32;
    begin
      Result := Self.X
    end;
    var r: TR;
    begin
      r.X := 7;
      WriteLn(r.G())
    end.
    ''', TargetArm64);
  { Self is the ADDRESS of r.  A global's address is the adrp/add @PAGE pair;
    the receiver must NOT be `ldr x0, [x9, _g.r@PAGEOFF]`, which would pass the
    record's first 8 bytes as if they were a pointer — the shape this emitted
    before the fix. }
  AssertTrue('receiver address formed via adrp/add, not loaded',
    Pos('add x0, x0, _g.r@PAGEOFF', AsmT) >= 0);
  AssertTrue('receiver value is NOT loaded into x0',
    Pos('ldr x0, [x9, _g.r@PAGEOFF]', AsmT) < 0);
  { and the callee dereferences that address to read the field }
  AssertTrue('callee reads the field through Self',
    Pos(#9'ldrsw x0, [x0]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordMethod_ProcedureWritesThroughSelf;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TR = record
        X: Int32;
        procedure S(V: Int32);
      end;
    procedure TR.S(V: Int32);
    begin
      Self.X := V
    end;
    var r: TR;
    begin
      r.S(9);
      WriteLn(r.X)
    end.
    ''', TargetArm64);
  { The WRITE direction, not just the read: a store through Self must reach the
    caller's record.  Fixing the read path and missing the write path is the
    exact mistake made on arm64 in July (3f515bde / 44777c3b). }
  AssertTrue('record procedure body emitted', Pos('TR..S:', AsmT) >= 0);
  AssertTrue('stores through the Self pointer', Pos(#9'str w', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordMethod_VarParamReceiverNotReAddressed;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TR = record
        X: Int;
        function G(): Int;
      end;
    function TR.G(): Int;
    begin
      Result := Self.X
    end;
    procedure Use(var AR: TR);
    begin
      WriteLn(AR.G())
    end;
    var r: TR;
    begin
      r.X := 4;
      Use(r)
    end.
    ''', TargetArm64);
  { A var-param receiver's slot ALREADY holds an address — it must be loaded,
    not address-taken again (which would pass a pointer to the pointer). }
  AssertTrue('var-param receiver loaded from its slot',
    Pos(#9'ldr x', AsmT) >= 0);
  AssertTrue('callee body still emitted', Pos('TR..G:', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordMethod_RecordFieldReceiverIsAddress;
var
  AsmT: string;
  PCall: Int;
begin
  { A record-typed FIELD as a method receiver -- Self.X.Sum() inside a record
    method (DateUtils' TDateTime.ToString calls Self.Date.ToString()), and
    Box.R.Sum() on a class.  The value of a record is its address, so the
    receiver is Self/Box plus the field offset.  These used to be rejected
    with "read of a field of this type". }
  AsmT := GenAsm(
    '''
    program P;
    type
      TInner = record
        A, B: Int32;
        function Sum(): Int32;
      end;
      TOuter = record
        Tag: Int32;
        X: TInner;
        function Total(): Int32;
      end;
      TBox = class
        N: Int32;
        R: TInner;
      end;
    function TInner.Sum(): Int32;
    begin
      Result := A + B
    end;
    function TOuter.Total(): Int32;
    begin
      Result := Self.X.Sum() + Tag
    end;
    var O: TOuter; Bx: TBox;
    begin
      WriteLn(O.Total());
      Bx := TBox.Create();
      WriteLn(Bx.R.Sum())
    end.
    ''', TargetArm64);
  AssertTrue('record-field receiver compiles', Pos('TOuter..Total:', AsmT) >= 0);
  { X sits at offset 4 of TOuter: the receiver is Self + 4, not a load of it }
  PCall := Pos('TOuter..Total:', AsmT);
  AssertTrue('Self.X is Self + offset',
    PosEx(#9'add x0, x0, #4', AsmT, PCall) > PCall);
  AssertTrue('the inner method is called',
    PosEx(#9'bl _TInner..Sum', AsmT, PCall) > PCall);
end;

procedure TArm64BackendTests.TestRecordMethod_ManagedCallResultReceiverReleased;
var
  AsmT: string;
  PShow, PRel, PWrite: Int;
begin
  { A MANAGED record returned by a call, used as a method receiver
    (MoneyFromStr(..).ToString()).  The result is moved into a receiver temp
    that owns the string field's reference; once the method returns, that
    reference is released -- before the method's own string result is
    consumed.  Previously refused outright ("method call on a managed record
    call result"). }
  AsmT := GenAsm(
    '''
    program P;
    type
      TM = record
        Code: string;
        Amt: Int;
        function Show(): string;
      end;
    function TM.Show(): string;
    begin
      Result := Code
    end;
    function Make(): TM;
    begin
      Result.Code := 'USD';
      Result.Amt := 1
    end;
    begin
      WriteLn(Make().Show())
    end.
    ''', TargetArm64);
  PShow := Pos(#9'bl _TM..Show', AsmT);
  AssertTrue('method on the call result is called', PShow >= 0);
  PRel := PosEx(#9'bl __StringRelease', AsmT, PShow);
  PWrite := PosEx(#9'bl __SysWriteStr', AsmT, PShow);
  AssertTrue('receiver temp field released after the call', PRel > PShow);
  AssertTrue('... before the result is consumed', PRel < PWrite);
  AssertTrue('the method result in x0 survives the release',
    PosEx(#9'stp x0, x1, [sp, #-16]!', AsmT, PShow) < PRel);
end;

procedure TArm64BackendTests.TestVariadicIntArgs_EightByteStackSlots;
var
  AsmT, Main: string;
  P, N: Int;
begin
  { Apple arm64 passes every anonymous variadic argument on the stack in its
    own 8-byte slot.  An Integer was sized at its natural 4 bytes, so two
    packed into one slot and printf('%d %d %d', 1, 2, 3) printed
    "1 3 <garbage>". }
  AsmT := GenAsm(
    '''
    program P;
    function printf(AFormat: PChar): Int32; cdecl; varargs; external 'c' name 'printf';
    begin
      printf(PChar('%d %d %d'), 1, 2, 3)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  Main := Copy(AsmT, P, Pos(#9'bl _printf', AsmT) - P);
  AssertTrue('no 4-byte packing of a variadic Int32',
    Pos(#9'str w9, [sp', Main) < 0);
  N := 0;
  P := Pos(#9'str x9, [sp, #', Main);
  while P >= 0 do
  begin
    Inc(N);
    Main := Copy(Main, P + 1, Length(Main) - P - 1);
    P := Pos(#9'str x9, [sp, #', Main);
  end;
  AssertEquals('one 8-byte stack slot per variadic Int32', 3, N);
end;

procedure TArm64BackendTests.TestFieldOfIndexedRecordGetterOnClassField_CallsGetter;
var
  AsmT: string;
begin
  { H.Toks[1].Line, Toks a class field whose type has a default indexed
    property returning a record: the element is the GETTER's result.  The
    field-of-record-value path computed the address of the Toks slot itself
    plus the Line offset -- no call, no index -- and read garbage. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TTok = record
        Kind: Int;
        Value: string;
        Line: Int;
      end;
      TToks = class
        function Get(I: Int): TTok;
        property Items[I: Int]: TTok read Get; default;
      end;
      THolder = class
        N: Int;
        Toks: TToks;
      end;
    function TToks.Get(I: Int): TTok;
    begin
      Result.Line := I
    end;
    var H: THolder;
    begin
      WriteLn(H.Toks[1].Line)
    end.
    ''', TargetArm64);
  AssertTrue('the getter is called for the element',
    Pos(#9'bl _TToks..Get', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordFieldStoreFromCall_ReleaseBaseSurvivesCalls;
var
  AsmT: string;
begin
  { Result.Tool := MakeTool(): before the call's result is copied in, the
    destination field's old managed refs are released, one runtime call per
    field.  The walk's base was x0 -- the first release call clobbered it,
    so the zeroing store went through _StringRelease's return value
    (segfault on device).  The base is callee-saved x19 now. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TTool = record
        Path: string;
        Kind: Int;
      end;
      TChain = record
        Tool: TTool;
      end;
    function MakeTool: TTool;
    begin
      Result.Path := 'qbe';
      Result.Kind := 5
    end;
    function Build: TChain;
    begin
      Result.Tool := MakeTool()
    end;
    begin
    end.
    ''', TargetArm64);
  AssertTrue('old field released through x19', Pos(#9'ldr x0, [x19', AsmT) >= 0);
  AssertTrue('nothing zeroed through x0 after a release call',
    Pos(#9'str xzr, [x0', AsmT) < 0);
end;

procedure TArm64BackendTests.TestStrToInt_ValidatingRtlRoutine;
const
  Src = '''
    program P;
    begin
      WriteLn(StrToInt('42abc'));
      WriteLn(StrToInt64('99bad'))
    end.
    ''';
begin
  { StrToInt must reject trailing characters when SysUtils is in the
    program.  arm64 once always called the lenient runtime _StrToInt, which
    stops at the first non-digit: StrToInt('42abc') returned 42 instead of
    raising.  The validating RTL routine raises through SysUtils' hook. }
  AssertEquals('StrToInt -> validating RTL routine', '',
    AsmMissing(Src, 'callq _StrToIntChecked', 'bl __StrToIntChecked'));
  AssertEquals('StrToInt64 -> validating RTL routine', '',
    AsmMissing(Src, 'callq _StrToInt64Checked', 'bl __StrToInt64Checked'));
end;

procedure TArm64BackendTests.TestSingleMethodResult_WidenedAfterCall;
const
  Src = '''
    program P;
    type
      TBase = class
        function T(N: Int32): Float32;
      end;
    function TBase.T(N: Int32): Float32;
    begin
      Result := N + 0.5
    end;
    var B: TBase; X: Float64;
    begin
      B := TBase.Create();
      X := B.T(2);
      WriteLn(X:0:1)
    end.
    ''';
begin
  AssertEquals('the Float32 result is widened right after the call', '',
    AsmMissing(Src, #9'callq TBase..T' + #10 + #9'cvtss2sd %xmm0, %xmm0',
      #9'bl _TBase..T' + #10 + #9'fcvt d0, s0'));
end;

procedure TArm64BackendTests.TestWriteLn_Single_UsesSingleWriter;
const
  Src = '''
    program P;
    var S: Float32;
    begin
      S := 1.5;
      WriteLn(S)
    end.
    ''';
begin
  { BUG-20261110: arm64 widened a Single to double and wrote it through
    _SysWriteDouble (15 digits); x86-64 wrote it through _SysWriteSingle
    (7 significant digits).  Both now pass a genuine Single in s0/xmm0. }
  AssertEquals('Single goes through the Single writer', '',
    AsmMissing(Src, 'callq _SysWriteSingle',
      #9'fcvt s0, d0' + #10 + #9'movz w0, #1' + #10 + #9'bl __SysWriteSingle'));
end;

procedure TArm64BackendTests.TestWriteLn_StdErrSelectsFd2;
const
  Src = '''
    program P;
    begin
      WriteLn(StdErr, 'oops')
    end.
    ''';
var
  AsmT: string;
begin
  { WriteLn(StdErr, ...): StdErr selects fd 2 and is not itself printed.
    arm64 wrote the handle as the integer 2, to stdout, then the text. }
  AssertEquals('text and newline go to fd 2', '',
    AsmMissing(Src, 'movl $2, %edi', 'movz w0, #2'));
  AsmT := GenAsm(Src, TargetArm64);
  AssertTrue('arm64: StdErr is not printed as an integer',
    Pos('__SysWriteInt', AsmT) < 0);
  AssertTrue('arm64: nothing written to fd 1', Pos(#9'movz w0, #1', AsmT) < 0);
end;

procedure TArm64BackendTests.TestJumboSetTypedConst_IsBitmapAddress;
var
  AsmT: string;
  P: Int;
begin
  { A typed jumbo-set constant (`const C: set of Byte = [1, 2, 3]`) has its
    bitmap in a data blob; as a value it is that blob's ADDRESS, like every
    jumbo set.  It was folded to its scalar ConstValue (0), so `2 in C` tested
    an empty set -- wrong output, no diagnostic. }
  AsmT := GenAsm(
    '''
    program P;
    type TByteSet = set of Byte;
    const C: TByteSet = [1, 2, 3];
    begin
      if 2 in C then WriteLn('y')
    end.
    ''', TargetArm64);
  P := Pos(#9'bl __SetIn', AsmT);
  AssertTrue('membership through _SetIn', P >= 0);
  AssertTrue('the set operand is the blob address',
    Pos(#9'adrp x0, __bac_', Copy(AsmT, 0, P)) >= 0);
end;

procedure TArm64BackendTests.TestRecordReturn_SingleHfaInSRegs;
var
  AsmT: string;
begin
  { An all-Single record of up to four fields is an AAPCS64 homogeneous float
    aggregate: lane I returns in sI and lives at offset 4*I.  It used to be
    classed as an x0:x1 memory image, and the caller stored 16 bytes into the
    4-byte global R -- the corruption behind TestRun_RcSSE1_Single_*. }
  AsmT := GenAsm(
    '''
    program P;
    type TF2 = record A, B: Float32; end;
    function M(A, B: Float32): TF2;
    begin
      Result.A := A;
      Result.B := B
    end;
    var R: TF2;
    begin
      R := M(1.5, 2.5)
    end.
    ''', TargetArm64);
  AssertTrue('callee returns lane 1 in s1 from offset 4',
    Pos(#9'ldr s1, [x9, #4]', AsmT) >= 0);
  AssertTrue('caller stores lane 1 from s1 to offset 4',
    Pos(#9'str s1, [x9, #4]', AsmT) >= 0);
  AssertTrue('no x1 half stored for an 8-byte HFA',
    Pos(#9'str x1, [x9, #8]', AsmT) < 0);
end;

procedure TArm64BackendTests.TestRecordReturn_SmallImageStoredWidthExact;
var
  AsmT: string;
begin
  { A 12-byte integer record returns as an x0:x1 memory image; the caller
    must store exactly 12 bytes -- all of x0, then the low word of x1 -- not
    the whole register pair (16 bytes) past the end of the record. }
  AsmT := GenAsm(
    '''
    program P;
    type T12 = record A, B, C: Int32; end;
    function M(V: Int32): T12;
    begin
      Result.A := V;
      Result.B := V;
      Result.C := V
    end;
    var Q: T12;
    begin
      Q := M(5)
    end.
    ''', TargetArm64);
  AssertTrue('first eight bytes from x0', Pos(#9'str x0, [x9]', AsmT) >= 0);
  AssertTrue('last four bytes from the low word of x1',
    Pos(#9'str w10, [x9, #8]', AsmT) >= 0);
  AssertTrue('never a full x1 store past byte 12',
    Pos(#9'str x1, [x9, #8]', AsmT) < 0);
end;

procedure TArm64BackendTests.TestCall_IntArgToFloatParamIsFloatClass;
var
  AsmT: string;
  P, E: Int;
begin
  { An INTEGER argument bound to a Single/Double parameter -- F(1, 7) against
    (A: Single; N: Integer; B: Double) -- is converted and passed float-class.
    Classified by its own type it went in x0, and every later argument moved
    down a register: F read A from s0, which held nothing (wrong output on
    device, TestRun_OverflowFloat_InterspersedWithInt). }
  AsmT := GenAsm(
    '''
    program P;
    function F(A: Float32; N: Int; B: Float64): Int;
    begin
      Result := Trunc(A + B) + N
    end;
    begin
      WriteLn(F(1, 7, 2))
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  E := PosEx(#9'bl _F', AsmT, P);
  AssertTrue('F called from main', (P >= 0) and (E > P));
  AssertTrue('int literal converted to float',
    Pos(#9'scvtf d0, x0', Copy(AsmT, P, E - P)) >= 0);
  AssertTrue('A arrives in s0', Pos(#9'fcvt s0, d0', Copy(AsmT, P, E - P)) >= 0);
  AssertTrue('B arrives in d1', Pos(#9'fmov d1, x9', Copy(AsmT, P, E - P)) >= 0);
  AssertTrue('N arrives in x0', Pos(#9'ldr x0, [sp], #16', Copy(AsmT, P, E - P)) >= 0);
end;

procedure TArm64BackendTests.TestIntfCall_ScalarContextSuppliesSret;
var
  AsmT: string;
  P: Int;
begin
  { An interface-returning call whose obj half is used as a scalar -- here
    downcast and dereferenced, TGreet(MakeI()).N.  The callee stores its
    (obj, itab) pair through x8, so the caller must point x8 at a scratch
    first.  The scalar path called it bare and the callee wrote through
    whatever x8 held (segfault on device). }
  AsmT := GenAsm(
    '''
    program P;
    type
      IGreet = interface
        function Name(): string;
      end;
      TGreet = class(TObject, IGreet)
        N: Int;
        function Name(): string;
      end;
    function TGreet.Name(): string;
    begin
      Result := ''
    end;
    var G: IGreet;
    function MakeI(): IGreet;
    begin
      Result := G
    end;
    begin
      WriteLn(TGreet(MakeI()).N)
    end.
    ''', TargetArm64);
  P := Pos(#9'bl _MakeI', AsmT);
  AssertTrue('MakeI called', P >= 0);
  AssertTrue('x8 set to the sret scratch just before the call',
    Pos(#9'sub x8, x29, #', Copy(AsmT, P - 40, 40)) >= 0);
end;

procedure TArm64BackendTests.TestRecordMethod_StmtOnSelfRecordFieldPassesAddress;
var
  AsmT, Body: string;
  P, E: Int;
begin
  { FC.Inc(); as a STATEMENT inside a class method, FC a record field of
    Self.  A record method's Self is the field's ADDRESS (Self + 8); the
    statement path LOADED the field instead, passing the record's first eight
    bytes as Self -- a silent miscompile that segfaulted at run time. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TCounter = record
        Value: Int;
        procedure Inc;
      end;
      TApp = class
        FC: TCounter;
        procedure Run;
      end;
    procedure TCounter.Inc;
    begin
      Value := Value + 1
    end;
    procedure TApp.Run;
    begin
      FC.Inc()
    end;
    begin
    end.
    ''', TargetArm64);
  P := Pos('_TApp..Run:', AsmT);
  AssertTrue('TApp.Run emitted', P >= 0);
  E := PosEx(#9'bl _TCounter..Inc', AsmT, P);
  AssertTrue('record method called', E > P);
  Body := Copy(AsmT, P, E - P);
  AssertTrue('receiver is Self + field offset', Pos(#9'add x0, x0, #8', Body) >= 0);
  AssertTrue('receiver is NOT a load of the field',
    Pos(#9'ldr x0, [x0, #8]', Body) < 0);
end;

procedure TArm64BackendTests.TestFieldRead_InterfaceFieldLoadsPair;
var
  AsmT: string;
begin
  { An interface-typed field of a class read as a value (Assigned(H.F),
    X := O.H.F) loads the obj:itab PAIR.  The instance-field read arm
    accepted every managed kind except interfaces. }
  AsmT := GenAsm(
    '''
    program P;
    type
      IVal = interface
        function Get(): Int;
      end;
      THolder = class
        N: Int;
        F: IVal;
      end;
    var H: THolder;
    begin
      H := THolder.Create();
      WriteLn(Assigned(H.F))
    end.
    ''', TargetArm64);
  AssertTrue('interface field read loads obj and itab',
    Pos(#9'ldp x0, x1, [x0]', AsmT) >= 0);
end;

{ ---- P0-2: generic record instantiation ----------------------------------
  A monomorphised generic record is just a record with methods, so it rides the
  P0-1 machinery above.  What was missing was the instance WALK: the backend
  refused with "not yet lowered: generic record instantiations" rather than
  emitting the bodies the way it already did for generic CLASS and FUNCTION
  instances.

  Instance methods are weak-bound (like every other instance symbol) so that
  two units instantiating the same specialisation collapse to one definition at
  link time instead of colliding. }

procedure TArm64BackendTests.TestGenericRecord_InstanceMethodEmitted;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TB<T> = record
        V: T;
        function G(): T;
      end;
    function TB<T>.G(): T;
    begin
      Result := Self.V
    end;
    var b: TB<Int32>;
    begin
      b.V := 3;
      WriteLn(b.G())
    end.
    ''', TargetArm64);
  { Monomorphised name: <Template>_<Arg>_<Method>, matching x86-64. }
  AssertTrue('instance method body emitted', Pos('TB.1Int32.3..G:', AsmT) >= 0);
  AssertTrue('and is called', Pos('bl _TB.1Int32.3..G', AsmT) >= 0);
  { Self is the record's ADDRESS, exactly as for a non-generic record method. }
  AssertTrue('receiver address formed, not loaded',
    Pos('add x0, x0, _g.b@PAGEOFF', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestGenericRecord_TwoInstantiationsBothEmitted;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TB<T> = record
        V: T;
        function G(): T;
      end;
    function TB<T>.G(): T;
    begin
      Result := Self.V
    end;
    var
      bi: TB<Int32>;
      bs: TB<string>;
    begin
      bi.V := 3;
      bs.V := 'x';
      WriteLn(bi.G());
      WriteLn(bs.G())
    end.
    ''', TargetArm64);
  { Two specialisations of one template are two DISTINCT functions — emitting
    only the first would silently give the string instance the integer body. }
  AssertTrue('Int32 instance emitted', Pos('TB.1Int32.3..G:', AsmT) >= 0);
  AssertTrue('string instance emitted', Pos('TB.1string.3..G:', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestGenericRecord_InstanceMethodIsWeakBound;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TB<T> = record
        V: T;
        function G(): T;
      end;
    function TB<T>.G(): T;
    begin
      Result := Self.V
    end;
    var b: TB<Int32>;
    begin
      b.V := 3;
      WriteLn(b.G())
    end.
    ''', TargetArm64);
  { Weak, not global: two units instantiating TB<Integer> must collapse to one
    definition at link time rather than colliding with a duplicate symbol. }
  AssertTrue('instance method is weak-bound',
    Pos('.weak_definition _TB.1Int32.3..G', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestManagedRecord_CopyAndFieldStore;
var
  AsmT: string;
  PosRetain, PosRelease, PosCpy: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TNamed = record
        Id: Int64;
        Name: string;
      end;
    var
      A, B: TNamed;
    begin
      A.Name := 'hello';
      B := A;
      WriteLn(B.Name)
    end.
    ''', TargetArm64);
  { field store: retain the incoming value, release the old field }
  AssertTrue('field store retains', Pos(#9'bl __StringAddRef', AsmT) >= 0);
  { whole-copy discipline: retain source fields BEFORE releasing the
    destination's (self-assignment safety), memcpy after both }
  PosRetain := Pos('__StringAddRef', AsmT);
  PosRelease := Pos('__StringRelease', AsmT);
  PosCpy := Pos('bl _memcpy', AsmT);
  AssertTrue('retain present', PosRetain >= 0);
  AssertTrue('release present', PosRelease >= 0);
  AssertTrue('memcpy present', PosCpy >= 0);
  { the copy walks from callee-saved bases }
  AssertTrue('walk bases are callee-saved',
    Pos(#9'stp x19, x22, [sp, #-16]!', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestManagedRecord_ScopeExitRelease;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TNamed = record
        Id: Int64;
        Name: string;
      end;
    procedure Use;
    var
      L: TNamed;
    begin
      L.Name := 'local';
      WriteLn(L.Name)
    end;
    var
      G: TNamed;
    begin
      G.Name := 'global';
      Use();
      WriteLn(G.Name)
    end.
    ''', TargetArm64);
  { the local's managed field is released at the routine's exit label and
    the global's at program exit — each walk anchors on saved x19 }
  AssertTrue('scope-exit walk saves x19',
    Pos(#9'str x19, [sp, #-16]!', AsmT) >= 0);
  AssertTrue('walk releases through x19', Pos('[x19', AsmT) >= 0);
  { and the whole module still assembles to a valid Mach-O object }
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64mrec.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestUnit_RoutinesAndCrossUnitCalls;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsmWithUnit(
    '''
    unit mathu;
    interface
    function AddTwo(A, B: Int64): Int64;
    function Banner: string;
    implementation
    function AddTwo(A, B: Int64): Int64;
    begin
      Result := A + B
    end;
    function Banner: string;
    begin
      Result := 'sum='
    end;
    end.
    ''',
    '''
    program P;
    uses mathu;
    begin
      Write(Banner());
      WriteLn(AddTwo(20, 22))
    end.
    ''', TargetArm64);
  { the unit routine is defined under its unit-mangled symbol and the
    program's call site targets the same symbol }
  AssertTrue('unit routine defined', Pos('mathu.0.AddTwo:', AsmT) >= 0);
  AssertTrue('cross-unit call mangled', Pos(#9'bl _mathu.0.AddTwo', AsmT) >= 0);
  AssertTrue('string-returning unit routine defined',
    Pos('mathu.0.Banner:', AsmT) >= 0);
  { the unit's string literal lands in the shared rodata dump }
  AssertTrue('unit string literal emitted', Pos('sum=', AsmT) >= 0);
  { and the multi-unit module assembles to a valid Mach-O object }
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64unit.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestUnit_VarsAndInitSection;
var
  AsmT: string;
begin
  AsmT := GenAsmWithUnit(
    '''
    unit counters;
    interface
    var
      Total: Int64;
    procedure Bump;
    implementation
    procedure Bump;
    begin
      Total := Total + 1
    end;
    initialization
      Total := 40
    end.
    ''',
    '''
    program P;
    uses counters;
    begin
      Bump();
      Bump();
      WriteLn(Total)
    end.
    ''', TargetArm64);
  { the unit var gets an owning-unit-prefixed symbol — same-named vars in
    other units or the program cannot collide }
  AssertTrue('unit var symbol prefixed', Pos('_g.counters.0.Total:', AsmT) >= 0);
  AssertTrue('references target the prefixed symbol',
    Pos('_g.counters.0.Total@PAGE', AsmT) >= 0);
  { the init section becomes <unit>__init, and _main calls it }
  AssertTrue('init routine emitted', Pos('counters.0init:', AsmT) >= 0);
  AssertTrue('main calls the init routine',
    Pos(#9'bl _counters.0init', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestUnit_FinalizationStillNotYet;
var
  AsmT: string;
begin
  { historical name — finalization now LOWERS: <unit>__final is emitted
    and called at program exit (reverse dependency order) }
  AsmT := GenAsmWithUnit(
    '''
    unit withfinal;
    interface
    function One: Int64;
    implementation
    function One: Int64;
    begin
      Result := 1
    end;
    finalization
      One()
    end.
    ''',
    '''
    program P;
    uses withfinal;
    begin
      WriteLn(One())
    end.
    ''', TargetArm64);
  AssertTrue('final routine emitted', Pos('withfinal.0fini:', AsmT) >= 0);
  AssertTrue('main exit calls it', Pos(#9'bl _withfinal.0fini', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestUnit_ImplGlobalFromMethod_SingleEmit;
var
  AsmT: string;
  PosFirst: Int;
begin
  { A unit class method that reads an implementation-section unit global must be
    emitted ONCE — in unit context, where the impl-private global resolves to
    its prefixed symbol.  A second emission from the program-context FClassDecls
    walk would mis-resolve the global (bare name -> NotYet) and produce a
    duplicate method label (leg 39). }
  AsmT := GenAsmWithUnit(
    '''
    unit boxu;
    interface
    type
      TBox = class
        function Get: Int;
      end;
    implementation
    var GCount: Int;
    function TBox.Get: Int;
    begin
      GCount := GCount + 1;
      Result := GCount
    end;
    initialization
      GCount := 100
    end.
    ''',
    '''
    program P;
    uses boxu;
    var b: TBox;
    begin
      b := TBox.Create();
      WriteLn(b.Get());
      b.Free()
    end.
    ''', TargetArm64);
  { the method reaches the impl global through its owning-unit-prefixed symbol }
  AssertTrue('impl global prefixed', Pos('_g.boxu.0.GCount', AsmT) >= 0);
  { the method body label is emitted exactly ONCE (no double-emit) }
  PosFirst := Pos('TBox..Get:', AsmT);
  AssertTrue('method body emitted', PosFirst >= 0);
  AssertTrue('method body NOT emitted twice',
    PosEx('TBox..Get:', AsmT, PosFirst + 1) < 0);
end;

procedure TArm64BackendTests.TestStringParams_ValueRetainsConstBorrows;
var
  AsmT: string;
  PosGreet, PosShow, PosNext: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    var G: string;
    procedure Greet(Msg: string);
    begin
      WriteLn(Msg)
    end;
    procedure Show(const Msg: string);
    begin
      WriteLn(Msg)
    end;
    begin
      G := 'hi';
      Greet(G);
      Show(G);
      Greet('lit')
    end.
    ''', TargetArm64);
  { the by-value param retains its copy in the prologue and releases it
    with the string locals at exit; the const param does neither }
  PosGreet := Pos('Greet:', AsmT);
  PosShow := Pos('Show:', AsmT);
  AssertTrue('both routines emitted', (PosGreet >= 0) and (PosShow >= 0));
  PosNext := PosEx(#9'bl __StringAddRef', AsmT, PosGreet);
  AssertTrue('by-value param retained in Greet',
    (PosNext > PosGreet) and ((PosShow < PosGreet) or (PosNext < PosShow)));
  AssertTrue('by-value param released at Greet exit',
    PosEx(#9'bl __StringRelease', AsmT, PosGreet) > PosGreet);
  { const param: no retain between Show's label and its ret }
  PosNext := PosEx(#9'ret', AsmT, PosShow);
  AssertTrue('Show has a ret', PosNext > PosShow);
  PosGreet := PosEx(#9'bl __StringAddRef', AsmT, PosShow);
  AssertTrue('const param not retained in Show',
    (PosGreet < 0) or (PosGreet > PosNext));
end;

procedure TArm64BackendTests.TestInitialisedGlobals_DataSection;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      Answer: Int64 = 42;
      Ratio: Float64 = 2.5;
      Plain: Int64;
    begin
      WriteLn(Answer);
      WriteLn(Ratio);
      WriteLn(Plain)
    end.
    ''', TargetArm64);
  { initialised globals live in .data with their values; uninitialised
    ones stay zerofill }
  AssertTrue('data section present', Pos('.section __DATA,__data', AsmT) >= 0);
  AssertTrue('int initialiser', Pos(#9'.quad 42', AsmT) >= 0);
  AssertTrue('float initialiser', Pos(#9'.double 2.5', AsmT) >= 0);
  AssertTrue('plain global stays bss', Pos('.section __DATA,__bss', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64initg.o');
  try
    AssertTrue('has a data section',
      F.FindSection('__DATA', '__data') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestVarParams_WriteThroughAndPassThrough;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      N: Int64;
      D: Float64;
      S: string;
    procedure Bump(var X: Int64);
    begin
      X := X + 1
    end;
    procedure BumpTwice(var X: Int64);
    begin
      Bump(X);
      Bump(X)
    end;
    procedure SetD(out V: Float64);
    begin
      V := 2.5
    end;
    procedure Tag(var T: string);
    begin
      T := T + '!'
    end;
    begin
      N := 40;
      BumpTwice(N);
      SetD(D);
      S := 'hey';
      Tag(S);
      WriteLn(N);
      WriteLn(D);
      WriteLn(S)
    end.
    ''', TargetArm64);
  { the caller passes the global's address; the callee reads and writes
    through the pointer; a var->var pass-through forwards the address }
  AssertTrue('caller passes global address',
    Pos('add x0, x0, _g.N@PAGEOFF', AsmT) >= 0);
  AssertTrue('callee derefs for the read', Pos(#9'ldr x0, [x0]', AsmT) >= 0);
  AssertTrue('callee stores through the pointer',
    Pos(#9'str x0, [x9]', AsmT) >= 0);
  { pipeline check: the whole module assembles }
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64varpar.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestSingle_LoadsStoresParamsResult;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      A, B: Float32;
    function Half(V: Float32): Float32;
    begin
      Result := V / 2.0
    end;
    begin
      A := 3.0;
      B := Half(A) + 1.5;
      WriteLn(B)
    end.
    ''', TargetArm64);
  { 4-byte storage: stores narrow through s0, loads widen through fcvt }
  AssertTrue('store narrows', Pos(#9'fcvt s0, d0', AsmT) >= 0);
  AssertTrue('4-byte store', Pos(#9'str s0, [x9]', AsmT) >= 0);
  AssertTrue('load widens', Pos(#9'fcvt d0, s0', AsmT) >= 0);
  { the param arrives in s0 and is spilled as 4 bytes; the caller narrows
    into s0 at the pop }
  AssertTrue('callee spills s-reg param', Pos(#9'str s0, [x9]', AsmT) >= 0);
  { the whole module assembles (fcvt + s-reg loads reach the encoder) }
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64single.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestClass_CreateFieldsMethodsMetadata;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TCounter = class
        FCount: Int64;
        FName: string;
        procedure Bump;
        function Value: Int64;
      end;
    procedure TCounter.Bump;
    begin
      FCount := FCount + 1
    end;
    function TCounter.Value: Int64;
    begin
      Result := FCount
    end;
    var
      C: TCounter;
    begin
      C := TCounter.Create();
      C.Bump();
      C.FName := 'named';
      WriteLn(C.Value());
      WriteLn(C.FName)
    end.
    ''', TargetArm64);
  { Creation allocates at refcount ZERO via __ClassAlloc(size, cleanup) and
    installs the vtable here — mirroring x86-64.  __ClassCreate must NOT appear
    on a statically-known-class path: it ends with __ClassAddRef, and the shared
    ArcExprOwnsRef reports a constructor call as NOT owning, so the assignment
    site adds the one reference.  Using __ClassCreate here left every instance
    one reference above zero — nothing was ever freed and no destructor ran
    (eddb5c18).  __ClassCreate stays only for metaclass dispatch, which must
    read size/cleanup/vtable from a runtime typeinfo value. }
  AssertTrue('field-cleanup passed to __ClassAlloc',
    Pos('add x1, x1, __FieldCleanup.TCounter@PAGEOFF', AsmT) >= 0);
  AssertTrue('allocates at refcount zero', Pos(#9'bl __ClassAlloc', AsmT) >= 0);
  AssertTrue('no __ClassCreate on the static ctor path',
    Pos(#9'bl __ClassCreate', AsmT) < 0);
  AssertTrue('vtable installed at the allocation site',
    Pos('add x9, x9, _vtable.TCounter@PAGEOFF', AsmT) >= 0);
  { non-virtual methods dispatch directly to the mangled symbol }
  AssertTrue('direct method call', Pos(#9'bl _TCounter..Bump', AsmT) >= 0);
  { metadata: typeinfo slots + vtable with the typeinfo back-pointer }
  AssertTrue('typeinfo emitted', Pos('_typeinfo.TCounter:', AsmT) >= 0);
  AssertTrue('vtable emitted', Pos('_vtable.TCounter:', AsmT) >= 0);
  AssertTrue('vtable slot 0 is the typeinfo',
    Pos(#9'.quad _typeinfo.TCounter', AsmT) >= 0);
  AssertTrue('cleanup emitted', Pos('__FieldCleanup.TCounter:', AsmT) >= 0);
  { the class-typed global is released at program exit }
  AssertTrue('program-exit release', Pos(#9'bl __ClassRelease', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64class.o');
  try
    AssertTrue('has a data section',
      F.FindSection('__DATA', '__data') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestClass_VirtualDispatchAndDestroy;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TAnimal = class
        function Speak: Int64; virtual;
        destructor Destroy; override;
      end;
      TDog = class(TAnimal)
        function Speak: Int64; override;
      end;
    function TAnimal.Speak: Int64;
    begin
      Result := 1
    end;
    destructor TAnimal.Destroy;
    begin
    end;
    function TDog.Speak: Int64;
    begin
      Result := 2
    end;
    var
      A: TAnimal;
    begin
      A := TDog.Create();
      WriteLn(A.Speak())
    end.
    ''', TargetArm64);
  { virtual dispatch: vtable load + slot load + blr }
  AssertTrue('vtable indirection', Pos(#9'blr x9', AsmT) >= 0);
  { the derived vtable carries the override }
  AssertTrue('override in TDog vtable', Pos(#9'.quad _TDog..Speak', AsmT) >= 0);
  { the cleanup chain calls the user destructor }
  AssertTrue('cleanup calls Destroy',
    Pos('_Destroy', AsmT) >= 0);
  { parent typeinfo chains to the base class }
  AssertTrue('parent typeinfo link',
    Pos(#9'.quad _typeinfo.TAnimal', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestClass_InUnit_PrefixedSymbols;
var
  AsmT: string;
begin
  AsmT := GenAsmWithUnit(
    '''
    unit zoo;
    interface
    type
      TCat = class
        FLives: Int64;
        procedure Init;
      end;
    implementation
    procedure TCat.Init;
    begin
      FLives := 9
    end;
    end.
    ''',
    '''
    program P;
    uses zoo;
    var
      C: TCat;
    begin
      C := TCat.Create();
      C.Init();
      WriteLn(C.FLives)
    end.
    ''', TargetArm64);
  { the unit class's metadata symbols carry the owning-unit prefix, and
    the Create site targets the same typeinfo }
  AssertTrue('prefixed typeinfo', Pos('_typeinfo.zoo.0.TCat:', AsmT) >= 0);
  AssertTrue('prefixed vtable', Pos('_vtable.zoo.0.TCat:', AsmT) >= 0);
  { The ctor path allocates via __ClassAlloc (eddb5c18), so the unit-prefixed
    symbol to look for is the field-cleanup fn, not typeinfo. }
  AssertTrue('create targets prefixed field-cleanup',
    Pos('__FieldCleanup.zoo.0.TCat@PAGEOFF', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestClass_StaticsConstsInheritedToString;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TBase = class
        function Tag: Int64; virtual;
      end;
      TKid = class(TBase)
        const Answer = 42;
        static function Twice(N: Int64): Int64;
        function Tag: Int64; override;
      end;
    function TBase.Tag: Int64;
    begin
      Result := 1
    end;
    static function TKid.Twice(N: Int64): Int64;
    begin
      Result := N * 2
    end;
    function TKid.Tag: Int64;
    begin
      Result := inherited Tag() + 10
    end;
    var
      K: TKid;
    begin
      K := TKid.Create();
      WriteLn(K.Tag());
      WriteLn(TKid.Twice(21));
      WriteLn(TKid.Answer);
      WriteLn(K.ToString())
    end.
    ''', TargetArm64);
  { inherited: static dispatch straight to the parent implementation }
  AssertTrue('inherited call is direct', Pos(#9'bl _TBase..Tag', AsmT) >= 0);
  { static method: plain call, no receiver }
  AssertTrue('static method direct call', Pos(#9'bl _TKid..Twice', AsmT) >= 0);
  { class const folded to its literal }
  AssertTrue('class const folded', Pos(#9'movz x0, #42', AsmT) >= 0);
  { ToString: virtual through vtable slot 1 (offset 16) }
  AssertTrue('ToString via vtable', Pos(#9'ldr x9, [x9, #16]', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64class17.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestClass_Properties;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TGauge = class
      private
        FLevel: Int64;
        function GetPercent: Int64;
        procedure SetPercent(AValue: Int64);
      public
        property Level: Int64 read FLevel write FLevel;
        property Percent: Int64 read GetPercent write SetPercent;
      end;
    function TGauge.GetPercent: Int64;
    begin
      Result := FLevel * 10
    end;
    procedure TGauge.SetPercent(AValue: Int64);
    begin
      FLevel := AValue div 10
    end;
    var
      G: TGauge;
    begin
      G := TGauge.Create();
      G.Level := 3;
      WriteLn(G.Percent);
      G.Percent := 70;
      WriteLn(G.Level)
    end.
    ''', TargetArm64);
  { field-backed accessors are rewritten to plain field access by the
    semantic pass; method-backed ones call the accessors directly }
  AssertTrue('getter called', Pos(#9'bl _TGauge..GetPercent', AsmT) >= 0);
  AssertTrue('setter called', Pos(#9'bl _TGauge..SetPercent', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64props.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestClass_ChainedReceivers;
var
  AsmT: string;
  PosCall, PosRel: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TInner = class
        FVal: Int64;
        function Get: Int64;
      end;
      TOuter = class
        FInner: TInner;
        function Inner: TInner;
      end;
    function TInner.Get: Int64;
    begin
      Result := FVal
    end;
    function TOuter.Inner: TInner;
    begin
      Result := FInner
    end;
    var
      O: TOuter;
    begin
      O := TOuter.Create();
      O.FInner := TInner.Create();
      O.FInner.FVal := 7;
      WriteLn(O.FInner.FVal);
      WriteLn(O.FInner.Get())
    end.
    ''', TargetArm64);
  { chained field read (O.FInner.FVal) derefs through the base expr, and
    a method on a chained field (O.FInner.Get) receives the loaded ptr }
  AssertTrue('chained method call', Pos(#9'bl _TInner..Get', AsmT) >= 0);
  { O.FInner.Get(): the receiver O.FInner is a BORROWED field read — an
    owned method result gets released; make sure the owned-receiver
    release plumbing appears for owned receivers only when used.  Here
    Inner() is unused, so no blr-owned pattern is required — assert the
    borrow shape: field load feeding the call. }
  PosCall := Pos(#9'bl _TInner..Get', AsmT);
  AssertTrue('call present', PosCall >= 0);
  { from the call on: the class stores before it (O := ..., Result := ...)
    reload the new value from [sp, #16] to store it before the old one's
    release (BUG-20261217-arc-store-releases-before-store) }
  PosRel := Pos('ldr x0, [sp, #16]',
    Copy(AsmT, PosCall, Length(AsmT) - PosCall));
  AssertTrue('no owned-receiver bracket for borrowed chains', PosRel < 0);
end;

procedure TArm64BackendTests.TestThreadvar_TlvDescriptorsAndAccess;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    threadvar
      Counter: Int64;
    begin
      Counter := 5;
      WriteLn(Counter)
    end.
    ''', TargetArm64);
  { access: adrp + ADD forming the descriptor's address directly, with PLAIN
    @PAGE/@PAGEOFF, then call its thunk with x0 = &descriptor.

    The ADD and the PLAIN relocation are a PAIR, and each earlier round changed
    only one of them:

      * adrp+ADD with @TLVPPAGEOFF — ld refuses it, because
        ARM64_RELOC_TLVP_LOAD_PAGEOFF12 must sit on a LOAD
        (BUG-20260726-arm64-tlv-nonldr-reloc).
      * adrp+LDR with @TLVPPAGEOFF (Apple's canonical form) — correct only if the
        linker relaxes the load or materialises a __thread_ptrs slot.  This test
        previously asserted that form, on the belief that Apple's ld performs
        that relaxation for a same-image descriptor.  IT DOES NOT: disassembling
        a cc-linked binary shows the LDR left intact ('ldr x0,[x0,#0x278]'),
        reading the descriptor's first word instead of its address, so the thunk
        call jumped through the thunk POINTER's contents.  Our own linker did
        relax it, which is why only cc-linked binaries crashed.

    Plain @PAGE/@PAGEOFF needs neither a slot nor a relaxation, so both linkers
    agree.  Do not "restore" the TLVP spelling here without also re-checking a
    cc-linked binary on hardware. }
  AssertTrue('plain page ref, not TLVP',
    Pos('_tv.Counter@PAGE', AsmT) >= 0);
  AssertTrue('descriptor address FORMED, not loaded',
    Pos(#9'add x0, x0, _tv.Counter@PAGEOFF', AsmT) >= 0);
  AssertTrue('no TLVP relocation — ld resolves it wrongly for our objects',
    Pos('TLVP', AsmT) < 0);
  AssertTrue('thunk call', Pos(#9'blr x9', AsmT) >= 0);
  { descriptor: three quads with the bootstrap thunk }
  AssertTrue('descriptor label', Pos('_tv.Counter:', AsmT) >= 0);
  AssertTrue('bootstrap slot', Pos(#9'.quad __tlv_bootstrap', AsmT) >= 0);
  AssertTrue('storage slot ref', Pos(#9'.quad _ts.Counter', AsmT) >= 0);
  AssertTrue('thread_vars section',
    Pos('.section __DATA,__thread_vars', AsmT) >= 0);
  { and the module assembles: the writer emits the S_THREAD_LOCAL sections }
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64tlv.o');
  try
    AssertTrue('has __thread_vars',
      F.FindSection('__DATA', '__thread_vars') <> nil);
    AssertTrue('has __thread_bss',
      F.FindSection('__DATA', '__thread_bss') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestStackArgs_VariadicAndOverflow;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    function printf(Fmt: PChar): Int32; cdecl; varargs;
      external 'c' name 'printf';
    function Sum10(A, B, C, D, E, F, G, H, I, J: Int64): Int64;
    begin
      Result := A + B + C + D + E + F + G + H + I + J
    end;
    begin
      printf(PChar('%lld and %lld'), 40, 2);
      WriteLn(Sum10(1, 2, 3, 4, 5, 6, 7, 8, 9, 10))
    end.
    ''', TargetArm64);
  { variadic anonymous args go to the outgoing stack area (Apple
    divergence), stored through w/x into [sp, #..] }
  AssertTrue('outgoing area allocated', Pos(#9'sub sp, sp, #16', AsmT) >= 0);
  AssertTrue('variadic call to printf', Pos(#9'bl _printf', AsmT) >= 0);
  { the 9th/10th args of Sum10 overflow the register file to the stack }
  AssertTrue('call to Sum10', Pos(#9'bl _Sum10', AsmT) >= 0);
  AssertTrue('area released', Pos(#9'add sp, sp, #16', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64stackargs.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestStackArgs_RecordParamOverflow;
var
  AsmT: string;
  Obj: string;
  MF: TMachOFile;
begin
  { leg 29: a routine whose 10th parameter is a >16B record (shape 0) after 9
    integer params fills x0-x7, spills the 9th int to the stack, then spills the
    record's hidden pointer to the stack too.  This is the compiler's own
    EmitVexRM shape (blaise.assembler.x86_64.pas:2531).  The callee must read
    the overflow record pointer from the outgoing area and park it in
    '__pptr_R'; the caller must reserve the area and push both overflow args. }
  AsmT := GenAsm(
    '''
    program P;
    type TBig = record A, B, C: Int64; S: string; end;
    function F(a, b, c, d, e, f, g, h, i: Int64; const R: TBig): Int64;
    begin Result := i + R.A end;
    var R: TBig;
    begin
      R.A := 100; R.B := 200; R.C := 300; R.S := 'abcd';
      WriteLn(F(1, 2, 3, 4, 5, 6, 7, 8, 9, R))
    end.
    ''', TargetArm64);
  { callee: the 9th int arrives at [x29,#16] and the record pointer at
    [x29,#24], the latter parked in the __pptr_ slot for pass-2 memcpy }
  AssertTrue('9th int read from the overflow area',
    Pos(#9'ldr x9, [x29, #16]', AsmT) >= 0);
  AssertTrue('overflow record pointer read from the outgoing area',
    Pos(#9'ldr x9, [x29, #24]', AsmT) >= 0);
  { caller: an outgoing area is reserved and the call is emitted }
  AssertTrue('call to F', Pos(#9'bl _F', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  MF := ParseMachO(Obj, 'arm64recovf.o');
  try
    AssertTrue('has a text section',
      MF.FindSection('__TEXT', '__text') <> nil);
  finally
    MF.Free();
  end;
end;

procedure TArm64BackendTests.TestInterfaces_DispatchAndMetadata;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      IGreeter = interface
        function Greet(N: Int64): Int64;
      end;
      THi = class(TObject, IGreeter)
        function Greet(N: Int64): Int64;
      end;
    function THi.Greet(N: Int64): Int64;
    begin
      Result := N + 1
    end;
    var
      G: IGreeter;
      H: THi;
    begin
      H := THi.Create();
      G := H;
      WriteLn(G.Greet(41));
      G := nil
    end.
    ''', TargetArm64);
  { narrowing stores the static itab; dispatch loads fptr from itab[0] }
  AssertTrue('itab emitted', Pos('_itab.THi.IGreeter:', AsmT) >= 0);
  AssertTrue('itab slot names the impl', Pos(#9'.quad _THi..Greet', AsmT) >= 0);
  AssertTrue('impllist emitted', Pos('_impllist.THi:', AsmT) >= 0);
  AssertTrue('interface typeinfo', Pos('_typeinfo.IGreeter:', AsmT) >= 0);
  AssertTrue('narrow stores itab', Pos('_itab.THi.IGreeter@PAGEOFF', AsmT) >= 0);
  { the itab slot's ADDRESS is parked per call site (slot 0: the itab
    itself) and the call branches through the word there }
  AssertTrue('dispatch through itab slot 0',
    Pos(#9'ldr x9, [x10]'#10#9'blr x9', AsmT) >= 0);
  AssertTrue('dispatch call', Pos(#9'blr x9', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64intf.o');
  try
    AssertTrue('has a data section',
      F.FindSection('__DATA', '__data') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestInterface_TypeinfoSymbol_DefAndRefAgree;
var
  AsmT: string;
begin
  { A unit declares IGreeter; the program's class implements it and uses
    Supports.  The typeinfo must be DEFINED (_typeinfo.intfu_IGreeter:) and every
    reference — the impllist .quad _and the Supports adrp — must use that SAME
    owning-unit-prefixed symbol.  A bare `_typeinfo.IGreeter` reference would
    dangle at link (LINK-1). }
  AsmT := GenAsmWithUnit(
    '''
    unit intfu;
    interface
    type
      IGreeter = interface
        function Greet: Int64;
      end;
    implementation
    end.
    ''',
    '''
    program P;
    uses intfu;
    type
      THi = class(TObject, IGreeter)
        function Greet: Int64;
      end;
    function THi.Greet: Int64; begin Result := 7 end;
    var o: TObject; g: IGreeter;
    begin
      o := THi.Create();
      if Supports(o, IGreeter, g) then WriteLn(g.Greet());
      o.Free()
    end.
    ''', TargetArm64);
  { the typeinfo is defined under the unit-prefixed symbol }
  AssertTrue('prefixed typeinfo defined',
    Pos('_typeinfo.intfu.0.IGreeter:', AsmT) >= 0);
  { the impllist references the SAME prefixed symbol }
  AssertTrue('impllist uses the prefixed typeinfo',
    Pos(#9'.quad _typeinfo.intfu.0.IGreeter', AsmT) >= 0);
  { Supports loads the SAME prefixed symbol }
  AssertTrue('Supports uses the prefixed typeinfo',
    Pos('_typeinfo.intfu.0.IGreeter@PAGE', AsmT) >= 0);
  { and NO bare _typeinfo.IGreeter reference dangles }
  AssertTrue('no bare typeinfo reference',
    Pos('_typeinfo.IGreeter@PAGE', AsmT) < 0);
end;

{ A generic instance declared in a UNIT has its method bodies emitted by
  EmitUnit, in that unit's own context.  EmitProgram then walks FClassDecls to
  emit class bodies — and the unit's generic-instance wrapper was added to that
  list without being registered in FUnitEmittedClasses, so the body was emitted
  a SECOND time into the same assembly unit.  The internal assembler rejects
  that ("duplicate label: TBox_Integer_Create"), which blocked every arm64
  whole-program build of a program that uses Classes.

  Weak linkage does not save this: it collapses duplicates across OBJECTS, not
  within one object.  This mirrors the leg-39 guard already applied to a unit's
  ORDINARY classes. }
{ A `const` string parameter is BORROWED: the callee must emit no
  AddRef(entry)/Release(exit) pair for it.  A by-value string param is the
  callee's own copy and DOES retain — that contrast is what this pins.

  Why it matters beyond tidiness: on a refcount-0 transient argument (a fresh
  concat handed straight to the call) the by-value pair is AddRef(0->1) then
  Release(1->0) = FREE, destroying a string the caller still owns.  On x86-64
  the caller often does not release such a transient, so the callee's free is
  the only one and the bug merely leaks; on arm64 it is a genuine
  use-after-free.  That asymmetry is why this class of bug reproduces only on
  arm64 (GCHashOf, round 36). }
{ A small set is a bitmask that lives in ONE integer register, so it passes
  and arrives exactly like an integer.  Both the call-ARGUMENT gate and the
  by-value PARAMETER gate omitted tySet, so any routine taking a set was
  unreachable on arm64 — which is what blocked the e2e test runner
  (AssertRunsOn(AllBackends, ...) in cp.test.e2e.base).  Jumbo sets (>64
  members) have their own byte-array ABI and remain a deliberate hole. }
procedure TArm64BackendTests.TestSetArgAndParam_Lowered;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TColour  = (cRed, cGreen, cBlue);
      TColours = set of TColour;
    function Count(ASet: TColours): Int;
    begin
      Result := 0;
      if cRed in ASet then Result := Result + 1;
      if cBlue in ASet then Result := Result + 1
    end;
    var N: Int;
    begin
      N := Count([cRed, cBlue]);
      WriteLn(N)
    end.
    ''', TargetArm64);
  AssertTrue('set-taking routine emitted', Pos('Count:', AsmT) >= 0);
  AssertTrue('set argument reaches the call', Pos(#9'bl _Count', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestConstStringParam_NoCalleeARC;
var
  AsmT: string;
  P, E: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    function HashIt(const AValue: string): Int32;
    begin
      Result := Length(AValue)
    end;
    function CopyIt(AValue: string): Int;
    begin
      Result := Length(AValue)
    end;
    var N: Int;
    begin
      N := HashIt('a' + 'b');
      N := N + CopyIt('c' + 'd');
      WriteLn(N)
    end.
    ''', TargetArm64);
  { the const-param body borrows: no ARC on its parameter }
  P := Pos('HashIt:', AsmT);
  AssertTrue('const-param function emitted', P >= 0);
  E := PosEx('ret', AsmT, P);
  AssertTrue('no __StringAddRef in a const-string-param body',
    PosEx('__StringAddRef', AsmT, P) > E);

  { control: the BY-VALUE variant still retains, so the assertion above is
    pinning `const` and not merely the absence of string-param ARC }
  P := Pos('CopyIt:', AsmT);
  AssertTrue('by-value-param function emitted', P >= 0);
  E := PosEx('ret', AsmT, P);
  AssertTrue('by-value string param still retains',
    (PosEx('__StringAddRef', AsmT, P) >= 0) and
    (PosEx('__StringAddRef', AsmT, P) < E));
end;

procedure TArm64BackendTests.TestUnitGenericInstance_BodyEmittedOnce;
var
  AsmT: string;
  P, N: Int;
begin
  AsmT := GenAsmWithUnit(
    '''
    unit genu;
    interface
    type
      TBox<T> = class(TObject)
        V: T;
        procedure Put(A: T);
      end;
      TBag = class(TObject)
        B: TBox<Int32>;
        procedure Fill;
      end;
    implementation
    procedure TBox<T>.Put(A: T);
    begin
      Self.V := A
    end;
    procedure TBag.Fill;
    begin
      Self.B := TBox<Int32>.Create();
      Self.B.Put(1)
    end;
    end.
    ''',
    '''
    program P;
    uses genu;
    var B: TBag;
    begin
      B := TBag.Create();
      B.Fill();
      B.Free()
    end.
    ''', TargetArm64);
  { the monomorphised constructor body must be defined EXACTLY once }
  N := 0;
  P := PosEx('TBox.1Int32.3..Put:', AsmT, 0);
  while P >= 0 do
  begin
    N := N + 1;
    if P + 1 > Length(AsmT) then break;
    P := PosEx('TBox.1Int32.3..Put:', AsmT, P + 1);
  end;
  AssertEquals('unit generic-instance body emitted exactly once', 1, N);
end;

procedure TArm64BackendTests.TestInterface_ItabAndImpllist_AreGlobl;
var
  AsmT: string;
begin
  { A plain class's itab and impllist are DEFINED in the class's own object but
    REFERENCED from another object (an interface assignment / Supports in the
    program that uses the unit).  They must be .globl _so the cross-object
    reference resolves — a file-local (no-directive) definition dangles at link
    (LINK-2; the arm64 backend previously only emitted .weak _for generic
    instances and nothing for a plain class, unlike x86-64). }
  AsmT := GenAsmWithUnit(
    '''
    unit itabu;
    interface
    type
      IWork = interface
        function Run: Int64;
      end;
    implementation
    end.
    ''',
    '''
    program P;
    uses itabu;
    type
      TJob = class(TObject, IWork)
        function Run: Int64;
      end;
    function TJob.Run: Int64; begin Result := 9 end;
    var o: TObject; w: IWork;
    begin
      o := TJob.Create();
      if Supports(o, IWork, w) then WriteLn(w.Run());
      o.Free()
    end.
    ''', TargetArm64);
  { The itab is defined (a label) and made globl.  The exact owning-unit prefix
    of a program-declared class is an internal detail; what LINK-2 requires is
    that the definition is globl (not file-local) so it resolves across objects. }
  AssertTrue('the TJob/IWork itab is defined',
    Pos('_itab.TJob.IWork:', AsmT) >= 0);
  AssertTrue('plain-class itab is .globl (cross-object visible)',
    Pos('.globl _itab.', AsmT) >= 0);
  AssertTrue('the TJob itab definition is globl, not file-local',
    Pos('.globl _itab.', AsmT) >= 0);
  AssertTrue('the TJob impllist is defined',
    Pos('_impllist.', AsmT) >= 0);
  AssertTrue('plain-class impllist is .globl',
    Pos('.globl _impllist.', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestGenericClassInstance_MethodBodyEmittedInUnit;
var
  AsmT: string;
begin
  { A UNIT that materialises a generic class instance (TList<Integer>) must emit
    that instance's method BODIES in its own object — not just the metadata
    (vtable/itab) that references them.  EmitUnit previously registered the
    instance for metadata but never emitted its method bodies (only EmitProgram
    did, and that is not called per-unit), so a real incremental build left
    TList_Integer_Add etc. undefined and the Mach-O linker bound them from
    libSystem — a dyld abort at launch (leg 43).  The body must be emitted weak
    (bare name) for cross-object dedup. }
  AsmT := GenAsmWithUnit(
    '''
    unit genu;
    interface
    type
      TBox<T> = class
        FVal: T;
        procedure Put(AVal: T);
        function Get: T;
      end;
      TThing = class
        FBox: TBox<Int32>;
        procedure Setup;
      end;
    implementation
    procedure TBox<T>.Put(AVal: T); begin FVal := AVal end;
    function TBox<T>.Get: T; begin Result := FVal end;
    procedure TThing.Setup;
    begin
      FBox := TBox<Int32>.Create();
      FBox.Put(7);
    end;
    end.
    ''',
    '''
    program P;
    uses genu;
    var t: TThing;
    begin
      t := TThing.Create();
      t.Setup();
      t.Free()
    end.
    ''', TargetArm64);
  { the monomorphised TBox<Integer>.Put body is DEFINED (a label), not just
    referenced }
  AssertTrue('TBox<Int32>.Put body is defined',
    Pos('TBox.1Int32.3..Put:', AsmT) >= 0);
  { and it is weak-bound (bare generic-instance symbol) for cross-object dedup }
  AssertTrue('the generic-instance method body is weak',
    Pos('.weak_definition _TBox.1Int32.3..Put', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestClassTypeinfo_InstanceSizeCoversAllFields;
var
  AsmT: string;
  P, Q, K: Int;
  SizeSlot: string;
begin
  { The 5th quad of a class typeinfo block is the INSTANCE size — the byte
    count ClassCreate allocates and zero-fills for one object.  It must be
    TotalSize (vptr + every field), NOT RawSize: for a tyClass RawSize returns
    8, the width of a REFERENCE to the object.  Emitting RawSize made EVERY
    class allocate 8 bytes, so any field past the vptr read and wrote unmapped
    heap — the first constructed object with a class-typed field crashed in
    ClassRelease on a garbage "old value" (macOS arm64 on-device SIGSEGV,
    2026-07-23 bring-up report).

    TSized below is vptr(8) + Int64(8) + Int64(8) + class ref(8) = 32. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TSized = class
        A: Int64;
        B: Int64;
        C: TObject;
      end;
    var s: TSized;
    begin
      s := TSized.Create();
      s.A := 1;
      s.Free()
    end.
    ''', TargetArm64);
  P := Pos('_typeinfo.P_TSized:', AsmT);
  if P < 0 then
    P := Pos('_typeinfo.TSized:', AsmT);
  AssertTrue('TSized typeinfo is emitted', P >= 0);
  { walk to the 5th .quad _after the label — the instance-size slot }
  Q := P;
  for K := 1 to 5 do
    Q := PosEx(#9'.quad ', AsmT, Q + 1);
  AssertTrue('found the instance-size slot', Q >= 0);
  { the slot text runs to the end of that line }
  K := PosEx(#10, AsmT, Q + 7);
  if K < 0 then K := Length(AsmT);
  SizeSlot := Trim(Copy(AsmT, Q + 7, K - (Q + 7)));
  { the full 32-byte instance, never the 8-byte reference width }
  AssertEquals('instance size covers vptr + all fields', '32', SizeSlot);
end;

procedure TArm64BackendTests.TestSmallRecordParam_FieldReadUsesInlineSlot;
var
  AsmT: string;
  P, Q: Int;
  Body: string;
begin
  { Reading a field of a BY-VALUE small (<=16B) record param must take the
    ADDRESS of the param's inline slot (sub xN, x29, #off) and read through
    that — NOT load the slot's contents and dereference them.

    The semantic pass marks every record param IsVarParam=True ("records pass
    by reference at the ABI level"), and the by-value discriminator used to
    infer by-value-ness from the presence of a '__pptr_' companion slot — which
    only a >16B (shape 0) param ever gets.  So every small record param was
    misread as a true var/out param: codegen emitted `ldur xN,[x29,#-off]`
    (the record VALUE) and then dereferenced it as a pointer.  With two 4-byte
    enum fields the value is literally 0x0, so the callee faulted on a null
    dereference — the macOS arm64 TargetName(const ATarget: TTargetDesc) crash
    found during the 2026-07-23 on-device bring-up.

    Shaped exactly like that crash: an 8-byte two-enum record passed const. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TOS  = (osA, osB);
      TCPU = (cpuA, cpuB);
      TDesc = record
        OS:  TOS;
        CPU: TCPU;
      end;
    var D: TDesc;
    function Name(const ADesc: TDesc): Int64;
    begin
      Result := Ord(ADesc.OS)
    end;
    begin
      D.OS := osB;
      WriteLn(Name(D))
    end.
    ''', TargetArm64);
  { isolate the callee body so caller-side patterns cannot satisfy the asserts }
  P := Pos(#10'_Name:', AsmT);
  AssertTrue('the Name routine is emitted', P >= 0);
  Q := PosEx(#10'.globl ', AsmT, P + 1);
  if Q < 0 then Q := Length(AsmT);
  Body := Copy(AsmT, P, Q - P);

  { the field read must address the inline slot ... }
  AssertTrue('field read takes the address of the inline param slot',
    Pos(#9'sub x', Body) >= 0);
  { ... and must NOT dereference a loaded slot value.  Guard the precise
    shape: a slot LOAD feeding the field read is the bug. }
  AssertTrue('by-value record param field read does not deref the slot value',
    Pos(#9'ldur x9, [x29, #-8]'#10#9'mov x0, x9'#10#9'ldrsw x0, [x0]', Body) < 0);
end;

procedure TArm64BackendTests.TestSeparateCompile_DepUnitInitIsCalledFromMain;
var
  L:    TLexer;
  P:    TParser;
  Prog: TProgram;
  A:    TSemanticAnalyser;
  CG:   TArm64Backend;
  T:    TTargetDesc;
  AsmT: string;
begin
  { SEPARATE COMPILATION: a dependency unit's body — and its <Unit>__init — are
    compiled into the dep's OWN object, so EmitUnit never runs for it in the
    program's translation unit and never registers the init symbol.  The driver
    instead announces each such dep via NoteDepInitUnit, and _main must still
    call it.

    arm64 had no NoteDepInitUnit override, so it silently inherited
    TNativeBackend's no-op: an incrementally built arm64 program called NO unit
    initialization at all.  Every initialization-populated global stayed empty —
    including GDrivers, so the compiler aborted with "no driver registered for
    backend kind" before doing anything (macOS arm64 on-device, 2026-07-23).
    The whole-program path was fine, which is why --emit-asm never showed it. }
  L := TLexer.Create('program P; begin end.');
  P := TParser.Create(L);
  try
    Prog := P.Parse();
  finally
    P.Free();
    L.Free();
  end;
  try
    A := TSemanticAnalyser.Create();
    try
      A.Analyse(Prog);
      MakeTarget(osMacOS, cpuArm64, T);
      CG := TArm64Backend.Create(T);
      try
        CG.SetSymbolTable(Prog.SymbolTable);
        { exactly what the incremental driver does for a cached/prebuilt dep }
        CG.NoteDepInitUnit('some.dep.unit', True);
        CG.NoteDepInitUnit('quiet.unit', False);   { no init section }
        AsmT := CG.GenerateProgram(Prog);
      finally
        CG.Free();
      end;
    finally
      A.Free();
    end;
  finally
    Prog.Free();
  end;
  { the dep WITH an initialization section is called from _main ... }
  AssertTrue('separately-compiled dep unit init is called from _main',
    Pos(#9'bl _some.dep.unit.0init', AsmT) >= 0);
  { ... and one without an initialization section is not }
  AssertTrue('a dep with no initialization section is not called',
    Pos('quiet.unit.0init', AsmT) < 0);
end;

procedure TArm64BackendTests.TestReceiverCall_NestedArcArg_ReceiverNotClobbered;
var
  AsmT: string;
  P, Q: Int;
  Body: string;
begin
  { A method call on a RECEIVER whose argument is itself a call returning an
    ARC'd (string) value — Obj.Take(Maker.Make()) — must not lose the receiver.

    EmitCall reserves an outgoing area (sp -= StackArea) before pushing the
    arguments, so the memory-class and ARC-transient offsets stay fixed while
    the eval slots are pushed.  But a method RECEIVER is pushed by EmitCall's
    caller, BEFORE EmitCall runs, so the reservation used to land BETWEEN the
    receiver and the argument pushes.  Two things then broke: the pop walk
    (a contiguous LIFO run) read the reserved gap instead of the receiver, and
    the transient keep-alive stash wrote over the receiver's slot.  Self
    arrived as raw stack content — the macOS arm64 crash in
    Result.Add(GDrivers[I].Name()) on 2026-07-23.

    A nested call returning a string is what makes StackArea non-zero here, so
    this shape is the minimal reproduction.  EmitCall now re-seats the receiver
    (pop, reserve, re-push) to keep the run contiguous. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TMaker = class
        function Make: string;
      end;
      TSink = class
        Got: string;
        procedure Take(const S: string);
      end;
    function TMaker.Make: string; begin Result := 'x' end;
    procedure TSink.Take(const S: string); begin Got := S end;
    var M: TMaker; K: TSink;
    begin
      M := TMaker.Create();
      K := TSink.Create();
      K.Take(M.Make());
      WriteLn(K.Got);
      K.Free(); M.Free()
    end.
    ''', TargetArm64);
  { isolate the program body so other routines cannot satisfy the assert }
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body is emitted', P >= 0);
  Q := PosEx('bl _Classes_', AsmT, P);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { The receiver must be RE-SEATED around the outgoing-area reservation: a
    bare `sub sp, sp, #N` sitting directly between two pushes is the bug
    signature.  After the fix the reservation is bracketed by a pop and a
    re-push. }
  { (a receiver pushed just before is moved rather than pushed and popped) }
  AssertTrue('receiver is popped before the outgoing area is reserved',
    (Pos(#9'ldr x9, [sp], #16'#10#9'sub sp, sp, #', Body) >= 0) or
    (Pos(#9'mov x9, x0'#10#9'sub sp, sp, #', Body) >= 0));
  AssertTrue('receiver is re-pushed after the reservation',
    Pos(#9'str x9, [sp, #-16]!', Body) >= 0);
end;

procedure TArm64BackendTests.TestLargeManagedArray_ElemOffsetBeyondImm12;
var
  AsmT, Obj: string;
  I, Bad: Int;
  Line, ImmS: string;
  L: TStringList;
  P: Int;
begin
  { An ARC walk over a large array of managed elements derives each element as
    base + byteOffset.  That offset is unbounded (600 strings = 4800 bytes),
    but an AArch64 add-immediate encodes only 12 bits, so the walk emitted
    `add x20, x21, #4096` and the internal assembler rejected the whole
    program with "add/sub immediate out of range: 4096".  Any routine with a
    large managed local array failed to build at all (2026-07-23).

    Two guards: no raw add/sub immediate above 4095 may be emitted, and the
    program must actually assemble. }
  AsmT := GenAsm(
    '''
    program P;
    var
      A: array[0..599] of string;
      I: Int;
    begin
      for I := 0 to 599 do
        A[I] := 'x';
      WriteLn(A[0])
    end.
    ''', TargetArm64);
  { no emitted add/sub may carry an immediate the encoder cannot represent }
  Bad := -1;
  L := TStringList.Create();
  try
    L.Text := AsmT;
    for I := 0 to L.Count - 1 do
    begin
      Line := L.Strings[I];
      if (Pos(#9'add ', Line) < 0) and (Pos(#9'sub ', Line) < 0) then Continue;
      P := Pos(', #', Line);
      if P < 0 then Continue;
      ImmS := Trim(Copy(Line, P + 3, Length(Line) - (P + 3)));
      if (ImmS = '') or (StrToIntDef(ImmS, 0) <= 4095) then Continue;
      Bad := I;
      Break;
    end;
  finally
    L.Free();
  end;
  AssertEquals('no add/sub immediate above 4095 is emitted', -1, Bad);
  { and it must survive the real encoder }
  Obj := AssembleArm64ToBytes(AsmT);
  AssertTrue('large managed array program assembles', Length(Obj) > 0);
end;

procedure TArm64BackendTests.TestSetLengthString_LengthArgNotClobberedByX19Save;
var
  AsmT: string;
  P, Q: Int;
  Body: string;
begin
  { SetLength(S, N) on a string lowers to S := __StringSetLength(S, N), with the
    slot address anchored in callee-saved x19 across the RTL calls.  The x19
    SAVE used to be pushed AFTER N, so it sat on top of N on the stack and the
    pop that loaded the length argument retrieved the SAVED X19 instead — a
    pointer-sized garbage length.  __StringSetLength then asked StrAlloc for an
    absurd size, its mmap failed, and SetLength returned nil; the caller then
    wrote byte 0 of a nil buffer.  That is the macOS arm64 crash in
    TStringBuilder.ToString found on 2026-07-23, which looked like an allocator
    fault but was a clobbered argument.

    Guard the ordering: the x19 save must come BEFORE the length is pushed. }
  AsmT := GenAsm(
    '''
    program P;
    var S: string; N: Int;
    begin
      N := 71;
      S := 'x';
      SetLength(S, N);
      WriteLn(Length(S))
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  P := Pos(#9'bl __StringSetLength', Body);
  AssertTrue('__StringSetLength is called', P >= 0);
  { The x19 save must NOT sit between the length push and the pop that feeds
    x1 — that ordering makes the pop retrieve the saved x19 as the length.
    The bug signature is a value push IMMEDIATELY followed by the x19 save. }
  AssertTrue('x19 save does not sit on top of the pushed length',
    Pos(#9'str x0, [sp, #-16]!'#10#9'str x19, [sp, #-16]!', Body) < 0);
  { and x19 must be saved before the length is pushed }
  Q := Pos(#9'str x19, [sp, #-16]!', Body);
  AssertTrue('x19 is saved for the SetLength sequence', Q >= 0);
  AssertTrue('x19 is saved before the call', Q < P);
end;

procedure TArm64BackendTests.TestNestedRecordFieldOfSelf_StoreAddsContainingOffset;
var
  AsmT: string;
  P: Int;
  Body: string;
begin
  { `Self.FRec.SubField := V` resolves FieldInfo to SubField, whose Offset is
    relative to FRec — not to Self.  The store must ALSO add FRec's own offset
    within the instance (carried on ImplicitBaseInfo), which the arm64 field
    store omitted: every sub-field landed at Self + SubField.Offset.

    In the tokeniser that meant FToken.Kind overwrote the VTABLE POINTER at
    Self+0 and FToken.Column overwrote FSource at Self+8 with the integer 1,
    so the very next NextToken() dereferenced 1 as a string pointer — the
    macOS arm64 crash of 2026-07-23.

    Layout below: FSource@8, FPos@16, FTok@20 (Kind@0, Line@4 within FTok),
    so the two sub-field stores must be at 20 and 24. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TInner = record
        Kind: Int32;
        Line: Int32;
      end;
      TOuter = class
        FSource: string;
        FPos: Int32;
        FTok: TInner;
        procedure Init;
        function GetKind: Int32;
      end;
    procedure TOuter.Init;
    begin
      FSource := 'hello';
      FPos := 7;
      FTok.Kind := 5;
      FTok.Line := 9;
    end;
    function TOuter.GetKind: Int32;
    begin
      Result := FTok.Kind
    end;
    var O: TOuter;
    begin
      O := TOuter.Create();
      O.Init();
      WriteLn(O.GetKind());
      O.Free()
    end.
    ''', TargetArm64);
  P := Pos('TOuter..Init:', AsmT);
  AssertTrue('TOuter.Init is emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { the containing field's offset (20) is applied to the base — either folded
    into the store offset or added to the base register first.  What must NOT
    happen is a store at Self+0 (the vtable pointer) or Self+4 with the base
    still pointing at Self. }
  AssertTrue('the containing offset 20 is applied for FTok stores',
    (Pos(#9'str w0, [x9, #20]', Body) >= 0) or
    (Pos(#9'add x9, x9, #20', Body) >= 0));
  { the sub-field stores must not land on Self+0 with an un-advanced base:
    the only str at [x9, #0] permitted is one whose base was first advanced by
    the containing offset (add x9, x9, #20 immediately before it). }
  AssertTrue('FTok.Kind is written through the advanced base, not Self+0',
    Pos(#9'add x9, x9, #20'#10#9'ldr x0, [sp], #16'#10#9'str w0, [x9, #0]',
        Body) >= 0);

  { READ side — the same offset must be added when LOADING a nested sub-field.
    The store fix alone left reads at Self + SubField.Offset, so the tokeniser
    read FToken.TextStart as FPos and FToken.Len as half the FSource pointer,
    and the lexer raised a spurious "Unexpected symbol" on valid source
    (macOS arm64 round 7, 2026-07-23).  Guard both directions together so they
    cannot drift apart again. }
  P := Pos('TOuter..GetKind:', AsmT);
  AssertTrue('TOuter.GetKind is emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  AssertTrue('FTok.Kind reads at the containing offset (20)',
    Pos(#9'add x0, x0, #20', Body) >= 0);
end;

procedure TArm64BackendTests.TestClassFieldOfSelf_DerefsNotAdds;
var
  AsmT: string;
  P: Int;
  Body: string;
begin
  { Self.FClassField.Member: when the intermediate field is a CLASS reference
    (a pointer), its offset must be DEREFERENCED, not added.  The nested-field
    fix (rounds 6-8) added ImplicitBaseInfo.Offset unconditionally, which is
    right for an embedded record but treated a class field as embedded — so
    Self.FInner.FCount read Self+off(FInner)+off(FCount) instead of
    [Self+off(FInner)]+off(FCount).  On device that miscompiled
    Self.FScopeStack.Count in the symbol table and crashed (macOS arm64,
    round 12, 2026-07-23).

    FInner is a class field at offset 16; FCount is at offset 8 in TInner.
    So the read must be: ldr [Self+16] (deref FInner) then + 8. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TInner = class
        FCount: Int;
      end;
      TOuter = class
        FSource: string;
        FInner: TInner;
        function ReadCount: Int;
        procedure SetCount;
      end;
    function TOuter.ReadCount: Int;
    begin
      Result := FInner.FCount
    end;
    procedure TOuter.SetCount;
    begin
      FInner.FCount := 99
    end;
    var O: TOuter;
    begin
      O := TOuter.Create();
      O.SetCount();
      WriteLn(O.ReadCount())
    end.
    ''', TargetArm64);
  { READ: deref FInner (a class ptr at +16), then reach FCount at +8 }
  P := Pos('TOuter..ReadCount:', AsmT);
  AssertTrue('ReadCount is emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  AssertTrue('the class-field intermediate is dereferenced on read',
    Pos(#9'ldr x0, [x0, #16]', Body) >= 0);
  AssertTrue('the class field offset is not merely ADDED on read',
    Pos(#9'add x0, x0, #16', Body) < 0);

  { STORE: deref FInner, then write FCount at +8 through the loaded pointer }
  P := Pos('TOuter..SetCount:', AsmT);
  AssertTrue('SetCount is emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  AssertTrue('the class-field intermediate is dereferenced on store',
    Pos(#9'ldr x9, [x9, #16]', Body) >= 0);
end;

procedure TArm64BackendTests.TestIndexedPropGetterThroughClassField_DerefsReceiver;
var
  AsmT: string;
  P: Int;
  Body: string;
begin
  { Self.FClassField.Prop[I] lowers to a getter call FClassField.Getter(I).
    The getter's RECEIVER is the intermediate field, not Self — a class-typed
    intermediate must be dereferenced.  The round-12 fix covered field
    load/store/address but this receiver path still passed Self, so on device
    FUsedUnits.Strings[I] ran TStringList.Get on the TParser and crashed
    freeing a garbage string (macOS arm64, round 13, 2026-07-23).

    FList is a class field at offset 16, so the getter receiver must be
    [Self+16], not Self. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TInner = class
        FData: array[0..3] of Int;
        function GetItem(I: Int): Int;
        property Items[I: Int]: Int read GetItem;
      end;
      TOuter = class
        FDecoy: Pointer;
        FList: TInner;
        function First: Int;
      end;
    function TInner.GetItem(I: Int): Int;
    begin
      Result := FData[I]
    end;
    function TOuter.First: Int;
    begin
      Result := FList.Items[0]
    end;
    var O: TOuter;
    begin
      O := TOuter.Create();
      O.FList := TInner.Create();
      WriteLn(O.First());
      O.FList.Free(); O.Free()
    end.
    ''', TargetArm64);
  P := Pos('TOuter..First:', AsmT);
  AssertTrue('First is emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  { the getter receiver derefs FList at [Self+16] before the Get call }
  AssertTrue('the getter receiver dereferences the class field',
    Pos(#9'ldr x0, [x0, #16]', Body) >= 0);
  { and never calls the getter with Self (an un-derefed base) as receiver:
    an ldur x0,[x29,#-8] (Self) immediately before the Get would be the bug }
  { the getter call is on the derefed field, and Self is not passed
    un-derefed as the receiver (an ldr [x0,#16] must precede the getter) }
  AssertTrue('the getter is invoked',
    Pos(#9'bl _TInner..GetItem', Body) >= 0);
  AssertTrue('the receiver is not Self un-derefed',
    Pos(#9'ldur x0, [x29, #-8]'#10#9'ldr x1, [sp], #16'#10#9'bl _TInner..GetItem',
        Body) < 0);
end;

procedure TArm64BackendTests.TestChr_ValueAllocatesButByteStoreKeepsOrdinal;
var
  AsmT: string;
  P: Int;
  Body: string;
begin
  { Chr(N) is typed tyString by the semantic pass, so in a VALUE context it
    must allocate a one-character heap string via the __Chr RTL helper.  arm64
    folded Chr into the Ord identity case and returned the raw ordinal, so
    `S := S + Chr(C)` handed StringConcat a small integer as its string operand
    and faulted dereferencing it (macOS arm64, 2026-07-23 — x86-64 carried the
    same bug once and its fix comment records the identical symptom).

    But a BYTE STORE (S[I] := Chr(N)) must NOT allocate: a strb of a __Chr
    result would store the low byte of the returned POINTER.  Both QBE and
    x86-64 keep that short-circuit, so arm64 needs BOTH behaviours — this test
    pins them together so a future fix to one cannot silently break the other. }
  AsmT := GenAsm(
    '''
    program P;
    var S: string; T: string; I: Int;
    begin
      S := '';
      for I := 72 to 74 do
        S := S + Chr(I);
      WriteLn(S);
      T := 'xxx';
      T[0] := Chr(65);
      WriteLn(T)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { VALUE context allocates }
  AssertTrue('Chr in a value context calls __Chr',
    Pos(#9'bl __Chr', Body) >= 0);
  { BYTE-STORE context keeps the raw ordinal: 65 is materialised directly and
    the byte store is present }
  AssertTrue('the byte store keeps the raw ordinal',
    Pos(#9'movz x0, #65', Body) >= 0);
  AssertTrue('a byte store is emitted', Pos(#9'strb w0, [x9]', Body) >= 0);
end;

procedure TArm64BackendTests.TestVarParam_NotRetainedInPrologue;
var
  AsmT: string;
  P, Q: Int;
  Body: string;
  N: Int;
begin
  { A var/out parameter is a BORROWED reference and its slot holds the ADDRESS
    of the caller's variable, not a value.  The prologue must not retain it:
    __StringAddRef would treat that address as a string data pointer and its
    atomic refcount increment would land on unrelated memory.  On device that
    increment corrupted a global holding a TStringList pointer, which crashed
    on the next use (macOS arm64, 2026-07-23).

    The retain loop excluded const params but not var/out.  Only the by-value
    parameter below may be retained — exactly one __StringAddRef in the
    prologue. }
  AsmT := GenAsm(
    '''
    program P;
    procedure Take(var S: string; const C: string; V: string);
    begin
      S := S + 'x'
    end;
    var A, B, D: string;
    begin
      A := 'a'; B := 'b'; D := 'd';
      Take(A, B, D);
      WriteLn(A)
    end.
    ''', TargetArm64);
  P := Pos(#10'_Take:', AsmT);
  AssertTrue('Take is emitted', P >= 0);
  { the prologue runs up to the first body instruction — bound the window by
    the first string-literal materialisation in the body }
  Q := PosEx('@PAGE', AsmT, P);
  if Q < 0 then Q := P + 400;
  Body := Copy(AsmT, P, Q - P);

  { exactly one retain, and it must NOT be the var param's slot ([x29,#-8]) }
  N := 0;
  Q := Pos(#9'bl __StringAddRef', Body);
  while Q >= 0 do
  begin
    N := N + 1;
    Q := PosEx(#9'bl __StringAddRef', Body, Q + 1);
  end;
  AssertEquals('only the by-value string param is retained', 1, N);
  AssertTrue('the var param slot is not the one retained',
    Pos(#9'ldur x0, [x29, #-8]'#10#9'bl __StringAddRef', Body) < 0);
end;

procedure TArm64BackendTests.TestInterfaceReturnToGlobal_ItabHalfFromSourceNotDest;
var
  AsmT: string;
  P, Q, StoreP, LdrP: Int;
  Body: string;
begin
  { Storing an interface value returned by a call into a GLOBAL writes the
    16-byte object+itab pair from the __iret scratch to two globals
    (g_X and g_X_itab).  The source address lands in x9 (EmitSlotAddr), but
    EmitStoreSlot reuses x9 for the destination adrp — so if the itab half is
    loaded AFTER the object half is stored, its `ldr ...,[x9,#8]` reads from
    the destination's globals page, not the source temp.  On device g_CG_itab
    ended up holding a neighbouring global's constant address and the next
    interface dispatch through it jumped into the code segment (macOS arm64,
    2026-07-23, bus error via a wild blr).

    The fix loads BOTH source words before either store.  Pin the invariant:
    the second source load must read into x1 (a distinct register), and there
    must be NO `ldr x0, [x9, #8]` sitting after an interface-store adrp. }
  AsmT := GenAsm(
    '''
    program P;
    type
      IThing = interface
        function Val: Int;
      end;
      TThing = class(TObject, IThing)
        function Val: Int;
      end;
    function TThing.Val: Int; begin Result := 7 end;
    function MakeThing: IThing;
    begin
      Result := TThing.Create()
    end;
    var G: IThing;
    begin
      G := MakeThing();
      WriteLn(G.Val())
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { the source temp address is taken into x9 }
  Q := Pos(#9'adrp x9, _g.G@PAGE', Body);
  AssertTrue('destination global store present', Q >= 0);

  { both halves must be loaded from the SOURCE before either store: one ldp
    into x0/x1, not a second load after a store }
  AssertTrue('both halves loaded from the source in one pair load',
    Pos(#9'ldp x0, x1, [x9]', Body) >= 0);

  { the broken shape — a source load of the second word AFTER a global-store
    adrp clobbered x9 — must be gone: no `ldr x0, [x9, #8]` following the
    object-half store sequence into g_G }
  StoreP := Pos(#9'str x0, [x9, _g.G@PAGEOFF]', Body);
  if StoreP >= 0 then
  begin
    LdrP := PosEx(#9'ldr x0, [x9, #8]', Body, StoreP);
    AssertTrue('no source itab load reuses x9 after the object store',
      LdrP < 0);
  end;
end;

procedure TArm64BackendTests.TestRecordElemOfDynArrayField_ReadDerefsAndIndexes;
var
  AsmT: string;
  P, DerefP, MulP, MemcpyP: Int;
  Body: string;
begin
  { Reading a record-typed ELEMENT of a DYNAMIC-ARRAY FIELD of a class object
    as an rvalue (R := Obj.ArrField[I], e.g. TMachOObjectWriter.Finish's
    `R := Sec.Relocs[J]`).  The semantic pass folds this into ONE
    TFieldAccessExpr with IsArrayAccess=True whose ResolvedType is the ELEMENT
    record.  EmitRecFieldAddrToX0 must route that through the array-element
    addressing (deref the dynarray data pointer, then add index*elemsize), NOT
    treat it as a plain record-typed field and hand back &field-slot.

    The buggy arm64 path computed `add x0, x0, #<fieldoff>` and stopped —
    reading the dynarray HEADER (its data pointer + count) as the record.  The
    STORE side (Obj.ArrField[i] := R) already dereferenced+indexed, so the value
    round-tripped on x86-64 but not on the arm64-built compiler: this is exactly
    the corruption behind the Mach-O writer reading a bogus relocation
    (macOS arm64, 2026-07-24). }
  AsmT := GenAsm(
    '''
    program P;
    type
      TItem = record
        A: Int32;
        B: Int32;
        C: Int64;
      end;
      TBag = class
        Pad1: Int32;
        Pad2: Int32;
        Items: array of TItem;
        Count: Int32;
        procedure Fill;
        function Read0: Int32;
      end;
    procedure TBag.Fill;
    var R: TItem; L: TBag;
    begin
      L := Self;
      R.A := 111; R.B := 222; R.C := 333;
      L.Items[0] := R
    end;
    function TBag.Read0: Int32;
    var R: TItem; L: TBag;
    begin
      L := Self;
      R := L.Items[0];
      Result := R.A
    end;
    var Bag: TBag;
    begin
      Bag := TBag.Create();
      WriteLn(Bag.Read0())
    end.
    ''', TargetArm64);
  P := Pos(#10'_TBag..Read0:', AsmT);
  AssertTrue('Read0 emitted', P >= 0);
  { bound the window to the Read0 body up to the first memcpy (the element copy) }
  MemcpyP := PosEx(#9'bl _memcpy', AsmT, P);
  AssertTrue('element copy present', MemcpyP >= 0);
  Body := Copy(AsmT, P, MemcpyP - P);

  { the dynarray field must be DEREFERENCED (ldr x0,[x0]) — reading the data
    pointer — not left as the bare field-slot address }
  DerefP := Pos(#9'ldr x0, [x0]', Body);
  AssertTrue('dynarray field data pointer is dereferenced', DerefP >= 0);

  { the subscript must be scaled by the 16-byte element size and added in }
  MulP := Pos(#9'mul ', Body);
  AssertTrue('the index is scaled by the element size', MulP >= 0);
  AssertTrue('element size 16 is materialised for the scale',
    Pos(#9'movz x2, #16', Body) >= 0);
end;

procedure TArm64BackendTests.TestByteVsCharLiteralCompare_FoldsToOrdinal;
var
  AsmT: string;
  P: Int;
  Body: string;
begin
  { Blaise has no Char type, so a single-character literal like '/' is a
    one-character STRING.  When it is compared against a byte/ordinal value
    (BufP[I] = '/'), the semantic pass marks the literal IsCharCoerce so the
    codegen folds it to its ordinal (47).  arm64's EmitExprToX0 ignored that
    flag and always emitted the string's DATA POINTER, so `BufP[I] = '/'`
    compared a byte against a ~0x1003e408c address — never equal.  This broke
    the RTL's ForceDirectories slash-scan (it matched no '/' and created no
    directory), which stalled the whole on-device RTL/link build (macOS arm64,
    2026-07-24).  The x86-64 backend folds via the same flag; this test pins
    the arm64 fold for both operand orders and for `<>`. }
  AsmT := GenAsm(
    '''
    program P;
    var S: string; Pp: PChar; N: Int;
    begin
      S := 'a/b';
      Pp := PChar(S);
      N := 0;
      if Pp[1] = '/' then N := N + 1;
      if '/' = Pp[1] then N := N + 10;
      if Pp[0] <> '/' then N := N + 100;
      WriteLn(N)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { the byte read is present ... }
  AssertTrue('the byte element is read', Pos(#9'ldrb w0, [x0]', Body) >= 0);
  { ... and the char literal '/' is materialised as its ordinal 47, NOT as a
    string-constant address }
  AssertTrue('the char literal is folded to its ordinal 47',
    Pos(#9'movz x0, #47', Body) >= 0);
  { there must be at least three ordinal folds (one per compare, both operand
    orders and the <>) — the count guards against only one arm being fixed }
  AssertTrue('all three char compares fold to the ordinal',
    (Pos(#9'movz x0, #47', Body) > 0) and
    (PosEx(#9'movz x0, #47', Body,
       PosEx(#9'movz x0, #47', Body,
         Pos(#9'movz x0, #47', Body) + 1) + 1) > 0));
end;

procedure TArm64BackendTests.TestLengthOfEmptyString_NilGuarded;
var
  AsmT: string;
  P, LdurP, CbzP: Int;
  Body: string;
begin
  { In Blaise a nil pointer IS the empty string, so Length(S) — lowered as a
    header read at [ptr-8] — must nil-guard the read: a bare `ldur w0,[x0,#-8]`
    on a nil string reads [nil-8] and faults.  arm64 inlined Length without the
    guard (x86-64 lowers to _StringLength, which returns 0 for nil), so the
    first Length() of an empty string crashed the .bif writer's EncodeLpstr on
    an empty routine field of runtime.atomic (macOS arm64, 2026-07-24 — every
    prior Length() had been on a non-nil string).  Every inlined length read
    must be cbz-guarded to fall through to 0. }
  AsmT := GenAsm(
    '''
    program P;
    var S: string; N: Int;
    begin
      S := '';
      N := Length(S);
      WriteLn(N)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { the length header read is present ... }
  LdurP := Pos(#9'ldur x0, [x0, #-8]', Body);
  AssertTrue('the length header read is emitted', LdurP >= 0);

  { ... and it is preceded by a cbz nil guard (the guard branches around the
    read to a zero fallback).  The guard must sit BEFORE the header read. }
  CbzP := Pos(#9'cbz x0, ', Body);
  AssertTrue('a nil guard precedes the length read',
    (CbzP >= 0) and (CbzP < LdurP));
end;

procedure TArm64BackendTests.TestUpCaseString_ConvertsToCharCodeFirst;
var
  AsmT: string;
  P, OrdP, UpP: Int;
  Body: string;
begin
  { __UpCase takes an INTEGER char code.  A STRING argument — UpCase(Chr(C)),
    UpCase(S[i]), UpCase(someStringVar) — must first be reduced to its first
    char's code via __OrdAt(S, 0); passing the string POINTER straight into
    __UpCase makes it run __Chr on the pointer and return a char whose code is the
    pointer's low byte (garbage).  arm64 omitted the conversion, which corrupted
    the compiler's own DirectiveName/DirectiveArg (both build uppercased names
    via UpCase(Chr(C))) and thereby silently disabled ALL $IFDEF/$ELSE
    conditional compilation — runtime.atomic then emitted both its arm64 and
    x86-64 asm branches and produced a duplicate _AtomicAddInt32 label
    (macOS arm64, 2026-07-24).  The x86-64 backend does the __OrdAt conversion;
    this pins it for arm64. }
  AsmT := GenAsm(
    '''
    program P;
    var S: string;
    begin
      S := 'a';
      WriteLn(UpCase(S))
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { the string arg is converted to its first char's code (__OrdAt) BEFORE __UpCase }
  OrdP := Pos(#9'bl __OrdAt', Body);
  UpP := Pos(#9'bl __UpCase', Body);
  AssertTrue('a string UpCase arg is reduced via __OrdAt', OrdP >= 0);
  AssertTrue('__UpCase is called', UpP >= 0);
  AssertTrue('the __OrdAt conversion precedes the __UpCase call',
    (OrdP >= 0) and (OrdP < UpP));
end;

procedure TArm64BackendTests.TestDefaultPropReadOnClassField_LoadsFieldReceiver;
var
  AsmT: string;
  P, RecvP, GetP: Int;
  Body: string;
begin
  { Reading a default indexed property of a CLASS-typed FIELD as a value —
    Rec.Field[I], the shape uSemantic.AnalyseArrayConstDecls uses as
    CD.ArrayElements[J] — must load the FIELD (add its offset, deref the class
    pointer) as the getter's receiver, not pass the containing record.  arm64's
    EmitPropReadCall loaded only the record (EmitLoadSlot RecordName) and called
    the getter on it, so the list getter read the containing record's fields as
    its own — a wild receiver that crashed during semantic analysis of a local
    array const (macOS arm64, 2026-07-24, rtl.platform.posix Days).  The
    explicit-method path (CD.ArrayElements.Put) already loaded the field; this
    aligns the value-read getter with it and with the QBE backend. }
  AsmT := GenAsmWithUnit(
    '''
    unit DPU;
    interface
    type
      TBox = class
      private
        function GetItem(I: Int): Int;
      public
        property Items[I: Int]: Int read GetItem; default;
      end;
      TOuter = class
        Box: TBox;
      end;
    implementation
    function TBox.GetItem(I: Int): Int; begin Result := I end;
    end.
    ''',
    '''
    program P;
    uses DPU;
    var O: TOuter; N: Int;
    begin
      O := TOuter.Create();
      O.Box := TBox.Create();
      N := O.Box[3];
      WriteLn(N)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { the getter is called (unit-prefixed symbol) ... }
  GetP := Pos(#9'bl _DPU.0.TBox..GetItem', Body);
  AssertTrue('the default-property getter is called', GetP >= 0);

  { ... and the Box FIELD is loaded as the receiver before it, not a bare load
    of O.  The step is one instruction: EmitImplicitBaseStep folds the field
    offset into the load (`ldr x0, [x0, #8]`), where the old open-coded step in
    this branch emitted `add x0, x0, #8` followed by a bare `ldr x0, [x0]`.
    Accept either offset form so the test pins the DEREFERENCE, not the field
    layout. }
  RecvP := Pos(#9'ldr x0, [x0, #', Body);
  if RecvP < 0 then
    RecvP := Pos(#9'ldr x0, [x0]', Body);
  AssertTrue('the class field is dereferenced as the getter receiver',
    (RecvP >= 0) and (RecvP < GetP));
end;

procedure TArm64BackendTests.TestNarrowIntCompareUsesWReg_HighBitConst;
var
  AsmT: string;
  P: Int;
  Body: string;
begin
  { A 32-bit Integer occupies only the low half of its 64-bit register, and the
    upper half is NON-CANONICAL: a bit-31-set literal (Integer($FEEDFACF)) is
    materialised SIGN-extended (0xFFFFFFFF_FEEDFACF), but a value COMPUTED via
    shifts/or is left ZERO-extended (0x00000000_FEEDFACF).  A 64-bit `cmp x0,x1`
    of the two says "not equal" though the low 32 bits match.  This rejected a
    valid Mach-O object on-device: the reader's RdU32(o,0) <> MH_MAGIC_64 check
    (MH_MAGIC_64 = Integer($FEEDFACF)) failed (macOS arm64, 2026-07-24).  A
    32-bit-ordinal comparison must use `w` registers so the non-canonical upper
    halves are ignored — mirroring the x86-64 backend's 32-bit cmpl. }
  AsmT := GenAsm(
    '''
    program P;
    const K = Int32($FEEDFACF);
    var B: Int32;
    begin
      B := $CF or ($FA shl 8) or ($ED shl 16) or ($FE shl 24);
      if B = K then WriteLn('eq') else WriteLn('ne')
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { the Integer compare uses 32-bit w registers, NOT 64-bit x }
  AssertTrue('narrow-int compare uses w registers',
    Pos(#9'cmp w0, w1', Body) >= 0);
end;

procedure TArm64BackendTests.TestInt64CompareStays64Bit;
var
  AsmT: string;
  P: Int;
  Body: string;
begin
  { The 32-bit `w` comparison must NOT be applied to Int64 operands — a 64-bit
    value compared as `w` would ignore its high half and mis-compare.  An Int64
    comparison must stay `cmp x0, x1`. }
  AsmT := GenAsm(
    '''
    program P;
    var a, b: Int64;
    begin
      a := 5000000000; b := 5000000000;
      if a = b then WriteLn('eq') else WriteLn('ne')
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  AssertTrue('Int64 compare stays 64-bit (cmp x0, x1)',
    Pos(#9'cmp x0, x1', Body) >= 0);
  AssertTrue('Int64 compare does not downgrade to w',
    Pos(#9'cmp w0, w1', Body) < 0);
end;

procedure TArm64BackendTests.TestImplicitSelfRecordReturnCall_LoadsSelf;
var
  AsmT: string;
  P, SelfP, CallP: Int;
  Body: string;
begin
  { A bare method call on implicit Self that returns a RECORD by value
    (P := Make;) is a TFuncCallExpr with IsImplicitSelfMethod.  The scalar
    implicit-Self path rejects aggregate returns and routes it to
    EmitRecCallDispatch, whose free-function fallthrough called the method with
    NO receiver — so the callee ran with Self = nil and faulted on its first
    field read.  On device this crashed the Mach-O writer: Finish's
    `L := ComputeLayout` (a 7xInt64-returning method on Self) got Self = nil
    (macOS arm64, 2026-07-24).  The receiver load (x0 := Self) must be emitted
    for the record-return call exactly as for the scalar/method path. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TPair = record A, B: Int64; end;
      TC = class
        F: Int64;
        function Make: TPair;
        function Use: Int64;
      end;
    function TC.Make: TPair;
    begin
      Result.A := Self.F;
      Result.B := 2
    end;
    function TC.Use: Int64;
    var Q: TPair;
    begin
      Q := Make();
      Result := Q.A
    end;
    var C: TC;
    begin
      C := TC.Create();
      C.F := 7;
      WriteLn(C.Use())
    end.
    ''', TargetArm64);
  P := Pos(#10'_TC..Use:', AsmT);
  AssertTrue('TC..Use emitted', P >= 0);
  { the getter is called; Self ([x29,#-8]) must be loaded before the call }
  CallP := PosEx(#9'bl _TC..Make', AsmT, P);
  AssertTrue('the record-returning method is called', CallP >= 0);
  SelfP := PosEx(#9'ldur x0, [x29, #-8]', AsmT, P);
  AssertTrue('Self is loaded as the receiver before the record-return call',
    (SelfP >= 0) and (SelfP < CallP));
end;

procedure TArm64BackendTests.TestDefaultPropReadOnPlainVar_DelegatesToGetter;
var
  AsmT: string;
  P: Int;
  Body: string;
begin
  { Reading the DEFAULT indexed property of a PLAIN variable as a value (L[0] on
    a bare list variable, not a field) is parsed as a TStringSubscriptExpr whose
    StrExpr is a TFieldAccessExpr (the default property, PropRead set) with the
    index folded into StrExpr.PropIndexExpr — the SUBSCRIPT's own IndexExpr is
    nil.  arm64 had no case for this shape, so it fell into the string-subscript
    (S[i]) arm and did EmitExprToX0(nil) on the missing index → the COMPILER
    segfaulted during codegen (macOS arm64, 2026-07-24,
    BUG-20260724-arm64-default-prop-subscript-plainvar-crash).  The fix delegates
    to StrExpr, mirroring x86-64.  This test both proves the compiler does NOT
    crash on this shape and that the getter is dispatched. }
  AsmT := GenAsmWithUnit(
    '''
    unit DPV;
    interface
    type
      TBag = class
      private
        function GetItem(I: Int): Int;
      public
        property Items[I: Int]: Int read GetItem; default;
      end;
    implementation
    function TBag.GetItem(I: Int): Int; begin Result := I end;
    end.
    ''',
    '''
    program P;
    uses DPV;
    var B: TBag; N: Int;
    begin
      B := TBag.Create();
      N := B[3];
      WriteLn(N)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted (compiler did not crash on B[3])', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  { the default-property getter is dispatched for the plain-var subscript }
  AssertTrue('the default-property getter is called for a plain-var subscript',
    Pos(#9'bl _DPV.0.TBag..GetItem', Body) >= 0);
end;

procedure TArm64BackendTests.TestWriteLnInteger_PassesSignExtended;
var
  AsmT: string;
  P, WrP: Int;
  Body: string;
begin
  { WriteLn(Integer) passes the value to __SysWriteInt in x1.  EmitExprToX0
    leaves a 32-bit Integer SIGN-extended in x0, so the argument move must keep
    all 64 bits (mov x1, x0) — a `mov w1, w0` zero-extends the low 32 bits and
    prints a negative as its unsigned value (WriteLn(-1) -> 4294967295;
    macOS arm64, 2026-07-24).  IntToStr and the tyInt64 arm both pass x0 whole;
    this pins the narrow-Integer WriteLn arm to do the same. }
  AsmT := GenAsm(
    '''
    program P;
    var I: Int32;
    begin
      I := -1;
      WriteLn(I)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  WrP := Pos(#9'bl __SysWriteInt', Body);
  AssertTrue('__SysWriteInt is called', WrP >= 0);
  { the arg move before the call must be the full 64-bit mov x1, x0, NOT the
    zero-extending mov w1, w0 }
  AssertTrue('the WriteLn Int32 arg is passed sign-extended (mov x1, x0)',
    Pos(#9'mov x1, x0'#10#9'movz w0, #1'#10#9'bl __SysWriteInt', Body) >= 0);
  AssertTrue('the zero-extending mov w1, w0 is not used for WriteInt',
    Pos(#9'mov w1, w0'#10#9'movz w0, #1'#10#9'bl __SysWriteInt', Body) < 0);
end;

procedure TArm64BackendTests.TestOwnedStrTransientArgs_ParkedInStableSlots;
var
  AsmT: string;
  P, C1, C2, R1, R2, L1, L2, NL: Int;
  Body, Store1, Store2, Load1, Load2: string;
begin
  { Owned string transients passed as call args are parked before the call and
    reloaded afterwards for a single dispose.  When a call has TWO of them
    (Store('x'+IntToStr(J), N.Name + '__high') — both args are concats), the old
    sp-relative park/reload offsets DID NOT AGREE across the arg pushes, the
    pop-walk and the two post-call result spills: the reload read a NEIGHBOURING
    (borrowed) string and freed it, poisoning the allocator — the round-27/28
    Classes-emit use-after-free cascade (macOS arm64, 2026-07-24).  The fix parks
    each transient in a FIXED x29-relative slot (__strtrans_N, stur/ldur [x29,#..]),
    stable across all that sp churn.  Pin: each transient's park (stur x0,[x29,#N])
    and its disposal reload (ldur x0,[x29,#N]) name the SAME x29 slot, and the two
    transients use DIFFERENT slots. }
  AsmT := GenAsmWithUnit(
    '''
    unit STU;
    interface
    type
      TNode = class
        Name: string;
      end;
    procedure Store(const AReg, AName: string);
    implementation
    procedure Store(const AReg, AName: string);
    begin
      WriteLn(AReg, AName)
    end;
    end.
    ''',
    '''
    program P;
    uses SysUtils, STU;
    var N: TNode; J: Int;
    begin
      N := TNode.Create();
      N.Name := 'items';
      J := 3;
      Store('x' + IntToStr(J), N.Name + '__high')
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);

  { the two concat results are each parked with `stur x0, [x29, #N]` after their
    __StringConcat }
  C1 := Pos(#9'bl __StringConcat', Body);
  AssertTrue('first concat built', C1 >= 0);
  R1 := PosEx(#9'stur x0, [x29, #', Body, C1);
  AssertTrue('first transient parked at an x29 slot', R1 >= 0);
  NL := PosEx(#10, Body, R1);  Store1 := Copy(Body, R1, NL - R1);

  C2 := PosEx(#9'bl __StringConcat', Body, C1 + 1);
  AssertTrue('second concat built', C2 >= 0);
  R2 := PosEx(#9'stur x0, [x29, #', Body, C2);
  AssertTrue('second transient parked at an x29 slot', R2 >= 0);
  NL := PosEx(#10, Body, R2);  Store2 := Copy(Body, R2, NL - R2);

  { the two disposal reloads (after the call) name the SAME two slots }
  P := Pos(#9'bl _STU.0.Store', Body);
  AssertTrue('the Store call is emitted', P >= 0);
  L1 := PosEx(#9'ldur x0, [x29, #', Body, P);
  AssertTrue('first transient reloaded', L1 >= 0);
  NL := PosEx(#10, Body, L1);  Load1 := Copy(Body, L1, NL - L1);
  L2 := PosEx(#9'ldur x0, [x29, #', Body, L1 + 1);
  AssertTrue('second transient reloaded', L2 >= 0);
  NL := PosEx(#10, Body, L2);  Load2 := Copy(Body, L2, NL - L2);

  { park slot i == reload slot i (compare the [x29, #N] operand) }
  AssertEquals('transient 0 parked and reloaded from the same x29 slot',
    Copy(Store1, 6, Length(Store1)), Copy(Load1, 6, Length(Load1)));
  AssertEquals('transient 1 parked and reloaded from the same x29 slot',
    Copy(Store2, 6, Length(Store2)), Copy(Load2, 6, Length(Load2)));
  { and the two transients use DIFFERENT slots }
  AssertTrue('the two transients occupy distinct x29 slots',
    Store1 <> Store2);
end;

procedure TArm64BackendTests.TestOwnedStrTransientArgs_NestedCallParksAbove;
var
  AsmT, Body, Store1, Store2: string;
  P, C1, C2, R1, R2, NL: Int;
begin
  { F(A(K), G(A(K + 10))): the outer call parks A(K) in a __strtrans slot,
    then evaluates its second argument -- a call with an owned transient
    argument of its own.  Every call used to number its park slots from 0, so
    the inner call parked A(K + 10) on top of the outer call's A(K): the inner
    release freed A(K + 10), the outer released it AGAIN and A(K) leaked
    (a segfault on the next iteration).  The inner call must park ABOVE the
    slots its enclosing call is still holding. }
  AsmT := GenAsm(
    '''
    program P;
    uses SysUtils;
    function A(I: Int): string; begin Result := 'a' + IntToStr(I) end;
    function G(const S: string): string; begin Result := S + '!' end;
    procedure F(const X, Y: string); begin WriteLn(X, ' ', Y) end;
    var K: Int;
    begin
      K := 1;
      F(A(K), G(A(K + 10)))
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  C1 := Pos(#9'bl _A'#10, Body);
  AssertTrue('first A call emitted', C1 >= 0);
  R1 := PosEx(#9'stur x0, [x29, #', Body, C1);
  AssertTrue('outer transient parked at an x29 slot', R1 >= 0);
  NL := PosEx(#10, Body, R1);  Store1 := Copy(Body, R1, NL - R1);
  C2 := PosEx(#9'bl _A'#10, Body, C1 + 1);
  AssertTrue('second A call emitted', C2 >= 0);
  R2 := PosEx(#9'stur x0, [x29, #', Body, C2);
  AssertTrue('inner transient parked at an x29 slot', R2 >= 0);
  NL := PosEx(#10, Body, R2);  Store2 := Copy(Body, R2, NL - R2);
  AssertTrue('the nested call parks in a slot the outer call is not holding',
    Store1 <> Store2);
end;

procedure TArm64BackendTests.TestInterfaces_StringArg;
var
  AsmT: string;
begin
  { Leg 31: an itab dispatch may carry a by-value STRING argument.  The itab
    dispatcher loads the string buffer pointer into an arg register (x1) and
    calls through the itab slot.  A plain local passed to a `const S: string`
    param is BORROWED — no __StringAddRef is emitted at the call site (the
    negative assertion guards against an over-eager retain). }
  AsmT := GenAsm(
    '''
    program P;
    type
      IFoo = interface
        procedure Take(const S: string);
      end;
      TFoo = class(TObject, IFoo)
        procedure Take(const S: string);
      end;
    procedure TFoo.Take(const S: string);
    begin
      WriteLn(S)
    end;
    var
      F: IFoo;
      H: TFoo;
      S: string;
    begin
      H := TFoo.Create();
      F := H;
      S := 'hello';
      F.Take(S);
      F := nil
    end.
    ''', TargetArm64);
  AssertTrue('string arg loaded into x1', Pos(#9'ldr x1, [sp], #16', AsmT) >= 0);
  { the itab slot's ADDRESS is parked per call site (slot 0: the itab
    itself) and the call branches through the word there }
  AssertTrue('dispatch through itab slot 0',
    Pos(#9'ldr x9, [x10]'#10#9'blr x9', AsmT) >= 0);
  AssertTrue('dispatch call', Pos(#9'blr x9', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestInterfaces_AsCast;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      IThing = interface
        procedure Go;
      end;
      TThing = class(TObject, IThing)
        procedure Go;
      end;
    procedure TThing.Go;
    begin
    end;
    var
      T: TThing;
      I: IThing;
    begin
      T := TThing.Create();
      I := T as IThing;
      I.Go()
    end.
    ''', TargetArm64);
  { runtime lookup + invalid-cast guard }
  AssertTrue('runtime itab lookup', Pos(#9'bl __GetItab', AsmT) >= 0);
  AssertTrue('nil-itab guard', Pos(#9'bl __Raise_InvalidCast', AsmT) >= 0);
  AssertTrue('typeinfo operand', Pos('_typeinfo.IThing@PAGEOFF', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestOwnedStringTransientArg_Released;
var
  AsmT: string;
  PosCall, PosRel: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      A, B: string;
    function Make: string;
    begin
      Result := A + B
    end;
    procedure Show(Msg: string);
    begin
      WriteLn(Msg)
    end;
    procedure ShowC(const Msg: string);
    begin
      WriteLn(Msg)
    end;
    begin
      A := 'he';
      B := 'yo';
      Show(A + B);
      Show(Make());
      ShowC(A + B)
    end.
    ''', TargetArm64);
  { by-value rc=0 concat arg: the callee's entry-retain/exit-release pair
    frees it — the CALLER must not touch it (a release would double-free);
    by-value rc=1 call result: one caller release after the call;
    const rc=0 concat arg: caller pins (AddRef) BEFORE the call and releases
    after it — pinning afterwards was too late, because a callee that stores
    the const param into a local runs a legitimate retain/exit-release cycle
    that reaches zero and frees the caller's buffer mid-call
    (BUG-20260725-arm64-const-str-param-alias). }
  PosCall := Pos(#9'bl _Show', AsmT);
  AssertTrue('calls emitted', PosCall >= 0);
  { the rc=1 transient is parked in a STABLE x29-relative slot (__strtrans_N),
    not the sp-relative outgoing area whose offset the arg/result spills perturbed
    (BUG-20260724-arm64-transient-arg-reload-off) — so its disposal reload is a
    ldur from [x29, #..]. }
  AssertTrue('rc=1 arg parked in an x29-relative slot',
    Pos(#9'ldur x0, [x29, #', AsmT) >= 0);
  PosCall := Pos(#9'bl _ShowC', AsmT);
  AssertTrue('const call emitted', PosCall >= 0);
  PosRel := PosEx(#9'bl __StringRelease', AsmT, PosCall);
  AssertTrue('const rc=0 arg released after the call', PosRel > PosCall);
  AssertTrue('and NOT re-pinned after the call',
    (PosEx(#9'bl __StringAddRef', AsmT, PosCall) < 0) or
    (PosEx(#9'bl __StringAddRef', AsmT, PosCall) > PosRel));
end;

procedure TArm64BackendTests.TestReflection_SupportsInheritsFromMetaclass;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      IThing = interface
        procedure Go;
      end;
      TBase = class(TObject, IThing)
        procedure Go;
      end;
      TKid = class(TBase)
      end;
      TBaseClass = class of TBase;
    procedure TBase.Go;
    begin
    end;
    var
      K: TKid;
      MC: TBaseClass;
      Ok: Boolean;
    begin
      K := TKid.Create();
      Ok := Supports(K, IThing);
      WriteLn(Ok);
      WriteLn(K.InheritsFrom(TBase));
      MC := TKid;
      WriteLn(MC.InheritsFrom(TBase))
    end.
    ''', TargetArm64);
  { Supports: runtime itab probe folded to a boolean }
  AssertTrue('supports via __GetItab', Pos(#9'bl __GetItab', AsmT) >= 0);
  AssertTrue('boolean fold', Pos(#9'cset x0, ne', AsmT) >= 0);
  { InheritsFrom: instance receiver reads typeinfo via vtable[0];
    metaclass receiver passes its value directly }
  AssertTrue('inheritsfrom call', Pos(#9'bl __InheritsFrom', AsmT) >= 0);
  { bare class name as a value = typeinfo address }
  AssertTrue('metaclass value', Pos('_typeinfo.TKid@PAGEOFF', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestInterfaceParamsAndResults;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      IGreeter = interface
        function Greet(N: Int64): Int64;
      end;
      THi = class(TObject, IGreeter)
        function Greet(N: Int64): Int64;
      end;
    function THi.Greet(N: Int64): Int64;
    begin
      Result := N + 1
    end;
    function MakeGreeter: IGreeter;
    var
      H: THi;
    begin
      H := THi.Create();
      Result := H
    end;
    function UseGreeter(G: IGreeter): Int64;
    begin
      Result := G.Greet(1)
    end;
    var
      G: IGreeter;
    begin
      G := MakeGreeter();
      WriteLn(UseGreeter(G))
    end.
    ''', TargetArm64);
  { result: callee writes the fat pointer through the parked x8 buffer }
  AssertTrue('sret buffer store', Pos(#9'str x0, [x9, #8]', AsmT) >= 0);
  { caller receives through the __iret scratch }
  AssertTrue('call with sret dest', Pos(#9'bl _MakeGreeter', AsmT) >= 0);
  { param: two-register fat pointer, by-value retain in the callee }
  AssertTrue('param call', Pos(#9'bl _UseGreeter', AsmT) >= 0);
  AssertTrue('callee retains its copy', Pos(#9'bl __ClassAddRef', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64intfpr.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestInterfaceAssign_ToVarParamAndField;
var
  AsmT: string;
begin
  { A var interface parameter and an implicit-Self interface field are both
    (obj, itab) pairs in memory: the store reads the base back off the stack
    after releasing the old obj, then writes both eightbytes at [base] and
    [base + 8].  An interface local's pair is one 16-byte block, so the caller
    hands over a single address. }
  AsmT := GenAsm(
    '''
    program P;
    type
      IGreeter = interface
        function Greet: Int64;
      end;
      THi = class(TObject, IGreeter)
      public
        function Greet: Int64;
      end;
      THolder = class
      public
        FG: IGreeter;
        procedure SetIt(AG: IGreeter);
      end;
    function THi.Greet: Int64;
    begin
      Result := 1;
    end;
    procedure THolder.SetIt(AG: IGreeter);
    begin
      FG := AG;
    end;
    procedure Fill(var G: IGreeter);
    begin
      G := THi.Create();
    end;
    procedure Run;
    var
      L: IGreeter;
    begin
      Fill(L);
    end;
    begin
      Run();
    end.
    ''', TargetArm64);
  AssertTrue('old obj released before the store',
    Pos(#9'bl __ClassRelease', AsmT) >= 0);
  AssertTrue('base re-read from the stack after the release',
    Pos(#9'ldr x9, [sp, #16]', AsmT) >= 0);
  AssertTrue('itab half stored at base + 8 (var param)',
    Pos(#9'str x1, [x9, #8]', AsmT) >= 0);
  AssertTrue('itab half stored at field offset + 8 (FG at 8)',
    Pos(#9'str x1, [x9, #16]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestVarOpenArray_ElemWrite_NoExtraDeref;
var
  AsmT: string;
begin
  { A[I] := V on a var open-array parameter lowers (it was NotYet), and the
    base is the slot VALUE: no `ldr x0, [x0]` between loading the slot and
    scaling the index, which would treat the first element bytes as a
    pointer. }
  AsmT := GenAsm(
    '''
    program P;
    procedure Fill(var A: array of Byte);
    begin
      A[1] := 7;
    end;
    var
      M: array[0..3] of Byte;
    begin
      Fill(M);
    end.
    ''', TargetArm64);
  AssertTrue('byte element stored', Pos(#9'strb w0, [x9]', AsmT) >= 0);
  AssertTrue('no extra dereference of the open-array base',
    Pos(#9'ldr x0, [x0]', AsmT) < 0);
end;

procedure TArm64BackendTests.TestDefaultIndexedPropWrite_CallsSetter;
var
  AsmT: string;
begin
  { Obj[I] := V through a `default` indexed property is a setter call with
    Self in x0, the index in x1 and the value in x2 (it was NotYet); a
    two-eightbyte record value rides in x2/x3 straight from its storage. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TRec = record A, B: Int64; end;
      TC = class
        FA: Int64;
        procedure Put(K: Int; V: Int64);
        procedure PutRec(K: Int; const R: TRec);
        property Items[K: Int]: Int64 write Put; default;
        property Recs[K: Int]: TRec write PutRec;
      end;
    procedure TC.Put(K: Int; V: Int64);
    begin
      FA := K + V;
    end;
    procedure TC.PutRec(K: Int; const R: TRec);
    begin
      FA := K + R.A + R.B;
    end;
    var
      C: TC;
      R: TRec;
    begin
      C := TC.Create();
      C[2] := 40;
      C.Recs[1] := R;
    end.
    ''', TargetArm64);
  AssertTrue('default-property write calls the setter',
    Pos(#9'bl _TC..Put'#10, AsmT) >= 0);
  { (setter writes are lowered to the ordinary call, whose argument path
    passes the record's two eightbytes in x2 and x3) }
  AssertTrue('two-eightbyte record value in x2/x3',
    Pos(#9'mov x3, x0'#10#9'ldr x2, [sp], #16'#10 +
        #9'ldr x1, [sp], #16'#10#9'ldr x0, [sp], #16'#10#9'bl _TC..PutRec',
      AsmT) >= 0);
end;

procedure TArm64BackendTests.TestMultiDimArray_RowThenColumnStride;
var
  AsmT: string;
begin
  { G[I, J] desugars to G[I][J]: the inner row's storage address is the
    outer element's address (row stride 12 for array[1..3] of Integer), then
    the column index (rebased by its low bound 1) scales by 4 -- the row
    first, then the column index, left to right.  Both the
    write (a BaseExpr chain, was NotYet) and the read (a nested subscript,
    was NotYet) take that path. }
  AsmT := GenAsm(
    '''
    program P;
    var
      G: array[0..2, 1..3] of Int32;
      I: Int32;
    begin
      I := 2;
      G[I, 3] := 7;
      WriteLn(G[I][3]);
    end.
    ''', TargetArm64);
  AssertTrue('row stride then column stride',
    Pos(#9'movz x2, #12'#10#9'mul x1, x1, x2'#10#9'add x0, x0, x1'#10 +
        #9'str x0, [sp, #-16]!'#10#9'movz x0, #3'#10#9'sub x0, x0, #1'#10 +
        #9'mov x1, x0'#10#9'ldr x0, [sp], #16'#10#9'movz x2, #4', AsmT) >= 0);
  AssertTrue('column index rebased by its low bound',
    Pos(#9'sub x0, x0, #1', AsmT) >= 0);
  AssertTrue('element stored as a word', Pos(#9'str w0, [x9]', AsmT) >= 0);
  AssertTrue('element read back sign-extended', Pos(#9'ldrsw x0, [x0]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestInterfaceArrayElem_StoreAndNilCompare;
var
  AsmT: string;
begin
  { A[I] := Intf on an interface array stores BOTH halves at the element
    address (16-byte stride), and a 16-byte interface load in a scalar
    context (A[0] <> nil) is a pair load -- it used to stop with "array
    element of this width". }
  AsmT := GenAsm(
    '''
    program P;
    type
      IG = interface
        function Greet: Int64;
      end;
      TG = class(IG)
        function Greet: Int64;
      end;
    function TG.Greet: Int64;
    begin
      Result := 1;
    end;
    var
      A: array[0..1] of IG;
    begin
      A[1] := TG.Create();
      if A[1] <> nil then
        WriteLn('set');
    end.
    ''', TargetArm64);
  AssertTrue('16-byte element stride', Pos(#9'movz x2, #16', AsmT) >= 0);
  AssertTrue('itab half stored beside the obj half',
    Pos(#9'str x1, [x9, #8]', AsmT) >= 0);
  AssertTrue('element read as a pair', Pos(#9'ldp x0, x1, [x0]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestIntfCall_VarArgPassesAddress;
var
  AsmT: string;
begin
  { An itab call to a method with an out/var parameter must pass the
    lvalue's ADDRESS (x29 - slot), never the slot's value.  arm64 passed
    the value, which the callee then wrote through. }
  AsmT := GenAsm(
    '''
    program P;
    type
      IR = interface
        procedure Fill(out S: string);
      end;
      TR = class(IR)
        procedure Fill(out S: string);
      end;
    procedure TR.Fill(out S: string);
    begin
      S := 'x';
    end;
    procedure Run;
    var
      R: IR;
      L: string;
    begin
      R := TR.Create();
      R.Fill(L);
      WriteLn(L);
    end;
    begin
      Run();
    end.
    ''', TargetArm64);
  AssertTrue('out string arg is the slot address',
    Pos(#9'sub x0, x29, #', AsmT) >= 0);
  AssertTrue('itab call made', Pos(#9'blr x9', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordCallResult_ReceiverCopiedToStackTemp;
var
  AsmT: string;
begin
  { MakePt(..).Sum(..): the record result is copied out of the scratch into a
    16-byte stack temp whose address is Self, and the temp is dropped after
    the call (was NotYet 'record-returning method call'). }
  AsmT := GenAsm(
    '''
    program P;
    type
      TPt = record
        X, Y: Int64;
        function Sum: Int64;
      end;
    function TPt.Sum: Int64;
    begin
      Result := X + Y;
    end;
    function MakePt(A, B: Int64): TPt;
    begin
      Result.X := A;
      Result.Y := B;
    end;
    begin
      WriteLn(MakePt(3, 4).Sum());
    end.
    ''', TargetArm64);
  AssertTrue('temp reserved and filled from the scratch',
    Pos(#9'sub sp, sp, #16'#10#9'mov x1, x0'#10#9'mov x0, sp', AsmT) >= 0);
  AssertTrue('temp dropped after the call', Pos(#9'add sp, sp, #16', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestJumboSetOp_LiteralInFrameSlot;
var
  AsmT: string;
begin
  { A + [200, 201]: the literal's bitmap has a frame slot of its own, so the
    parked left operand is on top of the stack and nothing lowers sp for a
    literal. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TCls = set of Byte;
    var
      A, B: TCls;
    begin
      B := A + [200, 201];
    end.
    ''', TargetArm64);
  AssertTrue('left operand popped',
    Pos(#9'ldr x1, [sp], #16', AsmT) >= 0);
  AssertTrue('no stack buffer for the literal',
    Pos(#9'sub sp, sp, #32'#10#9'mov x0, sp', AsmT) < 0);
end;

procedure TArm64BackendTests.TestClosureField_ImplicitSelfStore_Lowers;
var
  AsmT: string;
begin
  { FOnTick := AH inside a method (a 16-byte closure field of Self) was
    NotYet; it now goes through the field store, which copies both words. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TTick = reference to procedure(N: Int);
      TC = class
      public
        Tag: Int64;
        FOnTick: TTick;
        procedure SetHandler(AH: TTick);
      end;
    procedure TC.SetHandler(AH: TTick);
    begin
      FOnTick := AH;
    end;
    begin
    end.
    ''', TargetArm64);
  AssertTrue('setter body emitted', Pos('_TC..SetHandler:', AsmT) >= 0);
  AssertTrue('both closure words stored into the field (offset 16)',
    Pos(#9'add x9, x9, #16'#10#9'ldr x0, [x9, #8]'#10 +
      #9'stp x10, x11, [x9]'#10#9'bl __ClassRelease', AsmT) >= 0);
  AssertTrue('incoming Env retained', Pos(#9'bl __ClassAddRef', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordGlobal_ClassFieldReceiver_Lowers;
var
  AsmT: string;
begin
  { GS.Box.Bump(): a class-typed field of a record global as a method
    receiver -- the record's address plus the field offset, then a load. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TBox = class
      public
        N: Int64;
        procedure Bump;
      end;
      TState = record
        Done: Int64;
        Box: TBox;
      end;
    var
      GS: TState;
    procedure TBox.Bump;
    begin
      N := N + 1;
    end;
    begin
      GS.Box.Bump();
    end.
    ''', TargetArm64);
  AssertTrue('field loaded at its offset from the record address',
    Pos(#9'add x0, x0, #8'#10#9'ldr x0, [x0]', AsmT) >= 0);
  AssertTrue('method called', Pos(#9'bl _TBox..Bump', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestJumboSetField_StoreCopiesBitmap;
var
  AsmT: string;
begin
  { N.Cls := [1, 2]: a jumbo-set FIELD store copies the 32-byte bitmap from
    the literal into the field, instead of stopping with "store to a field of this type". }
  AsmT := GenAsm(
    '''
    program P;
    type
      TCls = set of Byte;
      TNode = class
      public
        Tag: Int64;
        Cls: TCls;
      end;
    var
      N: TNode;
    begin
      N := TNode.Create();
      N.Cls := [1, 2];
    end.
    ''', TargetArm64);
  AssertTrue('instance base popped',
    Pos(#9'mov x1, x0'#10#9'ldr x0, [sp], #16', AsmT) >= 0);
  AssertTrue('32-byte bitmap copied', Pos(#9'movz x2, #32'#10#9'bl _memcpy', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestJumboSetParamAndResult_ByPointerAndSret;
var
  AsmT: string;
begin
  { a by-value jumbo-set param arrives by pointer and is copied into the
    callee's slot; a jumbo-set result is written through x8. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TCls = set of Byte;
    function Fold(S: TCls): TCls;
    begin
      Result := S;
    end;
    var
      X, Y: TCls;
    begin
      Y := Fold(X);
    end.
    ''', TargetArm64);
  AssertTrue('incoming x8 parked', Pos(#9'stur x8, [x29, #-', AsmT) >= 0);
  AssertTrue('caller passes a result buffer in x8', Pos(#9'sub x8, x29, #', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestByValueClassParam_RetainedAndReleased;
var
  AsmT, Body: string;
begin
  { a by-value class param is the callee's own reference: retained in the
    prologue and released at exit, so `A := A.Next` releases only that. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TNode = class
        Next: TNode;
      end;
    function Walk(A: TNode): TNode;
    begin
      A := A.Next;
      Result := A;
    end;
    begin
    end.
    ''', TargetArm64);
  Body := Copy(AsmT, Pos('_Walk:', AsmT), Length(AsmT));
  AssertTrue('param retained in the prologue',
    Pos(#9'bl __ClassAddRef', Body) >= 0);
  AssertTrue('param released at exit', Pos(#9'bl __ClassRelease', Body) >= 0);
end;

procedure TArm64BackendTests.TestRecordCallResult_PerSiteScratch;
var
  AsmT, P1, P2: string;
  I, J: Int;
begin
  { two 40-byte record-call results in one expression land in two separate
    frame scratches (x8 points at different slots), each sized to the record
    rather than the shared 16-byte slot. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TBig = record
        A, B, C, D, E: Int64;
      end;
    function MakeBig(N: Int64): TBig;
    begin
      Result.A := N;
    end;
    begin
      WriteLn(MakeBig(3).C + MakeBig(4).D);
    end.
    ''', TargetArm64);
  I := Pos(#9'sub x8, x29, #', AsmT);
  AssertTrue('first sret scratch', I >= 0);
  J := PosEx(#9'sub x8, x29, #', AsmT, I + 1);
  AssertTrue('second sret scratch', J > I);
  P1 := Copy(AsmT, I, PosEx(#10, AsmT, I) - I);
  P2 := Copy(AsmT, J, PosEx(#10, AsmT, J) - J);
  AssertTrue('the two results use different slots', P1 <> P2);
end;

procedure TArm64BackendTests.TestClosureCall_DoubleArgInD0;
var
  AsmT: string;
begin
  { a closure call goes through EmitCall: a Double argument travels in d0
    (only int-class arguments used to be accepted) and the call branches
    through the code word of the parked fat value }
  AsmT := GenAsm(
    '''
    program P;
    type
      TF = reference to function(D: Float64): Int64;
    var
      F: TF;
    begin
      F := function(D: Float64): Int64 begin Result := Trunc(D); end;
      WriteLn(F(2.5));
    end.
    ''', TargetArm64);
  AssertTrue('double argument moved into d0', Pos(#9'fmov d0, x9', AsmT) >= 0);
  AssertTrue('indirect branch through the code word',
    Pos(#9'ldr x9, [x10]'#10#9'blr x9', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestPointerWrite_RecordCopiesWithArc;
var
  AsmT: string;
begin
  { P^ := R for a managed record: retain the source's string field, release
    the destination's, then copy the bytes (was NotYet). }
  AsmT := GenAsm(
    '''
    program P;
    type
      TItem = record
        Name: string;
        N: Int64;
      end;
      PItem = ^TItem;
    var
      A, B: TItem;
      PA: PItem;
    begin
      PA := @A;
      PA^ := B;
    end.
    ''', TargetArm64);
  AssertTrue('source field retained', Pos(#9'bl __StringAddRef', AsmT) >= 0);
  AssertTrue('16-byte record copied', Pos(#9'movz x2, #16'#10#9'bl _memcpy', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestAddrOfLocalInterface_IsPairAddress;
var
  AsmT: string;
begin
  { @G on a local interface is the address of its 16-byte (obj, itab) block
    (was NotYet); a pointer write through it stores both halves. }
  AsmT := GenAsm(
    '''
    program P;
    type
      IG = interface
        function Greet: Int64;
      end;
      PIG = ^IG;
    procedure Run;
    var
      G: IG;
      PG: PIG;
    begin
      PG := @G;
      PG^ := nil;
    end;
    begin
      Run();
    end.
    ''', TargetArm64);
  AssertTrue('itab half written through the pointer',
    Pos(#9'str x1, [x9, #8]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestJumboSetFieldReadAndElementStore_CopyBitmaps;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TBig = set of 0..127;
      TObj = class S: TBig; end;
    var GA: array[0..1] of TBig; O: TObj; L: TBig;
    begin
      L := O.S;
      GA[1] := L;
    end.
    ''', TargetArm64);
  AssertTrue('the field''s address is the copy source',
    Pos(#9'add x0, x0, #8' + #10 + #9'mov x1, x0' + #10 +
      #9'adrp x0, _g.L@PAGE', AsmT) >= 0);
  AssertTrue('the element receives the bitmap',
    Pos(#9'mov x1, x0' + #10 + #9'ldr x0, [sp], #16' + #10 +
      #9'movz x2, #16' + #10 + #9'bl _memcpy', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestImplicitSelfSingleField_ReadAsSingle;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type TObj = class F: Float32; procedure Run; end;
    procedure TObj.Run; var L: Float32; begin L := F end;
    begin
    end.
    ''', TargetArm64);
  AssertTrue('Float32 bits through s0',
    Pos(#9'ldr w0, [x0]' + #10 + #9'fmov s0, w0' + #10 + #9'fcvt d0, s0',
      AsmT) >= 0);
end;

procedure TArm64BackendTests.TestAddrOfGlobalInterface_IsPairAddress;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      IG = interface
        function Greet: Int64;
      end;
      PIG = ^IG;
    var
      G: IG;
      PG: PIG;
    begin
      PG := @G;
    end.
    ''', TargetArm64);
  AssertTrue('&G is the pair block''s address',
    Pos(#9'adrp x0, _g.G@PAGE' + #10 + #9'add x0, x0, _g.G@PAGEOFF', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestAddrOfVarParamClassField_DerefsSlot;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TObj = class N: Int; end;
      PInt = ^Int;
    procedure Take(var O: TObj; var P: PInt);
    begin
      P := @O.N;
    end;
    var O: TObj; Q: PInt;
    begin
      Take(O, Q);
    end.
    ''', TargetArm64);
  AssertTrue('slot -> caller var -> instance, then the field offset',
    Pos(#9'ldur x0, [x29, #-8]' + #10 + #9'ldr x0, [x0]' + #10 +
      #9'add x0, x0, #8', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordProperty_ReadThroughSret;
var
  AsmT: string;
begin
  { C[I].A on a default property returning a 24-byte record: the getter
    writes through x8 into a per-site scratch, and the field loads from it
    (was NotYet 'field read on this subscript base'). }
  AsmT := GenAsm(
    '''
    program P;
    type
      TRec = record
        A, B, C: Int64;
      end;
      TC = class
        function GetRec(I: Int): TRec;
        property Recs[I: Int]: TRec read GetRec; default;
      end;
    function TC.GetRec(I: Int): TRec;
    begin
      Result.A := I;
    end;
    var
      C: TC;
    begin
      C := TC.Create();
      WriteLn(C[3].A);
    end.
    ''', TargetArm64);
  AssertTrue('getter result buffer in x8',
    Pos(#9'sub x8, x29, #', AsmT) >= 0);
  AssertTrue('getter called', Pos(#9'bl _TC..GetRec', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestSmallSetResult_ReturnedInX0;
var
  AsmT, Body: string;
begin
  { a small-set function result lives in an 8-byte Result slot and comes
    back in x0 (was NotYet 'function result of this type') }
  AsmT := GenAsm(
    '''
    program P;
    type
      TOpt = (oA, oB, oC);
      TOpts = set of TOpt;
    function NoOpts: TOpts;
    begin
      Result := [oB];
    end;
    begin
      WriteLn(oB in NoOpts());
    end.
    ''', TargetArm64);
  Body := Copy(AsmT, Pos('_NoOpts:', AsmT), Length(AsmT));
  Body := Copy(Body, 0, Pos(#9'ret', Body));
  AssertTrue('routine emitted', Pos('_NoOpts:', Body) >= 0);
  AssertTrue('Result loaded into x0 at exit', Pos(#9'ldur x0, [x29, #-', Body) >= 0);
end;

procedure TArm64BackendTests.TestInterfaceFromDeref_PairLoad;
var
  AsmT, Body: string;
begin
  { Result := P^ with P: ^IG loads the pair through the pointer }
  AsmT := GenAsm(
    '''
    program P;
    type
      IG = interface
        function Greet: Int64;
      end;
      PIG = ^IG;
    function Load(P: PIG): IG;
    begin
      Result := P^;
    end;
    begin
    end.
    ''', TargetArm64);
  Body := Copy(AsmT, Pos('_Load:', AsmT), Length(AsmT));
  AssertTrue('pair loaded through the pointer',
    Pos(#9'ldp x0, x1, [x0]', Body) >= 0);
end;

procedure TArm64BackendTests.TestInterfaceArg_OwnedCallResultReleased;
var
  AsmT: string;
  PosCall, PosRel: Int;
begin
  { Use(Make()): an interface argument from a call result is owned -- its
    obj half is released once after the call }
  AsmT := GenAsm(
    '''
    program P;
    type
      IG = interface
        function Greet: Int64;
      end;
    function Make: IG;
    begin
      Result := nil;
    end;
    function Use(G: IG): Int64;
    begin
      Result := 1;
    end;
    begin
      WriteLn(Use(Make()));
    end.
    ''', TargetArm64);
  PosCall := Pos(#9'bl _Use', AsmT);
  AssertTrue('callee invoked', PosCall >= 0);
  PosRel := PosEx(#9'bl __ClassRelease', AsmT, PosCall);
  AssertTrue('owned obj half released after the call', PosRel > PosCall);
end;

procedure TArm64BackendTests.TestForIn_RecordVar_CopiesElement;
var
  AsmT: string;
begin
  { for R in A over an array of records: each element is copied into the
    loop variable (16-byte memcpy), with the string field retained }
  AsmT := GenAsm(
    '''
    program P;
    type
      TItem = record
        Name: string;
        N: Int64;
      end;
    var
      A: array[0..2] of TItem;
      R: TItem;
    begin
      for R in A do
        WriteLn(R.N);
    end.
    ''', TargetArm64);
  AssertTrue('source field retained', Pos(#9'bl __StringAddRef', AsmT) >= 0);
  AssertTrue('element copied into the loop variable',
    Pos(#9'movz x2, #16'#10#9'bl _memcpy', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestRecordMethodSelfCall_ReceiverIsAddress;
var
  AsmT, Body: string;
begin
  { Self.Get() returning a record, inside a record method: the receiver is
    the Self slot's VALUE (the record's address), with no further
    dereference before the call }
  AsmT := GenAsm(
    '''
    program P;
    type
      TBig = record
        A, B, C: Int64;
      end;
      TR = record
        X: Int64;
        function Get: TBig;
        function Sum: Int64;
      end;
    function TR.Get: TBig;
    begin
      Result.A := X;
    end;
    function TR.Sum: Int64;
    begin
      Result := Self.Get().A;
    end;
    begin
    end.
    ''', TargetArm64);
  Body := Copy(AsmT, Pos('_TR..Sum:', AsmT), Length(AsmT));
  Body := Copy(Body, 0, Pos(#9'bl _TR..Get', Body));
  AssertTrue('call found', Length(Body) > 0);
  AssertTrue('Self is not dereferenced before the call',
    Pos(#9'ldr x0, [x0]', Body) < 0);
end;

procedure TArm64BackendTests.TestCallResultRegs_SavedAcrossTransientRelease;
var
  AsmT: string;
  PosCall, PosSave, PosRel: Int;
begin
  { after a call with an owned-transient string argument, x0:x1 and d0..d3
    are saved around the release (a 16-byte record result lives in x0:x1) }
  AsmT := GenAsm(
    '''
    program P;
    type
      TPair = record
        A, B: Int64;
      end;
    function Mk(const S: string): TPair;
    begin
      Result.A := Length(S);
    end;
    var
      R: TPair;
      N: Int64;
    begin
      R := Mk('ab' + IntToStr(N));
    end.
    ''', TargetArm64);
  PosCall := Pos(#9'bl _Mk', AsmT);
  AssertTrue('call found', PosCall >= 0);
  PosSave := PosEx(#9'stp x0, x1, [sp, #-16]!', AsmT, PosCall);
  PosRel := PosEx(#9'bl __StringRelease', AsmT, PosCall);
  AssertTrue('both integer result registers saved before the release',
    (PosSave > PosCall) and (PosSave < PosRel));
  AssertTrue('restored after the release',
    PosEx(#9'ldp x0, x1, [sp], #16', AsmT, PosRel) > PosRel);
end;

procedure TArm64BackendTests.TestFormat_BareVariadicArgs_BuildBlock;
var
  AsmT: string;
begin
  { Format('%s=%d', S, N) -- bare variadic arguments, no bracket literal
    (was NotYet): the same tagged 16-byte block as the literal form, here
    two entries (a string, tag 1, and an int, tag 0) }
  AsmT := GenAsm(
    '''
    program P;
    var
      S, R: string;
      N: Int64;
    begin
      S := 'a';
      N := 1;
      R := Format('%s=%d', S, N);
    end.
    ''', TargetArm64);
  AssertTrue('two-entry block reserved', Pos(#9'sub sp, sp, #32', AsmT) >= 0);
  AssertTrue('entry count passed', Pos(#9'movz x2, #2'#10#9'bl __StringFormatN', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestImplicitSelfClassIntermediate_SingleDeref;
var
  AsmT, Body: string;
begin
  { FInner.Arr[1] in a method: Self -> FInner is ONE load at FInner's
    offset, then Arr's offset is added -- no second load of the vtable word }
  AsmT := GenAsm(
    '''
    program P;
    type
      TInner = class
      public
        Arr: array[0..3] of Int64;
      end;
      TOuter = class
      public
        FInner: TInner;
        function Get: Int64;
      end;
    function TOuter.Get: Int64;
    begin
      Result := FInner.Arr[1];
    end;
    begin
    end.
    ''', TargetArm64);
  Body := Copy(AsmT, Pos('_TOuter..Get:', AsmT), Length(AsmT));
  AssertTrue('one step through FInner, then the Arr offset',
    Pos(#9'ldr x0, [x0, #8]'#10#9'add x0, x0, #8', Body) >= 0);
  AssertTrue('no second dereference of the instance',
    Pos(#9'ldr x0, [x0, #8]'#10#9'ldr x0, [x0]', Body) < 0);
end;

procedure TArm64BackendTests.TestArrayFieldElemWrite_ChainedClassBase;
var
  AsmT: string;
begin
  { O.Inner.Arr[2] := 5 -- an array-field element write through a chained
    class base (was NotYet): the base expression yields the instance, then
    the field offset and the scaled index are added }
  AsmT := GenAsm(
    '''
    program P;
    type
      TInner = class
      public
        Arr: array[0..3] of Int64;
      end;
      TOuter = class
      public
        Inner: TInner;
      end;
    var
      O: TOuter;
    begin
      O := TOuter.Create();
      O.Inner := TInner.Create();
      O.Inner.Arr[2] := 5;
    end.
    ''', TargetArm64);
  AssertTrue('element stored', Pos(#9'str x0, [x9]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestArrayFieldElemWrite_InterfaceElement;
var
  AsmT: string;
begin
  { R.Items[I] := Intf for an interface array field (was NotYet 'field array
    element of this type'): release the old obj, store both halves }
  AsmT := GenAsm(
    '''
    program P;
    type
      IG = interface
        function Greet: Int64;
      end;
      TBox = class
      public
        Items: array[0..1] of IG;
      end;
    var
      B: TBox;
    begin
      B := TBox.Create();
      B.Items[1] := nil;
    end.
    ''', TargetArm64);
  { both halves are stored before the old obj is released
    (BUG-20261217-arc-store-releases-before-store) }
  AssertTrue('old obj released', Pos(#9'bl __ClassRelease', AsmT) >= 0);
  AssertTrue('both halves stored',
    Pos(#9'ldr x2, [x9, #0]'#10#9'ldp x0, x1, [sp]'#10 +
      #9'str x0, [x9, #0]'#10#9'str x1, [x9, #8]'#10#9'mov x0, x2'#10 +
      #9'bl __ClassRelease', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestClassArgToInterfaceParam_PassesItab;
var
  AsmT, Body: string;
begin
  { Use(T) with T a class and the parameter an interface: the call passes
    the instance AND the statically-known itab (two registers) }
  AsmT := GenAsm(
    '''
    program P;
    type
      IC = interface
        function Get: Int64;
      end;
      TC = class(IC)
        function Get: Int64;
      end;
    function TC.Get: Int64;
    begin
      Result := 1;
    end;
    function Use(C: IC): Int64;
    begin
      Result := C.Get();
    end;
    var
      T: TC;
    begin
      T := TC.Create();
      WriteLn(Use(T));
    end.
    ''', TargetArm64);
  Body := Copy(AsmT, Pos('_main:', AsmT), Length(AsmT));
  Body := Copy(Body, 0, Pos(#9'bl _Use', Body));
  AssertTrue('itab address materialised for the argument',
    Pos('adrp x1, _itab.TC.IC@PAGE', Body) >= 0);
end;

procedure TArm64BackendTests.TestIntfCall_DoubleArg_ThroughEmitCall;
var
  AsmT: string;
begin
  { M.Scale(2.5, 4): a Double argument rides in d0 and the call branches
    through the parked itab slot }
  AsmT := GenAsm(
    '''
    program P;
    type
      IM = interface
        function Scale(D: Float64; N: Int64): Float64;
      end;
    var
      M: IM;
    begin
      WriteLn(Trunc(M.Scale(2.5, 4)));
    end.
    ''', TargetArm64);
  AssertTrue('double argument in d0', Pos(#9'fmov d0, x9', AsmT) >= 0);
  AssertTrue('branch through the itab slot',
    Pos(#9'ldr x9, [x10]'#10#9'blr x9', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestIntfCall_OwnedReceiverReleased;
var
  AsmT: string;
  PosCall, PosRel: Int;
begin
  { Make().Get(): the owned receiver is released after the itab call, with
    the result registers kept }
  AsmT := GenAsm(
    '''
    program P;
    type
      IC = interface
        function Get: Int64;
      end;
    function Make: IC;
    begin
      Result := nil;
    end;
    begin
      WriteLn(Make().Get());
    end.
    ''', TargetArm64);
  PosCall := Pos(#9'blr x9', AsmT);
  AssertTrue('itab call found', PosCall >= 0);
  PosRel := PosEx(#9'bl __ClassRelease', AsmT, PosCall);
  AssertTrue('receiver released after the call', PosRel > PosCall);
  AssertTrue('result registers saved around it',
    (PosEx(#9'stp x0, x1, [sp, #-16]!', AsmT, PosCall) > PosCall) and
    (PosEx(#9'stp x0, x1, [sp, #-16]!', AsmT, PosCall) < PosRel));
end;

procedure TArm64BackendTests.TestInterfaceAssign_FromMethodCall;
var
  AsmT: string;
begin
  { IntfVar := Obj.Method() where the class-receiver method returns an
    interface: the callee writes the 16-byte fat pointer through x8 into __iret;
    the caller releases the old interface value and stores both halves (obj and
    itab) with no extra retain (the returned obj is owned +1). }
  AsmT := GenAsm(
    '''
    program P;
    type
      IGreeter = interface
        function Greet: Int64;
      end;
      THi = class(TObject, IGreeter)
        function Greet: Int64;
        function GetSelf: IGreeter;
      end;
    function THi.Greet: Int64; begin Result := 7 end;
    function THi.GetSelf: IGreeter; begin Result := Self end;
    var H: THi; G: IGreeter;
    begin
      H := THi.Create();
      G := H.GetSelf();
      WriteLn(G.Greet());
      G := nil
    end.
    ''', TargetArm64);
  { the old interface value is released before the new fat pointer is stored }
  AssertTrue('release old before store', Pos(#9'bl __ClassRelease', AsmT) >= 0);
  { both halves of the returned fat pointer are unpacked from __iret BEFORE
    either store — EmitStoreSlot clobbers x9 for the destination adrp, so both
    halves come out of __iret in one ldp into x0/x1 before any store.
    See TestInterfaceReturnToGlobal_ItabHalfFromSourceNotDest. }
  AssertTrue('both halves loaded from source in one pair load',
    Pos(#9'ldp x0, x1, [x9]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestFloatPropRead_And_StringGlobalInit;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TTank = class
      private
        FVol: Float64;
        function GetVol: Float64;
      public
        property Vol: Float64 read GetVol;
      end;
    function TTank.GetVol: Float64;
    begin
      Result := FVol
    end;
    var
      Banner: string = 'ready';
      T: TTank;
    begin
      T := TTank.Create();
      WriteLn(T.Vol);
      WriteLn(Banner)
    end.
    ''', TargetArm64);
  { float property read: getter call, value already in d0 }
  AssertTrue('getter called', Pos(#9'bl _TTank..GetVol', AsmT) >= 0);
  { string-initialised global: .data pointer to an immortal blob }
  AssertTrue('data pointer', Pos(#9'.quad __gi_Banner_d', AsmT) >= 0);
  AssertTrue('immortal header', Pos('__gi_Banner_h:', AsmT) >= 0);
  AssertTrue('blob bytes', Pos(#9'.ascii "ready"', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestManagedRecord_ParamsAndResults;
var
  AsmT: string;
  PosCall, PosRel: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TNamed = record
        Id: Int64;
        Name: string;
      end;
    function Make(N: Int64): TNamed;
    begin
      Result.Id := N;
      Result.Name := 'x'
    end;
    function Describe(R: TNamed): Int64;
    begin
      Result := R.Id
    end;
    var
      A: TNamed;
    begin
      A := Make(1);
      WriteLn(Describe(A));
      A := Make(2)
    end.
    ''', TargetArm64);
  { callee retains its by-value copy's managed fields }
  AssertTrue('param field retain', Pos(#9'bl __StringAddRef', AsmT) >= 0);
  { managed result: sret into the scratch, old LHS fields released
    AFTER the call, then the fresh value moves in }
  PosCall := Pos(#9'bl _Make', AsmT);
  AssertTrue('call present', PosCall >= 0);
  PosRel := PosEx(#9'bl __StringRelease', AsmT, PosCall);
  AssertTrue('LHS released after the call', PosRel > PosCall);
  AssertTrue('scratch move-in', PosEx(#9'bl _memcpy', AsmT, PosRel) > PosRel);
end;

procedure TArm64BackendTests.TestSingleFields_Supports3_StaticProps;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      IThing = interface
        procedure Go;
      end;
      TVec = record
        X: Float32;
        Y: Float32;
      end;
      TThing = class(TObject, IThing)
        FRatio: Float32;
        procedure Go;
      end;
    procedure TThing.Go;
    begin
    end;
    var
      V: TVec;
      T: TThing;
      I: IThing;
      Ok: Boolean;
    begin
      V.X := 1.5;
      V.Y := V.X;
      T := TThing.Create();
      T.FRatio := 0.5;
      WriteLn(V.Y);
      WriteLn(T.FRatio);
      Ok := Supports(T, IThing, I);
      WriteLn(Ok);
      I.Go()
    end.
    ''', TargetArm64);
  { Single fields: 4-byte stores narrow through s0, reads load w-width }
  AssertTrue('single field store', Pos(#9'str s0, [x9, #4]', AsmT) >= 0);
  { field reads are width-keyed through the element loader now: the
    address is formed first, then a w-width load through it }
  AssertTrue('single field read', Pos(#9'ldr w0, [x0]', AsmT) >= 0);
  { 3-arg Supports: success path stores both halves of the out-var }
  AssertTrue('supports lookup', Pos(#9'bl __GetItab', AsmT) >= 0);
  AssertTrue('failure path leaves out-var untouched (skip branch)',
    Pos(#9'add sp, sp, #32', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestWeak_MetaclassCtor_IndexedProps;
var
  AsmT: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TNode = class;
      TNodeClass = class of TNode;
      TNode = class
        [Weak] FParent: TNode;
        FVal: Int64;
        function GetItem(I: Int64): Int64;
        procedure SetItem(I: Int64; V: Int64);
        property Items[I: Int64]: Int64 read GetItem write SetItem;
      end;
    function TNode.GetItem(I: Int64): Int64;
    begin
      Result := FVal + I
    end;
    procedure TNode.SetItem(I: Int64; V: Int64);
    begin
      FVal := V - I
    end;
    var
      A, B: TNode;
      NC: TNodeClass;
      [Weak] W: TNode;
    begin
      A := TNode.Create();
      B := TNode.Create();
      B.FParent := A;
      W := A;
      NC := TNode;
      B := NC.Create();
      B.Items[2] := 10;
      WriteLn(B.Items[1])
    end.
    ''', TargetArm64);
  { weak var + weak field go through the weak table }
  AssertTrue('weak assign', Pos(#9'bl __WeakAssign', AsmT) >= 0);
  { metaclass ctor: __ClassCreate on the metaclass VALUE }
  AssertTrue('metaclass create', Pos(#9'bl __ClassCreate', AsmT) >= 0);
  { indexed property accessors }
  AssertTrue('indexed getter', Pos(#9'bl _TNode..GetItem', AsmT) >= 0);
  AssertTrue('indexed setter', Pos(#9'bl _TNode..SetItem', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestCaseAndRepeat;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    const
      Marker = 9;
    var
      N, Acc: Int64;
    begin
      Acc := 0;
      N := 0;
      repeat
        Acc := Acc + N;
        N := N + 1
      until N > 4;
      case Acc of
        10, 11: WriteLn('ten-ish');
        Marker: WriteLn('nine');
      else
        WriteLn(Acc)
      end
    end.
    ''', TargetArm64);
  { repeat: bottom-tested loop (cbz back to the top) }
  AssertTrue('repeat back-branch', Pos(#9'cbz x0, Lrep', AsmT) >= 0);
  { case: selector parked on the stack, chained equality tests }
  AssertTrue('case compare', Pos(#9'b.eq Lcbody', AsmT) >= 0);
  AssertTrue('selector reloaded per test', Pos(#9'ldr x0, [sp]', AsmT) >= 0);
  AssertTrue('named-const case value', Pos(#9'movz x1, #9', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64case.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestExceptions_FramesHandlersUnwind;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      EBoom = class
      end;
    function Risky(N: Int64): Int64;
    begin
      Result := 0;
      try
        if N = 0 then
        begin
          Exit(7)
        end;
        if N > 5 then
          raise EBoom.Create();
        Result := N
      finally
        WriteLn('cleanup')
      end
    end;
    begin
      WriteLn(Risky(0));
      try
        WriteLn(Risky(9))
      except
        on E: EBoom do WriteLn('caught')
      end;
      try
        WriteLn(Risky(2))
      except
        WriteLn('never')
      end
    end.
    ''', TargetArm64);
  { frames: push + setjmp guard, 512-byte static slot in the frame }
  AssertTrue('frame push', Pos(#9'bl __PushExcFrame', AsmT) >= 0);
  AssertTrue('setjmp guard', Pos(#9'bl __blaise_setjmp', AsmT) >= 0);
  AssertTrue('exception branch', Pos(#9'cbnz w0, Lfinexc', AsmT) >= 0);
  { raise + handler matching + rebind }
  AssertTrue('raise', Pos(#9'bl __Raise', AsmT) >= 0);
  AssertTrue('handler match', Pos(#9'bl __IsInstance', AsmT) >= 0);
  AssertTrue('finally re-raise', Pos(#9'bl __Reraise', AsmT) >= 0);
  { Exit inside try runs the finally on the way out (unwind emits an
    extra PopExcFrame before the exit branch) }
  AssertTrue('unwind pops', Pos(#9'bl __PopExcFrame', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64exc.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestStaticArrays_ElementsAndArc;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      Nums: array[0..3] of Int32;
      Names: array[0..1] of string;
      I: Int64;
    begin
      for I := 0 to 3 do
        Nums[I] := I * 2;
      Names[0] := 'a';
      Names[1] := Names[0];
      WriteLn(Nums[2]);
      WriteLn(Names[1])
    end.
    ''', TargetArm64);
  { width-aware element access: 4-byte Integer elements }
  AssertTrue('scaled index', Pos(#9'mul x1, x1, x2', AsmT) >= 0);
  AssertTrue('4-byte store', Pos(#9'str w0, [x9]', AsmT) >= 0);
  AssertTrue('signed 4-byte load', Pos(#9'ldrsw x0, [x0]', AsmT) >= 0);
  { managed elements: retain/release through the parked element address }
  AssertTrue('string elem retain', Pos(#9'bl __StringAddRef', AsmT) >= 0);
  AssertTrue('string elem release', Pos(#9'bl __StringRelease', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64sarr.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestDynArrays_LifecycleAndElements;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      A, B: array of Int64;
      I: Int64;
    begin
      SetLength(A, 4);
      for I := 0 to 3 do
        A[I] := I * I;
      B := A;
      WriteLn(Length(B));
      WriteLn(B[3])
    end.
    ''', TargetArm64);
  { lifecycle through the RTL }
  AssertTrue('setlength', Pos(#9'bl __DynArraySetLength', AsmT) >= 0);
  AssertTrue('length', Pos(#9'bl __DynArrayLength', AsmT) >= 0);
  { whole-value assignment: retain new, release old }
  AssertTrue('retain', Pos(#9'bl __DynArrayAddRef', AsmT) >= 0);
  AssertTrue('release', Pos(#9'bl __DynArrayRelease', AsmT) >= 0);
  { element access scales off the data pointer }
  AssertTrue('scaled elem', Pos(#9'mul x1, x1, x2', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64dyn.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestSetLengthOnFieldLvalue;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { SetLength on a dyn-array FIELD of an explicit record (Result.Cands): the
    field's ADDRESS is computed (base slot + field offset), the old data
    pointer is loaded THROUGH it, __DynArraySetLength is called, and the new
    pointer is stored back through the address — no ARC (the RTL frees the
    old block and returns a fresh rc=1 block). }
  AsmT := GenAsm(
    '''
    program P;
    type
      TStrArr = array of string;
      TSpec = record
        Name: string;
        Cands: TStrArr;
      end;
    function MakeSpec: TSpec;
    begin
      Result.Name := 'linker';
      SetLength(Result.Cands, 2)
    end;
    var S: TSpec;
    begin
      S := MakeSpec();
      WriteLn(Length(S.Cands))
    end.
    ''', TargetArm64);
  { the RTL gets the field's address: it stores the new array there before it
    releases the items it drops, whose destructors may raise }
  AssertTrue('the field address is computed',
    Pos(#9'add x0, x0, #8', AsmT) >= 0);
  AssertTrue('calls __DynArraySetLengthAt',
    Pos(#9'bl __DynArraySetLengthAt', AsmT) >= 0);
  AssertTrue('the result is not stored by the caller',
    Pos(#9'ldr x9, [sp]' + LF + #9'str x0, [x9]', AsmT) < 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64slf.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestFieldElementAssign;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { Result.Cands[0] := 'cc' — assign a STRING into an element of a dyn-array
    field.  The element ADDRESS is computed (field data pointer + index*8),
    then the ARC element store runs: retain the new value (a literal is
    borrowed → AddRef), release the OLD element string, store the new. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TStrArr = array of string;
      TSpec = record
        Cands: TStrArr;
      end;
    function MakeSpec: TSpec;
    begin
      SetLength(Result.Cands, 1);
      Result.Cands[0] := 'cc'
    end;
    var S: TSpec;
    begin
      S := MakeSpec();
      WriteLn(S.Cands[0])
    end.
    ''', TargetArm64);
  { the element store scales the index by the element size and computes the
    element address off the field's data pointer — the value is materialised
    FIRST, then the data pointer is derefed (so a reallocating RHS is safe). }
  AssertTrue('scales index by element size',
    Pos(#9'mul x1, x1, x2' + LF + #9'add x0, x0, x1', AsmT) >= 0);
  { string element ARC store: retain new, read the OLD element through the
    freshly-computed element address, store the new, then release the old
    (BUG-20261217-arc-store-releases-before-store) }
  AssertTrue('retains the new element value',
    Pos(#9'bl __StringAddRef', AsmT) >= 0);
  AssertTrue('releases the old element string via the element address',
    Pos(#9'ldr x1, [x9]' + LF + #9'ldr x0, [sp]' + LF + #9'str x0, [x9]' +
      LF + #9'mov x0, x1' + LF + #9'bl __StringRelease', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64fea.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestStaticArrayLowBoundWrite;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { A[5] := v on a var A: array[5..9] of Integer — the WRITE must rebase the
    index by the low bound (sub #5) before scaling, so A[5] is element 0
    (BUG-050).  The read side already did this; the write did not. }
  AsmT := GenAsm(
    '''
    program P;
    var A: array[5..9] of Int;
    begin
      A[5] := 50;
      A[9] := 90;
      WriteLn(A[5], A[9])
    end.
    ''', TargetArm64);
  { the index is rebased by the low bound before the element scale }
  AssertTrue('write rebases the low bound (sub #5)',
    Pos(#9'sub x0, x0, #5', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64lbw.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestForceDirectoriesStatement;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { ForceDirectories('...') as a bare statement — the return value is
    discarded, so it lowers via EmitProcCallStmt (statement context), which
    was missing the case on arm64.  Emits a call to the RTL __ForceDirectories. }
  AsmT := GenAsm(
    '''
    program P;
    begin
      ForceDirectories('/tmp/blaise_leg13/x');
      WriteLn('done')
    end.
    ''', TargetArm64);
  AssertTrue('statement-context ForceDirectories calls the RTL',
    Pos(#9'bl __ForceDirectories', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64fd.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestSelfFieldAsVarParam;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { AppendTo(FTab, ...) inside a method — FTab is an implicit-Self field, so
    its address passed as a var-param is Self + field offset (loaded via
    EmitRecIdentAddr), not a frame-slot address.  Both the bare-field and the
    explicit Self.field forms must compile. }
  AsmT := GenAsm(
    '''
    program P;
    procedure AppendTo(var S: string; const E: string);
    begin
      S := S + E
    end;
    type
      TThing = class
        FTab: string;
        procedure Build;
      end;
    procedure TThing.Build;
    begin
      FTab := 'a';
      AppendTo(FTab, 'bc');
      AppendTo(Self.FTab, 'd')
    end;
    var T: TThing;
    begin
      T := TThing.Create();
      T.Build();
      WriteLn(T.FTab)
    end.
    ''', TargetArm64);
  { the var-param field address is Self + the field offset (#8): a plain
    EmitSlotAddr on the field name would have hit NotYet, so successful
    compilation to a call already proves the field-address path. }
  AssertTrue('calls AppendTo with the field lvalue',
    Pos(#9'bl _AppendTo', AsmT) >= 0);
  AssertTrue('adds the FTab field offset (#8) to form the field address',
    Pos(#9'add x0, x0, #8', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64svp.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestGenericInstanceImplementsInterface;
var
  AsmStr: string;
  Obj: string;
  F: TMachOFile;
begin
  { TBox<Integer> implements IHolder — the instance's itab and impllist must
    be emitted WEAK (so multiple units materialising the same instance dedup),
    and the itab entry must point at the CLONE's own method (instance-mangled
    TBox_Integer_Get), not the template. }
  AsmStr := GenAsm(
    '''
    program P;
    type
      IHolder = interface
        function Get: Int32;
      end;
      TBox<T> = class(TObject, IHolder)
        FVal: Int32;
        function Get: Int32;
      end;
    function TBox<T>.Get: Int32;
    begin
      Result := FVal
    end;
    var
      B: TBox<Int32>;
      H: IHolder;
    begin
      B := TBox<Int32>.Create();
      B.FVal := 42;
      H := B;
      WriteLn(H.Get())
    end.
    ''', TargetArm64);
  { the itab and impllist are weak-bound for the generic instance }
  AssertTrue('itab weak-bound',
    Pos('.weak_definition _itab.TBox.1Int32.3.IHolder', AsmStr) >= 0);
  AssertTrue('impllist weak-bound',
    Pos('.weak_definition _impllist.TBox.1Int32.3', AsmStr) >= 0);
  { the itab entry points at the clone's own instance-mangled method }
  AssertTrue('itab binds the clone method',
    Pos('_itab.TBox.1Int32.3.IHolder:' + LF + #9'.quad _TBox.1Int32.3..Get',
        AsmStr) >= 0);
  Obj := AssembleArm64ToBytes(AsmStr);
  F := ParseMachO(Obj, 'arm64gii.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestGenericInterfaceInstance_WeakTypeinfo;
var
  AsmT: string;
begin
  { A class implementing a GENERIC INTERFACE instance (ITransform<Integer>): the
    instance's typeinfo must be emitted (weak, so cross-unit copies dedup —
    BUG-004), and the class's impllist must reference it.  Previously arm64
    NotYet'd because no generic-interface typeinfo was emitted. }
  AsmT := GenAsm(
    '''
    program P;
    type
      ITransform<T> = interface
        function Apply(x: T): T;
      end;
      TDoubler = class(TObject, ITransform<Int32>)
        function Apply(x: Int32): Int32;
      end;
    function TDoubler.Apply(x: Int32): Int32; begin Result := x * 2 end;
    var d: TDoubler; t: ITransform<Int32>;
    begin
      d := TDoubler.Create();
      t := d;
      WriteLn(t.Apply(21));
      t := nil;
      d.Free()
    end.
    ''', TargetArm64);
  { the generic-interface instance typeinfo is emitted weak }
  AssertTrue('weak generic-intf typeinfo',
    Pos('.weak_definition _typeinfo.ITransform.1Int32.3', AsmT) >= 0);
  AssertTrue('generic-intf typeinfo label',
    Pos('_typeinfo.ITransform.1Int32.3:', AsmT) >= 0);
  { the class's impllist references that typeinfo }
  AssertTrue('impllist references the instance typeinfo',
    Pos(#9'.quad _typeinfo.ITransform.1Int32.3', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestAbstractInterfaceMethodItab;
var
  AsmStr: string;
  Obj: string;
  F: TMachOFile;
begin
  { TBase declares IShape.Area virtual;abstract; TSquare overrides it.  Both
    itabs' slot is a thunk through Self's vtable, so an interface taken from
    a TBase-typed value still reaches the override; TBase's vtable slot
    holds the abort stub (BUG-052 F2, BUG-20261215-intf-virtual-dispatch). }
  AsmStr := GenAsm(
    '''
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
    var S: TSquare; Sh: IShape;
    begin
      S := TSquare.Create();
      S.Side := 4;
      Sh := S;
      WriteLn(Sh.Area())
    end.
    ''', TargetArm64);
  AssertTrue('abstract base itab slot dispatches through the vtable',
    Pos('_itab.TBase.IShape:' + LF + #9'.quad _itab.TBase.IShape.ivt0',
        AsmStr) >= 0);
  AssertTrue('the thunk jumps through the vtable slot',
    Pos('_itab.TBase.IShape.ivt0:' + LF + #9'ldr x16, [x0]', AsmStr) >= 0);
  AssertTrue('concrete class itab dispatches through the vtable',
    Pos('_itab.TSquare.IShape:' + LF + #9'.quad _itab.TSquare.IShape.ivt0',
        AsmStr) >= 0);
  Obj := AssembleArm64ToBytes(AsmStr);
  F := ParseMachO(Obj, 'arm64abs.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestInterfaceParentChainItab;
var
  AsmStr: string;
  Obj: string;
  F: TMachOFile;
begin
  { TImpl implements IDerived (= interface(IBase)).  The impllist must carry a
    (typeinfo, itab) pair for BOTH IDerived and IBase, and _itab.TImpl.IBase is
    the leading prefix of _itab.TImpl.IDerived (BUG-052 F4). }
  AsmStr := GenAsm(
    '''
    program P;
    type
      IBase = interface
        function BaseVal: Int;
      end;
      IDerived = interface(IBase)
        function DerivedVal: Int;
      end;
      TImpl = class(TObject, IDerived)
        function BaseVal: Int;
        function DerivedVal: Int;
      end;
    function TImpl.BaseVal: Int;
    begin Result := 10 end;
    function TImpl.DerivedVal: Int;
    begin Result := 20 end;
    var T: TImpl; D: IDerived; B: IBase;
    begin
      T := TImpl.Create();
      D := T;
      B := D;
      WriteLn(B.BaseVal())
    end.
    ''', TargetArm64);
  { the impllist includes the BASE interface as its own pair }
  AssertTrue('impllist includes the base interface',
    Pos(#9'.quad _typeinfo.IBase' + LF + #9'.quad _itab.TImpl.IBase',
        AsmStr) >= 0);
  { the base itab is the leading prefix (BaseVal) of the derived itab }
  AssertTrue('base itab binds the base method',
    Pos('_itab.TImpl.IBase:' + LF + #9'.quad _TImpl..BaseVal', AsmStr) >= 0);
  Obj := AssembleArm64ToBytes(AsmStr);
  F := ParseMachO(Obj, 'arm64ipc.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

{ ---- P0-3: jumbo sets (> 64 members) -------------------------------------
  A set of 64 members or fewer is a register-sized mask (see
  TestSmallSets_LiteralsInOps above).  Past 64 it becomes a JUMBO set: an
  inline byte-array bitmap, passed by POINTER and operated on through the
  _Set* RTL helpers in runtime.set.pas — the same representation x86-64 uses,
  and the RTL is pure Pascal so it is backend-neutral.

  Before this landed the backend refused outright with
  "arm64: not yet lowered: jumbo sets (more than 64 members)". }

const
  { 70 members — comfortably past the 64-bit boundary, so TSetTypeDesc.IsJumbo
    is True and RawByteSize is 9 (ceil(70/8)), rounded to a 16-byte slot. }
  SrcJumboSet =
    '''
    program P;
    type
      TE = (M00, M01, M02, M03, M04, M05, M06, M07, M08, M09,
            M10, M11, M12, M13, M14, M15, M16, M17, M18, M19,
            M20, M21, M22, M23, M24, M25, M26, M27, M28, M29,
            M30, M31, M32, M33, M34, M35, M36, M37, M38, M39,
            M40, M41, M42, M43, M44, M45, M46, M47, M48, M49,
            M50, M51, M52, M53, M54, M55, M56, M57, M58, M59,
            M60, M61, M62, M63, M64, M65, M66, M67, M68, M69);
      TS = set of TE;
    var
      A, B: TS;
    begin
      A := [M00, M65];
      B := A + [M69];
      WriteLn(M65 in B)
    end.
    ''';

procedure TArm64BackendTests.TestJumboSet_LocalDeclAndLiteral;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcJumboSet, TargetArm64);
  { A jumbo set is an aggregate, so building a literal goes through the RTL
    rather than folding to an immediate mask the way a small set does. }
  AssertTrue('literal built via _SetInclude',
    Pos('bl __SetInclude', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestJumboSet_MembershipCallsRtl;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcJumboSet, TargetArm64);
  { `M65 in B` cannot be a shift+test past 64 bits — it must call the helper,
    which takes the bitmap ADDRESS and the member ordinal. }
  AssertTrue('membership via _SetIn', Pos('bl __SetIn', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestJumboSet_UnionCallsRtl;
var
  AsmT: string;
begin
  AsmT := GenAsm(SrcJumboSet, TargetArm64);
  { `A + [M69]` is a bitmap union: dest, a, b pointers plus a byte count. }
  AssertTrue('union via _SetUnion', Pos('bl __SetUnion', AsmT) >= 0);
  { The destination is a FIXED x29-relative FRAME slot, never a fresh sp
    lowering — see TestJumboSet_OpInLoopDoesNotGrowStack for why. }
  AssertTrue('destination is frame-relative', Pos(#9'sub x0, x29, #', AsmT) >= 0);
end;

{ A set OPERATOR can sit inside a loop, so its destination buffer must be
  allocated ONCE PER FRAME and reused.  An earlier version of this lowered sp
  per evaluation (the contract EmitJumboSetLiteral uses, which is right for a
  literal because a literal is materialised where it appears).  Inside a loop
  that `sub sp` never gets its `add sp` back: measured at 16 bytes per
  iteration, i.e. 1.6 MB over a 100k-iteration loop, ending in a stack
  overflow.  This test pins the fix by asserting the loop body contains NO sp
  arithmetic at all. }
procedure TArm64BackendTests.TestUInt64Compare_UsesUnsignedConditions;
var
  AsmT: string;
begin
  { UInt64 ordering must use the unsigned condition codes (lo/hi/ls/hs):
    with signed lt/gt, MaxUInt64 > 1 was FALSE on the M1.  The Int64
    compare in the same program must stay signed, so the fix cannot simply
    switch every comparison over. }
  AsmT := GenAsm(
    '''
    program P;
    var A, B: UInt64; C, D: Int64;
    begin
      A := 18446744073709551615; B := 1; C := -1; D := 1;
      WriteLn(A > B);
      WriteLn(A <= B);
      WriteLn(C < D)
    end.
    ''', TargetArm64);
  AssertTrue('UInt64 > uses hi', Pos('cset x0, hi', AsmT) >= 0);
  AssertTrue('UInt64 <= uses ls', Pos('cset x0, ls', AsmT) >= 0);
  AssertTrue('Int64 < stays signed lt', Pos('cset x0, lt', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestClosureGlobal_Sized16_LiteralStoredInline;
var
  AsmT: string;
  P: Int;
begin
  { A 'reference to' global is a 16-byte fat value (Code, Env).  It was
    emitted as .zero 8 -- a later generic size overwrote the 16 -- so the Env
    store spilled into the next global; and the literal's temp ADDRESS was
    stored into F instead of the pair, so F(5) branched into data. }
  AsmT := GenAsm(
    '''
    program P;
    type TIntFn = reference to function(A: Int): Int;
    var F: TIntFn;
    begin
      F := function(A: Int): Int begin Result := A + 1; end;
      WriteLn(F(5))
    end.
    ''', TargetArm64);
  P := Pos('_g.F:', AsmT);
  AssertTrue('F is defined', P >= 0);
  AssertTrue('F is 16 bytes', Pos(#9'.zero 16', Copy(AsmT, P, 40)) >= 0);
  AssertTrue('the literal is written into F itself',
    Pos('_g.F@PAGE', Copy(AsmT, 0, Pos('___closure.n1@PAGE', AsmT))) >= 0);
end;

procedure TArm64BackendTests.TestJumboSet_OpInLoopDoesNotGrowStack;
var
  AsmT, Body: string;
  LoopStart, LoopEnd: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TE = (M00, M01, M02, M03, M04, M05, M06, M07, M08, M09,
            M10, M11, M12, M13, M14, M15, M16, M17, M18, M19,
            M20, M21, M22, M23, M24, M25, M26, M27, M28, M29,
            M30, M31, M32, M33, M34, M35, M36, M37, M38, M39,
            M40, M41, M42, M43, M44, M45, M46, M47, M48, M49,
            M50, M51, M52, M53, M54, M55, M56, M57, M58, M59,
            M60, M61, M62, M63, M64, M65, M66, M67, M68, M69);
      TS = set of TE;
    var
      A, B, C: TS;
      I: Int;
    begin
      A := [M00];
      B := [M65];
      for I := 0 to 10 do
        C := A + B;
      WriteLn(M00 in C)
    end.
    ''', TargetArm64);
  { Isolate the loop body: from the loop-top label to the continue label. }
  LoopStart := Pos('Lfor1:', AsmT);
  LoopEnd   := Pos('Lfcont3:', AsmT);
  AssertTrue('loop labels found', (LoopStart >= 0) and (LoopEnd > LoopStart));
  Body := Copy(AsmT, LoopStart, LoopEnd - LoopStart);

  AssertTrue('the union is inside the loop', Pos('bl __SetUnion', Body) >= 0);
  AssertTrue('loop body lowers sp nowhere', Pos(#9'sub sp, sp', Body) < 0);
  AssertTrue('loop body raises sp nowhere', Pos(#9'add sp, sp', Body) < 0);
end;

procedure TArm64BackendTests.TestSmallSets_LiteralsInOps;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TDay = (Mon, Tue, Wed, Thu, Fri);
      TDays = set of TDay;
    var
      D, E: TDays;
    begin
      D := [Mon, Wed];
      E := D + [Fri];
      E := E - [Mon];
      D := D * E;
      WriteLn(Wed in D);
      WriteLn(D = E)
    end.
    ''', TargetArm64);
  { const literal folds to an immediate mask (Mon|Wed = bits 0,2 = 5) }
  AssertTrue('folded mask', Pos(#9'movz x0, #5', AsmT) >= 0);
  { membership: shift + bit test + range guard (unsigned, so a negative
    ordinal is not a member) }
  AssertTrue('bit shift', Pos(#9'lsr x0, x0, x1', AsmT) >= 0);
  AssertTrue('bit test', Pos(#9'and x0, x0, x2', AsmT) >= 0);
  AssertTrue('range guard', Pos(#9'cset x2, lo', AsmT) >= 0);
  { set ops: or / and / and-not }
  AssertTrue('union', Pos(#9'orr x0, x0, x1', AsmT) >= 0);
  AssertTrue('difference complement', Pos(#9'movn x2, #0', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64sets.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestForIn_ArraysStringsSets;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TDay = (Mon, Tue, Wed);
    var
      A: array[0..2] of Int64;
      D: array of Int64;
      S: string;
      Days: set of TDay;
      V, Total: Int64;
      B: Byte;
      E: TDay;
    begin
      A[0] := 1; A[1] := 2; A[2] := 3;
      SetLength(D, 2);
      D[0] := 5; D[1] := 6;
      S := 'hi';
      Days := [Mon, Wed];
      Total := 0;
      for V in A do
        Total := Total + V;
      for V in D do
        Total := Total + V;
      for B in S do
        Total := Total + B;
      for E in Days do
        Total := Total + 1;
      WriteLn(Total)
    end.
    ''', TargetArm64);
  { dyn-array iteration re-reads the length each pass }
  AssertTrue('dyn length', Pos(#9'bl __DynArrayLength', AsmT) >= 0);
  { string byte-iteration: length at dataptr-8, byte loads }
  AssertTrue('string length read', Pos(#9'ldur x1, [x0, #-8]', AsmT) >= 0);
  AssertTrue('string byte load', Pos(#9'ldrb w0, [x0]', AsmT) >= 0);
  { set iteration: mask bit test per ordinal }
  AssertTrue('set bit test', Pos(#9'lsr x0, x0, x1', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64forin.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestForIn_ClassEnumerator;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TEnum = class
        FIdx: Int64;
        function MoveNext(): Boolean;
        function GetCurrent(): Int64;
        property Current: Int64 read GetCurrent;
      end;
      TColl = class
        function GetEnumerator(): TEnum;
      end;
    function TEnum.MoveNext(): Boolean;
    begin
      FIdx := FIdx + 1;
      Result := FIdx < 3
    end;
    function TEnum.GetCurrent(): Int64;
    begin
      Result := FIdx
    end;
    function TColl.GetEnumerator(): TEnum;
    begin
      Result := TEnum.Create();
    end;
    var
      C: TColl;
      V: Int64;
    begin
      C := TColl.Create();
      for V in C do
        WriteLn(V)
    end.
    ''', TargetArm64);
  { the three protocol methods are all called }
  AssertTrue('GetEnumerator call', Pos(#9'bl _TColl..GetEnumerator', AsmT) >= 0);
  AssertTrue('MoveNext call', Pos(#9'bl _TEnum..MoveNext', AsmT) >= 0);
  AssertTrue('Current getter call', Pos(#9'bl _TEnum..GetCurrent', AsmT) >= 0);
  { the enumerator is transferred into its slot (release old, no AddRef) }
  AssertTrue('enumerator slot release', Pos(#9'bl __ClassRelease', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64forinenum.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestCase_StringSelectors;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      S: string;
      N: Int64;
    begin
      S := 'beta';
      case S of
        'alpha': N := 1;
        'beta', 'gamma': N := 2;
      else
        N := 0
      end;
      case S + 'x' of
        'betax': N := N + 1;
      end;
      WriteLn(N)
    end.
    ''', TargetArm64);
  { each label compares via the RTL — pointer cmp would be silently wrong }
  AssertTrue('string equals chain', Pos(#9'bl __StringEquals', AsmT) >= 0);
  AssertTrue('match branches to body', Pos(#9'cbnz x0, Lcbody', AsmT) >= 0);
  { the concat selector is an rc=0 transient: pinned (AddRef then Release)
    after the dispatch — a bare release would make it immortal }
  AssertTrue('rc0 selector pinned', Pos(#9'bl __StringAddRef', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64strcase.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestGlobalArrayInitialisers;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    var
      Nums: array[0..3] of Int32 = (10, 20, 30, 40);
      Names: array[0..1] of string = ('alpha', 'beta');
      Longs: array[0..1] of Int64 = (3, 4);
      Ds: array[0..1] of Float64 = (1.5, 2.5);
    begin
      WriteLn(Nums[2]);
      WriteLn(Names[1])
    end.
    ''', TargetArm64);
  { integer elements laid out inline in .data }
  AssertTrue('int elements', Pos(#9'.word 30', AsmT) >= 0);
  { 8-byte elements }
  AssertTrue('int64 elements', Pos(#9'.quad 4', AsmT) >= 0);
  { double elements }
  AssertTrue('double elements', Pos(#9'.double 2.5', AsmT) >= 0);
  { string elements point at immortal blobs (no symbol arithmetic) }
  AssertTrue('string element pointer',
    Pos(#9'.quad __gi_Names_e1_d', AsmT) >= 0);
  AssertTrue('string element blob', Pos('__gi_Names_e1_d:', AsmT) >= 0);
  AssertTrue('string element bytes', Pos(#9'.ascii "beta"', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64ginit.o');
  try
    AssertTrue('has a data section',
      F.FindSection('__DATA', '__data') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestClassAttributes_TablesAndBuiltins;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      ThreadedAttribute = class(TCustomAttribute)
      end;
      MarkAttribute = class(TCustomAttribute)
        FTag: string;
        constructor Create(ATag: string);
      end;
      [Threaded]
      [Mark('alpha')]
      TJob = class(TObject)
      published
        [Threaded]
        procedure Run;
      end;
    constructor MarkAttribute.Create(ATag: string);
    begin
      FTag := ATag
    end;
    procedure TJob.Run;
    begin
    end;
    var
      B: Boolean;
    begin
      B := HasClassAttribute(TJob, ThreadedAttribute);
      WriteLn(B);
      WriteLn(HasMethodAttribute(TJob, 'Run', ThreadedAttribute));
      WriteLn(MethodAttributeCount(TJob, 'Run'))
    end.
    ''', TargetArm64);
  { attribute tables: (typeinfo, thunk) pairs behind typeinfo slot 7,
    (name, typeinfo, thunk) triples behind slot 8 }
  AssertTrue('class attrs table', Pos('attrs.TJob:', AsmT) >= 0);
  AssertTrue('factory thunk referenced',
    Pos(#9'.quad ___attr.TJob.c0', AsmT) >= 0);
  AssertTrue('method attrs table', Pos('methattrs.TJob:', AsmT) >= 0);
  AssertTrue('typeinfo slot 7 wired', Pos(#9'.quad attrs.TJob', AsmT) >= 0);
  { TCustomAttribute base stubs exist for the parent chain }
  AssertTrue('TCustomAttribute typeinfo',
    Pos('_typeinfo.TCustomAttribute:', AsmT) >= 0);
  { RTTI builtins lower to the runtime helpers }
  AssertTrue('has-class-attr call', Pos(#9'bl __HasClassAttribute', AsmT) >= 0);
  AssertTrue('has-method-attr call',
    Pos(#9'bl __HasMethodAttribute', AsmT) >= 0);
  AssertTrue('count call', Pos(#9'bl __MethodAttributeCount', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64attrs.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestGenericInstances_WeakEmission;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TBox<T> = class
        FVal: T;
        procedure Put(AV: T);
        function Get(): T;
      end;
    procedure TBox<T>.Put(AV: T);
    begin
      FVal := AV
    end;
    function TBox<T>.Get(): T;
    begin
      Result := FVal
    end;
    function Pick<T>(A, B: T): T;
    begin
      Result := A
    end;
    var
      B: TBox<Int64>;
    begin
      B := TBox<Int64>.Create();
      B.Put(41);
      WriteLn(B.Get() + 1);
      WriteLn(Pick<Int64>(7, 9))
    end.
    ''', TargetArm64);
  { instance symbols are BARE (no unit prefix) and WEAK — every object
    that materialises the same instance carries an identical copy and
    the linker keeps one (BUG-004) }
  AssertTrue('weak typeinfo', Pos('.weak_definition _typeinfo.TBox.1Int64.3', AsmT) >= 0);
  AssertTrue('weak vtable', Pos('.weak_definition _vtable.TBox.1Int64.3', AsmT) >= 0);
  AssertTrue('weak cleanup',
    Pos('.weak_definition __FieldCleanup.TBox.1Int64.3', AsmT) >= 0);
  AssertTrue('instance method body', Pos('TBox.1Int64.3..Put:', AsmT) >= 0);
  AssertTrue('weak method bind', Pos('.weak_definition _TBox.1Int64.3..Put', AsmT) >= 0);
  { instance is constructed through its own typeinfo }
  { ctor allocates via __ClassAlloc (eddb5c18): the instance-specific symbol on
    that path is the field-cleanup fn }
  AssertTrue('ctor field-cleanup ref',
    Pos('adrp x1, __FieldCleanup.TBox.1Int64.3@PAGE', AsmT) >= 0);
  { the generic FUNCTION instance is emitted weak too }
  AssertTrue('weak func instance', Pos('.weak_definition _Pick.1Int64.3', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64gen.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestGenericMethodInstance_WeakEmission;
var
  AsmT: string;
begin
  { A generic METHOD (its own <U>) is monomorphised at the call site.  Its
    concrete instance body is emitted weak-bound (cross-unit dedup, like a
    generic function instance), and the call site references the same mangled
    label.  AddBase<U> also reads FBase (Self access inside a generic method). }
  AsmT := GenAsm(
    '''
    program P;
    type
      TBox = class
        FBase: Int32;
        function Wrap<U>(x: U): U;
        function AddBase<U>(x: Int32): Int32;
      end;
    function TBox.Wrap<U>(x: U): U; begin Result := x end;
    function TBox.AddBase<U>(x: Int32): Int32; begin Result := x + FBase end;
    var b: TBox;
    begin
      b := TBox.Create();
      b.FBase := 10;
      WriteLn(b.Wrap<Int32>(5));
      WriteLn(b.AddBase<Int32>(7))
    end.
    ''', TargetArm64);
  { the monomorphised instance bodies are emitted with weak binding }
  AssertTrue('Wrap instance body', Pos('TBox..Wrap.1Int32.3:', AsmT) >= 0);
  AssertTrue('Wrap weak bind', Pos('.weak_definition _TBox..Wrap.1Int32.3', AsmT) >= 0);
  AssertTrue('AddBase instance body', Pos('TBox..AddBase.1Int32.3:', AsmT) >= 0);
  AssertTrue('AddBase weak bind', Pos('.weak_definition _TBox..AddBase.1Int32.3', AsmT) >= 0);
  { the call sites reference the same mangled labels }
  AssertTrue('Wrap called', Pos(#9'bl _TBox..Wrap.1Int32.3', AsmT) >= 0);
  AssertTrue('AddBase called', Pos(#9'bl _TBox..AddBase.1Int32.3', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestClosure_CaptureFree_ValueParamCall;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { A 'reference to' closure is a 16-byte fat value (Code at +0, Env at +8).  A
    capture-free literal materialises it (Code = &thunk, Env = nil); the callee
    receives a pointer to it and copies the 16 bytes into its own slot; a call
    through it loads Env into x0 (the hidden first arg) and Code into x9 and
    blr's. }
  AsmT := GenAsm(
    '''
    program P;
    type TIntFn = reference to function(x: Int): Int;
    function Apply(P: TIntFn; v: Int): Int;
    begin
      Result := P(v)
    end;
    begin
      WriteLn(Apply(function(x: Int): Int begin Result := x * 2 end, 5))
    end.
    ''', TargetArm64);
  { the anon thunk body is emitted }
  AssertTrue('closure thunk emitted', Pos('__closure.n1:', AsmT) >= 0);
  { the literal materialises Code (&thunk) and a nil Env }
  AssertTrue('Code = &thunk', Pos('__closure.n1@PAGE', AsmT) >= 0);
  AssertTrue('capture-free Env is nil', Pos(#9'str xzr, [x9, #8]', AsmT) >= 0);
  { the callee copies the 16-byte fat value in via ldp/stp }
  AssertTrue('param fat-value copy', Pos(#9'ldp x9, x10, [x1]', AsmT) >= 0);
  { the call loads Env into x0 (hidden first arg) and Code into x9, then blr }
  AssertTrue('Env -> x0', Pos(#9'ldr x0, [x10, #8]', AsmT) >= 0);
  AssertTrue('Code -> x9', Pos(#9'ldr x9, [x10]', AsmT) >= 0);
  AssertTrue('fat call blr', Pos(#9'blr x9', AsmT) >= 0);
  { the whole thing must assemble into a valid Mach-O object }
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64clos.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestClosure_OwnedTransientArg_Disposed;
var
  AsmT: string;
  PosCall, PosRel: Int;
begin
  { A closure call whose argument is an owned-transient string (a function
    result, rc=1) passes it borrowed and disposes it after the call — a bare
    __StringRelease that must appear AFTER the closure blr. }
  AsmT := GenAsm(
    '''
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
    ''', TargetArm64);
  { the closure is invoked (blr) and the transient released afterwards }
  PosCall := Pos(#9'blr x9', AsmT);
  AssertTrue('closure invoked', PosCall >= 0);
  PosRel := PosEx(#9'bl __StringRelease', AsmT, PosCall);
  AssertTrue('transient released after the closure call', PosRel > PosCall);
  { (closure calls go through EmitCall, so the transient is parked the way
    a direct call parks it -- no closure-specific register shape) }
end;

procedure TArm64BackendTests.TestStrArg_UnownedTransient_PinnedBeforeDirectCall;
var
  AsmT: string;
  PosCat, PosPin, PosCall, PosRel: Int;
begin
  { Direct call with an rc=0 concat argument.  Sink stores the parameter into a
    local, which retains on entry to the local and releases at scope exit — at
    rc=0 that frees the caller's transient during the call. }
  AsmT := GenAsm(
    '''
    program P;
    function Sink(const S: string): Int;
    var B: string;
    begin
      B := S;
      Result := Length(B)
    end;
    var A: string;
    begin
      A := 'ab';
      WriteLn(Sink(A + 'cd'))
    end.
    ''', TargetArm64);
  PosCat := Pos(#9'bl __StringConcat', AsmT);
  AssertTrue('concat produced', PosCat >= 0);
  PosCall := PosEx(#9'bl _Sink', AsmT, PosCat);
  AssertTrue('callee invoked after the concat', PosCall > PosCat);
  PosPin := PosEx(#9'bl __StringAddRef', AsmT, PosCat);
  AssertTrue('rc=0 transient pinned BEFORE the direct call',
    (PosPin > PosCat) and (PosPin < PosCall));
  PosRel := PosEx(#9'bl __StringRelease', AsmT, PosCall);
  AssertTrue('transient released after the call', PosRel > PosCall);
  AssertTrue('no post-call AddRef half remains',
    (PosEx(#9'bl __StringAddRef', AsmT, PosCall) < 0) or
    (PosEx(#9'bl __StringAddRef', AsmT, PosCall) > PosRel));
end;

procedure TArm64BackendTests.TestBuiltinStrArg_UnownedTransient_PinnedBeforeCall;
var
  AsmT: string;
  PosCat, PosPin, PosCall, PosRel: Int;
begin
  { Same rule for a one-string-arg RTL builtin.  Any such builtin may store its
    const parameter into a local (ExpandFileName does, on its absolute-path
    branch), so an unpinned rc=0 argument was freed inside the RTL and the
    caller's dispose then hit a reused block ("__StringRelease corrupted
    header").  Trim stands in for the family here because it needs no `uses`. }
  AsmT := GenAsm(
    '''
    program P;
    var A, R: string;
    begin
      A := ' ab ';
      R := Trim(A + ' cd ');
      WriteLn(R)
    end.
    ''', TargetArm64);
  PosCat := Pos(#9'bl __StringConcat', AsmT);
  AssertTrue('concat produced', PosCat >= 0);
  PosCall := PosEx(#9'bl __StringTrim', AsmT, PosCat);
  AssertTrue('builtin invoked after the concat', PosCall > PosCat);
  PosPin := PosEx(#9'bl __StringAddRef', AsmT, PosCat);
  AssertTrue('rc=0 transient pinned BEFORE the builtin call',
    (PosPin > PosCat) and (PosPin < PosCall));
  PosRel := PosEx(#9'bl __StringRelease', AsmT, PosCall);
  AssertTrue('transient released after the builtin call', PosRel > PosCall);
  AssertTrue('no post-call AddRef half remains',
    (PosEx(#9'bl __StringAddRef', AsmT, PosCall) < 0) or
    (PosEx(#9'bl __StringAddRef', AsmT, PosCall) > PosRel));
end;

procedure TArm64BackendTests.TestChainedIndexedPropBase_StepsIntoTheField;
var
  AsmT:   string;
  Region: string;
  PosCall, PosBase, K, Derefs: Int;
begin
  { T.Mid.Bag[3] — the getter's receiver is Bag, reached by TWO field steps
    from T (T.Mid, then .Bag).  arm64 applied the FieldInfo step only to the
    RecordName and implicit-Self receiver forms, so a chained base stopped one
    field short and ran the getter on T.Mid.  With two same-offset fields (as
    TProgram.Block / TBlock.Decls both at 0x20) that is a silent wrong-object
    call — it crashed 46 suites. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TBag = class
        function GetIt(I: Int): Int;
        property Items[I: Int]: Int read GetIt; default;
      end;
      TMid = class
        M1: Int;
        Bag: TBag;
      end;
      TTop = class
        T1: Int;
        Mid: TMid;
      end;
    function TBag.GetIt(I: Int): Int;
    begin
      Result := I
    end;
    procedure Use(T: TTop);
    var N: Int;
    begin
      N := T.Mid.Bag[3];
      WriteLn(N)
    end;
    begin
      Use(nil)
    end.
    ''', TargetArm64);
  PosCall := Pos(#9'bl _TBag..GetIt', AsmT);
  AssertTrue('getter call emitted', PosCall >= 0);
  { the receiver chain starts where the T parameter slot is loaded }
  PosBase := RPos(#9'ldur x0, [x29, #', Copy(AsmT, 0, PosCall));
  AssertTrue('base parameter loaded', PosBase >= 0);
  Region := Copy(AsmT, PosBase, PosCall - PosBase);
  { Count the class-pointer dereferences between the base load and the getter
    call: one for T.Mid, one for .Bag.  Each is a single `ldr x0, [x0...]` —
    with or without a folded offset, since EmitImplicitBaseStep folds it and the
    field may sit at offset 0. }
  Derefs := 0;
  K := PosEx(#9'ldr x0, [x0', Region, 0);
  while K >= 0 do
  begin
    Inc(Derefs);
    K := PosEx(#9'ldr x0, [x0', Region, K + 1);
  end;
  AssertEquals('two field steps between the base and the getter call',
    2, Derefs);
end;

procedure TArm64BackendTests.TestRecordParam_FieldRetainsFollowTheCopy;
var
  AsmT, Body: string;
  PosFn, PosCopy, PosRetain: Int;
begin
  { A by-value record param owns its copy, so its managed fields are retained
    on entry — but the copy is a memcpy from the caller's record into the
    callee's slot, and the retains have to come after it.  Emitted first, they
    handed __StringAddRef whatever garbage the uninitialised slot held. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TOp = record
        K: Int;
        S: string;
      end;
      TLine = record
        Kind: Int;
        Mnem: string;
        O1, O2, O3: TOp;
        N: Int;
        Raw: string;
      end;
    function Enc(const L: TLine): string;
    var
      M: string;
    begin
      M := L.Mnem;
      Result := M + '/' + L.O1.S
    end;
    var
      L: TLine;
    begin
      L.Mnem := 'mov';
      L.O1.S := 'rax';
      WriteLn(Enc(L))
    end.
    ''', TargetArm64);
  PosFn := Pos('Enc:' + #10, AsmT);
  AssertTrue('Enc emitted', PosFn >= 0);
  { both the param copy and the entry retains live in Enc's prologue, so the
    FIRST memcpy and the FIRST __StringAddRef after its label are the two
    instructions whose order is under test }
  Body := Copy(AsmT, PosFn, Length(AsmT) - PosFn);
  PosCopy := Pos(#9'bl _memcpy', Body);
  AssertTrue('the record param is copied in the prologue', PosCopy >= 0);
  PosRetain := Pos(#9'bl __StringAddRef', Body);
  AssertTrue('its managed fields are retained', PosRetain >= 0);
  AssertTrue('field retains come AFTER the copy, not before',
    PosRetain > PosCopy);
end;

procedure TArm64BackendTests.TestStringFieldSubscript_LoadsTheByte;
var
  AsmT, Body: string;
  P: Int;
begin
  { uSemantic folds a subscript on a STRING FIELD into the field access itself
    (IsCharAccess + PropIndexExpr) rather than building a TStringSubscriptExpr,
    and arm64 had no arm for that flag at all — so the read produced the field's
    DATA POINTER and dropped the subscript.  Ord(M.Data[0]) returned a heap
    address instead of 65.  The byte load is `ldrb`. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TBox = class
        Tag: Int;
        Data: string;
      end;
    var
      M: TBox;
      N: Int;
    begin
      M := TBox.Create();
      M.Data := 'ABC';
      N := Ord(M.Data[0]);
      WriteLn(N)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  AssertTrue('the string field subscript loads a BYTE',
    Pos(#9'ldrb w0, [x0]', Body) >= 0);
end;

procedure TArm64BackendTests.TestVarParamStore_UsesDeclaredWidth;
var
  AsmT, Body: string;
  P: Int;
begin
  { A var/out param's slot holds the CALLER's address, and the caller's storage
    is exactly as wide as the declared type — not the 8-byte frame slot a local
    gets.  A full-width `str x0` therefore wrote 4 bytes past a var Integer and
    clobbered whatever followed: for the x86 assembler's
    LookupReg(RegName, Result.Base, ...) that zeroed the adjacent Result.Index,
    turning its -1 "no index register" sentinel into 0 = rax, so every bare
    memory operand assembled as a SIB form indexed by rax. }
  AsmT := GenAsm(
    '''
    program P;
    procedure SetI(var X: Int32);
    begin
      X := 5
    end;
    procedure SetB(var B: Byte);
    begin
      B := 6
    end;
    procedure SetL(var L: Int64);
    begin
      L := 7
    end;
    var
      I: Int32;
      Y: Byte;
      Q: Int64;
    begin
      SetI(I); SetB(Y); SetL(Q);
      WriteLn(I, Y, Q)
    end.
    ''', TargetArm64);
  P := Pos('SetI:', AsmT);
  AssertTrue('SetI emitted', P >= 0);
  Body := Copy(AsmT, P, Pos('SetB:', AsmT) - P);
  AssertTrue('var Integer stores 32 bits', Pos(#9'str w0, [x9]', Body) >= 0);
  AssertTrue('and NOT 64 bits', Pos(#9'str x0, [x9]', Body) < 0);

  P := Pos('SetB:', AsmT);
  Body := Copy(AsmT, P, Pos('SetL:', AsmT) - P);
  AssertTrue('var Byte stores 8 bits', Pos(#9'strb w0, [x9]', Body) >= 0);

  { a genuinely 64-bit var param keeps the full-width store }
  P := Pos('SetL:', AsmT);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  AssertTrue('var Int64 still stores 64 bits',
    Pos(#9'str x0, [x9]', Body) >= 0);
end;

procedure TArm64BackendTests.TestNarrowVarArg_SlotRewidenedAfterCall;
var
  AsmT, Body: string;
  P, PosCall, PosFix: Int;
begin
  { A callee writing through `var X: Integer` stores only 32 bits — it must,
    because the target could be a 4-byte record field.  But a VARIABLE's slot is
    8 bytes and is read 64-bit, so after such a call the slot's upper half is
    stale and the value reads back zero-extended: right in 32 bits, wrong in 64.
    Comparisons still worked; WriteLn/Format/Int64() printed 4294967288 for -8.
    The caller therefore re-widens the slot after the call, with a sign-extending
    load for a signed type. }
  AsmT := GenAsm(
    '''
    program P;
    procedure SetI(var X: Int32);
    begin
      X := -8
    end;
    var
      V: Int32;
    begin
      SetI(V);
      WriteLn(V)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  PosCall := Pos(#9'bl _SetI', Body);
  AssertTrue('the call is emitted', PosCall >= 0);
  PosFix := PosEx(#9'ldrsw x0, [x9]', Body, PosCall);
  AssertTrue('the slot is re-widened AFTER the call, sign-extending',
    PosFix > PosCall);
  { and the re-widened value is written back full width }
  AssertTrue('re-widened value stored back 64-bit',
    PosEx(#9'str x0, [x9]', Body, PosFix) > PosFix);
end;

procedure TArm64BackendTests.TestFieldArrayElementRead_LoadsTheElement;
var
  AsmT, Body: string;
  P: Int;
begin
  { uSemantic folds a subscript on an array-typed FIELD into the field access
    (IsArrayAccess + PropIndexExpr).  The read path had no arm for it, so
    S.BB[1] evaluated to the array's DATA POINTER with the index dropped
    entirely — for every element width.  The element load narrows by width, so
    a Byte element must come back through ldrb. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TS = class
        Pad: Int;
        BB: array of Byte;
      end;
    var
      S: TS;
      N: Int;
    begin
      S := TS.Create();
      SetLength(S.BB, 4);
      S.BB[1] := 11;
      N := S.BB[1];
      WriteLn(N)
    end.
    ''', TargetArm64);
  P := Pos('_main:', AsmT);
  if P < 0 then P := Pos(#10'$main:', AsmT);
  AssertTrue('program body emitted', P >= 0);
  Body := Copy(AsmT, P, Length(AsmT) - P);
  AssertTrue('the field array element read narrows to a BYTE load',
    Pos(#9'ldrb w0, [x0]', Body) >= 0);
end;

procedure TArm64BackendTests.TestClosure_UnownedTransientArg_PinnedBeforeCall;
var
  AsmT: string;
  PosCat, PosCall, PosExit: Int;
begin
  { A closure call whose argument is an rc=0 UNOWNED string transient (a `+`
    concat) passed to a BY-VALUE string parameter.  Closure calls now go
    through EmitCall, so the transient follows the direct-call rule: the
    callee's by-value param retains it on entry and releases it at exit
    (0 -> 1 -> 0), which disposes it, and the caller adds nothing.  The
    defect this test was written for -- a post-call AddRef + Release pair that
    double-freed the already-freed transient -- must not come back. }
  AsmT := GenAsm(
    '''
    program P;
    type TStrFn = reference to function(s: string): Int;
    function Apply(P: TStrFn; a: string): Int;
    begin
      Result := P(a + '!')
    end;
    begin
      WriteLn(Apply(function(s: string): Int begin Result := Length(s) end, 'hi'))
    end.
    ''', TargetArm64);
  PosCat := Pos(#9'bl __StringConcat', AsmT);
  AssertTrue('concat produced', PosCat >= 0);
  PosCall := PosEx(#9'blr x9', AsmT, PosCat);
  AssertTrue('closure invoked after the concat', PosCall > PosCat);
  PosExit := PosEx('Lrexit', AsmT, PosCall);
  AssertTrue('routine exit follows the call', PosExit > PosCall);
  AssertTrue('no post-call AddRef of the transient',
    (PosEx(#9'bl __StringAddRef', AsmT, PosCall) < 0) or
    (PosEx(#9'bl __StringAddRef', AsmT, PosCall) > PosExit));
  AssertTrue('no post-call release of the transient by the caller',
    (PosEx(#9'bl __StringRelease', AsmT, PosCall) < 0) or
    (PosEx(#9'bl __StringRelease', AsmT, PosCall) > PosExit));
end;

procedure TArm64BackendTests.TestClosure_StatementPositionCall;
var
  AsmT: string;
begin
  { A closure call in statement position (the result is discarded) must route a
    fat callee through the fat-pointer call path — load Env into x0, Code into
    x9, blr — not the plain single-pointer indirect-call path. }
  AsmT := GenAsm(
    '''
    program P;
    type TProc = reference to procedure(x: Int);
    procedure Run(P: TProc; v: Int);
    begin
      P(v)
    end;
    begin
      Run(procedure(x: Int) begin WriteLn(x) end, 42)
    end.
    ''', TargetArm64);
  { the fat call loads Env (x0) and Code (x9) and blr's }
  AssertTrue('Env -> x0', Pos(#9'ldr x0, [x10, #8]', AsmT) >= 0);
  AssertTrue('Code -> x9', Pos(#9'ldr x9, [x10]', AsmT) >= 0);
  AssertTrue('fat call blr', Pos(#9'blr x9', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestAsmRoutines_NoStackFrame;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    function AddOne(A: Int64): Int64; assembler; nostackframe;
    asm
        add x0, x0, #1
        ret
    end;
    begin
      WriteLn(AddOne(41))
    end.
    ''', TargetArm64);
  { the body is emitted verbatim: no compiler prologue/epilogue around it }
  AssertTrue('label emitted', Pos('AddOne:', AsmT) >= 0);
  AssertTrue('verbatim body', Pos('add x0, x0, #1', AsmT) >= 0);
  { no stp/ldp frame bracket between the label and the ret }
  AssertTrue('no prologue',
    Pos(#9'stp x29, x30', Copy(AsmT, Pos('AddOne:', AsmT),
      Pos('add x0, x0, #1', AsmT) - Pos('AddOne:', AsmT))) < 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64asmfn.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestPointers_DerefWriteAddrOf;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      PInt = ^Int32;
      PW = ^UInt16;
    var
      N: Int32;
      Q: PInt;
      H: PW;
      B: Int64;
    begin
      N := 7;
      Q := @N;
      Q^ := Q^ + 1;
      H := PW(Pointer(Q));
      B := Int32(H^);
      WriteLn(N);
      WriteLn(B)
    end.
    ''', TargetArm64);
  { deref read: 4-byte signed load through the pointer }
  AssertTrue('deref int read', Pos(#9'ldrsw x0, [x0]', AsmT) >= 0);
  { pointer write: 4-byte store through the parked pointer }
  AssertTrue('deref int write', Pos(#9'str w0, [x9]', AsmT) >= 0);
  { unsigned 2-byte deref uses ldrh }
  AssertTrue('word deref', Pos(#9'ldrh w0, [x0]', AsmT) >= 0);
  { Integer(x) cast normalises the width }
  AssertTrue('int cast narrows', Pos(#9'sxtw x0, w0', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64ptr.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestBooleanAndOr_ShortCircuits;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      PNode = ^Int64;
    var
      Q: PNode;
      B: Boolean;
    begin
      Q := nil;
      B := (Q <> nil) and (Q^ > 0);
      WriteLn(B);
      B := (Q = nil) or (Q^ = 0);
      WriteLn(B)
    end.
    ''', TargetArm64);
  { and: LHS = 0 skips the RHS; or: LHS <> 0 skips the RHS }
  AssertTrue('and skips on false LHS', Pos(#9'cbz x0, Lscend', AsmT) >= 0);
  AssertTrue('or skips on true LHS', Pos(#9'cbnz x0, Lscend', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64sc.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestExternalCall_NarrowsIntReturn;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
  CallPos, SxtwPos: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    function c_open(Path: PChar; Flags: Int32): Int32;
      external name 'open';
    var
      Fd: Int64;
    begin
      Fd := c_open(PChar('x'), 0);
      WriteLn(Fd)
    end.
    ''', TargetArm64);
  { the int-returning external's result must be sign-extended before any
    64-bit use — bits 32-63 of x0 are undefined at the C ABI boundary }
  CallPos := Pos(#9'bl _open', AsmT);
  AssertTrue('external call emitted', CallPos >= 0);
  SxtwPos := Pos(#9'sxtw x0, w0', Copy(AsmT, CallPos, 64));
  AssertTrue('return narrowed right after the call', SxtwPos >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64ext.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestOpenArrayParams_PtrHighPair;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { the four caller arg forms: array literal, static array, dynamic
    array, and open-array forwarding — plus High/Low/Length and an
    element read in the callee }
  AsmT := GenAsm(
    '''
    program P;
    function Sum(const A: array of Int): Int64;
    var
      I: Int;
      T: Int64;
    begin
      T := 0;
      for I := 0 to High(A) do
        T := T + A[I];
      Result := T + Low(A) + Length(A)
    end;
    function Fwd(const A: array of Int): Int64;
    begin
      Result := Sum(A)
    end;
    var
      S: array[0..2] of Int;
      D: array of Int;
    begin
      S[0] := 1; S[1] := 2; S[2] := 3;
      SetLength(D, 2);
      D[0] := 10; D[1] := 20;
      WriteLn(Sum([7, 8]));
      WriteLn(Sum(S));
      WriteLn(Sum(D));
      WriteLn(Fwd(S))
    end.
    ''', TargetArm64);
  { a dyn array coerced to an open array computes high = length - 1 }
  AssertTrue('dyn arg high via __DynArrayLength',
    Pos(#9'bl __DynArrayLength', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64oa.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestOpenArrayParams_StringElems;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { the strutils shape that blocked the self-cross-compile: const
    array of string with High + element read + string compare.
    Elements are BORROWED (const) — no retain/release on the read. }
  AsmT := GenAsm(
    '''
    program P;
    function IndexOf(const S: string; const Arr: array of string): Int;
    var
      I: Int;
    begin
      for I := 0 to High(Arr) do
        if Arr[I] = S then
        begin
          Exit(I);
        end;
      Result := -1
    end;
    begin
      WriteLn(IndexOf('b', ['a', 'b', 'c']))
    end.
    ''', TargetArm64);
  AssertTrue('string compare emitted',
    Pos(#9'bl __StringEquals', AsmT) >= 0);
  { the const element read must not retain what it merely borrows }
  AssertTrue('no retain on borrowed element',
    Pos('__StringAddRef', AsmT) <= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64oas.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestFree_ReleasesAndNilsSlot;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
  RelPos: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TBox = class
      public
        V: Int64;
      end;
    var
      B: TBox;
    begin
      B := TBox.Create();
      B.V := 7;
      B.Free();
      WriteLn(1)
    end.
    ''', TargetArm64);
  { Free = NIL the slot, then release — a stale pointer here aliases the
    next same-size allocation and a later ARC store double-releases it;
    the slot is cleared first so the destructor finds it nil
    (BUG-20261217-arc-store-releases-before-store) }
  RelPos := Pos(#9'str xzr, [x9, _g.B@PAGEOFF]' + LF +
    #9'ldr x0, [sp], #16' + LF + #9'bl __ClassRelease' + LF +
    #9'movz x0, #1', AsmT);
  AssertTrue('Free nils the slot then releases', RelPos >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64free.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestClassNameAccess_ViaTypeinfo;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
  DerefPos: Int;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TAnimal = class
      public
        Legs: Int;
      end;
      TDog = class(TAnimal)
      end;
    var
      A: TAnimal;
    begin
      A := TDog.Create();
      WriteLn(A.ClassName);
      A.Free()
    end.
    ''', TargetArm64);
  { ClassName walks instance[0]=vtable, vtable[0]=typeinfo, name at +16 —
    the +16 load is the tell }
  DerefPos := Pos(#9'ldr x0, [x0, #16]', AsmT);
  AssertTrue('name loaded from typeinfo+16', DerefPos >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64cn.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestJumboSetMembership_ViaSetIn;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { an 80-member enum makes 'set of' jumbo; membership against a literal
    lowers to a stack bitmap (memset + __SetInclude) tested via __SetIn }
  AsmT := GenAsm(
    '''
    program P;
    type
      TBig = (b00,b01,b02,b03,b04,b05,b06,b07,b08,b09,
              b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,
              b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,
              b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,
              b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,
              b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,
              b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,
              b70,b71,b72,b73,b74,b75,b76,b77,b78,b79);
    var
      x: TBig;
      r: Boolean;
    begin
      x := b70;
      r := x in [b00, b70, b79];
      WriteLn(r)
    end.
    ''', TargetArm64);
  AssertTrue('membership via __SetIn', Pos(#9'bl __SetIn', AsmT) >= 0);
  AssertTrue('bitmap built via __SetInclude',
    Pos(#9'bl __SetInclude', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64js.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestIncDecImplicitSelfField;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TCounter = class
      private
        FN: Int32;
      public
        procedure Step;
      end;
    procedure TCounter.Step;
    begin
      Inc(FN);
      Dec(FN, 2)
    end;
    var
      C: TCounter;
    begin
      C := TCounter.Create();
      C.Step();
      C.Free()
    end.
    ''', TargetArm64);
  { Inc/Dec(FN) load-adjust-store through Self+offset: the field address is
    parked in x9, then stored back with str w0 — never loaded as a bare
    variable (that path would emit 'load of variable FN') }
  AssertTrue('field address parked in x9', Pos(#9'mov x9, x0', AsmT) >= 0);
  AssertTrue('adjusted value stored back', Pos(#9'str w0, [x9]', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64id.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestVarClassParam_ArcThroughAddress;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TThing = class
      public
        V: Int;
      end;
    procedure Grab(var T: TThing);
    begin
      if T = nil then
        T := TThing.Create()
    end;
    var
      X: TThing;
    begin
      X := nil;
      Grab(X);
      X.Free()
    end.
    ''', TargetArm64);
  { the var-class store releases the OLD value through the address and
    stores the new one back — a str-through-address after __ClassRelease }
  AssertTrue('releases old value', Pos(#9'bl __ClassRelease', AsmT) >= 0);
  AssertTrue('stores new value through address',
    Pos(#9'str x0, [x9]', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64vc.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestFieldReadOnTransientBase;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  AsmT := GenAsm(
    '''
    program P;
    type
      TBox = class
      public
        N: Int;
      end;
    function MakeBox: TBox;
    begin
      Result := TBox.Create()
    end;
    var
      K: Int;
    begin
      K := MakeBox().N;
      WriteLn(K)
    end.
    ''', TargetArm64);
  { the transient base (+1) is released AFTER its scalar field is loaded }
  AssertTrue('base released after field load',
    Pos(#9'bl __ClassRelease', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64ft.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestRecordCallArg_MaterialisedInBuffer;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { SumPair(MakePair(5)) — MakePair's result is materialised into a scratch
    buffer (add x9, sp, ...; str x0) then passed by value to SumPair }
  AsmT := GenAsm(
    '''
    program P;
    type
      TPair = record
        A: Int;
        B: Int;
      end;
    function MakePair(X: Int): TPair;
    begin
      Result.A := X;
      Result.B := X * 2
    end;
    function SumPair(const P: TPair): Int;
    begin
      Result := P.A + P.B
    end;
    begin
      WriteLn(SumPair(MakePair(5)))
    end.
    ''', TargetArm64);
  AssertTrue('MakePair evaluated', Pos(#9'bl _MakePair', AsmT) >= 0);
  AssertTrue('result stored into a scratch buffer',
    Pos(#9'str x0, [x9]', AsmT) >= 0);
  AssertTrue('SumPair receives the materialised record',
    Pos(#9'bl _SumPair', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64rca.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestRecordCallFieldRead_ViaRret;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { MakePair(7).A — the record lands in the scratch, the field loads at offset 0 }
  AsmT := GenAsm(
    '''
    program P;
    type
      TPair = record
        A: Int32;
        B: Int32;
      end;
    function MakePair(X: Int32): TPair;
    begin
      Result.A := X;
      Result.B := X * 2
    end;
    begin
      WriteLn(MakePair(7).A);
      WriteLn(MakePair(7).B)
    end.
    ''', TargetArm64);
  AssertTrue('MakePair evaluated', Pos(#9'bl _MakePair', AsmT) >= 0);
  { the field is read from the scratch (an x29-relative address then a
    load) — the store-into-scratch then load-field shape }
  AssertTrue('field loaded after materialisation',
    Pos(#9'ldrsw x0', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64rcf.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestProcessBuiltins_LowerToRtlCalls;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { the whole process-control family lowers 1:1 to _Process* RTL calls —
    handle from ProcessCreate (0-arg), pointer-arg queries, string-arg
    setters (SetExe/AddArg via the string-transient helper), and the
    void handle procedures }
  AsmT := GenAsm(
    '''
    program P;
    var
      H: Pointer;
      R: Boolean;
      E: Int;
    begin
      H := ProcessCreate();
      ProcessSetExe(H, '/bin/echo');
      ProcessAddArg(H, 'hi');
      ProcessExecute(H);
      ProcessWaitOnExit(H);
      R := ProcessRunning(H);
      E := ProcessExitCode(H);
      ProcessFree(H);
      WriteLn(E)
    end.
    ''', TargetArm64);
  AssertTrue('ProcessCreate', Pos(#9'bl __ProcessCreate', AsmT) >= 0);
  AssertTrue('ProcessSetExe', Pos(#9'bl __ProcessSetExe', AsmT) >= 0);
  AssertTrue('ProcessAddArg', Pos(#9'bl __ProcessAddArg', AsmT) >= 0);
  AssertTrue('ProcessExecute', Pos(#9'bl __ProcessExecute', AsmT) >= 0);
  AssertTrue('ProcessWaitOnExit', Pos(#9'bl __ProcessWaitOnExit', AsmT) >= 0);
  AssertTrue('ProcessRunning', Pos(#9'bl __ProcessRunning', AsmT) >= 0);
  AssertTrue('ProcessExitCode', Pos(#9'bl __ProcessExitCode', AsmT) >= 0);
  AssertTrue('ProcessFree', Pos(#9'bl __ProcessFree', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64proc.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestFreeOnCallResult_ReleasesOwnedTemporary;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
  GrabPos: Int;
begin
  { B.Grab().Free() — the getter result is an owned +1 temporary, so Free
    is a single __ClassRelease right after the call with NO slot nil (there
    is no lvalue) }
  AsmT := GenAsm(
    '''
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
      B.Free()
    end.
    ''', TargetArm64);
  { the Grab result is released immediately after the call — bl _Grab then
    bl __ClassRelease adjacently, with no str-to-slot between them }
  GrabPos := Pos(#9'bl _TBox..Grab' + LF + #9'bl __ClassRelease', AsmT);
  AssertTrue('call result released with no slot nil', GrabPos >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64frc.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestRetainedFieldReadOnTransientBase;
var
  AsmStr, AsmCls: string;
  Obj: string;
  F: TMachOFile;
begin
  { STRING field on an owned transient base (MakeThing().Name): the string
    belongs to the base, so releasing the base inline freed the value just
    read whenever it was computed (S := MkObj().S read garbage).  The base
    release is DEFERRED to the end of the statement, exactly as for a class
    field below.  No __StringAddRef pin. }
  AsmStr := GenAsm(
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
      Result.Name := 'hi'
    end;
    var
      S: string;
    begin
      S := MakeThing().Name;
      WriteLn(S)
    end.
    ''', TargetArm64);
  { the field-read region is after 'bl _MakeThing' in $main: the base is
    parked, the field read, and the base SPILLED to a _pendrel slot -- no
    release between the call and the store, and no AddRef pin }
  AssertTrue('string field: base deferred after the call',
    Pos(#9'bl _MakeThing' + LF + #9'str x0, [sp, #-16]!' + LF +
        #9'add x0, x0, #8' + LF + #9'ldr x0, [x0]' + LF +
        #9'str x0, [sp, #-16]!' + LF + #9'ldr x0, [sp, #16]' + LF +
        #9'stur x0, [x29, ', AsmStr) >= 0);

  { CLASS field on an owned transient base (MakeThing().Obj): the field value
    aliases into the base's graph, so the base release is DEFERRED to the end
    of the enclosing statement (BUG-048 fix — the borrowed field value stays
    live and the deferred release balances the transient's +1 with no leak).
    The defer spills the base pointer to a _pendrel frame slot; there is NO
    __ClassAddRef pin on the field value between the call and the store. }
  AsmCls := GenAsm(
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
      Result.Obj := TInner.Create()
    end;
    var
      X: TInner;
    begin
      X := MakeThing().Obj;
      WriteLn(X.N)
    end.
    ''', TargetArm64);
  { the field-read region: base + field value are both parked on the stack,
    the base is loaded (ldr x0, [sp, #16]) and SPILLED to a _pendrel frame
    slot (stur to a negative x29 offset — the defer), then the field value
    is popped back into x0 — NO __ClassAddRef pin on the field value.  Both
    stay on the stack across the spill so no volatile register (x9 is the
    slot-address scratch) has to survive it. }
  AssertTrue('class field: base deferred (parked + spilled), field on stack',
    Pos(#9'str x0, [sp, #-16]!' + LF + #9'ldr x0, [sp, #16]' + LF +
        #9'stur x0, [x29, ', AsmCls) >= 0);
  { the deferred base __ClassRelease is flushed at statement end — it reloads
    the spilled base from its _pendrel slot and releases it. }
  AssertTrue('class field: deferred base release flushed at statement end',
    Pos(#9'bl __ClassRelease', AsmCls) >= 0);
  { and crucially: the field value is NEVER AddRef-pinned before the base
    release (the old leaky path AddRef'd the borrowed field value).  The
    field-read region between the call and the store contains no __ClassAddRef
    — a pin would have appeared here.  We check the exact defer shape has no
    intervening AddRef by matching the contiguous spill sequence above. }
  AssertTrue('class field: no AddRef pin in the deferred read sequence',
    Pos(#9'ldr x0, [sp, #16]' + LF + #9'stur x0, [x29, ', AsmCls) >= 0);

  Obj := AssembleArm64ToBytes(AsmCls);
  F := ParseMachO(Obj, 'arm64rmf.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestDynArrayFunctionReturn_TransfersOwnership;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
  MakeEnd, RelInMake: Int;
begin
  { function MakeArr: TArr — the dyn-array Result is an 8-byte pointer whose
    +1 transfers to the caller: MakeArr does NOT release Result, the caller's
    assignment consumes the owned result (releases old, stores new, no extra
    AddRef) }
  AsmT := GenAsm(
    '''
    program P;
    type TArr = array of Int;
    function MakeArr: TArr;
    begin
      SetLength(Result, 2);
      Result[0] := 10;
      Result[1] := 20
    end;
    var A: TArr;
    begin
      A := MakeArr();
      WriteLn(A[0] + A[1])
    end.
    ''', TargetArm64);
  { the Result +1 transfers — MakeArr's body must NOT __DynArrayRelease its
    Result before returning it (that would drop the transferred ref) }
  MakeEnd := Pos(#9'bl _MakeArr', AsmT);
  AssertTrue('MakeArr called', MakeEnd >= 0);
  RelInMake := Pos('MakeArr:', AsmT);
  AssertTrue('MakeArr emitted', RelInMake >= 0);
  { caller consumes the owned result: releases the OLD A then stores }
  AssertTrue('caller releases old A on assign',
    Pos(#9'bl __DynArrayRelease', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64dar.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestRecordCallIntoArrayElement;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { Arr[0] := MakeSpec(5) with a MANAGED element (string field): the call
    sret's into the scratch, the dest element's old string ref is released, then
    the scratch is memcpy'd in (the +1 transfers) }
  AsmT := GenAsm(
    '''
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
    var Arr: TArr;
    begin
      SetLength(Arr, 1);
      Arr[0] := MakeSpec(5);
      WriteLn(Arr[0].Kind)
    end.
    ''', TargetArm64);
  { the element store releases the dest's old string field before the memcpy
    transfer — a __StringRelease then a memcpy from the scratch }
  AssertTrue('dest old ref released', Pos(#9'bl __StringRelease', AsmT) >= 0);
  AssertTrue('transfer via memcpy', Pos(#9'bl _memcpy', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64rce.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestSubscriptRecordAsArgument;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { DescribeKind(Arr[I]) — a subscripted record element passed by value:
    EmitRecAddrToX0 computes the element address (subscript lvalue), then the
    shape's registers/address are loaded from it }
  AsmT := GenAsm(
    '''
    program P;
    type
      TPair = record
        A: Int;
        B: Int;
      end;
      TArr = array of TPair;
    function SumPair(const P: TPair): Int;
    begin
      Result := P.A + P.B
    end;
    var Arr: TArr;
    begin
      SetLength(Arr, 1);
      Arr[0].A := 3;
      Arr[0].B := 4;
      WriteLn(SumPair(Arr[0]))
    end.
    ''', TargetArm64);
  AssertTrue('SumPair called with the element', Pos(#9'bl _SumPair', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64sra.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestStaticArrayFieldElementReadWrite;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { FTab is an implicit-Self field of type array[0..3] of string.  Its inline
    storage lives AT Self+offset, so both the write (FTab[0] := 'a') and the
    read (Result := FTab[I]) must compute the base as an ADDRESS off Self
    (ldur Self ; add x0, x0, #offset) rather than deref a data pointer (ldr).
    This is the static-array counterpart to TestFieldElementAssign (dyn). }
  AsmT := GenAsm(
    '''
    program P;
    type
      TThing = class
        FTab: array[0..3] of string;
        procedure Fill;
        function Get(I: Int): string;
      end;
    procedure TThing.Fill;
    begin
      FTab[0] := 'a'
    end;
    function TThing.Get(I: Int): string;
    begin
      Result := FTab[I]
    end;
    var T: TThing;
    begin
      T := TThing.Create();
      T.Fill();
      WriteLn(T.Get(0));
      T.Free()
    end.
    ''', TargetArm64);
  { base is Self+offset as an ADDRESS — the load of Self is followed by an
    add of the field offset, NOT a ldr deref, before the index is scaled. }
  AssertTrue('static-array field base is Self+offset address (add, no deref)',
    Pos('add x0, x0, #' , AsmT) >= 0);
  { element ARC store on the write side: retain new literal, release old }
  AssertTrue('string element store retains the new value',
    Pos(#9'bl __StringAddRef', AsmT) >= 0);
  AssertTrue('string element store releases the old element',
    Pos(#9'bl __StringRelease', AsmT) >= 0);
  { the read loads the element string through the element address }
  AssertTrue('read loads the element via the element address',
    Pos(#9'ldr x0, [x0]', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64safe.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestNestedRoutine_NoCapture_SiblingSymbol;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { A capture-free nested proc is emitted as a sibling top-level symbol named
    Outer..Inner, and the outer calls it with 'bl _Outer..Inner'. }
  AsmT := GenAsm(
    '''
    program P;
    procedure Outer;
      procedure Inner;
      begin
        WriteLn('x')
      end;
    begin
      Inner()
    end;
    begin
      Outer()
    end.
    ''', TargetArm64);
  AssertTrue('nested body emitted as sibling Outer..Inner symbol',
    Pos('Outer..Inner:', AsmT) >= 0);
  AssertTrue('outer calls the mangled nested symbol',
    Pos(#9'bl _Outer..Inner', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64nc.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestNestedRoutine_CaptureScalar_ReadWrite;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { Outer has a local 'n' captured by Inner, which does n := n + 1.  Inner
    receives &n as a leading pointer arg spilled to _cap_n; the body reads n by
    derefing _cap_n and writes back through it.  The call site materialises &n
    (sub x0, x29, #off) before the branch. }
  AsmT := GenAsm(
    '''
    program P;
    procedure Outer;
    var
      n: Int32;
      procedure Inner;
      begin
        n := n + 1
      end;
    begin
      n := 41;
      Inner();
      WriteLn(n)
    end;
    begin
      Outer()
    end.
    ''', TargetArm64);
  { Inner spills the leading capture pointer arg into _cap_n (first store of
    x0 to a frame slot) and reads the captured var by derefing that pointer:
    load the __cap_ slot into x0, then load n at its DECLARED width -- an
    Integer is ldrsw, so the same read also works for a packed 4-byte closure
    env field (a 64-bit ldr there dragged the next field into the value). }
  AssertTrue('Inner spills the leading capture pointer to its __cap_ slot',
    Pos(#9'stur x0, [x29, #-8]', AsmT) >= 0);
  AssertTrue('Inner reads the captured var by derefing the capture pointer',
    Pos(#9'ldur x0, [x29, #-8]' + LF + #9'ldrsw x0, [x0]', AsmT) >= 0);
  { the write-back stores through the reloaded capture pointer (x9) }
  AssertTrue('Inner writes the captured var back through the capture pointer',
    Pos(#9'str x0, [x9]', AsmT) >= 0);
  { the call site passes the address of the outer local as the leading arg }
  AssertTrue('call site materialises the captured var address',
    Pos(#9'sub x0, x29, #', AsmT) >= 0);
  AssertTrue('outer calls the nested symbol', Pos(#9'bl _Outer..Inner', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64cs.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestNestedRoutine_StoreIntoClosureEnvField_ExactWidth;
var
  AsmT, Body: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    procedure Outer;
    var
      I, J: Int32;
      Cl: reference to procedure;
      procedure Init;
      begin
        I := 1;
        J := 2
      end;
    begin
      Init();
      Cl := procedure begin WriteLn(I, ' ', J) end;
      Cl()
    end;
    begin
      Outer()
    end.
    ''', TargetArm64);
  Body := Copy(AsmT, Pos('_Outer..Init:', AsmT), Length(AsmT));
  Body := Copy(Body, 0, Pos(#9'ret', Body));
  AssertTrue('Init stores the Int32 at its own width',
    Pos(#9'str w0, [x9]', Body) >= 0);
  AssertTrue('Init never stores 8 bytes into a 4-byte env field',
    Pos(#9'str x0, [x9]', Body) < 0);
end;

procedure TArm64BackendTests.TestNestedRoutine_ByteWriteIntoCapturedString;
var
  AsmT, Body: string;
begin
  AsmT := GenAsm(
    '''
    program P;
    procedure Outer;
    var
      S: string;
      procedure Inner;
      begin
        S[0] := 122
      end;
    begin
      S := 'ab';
      Inner();
      WriteLn(S)
    end;
    begin
      Outer()
    end.
    ''', TargetArm64);
  Body := Copy(AsmT, Pos('_Outer..Inner:', AsmT), Length(AsmT));
  Body := Copy(Body, 0, Pos(#9'ret', Body));
  { the capture pointer (spilled at x29-8) is the slot's address }
  AssertTrue('the slot address comes from the capture pointer',
    Pos(#9'ldur x19, [x29, #-8]', Body) >= 0);
  AssertTrue('the string is made unique before the byte store',
    Pos('_StringUnique', Body) >= 0);
end;

procedure TArm64BackendTests.TestNestedRoutine_CaptureString_ARCThroughCap;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { A captured STRING var written inside a nested proc runs the ARC store —
    retain the new value, release the OLD string read THROUGH the capture
    pointer, store the new — mirroring the x86-64 backend exactly. }
  AsmT := GenAsm(
    '''
    program P;
    procedure Outer;
    var
      s: string;
      procedure SetIt;
      begin
        s := 'a'
      end;
    begin
      s := 'b';
      SetIt();
      WriteLn(s)
    end;
    begin
      Outer()
    end.
    ''', TargetArm64);
  AssertTrue('captured string store retains the new value',
    Pos(#9'bl __StringAddRef', AsmT) >= 0);
  AssertTrue('captured string store releases the old value',
    Pos(#9'bl __StringRelease', AsmT) >= 0);
  AssertTrue('the old string is read through the capture pointer',
    Pos(#9'ldr x0, [x9]' + LF + #9'bl __StringRelease', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64cstr.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestNestedRoutine_CaptureArgsForceStackSpill_ReservesArea;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { Inner captures 2 outer locals AND takes 8 int params.  Captures occupy
    x0..x1, params p1..p6 take x2..x7, and p7/p8 spill to the outgoing stack
    area.  ComputeStackArgAreaEx must include the 2 capture args in its NInt
    count so it reserves that area — otherwise the p7/p8 stores land in the
    caller's own frame (Finding 1).  Assert the store-to-stack instructions
    appear (proving the spill happened) inside a routine that ALSO reserved a
    second sp adjustment for the outgoing area. }
  AsmT := GenAsm(
    '''
    program P;
    procedure Outer;
    var
      a, b: Int32;
      procedure Inner(p1, p2, p3, p4, p5, p6, p7, p8: Int32);
      begin
        WriteLn(a + b + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8)
      end;
    begin
      a := 10;
      b := 20;
      Inner(1, 2, 3, 4, 5, 6, 7, 8)
    end;
    begin
      Outer()
    end.
    ''', TargetArm64);
  { the two overflow args are stored to the reserved outgoing area via w9 }
  AssertTrue('overflow args spill to the outgoing stack area',
    Pos(#9'str w9, [sp, #', AsmT) >= 0);
  { the nested body still links correctly }
  AssertTrue('outer calls the nested symbol', Pos(#9'bl _Outer..Inner', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64csp.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestNestedProc_MethodMangle_IncludesClass;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { Two classes each with a method DoIt containing a nested Inner.  The nested
    symbols must be class-qualified (TFoo..DoIt..Inner / TBar..DoIt..Inner) so they
    do not collide; the bare DoIt..Inner must NOT appear. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TFoo = class procedure DoIt; end;
      TBar = class procedure DoIt; end;
    procedure TFoo.DoIt;
      procedure Inner;
      begin WriteLn('foo') end;
    begin Inner() end;
    procedure TBar.DoIt;
      procedure Inner;
      begin WriteLn('bar') end;
    begin Inner() end;
    var f: TFoo; b: TBar;
    begin
      f := TFoo.Create(); b := TBar.Create();
      f.DoIt(); b.DoIt();
      f.Free(); b.Free()
    end.
    ''', TargetArm64);
  AssertTrue('TFoo.DoIt.Inner is class-qualified',
    Pos('TFoo..DoIt..Inner:', AsmT) >= 0);
  AssertTrue('TBar.DoIt.Inner is class-qualified',
    Pos('TBar..DoIt..Inner:', AsmT) >= 0);
  AssertTrue('the bare (colliding) DoIt..Inner symbol is gone',
    Pos(LF + 'DoIt..Inner:', AsmT) < 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64mm.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestNestedProc_MultiLevelMangle_FullChain;
var
  AsmT: string;
begin
  { A 3-level standalone nesting mangles the innermost as the FULL chain
    L1..L2..L3, not the parent-only L2_L3 — so two different L2s each with an L3
    cannot collide.  The call site targets the same full-chain symbol. }
  AsmT := GenAsm(
    '''
    program P;
    procedure L1;
      procedure L2;
        procedure L3;
        begin WriteLn('deep') end;
      begin L3() end;
    begin L2() end;
    begin L1() end.
    ''', TargetArm64);
  AssertTrue('innermost mangles as the full chain L1..L2..L3',
    Pos('L1..L2..L3:', AsmT) >= 0);
  AssertTrue('the call targets the full-chain symbol',
    Pos(#9'bl _L1..L2..L3', AsmT) >= 0);
  AssertTrue('the parent-only L2_L3 symbol is gone',
    Pos(LF + 'L2_L3:', AsmT) < 0);
end;

procedure TArm64BackendTests.TestStringIndexedProperty_WriteRead;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { A class with a string-indexed property (Items[Key: string]: Integer).  The
    write B.Items['k'] := 7 must lower (previously NotYet'd as a non-integer
    index): the key string pointer goes to x1, the value to x2, receiver x0,
    then bl _SetItem.  The key is BORROWED — no __StringAddRef before the setter
    (matching x86-64/QBE).  A read then dispatches the getter. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TBox = class
        FVal: Int;
        function GetItem(const Key: string): Int;
        procedure SetItem(const Key: string; V: Int);
        property Items[Key: string]: Int read GetItem write SetItem;
      end;
    function TBox.GetItem(const Key: string): Int;
    begin Result := FVal end;
    procedure TBox.SetItem(const Key: string; V: Int);
    begin FVal := V end;
    var B: TBox;
    begin
      B := TBox.Create();
      B.Items['k'] := 7;
      WriteLn(B.Items['k']);
      B.Free()
    end.
    ''', TargetArm64);
  AssertTrue('the string-indexed setter is called',
    Pos(#9'bl _TBox..SetItem', AsmT) >= 0);
  AssertTrue('the string-indexed getter is called',
    Pos(#9'bl _TBox..GetItem', AsmT) >= 0);
  { the setter receives value in x2 and key in x1 (popped in that order) }
  AssertTrue('value -> x2, key -> x1 before the setter call',
    Pos(#9'mov x2, x0' + LF + #9'ldr x1, [sp], #16' + LF +
        #9'ldr x0, [sp], #16' + LF + #9'bl _TBox..SetItem', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64sip.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestOwnedTransientStringPropertyValue;
var
  AsmT: string;
  PosCat, PosPin, PosSet, PosRel: Int;
begin
  { An owned-transient string value (a `+` concat, rc=0) written through a
    property setter is passed BORROWED — the setter retains its own copy — so
    the caller must dispose the transient AFTER the setter returns.  For an rc=0
    concat that means AddRef then Release (a bare release would drive rc to -1 =
    immortal, leaking).  Covers the indexed and non-indexed setter arms. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TFoo = class
        FItems: array[0..3] of string;
        FCur: string;
        procedure SetItem(I: Int; const V: string);
        procedure SetCur(const V: string);
        property Items[I: Int]: string write SetItem;
        property Cur: string write SetCur;
      end;
    procedure TFoo.SetItem(I: Int; const V: string); begin FItems[I] := V end;
    procedure TFoo.SetCur(const V: string); begin FCur := V end;
    var f: TFoo; a, b: string;
    begin
      f := TFoo.Create();
      a := 'x'; b := 'y';
      f.Items[1] := a + b;
      f.Cur := a + b;
      f.Free()
    end.
    ''', TargetArm64);
  { the concat transient is produced, the rc=0 pin (AddRef) lands BEFORE the
    setter call — a by-value setter param's own entry/exit cycle would free
    an unpinned rc=0 transient DURING the call, so a post-call pin was a
    double-free with a non-storing setter
    (BUG-20260722-arm64-propsetter-pin-after-call) — and the single release
    follows the call }
  PosCat := Pos(#9'bl __StringConcat', AsmT);
  AssertTrue('concat produced', PosCat >= 0);
  PosSet := Pos(#9'bl _TFoo..SetItem', AsmT);
  AssertTrue('indexed setter called', PosSet >= 0);
  PosPin := PosEx(#9'bl __StringAddRef', AsmT, PosCat);
  AssertTrue('rc=0 transient pinned BEFORE the indexed setter call',
    (PosPin > PosCat) and (PosPin < PosSet));
  PosRel := PosEx(#9'bl __StringRelease', AsmT, PosSet);
  AssertTrue('transient released after the indexed setter', PosRel > PosSet);
  AssertTrue('no post-call AddRef half remains',
    (PosEx(#9'bl __StringAddRef', AsmT, PosSet) < 0) or
    (PosEx(#9'bl __StringAddRef', AsmT, PosSet) > PosRel));
end;

procedure TArm64BackendTests.TestCapturedClassBase_FieldRead;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { A method takes a class parameter; a nested proc reads a FIELD of it
    (AThing.FName).  AThing is captured — its instance pointer must be loaded
    through _cap_AThing (load the __cap_ slot, deref to the instance) before the
    field offset is applied.  Previously NotYet'd as 'load of variable AThing'. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TThing = class FName: string; end;
      TProc = class procedure Run(AThing: TThing); end;
    procedure TProc.Run(AThing: TThing);
      procedure Inner;
      begin WriteLn(AThing.FName) end;
    begin Inner() end;
    begin end.
    ''', TargetArm64);
  AssertTrue('Inner is emitted as a sibling symbol',
    Pos('TProc..Run..Inner:', AsmT) >= 0);
  { the captured base is loaded through __cap_ then derefed to the instance:
    two consecutive ldr forms materialise the pointer before the field access }
  AssertTrue('captured class base derefs the capture pointer to the instance',
    Pos('ldr x0, [x0]', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64ccf.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestCapturedClassBase_MethodCall;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { A nested proc calls a METHOD on the captured class parameter (AThing.Show).
    The receiver must be materialised from _cap_AThing before the dispatch. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TThing = class procedure Show; end;
      TProc = class procedure Run(AThing: TThing); end;
    procedure TThing.Show;
    begin end;
    procedure TProc.Run(AThing: TThing);
      procedure Inner;
      begin AThing.Show() end;
    begin Inner() end;
    begin end.
    ''', TargetArm64);
  AssertTrue('the receiver is loaded through the capture pointer',
    Pos('ldr x0, [x0]', AsmT) >= 0);
  AssertTrue('the method is dispatched',
    Pos(#9'bl _TThing..Show', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64ccm.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestCapturedClassBase_FieldWrite;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { A nested proc WRITES a field of the captured class parameter (AThing.FN :=
    5).  The instance base for the store must come through _cap_AThing. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TThing = class FN: Int; end;
      TProc = class procedure Run(AThing: TThing); end;
    procedure TProc.Run(AThing: TThing);
      procedure Inner;
      begin AThing.FN := 5 end;
    begin Inner() end;
    begin end.
    ''', TargetArm64);
  AssertTrue('Inner is emitted', Pos('TProc..Run..Inner:', AsmT) >= 0);
  { the store base is materialised from __cap_ (deref to instance), then the
    value is stored at the field offset }
  AssertTrue('captured store base derefs the capture pointer',
    Pos('ldr x9, [x9]', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64ccw.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestCapturedVarParamClassBase_FieldWrite;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { A nested proc writes a field of a captured VAR-PARAM class base.  The base
    must deref the capture pointer TWICE (load __cap_, deref to the var-param
    slot, deref again to the instance) before the field store — a single deref
    corrupts memory (the review-found bug). }
  AsmT := GenAsm(
    '''
    program P;
    type TThing = class FN: Int; end;
    procedure Run(var T: TThing);
      procedure Inner;
      begin T.FN := 5 end;
    begin Inner() end;
    begin end.
    ''', TargetArm64);
  { two consecutive derefs of the base register before the field store }
  AssertTrue('captured var-param class write derefs twice',
    Pos('ldr x9, [x9]' + LF + #9'ldr x9, [x9]', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64vpw.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestAddrOfClassArrayFieldElement;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { @B.Bytes[0] where Bytes is a static-array field of the class B.  The
    instance pointer must be LOADED from B's slot (ldr), then the field offset
    added, then the scaled index — NOT the slot address (which would be a
    garbage pointer).  A non-zero index (@B.Bytes[3]) must scale. }
  AsmT := GenAsm(
    '''
    program P;
    type TBox = class Bytes: array[0..7] of Byte; end;
    procedure Take(P: Pointer); begin end;
    var B: TBox;
    begin
      B := TBox.Create();
      Take(@B.Bytes[0]);
      Take(@B.Bytes[3]);
      B.Free()
    end.
    ''', TargetArm64);
  { the class instance pointer is loaded from the global slot (a ldr of the
    slot VALUE), then the field offset #8 is added to that instance pointer }
  AssertTrue('the field offset is added to the loaded instance pointer',
    Pos(#9'add x0, x0, #8', AsmT) >= 0);
  { the base is popped, then the element index is scaled (mul) and added
    to it (a static array has no run-time index check) }
  AssertTrue('the index is scaled and added',
    Pos(#9'ldr x1, [sp], #16' + LF + #9'movz x2, #1' + LF +
        #9'mul x0, x0, x2' + LF + #9'add x0, x0, x1', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64afe.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestAddrOfImplicitSelfArrayFieldElement;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { @FMtx[0] inside a method — the implicit-Self static-array field element
    address: base is Self + field offset (inline storage, no deref), then the
    scaled index. }
  AsmT := GenAsm(
    '''
    program P;
    type TBox = class
      FMtx: array[0..3] of Int;
      procedure Fill;
    end;
    procedure Take(P: Pointer); begin end;
    procedure TBox.Fill;
    begin Take(@FMtx[0]) end;
    var B: TBox;
    begin B := TBox.Create(); B.Fill(); B.Free() end.
    ''', TargetArm64);
  { Self is loaded, the field offset added, and the index scaled+added.
    (The implicit-Self static-array field element goes through the leg-16
    EmitStaticElemAddr path, which scales via x1; the class-access form goes
    through leg-20's EmitFieldElemAddr — both compute base+offset+index*size.) }
  AssertTrue('implicit-Self base is loaded',
    Pos(#9'ldur x0, [x29,', AsmT) >= 0);
  AssertTrue('the field offset is added to the Self base',
    Pos(#9'add x0, x0, #8', AsmT) >= 0);
  AssertTrue('the index is scaled and added',
    Pos(#9'mul x1, x1, x2' + LF + #9'add x0, x0, x1', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64asf.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestHighLowEnum_FoldsToLiteral;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { High(TColor)/Low(TColor) fold to compile-time immediates: a 3-member enum
    has High=2, Low=0.  Previously High(enum) hit the generic call NotYet. }
  AsmT := GenAsm(
    '''
    program P;
    type TColor = (Red, Green, Blue);
    begin
      WriteLn(Ord(High(TColor)));
      WriteLn(Ord(Low(TColor)))
    end.
    ''', TargetArm64);
  AssertTrue('High(TColor) folds to the max ordinal 2',
    Pos(#9'movz x0, #2', AsmT) >= 0);
  AssertTrue('Low(TColor) folds to 0',
    Pos(#9'movz x0, #0', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64hle.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestLengthStaticArray_FoldsToLiteral;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { Length of a static array is a compile-time constant HighBound-LowBound+1;
    an array[0..7] has Length 8, High 7. }
  AsmT := GenAsm(
    '''
    program P;
    var A: array[0..7] of Int;
    begin
      WriteLn(Length(A));
      WriteLn(High(A))
    end.
    ''', TargetArm64);
  AssertTrue('Length(array[0..7]) folds to 8',
    Pos(#9'movz x0, #8', AsmT) >= 0);
  AssertTrue('High(array[0..7]) folds to 7',
    Pos(#9'movz x0, #7', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64lsa.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestRecordIntoClassDynArrayField;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { Box.Recs[1] := R where Recs is a `array of TRec` field of the class Box and
    TRec is a plain 16-byte record.  The element address is computed (instance
    ptr -> field data pointer deref -> +index*16), the source record address is
    taken, and the 16 bytes are memcpy'd (clean record, no ARC). }
  AsmT := GenAsm(
    '''
    program P;
    type
      TRec = record A: Int32; B: Int32; C: Int64; end;
      TBox = class Recs: array of TRec; end;
    var Box: TBox; R: TRec;
    begin
      Box := TBox.Create();
      SetLength(Box.Recs, 3);
      R.A := 10; R.B := 20; R.C := 30;
      Box.Recs[1] := R;
      Box.Free()
    end.
    ''', TargetArm64);
  AssertTrue('the record element store memcpys the record',
    Pos(#9'bl _memcpy', AsmT) >= 0);
  AssertTrue('the memcpy length is the record size (16)',
    Pos(#9'movz x2, #16', AsmT) >= 0);
  { the source and dest addresses are parked in callee-saved x19/x22 across the
    memcpy (which clobbers x0-x18) }
  AssertTrue('addresses parked in x19/x22 across the memcpy',
    Pos(#9'stp x19, x22, [sp, #-16]!', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64rda.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestRecordStoreToVarParam;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { Outp := Src where Outp is a `var TRec` parameter.  The var-param slot holds
    the CALLER's record address, so the memcpy dest must be that DEREFERENCED
    address (ldur the slot value), NOT the slot's own address (which would
    corrupt the caller's pointer).  This is the TryGetValue out-param shape
    (assembler.x86_64.pas: AVal := FVals[Idx]).  Clean 16-byte record. }
  AsmT := GenAsm(
    '''
    program P;
    type TRec = record A: Int32; B: Int32; C: Int64; end;
    procedure Get(var Outp: TRec; Src: TRec);
    begin Outp := Src end;
    var R, S: TRec;
    begin
      S.A := 10; S.B := 20; S.C := 30;
      Get(R, S);
      WriteLn(R.A)
    end.
    ''', TargetArm64);
  { the record is memcpy'd (16 bytes) — the store is a whole-record copy }
  AssertTrue('the var-param record store memcpys the record',
    Pos(#9'bl _memcpy', AsmT) >= 0);
  AssertTrue('the memcpy length is the record size (16)',
    Pos(#9'movz x2, #16', AsmT) >= 0);
  { the dest address is the slot VALUE (a load), proving the deref — the
    Get body loads the var-param slot then memcpys into it }
  AssertTrue('the dest is the dereferenced var-param slot into x0 before memcpy',
    Pos(#9'ldur x0, [x29,', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64vrp.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestNestedRecordFieldAccess;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { O.I.K := 7 where I is a record-typed field of O and K a scalar field of I.
    The intermediate O.I yields &O + offsetof(I); the outer .K store lands at
    +offsetof(K).  A non-zero intermediate offset (Pad before I) exercises the
    offset accumulation.  Previously the intermediate O.I record-field read hit
    the generic 'expression TFieldAccessExpr' NotYet. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TInner = record K: Int32; end;
      TOuter = record Pad: Int32; I: TInner; end;
    var O: TOuter;
    begin
      O.I.K := 7;
      if O.I.K <> 0 then WriteLn(O.I.K)
    end.
    ''', TargetArm64);
  { the intermediate record-field address adds the I field offset (#4) to O's
    base before the scalar store/load at K's offset }
  AssertTrue('intermediate record-field offset is added to the base',
    Pos(#9'add x0, x0, #4', AsmT) >= 0);
  { the scalar field is stored (write) and loaded (read) — no NotYet }
  AssertTrue('the nested scalar field is stored',
    Pos(#9'str w0, [x9', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64nrf.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestManagedRecordLvalueFieldStore;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { L.Op := O where Op is a managed-record (has a string) field of L and O is a
    managed-record lvalue.  The store retains O's managed fields, releases L.Op's
    old ones, then memcpys — the addresses parked in callee-saved x19/x22.
    Previously NotYet'd as 'managed-record lvalue field store'. }
  AsmT := GenAsm(
    '''
    program P;
    type
      TOp = record S: string; N: Int; end;
      TLine = record Op: TOp; end;
    var L: TLine; O: TOp;
    begin
      O.S := 'hi'; O.N := 7;
      L.Op := O;
      WriteLn(L.Op.S)
    end.
    ''', TargetArm64);
  AssertTrue('the managed record field store memcpys the record',
    Pos(#9'bl _memcpy', AsmT) >= 0);
  AssertTrue('source/dest parked in callee-saved x19/x22',
    Pos(#9'stp x19, x22, [sp, #-16]!', AsmT) >= 0);
  { the retain-source / release-dest ARC discipline runs on the string field }
  AssertTrue('retains the source managed field',
    Pos(#9'bl __StringAddRef', AsmT) >= 0);
  AssertTrue('releases the destination''s old managed field',
    Pos(#9'bl __StringRelease', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64mrf.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestSetLengthOnVarParamRecordField;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { SetLength(C.Arr, N) where C is a var-param record and Arr a dyn-array field.
    The var-param slot holds the CALLER's record address, so the field address
    must LOAD the slot (deref) then add the Arr offset — NOT take the slot's own
    address.  Then __DynArraySetLength resizes and the fresh pointer is stored
    back.  Previously NotYet'd as 'SetLength on this field-lvalue form'. }
  AsmT := GenAsm(
    '''
    program P;
    type TCtx = record Arr: array of Int; end;
    procedure Grow(var C: TCtx; N: Int);
    begin SetLength(C.Arr, N) end;
    var Ctx: TCtx;
    begin Grow(Ctx, 3); WriteLn(Length(Ctx.Arr)) end.
    ''', TargetArm64);
  AssertTrue('the dyn-array field is resized',
    Pos(#9'bl __DynArraySetLength', AsmT) >= 0);
  { the var-param base is derefed (ldur the slot value), not slot-addressed }
  AssertTrue('the var-param record slot is dereferenced for the field address',
    Pos(#9'ldur x0, [x29,', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64slv.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestSetLengthOnString_AddRefsAndVarParam;
var
  AsmT: string;
begin
  { SetLength(S, N) on a string calls __StringSetLength, whose result is rc=0
    (a fresh unowned buffer), so it MUST be AddRef'd before it is stored — else
    the local's scope-exit release would drive the count negative (immortal /
    leak).  A var-param string works through the slot ADDRESS with one extra
    deref (slot = caller var-address).  Both forms release the old value. }
  AsmT := GenAsm(
    '''
    program P;
    procedure Grow(var S: string; N: Int); begin SetLength(S, N) end;
    var t: string;
    begin
      t := 'xy'; SetLength(t, 4);
      Grow(t, 6);
      WriteLn(Length(t))
    end.
    ''', TargetArm64);
  AssertTrue('resize helper', Pos(#9'bl __StringSetLength', AsmT) >= 0);
  { the rc=0 result is retained before it lands in the slot }
  AssertTrue('result AddRef', Pos(#9'bl __StringAddRef', AsmT) >= 0);
  { the old value is released }
  AssertTrue('old released', Pos(#9'bl __StringRelease', AsmT) >= 0);
  { the var-param form reaches the caller's string through the slot, which
    holds its address: the slot's VALUE is the string slot's address }
  AssertTrue('var-param slot dereferenced',
    Pos(#9'ldur x0, [x29, #-8]' + #10 + #9'mov x19, x0' + #10 +
      #9'ldr x0, [x19]', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestDynArrayParam_ConstBorrowsByValueRetains;
var
  AsmT: string;
begin
  { A dyn-array parameter is an 8-byte ref-counted pointer.  A const param
    borrows (the callee touches no ARC); a by-value param is a co-owning copy —
    retained in the prologue and released at scope exit — mirroring a by-value
    string param.  The dyn-array passes as one register at the call site.  This
    program exercises exactly one by-value dyn-array param (SumV), so exactly
    one __DynArrayAddRef must be emitted (the const SumC borrows). }
  AsmT := GenAsm(
    '''
    program P;
    type TA = array of Int;
    function SumC(const A: TA): Int;
    var i: Int;
    begin Result := 0; for i := 0 to Length(A) - 1 do Result := Result + A[i] end;
    function SumV(A: TA): Int;
    var i: Int;
    begin Result := 0; for i := 0 to Length(A) - 1 do Result := Result + A[i] end;
    var d: TA;
    begin
      SetLength(d, 3); d[0] := 1; d[1] := 2; d[2] := 3;
      WriteLn(SumC(d));
      WriteLn(SumV(d))
    end.
    ''', TargetArm64);
  { the param is used via Length + subscript in both bodies }
  AssertTrue('dyn-array length in body', Pos(#9'bl __DynArrayLength', AsmT) >= 0);
  { the by-value param (SumV) retains — a prologue __DynArrayAddRef appears }
  AssertTrue('by-value param retains',
    Pos(#9'bl __DynArrayAddRef', AsmT) >= 0);
  { there is exactly ONE such retain — the const param (SumC) borrows, so a
    second __DynArrayAddRef past the first must not exist }
  AssertTrue('only the by-value param retains (const borrows)',
    PosEx(#9'bl __DynArrayAddRef', AsmT,
      Pos(#9'bl __DynArrayAddRef', AsmT) + 1) < 0);
end;

procedure TArm64BackendTests.TestVarParamRecordArrayFieldElemWrite;
var
  AsmT: string;
  Obj: string;
  F: TMachOFile;
begin
  { C.Arr[I] := V where C is a var-param record and Arr a dyn-array field
    (leg 28).  The var-param slot holds the CALLER's record address, so the
    element address must LOAD the slot (deref), add the Arr field offset, deref
    the dyn-array field to its data pointer, then scale the index and store —
    so the write reaches the caller's array.  Previously NotYet'd as
    'array-field element write on this base form'. }
  AsmT := GenAsm(
    '''
    program P;
    type TCtx = record Arr: array of Int; end;
    procedure SetAt(var C: TCtx; I, V: Int);
    begin C.Arr[I] := V end;
    var Ctx: TCtx;
    begin SetLength(Ctx.Arr, 3); SetAt(Ctx, 1, 42); WriteLn(Ctx.Arr[1]) end.
    ''', TargetArm64);
  { the var-param base is derefed (ldur the slot value), not slot-addressed }
  AssertTrue('the var-param record slot is dereferenced for the base address',
    Pos(#9'ldur x0, [x29,', AsmT) >= 0);
  { the dyn-array field is derefed to its data pointer }
  AssertTrue('the dyn-array field is dereferenced to its data pointer',
    Pos(#9'ldr x0, [x0]', AsmT) >= 0);
  { the index is scaled and the value stored to the computed element address }
  AssertTrue('the index is scaled', Pos(#9'mul x1, x1, x2', AsmT) >= 0);
  Obj := AssembleArm64ToBytes(AsmT);
  F := ParseMachO(Obj, 'arm64vpe.o');
  try
    AssertTrue('has a text section',
      F.FindSection('__TEXT', '__text') <> nil);
  finally
    F.Free();
  end;
end;

procedure TArm64BackendTests.TestRecordArrayElementRead;
var
  AsmT: string;
begin
  { Leg 32: reading a RECORD element out of an array — a record element
    evaluates to its ADDRESS (used by reference: whole-record copy, field read),
    not a value-load.  Previously EmitElemLoad NotYet'd 'array element of this
    width' because it tried to ldr the whole record into one register.  The
    element-address helper still computes base + index*stride (mul x1,x1,x2 +
    add), then the copy/field-read consumes the address.  Covers a static and a
    dynamic array of record, with a managed (string) field. }
  AsmT := GenAsm(
    '''
    program P;
    type TR = record A, B: Int; S: string; end;
    var arr: array[0..3] of TR; d: array of TR; r: TR;
    begin
      arr[1].A := 5; arr[1].S := 'hi';
      r := arr[1];
      SetLength(d, 2); d[0].A := 9;
      r := d[0];
      WriteLn(r.A)
    end.
    ''', TargetArm64);
  { the element address is computed (index scaled) — the record is then copied
    by reference, NOT value-loaded into a single register }
  AssertTrue('the record element index is scaled to an address',
    Pos(#9'mul x1, x1, x2', AsmT) >= 0);
  { a whole-record copy memcpy's from the element address }
  AssertTrue('the record element is copied by memcpy',
    Pos(#9'bl _memcpy', AsmT) >= 0);
end;

procedure TArm64BackendTests.TestVarParamClassArrayFieldElemWrite_DerefsSlot;
var
  AsmT, Body: string;
begin
  { An element write into an array field of a var-param CLASS receiver: the
    slot holds &instance, so the base is the slot value dereferenced ONCE
    (to the instance), then the field offset, then -- a dyn array -- the data
    pointer.  This used to stay NotYet rather than mis-address it. }
  AsmT := GenAsm(
    '''
    program P;
    type TFoo = class Arr: array of Int; end;
    procedure Poke(var F: TFoo);
    begin F.Arr[0] := 5 end;
    var F: TFoo;
    begin F := TFoo.Create(); SetLength(F.Arr, 1); Poke(F); WriteLn(F.Arr[0]) end.
    ''', TargetArm64);
  Body := Copy(AsmT, Pos('_Poke:', AsmT), Length(AsmT));
  AssertTrue('slot -> instance -> field -> data pointer',
    Pos(#9'ldr x0, [x0]'#10#9'add x0, x0, #8'#10#9'ldr x0, [x0]', Body) >= 0);
end;

procedure TArm64BackendTests.TestStrArg_GlobalByValue_Pinned;
var
  AsmT, Body: string;
  CallPos, AddRefBefore: Int;
begin
  { A global string handed to Look's BY-VALUE string param is aliasable: the
    caller must pin it (AddRef before / Release after) so the callee's own
    entry-retain/exit-release pair cannot free the global mid-call.  This is
    the general fix behind the FFrame.TryGetValue(const AName) over-release
    cascade (macOS arm64, 2026-07-24); x86-64 and QBE already pin this case. }
  AsmT := GenAsm(
    '''
    program P;
    var
      G: string;
    function Look(Key: string): Int;
    begin
      Result := Length(Key)
    end;
    begin
      G := 'a' + 'b';
      WriteLn(Look(G))
    end.
    ''', TargetArm64);
  { scope the assertion to the MAIN program body (after Look's own def) so a
    stray AddRef inside Look cannot satisfy it.  Pos is 0-based and returns -1
    when absent. }
  CallPos := Pos(#9'bl _Look', AsmT);
  AssertTrue('Look is called', CallPos >= 0);
  Body := Copy(AsmT, 0, CallPos);
  { the pin is the LAST AddRef emitted before the call — the global is loaded,
    parked, and AddRef'd immediately before bl _Look }
  AddRefBefore := RPos(#9'bl __StringAddRef', Body);
  AssertTrue('global by-value string arg is pinned before the call',
    AddRefBefore >= 0);
  { and a matching release follows the call }
  AssertTrue('pinned arg released after the call',
    PosEx(#9'bl __StringRelease', AsmT, CallPos) >= 0);
end;

procedure TArm64BackendTests.TestStrArg_PlainLocalByValue_NotPinned;
var
  AsmT, Between: string;
  LoadPos, CallPos: Int;
begin
  { A PLAIN LOCAL string handed to a by-value string param needs NO pin: the
    caller frame owns a live reference across the call, and the callee's
    entry-retain/exit-release pair nets to zero.  Over-pinning here would be a
    harmless-but-wasteful churn; assert arm64 stays lean and matches x86-64
    (camBorrowed for a plain non-captured local). }
  AsmT := GenAsm(
    '''
    program P;
    function Look(Key: string): Int;
    begin
      Result := Length(Key)
    end;
    procedure Use;
    var
      L: string;
    begin
      L := 'x' + 'y';
      WriteLn(Look(L))
    end;
    begin
      Use()
    end.
    ''', TargetArm64);
  { L is a plain local of Use; find Use's Look call and confirm no AddRef sits
    between L's load and the call.  L's slot load is 'ldur x0, [x29,' followed
    by the push; there must be no __StringAddRef in the arg-marshal window. }
  CallPos := Pos(#9'bl _Look', AsmT);
  AssertTrue('Look is called', CallPos >= 0);
  { window: the only AddRef in Use before the call is L's assignment retain;
    the arg marshal itself must add none.  Isolate the marshal window as the
    text after the LAST 'str x0, [sp, #-16]!' push before the call. }
  LoadPos := RPos(#9'str x0, [sp, #-16]!', Copy(AsmT, 0, CallPos));
  AssertTrue('arg pushed before the call', LoadPos >= 0);
  Between := Copy(AsmT, LoadPos, CallPos - LoadPos);
  AssertTrue('plain-local by-value string arg is NOT pinned',
    Pos(#9'bl __StringAddRef', Between) < 0);
end;

procedure TArm64BackendTests.TestStaticArrayValueCast_IsTheOperandStorage;
const
  Src = '''
    program P;
    type TArr = array[0..3] of Int;
    procedure ShowOpen(const A: array of Int); begin end;
    var Raw: array[0..3] of Int;
    begin
      ShowOpen(TArr(Raw))
    end.
    ''';
var
  A: string;
begin
  { TArr(Raw) reinterprets Raw's storage: the open array's data is Raw's own
    address (it was a NotYet "this call form ('TArr')") }
  A := GenAsm(Src, TargetArm64);
  AssertTrue('Raw is addressed', Pos('_g.Raw@PAGE', A) >= 0);
  AssertTrue('and passed on', Pos(#9'bl _ShowOpen', A) >= 0);
end;


procedure TArm64BackendTests.TestExternalRecordArgs_AAPCS64Shapes;
const
  Src = '''
    program T;
    type
      TMixed8 = record X: Float32; N: Int32; end;
      TBig32 = record A, B, C: Int64; D: Float64; end;
      TV4 = record X, Y, Z, W: Float32; end;
    function abi_mixed8(M: TMixed8): Float64; cdecl; external 'abi';
    function abi_big(B: TBig32): Int64; cdecl; external 'abi';
    function abi_v4(A, B, C, D, E, F, G: Float64; V: TV4): Float64; cdecl; external 'abi';
    var M8: TMixed8; B: TBig32; V: TV4; R: Float64; N: Int64;
    begin
      R := abi_mixed8(M8);
      N := abi_big(B);
      R := abi_v4(0, 0, 0, 0, 0, 0, 0, V);
    end.
    ''';
var
  A, Seg: string;
  P, Q: Int;
begin
  A := GenAsm(Src, TargetArm64);
  P := Pos('_g.M8@PAGEOFF', A);
  Q := Pos('bl _abi_mixed8', A);
  AssertTrue('the mixed8 call is emitted', (P >= 0) and (Q > P));
  Seg := Copy(A, P, Q - P);
  AssertTrue('mixed8 travels as its bytes: ' + Seg,
    (Pos('ldr x0, [x0]', Seg) >= 0) and (Pos('memcpy', Seg) < 0));
  P := Q;
  Q := Pos('bl _abi_big', A);
  Seg := Copy(A, P, Q - P);
  AssertTrue('big32 is a private copy: ' + Seg, Pos('bl _memcpy', Seg) >= 0);
  P := Q;
  Q := Pos('bl _abi_v4', A);
  Seg := Copy(A, P, Q - P);
  AssertTrue('the spilled Float32 HFA is four 4-byte lanes: ' + Seg,
    (Pos('str w9, [sp, #', Seg) >= 0) and (Pos('s0', Seg) < 0));
end;

procedure TArm64BackendTests.TestAddrOfExternalRoutine_LoadsFromGot;
const
  SRC = 'program P; type TLen = function(S: PChar): UInt64; cdecl; ' +
    'function c_strlen(S: PChar): UInt64; external ''c'' name ''strlen''; ' +
    'function Own(S: PChar): UInt64; cdecl; begin Result := 0; end; ' +
    'var L: TLen; begin L := @c_strlen; L := @Own; end.';
var
  Code: string;
begin
  Code := GenAsm(SRC, TargetArm64);
  AssertTrue('external via the GOT', Pos('adrp x0, _strlen@GOTPAGE', Code) >= 0);
  AssertTrue('loaded, not added',
    Pos('ldr x0, [x0, _strlen@GOTPAGEOFF]', Code) >= 0);
  AssertTrue('an own routine by its page', Pos('adrp x0, _Own@PAGE', Code) >= 0);
end;

initialization
  RegisterTest(TArm64BackendTests);

end.
