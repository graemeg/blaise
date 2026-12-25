{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.anonmethods;

{ Tests for anonymous methods / closures — Phases 0 and 1 of
  docs/anonymous-methods-design.adoc:

    * Parser: 'reference to procedure/function' type form; anonymous
      procedure/function literals in expression position; [Weak] capture
      list storage.
    * Semantic: reference type resolution (16-byte fat value); literal
      signature checking against the target; Phase-1 capture rejection
      (an enclosing local referenced from a literal body is undeclared in
      the thunk's module-scope analysis).
    * Run time: closures, captures, arrows and adapters are exercised by
      cp.test.e2e.anonmethods. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TAnonMethodTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
  published
    { x86-64: a record method called on a record captured by a nested routine
      takes the record's address from its '_cap_' slot (it emitted
      `leaq V(%rip)`, an undefined global) }
    procedure TestCodegen_X86_RecordMethodOnCapturedRecord_UsesCapSlot;
    { BUG-20261106-captured-property-getter: a getter / setter property on a
      captured local reaches the receiver through its '_cap_' slot, in the
      declaring routine and in the closure.  arm64 loaded it by name: an
      internal error inside the closure, and the idle frame slot (garbage
      Self) outside it. }
    procedure TestCodegen_PropertyOnCapturedLocal_UsesCapSlot;
    { A closure written in a method of a TThread descendant that holds the
      thread -- through Self, or through a local assigned Self -- is warned:
      an owner letting go while Execute runs destroys the thread under it,
      and the closure revives it.  Not when a constructor of the class sets
      FreeOnTerminate (the thread holds itself until Execute returns), nor
      for [Weak Self], a closure that copies what it needs, or a class that
      is not a thread. }
    procedure TestWarn_ThreadClosureHoldsTheThread;
    { A closure made in a loop that captures the loop variable, or a
      routine-level local the loop assigns, shares it with every other
      iteration's closure (capture is by reference): warned, naming the
      variable.  A block-scoped 'var' copy, and a variable the loop does not
      touch, are not. }
    procedure TestWarn_ClosureInLoop_CapturesSharedVariable;
    procedure TestWarn_ClosureInLoop_BlockVarAndUntouched_NoWarning;
    { Parser }
    procedure TestParse_ReferenceToProcedure_TypeDecl;
    procedure TestParse_ReferenceToFunction_ReturnType;
    procedure TestParse_AnonLiteral_InAssignment;
    procedure TestParse_AnonLiteral_WeakCaptureListStored;

    { Semantic }
    procedure TestSemantic_ReferenceType_ResolvesTo16ByteDesc;
    { BUG-20261217-closure-array-const: a literal sees the array constants
      of the routines around it (plain, string, enum-indexed, two-level,
      through a nested literal) as constants: copied into the thunk with
      their own data label, never captured into the env. }
    procedure TestSemantic_EnclosingArrayConst_CopiedNotCaptured;
    procedure TestSemantic_LiteralSignatureMismatch_Fails;
    procedure TestSemantic_Phase2_LocalCaptureAccepted;
    procedure TestSemantic_Phase2_VarParamCaptureRejected;
    procedure TestSemantic_Phase3_MethodLiteralCapturesSelf;
    procedure TestSemantic_Phase3_MethodPtrCoercionAccepted;
    procedure TestSemantic_Phase4_BlockVarOutOfScopeAfterBlock;
    procedure TestSemantic_Phase4_BlockVarDuplicateRejected;
    procedure TestSemantic_Phase4_MixedScopeCaptureRejected;
    procedure TestSemantic_Phase5_WeakNonSelfRejected;
    procedure TestSemantic_NestedRoutineInMethod_ImplicitSelfAccepted;
    procedure TestSemantic_NestedRoutineInMethod_SelfContainedAccepted;
    procedure TestSemantic_Phase9a_ArrowWithoutTarget_Rejected;
    procedure TestSemantic_Phase6_GenericRefAlias_InstantiatesAtInteger;
    procedure TestSemantic_Phase6_GenericRefAlias_InstantiatesAtString;

    { A call through a captured closure PARAMETER inside an anonymous
      method (G() in function(...) begin Result := G() end) was
      'Undeclared function': the capture walker runs before the body is
      analysed, so it never saw the call as a use of G. }
    procedure TestSemantic_CallThroughCapturedClosureParam_Accepted;

    { A literal nested in another literal that captures nothing is an
      ordinary closure value; it was rejected as "capturing variables of an
      enclosing anonymous method" before its captures were even collected.
      Capturing the enclosing literal's names still needs environment
      chaining and stays a clear error. }
    procedure TestSemantic_NestedLiteral_NoCaptures_Accepted;
    procedure TestSemantic_NestedLiteral_CapturingOuterLiteral_Rejected;
    { A literal inside a STATIC method: there is no Self to capture, and the
      conservative instance-method Self capture failed with "Cannot resolve
      captured variable 'Self'". }
    procedure TestSemantic_StaticMethodLiteral_CapturesNoSelf;

    { A call through the procedural value an element or a dereference holds,
      as a STATEMENT: A[I](args); and P^(args);  The parser read a subscript
      in statement position as the start of an assignment or member access
      ("Expected '.' or ':=' after subscript"). }
    procedure TestParse_ExprCallStmt_ElementAndDeref;
    procedure TestParse_ExprCallStmt_BareElementWithoutParens_Rejected;
    { ...and through the value a CALL returns: GetFn()(X); and
      GetMaker()(X).Run();  The statement parser stopped at the first call
      ("Expected 'end' but got '('"). }
    procedure TestParse_ExprCallStmt_CallResultCallee;
    { Codegen }
    { Use(MakeFn()): the closure a call returns lands in a per-site scratch
      whose ADDRESS is the argument; x86-64 passed the Code word as the
      pair's address (a crash), arm64 refused the form. }
    procedure TestCodegen_ClosureCallResultArg_PassesScratchAddress;
    { a stack-passed closure parameter arrives as a pointer to the caller's
      16-byte pair: the prologue copies the pair into a 16-byte local, not
      into the 8-byte incoming slot, whose second word is the next
      argument (BUG-20261214-x86-stack-closure-param-overwrites-next-arg) }
    procedure TestCodegen_StackClosureParam_CopiedIntoLocal;
    { an interface parameter captured by an anonymous method: both 8-byte
      halves into the env, plus the env's own reference; x86-64 copied the
      obj word only (the closure dispatched through a nil itab), arm64
      refused the form }
    procedure TestCodegen_CapturedIntfParam_CopiesBothHalves;
    { F := MakeFn() over a live closure: the call fills a scratch, the pair
      moves in and the old Env is released after the store; x86-64 zeroed
      the target first, leaking the old Env (and handing F := Wrap(F) a nil
      F) }
    procedure TestCodegen_ClosureReassignFromCall_ReleasesOldEnv;
    { F() for an env-hoisted F (assigned inside a closure) calls through
      the capture pointer, not the declaring frame's idle slot }
    procedure TestCodegen_CallThroughEnvHoistedClosure_UsesCapture;
    procedure TestCodegen_ExprCallStmt_CallsThroughElement;

    { End-to-end }
    { Phase 9a — terse '->' lambdas (desugared to TAnonMethodExpr). }
    { Phase 9b — two-phase deferred inference: lambdas in ARGUMENT position. }
    { ... and through a procedural-typed VARIABLE or FIELD (implicit-Self and
      qualified), whose single signature types the lambda. }
    procedure TestSemantic_Arrow_ArgPosition_ProcTypeCalls_Inferred;
    { BUG-20261106-lambda-in-generic-body: an untyped '->' lambda written
      inside a method of a generic class reported "Unknown type '' for
      parameter": CloneExpr copied the literal's Decl but not IsArrow or
      ArrowExpr, so each instantiation got a bare literal with untyped
      params and no body. }
    procedure TestSemantic_Arrow_InGenericMethodBody_Inferred;
    { Two overloads that differ only in the lambda's PARAMETER type tied on
      shape and were reported ambiguous even when the body decides
      ((P) -> Length(P) > 0 only types for a string).  The tie is now broken
      by type-checking the arrow body against each tied candidate; a body
      that fits both stays ambiguous. }
    procedure TestSemantic_Arrow_OverloadByParamType_BodyDisambiguates;
    procedure TestSemantic_Arrow_OverloadByParamType_UnusedParamAmbiguous;
    { A '->' lambda passed to a constructor (expression, statement, through a
      metaclass, via inherited), a static method, an interface method or a
      call result was "Cannot infer the type of a '->' lambda here": those
      argument loops analysed every argument eagerly instead of deferring the
      arrow until the callee's parameter type was known. }
    procedure TestSemantic_Arrow_CtorStaticIntfIndirectArgs_Inferred;
    procedure TestCodegen_CapturedWeakLocal_ClosureBodyRegistersSlot;
    { every method-pointer / closure source into every consumer: a field
      filled from another field, an element or a procedural-field call, and
      those values passed as arguments (arm64 lowered each consumer's own
      subset of sources) }
    procedure TestCodegen_FatValue_SourcesIntoFieldsAndArgs;
    { nil passed to a method-pointer parameter is the address of a zeroed
      pair (the callee copies 16 bytes through it: a bare 0 faulted on both
      ISAs); @Obj.M is a pair built in a scratch (x86-64 refused it) }
    procedure TestCodegen_FatArg_NilAndMethodRef;
    { a method pointer converts to 'reference to' wherever the value meets
      its target -- a field, an element, P^, an argument -- not only a
      variable; '@Routine' becomes the forwarding adapter there too, and the
      adapter inside a method body captures nothing (a conservative Self
      capture made 'FHandler := @Routine' a reference cycle) }
    procedure TestSemantic_MethodPtrIntoReferenceTargets_Accepted;
    procedure TestSemantic_RoutineIntoReferenceArg_BecomesAdapter;
    procedure TestSemantic_RoutineAdapterInMethod_CapturesNothing;
    procedure TestSemantic_ReferenceIntoOfObject_Rejected;
    { @Method and @FField.Method inside a method body take Self (or that
      field of Self) as the receiver, as a call does; both were rejected
      as a bare reference to a method }
    procedure TestSemantic_AddrOfImplicitSelfMethod_IsMethodPointer;
    { @MkObj().M -- a method of a receiver only a call result holds -- is a
      closure owning the receiver: it converts to 'reference to' targets and
      is rejected by 'of object' ones (x86-64 leaked the receiver; arm64
      refused it) }
    procedure TestSemantic_AddrOfCallResultMethod_IsReference;
    procedure TestSemantic_AddrOfCallResultMethod_IntoOfObject_Rejected;
    { @O.S and @S (inside a method), S a static method: no receiver, so no
      method pointer -- x86-64 built one and called S with the object in
      its first parameter }
    procedure TestSemantic_AddrOfStaticMethod_Rejected;
    { BUG-032: '@Inner' of a nested routine that uses its enclosing routine's
      variables (or a method's Self) yields a bare code pointer with no way to
      carry them -- calling it read garbage.  Rejected; a nested routine that
      uses nothing from outside is still a plain routine and stays legal. }
    procedure TestSemantic_AddrOfCapturingNestedRoutine_Rejected;
    { '@Nested' into a 'reference to' target cannot build its adapter yet (the
      adapter is analysed in module scope): a clear error, not an
      "Undeclared function" from inside the generated adapter }
    procedure TestSemantic_AddrOfNestedRoutineIntoReference_Accepted;
    procedure TestSemantic_AnonMethod_CallsNestedRoutine;
    procedure TestSemantic_AnonMethod_CrossLevelCapture_Rejected;
    { The refusal to capture a handler variable of an enclosing literal
      names the variable as written, not its hidden slot }
    procedure TestSemantic_NestedCaptureOfHandlerVar_NamesTheSource;
    { a literal inside a RECORD method may capture the method's locals and
      params but not Self: it captured the caller's record by address (and
      typed the env slot as the record, corrupting it) }
    procedure TestSemantic_RecordMethodClosure_SelfUseRejected;
    { Obj.GetFn()(X); as a STATEMENT -- the expression form parsed, the
      statement stopped at the second '(' }
    procedure TestParse_MethodCallResultCallee_Stmt;
    { a call through the value an expression yields: the callee pair comes
      from the shared source lowering (x86-64 called a cast TM(M)(5) as a
      ROUTINE named TM), the copy takes its own Env reference, and on arm64
      every result register survives the release after the call (x1 was
      lost: a 16-byte record result read back its second half as 0) }
    procedure TestCodegen_ExprCallee_SharedSourceAndResultRegs;
    { TMethod(GetM()): the pair a call returns is landed in a scratch whose
      address is the record value (x86-64 used the Code word as the address) }
    procedure TestCodegen_TMethodCastOfCall_UsesPairAddress;
    { Take(TM(GetM())): a cast of a call result as a method-pointer argument
      passes the address of the pair the call returned (x86-64 passed the
      Code word as the address) }
    procedure TestCodegen_FatCastArg_PassesPairAddress;
    procedure TestSemantic_UnretainedLocal_Constraints;
    { a literal in a STATIC method names the type's static methods bare; an
      instance method is still refused, there being no Self
      (BUG-20261128-static-call-in-closure) }
    procedure TestSemantic_StaticMethodClosure_BareStaticCall;
    { A record value parameter a literal captures lives in the closure env;
      the declaring routine reads its fields there with ONE load of the
      parameter's storage address.  x86-64 loaded the env copy's first
      word as if it were that address, so R.K read garbage
      (BUG-20261217-x86-captured-record-param). }
    procedure TestCodegen_CapturedRecordParam_FieldReadInOwner;
    { Phase 10 gate — a generic METHOD with its own type param on a generic
      class monomorphises and runs (TBox<T>.MapTo<R>, two different R's). }
  end;

implementation

function TAnonMethodTests.ParseSrc(const ASrc: string): TProgram;
var L: TLexer; P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free(); L.Free();
  end;
end;

function TAnonMethodTests.AnalyseSrc(const ASrc: string): TProgram;
var A: TSemanticAnalyser;
begin
  Result := ParseSrc(ASrc);
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Result);
  finally
    A.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Parser tests                                                         }
{ ------------------------------------------------------------------ }

procedure TAnonMethodTests.TestParse_ReferenceToProcedure_TypeDecl;
const
  Src =
    '''
    program P;
    type
      TProc = reference to procedure(AValue: Int);
    begin end.
    ''';
var
  Prog: TProgram;
  PD:   TProceduralTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    AssertTrue('def is TProceduralTypeDef',
      TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def is TProceduralTypeDef);
    PD := TProceduralTypeDef(TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def);
    AssertTrue('IsReference set', PD.IsReference);
    AssertFalse('IsMethodPtr not set', PD.IsMethodPtr);
    AssertFalse('is a procedure', PD.IsFunction);
    AssertEquals('one param', 1, PD.Params.Count);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestParse_ReferenceToFunction_ReturnType;
const
  Src =
    '''
    program P;
    type
      TThunk = reference to function(const A, B: Int32): Int32;
    begin end.
    ''';
var
  Prog: TProgram;
  PD:   TProceduralTypeDef;
begin
  Prog := ParseSrc(Src);
  try
    PD := TProceduralTypeDef(TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def);
    AssertTrue('IsReference set', PD.IsReference);
    AssertTrue('is a function', PD.IsFunction);
    AssertEquals('return type', 'Int32', PD.ReturnTypeName);
    AssertEquals('two params', 2, PD.Params.Count);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestParse_AnonLiteral_InAssignment;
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
        WriteLn(AValue)
      end
    end.
    ''';
var
  Prog: TProgram;
  Asn:  TAssignment;
  AME:  TAnonMethodExpr;
begin
  Prog := ParseSrc(Src);
  try
    Asn := TAssignment(Prog.Block.Stmts.Items[0]);
    AssertTrue('RHS is an anonymous-method literal',
      Asn.Expr is TAnonMethodExpr);
    AME := TAnonMethodExpr(Asn.Expr);
    AssertNotNull('literal decl present', AME.Decl);
    AssertEquals('one declared param', 1, AME.Decl.Params.Count);
    AssertEquals('procedure literal has no return type', '',
      AME.Decl.ReturnTypeName);
    AssertNotNull('body present', AME.Decl.Body);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestParse_AnonLiteral_WeakCaptureListStored;
const
  Src =
    '''
    program P;
    type
      TProc = reference to procedure;
    var
      V: TProc;
    begin
      V := procedure [Weak A, B]
      begin
      end
    end.
    ''';
var
  Prog: TProgram;
  AME:  TAnonMethodExpr;
begin
  Prog := ParseSrc(Src);
  try
    AME := TAnonMethodExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertNotNull('weak capture list stored', AME.WeakCaptures);
    AssertEquals('two names', 2, AME.WeakCaptures.Count);
    AssertEquals('first', 'A', AME.WeakCaptures.Strings[0]);
    AssertEquals('second', 'B', AME.WeakCaptures.Strings[1]);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic tests                                                       }
{ ------------------------------------------------------------------ }

procedure TAnonMethodTests.TestSemantic_ReferenceType_ResolvesTo16ByteDesc;
const
  Src =
    '''
    program P;
    type
      TProc = reference to procedure(AValue: Int);
    var
      V: TProc;
    begin
      V := nil
    end.
    ''';
var
  Prog: TProgram;
  Desc: TTypeDesc;
begin
  Prog := AnalyseSrc(Src);
  try
    Desc := Prog.SymbolTable.FindType('TProc');
    AssertNotNull('TProc resolved', Desc);
    AssertTrue('procedural desc', Desc is TProceduralTypeDesc);
    AssertTrue('IsReference on desc', TProceduralTypeDesc(Desc).IsReference);
    AssertEquals('16-byte fat value', 16, Desc.ByteSize());
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestSemantic_LiteralSignatureMismatch_Fails;
const
  Src =
    '''
    program P;
    type
      TIntProc = reference to procedure(AValue: Int);
    var
      V: TIntProc;
    begin
      V := procedure(AValue: string)
      begin
      end
    end.
    ''';
var
  Prog: TProgram;
  OK:   Boolean;
begin
  OK := False;
  try
    Prog := AnalyseSrc(Src);
    Prog.Free();
  except
    on E: TObject do OK := True;
  end;
  AssertTrue('literal with mismatched signature is rejected', OK);
end;

procedure TAnonMethodTests.TestSemantic_Phase2_LocalCaptureAccepted;
const
  { Phase 2: the literal references the enclosing routine's local 'Outer'.
    Capture promotion accepts it and records the captured name on the lifted
    thunk so codegen can redirect through the environment record. }
  Src =
    '''
    program P;
    type
      TProc = reference to procedure;
    procedure Run;
    var
      Outer: Int;
      V: TProc;
    begin
      Outer := 1;
      V := procedure
      begin
        WriteLn(Outer)
      end;
      V()
    end;
    begin
      Run()
    end.
    ''';
var
  Prog:  TProgram;
  MD:    TMethodDecl;
  Thunk: TMethodDecl;
  I:     Int;
begin
  Prog := AnalyseSrc(Src);
  try
    { Find the lifted thunk appended to the module's ProcDecls. }
    Thunk := nil;
    for I := 0 to Prog.Block.ProcDecls.Count - 1 do
    begin
      MD := TMethodDecl(Prog.Block.ProcDecls.Items[I]);
      if MD.Name = '__closure.n1' then Thunk := MD;
    end;
    AssertNotNull('lifted thunk registered', Thunk);
    AssertNotNull('thunk records env captures', Thunk.EnvCaptured);
    AssertEquals('one captured name', 1, Thunk.EnvCaptured.Count);
    AssertEquals('captured name', 'Outer', Thunk.EnvCaptured.Strings[0]);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestSemantic_EnclosingArrayConst_CopiedNotCaptured;
const
  Src =
    '''
    program P;
    type
      TProc = reference to procedure;
      TColour = (cRed, cGreen, cBlue);
    procedure Run;
    const
      VALUES: array[0..1] of Int = (10, 20);
      NAMES: array[0..1] of string = ('a', 'bb');
      BYCOL: array[TColour] of Int = (1, 2, 3);
      GRID: array[0..1, 0..1] of Int = ((1, 2), (3, 4));
    var
      V: TProc;
    begin
      V := procedure
      begin
        WriteLn(VALUES[1], NAMES[0], BYCOL[cBlue], GRID[1, 0]);
        V := procedure begin WriteLn(VALUES[0]) end
      end;
      V()
    end;
    begin
      Run()
    end.
    ''';
var
  Prog:  TProgram;
  MD:    TMethodDecl;
  Thunk: TMethodDecl;
  Outer: TMethodDecl;
  CD:    TConstDecl;
  I, J:  Int;
  Seen:  Int;
begin
  Prog := AnalyseSrc(Src);
  try
    Thunk := nil;
    Outer := nil;
    for I := 0 to Prog.Block.ProcDecls.Count - 1 do
    begin
      MD := TMethodDecl(Prog.Block.ProcDecls.Items[I]);
      if MD.Name = '__closure.n1' then Thunk := MD;
      if MD.Name = 'Run' then Outer := MD;
    end;
    AssertNotNull('lifted thunk registered', Thunk);
    AssertNotNull('Run found', Outer);
    { V itself is captured; no constant is }
    AssertNotNull('thunk records env captures', Thunk.EnvCaptured);
    for I := 0 to Thunk.EnvCaptured.Count - 1 do
      AssertEquals('only V captured', 'V', Thunk.EnvCaptured.Strings[I]);
    Seen := 0;
    for I := 0 to Thunk.Body.ConstDecls.Count - 1 do
    begin
      CD := TConstDecl(Thunk.Body.ConstDecls.Items[I]);
      if not CD.IsArrayConst then Continue;
      Seen := Seen + 1;
      AssertTrue(CD.Name + ' has a data label', CD.ResolvedEmitName <> '');
      for J := 0 to Outer.Body.ConstDecls.Count - 1 do
        if SameText(TConstDecl(Outer.Body.ConstDecls.Items[J]).Name, CD.Name) then
          AssertTrue(CD.Name + ' has its own data label',
            TConstDecl(Outer.Body.ConstDecls.Items[J]).ResolvedEmitName <> CD.ResolvedEmitName);
    end;
    AssertEquals('all four array constants copied', 4, Seen);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestSemantic_Phase2_VarParamCaptureRejected;
const
  { Capturing a var/out parameter is rejected in Phase 2: the env would have
    to store the CALLER frame's address, which dangles once the closure
    escapes (design doc, Risks).  A clear diagnostic is required. }
  Src =
    '''
    program P;
    type
      TProc = reference to procedure;
    procedure Run(var X: Int);
    var
      V: TProc;
    begin
      V := procedure
      begin
        WriteLn(X)
      end;
      V()
    end;
    var N: Int;
    begin
      N := 5;
      Run(N)
    end.
    ''';
var
  Prog: TProgram;
  OK:   Boolean;
begin
  OK := False;
  try
    Prog := AnalyseSrc(Src);
    Prog.Free();
  except
    on E: TObject do OK := True;
  end;
  AssertTrue('capturing a var parameter is rejected', OK);
end;

procedure TAnonMethodTests.TestSemantic_Phase3_MethodLiteralCapturesSelf;
const
  { Phase 3: a literal inside an INSTANCE method body captures the method's
    locals AND Self (conservatively), so implicit and explicit member access
    work through the env.  The lifted thunk's EnvCaptured must list both. }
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
      Step := 2;
      V := procedure
      begin
        FCount := FCount + Step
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
var
  Prog:  TProgram;
  MD:    TMethodDecl;
  Thunk: TMethodDecl;
  I:     Int;
begin
  Prog := AnalyseSrc(Src);
  try
    Thunk := nil;
    for I := 0 to Prog.Block.ProcDecls.Count - 1 do
    begin
      MD := TMethodDecl(Prog.Block.ProcDecls.Items[I]);
      if MD.Name = '__closure.n1' then Thunk := MD;
    end;
    AssertNotNull('lifted thunk registered', Thunk);
    AssertNotNull('thunk records env captures', Thunk.EnvCaptured);
    AssertTrue('Step captured', Thunk.EnvCaptured.IndexOf('Step') >= 0);
    AssertTrue('Self captured', Thunk.EnvCaptured.IndexOf('Self') >= 0);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestSemantic_NestedLiteral_NoCaptures_Accepted;
const
  Src =
    '''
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
    begin
      WriteLn(GetC()()(5))
    end.
    ''';
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);
  Prog.Free();
end;

procedure TAnonMethodTests.TestSemantic_NestedLiteral_CapturingOuterLiteral_Rejected;
const
  Src =
    '''
    program P;
    type
      TKFn = reference to function(A: Int): Int;
      TCFn = reference to function(B: Int): TKFn;
    function GetC(): TCFn;
    begin
      Result := function(B: Int): TKFn
        begin
          Result := function(A: Int): Int begin Result := A + B; end;
        end;
    end;
    begin
      WriteLn(GetC()(1)(5))
    end.
    ''';
begin
  AssertTrue('capturing the enclosing literal''s parameter is rejected',
    Pos('enclosing anonymous method', SemanticError(Src)) >= 0);
end;

procedure TAnonMethodTests.TestSemantic_StaticMethodLiteral_CapturesNoSelf;
const
  Src =
    '''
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
    begin
      WriteLn(TC.MakeFn(3)(7))
    end.
    ''';
var
  Prog:  TProgram;
  MD:    TMethodDecl;
  Thunk: TMethodDecl;
  I:     Int;
begin
  Prog := AnalyseSrc(Src);
  try
    Thunk := nil;
    for I := 0 to Prog.Block.ProcDecls.Count - 1 do
    begin
      MD := TMethodDecl(Prog.Block.ProcDecls.Items[I]);
      if MD.Name = '__closure.n1' then Thunk := MD;
    end;
    AssertNotNull('lifted thunk registered', Thunk);
    AssertNotNull('thunk records env captures', Thunk.EnvCaptured);
    AssertTrue('N captured', Thunk.EnvCaptured.IndexOf('N') >= 0);
    AssertTrue('no Self in a static method',
      Thunk.EnvCaptured.IndexOf('Self') < 0);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestSemantic_Phase4_BlockVarOutOfScopeAfterBlock;
const
  { A block-scoped var is invisible after its enclosing block ends. }
  Src =
    '''
    program P;
    procedure Run;
    begin
      begin
        var X: Int := 1;
        WriteLn(X)
      end;
      WriteLn(X)
    end;
    begin
      Run()
    end.
    ''';
var
  Prog: TProgram;
  OK:   Boolean;
begin
  OK := False;
  try
    Prog := AnalyseSrc(Src);
    Prog.Free();
  except
    on E: TObject do OK := True;
  end;
  AssertTrue('block var out of scope after the block', OK);
end;

procedure TAnonMethodTests.TestSemantic_Phase4_BlockVarDuplicateRejected;
const
  { v1 restriction: a block var may not shadow an existing local. }
  Src =
    '''
    program P;
    procedure Run;
    var
      X: Int;
    begin
      X := 1;
      begin
        var X: Int := 2;
        WriteLn(X)
      end
    end;
    begin
      Run()
    end.
    ''';
var
  Prog: TProgram;
  OK:   Boolean;
begin
  OK := False;
  try
    Prog := AnalyseSrc(Src);
    Prog.Free();
  except
    on E: TObject do OK := True;
  end;
  AssertTrue('shadowing block var is rejected', OK);
end;

procedure TAnonMethodTests.TestSemantic_Phase4_MixedScopeCaptureRejected;
const
  { v1 restriction: one closure may not capture BOTH a block-scoped var and
    a routine-level var (environment chaining is deferred). }
  Src =
    '''
    program P;
    type
      TProc = reference to procedure;
    var G: TProc;
    procedure Run;
    var
      Outer: Int;
    begin
      Outer := 1;
      begin
        var Inner: Int := 2;
        G := procedure
        begin
          WriteLn(Outer + Inner)
        end
      end
    end;
    begin
      Run();
      G()
    end.
    ''';
var
  Prog: TProgram;
  OK:   Boolean;
begin
  OK := False;
  try
    Prog := AnalyseSrc(Src);
    Prog.Free();
  except
    on E: TObject do OK := True;
  end;
  AssertTrue('mixed-scope capture is rejected in v1', OK);
end;

procedure TAnonMethodTests.TestSemantic_Phase5_WeakNonSelfRejected;
const
  { v1: [Weak] capture is supported for Self only (the cycle-breaking use
    case); weak capture of ordinary variables is a later extension. }
  Src =
    '''
    program P;
    type
      TProc = reference to procedure;
    procedure Run;
    var
      Outer: Int;
      V: TProc;
    begin
      Outer := 1;
      V := procedure [Weak Outer]
      begin
        WriteLn(Outer)
      end;
      V()
    end;
    begin
      Run()
    end.
    ''';
var
  Prog: TProgram;
  OK:   Boolean;
begin
  OK := False;
  try
    Prog := AnalyseSrc(Src);
    Prog.Free();
  except
    on E: TObject do OK := True;
  end;
  AssertTrue('[Weak] on a non-Self capture is rejected', OK);
end;

procedure TAnonMethodTests.TestSemantic_Phase3_MethodPtrCoercionAccepted;
const
  { Phase 3: an 'of object' method-pointer value coerces into a
    'reference to' slot of the same signature (Env := receiver,
    strong-retained). }
  Src =
    '''
    program P;
    type
      TProc = reference to procedure;
      TObj = class
        procedure Ping;
      end;
    procedure TObj.Ping;
    begin
      WriteLn('ping')
    end;
    var
      O: TObj;
      V: TProc;
    begin
      O := TObj.Create();
      V := @O.Ping;
      V()
    end.
    ''';
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);   { must not raise }
  Prog.Free();
end;

{ ------------------------------------------------------------------ }
{ Phase 6 — generics: reference-to aliases + closures in generic bodies }
{ ------------------------------------------------------------------ }

const
  Phase6AliasSrc =
    '''
    program P;
    type
      TGetter<T> = reference to function(): T;
    var
      GI: TGetter<Int32>;
      GS: TGetter<string>;
    begin
    end.
    ''';

procedure TAnonMethodTests.TestSemantic_NestedRoutineInMethod_ImplicitSelfAccepted;
const
  Src =
    '''
    program P;
    type
      TC = class
        FVal: Int;
        procedure Helper();
        procedure M();
      end;
    procedure TC.Helper();
    begin
    end;
    procedure TC.M();
      procedure Inner();
      begin
        FVal := FVal + 1;
        Helper()
      end;
    begin
      Inner()
    end;
    begin
    end.
    ''';
begin
  { BUG-008: a nested routine inside a METHOD body captures the method's
    Self like any other outer variable — implicit member access (bare field
    names, bare method calls) resolves against the enclosing class. }
  AnalyseSrc(Src).Free()
end;

procedure TAnonMethodTests.TestSemantic_NestedRoutineInMethod_SelfContainedAccepted;
const
  Src =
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
      X := 1;
      Inner(2)
    end;
    begin
    end.
    ''';
begin
  { Self-contained nested routines (and captures of the method's LOCALS)
    are supported — only Self access is not (BUG-008). }
  AnalyseSrc(Src).Free()
end;


procedure TAnonMethodTests.TestSemantic_Phase6_GenericRefAlias_InstantiatesAtInteger;
var
  Prog: TProgram;
  TD:   TTypeDesc;
  PD:   TProceduralTypeDesc;
begin
  Prog := AnalyseSrc(Phase6AliasSrc);
  try
    TD := Prog.SymbolTable.FindType('TGetter<Int32>');
    AssertNotNull('TGetter<Int32> instantiated', TD);
    AssertTrue('is procedural', TD is TProceduralTypeDesc);
    PD := TProceduralTypeDesc(TD);
    AssertTrue('IsReference set', PD.IsReference);
    AssertNotNull('return type resolved', PD.ReturnType);
    AssertEquals('return type is Int32', 'Int32', PD.ReturnType.Name)
  finally
    Prog.Free()
  end
end;

procedure TAnonMethodTests.TestSemantic_Phase6_GenericRefAlias_InstantiatesAtString;
var
  Prog: TProgram;
  TD:   TTypeDesc;
  PD:   TProceduralTypeDesc;
begin
  Prog := AnalyseSrc(Phase6AliasSrc);
  try
    TD := Prog.SymbolTable.FindType('TGetter<string>');
    AssertNotNull('TGetter<string> instantiated', TD);
    PD := TProceduralTypeDesc(TD);
    AssertTrue('IsReference set', PD.IsReference);
    AssertEquals('return type is string', 'string', PD.ReturnType.Name)
  finally
    Prog.Free()
  end
end;

{ ------------------------------------------------------------------ }
{ Phase 9a — arrow lambdas                                            }
{ ------------------------------------------------------------------ }

procedure TAnonMethodTests.TestSemantic_Phase9a_ArrowWithoutTarget_Rejected;
const
  Src =
    '''
    program P;
    var X: Int;
    begin
      X := ((A) -> A + 1)(1)
    end.
    ''';
var
  Caught: Boolean;
begin
  { An arrow with no 'reference to' target context cannot be typed —
    reject with a directed diagnostic (argument-position inference is
    Phase 9b). }
  Caught := False;
  try
    AnalyseSrc(Src).Free()
  except
    on E: Exception do
    begin
      Caught := True;
      AssertTrue('diagnostic mentions inference: ' + E.Message,
        Pos('Cannot infer', E.Message) >= 0)
    end
  end;
  AssertTrue('arrow without target rejected', Caught)
end;

{ ------------------------------------------------------------------ }
{ Phase 9b — deferred inference in argument position                  }
{ ------------------------------------------------------------------ }

const
  SrcArrowProcTypeCalls =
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

procedure TAnonMethodTests.TestSemantic_Arrow_ArgPosition_ProcTypeCalls_Inferred;
begin
  { Proc-variable and implicit-Self proc-field calls (statement + expression)
    used to reject the arrow with "Cannot infer": their hand-copied arg loops
    never inferred a pending lambda from the 'reference to' param.  They now
    share AnalyseProcTypeCallArgs with the qualified arms. }
  AnalyseSrc(SrcArrowProcTypeCalls).Free()
end;

procedure TAnonMethodTests.TestSemantic_Arrow_InGenericMethodBody_Inferred;
const
  Src = '''
    program Prg;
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
      Result := Test((P) -> Length(P) > 0)
    end;
    function TBox<T>.OfT(): Boolean;
    var F: TPredOf<T>;
    begin
      F := (X) -> True;
      Result := F(V)
    end;
    var B: TBox<string>; C: TBox<Int>;
    begin
      B := TBox<string>.Create();
      C := TBox<Int>.Create();
      WriteLn(B.Unused(), B.Used(), B.OfT(), C.OfT())
    end.
    ''';
begin
  AssertEquals('', SemanticError(Src));
end;

const
  SrcOverloadByParamType = '''
    program Prg;
    type
      TPS = reference to function(S: string): Boolean;
      TPI = reference to function(N: Int): Boolean;
    function Pick(F: TPS): string; overload;
    begin
      Result := 'str'
    end;
    function Pick(F: TPI): string; overload;
    begin
      Result := 'int'
    end;
    begin
      WriteLn(Pick((P) -> Length(P) > 0));
      WriteLn(Pick((P) -> P * 2 > 3));
      WriteLn(Pick((P) -> %s))
    end.
    ''';

procedure TAnonMethodTests.TestSemantic_Arrow_OverloadByParamType_BodyDisambiguates;
begin
  AssertEquals('', SemanticError(Format(SrcOverloadByParamType, ['P + ''x'' = ''ax'''])));
end;

procedure TAnonMethodTests.TestSemantic_Arrow_OverloadByParamType_UnusedParamAmbiguous;
var
  Msg: string;
begin
  Msg := SemanticError(Format(SrcOverloadByParamType, ['False']));
  AssertTrue('ambiguous: ' + Msg, Pos('Ambiguous overload of ''Pick''', Msg) >= 0);
end;

const
  SrcArrowCtorStaticIntfIndirect = '''
    program Prg;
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

procedure TAnonMethodTests.TestSemantic_Arrow_CtorStaticIntfIndirectArgs_Inferred;
begin
  AssertEquals('', SemanticError(SrcArrowCtorStaticIntfIndirect));
end;

procedure TAnonMethodTests.TestSemantic_CallThroughCapturedClosureParam_Accepted;
const
  Src = '''
    program Prg;
    type
      TF = reference to function: Int;
    function Wrap(G: TF): TF;
    begin
      Result := function: Int begin Result := G() + 100 end
    end;
    begin
    end.
    ''';
var
  Prog: TProgram;
  I: Int;
  MD: TMethodDecl;
  Found: Boolean;
begin
  Prog := AnalyseSrc(Src);
  try
    Found := False;
    for I := 0 to Prog.Block.ProcDecls.Count - 1 do
    begin
      MD := TMethodDecl(Prog.Block.ProcDecls.Items[I]);
      if SameText(MD.Name, 'Wrap') and (MD.EnvCaptured <> nil) and
         (MD.EnvCaptured.IndexOf('G') >= 0) then
        Found := True;
    end;
    AssertTrue('G is promoted into Wrap''s closure env', Found);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestCodegen_ClosureCallResultArg_PassesScratchAddress;
const
  Src = '''
    program Prg;
    type TF = reference to function: Int;
    function Plain: TF; begin Result := function: Int begin Result := 3 end end;
    function Use(E: TF): Int; begin Result := E() end;
    begin
      WriteLn(Use(Plain()))
    end.
    ''';
begin
  AssertEquals('the result scratch is the argument, released at statement end', '',
    AsmMissing(Src,
      #9'movq %rax, _pendrel.n0(%rip)'#10#9'movq %rax, %rdi'#10#9'callq Use',
      #9'bl _Plain'#10#9'sub x0, x29, #'));
end;

procedure TAnonMethodTests.TestCodegen_StackClosureParam_CopiedIntoLocal;
const
  Src = '''
    program Prg;
    type TF = reference to function: Int;
    function Two(A1, A2, A3, A4, A5, A6, A7, A8: Int; F, G: TF): Int;
    begin
      Result := F() + G()
    end;
    begin
      WriteLn(Two(1, 2, 3, 4, 5, 6, 7, 8, function: Int begin Result := 1 end,
        function: Int begin Result := 2 end))
    end.
    ''';
begin
  AssertEquals('G''s pair is copied from its incoming pointer into a local', '',
    AsmMissing(Src,
      #9'movq 40(%rbp), %rsi'#10#9'leaq -',
      #9'ldr x9, [x29, #24]'#10#9'stur x9, [x29, #-'));
end;

procedure TAnonMethodTests.TestCodegen_CapturedIntfParam_CopiesBothHalves;
const
  Src = '''
    program Prg;
    type
      TF = reference to function: Int;
      IThing = interface function Get: Int; end;
    function CapI(I: IThing): TF;
    begin
      Result := function: Int begin Result := I.Get() end
    end;
    begin
    end.
    ''';
begin
  AssertEquals('16 bytes copied, then the env retains the obj', '',
    AsmMissing(Src,
      #9'movq $16, %rdx'#10#9'callq memcpy'#10#9'pushq %rbx'#10 +
        #9'movq -16(%rbp), %rbx'#10#9'movq (%rbx), %rdi',
      #9'bl _memcpy'#10#9'str x19, [sp, #-16]!'#10 +
        #9'ldur x19, [x29, #-16]'#10#9'ldr x0, [x19, #0]'#10#9'bl __ClassAddRef'));
end;

procedure TAnonMethodTests.TestCodegen_ClosureReassignFromCall_ReleasesOldEnv;
const
  Src = '''
    program Prg;
    type TF = reference to function: Int;
    function Cap(K: Int): TF; begin Result := function: Int begin Result := K end end;
    procedure Run;
    var F: TF;
    begin
      F := Cap(1);
      F := Cap(2);
      WriteLn(F())
    end;
    begin Run() end.
    ''';
begin
  AssertEquals('the old Env is kept aside and released after the store', '',
    AsmMissing(Src,
      #9'movq %rax, 8(%rcx)'#10#9'addq $8, %rsp'#10#9'popq %rdi'#10 +
        #9'callq _ClassRelease',
      #9'ldp x10, x11, [x9]'#10#9'ldr x0, [x1, #8]'#10 +
        #9'stp x10, x11, [x1]'#10#9'bl __ClassRelease'));
end;

procedure TAnonMethodTests.TestCodegen_CallThroughEnvHoistedClosure_UsesCapture;
const
  Src = '''
    program Prg;
    type
      TF = reference to function: Int;
      TP = reference to procedure(X: Int);
    function Cap(K: Int): TF; begin Result := function: Int begin Result := K end end;
    procedure Run;
    var F: TF; P: TP;
    begin
      P := procedure(X: Int) begin F := Cap(X) end;
      P(5);
      WriteLn(F())
    end;
    begin Run() end.
    ''';
begin
  AssertEquals('F() loads the _cap_F pointer, not the frame slot', '',
    AsmMissing(Src,
      #9'movq -16(%rbp), %rbx'#10#9'leaq (%rbx), %r11',
      #9'ldur x9, [x29, #-16]'#10#9'mov x10, x9'));
end;

procedure TAnonMethodTests.TestParse_ExprCallStmt_ElementAndDeref;
const
  Src = '''
    program Prg;
    type
      TP = procedure(X: Int);
      PP = ^TP;
    var A: array[0..1] of TP; P: PP;
    begin
      A[1](7);
      A[0]();
      P^(9)
    end.
    ''';
var
  Prog: TProgram;
  I, N: Int;
begin
  Prog := ParseSrc(Src);
  try
    N := 0;
    for I := 0 to Prog.Block.Stmts.Count - 1 do
      if Prog.Block.Stmts.Items[I] is TExprCallStmt then
      begin
        Inc(N);
        AssertTrue('the call is an indirect call',
          TExprCallStmt(Prog.Block.Stmts.Items[I]).Call is TIndirectFuncCallExpr);
      end;
    AssertEquals('three expression-call statements', 3, N);
    AssertEquals('A[1](7) carries its argument', 1,
      TIndirectFuncCallExpr(TExprCallStmt(Prog.Block.Stmts.Items[0]).Call).Args.Count);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestParse_ExprCallStmt_CallResultCallee;
const
  Src = '''
    program Prg;
    begin
      GetFn()(7);
      GetFn()(1)(2);
      GetMaker()(3).Run(4)
    end.
    ''';
var
  Prog: TProgram;
  Ind: TIndirectFuncCallExpr;
  MC: TMethodCallStmt;
begin
  Prog := ParseSrc(Src);
  try
    AssertEquals('three statements', 3, Prog.Block.Stmts.Count);
    AssertTrue('GetFn()(7) is an expression-call statement',
      Prog.Block.Stmts.Items[0] is TExprCallStmt);
    Ind := TIndirectFuncCallExpr(TExprCallStmt(Prog.Block.Stmts.Items[0]).Call);
    AssertTrue('its callee is the call GetFn()', Ind.CalleeExpr is TFuncCallExpr);
    AssertEquals('it carries its argument', 1, Ind.Args.Count);
    Ind := TIndirectFuncCallExpr(TExprCallStmt(Prog.Block.Stmts.Items[1]).Call);
    AssertTrue('GetFn()(1)(2) chains two indirect calls',
      Ind.CalleeExpr is TIndirectFuncCallExpr);
    AssertTrue('a method call ends the third chain',
      Prog.Block.Stmts.Items[2] is TMethodCallStmt);
    MC := TMethodCallStmt(Prog.Block.Stmts.Items[2]);
    AssertEquals('method name', 'Run', MC.Name);
    AssertEquals('method args', 1, MC.Args.Count);
    AssertTrue('receiver is GetMaker()(3)', MC.ObjExpr is TIndirectFuncCallExpr);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestParse_ExprCallStmt_BareElementWithoutParens_Rejected;
const
  Src = '''
    program Prg;
    type TP = procedure(X: Int);
    var A: array[0..1] of TP;
    begin
      A[1]
    end.
    ''';
var
  Raised: Boolean;
begin
  Raised := False;
  try
    ParseSrc(Src).Free();
  except
    on E: EParseError do Raised := True;
  end;
  AssertTrue('calls need parentheses, as everywhere else', Raised);
end;

procedure TAnonMethodTests.TestCodegen_ExprCallStmt_CallsThroughElement;
const
  Src = '''
    program Prg;
    type TP = procedure(X: Int);
    procedure Show(X: Int); begin WriteLn(X) end;
    var A: array[0..1] of TP;
    begin
      A[1] := @Show;
      A[1](7)
    end.
    ''';
begin
  AssertEquals('the element value is the call target', '',
    AsmMissing(Src,
      #9'movq (%rax), %rax'#10#9'movq %rax, %rbx'#10#9'subq $16, %rsp',
      #9'ldr x0, [x0]'#10#9'stur x0, [x29, #-'));
end;

procedure TAnonMethodTests.TestCodegen_CapturedWeakLocal_ClosureBodyRegistersSlot;
const
  Src = '''
      program P;
      type
        TProc = reference to procedure;
      procedure Run();
      var [Weak] W: TObject; S: TObject; P: TProc;
      begin
        S := TObject.Create();
        P := procedure begin W := S end;
        P()
      end;
      begin
        Run()
      end.
      ''';
begin
  { the store in the closure body goes through the env slot's weak
    registration (x86-64 rejected it as not lowered; arm64 retained) }
  AssertEquals('closure body weak store', '',
    AsmMissing(Src, 'callq _WeakAssign', 'bl __WeakAssign'));
end;

procedure TAnonMethodTests.TestSemantic_UnretainedLocal_Constraints;
const
  Head = '''
      program P;
      ''';
var
  Msg: string;
begin
  AssertEquals('class local', '',
    SemanticError(Head + 'var [Unretained] O: TObject; begin end.'));
  Msg := SemanticError(Head + 'var [Unretained] N: Int; begin end.');
  AssertTrue('non-reference type rejected: ' + Msg,
    Pos('[Unretained] can only be applied', Msg) >= 0);
  Msg := SemanticError(Head + 'var [Weak] [Unretained] O: TObject; begin end.');
  AssertTrue('with [Weak] rejected: ' + Msg,
    Pos('mutually exclusive', Msg) >= 0);
end;

procedure TAnonMethodTests.TestCodegen_FatValue_SourcesIntoFieldsAndArgs;
const
  Src = '''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TC = reference to procedure(A: Int);
      TGetM = function: TM of object;
      TGetC = function: TC of object;
      TRec = record F: TM; G: TC; end;
      THold = class
        FS, FS2: TM;
        FC, FC2: TC;
        FArr: array[0..1] of TM;
        FDyn: array of TC;
        FGetM: TGetM;
        FGetC: TGetC;
        FR: TRec;
        procedure Run();
      end;
    var GArr: array of TM;
    procedure Take(X: TM); begin X(1) end;
    procedure TakeC(const X: TC); begin X(1) end;
    procedure THold.Run();
    var L: TM; LR: TRec;
    begin
      FS := FS2;
      FS := FArr[0];
      FS := GArr[0];
      FC := FDyn[0];
      LR.F := FS2;
      FR.G := FC2;
      L := FGetM();
      FS := FGetM();
      FC := FGetC();
      Take(FS2);
      Take(FGetM());
      TakeC(FC2);
      TakeC(FGetC())
    end;
    begin
    end.
    ''';
begin
  AssertEquals('every source compiles into fields and arguments', '',
    AsmMissing(Src, 'callq Take', 'bl _TakeC'));
end;

procedure TAnonMethodTests.TestCodegen_FatArg_NilAndMethodRef;
const
  Src = '''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TImp = class procedure M(A: Int); end;
    procedure TImp.M(A: Int); begin end;
    procedure Take(X: TM); begin end;
    var O: TImp;
    begin
      Take(nil);
      Take(@O.M)
    end.
    ''';
begin
  AssertEquals('nil is a zeroed pair', '',
    AsmMissing(Src,
      #9'movq $0, (%rax)'#10#9'movq $0, 8(%rax)'#10#9'movq %rax, %rdi'#10#9'callq Take',
      #9'stp xzr, xzr, [x0]'#10#9'bl _Take'));
end;

procedure TAnonMethodTests.TestSemantic_MethodPtrIntoReferenceTargets_Accepted;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc('''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TC = reference to procedure(A: Int);
      TRec = record F: TC; end;
      TImp = class procedure M(A: Int); end;
      THold = class
        FS: TC;
        FArr: array[0..1] of TC;
        FR: TRec;
        procedure Run(O: TImp; L: TM);
      end;
    var GArr: array of TC; PC: ^TC;
    procedure TImp.M(A: Int); begin end;
    procedure Take(X: TC); begin end;
    procedure THold.Run(O: TImp; L: TM);
    begin
      FS := @O.M;
      FS := L;
      FArr[1] := @O.M;
      FR.F := L;
      GArr[0] := @O.M;
      PC^ := L;
      Take(@O.M);
      Take(L)
    end;
    begin
    end.
    ''');
  AssertNotNull('every method-pointer conversion analysed', Prog);
  Prog.Free();
end;

procedure TAnonMethodTests.TestSemantic_RoutineIntoReferenceArg_BecomesAdapter;
var
  Prog: TProgram;
  Call: TProcCall;
begin
  Prog := AnalyseSrc('''
    program Prg;
    type TC = reference to procedure(A: Int);
    procedure Plain(A: Int); begin end;
    procedure Take(X: TC); begin end;
    begin
      Take(@Plain)
    end.
    ''');
  try
    Call := TProcCall(Prog.Block.Stmts.Items[0]);
    AssertTrue('the argument is the forwarding adapter literal',
      TObject(Call.Args.Items[0]) is TAnonMethodExpr);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestSemantic_RoutineAdapterInMethod_CapturesNothing;
var
  Prog: TProgram;
  MD, Thunk: TMethodDecl;
  I: Int;
begin
  Prog := AnalyseSrc('''
    program Prg;
    type
      TC = reference to procedure(A: Int);
      THold = class
        FS: TC;
        procedure Run;
      end;
    procedure Plain(A: Int); begin end;
    procedure THold.Run;
    begin
      FS := @Plain
    end;
    begin
    end.
    ''');
  try
    Thunk := nil;
    for I := 0 to Prog.Block.ProcDecls.Count - 1 do
    begin
      MD := TMethodDecl(Prog.Block.ProcDecls.Items[I]);
      if MD.Name = '__closure.n1' then Thunk := MD;
    end;
    AssertNotNull('adapter thunk lifted', Thunk);
    AssertTrue('the adapter is marked', Thunk.IsRoutineAdapter);
    AssertTrue('no env: Self is not captured', Thunk.EnvCaptured = nil);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestSemantic_ReferenceIntoOfObject_Rejected;
begin
  AssertTrue('a closure does not become an of-object method pointer',
    Pos('cannot become the ''of object'' method pointer', SemanticError('''
      program Prg;
      type
        TM = procedure(A: Int) of object;
        TC = reference to procedure(A: Int);
      var M: TM; C: TC;
      begin
        M := C
      end.
      ''')) >= 0);
end;

procedure TAnonMethodTests.TestSemantic_AddrOfImplicitSelfMethod_IsMethodPointer;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc('''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TImp = class procedure M(A: Int); end;
      THold = class
        FO: TImp;
        FS: TM;
        procedure Own(A: Int);
        procedure Run;
      end;
    procedure TImp.M(A: Int); begin end;
    procedure Take(X: TM); begin end;
    procedure THold.Own(A: Int); begin end;
    procedure THold.Run;
    var L: TM;
      procedure Inner;
      begin
        L := @Own
      end;
    begin
      L := @Own;
      FS := @FO.M;
      Take(@Own);
      Take(@FO.M)
    end;
    begin
    end.
    ''');
  AssertNotNull('@Method and @FField.Method analysed', Prog);
  Prog.Free();
end;

procedure TAnonMethodTests.TestSemantic_AddrOfCallResultMethod_IsReference;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc('''
    program Prg;
    type
      TC = reference to procedure(A: Int);
      TImp = class procedure M(A: Int); end;
      THold = class FS: TC; end;
    var L: TC; H: THold; A: array of TC;
    procedure TImp.M(A: Int); begin end;
    function MkObj(): TImp; begin Result := TImp.Create() end;
    procedure Take(X: TC); begin end;
    begin
      L := @MkObj().M;
      H.FS := @MkObj().M;
      A[0] := @MkObj().M;
      Take(@MkObj().M)
    end.
    ''');
  AssertNotNull('a call-result receiver converts to reference to', Prog);
  Prog.Free();
end;

procedure TAnonMethodTests.TestSemantic_AddrOfCallResultMethod_IntoOfObject_Rejected;
begin
  AssertTrue('nothing would own the receiver of an of-object value',
    Pos('a method of an object only a call result holds', SemanticError('''
      program Prg;
      type
        TM = procedure(A: Int) of object;
        TImp = class procedure M(A: Int); end;
      var L: TM;
      procedure TImp.M(A: Int); begin end;
      function MkObj(): TImp; begin Result := TImp.Create() end;
      begin
        L := @MkObj().M
      end.
      ''')) >= 0);
end;

procedure TAnonMethodTests.TestSemantic_AddrOfStaticMethod_Rejected;
const
  Head = '''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TImp = class
        static procedure S(A: Int);
        procedure Run;
      end;
    static procedure TImp.S(A: Int); begin end;
    var O: TImp; L: TM;
    ''';
begin
  AssertTrue('@Obj.Static',
    Pos('is a static method: it has no receiver', SemanticError(Head +
      'procedure TImp.Run; begin end; begin L := @O.S end.')) >= 0);
  AssertTrue('@Static inside a method',
    Pos('is a static method: it has no receiver', SemanticError(Head +
      'procedure TImp.Run; var K: TM; begin K := @S end; begin end.')) >= 0);
end;

procedure TAnonMethodTests.TestSemantic_AddrOfCapturingNestedRoutine_Rejected;
const
  Head = '''
    program Prg;
    type
      TP = procedure;
      TF = function(X: Int32): Int32;
      TC = class
        F: Int32;
        procedure Run();
      end;
    var C: TC;
    ''';
  Msg = 'uses variables of its enclosing routine';
begin
  AssertTrue('captures a local',
    Pos(Msg, SemanticError(Head +
      'procedure TC.Run(); begin end; ' +
      'procedure Outer(); var V: Int32; ' +
      '  procedure Inner(); begin WriteLn(V) end; ' +
      'var P: TP; begin P := @Inner; P() end; begin end.')) >= 0);
  AssertTrue('names the captured variable',
    Pos('''V''', SemanticError(Head +
      'procedure TC.Run(); begin end; ' +
      'procedure Outer(); var V: Int32; ' +
      '  procedure Inner(); begin WriteLn(V) end; ' +
      'var P: TP; begin P := @Inner end; begin end.')) >= 0);
  AssertTrue('captures a parameter, passed as an argument',
    Pos(Msg, SemanticError(Head +
      'procedure TC.Run(); begin end; ' +
      'procedure Take(P: TP); begin end; ' +
      'procedure Outer(K: Int32); ' +
      '  procedure Inner(); begin WriteLn(K) end; ' +
      'begin Take(@Inner) end; begin end.')) >= 0);
  AssertTrue('captures Self in a method',
    Pos(Msg, SemanticError(Head +
      'procedure TC.Run(); ' +
      '  function Inner(X: Int32): Int32; begin Result := X + F end; ' +
      'var Fn: TF; begin Fn := @Inner end; begin end.')) >= 0);
  AssertTrue('taken inside its own body',
    Pos(Msg, SemanticError(Head +
      'procedure TC.Run(); begin end; ' +
      'procedure Outer(); var V: Int32; ' +
      '  procedure Inner(); var P: TP; begin P := @Inner; WriteLn(V) end; ' +
      'begin end; begin end.')) >= 0);
  AssertTrue('captures through a sibling it calls',
    Pos(Msg, SemanticError(Head +
      'procedure TC.Run(); begin end; ' +
      'procedure Outer(); var V: Int32; ' +
      '  procedure Leaf(); begin WriteLn(V) end; ' +
      '  procedure Mid(); begin Leaf() end; ' +
      'var P: TP; begin P := @Mid end; begin end.')) >= 0);
  AssertEquals('a nested routine that captures nothing is a plain routine', '',
    SemanticError(Head +
      'procedure TC.Run(); begin end; ' +
      'procedure Outer(); ' +
      '  function Twice(X: Int32): Int32; begin Result := X * 2 end; ' +
      'var Fn: TF; begin Fn := @Twice; WriteLn(Fn(4)) end; begin end.'));
end;

{ BUG-20261022-anon-calls-nested-routine: '@Nested' into a 'reference to'
  target was rejected outright, because its adapter -- an anonymous method --
  could not see the nested routine.  It is accepted, capturing or not. }
procedure TAnonMethodTests.TestSemantic_AddrOfNestedRoutineIntoReference_Accepted;
const
  Src = '''
    program Prg;
    type TR = reference to function(X: Int): Int;
    function Outer(K: Int): TR;
      function Twice(X: Int): Int; begin Result := X * 2 end;
      function AddK(X: Int): Int; begin Result := X + K end;
    var R: TR;
    begin
      R := @Twice;
      Result := @AddK
    end;
    begin end.
    ''';
begin
  AssertEquals('accepted', '', SemanticError(Src));
end;

{ BUG-20261022-anon-calls-nested-routine: a literal's body may call the
  nested routines in scope where it is written, and one that calls a
  CAPTURING nested routine captures that routine's variables too. }
procedure TAnonMethodTests.TestSemantic_AnonMethod_CallsNestedRoutine;
const
  Src = '''
    program Prg;
    type TF = reference to function(X: Int): Int;
    procedure Outer();
    var
      R: TF;
      K: Int;
      function Twice(X: Int): Int; begin Result := X * 2 end;
      function AddK(X: Int): Int; begin Result := X + K end;
    begin
      R := function(X: Int): Int begin Result := Twice(X) end;
      R := function(X: Int): Int begin Result := AddK(X) end
    end;
    begin end.
    ''';
var
  Prog: TProgram;
  Outer, Thunk: TMethodDecl;
  I: Int;
begin
  Prog := Analyse(Src);
  try
    Outer := nil;
    Thunk := nil;
    for I := 0 to Prog.Block.ProcDecls.Count - 1 do
    begin
      if SameText(TMethodDecl(Prog.Block.ProcDecls.Items[I]).Name, 'Outer') then
        Outer := TMethodDecl(Prog.Block.ProcDecls.Items[I]);
      if TMethodDecl(Prog.Block.ProcDecls.Items[I]).IsAnonThunk then
        Thunk := TMethodDecl(Prog.Block.ProcDecls.Items[I]);
    end;
    AssertTrue('Outer found', Outer <> nil);
    AssertTrue('the AddK literal captures K, which AddK forwards',
      (Thunk <> nil) and (Thunk.EnvCaptured <> nil) and
      (Thunk.EnvCaptured.IndexOf('K') >= 0));
    AssertTrue('K lives in Outer''s environment',
      (Outer.EnvCaptured <> nil) and (Outer.EnvCaptured.IndexOf('K') >= 0));
  finally
    Prog.Free();
  end;
end;

{ A literal inside a nested routine capturing a variable of a routine
  further out was a silent miscompile: the env held a copy, so the write was
  lost.  Rejected until environments chain across routine levels. }
procedure TAnonMethodTests.TestSemantic_AnonMethod_CrossLevelCapture_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program Prg;
    type TP = reference to procedure;
    procedure Outer();
    var G: Int;
      procedure Mid();
      var P: TP;
        procedure Inc2(); begin G := G + 2 end;
      begin
        P := procedure begin G := G + 1 end;
        P()
      end;
    begin
      Mid()
    end;
    begin end.
    ''');
  AssertTrue('direct use rejected: ' + Msg,
    Pos('An anonymous method cannot capture ''G'' here', Msg) >= 0);
  Msg := SemanticError('''
    program Prg;
    type TP = reference to procedure;
    procedure Outer();
    var G: Int;
      procedure Mid();
      var P: TP;
        procedure Inc2(); begin G := G + 2 end;
      begin
        P := procedure begin Inc2() end;
        P()
      end;
    begin
      Mid()
    end;
    begin end.
    ''');
  AssertTrue('through a nested routine, rejected too: ' + Msg,
    Pos('An anonymous method cannot capture ''G'' here', Msg) >= 0);
end;

procedure TAnonMethodTests.TestSemantic_NestedCaptureOfHandlerVar_NamesTheSource;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program Prg;
    type
      TP = reference to procedure;
      EX = class
        Message: string;
      end;
    procedure Run();
    var P: TP;
    begin
      try
        raise EX.Create();
      except
        on E: EX do
        begin
          P := procedure
            var Q: TP;
            begin
              try
                raise EX.Create();
              except
                on E: EX do
                begin
                  Q := procedure begin WriteLn(E.Message) end;
                  Q();
                end;
              end;
            end;
          P();
        end;
      end;
    end;
    begin
      Run();
    end.
    ''');
  AssertTrue('names E: ' + Msg, Pos('Capturing ''E''', Msg) >= 0);
  AssertTrue('no hidden name: ' + Msg, Pos('__excv.', Msg) < 0);
end;

procedure TAnonMethodTests.TestSemantic_RecordMethodClosure_SelfUseRejected;
const
  Head = '''
    program Prg;
    type
      TC = reference to procedure(A: Int);
      TRec = record
        N: Int;
        function Get: Int;
        function Mk(Z: Int): TC;
      end;
    var Sum: Int;
    function TRec.Get: Int; begin Result := N end;
    function TRec.Mk(Z: Int): TC;
    var K: Int;
    begin
      K := Z;
      Result := procedure(A: Int) begin
    ''';
  Tail = '''
      end
    end;
    begin
    end.
    ''';
  Msg = 'cannot use Self or the record''s members';
var
  Prog: TProgram;
begin
  AssertTrue('a field', Pos(Msg, SemanticError(Head + 'Sum := N' + Tail)) >= 0);
  AssertTrue('explicit Self',
    Pos(Msg, SemanticError(Head + 'Sum := Self.N' + Tail)) >= 0);
  AssertTrue('a method', Pos(Msg, SemanticError(Head + 'Sum := Get()' + Tail)) >= 0);
  AssertTrue('a field write', Pos(Msg, SemanticError(Head + 'N := A' + Tail)) >= 0);
  Prog := AnalyseSrc(Head + 'Sum := Sum + A * K * Z' + Tail);
  AssertNotNull('locals and params are captured', Prog);
  Prog.Free();
end;

procedure TAnonMethodTests.TestParse_MethodCallResultCallee_Stmt;
const
  Src = '''
    program Prg;
    begin
      H.GetFn()(7);
      H.GetFn(1)(2)(3);
      H.GetMaker()(3).Run(4)
    end.
    ''';
var
  Prog: TProgram;
  Ind: TIndirectFuncCallExpr;
begin
  Prog := ParseSrc(Src);
  try
    AssertEquals('three statements', 3, Prog.Block.Stmts.Count);
    AssertTrue('H.GetFn()(7) is an expression-call statement',
      Prog.Block.Stmts.Items[0] is TExprCallStmt);
    Ind := TIndirectFuncCallExpr(TExprCallStmt(Prog.Block.Stmts.Items[0]).Call);
    AssertTrue('its callee is the method call H.GetFn()',
      Ind.CalleeExpr is TMethodCallExpr);
    AssertEquals('it carries its argument', 1, Ind.Args.Count);
    Ind := TIndirectFuncCallExpr(TExprCallStmt(Prog.Block.Stmts.Items[1]).Call);
    AssertTrue('H.GetFn(1)(2)(3) chains the indirect calls',
      Ind.CalleeExpr is TIndirectFuncCallExpr);
    AssertTrue('a method call ends the third chain',
      Prog.Block.Stmts.Items[2] is TMethodCallStmt);
  finally
    Prog.Free();
  end;
end;

procedure TAnonMethodTests.TestCodegen_ExprCallee_SharedSourceAndResultRegs;
const
  Src = '''
    program Prg;
    type
      TC = reference to procedure(A: Int);
      TPair = record A, B: Int64; end;
      TPF = reference to function(N: Int): TPair;
    var P: TPair;
    function GetC(): TC; begin Result := procedure(A: Int) begin end end;
    function GetPF(): TPF;
    begin
      Result := function(N: Int): TPair begin Result.A := N end
    end;
    begin
      TC(GetC())(1);
      P := GetPF()(3)
    end.
    ''';
begin
  AssertEquals('copy with its own Env reference; result registers kept', '',
    AsmMissing(Src,
      #9'movq 8(%rax), %rcx'#10#9'movq %rcx, 8(%rsp)'#10#9'movq %rcx, %rdi',
      #9'sub sp, sp, #48'#10#9'stp x0, x1, [sp]'#10#9'stp d0, d1, [sp, #16]'));
end;

procedure TAnonMethodTests.TestCodegen_TMethodCastOfCall_UsesPairAddress;
const
  Src = '''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TImp = class procedure M(A: Int); end;
    var O: TImp; MR: TMethod;
    procedure TImp.M(A: Int); begin end;
    function GetM(): TM; begin Result := @O.M end;
    begin
      MR := TMethod(GetM())
    end.
    ''';
begin
  AssertEquals('the pair lands in a scratch first', '',
    AsmMissing(Src,
      #9'callq GetM'#10#9'leaq _sacall.n0(%rip), %rcx'#10 +
        #9'movq %rax, (%rcx)'#10#9'movq %rdx, 8(%rcx)',
      #9'bl _GetM'#10#9'sub x0, x29, #'));
end;

procedure TAnonMethodTests.TestCodegen_FatCastArg_PassesPairAddress;
const
  Src = '''
    program Prg;
    type
      TM = procedure(A: Int) of object;
      TImp = class procedure M(A: Int); end;
    var O: TImp;
    procedure TImp.M(A: Int); begin end;
    function GetM(): TM; begin Result := @O.M end;
    procedure Take(X: TM); begin end;
    begin
      Take(TM(GetM()))
    end.
    ''';
begin
  AssertEquals('the pair lands in a scratch, whose address is the argument', '',
    AsmMissing(Src,
      #9'callq GetM'#10#9'leaq _sacall.n0(%rip), %rcx'#10 +
        #9'movq %rax, (%rcx)'#10#9'movq %rdx, 8(%rcx)',
      #9'bl _GetM'#10#9'sub x0, x29, #'));
end;

procedure TAnonMethodTests.TestCodegen_X86_RecordMethodOnCapturedRecord_UsesCapSlot;
const
  Src = '''
    program P;
    type
      TVec = record
        FX: Int;
        procedure SetX(AV: Int);
      end;
    procedure TVec.SetX(AV: Int); begin FX := AV; end;
    procedure Run;
    var
      V: TVec;
      procedure Nested;
      begin
        V.SetX(7);
      end;
    begin
      Nested();
    end;
    begin
      Run();
    end.
    ''';
var
  Code: string;
begin
  Code := GenAsm(Src, TargetX86_64);
  AssertTrue('the receiver is not addressed as a global V',
    Pos('V(%rip)', Code) < 0);
end;

procedure TAnonMethodTests.TestCodegen_PropertyOnCapturedLocal_UsesCapSlot;
const
  Src = '''
    program P;
    type
      TProc0 = reference to procedure;
      TFoo = class
        FN: Int;
        function GetCount: Int;
        procedure SetCount(AV: Int);
        property Count: Int read GetCount write SetCount;
      end;
    function TFoo.GetCount: Int; begin Result := FN; end;
    procedure TFoo.SetCount(AV: Int); begin FN := AV; end;
    procedure Test;
    var
      Z: TFoo;
      P: TProc0;
    begin
      Z := TFoo.Create();
      WriteLn(Z.Count);
      P := procedure begin Z.Count := Z.Count + 1; end;
    end;
    begin
      Test();
    end.
    ''';
begin
  AssertEquals('the getter receiver is the value behind the _cap_ slot', '',
    AsmMissing(Src,
      #9'movq (%rdi), %rdi'#10#9'pushq %rdi',
      #9'ldr x0, [x0]'#10#9'str x0, [sp, #-16]!'#10#9'bl __ClassAddRef'));
  { ... held for the call (a captured variable is not the frame's own
    reference), and still the getter's Self }
  AssertEquals('the getter is called on it', '',
    AsmMissing(Src, #9'callq TFoo..GetCount', #9'bl _TFoo..GetCount'));
end;

const
  WarnThreadHead = '''
    program P;
    type
      TProc = reference to procedure;
      TPost = reference to procedure(AProc: TProc);
      { Classes.TThread's shape: the harness compiles no units }
      TThread = class
      private
        FFree: Boolean;
        procedure SetFree(AValue: Boolean);
      protected
        procedure Execute; virtual;
      public
        constructor Create(ASuspended: Boolean);
        property FreeOnTerminate: Boolean read FFree write SetFree;
      end;
      TJob = class(TThread)
      private
        FPost: TPost;
        FCount: Int;
      protected
        procedure Execute; override;
      public
        constructor Create(APost: TPost);
      end;
    procedure TThread.SetFree(AValue: Boolean); begin FFree := AValue; end;
    procedure TThread.Execute; begin end;
    constructor TThread.Create(ASuspended: Boolean); begin end;
    constructor TJob.Create(APost: TPost);
    begin
      FPost := APost;

    ''';

function ThreadWarned(const AWarnings: string): Boolean;
begin
  Result := Pos('holds the thread', AWarnings) >= 0;
end;

function ThreadSrc(const ACtor, ABody: string): string;
begin
  Result := WarnThreadHead + ACtor + ' inherited Create(False); end;' + #10 +
    'procedure TJob.Execute; var Job: TJob; N: Int; begin ' + ABody +
    ' end; begin end.';
end;

procedure TAnonMethodTests.TestWarn_ThreadClosureHoldsTheThread;
var
  W: string;
begin
  W := SemanticWarnings(ThreadSrc('',
    'Job := Self; FPost(procedure begin Job.FCount := 1; end);'));
  AssertTrue('through a local assigned Self: ' + W, ThreadWarned(W));
  AssertTrue('names the local', Pos('''Job''', W) >= 0);
  AssertTrue('names the remedy', Pos('FreeOnTerminate', W) >= 0);

  W := SemanticWarnings(ThreadSrc('',
    'FPost(procedure begin FCount := 1; end);'));
  AssertTrue('through Self: ' + W, ThreadWarned(W));

  W := SemanticWarnings(ThreadSrc('FreeOnTerminate := True;',
    'Job := Self; FPost(procedure begin Job.FCount := 1; end);'));
  AssertFalse('FreeOnTerminate set: ' + W, ThreadWarned(W));

  W := SemanticWarnings(ThreadSrc('',
    'FPost(procedure [Weak Self] begin if Self <> nil then Self.FCount := 1; end);'));
  AssertFalse('[Weak Self]: ' + W, ThreadWarned(W));

  W := SemanticWarnings(ThreadSrc('',
    'N := FCount; FPost(procedure begin N := N + 1; end);'));
  AssertFalse('a copy, not the thread: ' + W, ThreadWarned(W));

  W := SemanticWarnings('''
    program P;
    type
      TProc = reference to procedure;
      TThing = class
        FCount: Int;
        FDone: TProc;
        procedure Go;
      end;
    procedure TThing.Go;
    begin
      FDone := procedure begin FCount := 1; end;
    end;
    begin end.
    ''');
  AssertFalse('not a thread: ' + W, ThreadWarned(W));
end;

const
  WarnLoopHead = '''
    program P;
    type
      TProc = reference to procedure;
      TItems = array of Int;
    var
      A: array[0..2] of TProc;
    procedure Fill(const AItems: TItems);
    var
      I, N, Total, X: Int;
      S: string;
    begin
      Total := 0;

    ''';
  WarnLoopTail = ' end; begin end.';

function LoopCaptureWarned(const AWarnings, AName: string): Boolean;
begin
  Result := Pos('closure captures ''' + AName + ''', which every iteration',
    AWarnings) >= 0;
end;

procedure TAnonMethodTests.TestWarn_ClosureInLoop_CapturesSharedVariable;
var
  W: string;
begin
  W := SemanticWarnings(WarnLoopHead +
    'for I := 0 to 2 do A[I] := procedure begin WriteLn(I) end;' +
    WarnLoopTail);
  AssertTrue('for: the loop variable', LoopCaptureWarned(W, 'I'));
  AssertTrue('names the remedy', Pos('block-scoped ''var''', W) >= 0);

  W := SemanticWarnings(WarnLoopHead +
    'for I := 0 to 2 do begin S := ''x''; ' +
    'A[I] := procedure begin WriteLn(S) end end;' + WarnLoopTail);
  AssertTrue('a local assigned in the body', LoopCaptureWarned(W, 'S'));
  AssertFalse('not the loop variable it does not use',
    LoopCaptureWarned(W, 'I'));

  W := SemanticWarnings(WarnLoopHead +
    'for X in AItems do A[0] := procedure begin WriteLn(X) end;' +
    WarnLoopTail);
  AssertTrue('for-in: the loop variable', LoopCaptureWarned(W, 'X'));

  W := SemanticWarnings(WarnLoopHead +
    'N := 0; while N < 3 do begin N := N + 1; ' +
    'A[0] := procedure begin WriteLn(N) end end;' + WarnLoopTail);
  AssertTrue('while: a local assigned in the body', LoopCaptureWarned(W, 'N'));

  W := SemanticWarnings(WarnLoopHead +
    'N := 0; repeat N := N + 1; ' +
    'A[0] := procedure begin WriteLn(N) end until N >= 3;' + WarnLoopTail);
  AssertTrue('repeat: a local assigned in the body', LoopCaptureWarned(W, 'N'));

  W := SemanticWarnings(WarnLoopHead +
    'for I := 0 to 2 do for N := 0 to 2 do ' +
    'A[N] := procedure begin WriteLn(I) end;' + WarnLoopTail);
  AssertTrue('an outer loop''s variable from an inner loop',
    LoopCaptureWarned(W, 'I'));
end;

procedure TAnonMethodTests.TestWarn_ClosureInLoop_BlockVarAndUntouched_NoWarning;
var
  W: string;
begin
  W := SemanticWarnings(WarnLoopHead +
    'for I := 0 to 2 do begin var Snap: Int := I; ' +
    'A[I] := procedure begin WriteLn(Snap) end end;' + WarnLoopTail);
  AssertEquals('a block-scoped copy is per iteration', '', W);

  W := SemanticWarnings(WarnLoopHead +
    'for I := 0 to 2 do A[0] := procedure begin WriteLn(Total) end;' +
    WarnLoopTail);
  AssertEquals('a variable the loop does not assign', '', W);

  W := SemanticWarnings(WarnLoopHead +
    'for I := 0 to 2 do N := I; ' +
    'A[0] := procedure begin WriteLn(I + N) end;' + WarnLoopTail);
  AssertEquals('a closure made after the loop', '', W);
end;

procedure TAnonMethodTests.TestCodegen_CapturedRecordParam_FieldReadInOwner;
const
  Src = '''
    program Prg;
    type
      TRec = record Tag: string; K: Int32; end;
      TProcRef = reference to procedure;
    procedure Touch(R: TRec);
    var F: TProcRef;
    begin
      WriteLn(R.K);
      F := procedure begin WriteLn(R.Tag); end;
      F();
    end;
    var R: TRec;
    begin
      R.K := 5;
      Touch(R);
    end.
    ''';
begin
  AssertEquals('R.K is read at offset 8 of the env copy, one load deep', '',
    AsmMissing(Src,
      '(%rbp), %rcx'#10#9'movslq 8(%rcx), %rax',
      #9'add x9, x9, #8'#10#9'mov x0, x9'#10#9'ldrsw x0, [x0]'));
end;

procedure TAnonMethodTests.TestSemantic_StaticMethodClosure_BareStaticCall;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program Prg;
    type
      TProc = reference to procedure();
      TU = class
        static procedure Say(const S: string);
        static procedure Run();
      end;
    static procedure TU.Say(const S: string); begin WriteLn(S) end;
    static procedure TU.Run();
    var P: TProc;
    begin
      P := procedure() begin Say('closure') end;
      P()
    end;
    begin TU.Run() end.
    ''');
  AssertEquals('bare static call accepted', '', Msg);
  Msg := SemanticError('''
    program Prg;
    type
      TProc = reference to procedure();
      TU = class
        procedure Inst();
        static procedure Run();
      end;
    procedure TU.Inst(); begin end;
    static procedure TU.Run();
    var P: TProc;
    begin
      P := procedure() begin Inst() end
    end;
    begin end.
    ''');
  AssertTrue('instance method refused: ' + Msg,
    Pos('is an instance method', Msg) >= 0);
end;

initialization
  RegisterTest(TAnonMethodTests);

end.
