{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.overload;

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TOverloadTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
  published
    { overloads of a routine nested in a routine get distinct symbols
      (with the signature, as at top level), and each call reaches the one
      its arguments fit; both were given 'Outer_Show', a duplicate label
      (GH #274) }
    procedure TestCodegen_NestedOverloads_DistinctSymbols;
    { a call to a nested routine has its value arguments checked: a string
      passed for an Int parameter was accepted, and the callee read the
      string's address (GH #274) }
    procedure TestSemantic_NestedRoutine_ArgumentTypeChecked;
    { an anonymous method's body sees a nested overload set whole: only the
      first overload of the name was recorded for its thunk, so P('s') was
      matched against P(Int) alone }
    procedure TestSemantic_AnonMethod_CallsNestedOverload;
    { a nested overload's forward declaration pairs with the body of its
      own signature, not merely the next body of its name }
    procedure TestSemantic_NestedOverload_ForwardPairsBySignature;
    { a nested FUNCTION call has its value arguments checked, and takes a
      '->' argument, as a nested procedure call does }
    procedure TestSemantic_NestedFunction_ArgumentsCheckedAndArrow;
    { a float argument never converts to an integer formal (Trunc / Round are
      explicit), and Int64 / UInt64 need a cast -- for procedures, functions and
      methods alike; the message names the argument and both types }
    procedure TestSem_FloatArgForIntegerParam_Rejected;
    { overloads whose parameter types differ only by an alias of the same type
      (Int64 / Int) are one signature: rejected at the second
      declaration, naming both spellings, instead of reaching the assembler
      as a duplicate label -- standalone, method, unit interface (both
      analysis paths) and unit implementation-only alike }
    procedure TestSem_AliasDuplicateOverload_Standalone_Rejected;
    procedure TestSem_AliasDuplicateOverload_Method_Rejected;
    procedure TestSem_AliasDuplicateOverload_UnitInterface_Rejected;
    procedure TestSem_AliasDuplicateOverload_UnitImplOnly_Rejected;
    { a unit's interface overloads still pair with implementation bodies that
      omit the directive, and an alias spelling in the body matches }
    procedure TestSem_UnitOverloads_PairWithBodies;
    { a procedure and a function may share an overload set, declared in
      either order: a call in an expression is the function its arguments
      fit, and an expression whose arguments fit only the procedure is
      rejected -- standalone, nested and method sets alike
      (BUG-20261128-mixed-overload-proc-func) }
    procedure TestSem_MixedProcFuncOverloads_Standalone_EitherOrder;
    procedure TestSem_MixedProcFuncOverloads_Nested_EitherOrder;
    procedure TestSem_MixedProcFuncOverloads_Method_EitherOrder;
    procedure TestSem_MixedProcFuncOverloads_ProcInExpression_Rejected;
    { array and metaclass parameter types spell their shape in the mangled
      signature, so overloads on distinct ones get distinct, label-safe
      labels on both ISAs (they all mangled to '?' and collided); two
      declared names of one array shape are one type and are rejected }
    procedure TestAsm_ArrayAndMetaclassOverloads_DistinctLabels;
    { in a program, an overloaded forward pairs with its body of the same
      signature -- calls resolve, and each overload is emitted once }
    procedure TestSem_ProgramOverloadForward_PairsWithBody;
    { a narrow integer argument picks the CLOSEST wider overload instead of
      reporting the widenings as equally good (FPC and Delphi agree): routines
      and methods alike; an equidistant pair is still ambiguous }
    procedure TestSem_NarrowArg_PicksClosestWidening;
    { `inherited M(args)`, a statement or a value, binds the parent's
      overload the arguments fit, with its defaults, and rejects arguments
      none fits: it bound the first one declared }
    procedure TestSem_InheritedCall_ResolvesOverload;
    { an error in an `as` cast names its line: it was reported at line 0 }
    procedure TestSem_AsCastError_HasItsPosition;
    { an override that differs from the virtual method it names only in the
      `overload` directive is rejected with what to write (ADR-0041),
      whichever of the two lacks it }
    procedure TestSem_OverrideOverloadMismatch_NamesTheDirective;
    { GH #268: an enum argument against Int32/Int64 overloads picks Int32 }
    procedure TestSem_EnumArg_PicksInt32OverInt64;
    { an integer argument to F(Float32) / F(Float64) picks Float64, which
      holds it exactly, for every integer kind and for a constant; a
      Float32 argument still picks Float32 (GH #266) }
    procedure TestSem_IntArg_PicksFloat64OverFloat32;
    { a narrowing conversion is chosen only when no candidate holds the
      argument: a mixed Int32/Int64 call picks the Int64 candidate, a mixed
      Float32/Float64 call the Float64 one, and a call that needs a
      narrowing in every candidate resolves to the smallest loss }
    procedure TestSem_Narrowing_NeverBeatsAWideningCandidate;
    { Phase A — arity-distinct standalone overloading }

    { Parser: 'overload' directive sets the IsOverload flag on TMethodDecl }
    procedure TestParse_OverloadDirective_SetsFlag;

    { Semantic: two same-named procs with 'overload' both keep their decls }
    procedure TestSemantic_TwoArities_BothRegistered;

    { Semantic: duplicate name without 'overload' is rejected }
    procedure TestSemantic_DuplicateWithoutOverload_RaisesError;

    { Semantic: mixing 'overload' with non-'overload' is rejected }
    procedure TestSemantic_MixingOverloadAndPlain_RaisesError;

    { Semantic: call site with no matching arity raises error }
    procedure TestSemantic_NoMatchingArity_RaisesError;

    { Codegen: each overload gets a distinct mangled QBE name }

    { Codegen: call sites resolve to the correct mangled name based on arg count }

    { Phase B — type-distinct resolution }

    { Two same-arity overloads distinguished only by parameter type }
    procedure TestSemantic_TypeDistinct_BothRegistered;

    { Codegen: per-type mangled names use the type-code scheme }

    { Resolution: exact-type match preferred over widening (Integer
      argument selects Integer overload, not Double overload) }

    { Resolution: when no exact match, widening is taken (Integer argument
      selects Double overload when no Integer overload exists) }

    { Two same-arity overloads where the argument is an exact match for
      neither but a widening match for both — must be flagged ambiguous }
    procedure TestSemantic_AmbiguousOverload_RaisesError;

    { Phase C — class method overloading }

    { Two methods sharing a name but distinguished by parameter type }
    procedure TestSemantic_ClassOverload_BothRegistered;

    { Class method dup without 'overload' rejected }
    procedure TestSemantic_ClassDupNoOverload_RaisesError;

    { virtual + overload base; override + overload descendant }

    { Overload resolution in implicit-self expression context: a 3-arg call
      to a method that has a 3-param and a 4-param (open-array) overload
      must resolve to the 3-param overload, not fail with arity mismatch. }

    { Constructor call site must use overload resolution.  When a class
      declares two same-named constructors and the higher-arity overload
      is indexed first, FindMethodDecl alone would pick it and then
      AppendDefaultArgs would fail on the unfilled parameter that has no
      default. }
    procedure TestSemantic_ConstructorOverload_PicksCorrectArity;
    { a program's own routine shadows a used unit's routine of the same
      name, and a unit-qualified call still reaches the unit's: the bare
      call targets the program's label, the qualified one the unit's (it
      was "Duplicate identifier", then -- once defined -- "Ambiguous
      overload", and a qualified call lost its qualifier) }
    procedure TestCodegen_ProgramRoutineShadowsUnit_QualifiedReachesUnit;
    { a unit-qualified call reaches the unit's routine past a LOCAL of the
      same name too: the local variable was taken for the callee ("'Twice'
      is not a function"), and a local procedural variable was called in
      the routine's place }
    procedure TestCodegen_QualifiedCall_PastSameNamedLocal;
    { a unit-qualified assignment in a method writes the unit's variable
      past a field of the same name; it wrote the field }
    procedure TestCodegen_QualifiedAssignment_PastSameNamedField;
    { a unit qualifies its own routines with its own name, so a method
      reaches the unit's routine past a field and a method of the same name
      (BUG-20261214-own-unit-qualifier: "Undeclared identifier 'UA'") }
    procedure TestCodegen_UnitQualifiesOwnRoutine_PastMembers;
  end;

implementation

procedure TOverloadTests.TestCodegen_ProgramRoutineShadowsUnit_QualifiedReachesUnit;
const
  USrc = '''
    unit UA;
    interface
    function Foo(): Int;
    procedure Bar(N: Int);
    implementation
    function Foo(): Int; begin Result := 1 end;
    procedure Bar(N: Int); begin end;
    end.
    ''';
  PSrc = '''
    program P;
    uses UA;
    var N: Int;
    function Foo(): Int; begin Result := 2 end;
    procedure Bar(N: Int); begin end;
    begin
      N := Foo() + UA.Foo();
      Bar(N); UA.Bar(N)
    end.
    ''';
var
  X, A: string;
begin
  X := GenAsmWithUnit(USrc, PSrc, TargetX86_64);
  A := GenAsmWithUnit(USrc, PSrc, TargetArm64);
  AssertTrue('x86-64 bare call', Pos(#9'callq Foo' + #10, X) >= 0);
  AssertTrue('x86-64 qualified call', Pos(#9'callq UA.0.Foo' + #10, X) >= 0);
  AssertTrue('x86-64 bare proc', Pos(#9'callq Bar' + #10, X) >= 0);
  AssertTrue('x86-64 qualified proc', Pos(#9'callq UA.0.Bar' + #10, X) >= 0);
  AssertTrue('arm64 bare call', Pos(#9'bl _Foo' + #10, A) >= 0);
  AssertTrue('arm64 qualified call', Pos(#9'bl _UA.0.Foo' + #10, A) >= 0);
  AssertTrue('arm64 bare proc', Pos(#9'bl _Bar' + #10, A) >= 0);
  AssertTrue('arm64 qualified proc', Pos(#9'bl _UA.0.Bar' + #10, A) >= 0);
end;

procedure TOverloadTests.TestCodegen_QualifiedCall_PastSameNamedLocal;
const
  USrc = '''
    unit UA;
    interface
    function Twice(X: Int): Int;
    procedure Bump(var N: Int);
    implementation
    function Twice(X: Int): Int; begin Result := X * 2 end;
    procedure Bump(var N: Int); begin N := N + 1 end;
    end.
    ''';
  PSrc = '''
    program P;
    uses UA;
    type
      TFn = function(X: Int): Int;
    function Neg(X: Int): Int; begin Result := -X end;
    function Loc(X: Int): Int;
    var
      Twice: Int;
      Bump: Int;
    begin
      Twice := 1;
      Bump := 0;
      UA.Bump(Bump);
      Result := UA.Twice(X) + Twice + Bump
    end;
    function Loc2(X: Int): Int;
    var
      Twice: TFn;
    begin
      Twice := @Neg;
      Result := UA.Twice(X) + Twice(X)
    end;
    begin
      WriteLn(Loc(3) + Loc2(3))
    end.
    ''';
var
  X, A: string;
begin
  X := GenAsmWithUnit(USrc, PSrc, TargetX86_64);
  A := GenAsmWithUnit(USrc, PSrc, TargetArm64);
  AssertTrue('x86-64 qualified call', Pos(#9'callq UA.0.Twice' + #10, X) >= 0);
  AssertTrue('x86-64 qualified proc', Pos(#9'callq UA.0.Bump' + #10, X) >= 0);
  AssertTrue('arm64 qualified call', Pos(#9'bl _UA.0.Twice' + #10, A) >= 0);
  AssertTrue('arm64 qualified proc', Pos(#9'bl _UA.0.Bump' + #10, A) >= 0);
end;

procedure TOverloadTests.TestCodegen_QualifiedAssignment_PastSameNamedField;
const
  USrc = '''
    unit ug;
    interface
    var
      GV: Int;
    implementation
    end.
    ''';
  PSrc = '''
    program P;
    uses ug;
    type
      TC = class
        GV: Int;
        procedure Run();
      end;
    procedure TC.Run();
    begin
      ug.GV := 50
    end;
    begin
      TC.Create().Run()
    end.
    ''';
var
  X, A: string;
begin
  X := GenAsmWithUnit(USrc, PSrc, TargetX86_64);
  A := GenAsmWithUnit(USrc, PSrc, TargetArm64);
  AssertTrue('x86-64 stores to the unit variable',
    Pos(#9'movq %rax, ug.0.GV(%rip)' + #10, X) >= 0);
  AssertTrue('arm64 stores to the unit variable',
    Pos(#9'str x0, [x9, _g.ug.0.GV@PAGEOFF]' + #10, A) >= 0);
end;

procedure TOverloadTests.TestCodegen_UnitQualifiesOwnRoutine_PastMembers;
const
  USrc = '''
    unit UA;
    interface
    type
      TV = class
        CheckHost: Boolean;
        function Twice(const S: string): string;
        function Run(const S: string): string;
      end;
    function Twice(const S: string): string;
    function CheckHost(const S: string): string;
    implementation
    function Twice(const S: string): string; begin Result := S + S end;
    function CheckHost(const S: string): string; begin Result := S + '?' end;
    function TV.Twice(const S: string): string; begin Result := '' end;
    function TV.Run(const S: string): string;
    begin
      if CheckHost then
        Result := UA.CheckHost(S)
      else
        Result := ua.Twice(S)
    end;
    end.
    ''';
  PSrc = '''
    program P;
    uses UA;
    begin
      WriteLn(TV.Create().Run('a'))
    end.
    ''';
var
  X, A: string;
begin
  X := GenAsmWithUnit(USrc, PSrc, TargetX86_64);
  A := GenAsmWithUnit(USrc, PSrc, TargetArm64);
  AssertTrue('x86-64 the unit routine past a field',
    Pos(#9'callq UA.0.CheckHost' + #10, X) >= 0);
  AssertTrue('x86-64 the unit routine past a method',
    Pos(#9'callq UA.0.Twice' + #10, X) >= 0);
  AssertTrue('arm64 the unit routine past a field',
    Pos(#9'bl _UA.0.CheckHost' + #10, A) >= 0);
  AssertTrue('arm64 the unit routine past a method',
    Pos(#9'bl _UA.0.Twice' + #10, A) >= 0);
  AssertTrue('x86-64 never calls the method TV.Twice',
    Pos(#9'callq TV..Twice' + #10, X) < 0);
  AssertTrue('arm64 never calls the method TV.Twice',
    Pos(#9'bl _TV..Twice' + #10, A) < 0);
end;

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TOverloadTests.ParseSrc(const ASrc: string): TProgram;
var
  L: TLexer;
  P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free();
    L.Free();
  end;
end;

function TOverloadTests.AnalyseSrc(const ASrc: string): TProgram;
var
  A: TSemanticAnalyser;
begin
  Result := ParseSrc(ASrc);
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Result);
  finally
    A.Free();
  end;
end;

procedure TOverloadTests.AnalyseExpectError(const ASrc: string);
var
  Prog: TProgram;
begin
  try
    Prog := AnalyseSrc(ASrc);
    Prog.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do ;
  end;
end;

{ ------------------------------------------------------------------ }
{ Shared sources                                                      }
{ ------------------------------------------------------------------ }

const
  SrcTwoArities =
    '''
        program P;
        procedure Greet; overload;
        begin
          WriteLn('hello')
        end;
        procedure Greet(N: Int); overload;
        begin
          WriteLn(N)
        end;
        begin
          Greet();
          Greet(42)
        end.
        ''';

  SrcDupNoOverload =
    '''
        program P;
        procedure Greet;
        begin
        end;
        procedure Greet(N: Int);
        begin
        end;
        begin
        end.
        ''';

  SrcMixedOverloadFlag =
    '''
        program P;
        procedure Greet; overload;
        begin
        end;
        procedure Greet(N: Int);
        begin
        end;
        begin
        end.
        ''';

  SrcNoMatchingArity =
    '''
        program P;
        procedure Greet; overload;
        begin
        end;
        procedure Greet(N: Int); overload;
        begin
        end;
        begin
          Greet(1, 2)
        end.
        ''';

  SrcTypeDistinct =
    '''
        program P;
        procedure Show(N: Int); overload;
        begin
          WriteLn(N)
        end;
        procedure Show(S: string); overload;
        begin
          WriteLn(S)
        end;
        begin
          Show(42);
          Show('hi')
        end.
        ''';

  SrcClassOverload =
    '''
        program P;
        type
          TFoo = class
            procedure Show(N: Int); overload;
            procedure Show(S: string); overload;
          end;
          procedure TFoo.Show(N: Int); overload;
          begin WriteLn(N) end;
          procedure TFoo.Show(S: string); overload;
          begin WriteLn(S) end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          F.Show(42);
          F.Show('hi')
        end.
        ''';

  SrcClassDupNoOverload =
    '''
        program P;
        type
          TFoo = class
            procedure Show(N: Int);
            procedure Show(S: string);
          end;
          procedure TFoo.Show(N: Int);
          begin end;
          procedure TFoo.Show(S: string);
          begin end;
        begin end.
        ''';

  { Two same-arity overloads — Double + Single — both reachable from an
    integer literal only by widening, with equal score → ambiguous. }
  { Constructor overload where the 2-arg variant is declared first — so
    FindMethodDecl would return it for the 1-arg call site.  Without
    overload resolution at the constructor call, AppendDefaultArgs would
    fail because parameter B of the 2-arg Create has no default. }
  SrcCtorOverload =
    '''
        program P;
        type
          TFoo = class
            constructor Create(A: Int; B: Int); overload;
            constructor Create(A: Int); overload;
          end;
          constructor TFoo.Create(A: Int; B: Int);
          begin end;
          constructor TFoo.Create(A: Int);
          begin end;
        var F: TFoo;
        begin
          F := TFoo.Create(42);
          F.Free()
        end.
        ''';

  { each candidate widens exactly one Int32 argument to Int64, so the two
    cost the same and neither is closer }
  SrcAmbiguousOverload =
    'program P;'                                            + LineEnding +
    'var I: Int32;'                                         + LineEnding +
    'procedure F(A: Int64; B: Int32); overload;'             + LineEnding +
    'begin'                                                 + LineEnding +
    'end;'                                                  + LineEnding +
    'procedure F(A: Int32; B: Int64); overload;'             + LineEnding +
    'begin'                                                 + LineEnding +
    'end;'                                                  + LineEnding +
    'begin'                                                 + LineEnding +
    '  F(I, I)'                                             + LineEnding +
    'end.';

{ ------------------------------------------------------------------ }
{ Tests                                                               }
{ ------------------------------------------------------------------ }

procedure TOverloadTests.TestParse_OverloadDirective_SetsFlag;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcTwoArities);
  try
    AssertEquals('two procs parsed', 2, Prog.Block.ProcDecls.Count);
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertTrue('first proc has IsOverload=True', MD.IsOverload);
    MD := TMethodDecl(Prog.Block.ProcDecls[1]);
    AssertTrue('second proc has IsOverload=True', MD.IsOverload);
  finally
    Prog.Free();
  end;
end;

procedure TOverloadTests.TestSemantic_TwoArities_BothRegistered;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(SrcTwoArities);
  try
    AssertEquals('both proc decls survive', 2, Prog.Block.ProcDecls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TOverloadTests.TestSemantic_DuplicateWithoutOverload_RaisesError;
begin
  AnalyseExpectError(SrcDupNoOverload);
end;

procedure TOverloadTests.TestSemantic_MixingOverloadAndPlain_RaisesError;
begin
  AnalyseExpectError(SrcMixedOverloadFlag);
end;

procedure TOverloadTests.TestSemantic_NoMatchingArity_RaisesError;
begin
  AnalyseExpectError(SrcNoMatchingArity);
end;

{ ------------------------------------------------------------------ }
{ Phase B — type-distinct resolution                                  }
{ ------------------------------------------------------------------ }

procedure TOverloadTests.TestSemantic_TypeDistinct_BothRegistered;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(SrcTypeDistinct);
  try
    AssertEquals('both proc decls survive', 2, Prog.Block.ProcDecls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TOverloadTests.TestSemantic_AmbiguousOverload_RaisesError;
begin
  AnalyseExpectError(SrcAmbiguousOverload);
end;

{ ------------------------------------------------------------------ }
{ Phase C — class method overloading                                  }
{ ------------------------------------------------------------------ }

procedure TOverloadTests.TestSemantic_ClassOverload_BothRegistered;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  Prog := AnalyseSrc(SrcClassOverload);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('TFoo has two Show methods', 2, CD.Methods.Count);
  finally
    Prog.Free();
  end;
end;

procedure TOverloadTests.TestSemantic_ClassDupNoOverload_RaisesError;
begin
  AnalyseExpectError(SrcClassDupNoOverload);
end;

procedure TOverloadTests.TestSemantic_ConstructorOverload_PicksCorrectArity;
var
  Prog: TProgram;
begin
  { Must analyse without error.  Previously raised:
    "No default value for parameter 'B' of 'Create'" because the
    constructor call site used FindMethodDecl, which picked the 2-arg
    overload (indexed first) and then failed to fill parameter B. }
  Prog := AnalyseSrc(SrcCtorOverload);
  Prog.Free();
end;

procedure TOverloadTests.TestSem_FloatArgForIntegerParam_Rejected;
const
  Head = '''
      program P;
      type
        TO1 = class
          procedure M(X: Int32);
        end;
      procedure TO1.M(X: Int32);
      begin
      end;
      procedure P1(X: Int32);
      begin
      end;
      function F1(X: Int64): Int64;
      begin
        Result := X
      end;
      procedure U1(X: UInt64);
      begin
      end;
      var D: Float64; I: Int64; O: TO1;
      begin
      ''';
begin
  AssertEquals('procedure', 0,
    Pos('Type mismatch in argument 1 of ''P1'': expected ''Int32'' but got ''Float64''',
      SemanticError(Head + 'P1(D) end.')));
  AssertTrue('float literal',
    Pos('argument 1 of ''P1''', SemanticError(Head + 'P1(2.5) end.')) >= 0);
  AssertTrue('function',
    Pos('argument 1 of ''F1''', SemanticError(Head + 'I := F1(D) end.')) >= 0);
  AssertTrue('method',
    Pos('argument 1 of ''TO1.M''', SemanticError(Head + 'O.M(D) end.')) >= 0);
  AssertTrue('Int64 for UInt64',
    Pos('argument 1 of ''U1''', SemanticError(Head + 'U1(I) end.')) >= 0);
  AssertEquals('Int32 widens to Int64 and Float64 still', '',
    SemanticError(Head + 'I := F1(3); D := 1 end.'));
end;

const
  AliasDupMsg = 'has the same parameter signature as the declaration at line';
  AliasDupPair = '''Int'' and ''Int64'' are the same type';

{ The semantic error raised while analysing AUnitSrc -- through AnalyseUnit
  (separate compilation) when AForExport is False, else through
  AnalyseUnitForExport ahead of a trivial program -- or '' when none. }
function UnitSemanticError(const AUnitSrc: string; AForExport: Boolean): string;
begin
  Result := '';
  try
    if AForExport then
      GenAsmWithUnit(AUnitSrc, 'program p; uses ua; begin end.', TargetX86_64)
    else
      GenUnitAsm(AUnitSrc, TargetX86_64);
  except
    on E: ESemanticError do
      Result := E.Message;
  end;
end;

procedure TOverloadTests.TestSem_AliasDuplicateOverload_Standalone_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program p;
    procedure F(X: Int64); overload; begin end;
    procedure F(X: Int); overload; begin end;
    begin
    end.
    ''');
  AssertTrue('duplicate signature reported: ' + Msg, Pos(AliasDupMsg, Msg) >= 0);
  AssertTrue('alias pair named: ' + Msg, Pos(AliasDupPair, Msg) >= 0);
  AssertTrue('reported at the second declaration: ' + Msg,
    Pos('line 3', Msg) >= 0);
end;

procedure TOverloadTests.TestSem_AliasDuplicateOverload_Method_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program p;
    type
      TC = class
        procedure F(X: Int64); overload;
        procedure F(X: Int); overload;
      end;
    procedure TC.F(X: UInt32);
    begin
    end;
    begin
    end.
    ''');
  AssertTrue('duplicate signature reported: ' + Msg, Pos(AliasDupMsg, Msg) >= 0);
  AssertTrue('alias pair named: ' + Msg, Pos(AliasDupPair, Msg) >= 0);
  AssertTrue('qualified name: ' + Msg, Pos('''TC.F''', Msg) >= 0);
end;

procedure TOverloadTests.TestSem_AliasDuplicateOverload_UnitInterface_Rejected;
const
  Src = '''
    unit ua;
    interface
    procedure F(X: Int64); overload;
    procedure F(X: Int); overload;
    implementation
    procedure F(X: UInt32);
    begin
    end;
    end.
    ''';
var
  Msg: string;
begin
  Msg := UnitSemanticError(Src, False);
  AssertTrue('AnalyseUnit: ' + Msg, Pos(AliasDupMsg, Msg) >= 0);
  AssertTrue('AnalyseUnit pair: ' + Msg, Pos(AliasDupPair, Msg) >= 0);
  Msg := UnitSemanticError(Src, True);
  AssertTrue('AnalyseUnitForExport: ' + Msg, Pos(AliasDupMsg, Msg) >= 0);
  AssertTrue('AnalyseUnitForExport pair: ' + Msg, Pos(AliasDupPair, Msg) >= 0);
end;

procedure TOverloadTests.TestSem_AliasDuplicateOverload_UnitImplOnly_Rejected;
const
  Src = '''
    unit ua;
    interface
    implementation
    procedure F(X: UInt32); overload;
    begin
    end;
    procedure F(X: UInt32); overload;
    begin
    end;
    end.
    ''';
var
  Msg: string;
begin
  Msg := UnitSemanticError(Src, False);
  AssertTrue('AnalyseUnit: ' + Msg, Pos(AliasDupMsg, Msg) >= 0);
  Msg := UnitSemanticError(Src, True);
  AssertTrue('AnalyseUnitForExport: ' + Msg, Pos(AliasDupMsg, Msg) >= 0);
end;

procedure TOverloadTests.TestSem_MixedProcFuncOverloads_Standalone_EitherOrder;
const
  FuncFirst = '''
    program p;
    function ReadLine(out S: string): Boolean; overload;
    begin
      S := 'x';
      Result := False
    end;
    procedure ReadLine(); overload;
    begin
    end;
    var L: string;
    begin
      while ReadLine(L) do
        ReadLine()
    end.
    ''';
  ProcFirst = '''
    program p;
    procedure ReadLine(); overload;
    begin
    end;
    function ReadLine(out S: string): Boolean; overload;
    begin
      S := 'x';
      Result := False
    end;
    var L: string;
    begin
      while ReadLine(L) do
        ReadLine()
    end.
    ''';
begin
  AssertEquals('function declared first', '', SemanticError(FuncFirst));
  AssertEquals('procedure declared first', '', SemanticError(ProcFirst));
end;

procedure TOverloadTests.TestSem_MixedProcFuncOverloads_Nested_EitherOrder;
const
  FuncFirst = '''
    program p;
    procedure Outer();
    var L: string;
      function ReadLine(out S: string): Boolean; overload;
      begin
        S := 'x';
        Result := False
      end;
      procedure ReadLine(); overload;
      begin
      end;
    begin
      while ReadLine(L) do
        ReadLine()
    end;
    begin
      Outer()
    end.
    ''';
  ProcFirst = '''
    program p;
    procedure Outer();
    var L: string;
      procedure ReadLine(); overload;
      begin
      end;
      function ReadLine(out S: string): Boolean; overload;
      begin
        S := 'x';
        Result := False
      end;
    begin
      while ReadLine(L) do
        ReadLine()
    end;
    begin
      Outer()
    end.
    ''';
begin
  AssertEquals('function declared first', '', SemanticError(FuncFirst));
  AssertEquals('procedure declared first', '', SemanticError(ProcFirst));
end;

procedure TOverloadTests.TestSem_MixedProcFuncOverloads_Method_EitherOrder;
const
  ProcFirst = '''
    program p;
    type
      TR = class
        procedure ReadLine(); overload;
        function ReadLine(out S: string): Boolean; overload;
        procedure Run();
      end;
    procedure TR.ReadLine();
    begin
    end;
    function TR.ReadLine(out S: string): Boolean;
    begin
      S := 'x';
      Result := False
    end;
    procedure TR.Run();
    var L: string;
    begin
      while ReadLine(L) do
        ReadLine()
    end;
    var R: TR; L: string;
    begin
      R := TR.Create();
      while R.ReadLine(L) do
        R.ReadLine()
    end.
    ''';
  FuncFirst = '''
    program p;
    type
      TR = class
        function ReadLine(out S: string): Boolean; overload;
        procedure ReadLine(); overload;
        procedure Run();
      end;
    function TR.ReadLine(out S: string): Boolean;
    begin
      S := 'x';
      Result := False
    end;
    procedure TR.ReadLine();
    begin
    end;
    procedure TR.Run();
    var L: string;
    begin
      while ReadLine(L) do
        ReadLine()
    end;
    var R: TR; L: string;
    begin
      R := TR.Create();
      while R.ReadLine(L) do
        R.ReadLine()
    end.
    ''';
begin
  AssertEquals('procedure declared first', '', SemanticError(ProcFirst));
  AssertEquals('function declared first', '', SemanticError(FuncFirst));
end;

procedure TOverloadTests.TestSem_MixedProcFuncOverloads_ProcInExpression_Rejected;
const
  Standalone = '''
    program p;
    function ReadLine(out S: string): Boolean; overload;
    begin
      S := 'x';
      Result := False
    end;
    procedure ReadLine(); overload;
    begin
    end;
    var B: Boolean;
    begin
      B := ReadLine()
    end.
    ''';
  Nested = '''
    program p;
    procedure Outer();
    var B: Boolean;
      function ReadLine(out S: string): Boolean; overload;
      begin
        S := 'x';
        Result := False
      end;
      procedure ReadLine(); overload;
      begin
      end;
    begin
      B := ReadLine()
    end;
    begin
      Outer()
    end.
    ''';
var
  Msg: string;
begin
  Msg := SemanticError(Standalone);
  AssertTrue('standalone: ' + Msg,
    Pos('''ReadLine'' is not a function', Msg) >= 0);
  Msg := SemanticError(Nested);
  AssertTrue('nested: ' + Msg,
    Pos('''ReadLine'' is not a function', Msg) >= 0);
end;

procedure TOverloadTests.TestSem_UnitOverloads_PairWithBodies;
const
  Src = '''
    unit ua;
    interface
    procedure F(X: UInt32); overload;
    procedure F(X: Int64); overload;
    implementation
    procedure F(X: UInt32);
    begin
    end;
    procedure F(X: Int64);
    begin
    end;
    end.
    ''';
begin
  AssertEquals('AnalyseUnit', '', UnitSemanticError(Src, False));
  AssertEquals('AnalyseUnitForExport', '', UnitSemanticError(Src, True));
end;

procedure TOverloadTests.TestAsm_ArrayAndMetaclassOverloads_DistinctLabels;
const
  Src = '''
    program p;
    type
      TInts = array of Int32;
      TStrs = array of string;
      TPair = array[0..1] of Int32;
      TTrio = array[0..2] of Int32;
      TA = class end;
      TAClass = class of TA;
    procedure F(const X: TInts); overload; begin end;
    procedure F(const X: TStrs); overload; begin end;
    procedure G(const X: TPair); overload; begin end;
    procedure G(const X: TTrio); overload; begin end;
    procedure H(X: TAClass); overload; begin end;
    procedure H(X: Int32); overload; begin end;
    begin
    end.
    ''';
var
  Text: string;
  Target: string;
  I: Int;
begin
  for I := 0 to 1 do
  begin
    if I = 0 then
      Target := TargetX86_64
    else
      Target := TargetArm64;
    Text := GenAsm(Src, Target);
    AssertTrue(Target + ' F(TInts)', Pos('F.5Yi:', Text) >= 0);
    AssertTrue(Target + ' F(TStrs)', Pos('F.5YS:', Text) >= 0);
    AssertTrue(Target + ' G(TPair)', Pos('G.5Z0_1_i:', Text) >= 0);
    AssertTrue(Target + ' G(TTrio)', Pos('G.5Z0_2_i:', Text) >= 0);
    AssertTrue(Target + ' H(TAClass)', Pos('H.5MKTA:', Text) >= 0);
    AssertTrue(Target + ' no unspellable code', Pos('.5?', Text) < 0);
  end;
  AssertTrue('one array shape under two names is one signature',
    Pos('has the same parameter signature', SemanticError('''
      program p;
      type
        TA = array of Int32;
        TB = array of Int32;
      procedure F(const X: TA); overload; begin end;
      procedure F(const X: TB); overload; begin end;
      begin
      end.
      ''')) >= 0);
end;

procedure TOverloadTests.TestSem_ProgramOverloadForward_PairsWithBody;
const
  Src = '''
    program p;
    procedure F(X: Int32); overload; forward;
    procedure F(const X: string); overload; forward;
    procedure G;
    begin
      F(1);
      F('a')
    end;
    procedure F(X: Int32); overload;
    begin
    end;
    procedure F(const X: string);
    begin
    end;
    begin
      G()
    end.
    ''';
var
  Text: string;
  Target: string;
  I: Int;
begin
  AssertEquals('calls resolve', '', SemanticError(Src));
  for I := 0 to 1 do
  begin
    if I = 0 then
      Target := TargetX86_64
    else
      Target := TargetArm64;
    Text := GenAsm(Src, Target);
    AssertTrue(Target + ' F(Int32) emitted', Pos('F.5i:', Text) >= 0);
    AssertTrue(Target + ' F(Int32) emitted once',
      Pos('F.5i:', Copy(Text, Pos('F.5i:', Text) + 1, MaxInt)) < 0);
    AssertTrue(Target + ' F(string) emitted', Pos('F.5S:', Text) >= 0);
  end;
end;

procedure TOverloadTests.TestSem_NarrowArg_PicksClosestWidening;
const
  Head = '''
    program p;
    procedure A(const M: string; X, Y: Int32); overload; begin end;
    procedure A(const M: string; X, Y: Int64); overload; begin end;
    procedure A(const M: string; X, Y: Float64); overload; begin end;
    type
      TC = class
        procedure B(X: Int64); overload;
        procedure B(X: Int32); overload;
      end;
    procedure TC.B(X: Int64); begin end;
    procedure TC.B(X: Int32); begin end;
    procedure W(X: UInt16); overload; begin end;
    procedure W(X: Int16); overload; begin end;
    procedure F(X: Float32); overload; begin end;
    procedure F(X: Float64); overload; begin end;
    var
      V8: Int8; VB: Byte; VS: Int16; VW: UInt16; VI: Int32; O: TC;
    begin
    ''';
begin
  AssertEquals('Int8 -> Int32', '', SemanticError(Head + 'A(''m'', 1, V8) end.'));
  AssertEquals('Byte -> Int32', '', SemanticError(Head + 'A(''m'', 1, VB) end.'));
  AssertEquals('Int16 -> Int32', '', SemanticError(Head + 'A(''m'', 1, VS) end.'));
  AssertEquals('UInt16 -> Int32', '', SemanticError(Head + 'A(''m'', VW, VW) end.'));
  AssertEquals('method: Byte -> Int32', '', SemanticError(Head + 'O.B(VB) end.'));
  AssertEquals('Byte -> UInt16 over Int16', '', SemanticError(Head + 'W(VB) end.'));
  { an integer reaches Float64 before Float32, which cannot hold every
    Int32 (GH #266) }
  AssertEquals('Int32 -> Float64 over Float32', '', SemanticError(Head + 'F(VI) end.'));
end;

procedure TOverloadTests.TestSem_EnumArg_PicksInt32OverInt64;
const
  { The Int32 overload returns a string and the Int64 one an Int32, so the
    assignment to S compiles only when the Int32 overload wins.  An enum is
    a 4-byte ordinal: Int32 holds it without widening, Int64 widens it. }
  Head = '''
    program p;
    type
      TColour = (clRed, clGreen, clBlue);
    function H(AValue: Int32): string; overload; begin Result := 'i32'; end;
    function H(AValue: Int64): Int32; overload; begin Result := 64; end;
    function H(AValue: Pointer): Int32; overload; begin Result := 0; end;
    function H(AValue: Boolean): Int32; overload; begin Result := 0; end;
    function H(AValue: Float64): Int32; overload; begin Result := 0; end;
    function H(const AValue: string): Int32; overload; begin Result := 0; end;
    function U(AValue: UInt32): Int32; overload; begin Result := 0; end;
    function U(AValue: Int32): string; overload; begin Result := 'i32'; end;
    var
      C: TColour;
      S: string;
    begin
      C := clGreen;
    ''';
begin
  AssertEquals('enum var -> Int32', '', SemanticError(Head + 'S := H(C); end.'));
  AssertEquals('enum member -> Int32', '', SemanticError(Head + 'S := H(clBlue); end.'));
  AssertEquals('enum -> Int32 over UInt32', '', SemanticError(Head + 'S := U(C); end.'));
end;

procedure TOverloadTests.TestSem_IntArg_PicksFloat64OverFloat32;
const
  { The Float64 overload returns a string and the Float32 one an Int32,
    so the assignment to S compiles only when Float64 wins. }
  Head = '''
    program p;
    function F(AValue: Float32): Int32; overload; begin Result := 32; end;
    function F(AValue: Float64): string; overload; begin Result := 'f64'; end;
    var
      I8: Int8; U8: Byte; I16: Int16; U16: UInt16;
      I32: Int32; U32: UInt32; I64: Int64; U64: UInt64;
      X: Float32;
      S: string;
      N: Int32;
    begin
    ''';
begin
  AssertEquals('Int8', '', SemanticError(Head + 'S := F(I8); end.'));
  AssertEquals('Byte', '', SemanticError(Head + 'S := F(U8); end.'));
  AssertEquals('Int16', '', SemanticError(Head + 'S := F(I16); end.'));
  AssertEquals('UInt16', '', SemanticError(Head + 'S := F(U16); end.'));
  AssertEquals('Int32', '', SemanticError(Head + 'S := F(I32); end.'));
  AssertEquals('UInt32', '', SemanticError(Head + 'S := F(U32); end.'));
  AssertEquals('Int64', '', SemanticError(Head + 'S := F(I64); end.'));
  AssertEquals('UInt64', '', SemanticError(Head + 'S := F(U64); end.'));
  AssertEquals('constant', '', SemanticError(Head + 'S := F(7); end.'));
  AssertEquals('Float32 keeps Float32', '', SemanticError(Head + 'N := F(X); end.'));
end;

procedure TOverloadTests.TestSem_Narrowing_NeverBeatsAWideningCandidate;
const
  { the wide candidates return a string, the narrow ones an Int32, so the
    assignment to S compiles only when the wide candidate wins }
  Head = '''
    program p;
    function F(A, B: Int32): Int32; overload; begin Result := 0; end;
    function F(A, B: Int64): string; overload; begin Result := 'i64'; end;
    function G(A, B: Float32): Int32; overload; begin Result := 0; end;
    function G(A, B: Float64): string; overload; begin Result := 'f64'; end;
    function H(A: Int16): string; overload; begin Result := 'i16'; end;
    function H(A: Int8): Int32; overload; begin Result := 0; end;
    var
      I: Int32; L: Int64; X: Float32; D: Float64; S: string; N: Int32;
    begin
    ''';
begin
  AssertEquals('Int32, Int64', '', SemanticError(Head + 'S := F(I, L); end.'));
  AssertEquals('Int64, Int32', '', SemanticError(Head + 'S := F(L, I); end.'));
  AssertEquals('Float32, Float64', '', SemanticError(Head + 'S := G(X, D); end.'));
  AssertEquals('Float64, Float32', '', SemanticError(Head + 'S := G(D, X); end.'));
  AssertEquals('two Int32 still pick Int32', '', SemanticError(Head + 'N := F(I, I); end.'));
  AssertEquals('two Float32 still pick Float32', '', SemanticError(Head + 'N := G(X, X); end.'));
  { every candidate narrows an Int32: the smaller loss (Int16) wins }
  AssertEquals('all candidates narrow: the closest', '',
    SemanticError(Head + 'S := H(I); end.'));
end;

procedure TOverloadTests.TestCodegen_NestedOverloads_DistinctSymbols;
const
  Src = '''
    program P;
    procedure Outer();
      procedure Show(const A: Int); overload; begin WriteLn(A) end;
      procedure Show(const A: string); overload; begin WriteLn(A) end;
    begin
      Show(1);
      Show('a')
    end;
    begin
      Outer()
    end.
    ''';
begin
  AssertEquals('Int overload', '',
    AsmMissing(Src, 'Outer..Show.5l:', '_Outer..Show.5l:'));
  AssertEquals('string overload', '',
    AsmMissing(Src, 'Outer..Show.5S:', '_Outer..Show.5S:'));
  AssertEquals('Show(1) calls the Int overload', '',
    AsmMissing(Src, 'callq Outer..Show.5l', 'bl _Outer..Show.5l'));
  AssertEquals('Show(''a'') calls the string overload', '',
    AsmMissing(Src, 'callq Outer..Show.5S', 'bl _Outer..Show.5S'));
end;

procedure TOverloadTests.TestSemantic_NestedRoutine_ArgumentTypeChecked;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    procedure Outer();
      procedure Inner(A: Int); begin WriteLn(A) end;
    begin
      Inner('s')
    end;
    begin
      Outer()
    end.
    ''');
  AssertTrue('type mismatch reported: ' + Msg,
    Pos('Type mismatch in argument 1 of ''Inner''', Msg) >= 0);
end;

procedure TOverloadTests.TestSemantic_AnonMethod_CallsNestedOverload;
begin
  AssertEquals('both overloads reach the thunk', '', SemanticError('''
    program P;
    procedure Outer();
      procedure Q(A: Int = 1); overload; begin WriteLn(A) end;
      procedure Q(const S: string); overload; begin WriteLn(S) end;
    var
      L: reference to procedure;
    begin
      L := procedure
        begin
          Q();
          Q('s')
        end;
      L()
    end;
    begin
      Outer()
    end.
    '''));
end;

procedure TOverloadTests.TestSemantic_NestedOverload_ForwardPairsBySignature;
begin
  AssertEquals('each forward meets its own body', '', SemanticError('''
    program P;
    procedure Outer();
      procedure Q(A: Int = 1); overload; forward;
      procedure Q(const S: string); overload; forward;
      procedure R();
      begin
        Q();
        Q('r')
      end;
      procedure Q(A: Int); overload; begin WriteLn(A) end;
      procedure Q(const S: string); overload; begin WriteLn(S) end;
    begin
      R()
    end;
    begin
      Outer()
    end.
    '''));
end;

procedure TOverloadTests.TestSemantic_NestedFunction_ArgumentsCheckedAndArrow;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    procedure Outer();
      function F(A: Int): Int; begin Result := A end;
    begin
      WriteLn(F('s'))
    end;
    begin
      Outer()
    end.
    ''');
  AssertTrue('type mismatch reported: ' + Msg,
    Pos('Type mismatch in argument 1 of ''F''', Msg) >= 0);
  AssertEquals('a ''->'' argument takes its parameter''s type', '',
    SemanticError('''
    program P;
    type
      TIntFn = reference to function(X: Int): Int;
    procedure Outer();
      function Twice(G: TIntFn; V: Int = 2): Int;
      begin
        Result := G(G(V))
      end;
    begin
      WriteLn(Twice(X -> X * X), ' ', Twice(X -> X + 1, 5))
    end;
    begin
      Outer()
    end.
    '''));
end;

procedure TOverloadTests.TestSem_InheritedCall_ResolvesOverload;
const
  Src = '''
    program P;
    type
      TBase = class
        constructor Create(A: Int32); overload;
        constructor Create(const S: string); overload;
        function F(A: Int32): string; overload;
        function F(const S: string; N: Int32 = 2): string; overload;
      end;
      TKid = class(TBase)
        constructor Create(); overload;
        function G(): string;
      end;
    constructor TBase.Create(A: Int32); begin end;
    constructor TBase.Create(const S: string); begin end;
    function TBase.F(A: Int32): string; begin Result := '' end;
    function TBase.F(const S: string; N: Int32): string; begin Result := S end;
    constructor TKid.Create(); begin inherited Create(%s) end;
    function TKid.G(): string; begin Result := inherited F(%s) end;
    begin
    end.
    ''';
begin
  AssertEquals('the string overloads', '',
    SemanticError(Format(Src, [#39'x'#39, #39'y'#39])));
  AssertEquals('the integer overloads', '',
    SemanticError(Format(Src, ['1', '2'])));
  AssertTrue('no constructor fits',
    Pos('No matching overload', SemanticError(Format(Src, ['1.5', '2']))) >= 0);
  AssertTrue('no function fits',
    Pos('No matching overload', SemanticError(Format(Src, ['1', '1.5']))) >= 0);
end;

procedure TOverloadTests.TestSem_AsCastError_HasItsPosition;
var
  Err: string;
begin
  Err := SemanticError('''
    program P;
    type
      IFoo = interface
        procedure X();
      end;
    var
      W: IFoo;
      O: TObject;
    begin
      O := W as TObject;
    end.
    ''');
  AssertTrue('at the cast: ' + Err, Pos('at line 10 col 10', Err) >= 0);
end;

procedure TOverloadTests.TestSem_OverrideOverloadMismatch_NamesTheDirective;
const
  Src = '''
    program P;
    type
      TBase = class
        procedure M(A: Int32); virtual; %s
      end;
      TKid = class(TBase)
        procedure M(A: Int32); override; %s
      end;
    procedure TBase.M(A: Int32); begin end;
    procedure TKid.M(A: Int32); begin end;
    begin
    end.
    ''';
var
  Err: string;
begin
  AssertEquals('both', '', SemanticError(Format(Src, ['overload;', 'overload;'])));
  AssertEquals('neither', '', SemanticError(Format(Src, ['', ''])));
  Err := SemanticError(Format(Src, ['overload;', '']));
  AssertTrue('the override lacks it: ' + Err,
    Pos('must be declared ''overload'' too', Err) >= 0);
  Err := SemanticError(Format(Src, ['', 'overload;']));
  AssertTrue('the base lacks it: ' + Err,
    Pos('is not declared ''overload', Err) >= 0);
end;

initialization
  RegisterTest(TOverloadTests);

end.
