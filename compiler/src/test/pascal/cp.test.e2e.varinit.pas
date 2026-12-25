{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.varinit;

{ E2E tests for initialised global variables (var G: T = value): compile ->
  run, asserting stdout on every backend (QBE + native).  The IR-level tests
  live in cp.test.varinit.pas. }

interface

uses
  classes, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EVarInitTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { the type and the rounding of constants, and a negative member constant
      beside a UInt64 }
    procedure TestRun_ConstantTypesAndRounding;
    procedure TestRun_IntegerInit;
    procedure TestRun_StringInit;
    { a named string constant, a member constant and a concatenation, for a
      variable and for a field of a record or an array of records }
    procedure TestRun_StringInit_NamedConstants;
    procedure TestRun_BooleanInit;
    procedure TestRun_RealInit;
    procedure TestRun_Int64Init;
    procedure TestRun_ArrayInit_ZeroBased;
    procedure TestRun_ArrayInit_NonZeroBased;
    procedure TestRun_MultipleInits;
    procedure TestRun_InitThenReassign;
    { set initialisers on program and unit variables: a small set, a
      64-member set, a jumbo set and the empty set hold exactly their
      members (rejected in a program; silently empty in a unit) }
    procedure TestRun_SetInit_ProgramAndUnit;
    { `= nil` on every pointer-like kind, in a program and a unit interface }
    procedure TestRun_NilInit_ProgramAndUnit;
    procedure TestRun_FloatConstFold_Parens;
    procedure TestRun_FloatConstFold_NegativeMul;
    procedure TestRun_Float32Initialiser_StoredAsFloat32;
    { BUG-20261224-body-constant-data: an array or a large set constant of a
      generic routine, a generic's method or a record's method has its data }
    procedure TestRun_BodyConstants_OfGenericsAndRecords;
    { BUG-20261224-array-constant-wide-literal: a literal that does not fit
      the element type is cut to it, as in a single constant; it stopped the
      assembler, and -$8000000000000000 the compiler }
    procedure TestRun_ArrayConstant_LiteralsCutToElement;
    { a cast puts any value into a subrange or an enumeration, in an array
      constant as in a single one (ADR-0135) }
    procedure TestRun_CastConstant_KeepsItsValue;
    { BUG-20261224-const-unit-qualifier: Unit.N in a constant expression is
      the constant of that unit, also when another unit's N is in scope }
    procedure TestRun_QualifiedConstant_IsThatUnits;
  end;

implementation

const
  LE = #10;

procedure TE2EVarInitTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-varinit')
end;

procedure TE2EVarInitTests.TestRun_IntegerInit;
const Src =
  '''
  program P;
  var G: Int32 = 42;
  begin
    WriteLn(G)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding, 0);
end;

procedure TE2EVarInitTests.TestRun_StringInit;
const Src =
  '''
  program P;
  var S: string = 'hello world';
  begin
    WriteLn(S)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'hello world' + LineEnding, 0);
end;

procedure TE2EVarInitTests.TestRun_StringInit_NamedConstants;
const Src =
  '''
  program P;
  const
    Base = 'lib';
    Full = Base + '.so';
  type
    TC = class const Tag = 'tag'; end;
    TR = record Name: string; Id: Int32; end;
  const
    R: TR = (Name: Full; Id: 1);
    A: array[0..2] of TR = ((Name: Base), (Name: 'x' + Base), (Name: TC.Tag));
  var
    S: string = Base;
    T: string = 'pre-' + Full + '!';
    U: string = Base + 'x';
  procedure Q;
  const
    Loc = 'loc';
    L: array of TR = ((Name: Loc + Base));
  begin
    WriteLn(L[0].Name);
  end;
  begin
    WriteLn(R.Name, ' ', A[0].Name, ' ', A[1].Name, ' ', A[2].Name);
    S := S + '1';
    WriteLn(S, ' ', T, ' ', U, ' ', Base);
    Q();
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, 'lib.so lib xlib tag' + LE + 'lib1 pre-lib.so! libx lib' +
    LE + 'loclib' + LE, 0);
end;

procedure TE2EVarInitTests.TestRun_BooleanInit;
const Src =
  '''
  program P;
  var B: Boolean = True;
  begin
    if B then WriteLn('yes') else WriteLn('no')
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'yes' + LineEnding, 0);
end;

procedure TE2EVarInitTests.TestRun_RealInit;
const Src =
  '''
  program P;
  var D: Float64 = 3.5;
  begin
    WriteLn(D)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '3.5' + LineEnding, 0);
end;

procedure TE2EVarInitTests.TestRun_Int64Init;
const Src =
  '''
  program P;
  var Big: Int64 = 9999999999;
  begin
    WriteLn(Big)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '9999999999' + LineEnding, 0);
end;

procedure TE2EVarInitTests.TestRun_ArrayInit_ZeroBased;
const Src =
  '''
  program P;
  var A: array[0..2] of Int32 = (10, 20, 30);
  begin
    WriteLn(A[0]); WriteLn(A[1]); WriteLn(A[2])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '10' + LE + '20' + LE + '30' + LE, 0);
end;

procedure TE2EVarInitTests.TestRun_ArrayInit_NonZeroBased;
const Src =
  '''
  program P;
  var R: array[1..3] of Int32 = (7, 8, 9);
  begin
    WriteLn(R[1]); WriteLn(R[3])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '7' + LE + '9' + LE, 0);
end;

procedure TE2EVarInitTests.TestRun_MultipleInits;
const Src =
  '''
  program P;
  var
    A: Int32 = 1;
    B: Int32 = 2;
    C: string = 'three';
  begin
    WriteLn(A); WriteLn(B); WriteLn(C)
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '1' + LE + '2' + LE + 'three' + LE, 0);
end;

procedure TE2EVarInitTests.TestRun_InitThenReassign;
const Src =
  '''
  program P;
  var G: Int32 = 10;
  begin
    WriteLn(G);
    G := G + 5;
    WriteLn(G)
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '10' + LE + '15' + LE, 0);
end;

{ Compile-time float-const folding crosses the codegen->run boundary here: the
  compiler folds the expression (uSemantic.RawDoubleToStr) and bakes the literal
  into the IR, then the running program prints it.  An IR-only test cannot catch
  a folding bug that depends on the host ABI — the compiler's own RawDoubleToStr
  once called libc snprintf through a fixed-arg declaration, which violates the
  SysV variadic ABI (%al unset) and mis-folded on some hosts.  These run-and-
  compare tests pin the actual folded value on every backend. }
procedure TE2EVarInitTests.TestRun_FloatConstFold_Parens;
const Src =
  '''
  program P;
  const X = (1.0 + 2.0) * 3.0;
  begin
    WriteLn(X)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '9' + LineEnding, 0);
end;

procedure TE2EVarInitTests.TestRun_FloatConstFold_NegativeMul;
const Src =
  '''
  program P;
  const X = -1.5 * 2.0;
  begin
    WriteLn(X)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '-3' + LineEnding, 0);
end;

procedure TE2EVarInitTests.TestRun_SetInit_ProgramAndUnit;
const
  UnitSrc =
    '''
    unit SetInitU;
    interface
    type
      TBig = 0..199;
      TJumbo = set of TBig;
      TWide = 0..63;
      TWideSet = set of TWide;
    var
      UJ: TJumbo = [1, 150, 199];
      UW: TWideSet = [0, 40, 63];
    implementation
    end.
    ''';
  Src =
    '''
    program P;
    uses SetInitU;
    type
      TEn = (eA, eB, eC, eD);
      TS = set of TEn;
    var
      S: TS = [eA, eC..eD];
      E: TS = [];
      J: TJumbo = [2, 100];
    var I: Int;
    begin
      WriteLn(eA in S, ' ', eB in S, ' ', eC in S, ' ', eD in S, ' ', E = []);
      WriteLn(2 in J, ' ', 3 in J, ' ', 100 in J);
      WriteLn(1 in UJ, ' ', 150 in UJ, ' ', 199 in UJ, ' ', 2 in UJ);
      WriteLn(0 in UW, ' ', 40 in UW, ' ', 63 in UW, ' ', 41 in UW);
      S := S - [eA];
      Include(UJ, 7);
      WriteLn(eA in S, ' ', 7 in UJ)
    end.
    ''';
var
  Outp: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compiles and runs',
    CompileAndRunWithUnit('SetInitU', UnitSrc, Src, Outp, Rc));
  AssertEquals('exit code', 0, Rc);
  AssertEquals('stdout',
    'True False True True True' + LineEnding +
    'True False True' + LineEnding +
    'True True True False' + LineEnding +
    'True True True False' + LineEnding +
    'False True' + LineEnding, Outp);
end;

procedure TE2EVarInitTests.TestRun_NilInit_ProgramAndUnit;
const
  UnitSrc =
    '''
    unit NilInitU;
    interface
    var
      UP: Pointer = nil;
      UO: TObject = nil;
    implementation
    var
      HiddenA: array of Int32 = nil;
    function HiddenLen: Int;
    begin
      Result := Length(HiddenA)
    end;
    end.
    ''';
  Src =
    '''
    program P;
    uses NilInitU;
    type
      TProc = procedure;
      TClassRef = class of TObject;
      IThing = interface end;
    var
      Ptr: Pointer = nil;
      O: TObject = nil;
      C: TClassRef = nil;
      F: TProc = nil;
      I: IThing = nil;
      A: array of Int32 = nil;
    begin
      WriteLn(Ptr = nil, ' ', O = nil, ' ', C = nil, ' ', Assigned(F), ' ',
        I = nil, ' ', Length(A));
      WriteLn(UP = nil, ' ', UO = nil);
      O := TObject.Create();
      SetLength(A, 3);
      WriteLn(O = nil, ' ', Length(A))
    end.
    ''';
var
  Outp: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compiles and runs',
    CompileAndRunWithUnit('NilInitU', UnitSrc, Src, Outp, Rc));
  AssertEquals('exit code', 0, Rc);
  AssertEquals('stdout',
    'True True True False True 0' + LineEnding +
    'True True' + LineEnding +
    'False 3' + LineEnding, Outp);
end;

procedure TE2EVarInitTests.TestRun_Float32Initialiser_StoredAsFloat32;
const
  Src = '''
    program P;
    var
      A: Float32 = 1.5;
      B: Float32 = -16777216;
      C: Float32 = 0.1;
      D: Float64 = 2.25;
    begin
      WriteLn(A);
      WriteLn(B = -16777216.0);
      WriteLn(C + A);
      A := A * 2 + D;
      WriteLn(A);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1.5' + LE +
    'True' + LE +
    '1.6' + LE +
    '5.25' + LE, 0);
end;

procedure TE2EVarInitTests.TestRun_QualifiedConstant_IsThatUnits;
const
  One = '''
    unit QcOne;
    interface
    const N = 1; S = 'one';
    implementation
    end.
    ''';
  Two = '''
    unit QcTwo;
    interface
    const N = 2; S = 'two';
    implementation
    end.
    ''';
  Src = '''
    program P;
    uses QcOne, QcTwo;
    const
      A = QcOne.N;
      B = QcOne.N + 10;
      C = -QcOne.N;
      D = QcOne.N + 0.5;
      E = QcOne.S + '!';
      F: array[0..2] of Int = (QcOne.N, QcOne.N * 5, N);
    begin
      WriteLn(A, ' ', B, ' ', C, ' ', D, ' ', E);
      WriteLn(F[0], ' ', F[1], ' ', F[2]);
    end.
    ''';
var
  Outp: string;
  Code: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile', CompileAndRunWithUnits(One, Two, Src, Outp, Code));
  AssertEquals('1 11 -1 1.5 one!' + LE + '1 5 2' + LE, Outp);
end;

procedure TE2EVarInitTests.TestRun_CastConstant_KeepsItsValue;
const
  Src = '''
    program P;
    type
      TE = (eA, eB, eC);
      TS = eB..eC;
      TSub = 1..5;
    const
      None: TE = TE(-1);
      V: TE = TS(9);
      A: array[0..2] of TE = (TE(-1), None, eB);
      B: array[0..1] of TSub = (TSub(9), 5);
    var
      W: array[0..1] of TE = (TE(-1), eC);
    begin
      WriteLn(Ord(V), ' ', Ord(A[0]), ' ', Ord(A[1]), ' ', Ord(A[2]));
      WriteLn(B[0], ' ', B[1], ' ', Ord(W[0]), ' ', Ord(W[1]));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '9 -1 -1 1' + LE +
    '9 5 -1 2' + LE, 0);
end;

procedure TE2EVarInitTests.TestRun_ArrayConstant_LiteralsCutToElement;
const
  Src = '''
    program P;
    const
      U: array[0..2] of UInt64 = (18446744073709551615, 9223372036854775808,
        $FFFFFFFFFFFFFFFF);
      B: array[0..2] of Byte = (300, -1, 300 + 0);
      S: Byte = 300;
      I: array[0..1] of Int64 = (-$8000000000000000, -9223372036854775808);
      W: array[0..1] of Int16 = (40000, $FFFF);
    begin
      WriteLn(U[0], ' ', U[1], ' ', U[2]);
      WriteLn(B[0], ' ', B[1], ' ', B[2], ' ', S);
      WriteLn(I[0], ' ', I[1], ' ', W[0], ' ', W[1]);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '18446744073709551615 9223372036854775808 18446744073709551615' + LE +
    '44 255 44 44' + LE +
    '-9223372036854775808 -9223372036854775808 -25536 -1' + LE, 0);
end;

procedure TE2EVarInitTests.TestRun_BodyConstants_OfGenericsAndRecords;
const
  Src = '''
    program P;
    type
      TB = set of Byte;
      TR = record
        N: Int;
        procedure Show();
      end;
      TG<T> = class
        procedure Show();
      end;

    procedure TR.Show();
    const
      A: array[0..1] of Int = (4, 5);
    begin
      WriteLn(A[N]);
    end;

    procedure TG<T>.Show();
    const
      A: array[0..1] of string = ('a', 'b');
      S: TB = [100];

      procedure Inner();
      const
        L: array[0..1] of Byte = (7, 8);
      begin
        WriteLn(L[1]);
      end;

    begin
      WriteLn(A[1], Ord(100 in S), Ord(7 in S));
      Inner();
    end;

    function F<T>(X: T): Int;
    const
      A: array[0..1] of Int = (40, 50);
    begin
      Result := A[1] + SizeOf(T);
    end;

    var
      R: TR;
    begin
      R.N := 1;
      R.Show();
      TG<Int32>.Create().Show();
      TG<Byte>.Create().Show();
      WriteLn(F<Int32>(1), ' ', F<Byte>(1));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '5' + LE +
    'b10' + LE +
    '8' + LE +
    'b10' + LE +
    '8' + LE +
    '54 51' + LE, 0);
end;

procedure TE2EVarInitTests.TestRun_ConstantTypesAndRounding;
const
  Src = '''
    program P;
    type TC = class const T: Int8 = -1; const S = Int8(-3); end;
    const
      Sh = UInt64(1) shl 63; ShI = Byte(200) shl 1;
      F1: Float32 = 16777217.0; F2: Float32 = 16777219.0; F3: Float32 = 16777217;
    var U: UInt64;
    procedure D(A: Float64 = 18446744073709551615);
    begin
      WriteLn(A > 0)
    end;
    begin
      U := 5;
      WriteLn(U > TC.T, U < TC.T, U > TC.S, U = TC.T);
      WriteLn(Sh > 0, ' ', Sh, ' ', ShI);
      WriteLn(F1:0:1, ' ', F2:0:1, ' ', F3:0:1);
      D()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'TrueFalseTrueFalse' + LE +
    'True 9223372036854775808 400' + LE +
    '16777216.0 16777220.0 16777216.0' + LE +
    'True' + LE, 0);
end;

initialization
  RegisterTest(TE2EVarInitTests);

end.
