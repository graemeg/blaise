{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.sets;

{ E2E tests for Pascal `set of <enum>` operations: compile -> run, assert on
  stdout, on BOTH backends (QBE + native) via AssertRunsOnAll.  Covers the
  general set-operation semantics over NAMED set types — membership (`in`),
  Include/Exclude, union/intersection, set-valued constants, set-literal
  arguments, equality, and for-in — for both <=32-member sets and the 33..64
  ("Set64") boundary.

  Related e2e set suites:
    - cp.test.e2e.inlineset  — inline `set of TE` / `set of (a,b,c)` syntax.
    - cp.test.e2e.jumboset   — >64-member ("jumbo") byte-array-bitmap sets.
    - cp.test.e2e.tset       — the TSet<T> generic collection (unrelated). }

interface

uses
  classes, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2ESetOpsTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { a class or record constant names a set constant of its block
      (BUG-20261225-member-const-names-set) }
    procedure TestRun_SetConstant_NamedByMemberConstant;
    procedure TestRun_In_OperandsInOrder;
    { sums of literals take the type a lone literal has
      (BUG-20261225-set-const-literal-sum) }
    procedure TestRun_SetConstant_OfLiteralsOnly;
    { the compiler rejects WriteLn of a set with a diagnostic and exit 1
      (x86-64 used to print the raw bitmask; arm64 failed in codegen) }
    procedure TestCompile_WriteOfSet_Rejected;
    { 'set of Unit.TEnum', named and inline, beside an enum of the program
      and one of another unit with that name; cold and from the cache. }
    procedure TestRun_SetOfQualifiedEnum_ColdAndWarm;
    { A set of an enumeration subrange (TSub = eB..eD) takes members and
      values of the enumeration and of the subrange, also where another enum
      has a member of that name; cold and from the cache. }
    procedure TestRun_SetOfEnumSubrange_ColdAndWarm;
    procedure TestCompile_SetOfEnumSubrange_OutsideMember_Rejected;
    { A range literal over an enum with explicit ordinals, against the set
      constant of the same range; it crashed the compiler. }
    procedure TestRun_RangeOverExplicitOrdinals;
    { A bare member two enums declare is the one of the set it goes into: a
      typed set constant, a variable's initialiser, Include, Exclude. }
    procedure TestRun_SharedMemberName_FollowsSetType;
    procedure TestRun_Sets_Combined;
    { I in [1, 2] with an integer left operand: constants, ranges and a
      variable element; values outside the literal -- negative, above 255,
      above the largest member -- are not members. }
    procedure TestRun_IntegerInSetLiteral;
    { <= 32-member sets }
    procedure TestRun_Set_Include_Exclude;
    procedure TestRun_Set_IncludeExcludeOnField;
    procedure TestRun_Set_InOperator;
    procedure TestRun_Set_InArrayElementField;
    procedure TestRun_Set_InObjectField;
    procedure TestRun_Set_UnionIntersect;
    procedure TestRun_Set_ValuedConstant;
    procedure TestRun_Set_LiteralArgument;
    procedure TestRun_Set_LiteralArgumentToConstructor;
    procedure TestRun_Set_EqualityWithLiteral;
    procedure TestRun_Set_ForIn_PrintsMembers;
    procedure TestRun_Set_RangeLiteral_Membership;
    procedure TestRun_Set_SubsetSuperset;

    { 33..64-member sets (the QBE 'l' / 64-bit register boundary) }
    procedure TestRun_Set64_InOperator_HighBit;
    procedure TestRun_Set64_IncludeExclude;
    procedure TestRun_Set64_Union;
    procedure TestRun_Set64_ForIn;

    { set of Byte — ordinal-based sets (issue #105) }
    procedure TestRun_SetOfByte_IncludeExclude;
    procedure TestRun_SetOfByte_InOperator;
    procedure TestRun_SetOfByte_RangeLiteral;
    procedure TestRun_SetOfByte_Union;

    { const-decl set literals: integer literals + ranges (not just enum idents) }
    procedure TestRun_ConstSet_IntLiterals;
    procedure TestRun_ConstSet_IntRange;
    procedure TestRun_ConstSet_MixedRangeAndLiteral;
    procedure TestRun_ConstSet_JumboWithRange;
    procedure TestRun_ConstSet_EnumStillWorks;

    { Integer-subrange base type: set of 0..255 / set of 1..10 (issue from
      future-improvements) + set of Boolean membership }
    procedure TestRun_SetOfSubrange_0to255;
    procedure TestRun_SetOfSubrange_TypeDecl;
    procedure TestRun_SetOfSubrange_NamedConstBounds;
    procedure TestRun_SetOfBoolean_Membership;
    { BUG-20260720-set-array-elem-dest: a set literal assigned into a static-
      array element must type against the element set type and round-trip. }
    procedure TestRun_Set_LiteralIntoStaticArrayElement;
    { Set store into a DYNAMIC-array element: QBE emitted `storel` for a
      w-width small set — invalid IR rejected by qbe
      (BUG-20260721-qbe-set-into-dynarray-elem). }
    procedure TestRun_Set_LiteralIntoDynArrayElement;
    { 33..64-member set (l-width) elements: the static-array arm's fallback
      was storew, truncating the upper 32 bits. }
    procedure TestRun_WideSet_IntoArrayElements;
    { Cross-width set stores: a w-width set value flowing into an l-width
      set destination must zero-extend (extsw smeared bits 32..63 when
      bit 31 was set; the array-element arm emitted no ext at all — invalid
      storel of a w temp; the var-param arm stored only the low 4 bytes). }
    procedure TestRun_NarrowSet_IntoWideSetDest;
    { A set-constructor literal as a METHOD-call argument: the method-call
      arg analysis never retyped the bracket literal against the param's set
      type (RetypeSetLiteralArgs), so it stayed an open-array literal and
      native codegen rejected it (QBE happened to tolerate it)
      (BUG-20260722-native-set-literal-arg). }
    procedure TestRun_SetLiteralArg_MethodCalls;
    procedure TestRun_SetLiteralArg_WithRange;
    { The same bracket literal passed to a QUALIFIED procedural-field call
      (B.FP([..]), R.FF([..]), B.Inner.FP([..]), Self.FF([..])): the
      proc-field arms bound the field and exited without typing the args
      against the field signature, so native rejected the open-array literal
      and QBE passed garbage (BUG-20260722-procfield-set-literal-arg). }
    procedure TestRun_SetLiteralArg_ProcFieldCalls;
    { Include/Exclude on a SMALL-set element of an array FIELD: the QBE
      lowering took the element l-value via a subscript-blind path and
      mutated element 0 (BUG-20260723-qbe-incexc-field-array-elem, fixed by
      the field-array element-address computation shared with var/out). }
    procedure TestRun_IncludeExclude_FieldArrayElem;
    { BUG-20260922-set-of-explicit-ordinal-enum: a set of an enum with
      explicit ordinals was sized by member COUNT while each member's bit
      is its real ORDINAL, so membership silently read False.  Covers the
      small (<=64-bit) and the jumbo (ordinal >= 64) representations. }
    procedure TestRun_SetOfExplicitOrdinalEnum_Membership;
    procedure TestRun_SetOfExplicitOrdinalEnum_JumboOrdinal;
    { BUG-20261224-member-set-constant: a set constant of a class or a record
      was an Int32, and one of more than 64 values had no data }
    procedure TestRun_SetConstantAsMember;
    { BUG-20261224-set-constant-exprs: a set constant initialises whatever
      has a set type of the same members, and +, - and * fold for sets of
      every size; the sum of two was that of their bit masks, or an error }
    procedure TestRun_SetConstantExpressions;
  end;

implementation

const
  LE = #10;

  SrcSetIncludeExclude = '''
    program Prg;
    type TColor = (Red, Green, Blue);
         TColors = set of TColor;
    var S: TColors;
    begin
      S := [];
      Include(S, Red);
      Include(S, Blue);
      if Red in S then WriteLn('red');
      if Green in S then WriteLn('green');
      if Blue in S then WriteLn('blue');
      Exclude(S, Red);
      if Red in S then WriteLn('red2')
    end.
    ''';

  { Regression (issue #163): Include/Exclude applied to a set-typed FIELD.  The
    native codegen hard-cast the set argument to a bare identifier and emitted an
    OR/AND against a bogus global named after the field, crashing at run time.
    Exercises a small (<=32-bit) field mutated through Self inside a method and
    through Obj.Field directly, and a 33..64-bit ("Set64") field via Self. }
  SrcSetIncExclField = '''
    program Prg;
    type
      TColor = (cRed, cGreen, cBlue);
      TColors = set of TColor;
      TBig = (
        w00, w01, w02, w03, w04, w05, w06, w07,
        w08, w09, w10, w11, w12, w13, w14, w15,
        w16, w17, w18, w19, w20, w21, w22, w23,
        w24, w25, w26, w27, w28, w29, w30, w31,
        w32, w33, w34, w35, w36, w37, w38, w39, w40);
      TBigSet = set of TBig;
      TThing = class
        Colors: TColors;
        Big: TBigSet;
        procedure Mark;
      end;
    procedure TThing.Mark;
    begin
      Include(Colors, cRed);
      Include(Colors, cBlue);
      Exclude(Colors, cRed);
      Include(Big, w40);
      Include(Big, w02);
      Exclude(Big, w02);
    end;
    var T: TThing;
    begin
      T := TThing.Create();
      T.Mark();
      if cRed  in T.Colors then WriteLn('R') else WriteLn('no-R');
      if cBlue in T.Colors then WriteLn('B') else WriteLn('no-B');
      if w40 in T.Big then WriteLn('w40') else WriteLn('no-w40');
      if w02 in T.Big then WriteLn('w02') else WriteLn('no-w02');
      Include(T.Colors, cGreen);
      if cGreen in T.Colors then WriteLn('G');
      T.Free()
    end.
    ''';

  SrcSetIn = '''
    program Prg;
    type TDir = (North, South, East, West);
         TDirs = set of TDir;
    var Horizontal: TDirs;
    begin
      Horizontal := [East, West];
      if North in Horizontal then WriteLn('N');
      if East  in Horizontal then WriteLn('E');
      if West  in Horizontal then WriteLn('W')
    end.
    ''';

  { Regression: `elem in <arrayElement>.<setField>`.  The native `in` codegen
    kept the tested ordinal in %ecx across the RHS set evaluation; when the RHS
    is an array-element field access its address computation clobbered %rcx, so
    the shift used a garbage count and membership was always False.  The set is
    stored correctly (a copy-out reads True) — only the direct-`in`-on-the-field
    shape was wrong, and only on native (QBE was correct). }
  SrcSetInArrayField = '''
    program Prg;
    type TDir = (North, South, East, West);
         TDirs = set of TDir;
         TRec = record Events: TDirs; end;
    var A: array[0..1] of TRec;
    begin
      A[0].Events := [East];
      A[1].Events := [North, West];
      if East  in A[0].Events then WriteLn('0E');
      if North in A[0].Events then WriteLn('0N');
      if North in A[1].Events then WriteLn('1N');
      if West  in A[1].Events then WriteLn('1W');
      if South in A[1].Events then WriteLn('1S')
    end.
    ''';

  { Regression (issue #164): `elem in Obj.SetField` on a plain class field
    (distinct from the array-element-record-field shape above).  On the native
    backend the tested ordinal was kept in %ecx while the RHS field address was
    computed, which clobbered it, so membership read wrong — every test after the
    first could report the wrong answer.  Copying the field to a local read
    correctly, and QBE was correct throughout.  Both a chain and a single
    isolated test are checked. }
  SrcSetInObjectField = '''
    program Prg;
    type
      TColor = (cRed, cGreen, cBlue);
      TColors = set of TColor;
      TThing = class
        Colors: TColors;
      end;
    var T: TThing; chain, one: string;
    begin
      T := TThing.Create();
      T.Colors := [cRed];
      chain := '';
      if cRed   in T.Colors then chain := chain + 'R';
      if cGreen in T.Colors then chain := chain + 'G';
      if cBlue  in T.Colors then chain := chain + 'B';
      WriteLn('chain=[', chain, ']');
      one := '';
      if cGreen in T.Colors then one := 'in' else one := 'out';
      WriteLn('one=[', one, ']');
      T.Free()
    end.
    ''';

  SrcSetUnion = '''
    program Prg;
    type TBit = (B0, B1, B2, B3);
         TBits = set of TBit;
    var A, B, C: TBits;
    begin
      A := [B0, B1];
      B := [B1, B2];
      C := A + B;
      if B0 in C then WriteLn('0');
      if B1 in C then WriteLn('1');
      if B2 in C then WriteLn('2');
      if B3 in C then WriteLn('3');
      C := A * B;
      if B1 in C then WriteLn('inter1')
    end.
    ''';

  { Set-valued constants: an inferred-type const and an annotated empty const,
    both used as set values at runtime. }
  SrcSetConst = '''
    program Prg;
    type TDir = (North, South, East, West);
         TDirs = set of TDir;
    const
      Horizontal = [East, West];
      Empty: TDirs = [];
    var S: TDirs;
    begin
      S := Horizontal;
      if North in S then WriteLn('N') else WriteLn('no-N');
      if East  in S then WriteLn('E');
      if West  in S then WriteLn('W');
      S := Empty;
      if East in S then WriteLn('still-E') else WriteLn('cleared')
    end.
    ''';

  { A set literal passed directly as a `set of` argument (both non-empty and
    empty), exercising the set-param ABI (w-width spill) too. }
  SrcSetLiteralArg = '''
    program Prg;
    type TDir = (North, South, East, West);
         TDirs = set of TDir;
    procedure Report(D: TDirs);
    begin
      if North in D then WriteLn('N') else WriteLn('no-N');
      if East  in D then WriteLn('E') else WriteLn('no-E')
    end;
    begin
      Report([East, West]);
      Report([])
    end.
    ''';

  { Regression (issue #165): a set literal passed directly as a CONSTRUCTOR
    argument.  The free-proc / function-call paths re-type a bracket literal
    bound to a `set of` parameter to that parameter's set type, but the
    constructor path did not — so the literal kept the open-array type it was
    analysed with (no set context), and native codegen rejected it as an
    unsupported array literal.  Verifies the constructed set value round-trips
    (the constructor stores its set arg into a field we read back). }
  SrcSetLiteralCtorArg = '''
    program Prg;
    type
      TColor = (cRed, cGreen, cBlue);
      TColors = set of TColor;
      TThing = class
        FC: TColors;
        constructor Create(const S: string; C: TColors);
      end;
    constructor TThing.Create(const S: string; C: TColors);
    begin
      FC := C
    end;
    var T: TThing;
    begin
      T := TThing.Create('x', [cRed, cBlue]);
      if cRed   in T.FC then WriteLn('R') else WriteLn('no-R');
      if cGreen in T.FC then WriteLn('G') else WriteLn('no-G');
      if cBlue  in T.FC then WriteLn('B') else WriteLn('no-B');
      T.Free()
    end.
    ''';

  { Set equality: S = [] and S = [literal] comparisons. }
  SrcSetEquality = '''
    program Prg;
    type TDir = (North, South, East, West);
         TDirs = set of TDir;
    var S: TDirs;
    begin
      S := [];
      if S = [] then WriteLn('empty') else WriteLn('not-empty');
      S := [East, West];
      if S = [] then WriteLn('bad-empty') else WriteLn('not-empty2');
      if S = [East, West] then WriteLn('match') else WriteLn('no-match');
      if S <> [East, West] then WriteLn('bad-ne') else WriteLn('equal')
    end.
    ''';

  SrcForInSet = '''
    program Prg;
    type
      TColor = (Red, Green, Blue);
      TColorSet = set of TColor;
    var
      S: TColorSet;
      C: TColor;
    begin
      S := [Red, Blue];
      for C in S do
        WriteLn(Ord(C));
    end.
    ''';

  { Subset (<=) and superset (>=) operators. }
  SrcSetSubset = '''
    program Prg;
    type TC = (Aa, Bb, Cc, Dd);
    var s, t: set of TC;
    begin
      s := [Aa, Bb]; t := [Aa, Bb, Cc];
      WriteLn(s <= t);
      WriteLn(t <= s);
      WriteLn(s >= t);
      WriteLn(t >= s);
      WriteLn(s <= s)
    end.
    ''';

  { Set range literal (issue #105): [m1..m3] and a mixed [m0, m2..m4, m7]. }
  SrcSetRange = '''
    program Prg;
    type
      TC = (m0, m1, m2, m3, m4, m5, m6, m7);
      TCS = set of TC;
    var
      e: TCS;
    begin
      e := [m1..m3];
      if m0 in e then WriteLn('y') else WriteLn('n');
      if m2 in e then WriteLn('y') else WriteLn('n');
      if m3 in e then WriteLn('y') else WriteLn('n');
      if m4 in e then WriteLn('y') else WriteLn('n');
      e := [m0, m2..m4, m7];
      if m1 in e then WriteLn('y') else WriteLn('n');
      if m2 in e then WriteLn('y') else WriteLn('n');
      if m7 in e then WriteLn('y') else WriteLn('n');
    end.
    ''';

  BigEnum64 =
    '''
    type
      TBig = (
        X00, X01, X02, X03, X04, X05, X06, X07,
        X08, X09, X10, X11, X12, X13, X14, X15,
        X16, X17, X18, X19, X20, X21, X22, X23,
        X24, X25, X26, X27, X28, X29, X30, X31,
        X32, X33, X34, X35, X36, X37, X38, X39,
        X40, X41, X42, X43, X44, X45, X46, X47);
      TBigSet = set of TBig;
    ''';

  SrcSet64InOp =
    'program Prg;' + #10 +
    BigEnum64 +
    '''
    var S: TBigSet;
    begin
      S := [X40];
      if X40 in S then WriteLn('yes40') else WriteLn('no40');
      if X00 in S then WriteLn('yes00') else WriteLn('no00');
      if X31 in S then WriteLn('yes31') else WriteLn('no31')
    end.
    ''';

  SrcSet64InclExcl =
    'program Prg;' + #10 +
    BigEnum64 +
    '''
    var S: TBigSet;
    begin
      S := [];
      Include(S, X40);
      Include(S, X01);
      if X40 in S then WriteLn('got40');
      if X01 in S then WriteLn('got01');
      Exclude(S, X40);
      if X40 in S then WriteLn('still40') else WriteLn('gone40')
    end.
    ''';

  SrcSet64UnionE2E =
    'program Prg;' + #10 +
    BigEnum64 +
    '''
    var A, B, C: TBigSet;
    begin
      A := [X00, X01];
      B := [X40, X47];
      C := A + B;
      if X00 in C then WriteLn('0');
      if X01 in C then WriteLn('1');
      if X40 in C then WriteLn('40');
      if X47 in C then WriteLn('47');
      if X02 in C then WriteLn('BAD')
    end.
    ''';

  SrcSet64ForIn =
    'program Prg;' + #10 +
    BigEnum64 +
    '''
    var S: TBigSet; V: TBig;
    begin
      S := [X02, X40, X47];
      for V in S do
        WriteLn(Ord(V))
    end.
    ''';

procedure TE2ESetOpsTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-sets');
end;

procedure TE2ESetOpsTests.TestRun_Set_Include_Exclude;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetIncludeExclude, 'red' + LE + 'blue' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_IncludeExcludeOnField;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetIncExclField,
    'no-R' + LE + 'B' + LE + 'w40' + LE + 'no-w02' + LE + 'G' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_InOperator;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetIn, 'E' + LE + 'W' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_InArrayElementField;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetInArrayField,
    '0E' + LE + '1N' + LE + '1W' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_InObjectField;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetInObjectField,
    'chain=[R]' + LE + 'one=[out]' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_UnionIntersect;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetUnion,
    '0' + LE + '1' + LE + '2' + LE + 'inter1' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_ValuedConstant;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Horizontal = [East, West]: no-N, E, W; Empty cleared the set. }
  AssertRunsOnAll(SrcSetConst,
    'no-N' + LE + 'E' + LE + 'W' + LE + 'cleared' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_LiteralArgument;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Report([East,West]): no-N, E.  Report([]): no-N, no-E. }
  AssertRunsOnAll(SrcSetLiteralArg,
    'no-N' + LE + 'E' + LE + 'no-N' + LE + 'no-E' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_LiteralArgumentToConstructor;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetLiteralCtorArg,
    'R' + LE + 'no-G' + LE + 'B' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_EqualityWithLiteral;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetEquality,
    'empty' + LE + 'not-empty2' + LE + 'match' + LE + 'equal' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_ForIn_PrintsMembers;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcForInSet, '0' + LE + '2' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_RangeLiteral_Membership;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { [m1..m3]: m0=n m2=y m3=y m4=n; [m0,m2..m4,m7]: m1=n m2=y m7=y }
  AssertRunsOnAll(SrcSetRange,
    'n' + LE + 'y' + LE + 'y' + LE + 'n' + LE +
    'n' + LE + 'y' + LE + 'y' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_SubsetSuperset;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { s<=t, t<=s, s>=t, t>=s, s<=s }
  AssertRunsOnAll(SrcSetSubset,
    'True' + LE + 'False' + LE + 'False' + LE + 'True' + LE + 'True' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set64_InOperator_HighBit;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSet64InOp,
    'yes40' + LE + 'no00' + LE + 'no31' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set64_IncludeExclude;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSet64InclExcl,
    'got40' + LE + 'got01' + LE + 'gone40' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set64_Union;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSet64UnionE2E,
    '0' + LE + '1' + LE + '40' + LE + '47' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set64_ForIn;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSet64ForIn,
    '2' + LE + '40' + LE + '47' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ set of Byte — ordinal-based sets (issue #105)                       }
{ ------------------------------------------------------------------ }

const
  SrcSetOfByteIncExcl = '''
    program Prg;
    type TByteFlags = set of Byte;
    var F: TByteFlags;
    begin
      F := [];
      Include(F, 3);
      Include(F, 100);
      if 3 in F then WriteLn('3');
      if 100 in F then WriteLn('100');
      if 50 in F then WriteLn('50');
      Exclude(F, 3);
      if 3 in F then WriteLn('3again')
    end.
    ''';

  SrcSetOfByteIn = '''
    program Prg;
    type TByteFlags = set of Byte;
    var F: TByteFlags;
    begin
      F := [1, 5, 200];
      if 1 in F then WriteLn('1');
      if 2 in F then WriteLn('2');
      if 5 in F then WriteLn('5');
      if 200 in F then WriteLn('200')
    end.
    ''';

  SrcSetOfByteRange = '''
    program Prg;
    type TByteFlags = set of Byte;
    var F: TByteFlags;
        I: Int;
    begin
      F := [10..15];
      for I := 8 to 17 do
        if I in F then
          WriteLn(I)
    end.
    ''';

  SrcSetOfByteUnion = '''
    program Prg;
    type TByteFlags = set of Byte;
    var A, B, C: TByteFlags;
    begin
      A := [1, 2];
      B := [2, 3];
      C := A + B;
      if 1 in C then WriteLn('1');
      if 2 in C then WriteLn('2');
      if 3 in C then WriteLn('3');
      if 4 in C then WriteLn('4')
    end.
    ''';

procedure TE2ESetOpsTests.TestRun_SetOfByte_IncludeExclude;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetOfByteIncExcl,
    '3' + LE + '100' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfByte_InOperator;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetOfByteIn,
    '1' + LE + '5' + LE + '200' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfByte_RangeLiteral;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetOfByteRange,
    '10' + LE + '11' + LE + '12' + LE + '13' + LE + '14' + LE + '15' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfByte_Union;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcSetOfByteUnion,
    '1' + LE + '2' + LE + '3' + LE, 0);
end;

{ ---- const-decl set literals (integer literals + ranges) ---- }

procedure TE2ESetOpsTests.TestRun_ConstSet_IntLiterals;
const Src = '''
    program P;
    type TByteSet = set of Byte;
    const C: TByteSet = [1, 2, 3];
    begin
      if 2 in C then WriteLn('y') else WriteLn('n');
      if 5 in C then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'n' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_ConstSet_IntRange;
const Src = '''
    program P;
    type TByteSet = set of Byte;
    const C: TByteSet = [1..3];
    var I: Int;
    begin
      for I := 0 to 4 do
        if I in C then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'n' + LE + 'y' + LE + 'y' + LE + 'y' + LE + 'n' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_ConstSet_MixedRangeAndLiteral;
const Src = '''
    program P;
    type TByteSet = set of Byte;
    const C: TByteSet = [10..12, 20];
    begin
      if 11 in C then WriteLn('y') else WriteLn('n');
      if 20 in C then WriteLn('y') else WriteLn('n');
      if 15 in C then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'y' + LE + 'n' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_ConstSet_JumboWithRange;
{ Edge case: a jumbo (>64-member) Byte set built from a const with a range and
  high values — exercises the byte-bitmap const path. }
const Src = '''
    program P;
    type TByteSet = set of Byte;
    const C: TByteSet = [200, 201..205, 0];
    begin
      if 203 in C then WriteLn('y') else WriteLn('n');
      if 0 in C then WriteLn('y') else WriteLn('n');
      if 100 in C then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'y' + LE + 'n' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_ConstSet_EnumStillWorks;
{ Regression: enum-member const sets (the original supported form) still work. }
const Src = '''
    program P;
    type
      TColor = (Red, Green, Blue, Yellow);
      TColors = set of TColor;
    const Warm: TColors = [Red, Yellow];
    begin
      if Red in Warm then WriteLn('y') else WriteLn('n');
      if Green in Warm then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'n' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfSubrange_0to255;
{ Integer-subrange base type 'set of 0..255' — equivalent to set of Byte. }
const Src = '''
    program P;
    var s: set of 0..255;
    begin
      s := [10, 20, 200];
      if 20 in s then WriteLn('y') else WriteLn('n');
      if 50 in s then WriteLn('y') else WriteLn('n');
      Include(s, 50);
      if 50 in s then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'n' + LE + 'y' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfSubrange_TypeDecl;
{ 'type T = set of 0..63' (small, <=64-bit path) + range literal. }
const Src = '''
    program P;
    type TS = set of 0..63;
    var s: TS;
    begin
      s := [3..7];
      if 5 in s then WriteLn('y') else WriteLn('n');
      if 63 in s then WriteLn('y') else WriteLn('n');
      Include(s, 63);
      if 63 in s then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'n' + LE + 'y' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfSubrange_NamedConstBounds;
{ Subrange bounds may be named constants: set of Lo..Hi. }
const Src = '''
    program P;
    const Lo = 0; Hi = 100;
    var s: set of Lo..Hi;
    begin
      s := [50];
      if 50 in s then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfBoolean_Membership;
{ set of Boolean: a Boolean operand on the left of 'in' (True in s) and as the
  Include/Exclude element. }
const Src = '''
    program P;
    var s: set of Boolean; b: Boolean;
    begin
      s := [True];
      if True in s then WriteLn('y') else WriteLn('n');
      if False in s then WriteLn('y') else WriteLn('n');
      Include(s, False);
      b := False;
      if b in s then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'n' + LE + 'y' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_LiteralIntoStaticArrayElement;
const Src = '''
    program P;
    type TE = (eA, eB, eC, eD); TS = set of TE;
    var A: array[0..2] of TS;
    begin
      A[0] := [eA, eC];
      A[1] := [];
      A[2] := A[0] + [eB];
      if eC in A[0] then WriteLn('y') else WriteLn('n');
      if eB in A[0] then WriteLn('y') else WriteLn('n');
      if eA in A[1] then WriteLn('y') else WriteLn('n');
      if eB in A[2] then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'n' + LE + 'n' + LE + 'y' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_Set_LiteralIntoDynArrayElement;
const Src = '''
    program P;
    type TE = (eA, eB, eC, eD); TS = set of TE;
    var S: array of TS;
    begin
      SetLength(S, 2);
      S[0] := [eA, eC];
      S[1] := S[0] + [eB];
      if eA in S[0] then WriteLn('y') else WriteLn('n');
      if eB in S[0] then WriteLn('y') else WriteLn('n');
      if eB in S[1] then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'n' + LE + 'y' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_WideSet_IntoArrayElements;
const Src = '''
    program P;
    type TS = set of 0..63;
    var
      A: array[0..1] of TS;
      D: array of TS;
    begin
      A[0] := [1, 40, 63];
      if 63 in A[0] then WriteLn('y') else WriteLn('n');
      if 40 in A[0] then WriteLn('y') else WriteLn('n');
      if 2 in A[0] then WriteLn('y') else WriteLn('n');
      SetLength(D, 1);
      D[0] := [5, 62];
      if 62 in D[0] then WriteLn('y') else WriteLn('n');
      if 5 in D[0] then WriteLn('y') else WriteLn('n')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'y' + LE + 'y' + LE + 'n' + LE + 'y' + LE + 'y' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_NarrowSet_IntoWideSetDest;
const Src = '''
    program P;
    type
      TS31 = set of 0..31; TWide = set of 0..63;
      TR = record F: TWide; end;
    var
      V: TWide;
      S: TS31;
      A: array[0..1] of TWide;
      D: array of TWide;
      R: TR;

    procedure P1(var W: TWide);
    begin
      W := S;
    end;

    begin
      S := [2, 31];
      { plain assign: extsw of bit 31 smeared bits 32..63 }
      V := S;
      if 40 in V then WriteLn('BAD') else WriteLn('ok');
      if 31 in V then WriteLn('y') else WriteLn('n');
      { static + dynamic array element: no ext at all -> invalid storel }
      A[0] := S;
      if 31 in A[0] then WriteLn('y') else WriteLn('n');
      if 50 in A[0] then WriteLn('BAD') else WriteLn('ok');
      SetLength(D, 1);
      D[0] := S;
      if 31 in D[0] then WriteLn('y') else WriteLn('n');
      if 50 in D[0] then WriteLn('BAD') else WriteLn('ok');
      { var param: storew wrote only the low half, upper bits stale }
      V := [40, 63];
      P1(V);
      if 40 in V then WriteLn('BAD') else WriteLn('ok');
      if 2 in V then WriteLn('y') else WriteLn('n');
      { record field: same extsw smear as the plain assign }
      R.F := S;
      if 31 in R.F then WriteLn('y') else WriteLn('n');
      if 40 in R.F then WriteLn('BAD') else WriteLn('ok')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'ok' + LE + 'y' + LE + 'y' + LE + 'ok' + LE +
    'y' + LE + 'ok' + LE + 'ok' + LE + 'y' + LE + 'y' + LE + 'ok' + LE, 0);
end;

{ BUG-20260722-set-range-in-call-arg: ranges in set-literal arguments, to
  free routines, methods, static methods and an overload set, at the
  enum's boundary members. }
procedure TE2ESetOpsTests.TestRun_SetLiteralArg_WithRange;
const Src = '''
    program P;
    type
      TC = (cRed, cGreen, cBlue, cWhite);
      TCs = set of TC;
      TD = (dX, dY);
      TDs = set of TD;
      TBox = class
        procedure Chk(S: TCs; C: TC);
        static function SCard(S: TCs): Int;
      end;
    function Card(S: TCs): Int; overload;
    var C: TC;
    begin
      Result := 0;
      for C in S do Result := Result + 1
    end;
    function Card(S: TDs): Int; overload;
    begin
      Result := 100
    end;
    procedure Chk(S: TCs; C: TC);
    begin
      WriteLn(C in S)
    end;
    procedure TBox.Chk(S: TCs; C: TC);
    begin
      WriteLn(C in S)
    end;
    static function TBox.SCard(S: TCs): Int;
    begin
      Result := Card(S)
    end;
    var B: TBox;
    begin
      Chk([cRed..cBlue], cGreen);
      Chk([cGreen..cWhite], cRed);
      B := TBox.Create();
      B.Chk([cRed, cGreen..cBlue], cBlue);
      B.Chk([cRed, cGreen..cBlue], cWhite);
      WriteLn(Card([cRed..cWhite]), ' ', Card([cWhite..cWhite]), ' ',
        Card([dX..dY]), ' ', TBox.SCard([cRed, cBlue..cWhite]))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True' + LE + 'False' + LE + 'True' + LE + 'False' + LE +
    '4 1 100 3' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetLiteralArg_MethodCalls;
const Src = '''
    program P;
    type
      TC = (cRed, cGreen, cBlue);
      TCs = set of TC;
      TBox = class
      public
        procedure Chk(S: TCs; C: TC);
        procedure ChkC(const S: TCs; C: TC);
        function Card(S: TCs): Int;
        procedure Drv();
        static function SCard(S: TCs): Int;
      end;
    procedure TBox.Chk(S: TCs; C: TC);
    begin
      WriteLn(C in S)
    end;
    procedure TBox.ChkC(const S: TCs; C: TC);
    begin
      WriteLn(C in S)
    end;
    function TBox.Card(S: TCs): Int;
    var C: TC;
    begin
      Result := 0;
      for C in S do Result := Result + 1
    end;
    procedure TBox.Drv();
    begin
      Chk([cRed], cRed);               { implicit-Self, stmt position }
      WriteLn(Card([cGreen, cBlue]))   { implicit-Self, expr position }
    end;
    static function TBox.SCard(S: TCs): Int;
    var C: TC;
    begin
      Result := 0;
      for C in S do Result := Result + 1
    end;
    var B: TBox;
    begin
      B := TBox.Create();
      B.Chk([cRed, cBlue], cBlue);       { value param, stmt position }
      B.Chk([cRed, cBlue], cGreen);
      B.ChkC([cRed], cRed);              { const param }
      B.Chk([], cRed);                   { empty literal }
      WriteLn(B.Card([cRed, cGreen]));   { expr position }
      B.Drv();
      WriteLn(TBox.SCard([cRed, cBlue])) { static call, expr position }
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True' + LE + 'False' + LE + 'True' + LE + 'False' + LE + '2' + LE +
    'True' + LE + '2' + LE + '2' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetLiteralArg_ProcFieldCalls;
const Src = '''
    program P;
    type
      TC = (cRed, cGreen, cBlue);
      TCs = set of TC;
      TP = procedure(S: TCs; C: TC);
      TF = function(S: TCs): Boolean;
      TM = procedure(S: TCs; C: TC) of object;
      TRf = reference to procedure(S: TCs; C: TC);
      TRec = record
        FP: TP;
        FF: TF;
      end;
      THandler = class
      public
        procedure Show(S: TCs; C: TC);
      end;
      TInner = class
      public
        FP: TP;
        FF: TF;
      end;
      TBox = class
      public
        FP: TP;
        FF: TF;
        FM: TM;
        FR: TRf;
        R: TRec;
        Inner: TInner;
        procedure Drv();
      end;
    procedure Show(S: TCs; C: TC);
    begin
      WriteLn(C in S)
    end;
    function HasRed(S: TCs): Boolean;
    begin
      Result := cRed in S
    end;
    procedure THandler.Show(S: TCs; C: TC);
    begin
      WriteLn(C in S)
    end;
    procedure TBox.Drv();
    begin
      Self.FP([cGreen], cGreen);        { explicit Self, stmt }
      WriteLn(Self.FF([cBlue]));        { explicit Self, expr }
      WriteLn(Inner.FF([cRed]));        { implicit-Self field base, expr }
      FP([cBlue], cBlue)                { implicit Self (already worked) }
    end;
    var
      B: TBox;
      H: THandler;
      R: TRec;
    begin
      B := TBox.Create();
      H := THandler.Create();
      B.Inner := TInner.Create();
      B.FP := @Show;
      B.FF := @HasRed;
      B.FM := @H.Show;
      B.FR := procedure(S: TCs; C: TC)
        begin
          WriteLn(C in S)
        end;
      B.R.FP := @Show;
      B.R.FF := @HasRed;
      B.Inner.FP := @Show;
      B.Inner.FF := @HasRed;
      R.FP := @Show;
      R.FF := @HasRed;
      B.FP([cRed], cRed);               { class var, stmt }
      B.FP([cGreen, cBlue], cRed);
      WriteLn(B.FF([cRed, cBlue]));     { class var, expr }
      B.FM([cRed], cRed);               { of object }
      B.FR([cBlue], cBlue);             { reference to }
      B.FP([], cRed);                   { empty literal }
      R.FP([cGreen], cGreen);           { record var, stmt }
      WriteLn(R.FF([cGreen]));          { record var, expr }
      B.R.FP([cRed], cRed);             { record field of class, stmt }
      WriteLn(B.R.FF([cRed]));          { record field of class, expr }
      B.Inner.FP([cBlue], cBlue);       { chained, stmt }
      WriteLn(B.Inner.FF([cGreen]));    { chained, expr }
      B.Drv();
      B.FR := nil;
      B.Inner.Free();
      H.Free();
      B.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'True' + LE + 'False' + LE + 'True' + LE + 'True' + LE + 'True' + LE +
    'False' + LE + 'True' + LE + 'False' + LE + 'True' + LE + 'True' + LE +
    'True' + LE + 'False' + LE +
    'True' + LE + 'False' + LE + 'True' + LE + 'True' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_IncludeExclude_FieldArrayElem;
const Src = '''
    program P;
    type
      TC = (cA, cB, cC, cD, cE);
      TCs = set of TC;
      THold = class
      public
        FArr: array[0..1] of TCs;
        FDyn: array of TCs;
      end;
    var H: THold;
    begin
      H := THold.Create();
      H.FArr[0] := [cA];
      H.FArr[1] := [cB];
      Include(H.FArr[1], cD);       { must target element 1 }
      Exclude(H.FArr[1], cB);
      if cD in H.FArr[1] then WriteLn('i')  else WriteLn('.');
      if cB in H.FArr[1] then WriteLn('.')  else WriteLn('x');
      if cA in H.FArr[0] then WriteLn('k')  else WriteLn('.');
      if cD in H.FArr[0] then WriteLn('.')  else WriteLn('c');
      SetLength(H.FDyn, 2);
      H.FDyn[0] := [cA];
      H.FDyn[1] := [cB];
      Include(H.FDyn[1], cE);
      if cE in H.FDyn[1] then WriteLn('d')  else WriteLn('.');
      if cA in H.FDyn[0] then WriteLn('e')  else WriteLn('.')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'i' + LE + 'x' + LE + 'k' + LE + 'c' + LE + 'd' + LE + 'e' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfExplicitOrdinalEnum_Membership;
const Src = '''
    program P;
    type
      TSm = (sA = 5, sB = 10);
      TSmSet = set of TSm;
    const
      CB = [sB];
    var
      S: set of TSm;
      T: TSmSet;
      E: TSm;
      N: Int;
    begin
      S := [sB];
      if sB in S then WriteLn('y') else WriteLn('n');
      if sA in S then WriteLn('y') else WriteLn('n');
      Include(S, sA);
      if sA in S then WriteLn('y') else WriteLn('n');
      Exclude(S, sB);
      if sB in S then WriteLn('y') else WriteLn('n');
      T := CB;
      if sB in T then WriteLn('y') else WriteLn('n');
      N := 0;
      T := [sA, sB];
      for E in T do N := N + Ord(E);
      WriteLn(N);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'y' + LE + 'n' + LE + 'y' + LE + 'n' + LE + 'y' + LE + '15' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfExplicitOrdinalEnum_JumboOrdinal;
const Src = '''
    program P;
    type TSm = (sA = 3, sB = 70, sC = 200);
    var S: set of TSm;
    begin
      S := [sB];
      Include(S, sC);
      if sA in S then WriteLn('y') else WriteLn('n');
      if sB in S then WriteLn('y') else WriteLn('n');
      if sC in S then WriteLn('y') else WriteLn('n');
      Exclude(S, sB);
      if sB in S then WriteLn('y') else WriteLn('n');
      WriteLn(SizeOf(S));   { bits 0..200 = 26 bytes, rounded to 8 }
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'n' + LE + 'y' + LE + 'y' + LE + 'n' + LE + '32' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_IntegerInSetLiteral;
const
  Src = '''
    program P;
    var I, J: Int; N: Int64; W: UInt16; S: Int16;
    begin
      J := 7;
      for I := -1 to 9 do
        if I in [1, 2, 5..6, J] then Write(I, ' ');
      WriteLn();
      I := 300;  WriteLn(I in [1, 2], ' ', I in [0..255]);
      I := 44;   WriteLn(I in [1, 2], ' ', I in [0..255], ' ', I in [44]);
      N := 5000000000; WriteLn(N in [0..255]);
      N := 200;  WriteLn(N in [3..5, 200]);
      W := 65535; WriteLn(W in [255]);
      S := -2;   WriteLn(S in [0..255], ' ', (S + 3) in [1])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '1 2 5 6 7 ' + LineEnding +
    'False False' + LineEnding +
    'False True True' + LineEnding +
    'False' + LineEnding +
    'True' + LineEnding +
    'False' + LineEnding +
    'False True' + LineEnding, 0);
end;

procedure TE2ESetOpsTests.TestRun_Sets_Combined;
const
  {
    Sets end to end, leak-checked: range literals ([1..3], [3..3], mixed
    [1, 4..6, 10], []) passed straight to a set parameter, in / Include /
    Exclude / + - * = <> on a small enum set, a typed set constant, set
    literals through procedural fields and a plain call, a full 64-member set
    (8 bytes) with every operator, and set of Byte including a member above 63.
    A range in a set literal outside an assignment used to be rejected by the
    semantic pass ("Unknown expression node"). }
  Src = '''
    program Sets;
    type
      TDir = (dNorth, dSouth, dEast, dWest);
      TDirSet = set of TDir;
      TNum = 0..15;
      TNumSet = set of TNum;
      TBig = (b00,b01,b02,b03,b04,b05,b06,b07,b08,b09,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63);
      TBigSet = set of TBig;
      TByteFlags = set of Byte;
      TP = procedure(S: TDirSet; D: TDir);
      TF = function(S: TDirSet): Boolean;
      TFoo = class
        FP: TP;
        FF: TF;
      end;
    const
      NE: TDirSet = [dNorth, dEast];
    procedure ShowSet(S: TDirSet; D: TDir);
    begin
      WriteLn('show ', D in S, ' ', dSouth in S)
    end;
    function HasEast(S: TDirSet): Boolean;
    begin
      Result := dEast in S
    end;
    function Mask(S: TNumSet): Int64;
    var I: TNum;
    begin
      Result := 0;
      for I := 0 to 15 do
        if I in S then Result := Result + (Int64(1) shl I)
    end;
    var
      S, T, Empty: TDirSet; N: TNumSet; F: TFoo;
      A, B: TBigSet; Z: TByteFlags; Z2: TByteFlags; I: Int;
    begin
      WriteLn(Mask([1..3]), ' ', Mask([3..3]), ' ', Mask([1, 4..6, 10]), ' ', Mask([]));
      S := [dNorth];
      T := [dNorth, dEast];
      WriteLn(dNorth in S, ' ', dEast in S, ' ', dEast in T);
      Include(S, dWest);
      Exclude(T, dNorth);
      WriteLn(dWest in S, ' ', dNorth in T, ' ', dEast in T);
      WriteLn(dEast in (S + T), ' ', dWest in (S - [dWest]), ' ', dEast in (S * T));
      WriteLn(S = [dNorth, dWest], ' ', S <> [dNorth, dWest], ' ', Empty = [], ' ', S = []);
      WriteLn(NE = [dNorth, dEast], ' ', HasEast(NE), ' ', HasEast([dNorth, dEast]));
      F := TFoo.Create();
      F.FP := @ShowSet;
      F.FF := @HasEast;
      F.FP([dNorth, dEast], dNorth);
      WriteLn(F.FF([dEast]));
      ShowSet([dSouth], dWest);
      A := [b00, b63];
      B := [b31, b32, b63];
      WriteLn(SizeOf(TBigSet), ' ', b63 in A, ' ', b32 in A, ' ', b62 in A);
      Include(A, b40);
      Exclude(A, b00);
      WriteLn(b40 in A, ' ', b00 in A, ' ', b31 in (A + B), ' ', b63 in (A * B), ' ', b63 in (A - B));
      WriteLn(A = [b40, b63], ' ', A <> B);
      Z := [1, 2, 3];
      Z2 := [1..5];
      WriteLn(2 in Z, ' ', 9 in Z, ' ', 5 in Z2, ' ', 6 in Z2);
      Include(Z, 200);
      Z2 := Z + [3, 4];
      I := 0;
      for I := 0 to 255 do
        if I in Z2 then Write(I, ' ');
      WriteLn();
      F.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '14 8 1138 0' + LE +
    'True False True' + LE +
    'True False True' + LE +
    'True False False' + LE +
    'True False True False' + LE +
    'True True True' + LE +
    'show True False' + LE +
    'True' + LE +
    'show False True' + LE +
    '8 True False False' + LE +
    'True False True True False' + LE +
    'True True' + LE +
    'True False True False' + LE +
    '1 2 3 4 200 ' + LE, 0);
  AssertLeakFreeOnAll(Src, '1 2 3 4 200');
end;

procedure TE2ESetOpsTests.TestCompile_WriteOfSet_Rejected;
const
  Src = '''
    program P;
    type
      TEn = (eA, eB);
      TS = set of TEn;
    var S: TS;
    begin
      S := [eA];
      WriteLn(S)
    end.
    ''';
var
  BinFile, ToolOut: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Rc := CompileNativeCLI(Src, False, '', BinFile, ToolOut);
  AssertEquals('compiler exit code (out: ' + ToolOut + ')', 1, Rc);
  AssertTrue('diagnostic names the set type: ' + ToolOut,
    Pos('Cannot pass a value of type ''TS'' to ''WriteLn''', ToolOut) >= 0);
end;

procedure TE2ESetOpsTests.TestRun_SetOfQualifiedEnum_ColdAndWarm;
const
  BaseSrc = '''
    unit setbase;
    interface
    type
      TEn = (eA, eB, eC);
    implementation
    end.
    ''';
  UserSrc = '''
    unit setuser;
    interface
    uses setbase;
    type
      TEn = (uA);
      TSet = set of setbase.TEn;
    function All(): TSet;
    implementation
    function All(): TSet;
    begin Result := [eA, eB, eC] end;
    end.
    ''';
  Prog = '''
    program P;
    uses setbase, setuser;
    type
      TEn = (pA, pB);
      TUnitSet = set of setbase.TEn;
      TOwnSet = set of TEn;
      TRec = record F: set of setbase.TEn; end;
    var
      U: TUnitSet;
      O: TOwnSet;
      V: set of setbase.TEn;
      R: TRec;
      E: setbase.TEn;
    procedure Show(const S: TUnitSet);
    var X: setbase.TEn;
    begin
      for X in S do Write(Ord(X), ' ');
      WriteLn()
    end;
    begin
      U := [eA, eC];
      O := [pB];
      V := U + [eB];
      R.F := [eC];
      E := eC;
      Show(U);
      Show(V);
      Show(All());
      WriteLn(E in U, ' ', eB in U, ' ', pB in O, ' ', eC in R.F)
    end.
    ''';
  Expected = '0 2 ' + LE + '0 1 2 ' + LE + '0 1 2 ' + LE +
    'True False True True' + LE;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnits(BaseSrc, UserSrc, Prog, Output, RCode));
  AssertEquals('cold', Expected, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(Prog, Output, RCode));
  AssertEquals('warm', Expected, Output);
end;

procedure TE2ESetOpsTests.TestRun_SetOfEnumSubrange_ColdAndWarm;
const
  USrc = '''
    unit esu;
    interface
    type TEn = (eA, eB, eC, eD, eE);
      TSub = eB..eD;
      TUS = set of TSub;
    var Cached: TUS = [eC, eD];
    implementation
    end.
    ''';
  Prog = '''
    program P;
    uses esu;
    type
      TOther = (xA, eC);
      TSet = set of TSub;
    var
      S, T: TSet;
      U: TSub;
      E: TEn;
      Host: set of TEn;
    procedure F(X: TSub); begin Write('F', Ord(X), ' ') end;
    procedure Show(const X: TSet);
    var M: TEn;
    begin
      for M in X do Write(Ord(M), ' ');
      WriteLn('.')
    end;
    begin
      U := eC;
      E := eD;
      F(eC); F(U); F(E);
      WriteLn();
      S := [eC]; Show(S);
      S := [U, E]; Show(S);
      Show([eB, eD]); Show([eB..eD]); Show([]);
      for U in Cached do Write(Ord(U), ';');
      WriteLn();
      Include(S, eB); Exclude(S, E);
      T := S + [eD] - [eB];
      Show(T);
      U := eC;
      E := eA;
      WriteLn(U in S, ' ', eB in S, ' ', E in S, ' ', U in [eA, TEn.eC], ' ',
        S = [eB, U]);
      Host := [eA]; Include(Host, U);
      WriteLn(U in Host, ' ', TEn.eB in Host);
      case U of
        eB: WriteLn('b');
        eC: WriteLn('c')
      end;
      for U := eB to eD do Write(Ord(U), ' ');
      WriteLn(TSub.NameOf(eC))
    end.
    ''';
  Expected = 'F2 F2 F3 ' + LE + '2 .' + LE + '2 3 .' + LE + '1 3 .' + LE +
    '1 2 3 .' + LE + '.' + LE + '2;3;' + LE + '2 3 .' + LE +
    'True True False True True' + LE + 'True False' + LE + 'c' + LE +
    '1 2 3 eC' + LE;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('cold: ' + Output,
    CompileAndRunWithUnit('esu', USrc, Prog, Output, RCode));
  AssertEquals('cold', Expected, Output);
  AssertTrue('warm: ' + Output, CompileAndRunInScratch(Prog, Output, RCode));
  AssertEquals('warm', Expected, Output);
end;

procedure TE2ESetOpsTests.TestCompile_SetOfEnumSubrange_OutsideMember_Rejected;
const
  Head = '''
    program P;
    type
      TEn = (eA, eB, eC);
      TSub = eB..eC;
      TS = set of TSub;
    var S: TS;
    procedure F(const X: TS); begin end;

    ''';
  Bad: array[0..4] of string = ('begin S := [eA] end.',
    'begin S := [eA..eB] end.', 'begin F([eA]) end.',
    'begin Include(S, eA) end.', 'const K: TS = [eA]; begin end.');
var
  BinFile, ToolOut: string;
  I: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  for I := 0 to 4 do
  begin
    AssertEquals(Bad[I] + ': exit code (out: ' + ToolOut + ')', 1,
      CompileNativeCLI(Head + Bad[I], False, '', BinFile, ToolOut));
    AssertTrue(Bad[I] + ': ' + ToolOut,
      Pos('Constant 0 is out of range for ''TSub''', ToolOut) >= 0)
  end
end;

procedure TE2ESetOpsTests.TestRun_RangeOverExplicitOrdinals;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      TEn = (eP = 5, eQ = 7, eR = 70);
      TS = set of TEn;
    const K: TS = [eP..eQ];
    var
      S: TS;
      E: TEn;
    begin
      S := [eP..eQ];
      for E in S do Write(Ord(E), ' ');
      S := [eQ..eR];
      E := eQ;
      WriteLn(K = [eP..eQ], ' ', eP in S, ' ', eR in S, ' ',
        E in [eP..eQ], ' ', E in [eR..eR])
    end.
    ''', '5 6 7 True False True True False' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SharedMemberName_FollowsSetType;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      TEn = (eA, eB, eC, eD);
      TOther = (xA, eD, eC);
      TOS = set of TOther;
      TS = set of TEn;
    const
      K: TS = [eC, eA];
      R: TS = [eC..eD];
      O: TOS = [eC..eC];
    var
      S: TS = [eD];
      E: TEn;
    procedure Show(const X: TS);
    begin
      for E in X do Write(Ord(E), ' ');
      WriteLn('.')
    end;
    begin
      Show(K);
      Show(R);
      Show(S);
      Include(S, eC);
      Exclude(S, eD);
      Show(S);
      WriteLn(TOther.eC in O, ' ', TOther.eD in O)
    end.
    ''', '0 2 .' + LE + '2 3 .' + LE + '3 .' + LE + '2 .' + LE +
    'True False' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetConstantExpressions;
const
  Src = '''
    program P;
    type
      TE = (eA, eB, eC);
      TS = set of TE;
      TS2 = set of TE;
      TB = set of Byte;
      TR = record S: TS; N: Int; end;
    const
      X = [eA];
      Y: TS = X;
      Y2: TS2 = Y;
      Sum: TS = Y + [eA, eB];
      Dif = Sum - Y;
      Mul = Sum * Y + [eC];
      Lit: TS = [eA..eC] - Y;
      Big: TB = [1, 200..210];
      Big2: TB = Big + [255] - [205];
      Big3 = Big2 * Big;
      None: TB = Big - Big;
      R: TR = (S: Y + [eC]; N: 5);
    var
      V: TS = X;
      W: TB = Big + [2];

    procedure Show(S: TS);
    begin
      WriteLn(Ord(eA in S), Ord(eB in S), Ord(eC in S));
    end;

    procedure Local();
    const
      L = Sum + [eC];
      M = Big2 + [7];
    begin
      Show(L);
      WriteLn(Ord(7 in M), Ord(255 in M), Ord(205 in M));
    end;

    begin
      Show(X); Show(Y); Show(Y2); Show(Sum); Show(Dif); Show(Mul); Show(Lit);
      WriteLn(Ord(1 in Big2), Ord(205 in Big2), Ord(210 in Big2), Ord(255 in Big2));
      WriteLn(Ord(255 in Big3), Ord(210 in Big3), Ord(1 in None));
      Show(R.S); Show(V);
      WriteLn(Ord(2 in W), Ord(200 in W), Ord(3 in W));
      Local();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '100' + LE +
    '100' + LE +
    '100' + LE +
    '110' + LE +
    '010' + LE +
    '101' + LE +
    '011' + LE +
    '1011' + LE +
    '010' + LE +
    '101' + LE +
    '100' + LE +
    '110' + LE +
    '111' + LE +
    '110' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetConstantAsMember;
const
  Src = '''
    program P;
    type
      TE = (eA, eB, eC);
      TS = set of TE;
      TB = set of Byte;
      T = class
      public const
        S = [eA, eB];
        U: TS = [eC];
        J: TB = [3, 100];
        K = J + [7];
        procedure Go();
      end;
      TR = record
        N: Int;
        const Q = [eB];
      end;
      TG<X> = class
      public const
        S = [eA, eC];
        procedure Go();
      end;
    const
      Z: TB = T.J + [9];
    var
      B: TB;
      O: T;

    procedure T.Go();
    begin
      WriteLn(Ord(eA in S), Ord(eC in U), Ord(100 in J), Ord(7 in K), Ord(9 in K));
    end;

    procedure TG<X>.Go();
    begin
      WriteLn(Ord(eA in S), Ord(eB in S), Ord(eC in S));
    end;

    begin
      WriteLn(Ord(eA in T.S), Ord(eC in T.S), Ord(eC in T.U), Ord(eB in TR.Q));
      WriteLn(Ord(3 in T.J), Ord(4 in T.J), Ord(7 in T.K), Ord(9 in Z));
      B := T.J + [5];
      O := T.Create();
      WriteLn(Ord(5 in B), Ord(100 in B), Ord(100 in O.J), Ord(eB in O.S));
      O.Go();
      TG<Int32>.Create().Go();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1011' + LE +
    '1011' + LE +
    '1111' + LE +
    '11110' + LE +
    '101' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetConstant_OfLiteralsOnly;
const
  Src = '''
    program P;
    type TE = (a, b, c); TS = set of TE;
    const N = [a] + [b]; M = [b..c] - []; K = [] + [c]; J: TS = [a]; L = [a] + J + [c];
    begin WriteLn(a in N, c in N, b in M, c in K, b in L, c in L) end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'TrueFalseTrueTrueFalseTrue' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_SetConstant_NamedByMemberConstant;
const
  Src = '''
    program P;
    type TE = (a, b, c); TS = set of TE; TB = set of Byte;
    const X: TS = [a]; J: TB = [5, 200]; EE = b; Y: TS = Z + [b]; Z: TS = [c];
    type
      T = class
        const M: TS = X; const K = X + [c]; const B: TB = J - [5]; const E = EE; const L = Y;
      end;
      R = record const M: TS = T.M + [b]; end;
    const W = T.M + [c];
    procedure Local();
    const X: TS = [c];
    type L = record const M = X; end;
    begin
      WriteLn(c in L.M, a in L.M)
    end;
    begin
      WriteLn(a in T.M, b in T.M, c in T.K, 200 in T.B, 5 in T.B, Ord(T.E), c in T.L);
      WriteLn(a in R.M, b in R.M, c in R.M, c in W);
      Local()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'TrueFalseTrueTrueFalse1True' + LE +
    'TrueTrueFalseTrue' + LE +
    'TrueFalse' + LE, 0);
end;

procedure TE2ESetOpsTests.TestRun_In_OperandsInOrder;
const
  Src = '''
    program InOrder;
    uses
      SysUtils;
    type
      TFew = set of 0..7;
    var
      L: string;
    function I(K: Int): Int;
    begin
      L := L + IntToStr(K);
      Result := K
    end;
    function Few(K: Int): TFew;
    begin
      L := L + IntToStr(K);
      Result := [K]
    end;
    procedure Q(A: Boolean);
    begin
      WriteLn(A, ' ', L);
      L := ''
    end;
    begin
      Q(I(1) in Few(2));
      Q(I(1) + I(2) in Few(3));
      Q(I(3) in Few(2) + Few(3));
      Q(I(1) in Few(2) * Few(3));
      Q(I(1) in [I(2), I(3)])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'False 12' + LE +
    'True 123' + LE +
    'True 323' + LE +
    'False 123' + LE +
    'False 123' + LE, 0);
end;

initialization
  RegisterTest(TE2ESetOpsTests);

end.
