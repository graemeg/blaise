{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.staticarray;

{ E2E tests for static arrays: compile -> QBE -> cc -> run, assert on stdout.
  Covers inline anonymous array declarations (var A: array[L..H] of T) and
  the named array type alias form (type TArr = array[L..H] of T) introduced
  to fix the missing parser branch. }

interface

uses
  classes, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EStaticArrayTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_ArrayConstant_LiteralForms;
    { GH #287: constants of inline array types assigned to variables, passed
      by value, returned and stored in fields, in every constant form; the
      copy is the variable's own }
    procedure TestRun_InlineArrayConsts_AssignedAndPassed;
    { two routines' own element types of one name keep their own arrays }
    procedure TestRun_InlineArrayConsts_SameNamedLocalElementTypes;
    { BUG-20261203-member-multidim-const-outer-index: a multi-dimensional
      const array declared in a class or record honours every subscript --
      the outer one was ignored (arm64) or its row loaded as a pointer
      (x86-64) -- in an element read, an open-array argument and a for-in }
    procedure TestRun_MemberMultiDimConst_EverySubscript;
    { a member const array, or one row of a multi-dimensional one, copied
      into a record or class field (Rc.R := TK.K1, H.S := TK.KS[I]): arm64
      stopped with 'address of a field access with no field' }
    procedure TestRun_MemberConstArray_CopiedIntoField;
    { GH #274: constants of named array types -- a negative first
      element, a multi-dimensional type in both spellings, string elements
      and an initialised variable -- hold the values written }
    procedure TestRun_NamedArrayConsts_NegativeFirstAndMultiDim;
    { element writes through array fields whose element is a static array
      (plain, managed and object rows) or a one-word reference (metaclass,
      plain procedure); each object a row holds is freed once, when replaced }
    procedure TestRun_FieldArrayElements_RowsAndWordRefs;
    { A value cast to a static-array type of a same-sized array -- TArr(O.FArr),
      TArr(Raw) of an anonymous array -- assigned, passed as an open array,
      iterated and subscripted.  arm64 refused it ("this call form ('TArr')"). }
    procedure TestRun_StaticArrayValueCast;
    { String array constants whose elements name string constants, at
      unit level, in a routine and in a class: each element is the
      constant's value, not its name. }
    procedure TestRun_StringArrayConst_NamedElements;
    { by-value static-array and record params (x86-64 keeps a pointer to
      the callee's copy in the slot: element writes, @A[I], Inc(A[I]) and
      A := B took the slot's own address and wrote over the frame) and
      static-array FIELD stores (x86-64 stored the source's address) }
    procedure TestRun_ByValueAggregateParams_AndArrayFieldStores;
    { the same with String elements: copies retain, the by-value copy
      co-owns its elements (x86-64 shared them at the caller's count and
      freed them under the caller) }
    procedure TestRun_ManagedStaticArrays_CopiesAndParams;
    { a managed static array (array[..] of String / interface / closure)
      through every copy point on both ISAs, leak-free: whole-array stores
      to locals, globals, record and class fields, array elements and dyn
      array elements; by-value, const and var parameters; call results and
      results used as sources; a captured array (P4-8) }
    procedure TestRun_ManagedStaticArrays_EveryForm_Strings;
    procedure TestRun_ManagedStaticArrays_EveryForm_Interfaces;
    procedure TestRun_ManagedStaticArrays_EveryForm_Closures;
    { jumbo-set FIELDS, ELEMENTS and P^ as values -- copied, combined,
      compared, tested -- and jumbo ELEMENT stores, literal sources included
      in a 100k-iteration loop (arm64: 'array element of this width / type') }
    procedure TestRun_JumboSet_FieldsElementsAndElementStores;
    procedure TestRun_FloatElements_DynAndOpenArrays;
    procedure TestRun_DynArray_ManagedElementOverwrite_Releases;
    procedure TestRun_StaticArrays_Combined;
    { array consts local to nested routines, in a procedure and in a
      method: they were referenced and never defined, so the link failed }
    procedure TestRun_NestedRoutineArrayConsts;
    { Inline anonymous declaration (regression: ensure existing behaviour holds) }
    procedure TestRun_AnonymousDecl_ReadWrite;
    procedure TestRun_AnonymousDecl_NonZeroBase;
    procedure TestRun_AnonymousDecl_LowHighLength;
    { BUG-050: a non-zero-LowBound static array WRITE must rebase the index on
      EVERY backend (the existing NonZeroBase test runs QBE-only; the native
      write path ignored the low bound). Runs on all backends. }
    procedure TestRun_NonZeroBase_Write_AllBackends;

    { Named type alias: type TArr = array[L..H] of T }
    procedure TestRun_TypeAlias_BasicReadWrite;
    procedure TestRun_TypeAlias_NonZeroBase;
    procedure TestRun_TypeAlias_AsParam_Length;
    procedure TestRun_TypeAlias_MultipleVarsShareType;
    procedure TestRun_TypeAlias_GlobalAndLocal;
    { A named integer subrange (TIdx = 0..2) used as an array index type:
      array[TIdx] of T resolves to array[0..2] of T (ordinal-indexed). }
    procedure TestRun_NamedSubrange_AsArrayIndex;
    procedure TestRun_NamedSubrange_NonZeroBase_AsArrayIndex;

    { Range-indexed const array: const X: array[L..H] of T = (...) }
    procedure TestRun_ConstArray_RangeIndexed_Strings;
    procedure TestRun_ConstArray_RangeIndexed_Integers;
    { GH #260: a typed-constant static array stored into a record or class
      FIELD (H.R := C, O.I.R := C, A[1].R := C, an implicit-Self field)
      copies the constant's data blob; arm64 stopped with an internal error
      'address of C, which is neither a frame slot nor a global' }
    procedure TestRun_ConstArray_StoredIntoFields;

    { Class-level array constants }
    procedure TestRun_ClassConstArray_RangeIndexed;
    procedure TestRun_ClassConstArray_EnumIndexed;
    { GH #182 follow-up: a class array const indexed by an enum-SUBRANGE type
      expects the subrange's member count and indexes with the subrange's
      ordinal bounds (twin of the unit-level TestRun_Subrange_OfEnum_ConstArray). }
    procedure TestRun_ClassConstArray_EnumSubrangeIndexed;

    { Dynamic array High/Low }
    procedure TestRun_DynArray_High_ReturnsLengthMinusOne;
    procedure TestRun_DynArray_Low_ReturnsZero;

    { Dynamic array for..in }
    procedure TestRun_DynArray_ForIn_IteratesAllElements;
    procedure TestRun_DynArray_ForIn_EmptyArray_NoIterations;
    { GH #233: for-in over an open-array parameter, fed by a static array, a
      dyn array, array literals and an empty literal; Byte, string and
      record elements; a var open array; break and continue. }
    procedure TestRun_OpenArray_ForIn_AllArgumentForms;

    { Multi-dimensional arrays — run on both backends (QBE + native) }
    procedure TestRun_MultiDim_CommaForm_ReadWrite;
    procedure TestRun_MultiDim_ChainedForm_ReadWrite;
    procedure TestRun_MultiDim_NonZeroBounds;
    procedure TestRun_MultiDim_ThreeDimensions;
    procedure TestRun_MultiDim_StringElements_ARC;
    procedure TestRun_MultiDim_MixedNotation;
    { the comma form through fields: a record field, an object field, a
      field one link down, an element method call and an element Free
      (which nils the element), read back in both notations (a comma after
      a field's first index was a parse error) }
    procedure TestRun_MultiDim_CommaForm_ThroughFields;

    { self-cross-compile leg 16: read AND write of an element of an
      implicit-Self STATIC-array field (array[0..N] of string) — the
      FPromoVars pattern in the compiler's own native backend.  Runs on both
      backends AND asserts leak-freedom (the element store retains new /
      releases old, so a mis-emitted base would over-/under-release). }
    procedure TestRun_StaticArrayField_ImplicitSelf_ElementReadWrite;

    { Floating-point array elements — run on both backends (QBE + native).
      Regression: the dyn-array element store used storel/movq for any
      non-integer element, corrupting Double/Single stores. }
    procedure TestRun_DynArray_DoubleElement_ReadWrite;
    procedure TestRun_DynArray_SingleElement_ReadWrite;
    procedure TestRun_StaticArray_DoubleElement_ReadWrite;

    { Multi-dimensional const arrays — run on both backends (QBE + native).
      Comma and nested declaration forms; row-major value layout. }
    procedure TestRun_MultiDimConst_CommaForm_ReadsValues;
    procedure TestRun_MultiDimConst_NestedForm_ReadsValues;
    procedure TestRun_MultiDimConst_ThreeDimensions;

    { Named constant array bounds (issue #109) }
    procedure TestRun_NamedConstBound_Simple;
    procedure TestRun_NamedConstBound_Expression;
    procedure TestRun_NamedConstBound_TypeAlias;

    { Enum-indexed var/type static arrays (issue #114) }
    procedure TestRun_EnumIndex_VarDecl;
    procedure TestRun_EnumIndex_TypeDecl;
    { GH #181 — Boolean is a valid 2-element ordinal index type. }
    procedure TestRun_BooleanIndex_TypeDecl;
    procedure TestRun_BooleanIndex_VarDecl;
    { GH #208 — the same index type in a typed CONSTANT, inline and named. }
    procedure TestRun_BooleanIndex_ConstDecl;
    { multi-dimensional arrays indexed by Boolean, Byte, Int8 and an integer
      subrange, in either position: sizes, bounds, and element round trips }
    procedure TestRun_MultiDim_TypeIndexes;
    { Reading a RECORD element out of a static/dynamic array — the element is a
      value used by reference (whole-record copy, field read).  arm64 leg 32
      hardened its element-read path; this guards the behaviour on QBE + native. }
    procedure TestRun_RecordElement_ReadAndCopy;
    { Reading an element of a 2-D (or deeper) array FIELD — H.FGrid[1][1] where
      FGrid: array[..] of array[..] of T.  The inner element type of the first
      subscript is tyStaticArray; the field-array element-read arms did not
      return its ADDRESS, so 8 bytes of the inner array were loaded as a
      pointer and the outer subscript dereferenced garbage — SIGSEGV on both
      backends (BUG-20260723-2d-field-array-elem-read). }
    procedure TestRun_MultiDimFieldArray_ElementRead;
    { BUG-20260921-const-array-index-out-of-bounds — a constant index outside
      the declared bounds must be REJECTED at compile time.  The IR-only
      harness cannot see this: the point is that no binary is produced at all,
      where previously one was produced that wrote out of bounds (positive
      index) or segfaulted (negative index). }
    procedure TestCompileFails_ConstIndex_AboveHigh;
    procedure TestCompileFails_ConstIndex_Negative;
    procedure TestRun_ConstIndex_BoundaryIndices_StillRun;
    { BUG-20260921-no-compile-time-range-check — a constant outside a
      SUBRANGE or ENUM destination's range must be rejected at compile time.
      Needs the e2e layer: the point is that no binary is produced, where
      previously one was produced that stored an out-of-range value. }
    procedure TestCompileFails_SubrangeAssign_AboveHigh;
    procedure TestCompileFails_SubrangeCtorArg;
    procedure TestRun_SubrangeAndEnumInRange_StillRun;
    { BUG-20260922-explicit-ordinal-enum-array-bounds — array[TEnum] spans
      the enum's MIN..MAX ordinal.  The e2e layer is what proves the store
      lands INSIDE the array: the IR harness cannot see the memory. }
    procedure TestRun_EnumIndex_ExplicitOrdinals_StoreAndRead;
    procedure TestRun_EnumIndex_ExplicitOrdinals_LowHighSizeOfLength;
    procedure TestRun_EnumIndex_ExplicitOrdinals_ForLoopWithGuards;
    procedure TestRun_ConstArray_ExplicitOrdinals_SpanElements;
    procedure TestRun_EnumIndex_ZeroBased_LayoutUnchanged;
    { BUG-20260922-class-const-array-index-unchecked — a constant
      out-of-range index into a CLASS const array must be rejected. }
    procedure TestCompileFails_ClassConstArray_ConstIndex_AboveHigh;
    procedure TestRun_ClassConstArray_ConstIndex_InRange_StillRuns;
    procedure TestRun_RecordConstArray_IntIndexed;
    procedure TestRun_RecordConstArray_EnumIndexed;
    procedure TestRun_RecordConstArray_StringElements;
  end;

implementation

const
  LE = #10;

  SrcAnonReadWrite =
    '''
    program P;
    var A: array[0..2] of Int;
    begin
      A[0] := 10;
      A[1] := 20;
      A[2] := 30;
      WriteLn(A[0]);
      WriteLn(A[1]);
      WriteLn(A[2])
    end.
    ''';

  SrcAnonNonZero =
    '''
    program P;
    var A: array[5..7] of Int;
    begin
      A[5] := 100;
      A[6] := 200;
      A[7] := 300;
      WriteLn(A[5]);
      WriteLn(A[7])
    end.
    ''';

  SrcAnonLowHighLen =
    '''
    program P;
    var A: array[0..4] of Int;
    begin
      WriteLn(Low(A));
      WriteLn(High(A));
      WriteLn(Length(A))
    end.
    ''';

  SrcAliasBasic =
    '''
    program P;
    type
      TTriple = array[0..2] of Int;
    var A: TTriple;
    begin
      A[0] := 1;
      A[1] := 2;
      A[2] := 3;
      WriteLn(A[0]);
      WriteLn(A[1]);
      WriteLn(A[2])
    end.
    ''';

  SrcAliasNonZero =
    '''
    program P;
    type
      TSlice = array[3..5] of Int;
    var S: TSlice;
    begin
      S[3] := 33;
      S[4] := 44;
      S[5] := 55;
      WriteLn(S[3]);
      WriteLn(S[5])
    end.
    ''';

  SrcAliasAsParam =
    '''
    program P;
    type
      TFive = array[0..4] of Int;
    procedure PrintLen(const A: array of Int);
    begin
      WriteLn(Length(A))
    end;
    var B: TFive;
    begin
      PrintLen(B)
    end.
    ''';

  SrcAliasMultiVar =
    '''
    program P;
    type
      TPair = array[0..1] of Int;
    var X, Y: TPair;
    begin
      X[0] := 10; X[1] := 20;
      Y[0] := 30; Y[1] := 40;
      WriteLn(X[0]);
      WriteLn(Y[1])
    end.
    ''';

  SrcAliasGlobalLocal =
    '''
    program P;
    type
      TBuf = array[0..2] of Int;
    var G: TBuf;
    procedure Fill;
    var L: TBuf;
    begin
      L[0] := 7; L[1] := 8; L[2] := 9;
      G[0] := L[0];
      G[2] := L[2]
    end;
    begin
      Fill();
      WriteLn(G[0]);
      WriteLn(G[2])
    end.
    ''';

  { A named integer subrange used as an array index type.  array[TIdx] of T,
    where TIdx = 0..2, must resolve to array[0..2] of T (ordinal-indexed,
    like array[TEnum]).  FPC compiles this; Blaise must too. }
  SrcSubrangeIndex =
    '''
    program P;
    type
      TIdx = 0..2;
      TBuf = array[TIdx] of Int;
    var A: TBuf;
    begin
      A[0] := 11; A[1] := 22; A[2] := 33;
      WriteLn(A[0]);
      WriteLn(A[1]);
      WriteLn(A[2]);
      WriteLn(Length(A))
    end.
    ''';

  { Non-zero-based named subrange index: array[2..4] via a named subrange. }
  SrcSubrangeIndexNonZero =
    '''
    program P;
    type
      TIdx = 2..4;
      TBuf = array[TIdx] of Int;
    var A: TBuf;
    begin
      A[2] := 100; A[3] := 200; A[4] := 300;
      WriteLn(A[2]);
      WriteLn(A[4]);
      WriteLn(Low(A));
      WriteLn(High(A))
    end.
    ''';

{ ------------------------------------------------------------------ }
{ Setup                                                                }
{ ------------------------------------------------------------------ }

procedure TE2EStaticArrayTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-staticarray')
end;

{ ------------------------------------------------------------------ }
{ Tests — anonymous inline declarations                                }
{ ------------------------------------------------------------------ }

procedure TE2EStaticArrayTests.TestRun_NestedRoutineArrayConsts;
const
  Src = '''
    program P;
    type
      TC = class
        procedure M;
      end;
    procedure Outer;
      procedure Inner;
      const Names: array[0..1] of string = ('a', 'b');
        procedure Deeper;
        const Codes: array[0..1] of Int32 = (7, 9);
        begin
          WriteLn(Codes[1])
        end;
      begin
        WriteLn(Names[1]);
        Deeper()
      end;
    begin
      Inner()
    end;
    procedure TC.M;
      procedure Helper;
      const Words: array[0..1] of string = ('x', 'y');
      var
        I: Int;
      begin
        for I := 0 to High(Words) do
          WriteLn(Words[I])
      end;
    begin
      Helper()
    end;
    var
      C: TC;
    begin
      Outer();
      C := TC.Create();
      C.M();
      C.Free()
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('b' + LineEnding + '9' + LineEnding + 'x' + LineEnding + 'y',
    Trim(Output));
end;

procedure TE2EStaticArrayTests.TestRun_StringArrayConst_NamedElements;
const
  Src = '''
    program P;
    const
      A1 = 'ab' + 'cd';
      B1 = 'ef';
      Top: array[0..2] of string = (A1, 'B1', B1);
    type
      TC = class
      public
        const Names: array[0..1] of string = (B1, 'z');
      end;
    procedure Local;
    const
      L1 = 'local';
      Arr: array[0..1] of string = (L1, A1);
    begin
      WriteLn(Arr[0], ' ', Arr[1]);
    end;
    var
      I: Int;
    begin
      for I := 0 to 2 do
        WriteLn(Top[I], ' ', Length(Top[I]));
      Local();
      WriteLn(TC.Names[0], TC.Names[1]);
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('abcd 4' + LineEnding + 'B1 2' + LineEnding + 'ef 2' + LineEnding
    + 'local abcd' + LineEnding + 'efz', Trim(Output));
end;

procedure TE2EStaticArrayTests.TestRun_AnonymousDecl_ReadWrite;
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcAnonReadWrite, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('A[0]=10', '10', Lines.Strings[0]);
    AssertEquals('A[1]=20', '20', Lines.Strings[1]);
    AssertEquals('A[2]=30', '30', Lines.Strings[2]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_AnonymousDecl_NonZeroBase;
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcAnonNonZero, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('A[5]=100', '100', Lines.Strings[0]);
    AssertEquals('A[7]=300', '300', Lines.Strings[1]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_AnonymousDecl_LowHighLength;
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcAnonLowHighLen, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('Low=0',    '0', Lines.Strings[0]);
    AssertEquals('High=4',   '4', Lines.Strings[1]);
    AssertEquals('Length=5', '5', Lines.Strings[2]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_NonZeroBase_Write_AllBackends;
const
  Src = '''
    program P;
    var
      A: array[5..9] of Int;
      I: Int;
    begin
      for I := 5 to 9 do
        A[I] := I * 10;
      WriteLn(A[5], ' ', A[9])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  { A[5]=50, A[9]=90 — the write must rebase index 5→0 on every backend }
  AssertRunsOnAll(Src, '50 90' + Chr(10), 0);
end;

{ ------------------------------------------------------------------ }
{ Tests — named type alias                                             }
{ ------------------------------------------------------------------ }

procedure TE2EStaticArrayTests.TestRun_TypeAlias_BasicReadWrite;
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcAliasBasic, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('A[0]=1', '1', Lines.Strings[0]);
    AssertEquals('A[1]=2', '2', Lines.Strings[1]);
    AssertEquals('A[2]=3', '3', Lines.Strings[2]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_TypeAlias_NonZeroBase;
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcAliasNonZero, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('S[3]=33', '33', Lines.Strings[0]);
    AssertEquals('S[5]=55', '55', Lines.Strings[1]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_TypeAlias_AsParam_Length;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcAliasAsParam, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('Length(TFive)=5', '5', Trim(Output));
end;

procedure TE2EStaticArrayTests.TestRun_TypeAlias_MultipleVarsShareType;
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcAliasMultiVar, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('X[0]=10', '10', Lines.Strings[0]);
    AssertEquals('Y[1]=40', '40', Lines.Strings[1]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_TypeAlias_GlobalAndLocal;
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcAliasGlobalLocal, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('G[0]=7', '7', Lines.Strings[0]);
    AssertEquals('G[2]=9', '9', Lines.Strings[1]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_NamedSubrange_AsArrayIndex;
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcSubrangeIndex, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('A[0]=11', '11', Lines.Strings[0]);
    AssertEquals('A[1]=22', '22', Lines.Strings[1]);
    AssertEquals('A[2]=33', '33', Lines.Strings[2]);
    AssertEquals('Length(A)=3', '3', Lines.Strings[3]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_NamedSubrange_NonZeroBase_AsArrayIndex;
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(SrcSubrangeIndexNonZero, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('A[2]=100', '100', Lines.Strings[0]);
    AssertEquals('A[4]=300', '300', Lines.Strings[1]);
    AssertEquals('Low(A)=2',  '2', Lines.Strings[2]);
    AssertEquals('High(A)=4', '4', Lines.Strings[3]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_ConstArray_RangeIndexed_Strings;
const
  Src =
    '''
    program P;
    const Days: array[0..6] of string = ('Sun', 'Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat');
    var I: Int;
    begin
      WriteLn(Days[0]);
      WriteLn(Days[3]);
      WriteLn(Days[6]);
      I := 5;
      WriteLn(Days[I])
    end.
    ''';
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('Days[0]', 'Sun', Lines.Strings[0]);
    AssertEquals('Days[3]', 'Wed', Lines.Strings[1]);
    AssertEquals('Days[6]', 'Sat', Lines.Strings[2]);
    AssertEquals('Days[5]', 'Fri', Lines.Strings[3]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_ConstArray_RangeIndexed_Integers;
const
  Src =
    '''
    program P;
    const Primes: array[0..4] of Int32 = (2, 3, 5, 7, 11);
    begin
      WriteLn(Primes[0]);
      WriteLn(Primes[2]);
      WriteLn(Primes[4])
    end.
    ''';
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('Primes[0]', '2', Lines.Strings[0]);
    AssertEquals('Primes[2]', '5', Lines.Strings[1]);
    AssertEquals('Primes[4]', '11', Lines.Strings[2]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_ConstArray_StoredIntoFields;
const
  Src =
    '''
    program P;
    type
      T4 = array[0..3] of Byte;
      TRec = record N: Int32; R: T4; end;
      TOuter = record I: TRec; end;
      TObj = class F: T4; G: TRec; procedure Put(); end;
    const CG: T4 = (1, 2, 3, 4);
    procedure TObj.Put();
    const CL: T4 = (5, 6, 7, 8);
    begin
      F := CL;
      G.R := CG;
    end;
    procedure Init(var H: TRec);
    const CL: T4 = (82, 73, 70, 70);
    begin
      H.R := CL;
    end;
    procedure Local();
    const CL: T4 = (9, 10, 11, 12);
    var O: TOuter; A: array[0..1] of TRec;
    begin
      O.I.R := CL;
      A[1].R := CG;
      WriteLn(O.I.R[0], ' ', O.I.R[3], ' ', A[1].R[1], ' ', A[1].R[3]);
    end;
    var Obj: TObj; R: TRec;
    begin
      Init(R);
      WriteLn(R.R[0], ' ', R.R[1], ' ', R.R[3]);
      R.R := CG;
      WriteLn(R.R[0], ' ', R.R[3]);
      Obj := TObj.Create();
      Obj.Put();
      WriteLn(Obj.F[0], ' ', Obj.F[3], ' ', Obj.G.R[0], ' ', Obj.G.R[3]);
      Obj.Free();
      Local();
    end.
    ''';
var Output: string; RCode: Int;
  Lines: TStringList;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertTrue('compile+run', CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  Lines := TStringList.Create();
  try
    Lines.Text := Trim(Output);
    AssertEquals('line count', 4, Lines.Count);
    AssertEquals('local const into var-param field', '82 73 70', Lines.Strings[0]);
    AssertEquals('global const into global record field', '1 4', Lines.Strings[1]);
    AssertEquals('implicit-Self field and Self record field', '5 8 1 4',
      Lines.Strings[2]);
    AssertEquals('nested field and array-element field', '9 12 2 4',
      Lines.Strings[3]);
  finally Lines.Free() end
end;

procedure TE2EStaticArrayTests.TestRun_ClassConstArray_RangeIndexed;
const
  Src =
    '''
    program P;
    type
      TMyDays = class
      public
        const Days: array[0..6] of string =
          ('Sun', 'Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat');
      end;
    var T: TMyDays; I: Int;
    begin
      T := TMyDays.Create();
      WriteLn(T.Days[0]);
      WriteLn(T.Days[1]);
      I := 5;
      WriteLn(T.Days[I]);
      T.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertRunsOnAll(Src,
    'Sun' + Chr(10) + 'Mon' + Chr(10) + 'Fri' + Chr(10), 0);
end;

procedure TE2EStaticArrayTests.TestRun_ClassConstArray_EnumIndexed;
const
  Src =
    '''
    program P;
    type
      TColor = (Red, Green, Blue);
      TPalette = class
      public
        const Names: array[TColor] of string = ('Red', 'Green', 'Blue');
      end;
    var P2: TPalette;
    begin
      P2 := TPalette.Create();
      WriteLn(P2.Names[0]);
      WriteLn(P2.Names[2]);
      P2.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertRunsOnAll(Src, 'Red' + Chr(10) + 'Blue' + Chr(10), 0);
end;

procedure TE2EStaticArrayTests.TestRun_ClassConstArray_EnumSubrangeIndexed;
const
  { Distinct values pin the ordinal-bounds indexing (East = ordinal 1 maps to
    the first element).  Reads via an enum-literal index and via a variable
    index cover both the folded and runtime rebase paths. }
  Src =
    '''
    program P;
    type
      TDirection = (North, East, South, West);
      TTurn = East..South;
      THolder = class
      public
        const Names: array[TTurn] of string = ('east', 'south');
      end;
    var
      H: THolder;
      T: TTurn;
    begin
      H := THolder.Create();
      WriteLn(H.Names[East]);
      T := South;
      WriteLn(H.Names[T]);
      H.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  AssertRunsOnAll(Src, 'east' + Chr(10) + 'south' + Chr(10), 0);
end;

procedure TE2EStaticArrayTests.TestRun_DynArray_High_ReturnsLengthMinusOne;
const Src =
  '''
  program P;
  type Tar = array of Int;
  var ar: Tar;
  begin
    SetLength(ar, 15);
    WriteLn(High(ar));
  end.
  ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRun(Src, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('High of 15-element array is 14', '14', Trim(Output));
end;

procedure TE2EStaticArrayTests.TestRun_DynArray_Low_ReturnsZero;
const Src =
  '''
  program P;
  type Tar = array of Int;
  var ar: Tar;
  begin
    SetLength(ar, 15);
    WriteLn(Low(ar));
  end.
  ''';
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run', CompileAndRun(Src, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('Low of dynamic array is always 0', '0', Trim(Output));
end;

procedure TE2EStaticArrayTests.TestRun_DynArray_ForIn_IteratesAllElements;
const Src =
  '''
  program P;
  var
    da: array of Int;
    x, i: Int;
  begin
    SetLength(da, 4);
    da[0] := 10;
    da[1] := 20;
    da[2] := 30;
    da[3] := 40;
    for x in da do
      WriteLn(x)
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '10' + LE + '20' + LE + '30' + LE + '40' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_OpenArray_ForIn_AllArgumentForms;
const Src =
  '''
  program P;
  type
    TPt = record
      X: Int;
      Name: string;
    end;
  const
    cGroup: array[0..4] of string = ('K', 'M', 'R', 'S', 'U');
  function Training(ACharNum: array of Byte): string;
  var
    b: Byte;
  begin
    Result := '';
    for b in ACharNum do
      Result := Result + cGroup[b] + ' '
  end;
  procedure ShowStrs(const A: array of string);
  var
    S: string;
  begin
    for S in A do
      Write(S, ';');
    WriteLn()
  end;
  function Count(const A: array of Int): Int;
  var
    X: Int;
  begin
    Result := 0;
    for X in A do
      Inc(Result)
  end;
  procedure ShowPts(const A: array of TPt);
  var
    Pt: TPt;
  begin
    for Pt in A do
      Write(Pt.Name, '=', Pt.X, ' ');
    WriteLn()
  end;
  procedure SumVar(var A: array of Int);
  var
    X, T: Int;
  begin
    T := 0;
    for X in A do
    begin
      if X = 3 then Continue;
      if X = 5 then Break;
      T := T + X
    end;
    WriteLn('sum ', T)
  end;
  var
    ba: array[0..3] of Byte;
    bb: array[0..1] of Byte;
    da: array of Int;
    pts: array[0..1] of TPt;
    sa: array[0..5] of Int;
    i: Int;
  begin
    for i := 0 to 3 do
      ba[i] := 3 - i;
    WriteLn(Training(ba));
    bb[0] := 0; bb[1] := 4;
    WriteLn(Training(bb));
    ShowStrs(['x', 'y' + IntToStr(2), 'z']);
    SetLength(da, 3);
    WriteLn(Count(da), ' ', Count([]), ' ', Count([7]));
    pts[0].X := 1; pts[0].Name := 'a';
    pts[1].X := 2; pts[1].Name := 'b' + IntToStr(9);
    ShowPts(pts);
    for i := 0 to 5 do
      sa[i] := i + 1;
    SumVar(sa)
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'S R M K ' + LE +
    'K U ' + LE +
    'x;y2;z;' + LE +
    '3 0 1' + LE +
    'a=1 b9=2 ' + LE +
    'sum 7' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_DynArray_ForIn_EmptyArray_NoIterations;
const Src =
  '''
  program P;
  var
    da: array of Int;
    x: Int;
    count: Int;
  begin
    count := 0;
    for x in da do
      Inc(count);
    WriteLn(count)
  end.
  ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '0' + LineEnding, 0);
end;

{ ------------------------------------------------------------------ }
{ Multi-dimensional arrays — exercised on every backend                }
{ ------------------------------------------------------------------ }

procedure TE2EStaticArrayTests.TestRun_MultiDim_CommaForm_ReadWrite;
const Src =
  '''
  program P;
  var A: array[0..1, 0..2] of Int;
      i, j: Int;
  begin
    for i := 0 to 1 do
      for j := 0 to 2 do
        A[i, j] := (i * 10) + j;
    for i := 0 to 1 do
      for j := 0 to 2 do
        WriteLn(A[i, j])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src,
    '0' + LE + '1' + LE + '2' + LE + '10' + LE + '11' + LE + '12' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDim_ChainedForm_ReadWrite;
const Src =
  '''
  program P;
  var A: array[0..1] of array[0..2] of Int;
  begin
    A[0][0] := 5;
    A[1][2] := 42;
    WriteLn(A[0][0]);
    WriteLn(A[1][2])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '5' + LE + '42' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDim_NonZeroBounds;
const Src =
  '''
  program P;
  var A: array[1..2, 5..7] of Int;
      i, j: Int;
  begin
    for i := 1 to 2 do
      for j := 5 to 7 do
        A[i, j] := (i * 100) + j;
    WriteLn(A[1, 5]);
    WriteLn(A[2, 7])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '105' + LE + '207' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDim_ThreeDimensions;
const Src =
  '''
  program P;
  var A: array[0..1, 0..1, 0..1] of Int;
  begin
    A[0, 0, 0] := 1;
    A[1, 1, 1] := 8;
    A[0, 1, 0] := 3;
    WriteLn(A[0, 0, 0]);
    WriteLn(A[1, 1, 1]);
    WriteLn(A[0, 1, 0])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '1' + LE + '8' + LE + '3' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDim_StringElements_ARC;
const Src =
  '''
  program P;
  var S: array[0..1, 0..1] of string;
  begin
    S[0, 0] := 'hello';
    S[1, 1] := 'world';
    WriteLn(S[0, 0]);
    WriteLn(S[1, 1])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, 'hello' + LE + 'world' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDim_MixedNotation;
const Src =
  '''
  program P;
  var A: array[0..1, 0..2] of Int;
  begin
    A[1, 2] := 77;       { comma write }
    WriteLn(A[1][2]);    { chained read }
    A[0][1] := 33;       { chained write }
    WriteLn(A[0, 1])     { comma read }
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '77' + LE + '33' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_DynArray_DoubleElement_ReadWrite;
const Src =
  '''
  program P;
  type TArr = array of Float64;
  var A: TArr;
  begin
    SetLength(A, 3);
    A[0] := 12.5;
    A[1] := -3.25;
    A[2] := 100.0;
    WriteLn(A[0]);
    WriteLn(A[1]);
    WriteLn(A[2])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '12.5' + LE + '-3.25' + LE + '100' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_DynArray_SingleElement_ReadWrite;
const Src =
  '''
  program P;
  type TArr = array of Float32;
  var A: TArr;
  begin
    SetLength(A, 2);
    A[0] := 1.5;
    A[1] := 2.25;
    WriteLn(A[0]);
    WriteLn(A[1])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '1.5' + LE + '2.25' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_StaticArray_DoubleElement_ReadWrite;
const Src =
  '''
  program P;
  var A: array[0..2] of Float64;
  begin
    A[0] := 12.5;
    A[1] := -3.25;
    A[2] := 100.0;
    WriteLn(A[0]);
    WriteLn(A[1]);
    WriteLn(A[2])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '12.5' + LE + '-3.25' + LE + '100' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDimConst_CommaForm_ReadsValues;
const Src =
  '''
  program P;
  const M: array[0..1, 0..2] of Int32 = ((1, 2, 3), (4, 5, 6));
  begin
    WriteLn(M[0, 0]);
    WriteLn(M[0, 2]);
    WriteLn(M[1, 0]);
    WriteLn(M[1, 2])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '1' + LE + '3' + LE + '4' + LE + '6' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDimConst_NestedForm_ReadsValues;
const Src =
  '''
  program P;
  const M: array[0..1] of array[0..1] of Int32 = ((10, 20), (30, 40));
  begin
    WriteLn(M[0][0]);
    WriteLn(M[0][1]);
    WriteLn(M[1][0]);
    WriteLn(M[1][1])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '10' + LE + '20' + LE + '30' + LE + '40' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDimConst_ThreeDimensions;
const Src =
  '''
  program P;
  const M: array[0..1, 0..1, 0..1] of Int32 =
    (((1, 2), (3, 4)), ((5, 6), (7, 8)));
  begin
    WriteLn(M[0, 0, 0]);
    WriteLn(M[1, 0, 1]);
    WriteLn(M[1, 1, 1])
  end.
  ''';
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '1' + LE + '6' + LE + '8' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_NamedConstBound_Simple;
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll('''
    program P;
    const N = 3;
    var A: array[0..N] of Int;
    begin
      A[0] := 10; A[1] := 20; A[2] := 30; A[3] := 40;
      WriteLn(A[0]); WriteLn(A[3])
    end.
    ''', '10' + LE + '40' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_NamedConstBound_Expression;
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll('''
    program P;
    const N = 10;
    var A: array[0..N-1] of Int;
    begin
      A[0] := 1; A[9] := 99;
      WriteLn(A[0]); WriteLn(A[9])
    end.
    ''', '1' + LE + '99' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_NamedConstBound_TypeAlias;
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll('''
    program P;
    const MaxItems = 5;
    type TBuf = array[0..MaxItems-1] of Int;
    var B: TBuf;
    begin
      B[0] := 100; B[4] := 500;
      WriteLn(B[0]); WriteLn(B[4])
    end.
    ''', '100' + LE + '500' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_EnumIndex_VarDecl;
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll('''
    program P;
    type TColor = (Red, Green, Blue);
    var A: array[TColor] of string;
    begin
      A[Red] := 'R'; A[Green] := 'G'; A[Blue] := 'B';
      WriteLn(A[Red]); WriteLn(A[Blue])
    end.
    ''', 'R' + LE + 'B' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_EnumIndex_TypeDecl;
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll('''
    program P;
    type TDir = (North, South, East, West);
    type TDirCost = array[TDir] of Int;
    var C: TDirCost;
    begin
      C[North] := 1; C[South] := 2; C[East] := 3; C[West] := 4;
      WriteLn(C[North]); WriteLn(C[West])
    end.
    ''', '1' + LE + '4' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDim_TypeIndexes;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll('''
    program P;
    type
      TIdx = 3..5;
      TFlags = array[Boolean, 0..1] of Int32;
    var
      F: TFlags;
      G: array[0..1, Boolean] of Int32;
      H: array[Byte, Boolean] of Byte;
      K: array[TIdx, Int8] of Byte;
    begin
      F[True, 1] := 7; G[1, False] := 8; H[255, True] := 9; K[5, -128] := 10;
      WriteLn(SizeOf(F), ' ', SizeOf(G), ' ', SizeOf(H), ' ', SizeOf(K));
      WriteLn(Low(K), ' ', High(K), ' ', Low(K[3]), ' ', High(K[3]));
      WriteLn(F[True, 1], ' ', G[1, False], ' ', H[255, True], ' ', K[5, -128])
    end.
    ''', '16 16 512 768' + LineEnding + '3 5 -128 127' + LineEnding +
    '7 8 9 10' + LineEnding, 0);
end;

procedure TE2EStaticArrayTests.TestRun_BooleanIndex_TypeDecl;
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll('''
    program P;
    type TFlags = array[Boolean] of string;
    var A: TFlags;
    begin
      A[False] := 'no'; A[True] := 'yes';
      WriteLn(A[False]); WriteLn(A[True])
    end.
    ''', 'no' + LE + 'yes' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_BooleanIndex_ConstDecl;
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  { GH #208: `array[Boolean] of T` was accepted in a type decl and a var decl
    but REJECTED in an inline typed constant ("index type must be an enum"),
    while the same constant through a NAMED type was accepted.  Both forms are
    asserted here so the asymmetry cannot come back.  A string element type is
    included because the element resolver treats managed elements separately. }
  AssertRunsOnAll('''
    program P;
    type TF = array[Boolean] of Int;
    const
      C1: TF = (10, 20);
      C2: array[Boolean] of Int32 = (30, 40);
      C3: array[Boolean] of string = ('no', 'yes');
    begin
      WriteLn(C1[False]); WriteLn(C1[True]);
      WriteLn(C2[False]); WriteLn(C2[True]);
      WriteLn(C3[False]); WriteLn(C3[True])
    end.
    ''', '10' + LE + '20' + LE + '30' + LE + '40' + LE + 'no' + LE + 'yes' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_BooleanIndex_VarDecl;
var LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  LE := LineEnding;
  { Anonymous decl + subscript by a Boolean expression, not just literals. }
  AssertRunsOnAll('''
    program P;
    var A: array[Boolean] of Int;
    var I: Int;
    begin
      A[False] := 10; A[True] := 20;
      for I := 0 to 3 do
        WriteLn(A[I > 1]);
    end.
    ''', '10' + LE + '10' + LE + '20' + LE + '20' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_StaticArrayField_ImplicitSelf_ElementReadWrite;
begin
  { A class with a static-array string field, written and read through methods
    (so FTab is an implicit-Self field).  This is the FPromoVars shape from the
    compiler's own native backend that leg 16 unblocks.  Leak-free on both. }
  AssertLeakFreeOnAll('''
    program P;
    type
      TThing = class
        FTab: array[0..3] of string;
        procedure Fill;
        function Get(I: Int): string;
      end;
    procedure TThing.Fill;
    begin
      FTab[0] := 'aa';
      FTab[1] := 'bb';
      FTab[3] := 'dd'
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
      WriteLn(T.Get(1));
      WriteLn(T.Get(3));
      T.Free()
    end.
    ''', 'aa');
end;

procedure TE2EStaticArrayTests.TestRun_RecordElement_ReadAndCopy;
const
  Src =
    '''
    program P;
    type TR = record A, B: Int; S: string; end;
    var arr: array[0..3] of TR; d: array of TR; r: TR;
    begin
      arr[1].A := 5; arr[1].B := 7; arr[1].S := 'hi';
      r := arr[1];
      WriteLn(r.A, ' ', arr[1].A, ' ', arr[1].B, ' ', arr[1].S);
      SetLength(d, 2);
      d[0].A := 9; d[0].S := 'yo';
      r := d[0];
      WriteLn(r.A, ' ', d[0].A, ' ', d[0].S)
    end.
    ''';
var
  LE: string;
begin
  if not ToolchainAvailable() then begin Fail('<toolchain-missing>'); Exit end;
  LE := LineEnding;
  AssertRunsOnAll(Src, '5 5 7 hi' + LE + '9 9 yo' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDimFieldArray_ElementRead;
const Src =
  '''
  program P;
  type
    TBig = set of Byte;
    THold = class
    public
      FGrid: array[0..1] of array[0..1] of Int;
      FDeep: array[0..1] of array[0..1] of array[0..1] of Int;
      FSets: array[0..1] of array[0..1] of TBig;
    end;
    TOuter = class
    public
      FH: THold;
    end;
  procedure Bump(var I: Int); begin I := I + 100 end;
  var H: THold; O: TOuter;
  begin
    H := THold.Create();
    H.FGrid[0][0] := 1; H.FGrid[0][1] := 2;
    H.FGrid[1][0] := 3; H.FGrid[1][1] := 4;
    WriteLn(H.FGrid[0][0], ' ', H.FGrid[1][1]);        { 1 4 }
    Bump(H.FGrid[1][1]);                               { 2-D elem by var }
    WriteLn(H.FGrid[1][0], ' ', H.FGrid[1][1]);        { 3 104 }
    H.FDeep[1][0][1] := 42;
    WriteLn(H.FDeep[1][0][1]);                         { 42 (3-D) }
    H.FSets[0][0] := [5]; H.FSets[1][1] := [200];      { 2-D jumbo }
    if 200 in H.FSets[1][1] then WriteLn('j') else WriteLn('.');
    if 200 in H.FSets[0][0] then WriteLn('.') else WriteLn('k');
    { Chained-base arm (O.FH.FGrid — FldAccess.Base <> nil) is a separate
      code path in the QBE backend and has drifted from the leaf arm before
      (BUG-20260723-qbe-intf-nested-chain-array-elem). }
    O := TOuter.Create();
    O.FH := H;
    WriteLn(O.FH.FGrid[1][0], ' ', O.FH.FGrid[1][1])   { 3 104 (chained) }
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '1 4' + LE + '3 104' + LE + '42' + LE +
    'j' + LE + 'k' + LE + '3 104' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ BUG-20260921-const-array-index-out-of-bounds                       }
{ ------------------------------------------------------------------ }

procedure TE2EStaticArrayTests.TestCompileFails_ConstIndex_AboveHigh;
const
  Src =
  '''
  program P;
  var
    a: array[0..4] of Int;
    guard: Int;
  begin
    guard := 111;
    a[99] := 7;
    WriteLn(guard)
  end.
  ''';
var Out_: string; Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { Native reports a failed compile as Result=False with the diagnostic in
    AStdout, so no binary is ever linked or run. }
  AssertFalse('a[99] on array[0..4] must not compile',
    CompileAndRunOn(beNative, Src, Out_, Rc));
  AssertTrue('diagnostic names the out-of-bounds index, got: ' + Out_,
    Pos('out of bounds', Out_) >= 0);
end;

procedure TE2EStaticArrayTests.TestCompileFails_ConstIndex_Negative;
const
  Src =
  '''
  program P;
  var
    a: array[0..4] of Int;
  begin
    a[-3] := 5;
    WriteLn('done')
  end.
  ''';
var Out_: string; Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { This is the case that used to link cleanly and then SEGFAULT (exit 139). }
  AssertFalse('a[-3] must not compile',
    CompileAndRunOn(beNative, Src, Out_, Rc));
  AssertTrue('diagnostic names the out-of-bounds index, got: ' + Out_,
    Pos('out of bounds', Out_) >= 0);
end;

procedure TE2EStaticArrayTests.TestRun_ConstIndex_BoundaryIndices_StillRun;
const
  Src =
  '''
  program P;
  var
    a: array[0..4] of Int;
    b: array[1..5] of Int;
  begin
    a[0] := 10; a[4] := 20;
    b[1] := 30; b[5] := 40;
    WriteLn(a[0], ' ', a[4], ' ', b[1], ' ', b[5])
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { Both inclusive bounds, zero- and non-zero-based, must still compile AND
    run — the off-by-one guard on the new check. }
  AssertRunsOnAll(Src, '10 20 30 40' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ BUG-20260921-no-compile-time-range-check                           }
{ ------------------------------------------------------------------ }

procedure TE2EStaticArrayTests.TestCompileFails_SubrangeAssign_AboveHigh;
const
  Src =
  '''
  program P;
  type TStd = 1..5;
  var v: TStd;
  begin
    v := 6;
    WriteLn(v)
  end.
  ''';
var Out_: string; Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertFalse('v := 6 on a 1..5 subrange must not compile',
    CompileAndRunOn(beNative, Src, Out_, Rc));
  AssertTrue('diagnostic says out of range, got: ' + Out_,
    Pos('out of range', Out_) >= 0);
end;

procedure TE2EStaticArrayTests.TestCompileFails_SubrangeCtorArg;
const
  Src =
  '''
  program P;
  type
    TThing = class
      type Tparm = 1..5;
      constructor Create(p: Tparm);
    end;
  constructor TThing.Create(p: Tparm);
  begin WriteLn(p) end;
  var t: TThing;
  begin
    t := TThing.Create(6)
  end.
  ''';
var Out_: string; Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { GH #175's reporter declared a nested subrange as a ctor param type
    precisely to get this complaint. }
  AssertFalse('TThing.Create(6) with p: 1..5 must not compile',
    CompileAndRunOn(beNative, Src, Out_, Rc));
  AssertTrue('diagnostic says out of range, got: ' + Out_,
    Pos('out of range', Out_) >= 0);
end;

procedure TE2EStaticArrayTests.TestRun_SubrangeAndEnumInRange_StillRun;
const
  Src =
  '''
  program P;
  type
    TStd = 1..5;
    TX = (xA = 5, xB = 10);
  var
    v: TStd;
    x: TX;
  begin
    v := 1; WriteLn(v);
    v := 5; WriteLn(v);
    x := 7; WriteLn(Ord(x))
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { Both inclusive subrange bounds, plus an INTERIOR HOLE of an
    explicitly-numbered enum (7 is within 5..10 though no member declares
    it) — all legal, and must still compile AND run. }
  AssertRunsOnAll(Src, '1' + LE + '5' + LE + '7' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ BUG-20260922-explicit-ordinal-enum-array-bounds                    }
{ ------------------------------------------------------------------ }

procedure TE2EStaticArrayTests.TestRun_EnumIndex_ExplicitOrdinals_StoreAndRead;
const
  Src =
  '''
  program P;
  type TColor = (Red = 5, Green = 10);
  var A: array[TColor] of Int;
  begin
    A[Red] := 1;
    A[Green] := 2;
    WriteLn(A[Red], ' ', A[Green])
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { The BUGS.md repro.  Before the fix this wrote 376 bytes past a 2-element
    array (and, after the index check landed, failed to compile at all). }
  AssertRunsOnAll(Src, '1 2' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_EnumIndex_ExplicitOrdinals_LowHighSizeOfLength;
const
  Src =
  '''
  program P;
  type TColor = (Red = 5, Green = 10);
  var A: array[TColor] of Int32;
  begin
    WriteLn(Low(A), ' ', High(A), ' ', SizeOf(A), ' ', Length(A))
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { 5 10 24 6 — the invariant Low(A) = Ord(Low(TColor)) now holds, and this
    is byte-for-byte what FPC's Delphi mode reports for the same program. }
  AssertRunsOnAll(Src, '5 10 24 6' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_EnumIndex_ExplicitOrdinals_ForLoopWithGuards;
const
  Src =
  '''
  program P;
  type TColor = (Red = 5, Green = 10);
  var
    GuardLo: Int;
    A: array[TColor] of Int;
    GuardHi: Int;
    c: TColor;
  begin
    GuardLo := 111;
    GuardHi := 222;
    for c := Low(TColor) to High(TColor) do
      A[Ord(c)] := Ord(c);
    WriteLn(GuardLo, ' ', GuardHi, ' ', A[Red], ' ', A[Green])
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { Guards either side of the array prove the whole 5..10 walk stays in
    bounds.  Before the fix this loop wrote past a 2-element array and
    clobbered a neighbour. }
  AssertRunsOnAll(Src, '111 222 5 10' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_ConstArray_ExplicitOrdinals_SpanElements;
const
  Src =
  '''
  program P;
  type TColor = (Red = 5, Green = 10);
  const A: array[TColor] of Int32 = (1, 0, 0, 0, 0, 2);
  begin
    WriteLn(A[Red], ' ', A[Green])
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { A typed const over a sparse enum is positional across the SPAN. }
  AssertRunsOnAll(Src, '1 2' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_EnumIndex_ZeroBased_LayoutUnchanged;
const
  Src =
  '''
  program P;
  type TDir = (North, South, East, West);
  var A: array[TDir] of Int32;
  begin
    A[North] := 1;
    A[West] := 4;
    WriteLn(Low(A), ' ', High(A), ' ', SizeOf(A), ' ', A[North], ' ', A[West])
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { The 99% case: a contiguous 0-based enum is completely unaffected. }
  AssertRunsOnAll(Src, '0 3 16 1 4' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ BUG-20260922-class-const-array-index-unchecked                     }
{ ------------------------------------------------------------------ }

procedure TE2EStaticArrayTests.TestCompileFails_ClassConstArray_ConstIndex_AboveHigh;
const
  Src =
  '''
  program P;
  type
    TE = (eA, eB);
    TC = class
    public
      const Names: array[TE] of Int32 = (1, 2);
    end;
  begin
    WriteLn(TC.Names[7])
  end.
  ''';
var Out_: string; Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { Before the fix this compiled and printed garbage read from past the
    end of the const array — no binary should be produced now. }
  AssertFalse('TC.Names[7] must not compile',
    CompileAndRunOn(beNative, Src, Out_, Rc));
  AssertTrue('diagnostic says out of bounds, got: ' + Out_,
    Pos('out of bounds', Out_) >= 0);
end;

procedure TE2EStaticArrayTests.TestRun_ClassConstArray_ConstIndex_InRange_StillRuns;
const
  Src =
  '''
  program P;
  type
    TE = (eA, eB);
    TC = class
    public
      const Names: array[TE] of Int32 = (11, 22);
    end;
  begin
    WriteLn(TC.Names[0], ' ', TC.Names[1])
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '11 22' + LE, 0);
end;

{ ------------------------------------------------------------------ }
{ BUG-20260922-record-const-array-unresolved-symbol                  }
{ ------------------------------------------------------------------ }

procedure TE2EStaticArrayTests.TestRun_RecordConstArray_IntIndexed;
const
  Src =
  '''
  program P;
  type
    TR = record
    public
      const Vals: array[0..2] of Int32 = (11, 22, 33);
    end;
  begin
    WriteLn(TR.Vals[0], ' ', TR.Vals[1], ' ', TR.Vals[2])
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { Before the fix the data blob was never emitted for a RECORD member const,
    so the reference to $TR_Vals stayed unresolved and the read returned
    garbage even for an in-range index. }
  AssertRunsOnAll(Src, '11 22 33' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_RecordConstArray_EnumIndexed;
const
  Src =
  '''
  program P;
  type
    TE = (eA, eB);
    TR = record
    public
      const Vals: array[TE] of Int32 = (1, 2);
    end;
  begin
    WriteLn(TR.Vals[0], ' ', TR.Vals[1])
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '1 2' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_RecordConstArray_StringElements;
const
  Src =
  '''
  program P;
  type
    TR = record
    public
      const Names: array[0..1] of string = ('ay', 'bee');
    end;
  begin
    WriteLn(TR.Names[0], ' ', TR.Names[1])
  end.
  ''';
var LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'ay bee' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_StaticArrays_Combined;
const
  {
    Static arrays end to end, leak-checked: a zeroed local, a non-zero-based
    array with Low / High / Length, @Buf[I] taking an element's address (and
    writing through it without touching the neighbours), a 2-D array written
    in comma and chained form, a static array returned from a function and
    passed by value and const, a named-constant bound, an array indexed by an
    explicit-ordinal enum (it spans 5..10), record and class member const
    arrays, and string / object elements whose overwrite releases the old
    value.  Static-array results and parameters, assignment, and member const
    arrays were all new or broken on arm64. }
  Src = '''
    program StaticArrays;
    const N = 4;
    type
      TColor = (Red = 5, Green = 10);
      TBuf = array[0..7] of Byte;
      TTriple = array[0..2] of Int32;
      TBox = class
        V: Int32;
        destructor Destroy; override;
      end;
      TR = record
      public
        const Vals: array[0..1] of Int32 = (11, 22);
      end;
      TC = class
      public
        const Vals: array[0..1] of Int32 = (33, 44);
      end;
    destructor TBox.Destroy;
    begin
      WriteLn('box ', V, ' gone');
      inherited Destroy()
    end;
    function MakeTriple(A: Int32): TTriple;
    begin
      Result[0] := A; Result[1] := A * 2; Result[2] := A * 3
    end;
    procedure Locals;
    var A: array[0..1] of Int32; Z: array[0..3] of Int32; I: Int32;
    begin
      A[0] := 5;
      for I := 0 to 3 do Write(Z[I]);
      WriteLn(' ', A[0], ' ', A[1])
    end;
    var
      NZ: array[3..7] of Int32; Buf: TBuf; P: ^Byte; I: Int32;
      M: array[0..1, 0..2] of Int32; Mc: array[0..1] of array[0..2] of Int32;
      T: TTriple; NB: array[0..N] of Int32; EA: array[TColor] of Int32;
      SA: array[0..1] of string; CA: array[0..1] of TBox;
    begin
      Locals();
      for I := 3 to 7 do NZ[I] := I * 10;
      WriteLn(NZ[3], ' ', NZ[7], ' ', Low(NZ), ' ', High(NZ), ' ', Length(NZ));
      Buf[2] := 200;
      P := @Buf[2];
      WriteLn(P^, ' ', SizeOf(TBuf));
      P^ := 7;
      WriteLn(Buf[2], ' ', Buf[1], ' ', Buf[3]);
      M[1, 2] := 99;
      Mc[1][2] := 98;
      WriteLn(M[1][2], ' ', Mc[1, 2], ' ', M[0, 2], ' ', SizeOf(M));
      T := MakeTriple(7);
      WriteLn(T[0], ' ', T[1], ' ', T[2]);
      NB[N] := 42;
      WriteLn(NB[4], ' ', SizeOf(NB), ' ', SizeOf(EA));
      EA[Red] := 1;
      EA[Green] := 2;
      WriteLn(EA[Red], ' ', EA[Green]);
      WriteLn(TR.Vals[0], ' ', TR.Vals[1], ' ', TC.Vals[0], ' ', TC.Vals[1]);
      SA[0] := 'first-' + 'value';
      SA[0] := 'second-' + 'value';
      WriteLn(SA[0]);
      CA[0] := TBox.Create();
      CA[0].V := 1;
      CA[0] := TBox.Create();
      CA[0].V := 2;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '0000 5 0' + #10 +
    '30 70 3 7 5' + #10 +
    '200 8' + #10 +
    '7 0 0' + #10 +
    '99 98 0 24' + #10 +
    '7 14 21' + #10 +
    '42 20 24' + #10 +
    '1 2' + #10 +
    '11 22 33 44' + #10 +
    'second-value' + #10 +
    'box 1 gone' + #10 +
    'end' + #10 +
    'box 2 gone' + #10, 0);
  AssertLeakFreeOnAll(Src, 'second-value');
end;

procedure TE2EStaticArrayTests.TestRun_DynArray_ManagedElementOverwrite_Releases;
const
  {
    Overwriting a string or object element of a dynamic array releases the
    old element at once, and the array's own release (at program exit for
    these globals) releases the rest.  Leak-checked. }
  Src = '''
    program DynElems;
    type
      TBox = class
        V: Int;
        destructor Destroy; override;
      end;
    destructor TBox.Destroy;
    begin
      WriteLn('box ', V, ' gone');
      inherited Destroy()
    end;
    var DS: array of string; DC: array of TBox;
    begin
      SetLength(DS, 1);
      DS[0] := 'dyn-' + 'one';
      DS[0] := 'dyn-' + 'two';
      WriteLn(DS[0]);
      SetLength(DC, 1);
      DC[0] := TBox.Create();
      DC[0].V := 3;
      DC[0] := TBox.Create();
      DC[0].V := 4;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'dyn-two' + #10 +
    'box 3 gone' + #10 +
    'end' + #10 +
    'box 4 gone' + #10, 0);
  AssertLeakFreeOnAll(Src, 'dyn-two');
end;

procedure TE2EStaticArrayTests.TestRun_FloatElements_DynAndOpenArrays;
const
  {
    Double and Single elements of dynamic arrays and of a Double open array
    read in float context, alone and mixed in an expression.  arm64 lowered a
    float element read only for static arrays ("not yet lowered: float
    expression TStringSubscriptExpr"). }
  Src = '''
    program FL;
    type TD = array of Float64; TS = array of Float32;
    function Sum(const A: array of Float64): Float64;
    var I: Int;
    begin
      Result := 0;
      for I := 0 to High(A) do Result := Result + A[I]
    end;
    var A: TD; B: TS; G: Int64;
    begin
      G := 7;
      SetLength(A, 3); A[0] := 12.5; A[1] := -3.25; A[2] := 100.0;
      WriteLn(A[0]); WriteLn(A[1]); WriteLn(A[2]);
      SetLength(B, 2); B[0] := 1.5; B[1] := -0.25;
      WriteLn(B[0]); WriteLn(B[1]);
      WriteLn(Sum(A):0:2, ' ', (A[0] * B[0]):0:3, ' ', G)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '12.5' + #10 +
    '-3.25' + #10 +
    '100' + #10 +
    '1.5' + #10 +
    '-0.25' + #10 +
    '109.25 18.750 7' + #10, 0);
end;

procedure TE2EStaticArrayTests.TestRun_ByValueAggregateParams_AndArrayFieldStores;
const
  Src = '''
    program ByValAggs;
    type
      PInt = ^Int;
      TArr = array[0..2] of Int;
      TRec = record N: Int; A: TArr; end;
      TObj = class A: TArr; end;
    procedure SetVia(Q: PInt; V: Int); begin Q^ := V end;
    procedure BumpI(var X: Int); begin X := X + 100 end;
    procedure ShowA(const X: TArr); begin WriteLn(X[0], ' ', X[1], ' ', X[2]) end;
    procedure Arr(A: TArr; B: TArr);
    begin
      A[1] := 9; SetVia(@A[0], 7); Inc(A[2]); BumpI(A[2]); ShowA(A);
      A := B; A[0] := A[1] + A[2]; ShowA(A);
    end;
    procedure Rec(R: TRec; B: TArr);
    begin
      R.A[1] := 9; SetVia(@R.A[0], 7); Inc(R.A[2]); BumpI(R.A[2]); ShowA(R.A);
      R.A := B; ShowA(R.A);
    end;
    var G, H, L: TArr; GR: TRec; O: TObj;
    begin
      G[0] := 1; G[1] := 2; G[2] := 3; H[0] := 4; H[1] := 5; H[2] := 6;
      GR.A := G;
      Arr(G, H); ShowA(G);
      Rec(GR, H); ShowA(GR.A);
      O := TObj.Create(); O.A := H; L := G; L[0] := 9; GR.A := L;
      ShowA(O.A); ShowA(GR.A);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '7 9 104' + LineEnding + '11 5 6' + LineEnding + '1 2 3' + LineEnding +
    '7 9 104' + LineEnding + '4 5 6' + LineEnding + '1 2 3' + LineEnding +
    '4 5 6' + LineEnding + '9 2 3' + LineEnding, 0);
end;

procedure TE2EStaticArrayTests.TestRun_ManagedStaticArrays_CopiesAndParams;
const
  Src = '''
    program ManagedArrs;
    uses SysUtils;
    type TSA = array[0..1] of String;
      TRec = record N: Int; A: TSA; end;
      TObj = class A: TSA; end;
    function Mk(I: Int): String; begin Result := 'v' + IntToStr(I) end;
    procedure ByVal(A: TSA; B: TSA);
    begin
      A := B; A[0] := A[0] + '!';
      WriteLn(A[0], A[1], B[0]);
    end;
    procedure Run;
    var G, L: TSA; R: TRec; O: TObj; I: Int;
    begin
      G[0] := Mk(1); G[1] := Mk(2);
      for I := 1 to 3 do
      begin
        L := G; R.A := G; R.A := L;
        O := TObj.Create(); O.A := G; O.A := R.A;
        ByVal(G, L);
      end;
      L[0] := 'x' + G[0];
      WriteLn(G[0], G[1], L[0], R.A[0], R.A[1], O.A[0]);
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertLeakFreeOnAll(Src, 'v1!v2v1' + #10 + 'v1!v2v1' + #10 + 'v1!v2v1' +
    #10 + 'v1v2xv1v1v2v1');
end;

procedure TE2EStaticArrayTests.TestRun_ManagedStaticArrays_EveryForm_Strings;
const
  Src = '''
    program ManagedStrArr;
    uses SysUtils;
    type
      IFoo = interface function Get: Int; end;
      THold = class(TObject, IFoo) N: Int; function Get: Int; end;
      TDA = array of Int;
      TR = record N: Int; S: String; end;
      TF = reference to function: Int;
      TE = String;
      TSA = array[0..1] of TE;
      TRA = record N: Int; A: TSA; end;
      TOA = class A: TSA; end;
    var GG: TSA;
    function THold.Get: Int; begin Result := N end;
    function MkH(N: Int): IFoo; var H: THold; begin H := THold.Create(); H.N := N; Result := H end;
    function V(N: Int): TE; begin Result := 'v' + IntToStr(N) end;
    function Pr(E: TE): String; begin Result := E end;
    procedure Sh(const A: TSA); begin WriteLn(Pr(A[0]), ' ', Pr(A[1])) end;
    procedure ByVal(A: TSA); begin A[0] := V(9); Sh(A) end;
    procedure ByConst(const A: TSA); begin Sh(A) end;
    procedure ByVar(var A: TSA); begin A[0] := V(9) end;
    function MkA(N: Int): TSA; begin Result[0] := V(N); Result[1] := V(N + 1) end;
    function Pass(A: TSA): TSA; begin Result := A end;
    procedure Run;
    var L, L2: TSA; R: TRA; O: TOA; AA: array[0..1] of TSA; DA: array of TSA; I: Int;
      procedure Inner; begin L2 := L; L[1] := V(9) end;
    begin
      O := TOA.Create();
      for I := 1 to 2 do
      begin
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := L; L[0] := V(9); Sh(L2); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L := GG; Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); GG := L; L[0] := V(9); Sh(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); R.A := L; L[0] := V(9); Sh(R.A);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); R.A := L; L2 := R.A; Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); O.A := L; L[0] := V(9); Sh(O.A);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); O.A := L; L2 := O.A; Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); AA[1] := L; L[0] := V(9); Sh(AA[1]);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); AA[1] := L; L2 := AA[1]; Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); SetLength(DA, 2); DA[1] := L; L[0] := V(9); Sh(DA[1]);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByVal(L); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByVal(GG); Sh(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); O.A := L; R.A := L; ByVal(O.A); ByVal(R.A); Sh(O.A);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); AA[1] := L; ByVal(AA[1]); Sh(AA[1]);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByConst(L); ByConst(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := L; ByVar(L2); Sh(L2); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := MkA(5); Sh(L2); WriteLn(Pr(MkA(6)[1]));
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByConst(MkA(5)); ByVal(MkA(6));
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := MkA(5); R.A := MkA(6); O.A := MkA(7); AA[1] := MkA(8); GG := MkA(9); Sh(L2); Sh(R.A); Sh(O.A); Sh(AA[1]); Sh(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); SetLength(DA, 2); DA[1] := MkA(4); Sh(DA[1]); L2 := Pass(MkA(2)); Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); Inner(); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := Pass(L); Sh(L2);
      end;
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertLeakFreeOnAll(Src,
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v1 v2' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v2' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v5 v6' + #10 +
    'v7' + #10 +
    'v5 v6' + #10 +
    'v9 v7' + #10 +
    'v5 v6' + #10 +
    'v6 v7' + #10 +
    'v7 v8' + #10 +
    'v8 v9' + #10 +
    'v9 v10' + #10 +
    'v4 v5' + #10 +
    'v2 v3' + #10 +
    'v3 v9' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v1 v2' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v2' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v5 v6' + #10 +
    'v7' + #10 +
    'v5 v6' + #10 +
    'v9 v7' + #10 +
    'v5 v6' + #10 +
    'v6 v7' + #10 +
    'v7 v8' + #10 +
    'v8 v9' + #10 +
    'v9 v10' + #10 +
    'v4 v5' + #10 +
    'v2 v3' + #10 +
    'v3 v9' + #10 +
    'v3 v4' + #10 +
    'done');
end;

procedure TE2EStaticArrayTests.TestRun_ManagedStaticArrays_EveryForm_Interfaces;
const
  Src = '''
    program ManagedIntfArr;
    uses SysUtils;
    type
      IFoo = interface function Get: Int; end;
      THold = class(TObject, IFoo) N: Int; function Get: Int; end;
      TDA = array of Int;
      TR = record N: Int; S: String; end;
      TF = reference to function: Int;
      TE = IFoo;
      TSA = array[0..1] of TE;
      TRA = record N: Int; A: TSA; end;
      TOA = class A: TSA; end;
    var GG: TSA;
    function THold.Get: Int; begin Result := N end;
    function MkH(N: Int): IFoo; var H: THold; begin H := THold.Create(); H.N := N; Result := H end;
    function V(N: Int): TE; begin Result := MkH(N) end;
    function Pr(E: TE): String; begin Result := 'v' + IntToStr(E.Get()) end;
    procedure Sh(const A: TSA); begin WriteLn(Pr(A[0]), ' ', Pr(A[1])) end;
    procedure ByVal(A: TSA); begin A[0] := V(9); Sh(A) end;
    procedure ByConst(const A: TSA); begin Sh(A) end;
    procedure ByVar(var A: TSA); begin A[0] := V(9) end;
    function MkA(N: Int): TSA; begin Result[0] := V(N); Result[1] := V(N + 1) end;
    function Pass(A: TSA): TSA; begin Result := A end;
    procedure Run;
    var L, L2: TSA; R: TRA; O: TOA; AA: array[0..1] of TSA; DA: array of TSA; I: Int;
      procedure Inner; begin L2 := L; L[1] := V(9) end;
    begin
      O := TOA.Create();
      for I := 1 to 2 do
      begin
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := L; L[0] := V(9); Sh(L2); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L := GG; Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); GG := L; L[0] := V(9); Sh(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); R.A := L; L[0] := V(9); Sh(R.A);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); R.A := L; L2 := R.A; Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); O.A := L; L[0] := V(9); Sh(O.A);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); O.A := L; L2 := O.A; Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); AA[1] := L; L[0] := V(9); Sh(AA[1]);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); AA[1] := L; L2 := AA[1]; Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); SetLength(DA, 2); DA[1] := L; L[0] := V(9); Sh(DA[1]);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByVal(L); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByVal(GG); Sh(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); O.A := L; R.A := L; ByVal(O.A); ByVal(R.A); Sh(O.A);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); AA[1] := L; ByVal(AA[1]); Sh(AA[1]);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByConst(L); ByConst(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := L; ByVar(L2); Sh(L2); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := MkA(5); Sh(L2); WriteLn(Pr(MkA(6)[1]));
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByConst(MkA(5)); ByVal(MkA(6));
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := MkA(5); R.A := MkA(6); O.A := MkA(7); AA[1] := MkA(8); GG := MkA(9); Sh(L2); Sh(R.A); Sh(O.A); Sh(AA[1]); Sh(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); SetLength(DA, 2); DA[1] := MkA(4); Sh(DA[1]); L2 := Pass(MkA(2)); Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); Inner(); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := Pass(L); Sh(L2);
      end;
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertLeakFreeOnAll(Src,
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v1 v2' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v2' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v5 v6' + #10 +
    'v7' + #10 +
    'v5 v6' + #10 +
    'v9 v7' + #10 +
    'v5 v6' + #10 +
    'v6 v7' + #10 +
    'v7 v8' + #10 +
    'v8 v9' + #10 +
    'v9 v10' + #10 +
    'v4 v5' + #10 +
    'v2 v3' + #10 +
    'v3 v9' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v1 v2' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v2' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v5 v6' + #10 +
    'v7' + #10 +
    'v5 v6' + #10 +
    'v9 v7' + #10 +
    'v5 v6' + #10 +
    'v6 v7' + #10 +
    'v7 v8' + #10 +
    'v8 v9' + #10 +
    'v9 v10' + #10 +
    'v4 v5' + #10 +
    'v2 v3' + #10 +
    'v3 v9' + #10 +
    'v3 v4' + #10 +
    'done');
end;

procedure TE2EStaticArrayTests.TestRun_ManagedStaticArrays_EveryForm_Closures;
const
  Src = '''
    program ManagedClosArr;
    uses SysUtils;
    type
      IFoo = interface function Get: Int; end;
      THold = class(TObject, IFoo) N: Int; function Get: Int; end;
      TDA = array of Int;
      TR = record N: Int; S: String; end;
      TF = reference to function: Int;
      TE = TF;
      TSA = array[0..1] of TE;
      TRA = record N: Int; A: TSA; end;
      TOA = class A: TSA; end;
    var GG: TSA;
    function THold.Get: Int; begin Result := N end;
    function MkH(N: Int): IFoo; var H: THold; begin H := THold.Create(); H.N := N; Result := H end;
    function V(N: Int): TE; begin Result := function: Int begin Result := N end end;
    function Pr(E: TE): String; begin Result := 'v' + IntToStr(E()) end;
    procedure Sh(const A: TSA); begin WriteLn(Pr(A[0]), ' ', Pr(A[1])) end;
    procedure ByVal(A: TSA); begin A[0] := V(9); Sh(A) end;
    procedure ByConst(const A: TSA); begin Sh(A) end;
    procedure ByVar(var A: TSA); begin A[0] := V(9) end;
    function MkA(N: Int): TSA; begin Result[0] := V(N); Result[1] := V(N + 1) end;
    function Pass(A: TSA): TSA; begin Result := A end;
    procedure Run;
    var L, L2: TSA; R: TRA; O: TOA; AA: array[0..1] of TSA; DA: array of TSA; I: Int;
      procedure Inner; begin L2 := L; L[1] := V(9) end;
    begin
      O := TOA.Create();
      for I := 1 to 2 do
      begin
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := L; L[0] := V(9); Sh(L2); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L := GG; Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); GG := L; L[0] := V(9); Sh(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); R.A := L; L[0] := V(9); Sh(R.A);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); R.A := L; L2 := R.A; Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); O.A := L; L[0] := V(9); Sh(O.A);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); O.A := L; L2 := O.A; Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); AA[1] := L; L[0] := V(9); Sh(AA[1]);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); AA[1] := L; L2 := AA[1]; Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); SetLength(DA, 2); DA[1] := L; L[0] := V(9); Sh(DA[1]);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByVal(L); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByVal(GG); Sh(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); O.A := L; R.A := L; ByVal(O.A); ByVal(R.A); Sh(O.A);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); AA[1] := L; ByVal(AA[1]); Sh(AA[1]);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByConst(L); ByConst(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := L; ByVar(L2); Sh(L2); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := MkA(5); Sh(L2); WriteLn(Pr(MkA(6)[1]));
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); ByConst(MkA(5)); ByVal(MkA(6));
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := MkA(5); R.A := MkA(6); O.A := MkA(7); AA[1] := MkA(8); GG := MkA(9); Sh(L2); Sh(R.A); Sh(O.A); Sh(AA[1]); Sh(GG);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); SetLength(DA, 2); DA[1] := MkA(4); Sh(DA[1]); L2 := Pass(MkA(2)); Sh(L2);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); Inner(); Sh(L);
        GG[0] := V(1); GG[1] := V(2); L[0] := V(3); L[1] := V(4); L2 := Pass(L); Sh(L2);
      end;
    end;
    begin
      Run();
      WriteLn('done');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertLeakFreeOnAll(Src,
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v1 v2' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v2' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v5 v6' + #10 +
    'v7' + #10 +
    'v5 v6' + #10 +
    'v9 v7' + #10 +
    'v5 v6' + #10 +
    'v6 v7' + #10 +
    'v7 v8' + #10 +
    'v8 v9' + #10 +
    'v9 v10' + #10 +
    'v4 v5' + #10 +
    'v2 v3' + #10 +
    'v3 v9' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v1 v2' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v2' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v3 v4' + #10 +
    'v1 v2' + #10 +
    'v9 v4' + #10 +
    'v3 v4' + #10 +
    'v5 v6' + #10 +
    'v7' + #10 +
    'v5 v6' + #10 +
    'v9 v7' + #10 +
    'v5 v6' + #10 +
    'v6 v7' + #10 +
    'v7 v8' + #10 +
    'v8 v9' + #10 +
    'v9 v10' + #10 +
    'v4 v5' + #10 +
    'v2 v3' + #10 +
    'v3 v9' + #10 +
    'v3 v4' + #10 +
    'done');
end;

procedure TE2EStaticArrayTests.TestRun_JumboSet_FieldsElementsAndElementStores;
const
  Src = '''
    program j1;
    type
      TBig = set of 0..127;
      PBig = ^TBig;
      TRec = record S: TBig; end;
      TObj = class S: TBig; R: TRec; A: array[0..1] of TBig; procedure Run; end;
    var GR: TRec; GA: array[0..1] of TBig; DA: array of TBig; P: PBig; O: TObj;
    procedure Show(const S: TBig); begin WriteLn(3 in S, ' ', 100 in S, ' ', 127 in S) end;
    procedure TObj.Run; var L: TBig;
    begin
      L := S; Show(L); L := R.S; Show(L); L := A[1]; Show(L); L := Self.A[0]; Show(L);
    end;
    var L: TBig;
    begin
      GR.S := [3, 100]; GA[1] := [100, 127]; SetLength(DA, 2); DA[0] := [3, 127]; P := @GR.S;
      O := TObj.Create(); O.S := [3]; O.R.S := [100]; O.A[1] := [127]; O.A[0] := [3, 100, 127];
      L := GR.S; Show(L); L := GA[1]; Show(L); L := DA[0]; Show(L); L := P^; Show(L);
      L := O.S; Show(L); L := O.R.S; Show(L); L := O.A[1]; Show(L);
      O.Run();
      Show(GR.S); Show(GA[1]); Show(DA[0]); Show(P^); Show(O.R.S);
      L := GR.S + GA[1]; Show(L); WriteLn(GR.S = P^, ' ', GA[1] = DA[0]);
      Include(O.S, 50); WriteLn(50 in O.S);
    end.
    ''';
  Src2 = '''
    program j2;
    type TBig = set of 0..127;
      TObj = class S: TBig; end;
    var GA: array[0..1] of TBig; DA: array of TBig; O: TObj; I: Int; L: TBig;
    begin
      O := TObj.Create(); O.S := [7, 99]; SetLength(DA, 2);
      for I := 0 to 99999 do
      begin
        GA[I mod 2] := [I mod 128, 127];
        DA[I mod 2] := GA[I mod 2];
        GA[0] := O.S + DA[1];
      end;
      L := GA[0]; WriteLn(7 in L, ' ', 99 in L, ' ', 127 in L, ' ', 31 in DA[1], ' ', 31 in GA[1]);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'True True False' + LineEnding +
    'False True True' + LineEnding +
    'True False True' + LineEnding +
    'True True False' + LineEnding +
    'True False False' + LineEnding +
    'False True False' + LineEnding +
    'False False True' + LineEnding +
    'True False False' + LineEnding +
    'False True False' + LineEnding +
    'False False True' + LineEnding +
    'True True True' + LineEnding +
    'True True False' + LineEnding +
    'False True True' + LineEnding +
    'True False True' + LineEnding +
    'True True False' + LineEnding +
    'False True False' + LineEnding +
    'True True True' + LineEnding +
    'True False' + LineEnding +
    'True' + LineEnding, 0);
  AssertRunsOnAll(Src2, 'True True True True True' + LineEnding, 0);
end;

procedure TE2EStaticArrayTests.TestRun_StaticArrayValueCast;
const
  Src = '''
    program CA;
    type
      TArr = array[0..3] of Int;
      TObj = class public FArr: TArr; end;
    procedure ShowOpen(const A: array of Int); var X: Int; begin for X in A do Write(X, ' '); WriteLn(); end;
    var O: TObj; B: TArr; Raw: array[0..3] of Int; X: Int;
    begin
      O := TObj.Create(); O.FArr[1] := 4; Raw[2] := 9;
      B := TArr(O.FArr); ShowOpen(B);
      ShowOpen(TArr(O.FArr));
      B := TArr(Raw); ShowOpen(B);
      for X in TArr(Raw) do Write(X); WriteLn();
      WriteLn(TArr(Raw)[2]);
      O.Free();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '0 4 0 0 ' + LineEnding +
    '0 4 0 0 ' + LineEnding +
    '0 0 9 0 ' + LineEnding +
    '0090' + LineEnding +
    '9' + LineEnding, 0);
end;

procedure TE2EStaticArrayTests.TestRun_FieldArrayElements_RowsAndWordRefs;
const
  Src = '''
    program P;
    type
      TK = class
        Tag: string;
        destructor Destroy(); override;
      end;
      TKC = class of TK;
      TProc = procedure(A: Int);
      TRow = array[0..2] of Int;
      TSRow = array[0..1] of string;
      TKRow = array[0..1] of TK;
      TObj = class
        A2: array[0..1] of TRow;
        D2: array of TRow;
        S2: array[0..1] of TSRow;
        K2: array of TKRow;
        MC: array[0..1] of TKC;
        PR: array of TProc;
      end;
      TBox = class
        O: TObj;
      end;
    destructor TK.Destroy();
    begin
      WriteLn('gone ', Tag);
      inherited Destroy()
    end;
    procedure Hello(A: Int);
    begin
      WriteLn('hello ', A)
    end;
    function MkK(const AT: string): TK;
    begin
      Result := TK.Create();
      Result.Tag := AT
    end;
    function MkSRow(const AT: string): TSRow;
    begin
      Result[0] := AT + '0';
      Result[1] := AT + '1'
    end;
    var
      O: TObj;
      B: TBox;
      Row: TRow;
      SR: TSRow;
      KR: TKRow;
      I: Int;
      C: TKC;
      Pr: TProc;
    begin
      O := TObj.Create();
      B := TBox.Create();
      B.O := O;
      SetLength(O.D2, 2);
      SetLength(O.K2, 1);
      SetLength(O.PR, 1);
      Row[0] := 1;
      Row[1] := 2;
      Row[2] := 3;
      O.A2[1] := Row;
      B.O.A2[0] := Row;
      O.D2[1] := Row;
      B.O.D2[0] := O.A2[1];
      WriteLn(O.A2[1][2], O.A2[0][0], O.D2[1][1], O.D2[0][2]);
      SR := MkSRow('s');
      O.S2[1] := SR;
      B.O.S2[0] := MkSRow('c');
      O.S2[0] := O.S2[0];
      SR[0] := 'changed';
      WriteLn(O.S2[1][0], O.S2[1][1], O.S2[0][0], O.S2[0][1]);
      KR[0] := MkK('k0');
      KR[1] := MkK('k1');
      O.K2[0] := KR;
      KR[0] := nil;
      KR[1] := nil;
      WriteLn('dropped');
      for I := 1 to 2 do
      begin
        KR[0] := MkK('L' + IntToStr(I));
        B.O.K2[0] := KR
      end;
      KR[0] := nil;
      O.MC[1] := TK;
      B.O.MC[0] := TK;
      C := O.MC[1];
      WriteLn(C = TK, O.MC[0] = TK);
      O.PR[0] := @Hello;
      Pr := O.PR[0];
      Pr(7);
      B.O := nil;
      O := nil;
      WriteLn('end')
    end.
    ''';
var
  LE: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  LE := LineEnding;
  AssertRunsOnAll(Src,
    '3123' + LE + 's0s1c0c1' + LE + 'dropped' + LE + 'gone k0' + LE +
    'gone k1' + LE + 'gone L1' + LE + 'TrueTrue' + LE + 'hello 7' + LE +
    'gone L2' + LE + 'end' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MultiDim_CommaForm_ThroughFields;
const
  Src = '''
    program P;
    type
      TR = record G: array[0..1, 0..1] of Int; end;
      TOb = class
        G: array[0..1, 0..1] of Int;
        R: TR;
        Objs: array[0..1, 0..1] of TOb;
        Sub: TOb;
        N: Int;
        procedure Fill();
        procedure Show();
      end;
    procedure TOb.Show(); begin WriteLn('show ', N) end;
    procedure TOb.Fill(); begin Self.G[1, 0] := 3; R.G[0, 0] := 4 end;
    var
      R: TR;
      O: TOb;
    begin
      O := TOb.Create();
      O.Sub := TOb.Create();
      R.G[1, 1] := 2;
      O.G[0, 1] := 5;
      O.R.G[1, 0] := 6;
      O.Sub.G[0, 1] := 7;
      O.Sub.R.G[1, 1] := 8;
      O.Fill();
      WriteLn(R.G[1, 1], R.G[1][1], ' ', O.G[0, 1], O.G[0][1], ' ',
        O.R.G[1, 0], ' ', O.Sub.G[0, 1], O.Sub.R.G[1, 1], ' ', O.G[1, 0],
        O.R.G[0, 0]);
      O.Objs[1, 0] := O.Sub;
      O.Sub.N := 9;
      O.Objs[1, 0].Show();
      O.Objs[1, 0].N := 1;
      O.Objs[1][0].Show();
      O.Sub := nil;
      O.Objs[1, 0].Free();
      WriteLn(O.Objs[1][0] = nil)
    end.
    ''';
var
  LE: string;
begin
  LE := LineEnding;
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '22 55 6 78 34' + LE + 'show 9' + LE + 'show 1' + LE +
    'True' + LE, 0);
end;

procedure TE2EStaticArrayTests.TestRun_NamedArrayConsts_NegativeFirstAndMultiDim;
const
  Src = '''
    program namedac;
    type
      TArr = array[0..1] of Int;
      TGrid = array[0..1, 0..2] of Int;
      TNest = array[1..2] of array[0..1] of Byte;
      TStrs = array[0..1, 0..1] of string;
    const
      CNeg: TArr = (-1, 2);
      G: TGrid = ((1, -2, 3), (-4, 5, 6));
      N: TNest = ((7, 8), (9, 10));
      S: TStrs = (('a', 'b'), ('c', 'd'));
    var
      V: TArr = (-7, 8);
      I, J: Int;
    begin
      WriteLn(CNeg[0], ' ', CNeg[1], ' ', V[0], ' ', V[1]);
      for I := 0 to 1 do
        for J := 0 to 2 do
          Write(G[I, J], ' ');
      WriteLn();
      WriteLn(N[1, 0], ' ', N[2, 1], ' ', S[0, 1], S[1, 0], ' ', SizeOf(G), ' ',
        SizeOf(N))
    end.
    ''';
begin
  AssertRunsOnAll(Src, '-1 2 -7 8' + #10 + '1 -2 3 -4 5 6 ' + #10 +
    '7 10 bc 48 4' + #10, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MemberMultiDimConst_EverySubscript;
const
  Src = '''
    program memmd;
    type
      TGrid = array[1..2, -1..0] of Byte;
      TK = class
      public
        const KG: array[0..1, 0..2] of Int = (10, 20, 30, 40, 50, 60);
        const KN: TGrid = (1, 2, 3, 4);
        const K3: array[0..1, 0..1, 0..1] of Int16 = (1, 2, 3, 4, 5, 6, 7, -8);
        const KS: array[0..1, 0..1] of string = ('a', 'b', 'c', 'd');
      end;
      TR = record
        const RG: array[0..1, 0..1] of Int = (7, 8, 9, 10);
      end;
    procedure ShowOpen(const A: array of Int);
    var X: Int;
    begin
      for X in A do Write(X, ' ');
      WriteLn()
    end;
    var I, X: Int;
    begin
      I := 1;
      WriteLn(TK.KG[1, 0], ' ', TK.KG[I, 2], ' ', TK.KG[0, 1]);
      WriteLn(TK.KN[2, -1], ' ', TK.KN[I + 1, 0], ' ', TK.KN[1, 0]);
      WriteLn(TK.K3[1, 1, 1], ' ', TK.K3[1, 0, 1], ' ', TK.K3[0, I, 0]);
      WriteLn(TK.KS[1, 0], TK.KS[0, I], ' ', TR.RG[1, 1], ' ', TR.RG[I, 0]);
      ShowOpen(TK.KG[1]);
      for X in TK.KG[I] do Write(X, ' ');
      WriteLn()
    end.
    ''';
begin
  AssertRunsOnAll(Src, '40 60 20' + #10 + '3 4 2' + #10 + '-8 6 3' + #10 +
    'cb 10 9' + #10 + '40 50 60 ' + #10 + '40 50 60 ' + #10, 0);
end;

procedure TE2EStaticArrayTests.TestRun_MemberConstArray_CopiedIntoField;
const
  Src = '''
    program memfld;
    type
      TRow = array[0..2] of Int;
      TSRow = array[0..1] of string;
      TGrid = array[0..1] of TRow;
      TSGrid = array[0..1] of TSRow;
      TK = class
      public
        const K1: TRow = (7, 8, 9);
        const KN: TGrid = ((1, 2, 3), (4, 5, 6));
        const KS: TSGrid = (('a', 'b'), ('c', 'd'));
      end;
      THold = class
        R: TRow;
        S: TSRow;
      end;
      TRec = record
        R: TRow;
        S: TSRow;
      end;
    var H: THold; I: Int; Rc: TRec;
    begin
      I := 1;
      H := THold.Create();
      Rc.R := TK.K1;
      WriteLn(Rc.R[0], ' ', Rc.R[2]);
      Rc.R := TK.KN[I];
      Rc.S := TK.KS[I];
      WriteLn(Rc.R[0], ' ', Rc.R[2], ' ', Rc.S[0], Rc.S[1]);
      H.R := TK.KN[0];
      H.S := TK.KS[I - 1];
      WriteLn(H.R[1], ' ', H.S[0], H.S[1]);
      H.R := TK.K1;
      WriteLn(H.R[1])
    end.
    ''';
begin
  AssertRunsOnAll(Src, '7 9' + #10 + '4 6 cd' + #10 + '2 ab' + #10 +
    '8' + #10, 0);
end;

procedure TE2EStaticArrayTests.TestRun_InlineArrayConsts_AssignedAndPassed;
const
  Src = '''
    program P;
    const
      Names: array of string = ('One', 'Two', 'Three');
      Bytes: array[1..3] of Byte = (7, 8, 255);
      Grid: array[0..1, 0..1] of Int = ((1, 2), (3, 4));
      Reals: array of Float32 = (0.5, 1.5);
      Flags: array[Boolean] of string = ('no', 'yes');
    type
      TNames = array[0..2] of string;
      TGrid = array[0..1, 0..1] of Int;
      TRec = record
        N: TNames;
      end;
    var
      N: TNames; B: array[1..3] of Byte; G: TGrid; R: TRec;
      F: array[0..1] of Float32; W: array[Boolean] of string;
    procedure Show(A: TNames);
    begin
      A[0] := A[0] + '!';
      WriteLn(A[0], A[1], A[2]);
    end;
    function Make: TNames;
    begin
      Result := Names;
    end;
    procedure Local;
    const L: array of string = ('x', 'y', 'z');
    var V: TNames;
    begin
      V := L;
      V[1] := V[1] + '?';
      WriteLn(V[0], V[1], V[2], L[1]);
    end;
    begin
      N := Names;
      N[0] := N[0] + ' changed';
      WriteLn(N[0], ' ', Names[0]);
      Show(Names);
      N := Make();
      WriteLn(N[0], N[2]);
      R.N := Names;
      WriteLn(R.N[1]);
      B := Bytes;
      WriteLn(B[1], ' ', B[3]);
      G := Grid;
      WriteLn(G[1, 0], G[1][1]);
      F := Reals;
      if F[1] = 1.5 then WriteLn('real');
      W := Flags;
      WriteLn(W[True]);
      Local();
    end.
    ''';
begin
  AssertRunsOnAll(Src, 'One changed One' + #10 + 'One!TwoThree' + #10 +
    'OneThree' + #10 + 'Two' + #10 + '7 255' + #10 + '34' + #10 + 'real' +
    #10 + 'yes' + #10 + 'xy?zy' + #10, 0);
end;

procedure TE2EStaticArrayTests.TestRun_InlineArrayConsts_SameNamedLocalElementTypes;
const
  Src = '''
    program P;
    procedure A;
    type TE = (a1, a2);
    const C: array[0..1] of TE = (a1, a2);
    begin
      WriteLn(Ord(C[1]));
    end;
    procedure B;
    type TE = (b1, b2, b3);
    const C: array[0..1] of TE = (b1, b3);
    begin
      WriteLn(Ord(C[1]), ' ', C[1] = b3);
    end;
    begin
      A();
      B();
    end.
    ''';
begin
  AssertRunsOnAll(Src, '1' + #10 + '2 True' + #10, 0);
end;

procedure TE2EStaticArrayTests.TestRun_ArrayConstant_LiteralForms;
const
  Src = '''
    program P;
    type
      TE = (eA, eB);
    const
      N = 5;
      Zero = 0;
      { digit separators, in each kind of number }
      F: array[0..3] of Float64 = (1_000, 1_000.5, $F_F, -1_0);
      I: array[0..2] of Int32 = (1_000, -$1_0, %1_1);
      { addresses }
      A: array[0..1] of Pointer = (N, $1_0);
      C: array[0..1] of PChar = (0, Zero);
      { text that looks like something else }
      S: array[0..3] of string = ('5', '1_000', 'N', 'True');
      E: array[0..1] of TE = (1, eA);
    var
      B: array[0..1] of Boolean = (True, False);

    procedure Local();
    const
      L: array[0..1] of Boolean = (False, True);
    begin
      WriteLn(L[0], ' ', L[1]);
    end;

    begin
      WriteLn(F[0], ' ', F[1], ' ', F[2], ' ', F[3]);
      WriteLn(I[0], ' ', I[1], ' ', I[2]);
      WriteLn(Int64(A[0]), ' ', Int64(A[1]), ' ', C[0] = nil, ' ', C[1] = nil);
      WriteLn(S[0], ' ', S[1], ' ', S[2], ' ', S[3]);
      WriteLn(Ord(E[0]), ' ', Ord(E[1]), ' ', B[0], ' ', B[1]);
      Local();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1000 1000.5 255 -10' + LE +
    '1000 -16 3' + LE +
    '5 16 True True' + LE +
    '5 1_000 N True' + LE +
    '1 0 True False' + LE +
    'False True' + LE, 0);
end;

initialization
  RegisterTest(TE2EStaticArrayTests);

end.
