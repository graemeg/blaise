{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.jumboset;

{ E2E tests for JUMBO sets (set of an enum with >64 members): compile -> run,
  assert stdout, on BOTH backends (QBE + native) via AssertRunsOnAll.  Covers
  membership across the >64 boundary, Include/Exclude, union/intersection/
  difference, equality, for-in, value params, sret returns, and a jumbo
  constant consumed at runtime. }

interface

uses
  classes, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EJumboSetTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { a jumbo set or static array returned through every call form -- a
      method on a variable, on Self and bare, inherited, an interface -- as a
      value and discarded: the callee always gets a real result buffer
      (several forms handed it none, on one ISA or the other, and it wrote
      its result over the receiver object or through a stale x8) }
    procedure TestRun_AggregateResults_EveryCallForm;
    { BUG-20261224-x86-result-into-shared-target: a large set, a record or a
      static array assigned from a call that reads the target itself }
    procedure TestRun_ResultIntoTargetTheCallReads;
    { BUG-20261224-large-set-shared-buffer: every operator on sets of more
      than 64 values wrote its result to the one buffer of the routine, so an
      operator in the right operand replaced the result of the left one; on
      x86-64 literals shared one as well }
    procedure TestRun_NestedOperators_KeepTheirOperands;
    { BUG-20261224-large-set-operand-order: the left operand is read before a
      call in the right one changes it, as for a small set }
    procedure TestRun_LeftOperand_ReadBeforeRightCalls;
    { initialization and finalization sections have static buffers too }
    procedure TestRun_NestedOperators_InUnitSections;
    { the buffers are those of the routine that runs: threads and recursion
      do not share them, and main, whose buffers are static on x86-64, has
      its own }
    procedure TestRun_NestedOperators_ThreadsAndRecursion;
    { BUG-20261224-x86-large-set-indirect-result: a call through a procedural
      value and a getter pass the hidden result pointer, for a static array
      as well }
    procedure TestRun_LargeResults_ThroughProcValuesAndGetters;
    { a jumbo-set call result as an operand -- of 'in', of '=', twice in
      one expression: x86-64 left the result buffer on the stack, so an
      operand saved before the call was popped from inside the buffer }
    procedure TestRun_CallResultOperands;
    procedure TestRun_GlobalJumboSet_HoldsItsOwnBitmap;
    procedure TestRun_IncludeMembership_AcrossBoundary;
    procedure TestRun_SetOps_UnionInterDiff;
    procedure TestRun_Equality;
    procedure TestRun_ForIn_CountsMembers;
    procedure TestRun_Param_And_Return;
    procedure TestRun_RecordField_RoundTrips;
    procedure TestRun_ClassField_RoundTrips;
    procedure TestRun_VarParam_RoundTrips;
    procedure TestRun_Constant;
    { Jumbo set constants local to a routine, a nested routine and a method,
      typed and inferred: x86-64 never emitted their bitmaps, so membership
      read whatever the dangling label bound to (Linux) or the link failed
      (Windows) (BUG-20261130-x86-local-jumbo-set-const). }
    procedure TestRun_LocalConstants_RoutineNestedAndMethod;
    { Regression: a jumbo-set-returning call whose result is assigned back over
      a variable that is ALSO one of its arguments (s := Comp(s)).  The native
      caller memset the sret destination before evaluating the argument list,
      so the callee saw an empty set.  The distinct-destination control in the
      same program pins the non-aliasing path. }
    procedure TestRun_SelfAssignedSretReturn_NotAliased;
    { Same, with the aliased set in NON-FIRST argument position. }
    procedure TestRun_SelfAssignedSret_NonFirstArgPosition;
    { Same, where the alias is an ARGUMENT of a record-method call whose
      receiver is a different variable. }
    procedure TestRun_SelfAssignedSret_MethodArgument;
    { Jumbo-set ARRAY ELEMENTS: the element read returned the loaded first
      8 bitmap bytes instead of the element's bitmap ADDRESS, so `x in B[0]`
      and element-to-element copies dereferenced garbage — SIGSEGV on both
      backends (BUG-20260721-jumbo-set-in-array-elem). }
    procedure TestRun_JumboSet_ArrayElement_MembershipAndCopy;
    { Jumbo-set elements of a FIELD-typed array (R.Arr[0], H.FArr[0],
      H.FDyn[0], and in-method FArr[0]): the FieldAccess+ArrayAccess store
      wrote only the RHS pointer (8 of 32 bytes, aliasing) and the native
      read SIGSEGV'd; plus the set-literal-into-field-element destination was
      rejected by semantic (BUG-20260722-jumbo-field-array-elem). }
    procedure TestRun_JumboSet_FieldArrayElement;
    procedure TestRun_JumboSet_NestedFieldChainElement;
    { Include/Exclude on a jumbo-set element of an array FIELD: the QBE
      lowering took the element l-value via a subscript-blind path, mutating
      element 0 (static) or corrupting the dyn-array data pointer
      (BUG-20260723-qbe-incexc-field-array-elem, fixed with the var/out
      subscript-drop by the shared field-array element-address computation). }
    procedure TestRun_JumboSet_IncludeExcludeFieldArrayElem;
  end;

implementation

const
  LE = #10;

  { 80-member enum shared by the test programs. }
  ENUMHDR =
    '''
    type TBig = (b00,b01,b02,b03,b04,b05,b06,b07,b08,b09,b10,b11,b12,b13,b14,b15,
                 b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,
                 b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,
                 b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,
                 b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79);
         TBigSet = set of TBig;
    ''';

procedure TE2EJumboSetTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-jumboset');
end;

procedure TE2EJumboSetTests.TestRun_GlobalJumboSet_HoldsItsOwnBitmap;
const
  { A jumbo set variable must HOLD its bitmap.  arm64 sized a jumbo global
    at 8 bytes and stored the ADDRESS of the right-hand side's temporary
    bitmap into it, so the set dangled once that frame was gone; and a jumbo
    variable used as an operand LOADED its first 8 bytes as if they were the
    bitmap's address.  Here Fill builds the set in a local and copies it to
    the global, Scribble reuses that stack, and the membership test then
    reads G itself.  After is the neighbouring
    global the 8-byte sizing let the bitmap overrun. }
  Src = '''
    program Prg;
    type TBig = (B00, B01, B02, B03, B04, B05, B06, B07, B08, B09, B10, B11,
                 B12, B13, B14, B15, B16, B17, B18, B19, B20, B21, B22, B23,
                 B24, B25, B26, B27, B28, B29, B30, B31, B32, B33, B34, B35,
                 B36, B37, B38, B39, B40, B41, B42, B43, B44, B45, B46, B47,
                 B48, B49, B50, B51, B52, B53, B54, B55, B56, B57, B58, B59,
                 B60, B61, B62, B63, B64, B65, B66);
         TBigSet = set of TBig;
    var G: TBigSet; After: Int64;
    procedure Fill;
    var L: TBigSet;
    begin
      L := [B01, B66];
      G := L
    end;
    procedure Scribble;
    var A: array[0..15] of Int64; I: Int;
    begin
      for I := 0 to 15 do A[I] := -1;
      if A[3] = 0 then WriteLn('never')
    end;
    begin
      After := 7;
      Fill();
      Scribble();
      WriteLn(B01 in G, ' ', B66 in G, ' ', B02 in G, ' ', After)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, 'True True False 7' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_IncludeMembership_AcrossBoundary;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := 'program P;' + LE + ENUMHDR + LE +
         'var s: TBigSet;' + LE +
         'begin' + LE +
         '  s := [];' + LE +
         '  Include(s, b70);' + LE +
         '  Include(s, b05);' + LE +
         '  WriteLn(b70 in s);' + LE +   { True }
         '  WriteLn(b71 in s);' + LE +   { False }
         '  WriteLn(b05 in s);' + LE +   { True }
         '  Exclude(s, b70);' + LE +
         '  WriteLn(b70 in s)' + LE +    { False }
         'end.';
  AssertRunsOnAll(Src, 'True' + LE + 'False' + LE + 'True' + LE + 'False' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_SetOps_UnionInterDiff;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := 'program P;' + LE + ENUMHDR + LE +
         'var a, b, c: TBigSet;' + LE +
         'begin' + LE +
         '  a := [b05, b70];' + LE +
         '  b := [b05, b40];' + LE +
         '  c := a + b;' + LE +
         '  WriteLn(b05 in c, b40 in c, b70 in c);' + LE +  { True True True }
         '  c := a * b;' + LE +
         '  WriteLn(b05 in c, b40 in c, b70 in c);' + LE +  { True False False }
         '  c := a - b;' + LE +
         '  WriteLn(b05 in c, b70 in c)' + LE +             { False True }
         'end.';
  AssertRunsOnAll(Src,
    'TrueTrueTrue' + LE + 'TrueFalseFalse' + LE + 'FalseTrue' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_Equality;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := 'program P;' + LE + ENUMHDR + LE +
         'var a, b: TBigSet;' + LE +
         'begin' + LE +
         '  a := [b70, b05];' + LE +
         '  b := [b05, b70];' + LE +
         '  WriteLn(a = b);' + LE +      { True }
         '  Include(b, b79);' + LE +
         '  WriteLn(a = b);' + LE +      { False }
         '  WriteLn(a <> b)' + LE +      { True }
         'end.';
  AssertRunsOnAll(Src, 'True' + LE + 'False' + LE + 'True' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_ForIn_CountsMembers;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := 'program P;' + LE + ENUMHDR + LE +
         'var s: TBigSet; e: TBig; n: Int;' + LE +
         'begin' + LE +
         '  s := [b05, b40, b70, b79];' + LE +
         '  n := 0;' + LE +
         '  for e in s do n := n + 1;' + LE +
         '  WriteLn(n);' + LE +          { 4 }
         '  for e in s do Write(Ord(e), '' '');' + LE +
         '  WriteLn()' + LE +
         'end.';
  AssertRunsOnAll(Src, '4' + LE + '5 40 70 79 ' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_Param_And_Return;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := 'program P;' + LE + ENUMHDR + LE +
         'function HasHigh(const x: TBigSet): Boolean;' + LE +
         'begin Result := b70 in x; end;' + LE +
         'function MakeSet: TBigSet;' + LE +
         'begin Result := [b65, b70]; end;' + LE +
         'var s: TBigSet;' + LE +
         'begin' + LE +
         '  s := [b70, b05];' + LE +
         '  WriteLn(HasHigh(s));' + LE +    { True }
         '  s := [b05];' + LE +
         '  WriteLn(HasHigh(s));' + LE +    { False }
         '  s := MakeSet();' + LE +
         '  WriteLn(b65 in s, b70 in s, b05 in s)' + LE +  { True True False }
         'end.';
  AssertRunsOnAll(Src,
    'True' + LE + 'False' + LE + 'TrueTrueFalse' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_RecordField_RoundTrips;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { A jumbo set stored into a record field used to lose every member silently:
    the field received the ADDRESS of a stack scratch buffer instead of a copy
    of the bitmap. }
  Src := 'program P;' + LE + ENUMHDR + LE +
         'type TRec = record S: TBigSet; N: Int; end;' + LE +
         'var r: TRec;' + LE +
         'begin' + LE +
         '  r.S := [];' + LE +
         '  r.S := r.S + [b05];' + LE +
         '  r.S := r.S + [b70];' + LE +
         '  r.N := 7;' + LE +
         '  WriteLn(b05 in r.S, b70 in r.S, b71 in r.S);' + LE +
         '  WriteLn(r.N)' + LE +
         'end.';
  AssertRunsOnAll(Src, 'TrueTrueFalse' + LE + '7' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_ClassField_RoundTrips;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := 'program P;' + LE + ENUMHDR + LE +
         'type THolder = class' + LE +
         '  S: TBigSet;' + LE +
         '  procedure Fill;' + LE +
         'end;' + LE +
         'procedure THolder.Fill;' + LE +
         'begin S := S + [b65]; end;' + LE +
         'var h: THolder;' + LE +
         'begin' + LE +
         '  h := THolder.Create();' + LE +
         '  h.S := [];' + LE +
         '  h.S := h.S + [b40];' + LE +
         '  h.Fill();' + LE +
         '  WriteLn(b40 in h.S, b65 in h.S, b00 in h.S)' + LE +
         'end.';
  AssertRunsOnAll(Src, 'TrueTrueFalse' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_VarParam_RoundTrips;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { Assigning through a var/out parameter must copy the bitmap into the
    caller's storage, not store a pointer into the pointer slot. }
  Src := 'program P;' + LE + ENUMHDR + LE +
         'procedure Fill(var s: TBigSet);' + LE +
         'begin' + LE +
         '  s := [];' + LE +
         '  s := s + [b05];' + LE +
         '  s := s + [b70];' + LE +
         'end;' + LE +
         'procedure FillOut(out s: TBigSet);' + LE +
         'begin s := [b79]; end;' + LE +
         'var a, b: TBigSet;' + LE +
         'begin' + LE +
         '  Fill(a);' + LE +
         '  WriteLn(b05 in a, b70 in a, b71 in a);' + LE +
         '  FillOut(b);' + LE +
         '  WriteLn(b79 in b, b05 in b)' + LE +
         'end.';
  AssertRunsOnAll(Src, 'TrueTrueFalse' + LE + 'TrueFalse' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_Constant;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := 'program P;' + LE + ENUMHDR + LE +
         'const HIGHS: TBigSet = [b65, b70, b79];' + LE +
         'var s: TBigSet;' + LE +
         'begin' + LE +
         '  s := HIGHS;' + LE +
         '  WriteLn(b65 in s, b70 in s, b79 in s, b00 in s)' + LE +  { True True True False }
         'end.';
  AssertRunsOnAll(Src, 'TrueTrueTrueFalse' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_LocalConstants_RoutineNestedAndMethod;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := 'program P;' + LE + ENUMHDR + LE +
         'type TObj = class function Has(K: TBig): Boolean; end;' + LE +
         'function TObj.Has(K: TBig): Boolean;' + LE +
         'const InMethod: TBigSet = [b02, b77];' + LE +
         'begin Result := K in InMethod end;' + LE +
         'function IsOpener(K: TBig): Boolean;' + LE +
         'const Openers = [b01, b05, b66];' + LE +
         '  function Inner(K: TBig): Boolean;' + LE +
         '  const InNested = [b03, b79];' + LE +
         '  begin Result := K in InNested end;' + LE +
         'begin Result := (K in Openers) or Inner(K) end;' + LE +
         'var O: TObj;' + LE +
         'begin' + LE +
         '  O := TObj.Create();' + LE +
         '  WriteLn(IsOpener(b66), IsOpener(b02), IsOpener(b79), IsOpener(b78));' + LE +  { True False True False }
         '  WriteLn(O.Has(b77), O.Has(b02), O.Has(b01))' + LE +                         { True True False }
         'end.';
  AssertRunsOnAll(Src, 'TrueFalseTrueFalse' + LE + 'TrueTrueFalse' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_SelfAssignedSretReturn_NotAliased;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { Comp keeps b70 (which IS in the source) and adds b03 (which is NOT).
    s := Comp(s) must observe s's live value; the trailing t := Comp(s) is the
    non-aliasing control. }
  Src := 'program P;' + LE + ENUMHDR + LE +
         'function Comp(const x: TBigSet): TBigSet;' + LE +
         'begin' + LE +
         '  Result := [];' + LE +
         '  if b70 in x then Include(Result, b70);' + LE +
         '  if b05 in x then Include(Result, b03);' + LE +
         'end;' + LE +
         'var s, t: TBigSet;' + LE +
         'begin' + LE +
         '  s := [b70, b05];' + LE +
         '  s := Comp(s);' + LE +
         '  WriteLn(b70 in s, b03 in s, b05 in s);' + LE +
         '  t := [b70, b05];' + LE +
         '  t := Comp(t);' + LE +
         '  WriteLn(b70 in t, b03 in t, b05 in t)' + LE +
         'end.';
  AssertRunsOnAll(Src, 'TrueTrueFalse' + LE + 'TrueTrueFalse' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_SelfAssignedSret_NonFirstArgPosition;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Src := 'program P;' + LE + ENUMHDR + LE +
         'function Pick(const n: Int; const x: TBigSet): TBigSet;' + LE +
         'begin' + LE +
         '  Result := [];' + LE +
         '  if b70 in x then Include(Result, b70);' + LE +
         '  if n > 0 then Include(Result, b01);' + LE +
         'end;' + LE +
         'var s: TBigSet;' + LE +
         'begin' + LE +
         '  s := [b70, b05];' + LE +
         '  s := Pick(1, s);' + LE +
         '  WriteLn(b70 in s, b01 in s, b05 in s)' + LE +
         'end.';
  AssertRunsOnAll(Src, 'TrueTrueFalse' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_SelfAssignedSret_MethodArgument;
var Src: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  { The receiver R is a different variable — the alias sits in the argument
    list only, which the old receiver-only guard never inspected. }
  Src := 'program P;' + LE + ENUMHDR + LE +
         'type TH = record' + LE +
         '  Tag: Int;' + LE +
         '  function Comp(const x: TBigSet): TBigSet;' + LE +
         'end;' + LE +
         'function TH.Comp(const x: TBigSet): TBigSet;' + LE +
         'begin' + LE +
         '  Result := [];' + LE +
         '  if b70 in x then Include(Result, b70);' + LE +
         '  if Self.Tag > 0 then Include(Result, b02);' + LE +
         'end;' + LE +
         'var s: TBigSet;' + LE +
         '    R: TH;' + LE +
         'begin' + LE +
         '  R.Tag := 1;' + LE +
         '  s := [b70, b05];' + LE +
         '  s := R.Comp(s);' + LE +
         '  WriteLn(b70 in s, b02 in s, b05 in s)' + LE +
         'end.';
  AssertRunsOnAll(Src, 'TrueTrueFalse' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_JumboSet_ArrayElement_MembershipAndCopy;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type TBig = set of Byte;
    var
      B: array[0..1] of TBig;
      D: array of TBig;
      U: TBig;
    begin
      B[0] := [5, 40, 200];
      if 200 in B[0] then WriteLn('y') else WriteLn('n');
      if 6 in B[0] then WriteLn('y') else WriteLn('n');
      B[1] := B[0];
      if 40 in B[1] then WriteLn('y') else WriteLn('n');
      SetLength(D, 1);
      D[0] := B[1];
      if 200 in D[0] then WriteLn('y') else WriteLn('n');
      { Consumers of the element ADDRESS convention: Include/Exclude on an
        element, union of two elements, equality of elements. }
      Include(B[1], 77);
      Exclude(B[1], 5);
      if (77 in B[1]) and not (5 in B[1]) then WriteLn('y') else WriteLn('n');
      U := B[0] + B[1];
      if (5 in U) and (77 in U) then WriteLn('y') else WriteLn('n');
      if B[0] = B[1] then WriteLn('y') else WriteLn('n')
    end.
    ''', 'y' + LE + 'n' + LE + 'y' + LE + 'y' + LE +
         'y' + LE + 'y' + LE + 'n' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_JumboSet_FieldArrayElement;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      TBig = set of Byte;
      TRec = record Arr: array[0..1] of TBig; end;
      THold = class
      public
        FArr: array[0..1] of TBig;
        FDyn: array of TBig;
        function ProbeSelf(): Boolean;
      end;
    function THold.ProbeSelf(): Boolean;
    begin
      Result := 200 in FArr[0]
    end;
    var
      R: TRec;
      H: THold;
      V: TBig;
    begin
      V := [5, 40, 200];
      R.Arr[0] := V;                { record field-array elem store (memcpy) }
      R.Arr[1] := [3, 250];         { set-literal into field-array elem }
      H := THold.Create();
      H.FArr[0] := V;               { class field-array elem store }
      SetLength(H.FDyn, 2);
      H.FDyn[0] := V;               { class dyn-array field elem store }
      V := V - [200];               { mutate source — element must not alias }
      if 200 in R.Arr[0]  then WriteLn('R')  else WriteLn('r');
      if 250 in R.Arr[1]  then WriteLn('L')  else WriteLn('l');
      if 200 in H.FArr[0] then WriteLn('H')  else WriteLn('h');
      if 200 in H.FDyn[0] then WriteLn('D')  else WriteLn('d');
      if H.ProbeSelf()    then WriteLn('S')  else WriteLn('s')
    end.
    ''', 'R' + LE + 'L' + LE + 'H' + LE + 'D' + LE + 'S' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_JumboSet_NestedFieldChainElement;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { A jumbo element of an array field reached through a NESTED record chain
    (O.B.Arr[0]) — the chained-base read arm also had to return the element
    address (QBE SIGSEGV'd on the 8-byte load; this shape was masked before
    the set-literal semantic fix that unblocked it). }
  AssertRunsOnAll('''
    program P;
    type
      TBig = set of Byte;
      TInner = record Arr: array[0..1] of TBig; end;
      TOuter = record Tag: Int64; B: TInner; end;
    var
      O: TOuter;
    begin
      O.Tag := 1;
      O.B.Arr[0] := [5, 200];
      O.B.Arr[1] := [40];
      if 200 in O.B.Arr[0] then WriteLn('a')  else WriteLn('.');
      if 40  in O.B.Arr[0] then WriteLn('.')  else WriteLn('b');
      if 40  in O.B.Arr[1] then WriteLn('c')  else WriteLn('.')
    end.
    ''', 'a' + LE + 'b' + LE + 'c' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_JumboSet_IncludeExcludeFieldArrayElem;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll('''
    program P;
    type
      TBig = set of Byte;
      THold = class
      public
        FArr: array[0..1] of TBig;
        FDyn: array of TBig;
      end;
    var H: THold;
    begin
      H := THold.Create();
      H.FArr[0] := [5];
      H.FArr[1] := [6];
      Include(H.FArr[1], 200);      { must target element 1, not 0 }
      Exclude(H.FArr[1], 6);
      if 200 in H.FArr[1] then WriteLn('i')   else WriteLn('.');
      if 6   in H.FArr[1] then WriteLn('.')   else WriteLn('x');
      if 5   in H.FArr[0] then WriteLn('k')   else WriteLn('.');
      if 200 in H.FArr[0] then WriteLn('.')   else WriteLn('c');
      SetLength(H.FDyn, 2);
      H.FDyn[0] := [10];
      H.FDyn[1] := [20];
      Include(H.FDyn[1], 250);      { dyn field: must not corrupt the data ptr }
      if 250 in H.FDyn[1] then WriteLn('d')   else WriteLn('.');
      if 10  in H.FDyn[0] then WriteLn('e')   else WriteLn('.')
    end.
    ''', 'i' + LE + 'x' + LE + 'k' + LE + 'c' + LE + 'd' + LE + 'e' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_CallResultOperands;
const
  Src = '''
    program JO;
    type
      TBig = 0..199;
      TJumbo = set of TBig;
      THold = class
        function Pair(A, B: Int): TJumbo;
      end;
    function Mine(A, B: Int): TJumbo; begin Result := [A, B] end;
    function THold.Pair(A, B: Int): TJumbo; begin Result := [A, B] end;
    var H: THold; X: TJumbo; I: Int;
    begin
      H := THold.Create();
      I := 150;
      WriteLn(7 in Mine(7, 199), ' ', I in Mine(7, 150), ' ', 8 in Mine(7, 199));
      X := Mine(1, 2) + [100];
      WriteLn(1 in X, ' ', 100 in X, ' ', 3 in X);
      WriteLn(Mine(1, 2) = Mine(2, 1), ' ', Mine(1, 2) = Mine(1, 3));
      WriteLn(9 in H.Pair(9, 10), ' ', I in H.Pair(9, 150), ' ', 11 in H.Pair(9, 10))
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'True True False' + LineEnding +
    'True True False' + LineEnding + 'True False' + LineEnding +
    'True True False' + LineEnding, 0);
end;

procedure TE2EJumboSetTests.TestRun_AggregateResults_EveryCallForm;
const
  Src = '''
    program AggForms;
    type
      TBig = 0..199;
      TJumbo = set of TBig;
      TTri = array[0..2] of string;
      ISets = interface
        function Pair(A, B: Int): TJumbo;
        function Tri(const S: string): TTri;
      end;
      TBase = class(TObject, ISets)
      public
        Tag: Int;
        function Pair(A, B: Int): TJumbo; virtual;
        function Tri(const S: string): TTri; virtual;
      end;
      TKid = class(TBase)
      public
        function Pair(A, B: Int): TJumbo; override;
        procedure Go();
      end;
    var Calls: Int;
    function TBase.Pair(A, B: Int): TJumbo; begin Inc(Calls); Result := [A, B] end;
    function TBase.Tri(const S: string): TTri;
    begin
      Inc(Calls); Result[0] := S; Result[1] := S + S; Result[2] := '!'
    end;
    function TKid.Pair(A, B: Int): TJumbo; begin Inc(Calls); Result := [A] end;
    procedure TKid.Go();
    var X: TJumbo;
    begin
      inherited Pair(1, 2);
      Pair(3, 4);
      Self.Pair(5, 6);
      Tri('a');
      Self.Tri('b');
      X := inherited Pair(7, 8);
      WriteLn('inherited ', 8 in X, ' ', 8 in inherited Pair(7, 8), ' ', 8 in Pair(7, 8))
    end;
    procedure Run();
    var K: TKid; S: ISets; T: TTri;
    begin
      K := TKid.Create();
      K.Tag := 42;
      S := K;
      K.Pair(1, 2);
      K.Tri('c');
      S.Pair(1, 2);
      S.Tri('d');
      K.Go();
      WriteLn('iface ', 120 in S.Pair(1, 120), ' ', 2 in S.Pair(1, 120));
      T := S.Tri('ab');
      WriteLn(T[0], ' ', T[1], ' ', T[2], ' ', S.Tri('z')[1]);
      WriteLn('tag ', K.Tag, ' calls ', Calls)
    end;
    begin
      Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'inherited True True False' + LineEnding +
    'iface False False' + LineEnding +
    'ab abab ! zz' + LineEnding +
    'tag 42 calls 16' + LineEnding, 0);
  AssertLeakFreeOnAll(Src, '');
end;

procedure TE2EJumboSetTests.TestRun_NestedOperators_KeepTheirOperands;
const
  Src = '''
    program P;
    type
      TB = set of Byte;
      T65 = set of 0..64;
      T128 = set of 0..127;
      T129 = set of 0..128;
      TR = record N: Int; S: TB; end;
    var
      R: TR;
      A: array[0..1] of TB;
      G, H: TB;
      I: Int;

    procedure Dump(const S: TB);
    var
      K: Int;
    begin
      for K := 0 to 255 do
        if K in S then Write(K, ' ');
      WriteLn();
    end;

    function Diff(X, Y: TB): TB;
    begin
      Result := (X - Y) + (Y - X);
    end;

    procedure Put(const X, Y: TB; var Z: TB);
    begin
      Z := (X - Y) + (Y - X);
    end;

    procedure Local();
    var
      V, W, S: TB;
      B, C: T65;
      D, E: T128;
      M, N: T129;
      K, Sum: Int;
      F: reference to procedure;
    begin
      V := [1]; W := [2];
      Dump((V + [53]) + (W + V));
      WriteLn(Ord((V + W) = (V - W)), Ord((V + W) <> (W + V)),
        Ord((V + [9]) <= (W + [9])), Ord((V + W) >= (W - V)));
      Dump([7] - ([8] - ([9] + V)));
      Dump(Diff(V + [9], (W + [10]) - Diff(V, W + V)));
      Put(V + [9], (W + V) - [3], S);
      Dump(S);
      S := W - (S - (S * W));
      Dump(S);
      B := [0, 64]; C := (B - [0]) + ([1] + (B * [0]));
      WriteLn(Ord(0 in C), Ord(1 in C), Ord(64 in C), Ord(63 in C));
      D := [127]; E := (D + [5]) - (D * [127]);
      WriteLn(Ord(5 in E), Ord(127 in E), Ord(127 in (E + (D - [5]))));
      M := [128]; N := (M + [5]) - (M - [5]);
      WriteLn(Ord(5 in N), Ord(128 in N));
      Sum := 0;
      for K in (V + [10]) + (W + [20]) do
        if K in (V + [20]) - (W - [20]) then
          Sum := Sum + K;
      WriteLn(Sum);
      for K := 1 to 100000 do
        S := (S + [100]) - (V + [K and 7]);
      Dump(S);
      F := procedure
        begin
          W := (V + [30]) + (W - V);
          Dump(W);
        end;
      F();
    end;

    begin
      Local();
      G := [1]; H := [2];
      Dump((G + [53]) + (H + G));
      R.S := [1, 2]; A[1] := [2, 3];
      R.S := (A[1] + G) - (R.S - A[1]);
      Dump(R.S);
      G := H - G;
      G := (H + [4]) - (G - [4]);
      Include(G, 200);
      Exclude(G, 4);
      Dump(G);
      for I := 1 to 3 do
        H := (H + [I]) - (H * [I - 1]);
      Dump(H);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1 2 53 ' + LE +
    '0001' + LE +
    '7 ' + LE +
    '1 9 10 ' + LE +
    '2 9 ' + LE +
    '2 ' + LE +
    '1110' + LE +
    '101' + LE +
    '10' + LE +
    '21' + LE +
    '100 ' + LE +
    '1 2 30 ' + LE +
    '1 2 53 ' + LE +
    '2 3 ' + LE +
    '200 ' + LE +
    '3 ' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_ResultIntoTargetTheCallReads;
const
  Src = '''
    program P;
    type
      TB = set of Byte;
      TRec = record A, B, C: Int; end;
      TArr = array[0..3] of Int;
      IGet = interface function Get(): TB; end;
      TObj = class(TObject, IGet)
        function Get(): TB;
        property P: TB read Get;
      end;
      TKid = class(TObj)
        procedure Go();
      end;
      TFn = function: TB;
    var
      V: TB;
      R: TRec;
      A: TArr;
      O: TObj;
      G: IGet;
      F: TFn;

    function Grow(): TB;
    begin
      Result := V + [9];
    end;

    function MoreR(): TRec;
    begin
      Result.C := R.A + R.B;
      Result.A := R.A + 1;
      Result.B := R.B;
    end;

    function MoreA(): TArr;
    begin
      Result[3] := A[0];
      Result[0] := A[3] + 1;
      Result[1] := A[1];
      Result[2] := A[2];
    end;

    function TObj.Get(): TB;
    begin
      Result := V * [0..99];
    end;

    procedure TKid.Go();
    begin
      V := inherited Get();
    end;

    procedure ViaVar(var X: TB);
    begin
      X := Grow();
    end;

    begin
      V := [1, 2];
      V := Grow();
      WriteLn(Ord(1 in V), Ord(2 in V), Ord(9 in V));
      ViaVar(V);
      F := @Grow;
      V := F();
      O := TKid.Create();
      G := O;
      V := O.Get();
      V := O.P;
      V := G.Get();
      TKid(O).Go();
      WriteLn(Ord(1 in V), Ord(2 in V), Ord(9 in V));
      R.A := 1; R.B := 2;
      R := MoreR();
      WriteLn(R.A, R.B, R.C);
      A[0] := 7; A[1] := 8; A[2] := 9; A[3] := 1;
      A := MoreA();
      WriteLn(A[0], A[1], A[2], A[3]);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '111' + LE +
    '111' + LE +
    '223' + LE +
    '2897' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_LargeResults_ThroughProcValuesAndGetters;
const
  Src = '''
    program P;
    uses SysUtils;
    type
      TB = set of Byte;
      TFn = function(N: Int): TB;
      TRef = reference to function(N: Int): TB;
      TOf = function(N: Int): TB of object;
      TArr = array[0..2] of string;
      TArrFn = function(N: Int): TArr;
      TC = class
        S: TB;
        F: TFn;
        R: TRef;
        M: TOf;
        function Item(I: Int): TB;
        function G(N: Int): TB;
        static function Mk(N: Int): TB;
        procedure Go();
        property Items[I: Int]: TB read Item; default;
      end;

    function TC.Item(I: Int): TB;
    begin
      Result := S + [I];
    end;

    function TC.G(N: Int): TB;
    begin
      Result := S + [N];
    end;

    static function TC.Mk(N: Int): TB;
    begin
      Result := [N];
    end;

    function Plain(N: Int): TB;
    begin
      Result := [N, 200];
    end;

    function GetFn(): TFn;
    begin
      Result := @Plain;
    end;

    function Arr(N: Int): TArr;
    begin
      Result[1] := IntToStr(N);
    end;

    procedure TC.Go();
    var
      L: TB;
    begin
      L := G(3) + Items[4];
      WriteLn(Ord(3 in L), Ord(4 in L), Ord(5 in L));
      L := F(9) + R(8) + M(7);
      WriteLn(Ord(9 in L), Ord(8 in L), Ord(7 in L));
    end;

    var
      C: TC;
      V: TB;
      F: TArrFn;
      A: TArr;
    begin
      C := TC.Create();
      C.S := [1];
      C.F := @Plain;
      C.R := function(N: Int): TB begin Result := [N] end;
      C.M := @C.G;
      V := C[5] + C.Items[6];
      WriteLn(Ord(5 in V), Ord(6 in V), Ord(1 in V), Ord(6 in C.F(6)));
      V := GetFn()(3) - TC.Mk(3);
      WriteLn(Ord(3 in V), Ord(200 in V));
      V := C.F(4) * C.F(5);
      WriteLn(Ord(4 in V), Ord(200 in V));
      V := C.R(4) + C.M(8);
      WriteLn(Ord(4 in V), Ord(8 in V));
      C.Go();
      F := @Arr;
      A := F(3);
      WriteLn(A[1], F(4)[1]);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1111' + LE +
    '01' + LE +
    '01' + LE +
    '11' + LE +
    '110' + LE +
    '111' + LE +
    '34' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_NestedOperators_ThreadsAndRecursion;
const
  Src = '''
    program P;
    uses Classes;
    type
      TB = set of Byte;
      TWorker = class(TThread)
        Base, Wrong: Int;
        procedure Execute(); override;
      end;

    function Build(N: Int): TB;
    begin
      if N = 0 then
        Exit([]);
      Result := ([N] + Build(N - 1)) + (Build(N div 2) + [N + 100]);
    end;

    function Bad(ABase: Int): Int;
    var
      V, W, S: TB;
      I: Int;
    begin
      Result := 0;
      V := [ABase]; W := [ABase + 1];
      for I := 1 to 20000 do
      begin
        S := (V + [ABase + 2]) + (W + [ABase + 3]);
        if S <> [ABase, ABase + 1, ABase + 2, ABase + 3] then
          Inc(Result);
      end;
    end;

    procedure TWorker.Execute();
    begin
      Wrong := Bad(Base);
    end;

    var
      T: array[0..3] of TWorker;
      I, N, Wrong: Int;
      S, V: TB;
    begin
      S := Build(6);
      N := 0;
      for I in S do
        N := N + I;
      WriteLn(N);
      for I := 0 to 3 do
      begin
        T[I] := TWorker.Create(True);
        T[I].Base := I * 10;
        T[I].Start();
      end;
      Wrong := 0;
      V := [200];
      for I := 1 to 20000 do
      begin
        S := (V + [201]) + ([202] + (V + [203]));
        if S <> [200..203] then
          Inc(Wrong);
      end;
      for I := 0 to 3 do
      begin
        T[I].WaitFor();
        Wrong := Wrong + T[I].Wrong;
      end;
      WriteLn(Wrong);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '642' + LE +
    '0' + LE, 0);
end;

procedure TE2EJumboSetTests.TestRun_NestedOperators_InUnitSections;
const
  UnitSrc = '''
    unit JSetU;
    interface
    type TB = set of Byte;
    var U: TB;
    function Sum(const S: TB): Int;
    implementation
    var V, W: TB;
    function Sum(const S: TB): Int;
    var I: Int;
    begin Result := 0; for I in S do Result := Result + I end;
    initialization
      V := [1]; W := [2];
      U := (V + [53]) + (W + V);
    finalization
      U := (V + [100]) + (W + V);
      WriteLn(Sum(U), ' ', Sum((U - [100]) + ([7] + (U * [100]))));
    end.
    ''';
  Src = '''
    program P;
    uses JSetU;
    begin
      WriteLn(Sum(U));
      if Sum((U + [10]) - (U - [1])) <> 11 then
        WriteLn('wrong');
    end.
    ''';
var
  Outp: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compiles and runs',
    CompileAndRunWithUnit('JSetU', UnitSrc, Src, Outp, Rc));
  AssertEquals('exit code', 0, Rc);
  AssertEquals('stdout', '56' + LE + '103 110' + LE, Outp);
end;

procedure TE2EJumboSetTests.TestRun_LeftOperand_ReadBeforeRightCalls;
const
  Src = '''
    program P;
    type
      TB = set of Byte;
      TS = set of 0..9;
    var
      V: TB;
      S: TS;

    function Next(): TB;
    begin
      Include(V, 5);
      Result := [3];
    end;

    function NextS(): TS;
    begin
      Include(S, 5);
      Result := [3];
    end;

    begin
      V := [1]; S := [1];
      WriteLn(Ord(5 in (V + Next())), Ord(5 in (S + NextS())));
      V := [1];
      WriteLn(Ord(V <= Next()), Ord(V = [1, 5]));
      V := [1];
      WriteLn(Ord(5 in (V + [Ord(3 in Next()) + 6])), Ord(5 in V));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '00' + LE +
    '01' + LE +
    '01' + LE, 0);
end;

initialization
  RegisterTest(TE2EJumboSetTests);

end.
