{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.pointers;

{ E2E tests for pointer operations: GetMem/FreeMem, typed pointer dereferencing,
  and nil checks. }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EPointersTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { Inc and Dec of what a pointer leads to: a field, an element of an array
      field, with one index or two, and a pointer: arm64 left the index out,
      so Inc(P^.B[N]) changed B[0], and Inc(P^.D[N]) the address of the
      array (BUG-20261223-arm64-inc-deref-field-element) }
    procedure TestRun_IncDecThroughPointer_EveryTarget;
    { P^ := V through pointers to plain, string and object rows, from a
      variable, a call and the target itself; each object is freed once, when
      its row is replaced }
    procedure TestRun_PointerWriteOfStaticArray;
    procedure TestRun_Pointers_WidthsConversionsCasts;
    procedure TestRun_AddrOfVarParam_IsCallersVariable;
    procedure TestRun_CastToUnitLocalPointerType;
    procedure TestRun_Pointer_GetMem_WriteRead_FreeMem;
    { System's pointer aliases read and write through, with no uses clause. }
    procedure TestRun_SystemPointerAliases;
    { A 1- or 2-byte integer written through a pointer reads back at its own
      width and sign.  The variable's 8-byte slot was read whole, so the
      narrow store left stale upper bytes: Int8 -6 read as 250, SmallInt -300
      as 65236 -- globals, locals and var params alike. }
    procedure TestRun_NarrowIntThroughPointer_ReadsBack;
    { The same for a 4-byte Int32 and UInt32, written through a pointer or
      by Move: a whole-slot read kept the stale upper bytes, so Int32 -7
      widened to Int64 read 4294967289 (arm64) -- globals, locals and var
      params alike.  Sign-sensitive consumers (Int64 conversion,
      arithmetic, Format) show it; WriteLn of the variable alone did not. }
    procedure TestRun_Int32ThroughPointer_ReadsBack;
    procedure TestRun_Pointer_TypedPointer_Deref;
    procedure TestRun_Pointer_NilCheck;
    { BUG-20261224-x86-pchar-compare-32bit: two PChars compare as whole
      addresses, unsigned: x86-64 compared their low 32 bits, so one whose
      low half is 0 was equal to nil }
    procedure TestRun_PCharComparison_WholeAddress;
    procedure TestRun_PCharSubscript_ChrAssignment;
    procedure TestRun_PCharSubscript_HashCharLiteralAssignment;
    { PChar(P)[I] := V writes through a cast base, as the read does
      (BUG-20261113-cast-subscript-lvalue) }
    procedure TestRun_PCharCastSubscript_Assignment;
    { another unit's IMPLEMENTATION-private PByte = ^Byte must not hide the
      built-in PByte from a unit that casts with it: PByte(ABuf) was an
      arm64 "call 'PByte' with no lowering" internal error
      (BUG-20261103-undeclared-pointer-cast-internal-error); both uses
      orders }
    procedure TestRun_ImplPrivatePointerAlias_DoesNotHideBuiltin;
    procedure TestRun_StaticArrayOfPChar_ElementPreservesAllBits;
    procedure TestRun_DoublePointerWrite_PreservesValue;
    procedure TestRun_SinglePointerWrite_NoAdjacentSlotClobber;
    procedure TestRun_Int64PointerWrite_IntegerRhsWidened;
    procedure TestRun_Int64PointerWrite_CardinalRhsZeroExtended;
    procedure TestRun_DoublePointerWrite_IntegerRhsConverted;
    procedure TestRun_SinglePointerWrite_IntegerRhsConverted;
    procedure TestRun_DoublePointerWrite_SingleRhsWidened;
    { Added by the hardening sweep — run on BOTH backends. }
    procedure TestRun_PointerToRecordField;
    procedure TestRun_PointerParam;
    procedure TestRun_PointerEquality;
    procedure TestRun_PointerToArrayElement;
    procedure TestRun_LinkedListViaGetMem;
    { BUG-039: whole-RECORD store through a typed pointer (P^ := V) used to
      store the record's ADDRESS instead of copying its bytes — the root of
      TList<TRec>/TDictionary<K,TRec> returning garbage.  Managed fields
      must retain/release like any record copy. }
    procedure TestRun_PointerWrite_WholeRecord;
    procedure TestRun_PointerWrite_RecordWithString;
    { P^ := V through a ^string, ^TClass and ^array of T: a value the
      expression already owns (a constructor, a concatenation, a function
      result) is stored without another reference, a borrowed one is
      retained, and P^ := P^ keeps the value alive.  Leak-free on every
      backend, and the object is destroyed when its last reference goes. }
    procedure TestRun_PointerWrite_ManagedOwnership_LeakFree;
    { leg 20: @Obj.ArrayField[I] — address of an element of a static-array
      field of a class instance.  memcpy from that address proves the base
      (instance ptr + field offset + index*elemsize) is computed correctly. }
    procedure TestRun_AddrOfClassArrayFieldElement;
    { P4-1 address-of forms: @GlobalIntf (arm64 NotYet), @O.N through a var
      class parameter (arm64 read the SLOT -- wrote to the wrong place),
      @Arr[I].F, @DynArr[I].F, @Arr[I].A[J], @O.Rec.F, @O.Rec.A[J] }
    procedure TestRun_AddrOfFieldForms;
    { P^.Method() / P^.Method statements / GetP()^ := / GetP()^.F := on a
      class, an interface (incl. sret results and arguments) and a record }
    procedure TestRun_DerefMethodCallsAndCallResultDerefs;
    procedure TestRun_Move_CopiesAndHandlesOverlap;
    procedure TestRun_Move_MethodNamedMoveStillCalled;
    procedure TestRun_FillByte_FillsAndTruncatesValue;
    { the address of a dereference is the pointer itself: @R^ written out,
      and Move / FillByte with a dereferenced argument on either side,
      through a typed and a cast pointer (x86-64 rejected all of them as an
      unsupported TAddrOfExpr form) }
    procedure TestRun_AddrOfDeref_MoveFillByteAndAt;
    { writes through P^[I]: an element, a record element's field, a
      multi-dimensional and a chained element, in a loop and through Inc --
      the statement form did not parse }
    procedure TestRun_SubscriptAfterDeref_Writes;
    { GH #262: typed-pointer arithmetic is scaled by SizeOf(T), as in FPC
      and C -- ^T - ^T counts elements, ^T + N and Inc/Dec move N elements;
      Pointer and PChar keep stepping bytes }
    procedure TestRun_PointerDifference_Issue262;
    procedure TestRun_TypedPointerArithmetic_ScalesByElementSize;
    { a write through a second dereference, P^.Inner^.V := V and
      O.Inner^.V := V, and a call or a deeper chain after it (the statement
      parser stopped at the second '^' and reported a bare reference) }
    procedure TestRun_WriteThroughChainedDeref;
    { P^.Arr[I].F := V and P^.Arr[I][J] := V: the chain goes on past a
      field's element (a parse error, "Expected ':=' but got '.'") }
    procedure TestRun_WriteThroughDerefFieldElement;
    { a same-type record cast of a dereference, a getter's dereference, a
      call's dereference and an array element }
    procedure TestRun_RecordCastOfDerefAndElement;
  end;

implementation

procedure TE2EPointersTests.TestRun_PointerDifference_Issue262;
const
  Src = '''
    program pm;
    var
      s, e: ^Int16;
      x: Int64;
      a: array [0..254] of Int16;
    begin
      e := @a[254];
      s := @a[0];
      x := (e - (s));
      WriteLn(x);
      WriteLn(s - e);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '254' + LineEnding + '-254' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_TypedPointerArithmetic_ScalesByElementSize;
const
  Src = '''
    program PA;
    type
      TRec = record A, B, C: Int32; end;   { 12 bytes: not a power of two }
      PRec = ^TRec;
      PI32 = ^Int32;
      PPtr = ^Pointer;
    var
      a8: array[0..9] of Int8;
      a16: array[0..9] of UInt16;
      a32: array[0..9] of Int32;
      a64: array[0..9] of Int64;
      au64: array[0..9] of UInt64;
      ad: array[0..9] of Float64;
      recs: array[0..9] of TRec;
      ap: array[0..9] of Pointer;
      p8: ^Int8;
      p16: ^UInt16;
      p32, q32: PI32;
      p64: ^Int64;
      pu64: ^UInt64;
      pd: ^Float64;
      pr, pr2: PRec;
      pp: PPtr;
      raw: Pointer;
      pc: PChar;
      n: Int32;
      big: Int64;
      I: Int;

    procedure Step(var P: PI32; N: Int);
    begin
      Inc(P, N);
    end;

    function LocalSum(): Int64;
    var
      L: array[0..3] of Int64;
      Q, E: ^Int64;
    begin
      L[0] := 1; L[1] := 20; L[2] := 300; L[3] := 4000;
      Q := @L[0];
      E := @L[3];
      Result := 0;
      while Q <> E + 1 do
      begin
        Result := Result + Q^;
        Inc(Q);
      end;
      Result := Result + (E - @L[0]);
    end;

    begin
      for I := 0 to 9 do
      begin
        a8[I] := Int8(I - 5);
        a16[I] := UInt16(65530 + I);
        a32[I] := I * 10;
        a64[I] := Int64(I) * 1000000000000;
        au64[I] := High(UInt64) - UInt64(I);
        ad[I] := I + 0.5;
        recs[I].B := I + 100;
        ap[I] := @a32[I];
      end;
      p8 := @a8[0];
      WriteLn('i8 ', (p8 + 9)^, ' ', (p8 + 9) - p8);
      p16 := @a16[2];
      WriteLn('u16 ', (p16 + 3)^, ' ', (p16 - 2)^);
      p32 := @a32[0];
      WriteLn('i32 ', (p32 + 3)^, ' ', (4 + p32)^);
      p32 := p32 + 5;  WriteLn('i32 ', p32^);
      p32 := p32 - 2;  WriteLn('i32 ', p32^);
      n := -1;         WriteLn('i32 ', (p32 + n)^);
      Inc(p32);        WriteLn('inc ', p32^);
      n := 4;
      Inc(p32, n);     WriteLn('inc ', p32^);
      Dec(p32);        WriteLn('dec ', p32^);
      Dec(p32, 2);     WriteLn('dec ', p32^);
      Step(p32, 3);    WriteLn('var ', p32^);
      q32 := @a32[0];
      WriteLn('diff ', p32 - q32, ' ', q32 - p32);
      p64 := @a64[1];
      WriteLn('i64 ', (p64 + 8)^, ' ', (p64 + 8) - p64);
      pu64 := @au64[9];
      WriteLn('u64 ', (pu64 - 9)^);
      pd := @ad[0];
      WriteLn('dbl ', Trunc((pd + 7)^ * 2));
      pr := @recs[0];
      pr2 := pr + 3;   WriteLn('rec ', pr2^.B, ' ', pr2 - pr);
      Inc(pr2, 2);     WriteLn('rec ', pr2^.B);
      Dec(pr2);        WriteLn('rec ', pr2^.B, ' ', pr - pr2);
      pp := @ap[0];
      WriteLn('ptr ', PI32((pp + 6)^)^);
      big := 3;
      WriteLn('big ', (@a64[0] + big)^ div 1000000000000);
      raw := @a32[0];
      raw := raw + 4;  WriteLn('raw ', PI32(raw)^);
      WriteLn('raw ', raw - Pointer(@a32[0]));
      pc := PChar(@a32[0]);
      pc := pc + 8;    WriteLn('pch ', PI32(Pointer(pc))^);
      WriteLn('loc ', LocalSum());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'i8 4 9' + LineEnding +
    'u16 65535 65530' + LineEnding +
    'i32 30 40' + LineEnding +
    'i32 50' + LineEnding +
    'i32 30' + LineEnding +
    'i32 20' + LineEnding +
    'inc 40' + LineEnding +
    'inc 80' + LineEnding +
    'dec 70' + LineEnding +
    'dec 50' + LineEnding +
    'var 80' + LineEnding +
    'diff 8 -8' + LineEnding +
    'i64 9000000000000 8' + LineEnding +
    'u64 18446744073709551615' + LineEnding +
    'dbl 15' + LineEnding +
    'rec 103 3' + LineEnding +
    'rec 105' + LineEnding +
    'rec 104 -4' + LineEnding +
    'ptr 60' + LineEnding +
    'big 3' + LineEnding +
    'raw 10' + LineEnding +
    'raw 4' + LineEnding +
    'pch 20' + LineEnding +
    'loc 4324' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_SubscriptAfterDeref_Writes;
const
  Src = '''
    program PD;
    type
      TPt = record X, Y: Int; end;
      TArr = array[0..3] of Int;
      TPts = array[0..1] of TPt;
      PArr = ^TArr; PPts = ^TPts;
      TGrid = array[0..1, 0..2] of Int; PGrid = ^TGrid;
    var a: TArr; P: PArr; pts: TPts; Q: PPts; g: TGrid; G2: PGrid; I: Int;
    begin
      P := @a; Q := @pts; G2 := @g;
      P^[0] := 9; P^[3] := P^[0] + 1;
      for I := 1 to 2 do P^[I] := I * 100;
      Q^[1].Y := 42; Q^[0].X := 7;
      G2^[1, 2] := 5; G2^[0][1] := 6;
      Inc(P^[3]);
      WriteLn(a[0], ' ', a[1], ' ', a[2], ' ', a[3], ' ', pts[1].Y, ' ',
        pts[0].X, ' ', g[1, 2], ' ', g[0, 1])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '9 100 200 11 42 7 5 6' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_AddrOfVarParam_IsCallersVariable;
const
  { @V for a var parameter V is the CALLER's variable address -- what the
    slot already holds.  arm64 rejected it ("address-of on this
    expression"); net.sockets.FillSockAddr(var AAddr) passes @AAddr on. }
  Src = '''
    program P;
    type TPt = record X, Y: Int; end;
    procedure Poke(Dst: Pointer);
    var P: ^Int;
    begin
      P := Dst;
      P^ := 42
    end;
    procedure Fill(var R: TPt; var N: Int);
    begin
      Poke(@N);
      Poke(@R)
    end;
    var Q: TPt; K: Int;
    begin
      Q.Y := 7;
      Fill(Q, K);
      WriteLn(K, ' ', Q.X, ' ', Q.Y)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42 42 7' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_AddrOfFieldForms;
const
  Src = '''
    program P;
    type
      IFoo = interface function Get: Int; end;
      TFoo = class(TObject, IFoo)
        V: Int;
        function Get: Int;
      end;
      TRec = record A, B: Int; Arr: array[0..3] of Int; end;
      TObj = class
        N: Int;
        R: TRec;
      end;
      PInt = ^Int;
      PIFoo = ^IFoo;
    var
      GI: IFoo;
      Recs: array[0..2] of TRec;
      DRecs: array of TRec;
    function TFoo.Get: Int; begin Result := V end;
    procedure SetVia(P: PInt; V: Int); begin P^ := V end;
    procedure VarRec(var R: TRec); begin SetVia(@R.B, 77); SetVia(@R.Arr[2], 78) end;
    procedure VarObj(var O: TObj); begin SetVia(@O.N, 55) end;
    procedure UseIntfPtr(P: PIFoo); var I: IFoo; begin I := P^; WriteLn(I.Get()) end;
    var
      R: TRec; O: TObj; F: TFoo;
    begin
      F := TFoo.Create(); F.V := 42; GI := F;
      UseIntfPtr(@GI);
      VarRec(R); WriteLn(R.B, ' ', R.Arr[2]);
      O := TObj.Create(); VarObj(O); WriteLn(O.N);
      SetVia(@Recs[1].B, 11);
      SetLength(DRecs, 3); SetVia(@DRecs[2].A, 12);
      SetVia(@Recs[1].Arr[3], 13);
      SetVia(@O.R.B, 14);
      SetVia(@O.R.Arr[1], 15);
      WriteLn(Recs[1].B, ' ', DRecs[2].A, ' ', Recs[1].Arr[3], ' ', O.R.B, ' ', O.R.Arr[1]);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '42' + LineEnding + '77 78' + LineEnding + '55' +
    LineEnding + '11 12 13 14 15' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_DerefMethodCallsAndCallResultDerefs;
const
  Src = '''
    program DerefCalls;
    type
      IFoo = interface
        function Get: Int;
        function Name: String;
        function Self2: IFoo;
        procedure Add(N: Int; const S: String);
      end;
      TFoo = class(TObject, IFoo)
        V: Int;
        function Get: Int; function Name: String; function Self2: IFoo;
        procedure Add(N: Int; const S: String);
      end;
      PIFoo = ^IFoo;
      PFoo = ^TFoo;
      TIn = record Y: Int; end;
      TRec = record X: Int; Inner: TIn; end;
      PRec = ^TRec;
      PInt = ^Int;
    function TFoo.Get: Int; begin Result := V end;
    function TFoo.Name: String; begin Result := 'foo' + IntToStr(V) end;
    function TFoo.Self2: IFoo; begin Result := Self end;
    procedure TFoo.Add(N: Int; const S: String); begin V := V + N + Length(S) end;
    var GR: TRec; GN: Int; GF: TFoo;
    function GetP: PRec; begin Result := @GR end;
    function GetN: PInt; begin Result := @GN end;
    function GetF: PFoo; begin Result := @GF end;
    var I: IFoo; P: PIFoo; Q: PFoo; Arr: array[0..1] of IFoo; PA: PIFoo;
    begin
      GF := TFoo.Create(); GF.V := 3; I := GF; P := @I; Q := @GF;
      WriteLn(Q^.Get(), ' ', P^.Get(), ' ', P^.Name(), ' ', P^.Self2().Get());
      Q^.Add(1, ''); P^.Add(2, 'ab'); GetF()^.Add(0, 'x');
      WriteLn(I.Get(), ' ', GetF()^.Get());
      Arr[1] := I; PA := @Arr[1]; WriteLn(PA^.Name());
      GetP()^.X := 7; GetP()^.Inner.Y := 8; GetN()^ := 9; GetF()^.V := 5;
      WriteLn(GR.X, ' ', GR.Inner.Y, ' ', GN, ' ', GetP()^.X, ' ', (GetP())^.Inner.Y, ' ', GF.V);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, '3 3 foo3 3' + LineEnding + '9 9' + LineEnding +
    'foo9' + LineEnding + '7 8 9 7 8 5' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_CastToUnitLocalPointerType;
const
  { PNode(P) where PNode is declared in a unit's IMPLEMENTATION: arm64 only
    recognised a value cast whose name the program-level symbol table could
    resolve, so this failed with "this call form ('PNode')" -- and that is
    exactly how the fiber runtime builds its stack-pool nodes. }
  UnitSrc = '''
    unit ptcast;
    interface
    function Probe(P: Pointer): Int;
    implementation
    type
      PNode = ^TNode;
      TNode = record Next: PNode; Total: Int64; end;
    function Probe(P: Pointer): Int;
    var N: PNode;
    begin
      N := PNode(P + 8);
      N^.Total := 5;
      Result := Int32(N^.Total)
    end;
    end.
    ''';
  Src = '''
    program P;
    uses ptcast;
    var Buf: array[0..63] of Byte;
    begin
      WriteLn(Probe(@Buf[0]))
    end.
    ''';
var
  Output: string;
  Code: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compile+run: ' + Output,
    CompileAndRunWithUnit('ptcast', UnitSrc, Src, Output, Code));
  AssertEquals('exit code', 0, Code);
  AssertEquals('stdout', '5' + LineEnding, Output);
end;

procedure TE2EPointersTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-pointers');
end;

const
  LE = #10;

  SrcGetMemWriteRead = '''
    program P;
    var P1: ^Int;
    begin
      P1 := GetMem(4);
      P1^ := 42;
      WriteLn(P1^);
      FreeMem(P1)
    end.
    ''';

  SrcTypedPointerDeref = '''
    program P;
    var
      A: Int;
      P1: ^Int;
    begin
      A  := 99;
      P1 := @A;
      WriteLn(P1^)
    end.
    ''';

  SrcPointerNilCheck = '''
    program P;
    var P1: ^Int;
    begin
      P1 := nil;
      if P1 = nil then
        WriteLn('nil')
      else
        WriteLn('not nil')
    end.
    ''';

  { Regression: assigning a PChar value to Arr[I] of a static
    array-of-PChar used to emit storew (32-bit) instead of storel,
    truncating the heap pointer's high 32 bits to zero. }
  SrcStaticArrayPChar = '''
    program P;
    procedure Print(P: PChar);
    begin
      WriteLn(string(P))
    end;
    var
      Arr: array[0..1] of PChar;
      A, B: PChar;
      I: Int;
    begin
      A := GetMem(3);
      for I := 0 to 1 do A[I] := Chr(72 + I);
      A[2] := Chr(0);
      B := GetMem(3);
      for I := 0 to 1 do B[I] := Chr(89 + I);
      B[2] := Chr(0);
      Arr[0] := A;
      Arr[1] := B;
      Print(Arr[0]);
      Print(Arr[1]);
      FreeMem(A);
      FreeMem(B)
    end.
    ''';

  { Regression: P[I] := #N (Char literal) previously emitted a string-literal
    data item and storeb of its data pointer's low byte (the address byte),
    instead of N itself.  Verifies both ASCII characters and the NUL
    terminator land in the buffer correctly. }
  SrcPCharSubscriptHashChar = '''
    program P;
    var
      P1: PChar;
    begin
      P1 := GetMem(5);
      P1[0] := #65;
      P1[1] := #66;
      P1[2] := #67;
      P1[3] := #68;
      P1[4] := #0;
      WriteLn(string(P1));
      FreeMem(P1)
    end.
    ''';

  { Regression: P[I] := Chr(N) previously stored the low byte of the
    _Chr-allocated string pointer (garbage) instead of N itself. }
  SrcPCharSubscriptChr = '''
    program P;
    var
      P1: PChar;
      I:  Int;
    begin
      P1 := GetMem(5);
      for I := 0 to 3 do
        P1[I] := Chr(65 + I);
      P1[4] := Chr(0);
      WriteLn(string(P1));
      FreeMem(P1)
    end.
    ''';

  SrcPCharCastSubscript = '''
    program P;
    type
      TBox = class
        FBuf: Pointer;
      end;
    var
      B: array[0..7] of Byte;
      Q: Pointer;
      I: Int64;
      Box: TBox;
    function Buf(): Pointer;
    begin
      Result := Q
    end;
    procedure Fill(AP: Pointer; N: Int);
    var
      K: Int;
    begin
      for K := 0 to N - 1 do
        PChar(AP)[K] := Chr(97 + K);
      PChar(AP)[N] := #0
    end;
    begin
      Q := @B[0];
      I := 1;
      PChar(Q)[I] := 'x';
      PChar(Buf())[I + 1] := Chr(121);
      PChar(@B[0])[3] := #90;
      WriteLn(B[1], ' ', B[2], ' ', B[3]);
      Box := TBox.Create();
      Box.FBuf := Q;
      PChar(Box.FBuf)[0] := 'Q';
      WriteLn(Chr(B[0]));
      Fill(Q, 5);
      WriteLn(string(PChar(Q)));
      Box.Free()
    end.
    ''';

  SrcDoublePtrWriteE2E = '''
    program P;
    var
      D:  Float64;
      PD: ^Float64;
    begin
      D := 0.0;
      PD := @D;
      PD^ := 3.14;
      WriteLn(D)
    end.
    ''';

  SrcSinglePtrAdjacentE2E = '''
    program P;
    var
      A:  Float32;
      B:  Float32;
      PA: ^Float32;
    begin
      A := 0.0;
      B := 9.5;
      PA := @A;
      PA^ := 1.25;
      WriteLn(B)
    end.
    ''';

  { BUG-020: storing a 32-bit Integer RHS through an ^Int64 must sign-extend
    (extsw) the value before the 64-bit storel; without it QBE rejects the IR
    ("invalid type for first operand ... in storel"). Uses a negative value so
    a truncation/missing sign-extend would corrupt the high word. }
  SrcInt64PtrIntRhsE2E = '''
    program P;
    var
      V:   Int64;
      Ptr: ^Int64;
      I:   Int;
    begin
      V := 0;
      Ptr := @V;
      I := -42;
      Ptr^ := I;
      WriteLn(Ptr^)
    end.
    ''';

  { BUG-020 follow-up: an UNSIGNED 32-bit RHS must be zero-extended (extuw),
    not sign-extended — extsw smears the sign bit and turns Cardinal values
    >= 2^31 negative (observed: 4000000000 stored as -294967296). }
  SrcInt64PtrCardRhsE2E = '''
    program P;
    var
      V:   Int64;
      Ptr: ^Int64;
      C:   UInt32;
    begin
      V := 0;
      Ptr := @V;
      C := 4000000000;
      Ptr^ := C;
      WriteLn(Ptr^)
    end.
    ''';

  { An integer RHS through a ^Double must be converted (swtof), not stored
    raw — QBE previously rejected the 'stored <w>, ...' outright. }
  SrcDoublePtrIntRhsE2E = '''
    program P;
    var
      D:   Float64;
      Ptr: ^Float64;
      I:   Int;
    begin
      D := 0.0;
      Ptr := @D;
      I := 3;
      Ptr^ := I;
      WriteLn(D)
    end.
    ''';

  { BUG-027: an integer RHS through a ^Single must be CONVERTED to single
    (cvtsd2ss), not stored as the low 32 bits of the double bit-pattern —
    native previously wrote 0.0 for a small integer. }
  SrcSinglePtrIntRhsE2E = '''
    program P;
    var
      F:   Float32;
      Ptr: ^Float32;
      I:   Int;
    begin
      F := 0.0;
      Ptr := @F;
      I := 5;
      Ptr^ := I;
      WriteLn(F)
    end.
    ''';

  { BUG-027 mirror: a Single RHS through a ^Double must be WIDENED
    (cvtss2sd) before the movsd — native previously stored garbage. }
  SrcDoublePtrSingleRhsE2E = '''
    program P;
    var
      D:   Float64;
      Ptr: ^Float64;
      S:   Float32;
    begin
      D := 0.0;
      Ptr := @D;
      S := 2.5;
      Ptr^ := S;
      WriteLn(D)
    end.
    ''';

procedure TE2EPointersTests.TestRun_NarrowIntThroughPointer_ReadsBack;
const
  Src = '''
    program P;
    var
      A: Int8; B: Int16; C: Byte; D: UInt16;
      PA: ^Int8; PB: ^Int16; PC: PByte; PD: PUInt16;
    procedure Poke(var X: Int8; var Y: Int16);
    var
      QX: ^Int8; QY: ^Int16;
    begin
      QX := @X; QY := @Y;
      QX^ := -9; QY^ := -400;
      WriteLn('var ', X, ' ', Y)
    end;
    procedure Loc();
    var
      LA: Int8; LB: Int16; QA: ^Int8; QB: ^Int16;
    begin
      LA := 1; LB := 1;
      QA := @LA; QB := @LB;
      QA^ := -6; QB^ := -300;
      WriteLn('local ', LA, ' ', LB, ' ', LA + LB, ' ', LA < 0);
      Poke(LA, LB);
      WriteLn('after ', LA, ' ', LB)
    end;
    begin
      A := 1; B := 1; C := 255; D := 65535;
      PA := @A; PB := @B; PC := @C; PD := @D;
      PA^ := -6; PB^ := -300; PC^ := 7; PD^ := 8;
      WriteLn('global ', A, ' ', B, ' ', C, ' ', D, ' ', Int64(A) * 2);
      Loc()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'global -6 -300 7 8 -12' + LineEnding +
    'local -6 -300 -306 True' + LineEnding +
    'var -9 -400' + LineEnding +
    'after -9 -400' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_Int32ThroughPointer_ReadsBack;
const
  Src = '''
    program P;
    uses SysUtils;
    var
      A: Int32; U: UInt32; M: Int32;
      PA: ^Int32; PU: ^UInt32;
      Src32: Int32;
      W: Int64;
    procedure Poke(var X: Int32; var Y: UInt32);
    var
      QX: ^Int32; QY: ^UInt32;
      WX: Int64;
    begin
      QX := @X; QY := @Y;
      QX^ := -9; QY^ := $FFFFFFF0;
      WX := X;
      WriteLn('var ', WX, ' ', Int64(Y), ' ', X + 1)
    end;
    procedure Loc();
    var
      LA: Int32; LU: UInt32; QA: ^Int32; QU: ^UInt32;
      WL: Int64;
    begin
      LA := 1; LU := 1;
      QA := @LA; QU := @LU;
      QA^ := -6; QU^ := $80000000;
      WL := LA;
      WriteLn('local ', WL, ' ', Int64(LU), ' ', LA * 2, ' ', LA < 0);
      Poke(LA, LU);
      WL := LA;
      WriteLn('after ', WL, ' ', Int64(LU))
    end;
    begin
      A := 1; U := 1; M := 1;
      PA := @A; PU := @U;
      PA^ := -7; PU^ := $FFFFFFFF;
      W := A;
      WriteLn('global ', W, ' ', Int64(U), ' ', Int64(A) * 2, ' ', A + 1);
      Src32 := -16;
      Move(Src32, M, 4);
      WriteLn('move ', Format('%d', [M]), ' ', Int64(M));
      Loc()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'global -7 4294967295 -14 -6' + LineEnding +
    'move -16 -16' + LineEnding +
    'local -6 2147483648 -12 True' + LineEnding +
    'var -9 4294967280 -8' + LineEnding +
    'after -9 4294967280' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_SystemPointerAliases;
const
  Src = '''
    program P;
    var
      I: Int32; B: Byte; W: UInt16; L: Int64; D: Float64; F: Boolean;
      PI: PInt32; PB: PByte; PW: PUInt16; PL: PInt64; PD: PFloat64;
      PF: PBoolean; PP: PPointer; Raw: Pointer;
    begin
      PI := @I; PB := @B; PW := @W; PL := @L; PD := @D; PF := @F;
      PI^ := -7; PB^ := 200; PW^ := 60000; PL^ := 5000000000; PD^ := 2.5;
      PF^ := True;
      Raw := PI; PP := @Raw;
      WriteLn(I, ' ', B, ' ', W, ' ', L, ' ', D:0:1, ' ', F, ' ',
        PInt32(PP^)^)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '-7 200 60000 5000000000 2.5 True -7' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_Pointer_GetMem_WriteRead_FreeMem;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcGetMemWriteRead, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('42', '42' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_Pointer_TypedPointer_Deref;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcTypedPointerDeref, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('99', '99' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_Pointer_NilCheck;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcPointerNilCheck, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('nil', 'nil' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_PCharSubscript_ChrAssignment;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcPCharSubscriptChr, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('ABCD', 'ABCD' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_PCharSubscript_HashCharLiteralAssignment;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcPCharSubscriptHashChar, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('ABCD', 'ABCD' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_PCharCastSubscript_Assignment;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcPCharCastSubscript, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('bytes written through PChar casts',
    '120 121 90' + LE + 'Q' + LE + 'abcde' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_StaticArrayOfPChar_ElementPreservesAllBits;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcStaticArrayPChar, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('two PChar values round-tripped through static array',
    'HI' + LE + 'YZ' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_DoublePointerWrite_PreservesValue;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcDoublePtrWriteE2E, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('Float64 round-trips through PDouble^',
    '3.14' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_SinglePointerWrite_NoAdjacentSlotClobber;
var Output: string; RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run', CompileAndRun(SrcSinglePtrAdjacentE2E, Output, RCode));
  AssertEquals('exit code 0', 0, RCode);
  AssertEquals('PSingle^ write must not clobber adjacent Float32 B',
    '9.5' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_Int64PointerWrite_IntegerRhsWidened;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Must compile (QBE previously rejected the storel) and print the sign-extended
    value on BOTH backends. }
  AssertRunsOnAll(SrcInt64PtrIntRhsE2E, '-42' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_Int64PointerWrite_CardinalRhsZeroExtended;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { The stored value must keep its unsigned magnitude on BOTH backends. }
  AssertRunsOnAll(SrcInt64PtrCardRhsE2E, '4000000000' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_DoublePointerWrite_IntegerRhsConverted;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Must compile (QBE previously rejected the stored) and print the converted
    value on BOTH backends. }
  AssertRunsOnAll(SrcDoublePtrIntRhsE2E, '3' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_SinglePointerWrite_IntegerRhsConverted;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Native previously stored 0.0 (low 32 bits of the double); must print 5. }
  AssertRunsOnAll(SrcSinglePtrIntRhsE2E, '5' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_DoublePointerWrite_SingleRhsWidened;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  { Native previously stored a garbage double; must print 2.5. }
  AssertRunsOnAll(SrcDoublePtrSingleRhsE2E, '2.5' + LE, 0);
end;

const
  SrcPtrRecordField = '''
    program Prg;
    type TP = record X, Y: Int; end;
    var r: TP; pr: ^TP;
    begin r.X := 5; pr := @r; pr^.Y := 8; WriteLn(pr^.X + pr^.Y) end.
    ''';

  SrcPtrParam2 = '''
    program Prg;
    type PInt = ^Int;
    procedure Bump(P: PInt); begin P^ := P^ + 10 end;
    var a: Int;
    begin a := 5; Bump(@a); WriteLn(a) end.
    ''';

  SrcPtrEquality = '''
    program Prg;
    var a, b: Int; pa, pb: ^Int;
    begin a := 1; b := 2; pa := @a; pb := @a;
      if pa = pb then WriteLn('same') else WriteLn('diff');
      pb := @b;
      if pa = pb then WriteLn('same') else WriteLn('diff')
    end.
    ''';

  SrcPtrToElem2 = '''
    program Prg;
    type PInt = ^Int;
    var arr: array[0..4] of Int; p: PInt; i: Int;
    begin
      for i := 0 to 4 do arr[i] := i * 11;
      p := @arr[2];
      WriteLn(p^)
    end.
    ''';

  SrcLinkedList2 = '''
    program Prg;
    type PNode = ^TNode; TNode = record Val: Int; Next: PNode; end;
    var head, n: PNode; sum: Int;
    begin
      head := nil;
      n := GetMem(SizeOf(TNode)); n^.Val := 1; n^.Next := head; head := n;
      n := GetMem(SizeOf(TNode)); n^.Val := 2; n^.Next := head; head := n;
      sum := 0; n := head;
      while n <> nil do begin sum := sum + n^.Val; n := n^.Next end;
      WriteLn(sum)
    end.
    ''';

procedure TE2EPointersTests.TestRun_PointerToRecordField;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcPtrRecordField, '13' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_PointerParam;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcPtrParam2, '15' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_PointerEquality;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcPtrEquality, 'same' + LE + 'diff' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_PointerToArrayElement;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcPtrToElem2, '22' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_LinkedListViaGetMem;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(SrcLinkedList2, '3' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_PointerWrite_WholeRecord;
const
  Src = '''
    program prg;
    type
      TInfo = record
        A: Int;
        B: Int;
      end;
      PInfo = ^TInfo;
    var
      V, W: TInfo;
      P: PInfo;
    begin
      V.A := 1;
      V.B := 2;
      P := GetMem(SizeOf(TInfo));
      P^ := V;
      W := P^;
      WriteLn(W.A, ' ', W.B);
      FreeMem(P)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '1 2' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_PointerWrite_ManagedOwnership_LeakFree;
const
  Src =
    '''
    program PW;
    type
      TTracer = class
        destructor Destroy(); override;
      end;
      TInts = array of Int32;
      PStr = ^string;
      PObj = ^TTracer;
      PInts = ^TInts;
    destructor TTracer.Destroy();
    begin
      WriteLn('destroy');
      inherited Destroy();
    end;
    function MakeInts(): TInts;
    begin
      SetLength(Result, 3);
      Result[2] := 7;
    end;
    var
      S: PStr;
      O: PObj;
      A: PInts;
      Keep: TTracer;
      Shared: string;
    begin
      New(S);
      New(O);
      New(A);
      S^ := 'x' + IntToStr(1);
      S^ := S^;
      Shared := 'y' + IntToStr(2);
      S^ := Shared;
      O^ := TTracer.Create();
      O^ := O^;
      A^ := MakeInts();
      A^ := A^;
      WriteLn(S^, ' ', A^[2], ' ', Length(A^));
      Keep := O^;
      Dispose(O);
      WriteLn('kept');
      Keep := nil;
      Dispose(S);
      Dispose(A);
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, 'y2 7 3' + LineEnding + 'kept' + LineEnding +
    'destroy' + LineEnding + 'end' + LineEnding, 0);
  AssertLeakFreeOnAll(Src, 'end');
end;

procedure TE2EPointersTests.TestRun_PointerWrite_RecordWithString;
const
  Src = '''
    program prg;
    type
      TNamed = record
        Name: string;
        N: Int;
      end;
      PNamed = ^TNamed;
    var
      V, W: TNamed;
      P: PNamed;
    begin
      V.Name := 'hello';
      V.N := 7;
      P := GetMem(SizeOf(TNamed));
      P^.Name := '';
      P^.N := 0;
      P^ := V;
      W := P^;
      WriteLn(W.Name, ' ', W.N);
      FreeMem(P)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'hello 7' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_AddrOfClassArrayFieldElement;
const
  Src = '''
    program P;
    type TBox = class Bytes: array[0..7] of Byte; end;
    procedure Copy8(Dst, Src: Pointer; N: Int32); external name 'memcpy';
    var B: TBox; L: array[0..7] of Byte; I: Int;
    begin
      B := TBox.Create();
      for I := 0 to 7 do B.Bytes[I] := I + 10;
      { @B.Bytes[0] is the address of the first element of the static-array
        field — instance ptr + field offset.  memcpy copies all 8 bytes. }
      Copy8(@L[0], @B.Bytes[0], 8);
      WriteLn(L[0]); WriteLn(L[3]); WriteLn(L[7]);
      B.Free()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '10' + LE + '13' + LE + '17' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_Pointers_WidthsConversionsCasts;
const
  {
    Typed pointers end to end: GetMem/FreeMem, dereferenced reads and writes at
    each width, a Double and a Single written through their pointer types, an
    Integer stored through ^Int64 (sign-extended: -5 stays -5) and a Cardinal
    through ^Int64 (zero-extended: 4000000000 stays positive), an Integer
    converted when stored through ^Double, byte arithmetic on an untyped
    Pointer, the Pointer(Integer) / PtrUInt(Pointer) casts (a signed Integer
    widens to pointer size by sign extension, as in C, Delphi and FPC -- the
    QBE backend alone zero-extended), and a dynamic-array field written
    through P^. }
  Src = '''
    program Pointers;
    type
      PInt = ^Int;
      PDbl = ^Float64;
      PSgl = ^Float32;
      PI64 = ^Int64;
      PByte = ^Byte;
      PRec = ^TRec;
      TRec = record
        DA: array of Int;
      end;
    var
      P: Pointer;
      PI: PInt;
      PD: PDbl;
      PS: PSgl;
      P64: PI64;
      PB: PByte;
      N: Int;
      C: UInt32;
      D: Float64;
      S: Float32;
      V: Int64;
      R: TRec;
      Ptr: PRec;
      U: UInt64;
    begin
      P := GetMem(32);
      PI := PInt(P);
      PI^ := 1234;
      WriteLn(PI^);
      PD := PDbl(P);
      PD^ := 2.5;
      D := PD^;
      WriteLn(Round(D * 100));
      PS := PSgl(P);
      PS^ := 1.25;
      S := PS^;
      WriteLn(Round(S * 100));
      P64 := PI64(P);
      N := -5;
      P64^ := N;
      WriteLn(P64^);
      C := 4000000000;
      P64^ := C;
      WriteLn(P64^);
      PD^ := N;
      WriteLn(Round(PD^ * 10));
      PB := PByte(P);
      PB^ := 7;
      PB := PByte(P + 3);
      PB^ := 9;
      WriteLn(PByte(P)^, ' ', PByte(P + 3)^);
      FreeMem(P);
      N := 42;
      P := Pointer(N);
      U := UInt(P);
      WriteLn(U);
      N := -1;
      U := UInt(Pointer(N));
      WriteLn(U);
      Ptr := @R;
      SetLength(R.DA, 3);
      Ptr^.DA[0] := 100;
      WriteLn(R.DA[0])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '1234' + LE +
    '250' + LE +
    '125' + LE +
    '-5' + LE +
    '4000000000' + LE +
    '-50' + LE +
    '7 9' + LE +
    '42' + LE +
    '18446744073709551615' + LE +
    '100' + LE, 0);
end;

{ Move(Source, Dest, Count): a plain copy, both overlap directions (the
  memmove guarantee FPC and Delphi give), a record, a non-positive count
  as a no-op, and an Int64 count.  The Linux x86-64 run links
  freestanding, so it exercises the RTL's own memmove, not libc's. }
procedure TE2EPointersTests.TestRun_Move_CopiesAndHandlesOverlap;
const
  Src = '''
    program MoveDemo;
    type
      TPoint = record
        X, Y: Int32;
      end;
    var
      A, B: array[0..7] of Int32;
      P, Q: TPoint;
      I, Neg: Int32;
      N: Int64;
    begin
      for I := 0 to 7 do
        A[I] := I + 1;
      Move(A, B, SizeOf(A));
      WriteLn(B[0], ' ', B[7]);
      Move(A[0], A[2], 6 * SizeOf(Int32));
      for I := 0 to 7 do
        Write(A[I], ' ');
      WriteLn();
      Move(A[2], A[0], 6 * SizeOf(Int32));
      for I := 0 to 7 do
        Write(A[I], ' ');
      WriteLn();
      P.X := 3;
      P.Y := 4;
      Move(P, Q, SizeOf(TPoint));
      WriteLn(Q.X, ' ', Q.Y);
      Neg := -1;
      Move(A, B, Neg);
      Move(A, B, 0);
      WriteLn(B[0]);
      N := SizeOf(Int32);
      Move(A[7], B[0], N);
      WriteLn(B[0]);
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    '1 8' + LineEnding +
    '1 2 1 2 3 4 5 6 ' + LineEnding +
    '1 2 3 4 5 6 5 6 ' + LineEnding +
    '3 4' + LineEnding +
    '1' + LineEnding +
    '6' + LineEnding, 0);
end;

{ A METHOD named Move (TList.Move(CurIndex, NewIndex) in FPC/Delphi) keeps
  working, called qualified and unqualified from inside the class: the
  method is found before the intrinsic. }
procedure TE2EPointersTests.TestRun_Move_MethodNamedMoveStillCalled;
const
  Src = '''
    program MethodMove;
    type
      TItems = class
        procedure Move(ACur, ANew: Int);
        procedure Shuffle;
      end;
    procedure TItems.Move(ACur, ANew: Int);
    begin
      WriteLn('method Move ', ACur, ' ', ANew);
    end;
    procedure TItems.Shuffle;
    begin
      Move(1, 2);
    end;
    var
      L: TItems;
    begin
      L := TItems.Create();
      L.Move(3, 4);
      L.Shuffle();
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    'method Move 3 4' + LineEnding + 'method Move 1 2' + LineEnding, 0);
end;

{ FillByte(Dest, Count, Value): a whole array, a slice from an element, a
  record, a non-positive count as a no-op, a variable value (only its low
  byte is used) and an Int64 count. }
procedure TE2EPointersTests.TestRun_FillByte_FillsAndTruncatesValue;
const
  Src = '''
    program FillDemo;
    type
      TPair = record
        X, Y: Int;
      end;
    var
      A: array[0..7] of Byte;
      R: TPair;
      I, Neg, V: Int;
      N: Int64;
    begin
      FillByte(A, SizeOf(A), 7);
      FillByte(A[2], 3, 9);
      for I := 0 to 7 do
        Write(A[I], ' ');
      WriteLn();
      R.X := 5;
      R.Y := 6;
      FillByte(R, SizeOf(TPair), 0);
      WriteLn(R.X, ' ', R.Y);
      Neg := -1;
      FillByte(A, Neg, 1);
      FillByte(A, 0, 1);
      WriteLn(A[0]);
      V := $1FF;
      N := 2;
      FillByte(A[6], N, V);
      WriteLn(A[5], ' ', A[6], ' ', A[7]);
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    '7 7 9 9 9 7 7 7 ' + LineEnding +
    '0 0' + LineEnding +
    '7' + LineEnding +
    '7 255 255' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_AddrOfDeref_MoveFillByteAndAt;
const
  Src = '''
    program AddrOfDeref;
    type
      PU8 = ^UInt8;
    var
      A: array of UInt8;
      P, Q: Pointer;
      X: Int32;
      R: ^Int32;
      I: Int;
    begin
      SetLength(A, 8);
      for I := 0 to 3 do
        A[I] := I + 1;
      P := @A[0];
      Q := @A[4];
      R := @X;
      Move(PU8(P)^, PU8(Q)^, 4);
      for I := 0 to 7 do
        Write(A[I], ' ');
      WriteLn();
      FillByte(PU8(P)^, 2, 9);
      Move(A[0], PU8(Q)^, 2);
      for I := 0 to 7 do
        Write(A[I], ' ');
      WriteLn();
      X := 0;
      Move(PU8(P)^, R^, 4);
      Move(R^, A[4], 4);
      for I := 0 to 7 do
        Write(A[I], ' ');
      WriteLn();
      WriteLn(@R^ = Pointer(R), ' ', @PU8(Q)^ = Q);
    end.
    ''';
begin
  AssertRunsOnAll(Src,
    '1 2 3 4 1 2 3 4 ' + LineEnding +
    '9 9 3 4 9 9 3 4 ' + LineEnding +
    '9 9 3 4 9 9 3 4 ' + LineEnding +
    'True True' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_PointerWriteOfStaticArray;
const
  Src = '''
    program P;
    type
      TK = class
        Tag: string;
        destructor Destroy(); override;
      end;
      TRow = array[0..2] of Int;
      TSRow = array[0..1] of string;
      TKRow = array[0..1] of TK;
      PRow = ^TRow;
      PSRow = ^TSRow;
      PKRow = ^TKRow;
    destructor TK.Destroy();
    begin
      WriteLn('gone ', Tag);
      inherited Destroy()
    end;
    function MkK(const AT: string): TK;
    begin
      Result := TK.Create();
      Result.Tag := AT
    end;
    function MkS(const AT: string): TSRow;
    begin
      Result[0] := AT + '0';
      Result[1] := AT + '1'
    end;
    var
      R, R2: TRow;
      PR: PRow;
      S, S2: TSRow;
      PS: PSRow;
      K, KK: TKRow;
      PK: PKRow;
    begin
      R[0] := 1;
      R[1] := 2;
      R[2] := 3;
      PR := @R2;
      PR^ := R;
      WriteLn(R2[0], R2[1], R2[2]);
      PS := @S2;
      S[0] := 'a';
      S[1] := 'b';
      S[0] := S[0] + 'x';
      PS^ := S;
      S[0] := 'changed';
      WriteLn(S2[0], S2[1]);
      PS^ := MkS('m');
      WriteLn(S2[0], S2[1]);
      PS^ := PS^;
      WriteLn(S2[0]);
      K[0] := MkK('k0');
      K[1] := MkK('k1');
      PK := @KK;
      PK^ := K;
      K[0] := nil;
      K[1] := nil;
      WriteLn('dropped');
      K[0] := MkK('n');
      PK^ := K;
      WriteLn('replaced');
      K[0] := nil;
      KK[0] := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '123' + LE + 'axb' + LE + 'm0m1' + LE + 'm0' + LE + 'dropped' + LE +
    'gone k0' + LE + 'gone k1' + LE + 'replaced' + LE + 'gone n' + LE +
    'end' + LE, 0);
end;

procedure TE2EPointersTests.TestRun_ImplPrivatePointerAlias_DoesNotHideBuiltin;
const
  U1 = '''
    unit rother;
    interface
    function Peek(P: Pointer): Int;
    implementation
    type
      PByte = ^Byte;
    function Peek(P: Pointer): Int;
    begin
      Result := PByte(P)^
    end;
    end.
    ''';
  U2 = '''
    unit ru;
    interface
    function FirstByte(ABuf: Pointer): Int;
    implementation
    function FirstByte(ABuf: Pointer): Int;
    var
      P: PByte;
    begin
      P := PByte(ABuf);
      Result := P^
    end;
    end.
    ''';
  PSrc1 = '''
    program rp;
    uses rother, ru;
    var B: array[0..1] of Byte;
    begin
      B[0] := 42; B[1] := 7;
      WriteLn(Peek(@B[1]), ' ', FirstByte(@B[0]))
    end.
    ''';
  PSrc2 = '''
    program rp;
    uses ru, rother;
    var B: array[0..1] of Byte;
    begin
      B[0] := 42; B[1] := 7;
      WriteLn(Peek(@B[1]), ' ', FirstByte(@B[0]))
    end.
    ''';
var
  Output: string;
  RCode: Int;
  Ok: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  Ok := CompileAndRunWithUnits(U1, U2, PSrc1, Output, RCode);
  AssertTrue('rother first: ' + Output, Ok);
  AssertEquals('rother first', '7 42' + LE, Output);
  Ok := CompileAndRunWithUnits(U1, U2, PSrc2, Output, RCode);
  AssertTrue('ru first: ' + Output, Ok);
  AssertEquals('ru first', '7 42' + LE, Output);
end;

procedure TE2EPointersTests.TestRun_WriteThroughChainedDeref;
const
  Src =
    '''
    program ChainDeref;
    type
      PLeaf = ^TLeaf;
      TLeaf = record N: Int32; end;
      PInner = ^TInner;
      TInner = record V: Int32; Leaf: PLeaf; end;
      POuter = ^TOuter;
      TOuter = record Inner: PInner; end;
      TBox = class
        Inner: PInner;
        procedure Show();
      end;
    procedure TBox.Show();
    begin
      WriteLn('box ', Inner^.V);
    end;
    var
      O: TOuter;
      P: POuter;
      I: TInner;
      L: TLeaf;
      B: TBox;
      PB: ^TBox;
    begin
      P := @O;
      O.Inner := @I;
      I.Leaf := @L;
      P^.Inner^.V := 7;
      WriteLn(P^.Inner^.V, ' ', I.V);
      O.Inner^.V := 8;
      P^.Inner^.Leaf^.N := 9;
      WriteLn(I.V, ' ', L.N);
      B := TBox.Create();
      B.Inner := @I;
      PB := @B;
      PB^.Inner^.V := 10;
      PB^.Show();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '7 7' + LineEnding + '8 9' + LineEnding +
    'box 10' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_WriteThroughDerefFieldElement;
const
  Src =
    '''
    program DerefElem;
    type
      TItem = record Name: string; Value: Int32; end;
      PTable = ^TTable;
      TTable = record
        Items: array of TItem;
        Grid: array[0..1] of array[0..1] of Int32;
      end;
    var
      T: TTable;
      P: PTable;
      I: Int32;
    begin
      P := @T;
      SetLength(P^.Items, 3);
      for I := 0 to 2 do
      begin
        P^.Items[I].Name := 'n' + IntToStr(I);
        P^.Items[I].Value := I * 10;
      end;
      P^.Grid[1][0] := 7;
      WriteLn(T.Items[2].Name, ' ', T.Items[2].Value, ' ', T.Grid[1][0]);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, 'n2 20 7' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_RecordCastOfDerefAndElement;
const
  Src =
    '''
    program RecCast;
    uses Generics.Collections;
    type
      TRec = record S: string; N: Int32; end;
      PRec = ^TRec;
    var
      L: TList<PRec>;
      A: array[0..1] of TRec;
      P: PRec;
      V: TRec;
    function Get(): PRec;
    begin
      Result := P;
    end;
    begin
      New(P);
      P^.S := 'p' + IntToStr(1);
      P^.N := 7;
      A[1].S := 'a' + IntToStr(2);
      A[1].N := 9;
      L := TList<PRec>.Create();
      L.Add(P);
      V := TRec(P^);
      WriteLn(V.S, ' ', V.N);
      V := TRec(L[0]^);
      WriteLn(V.S, ' ', V.N);
      V := TRec(Get()^);
      WriteLn(V.S, ' ', V.N);
      V := TRec(A[1]);
      WriteLn(V.S, ' ', V.N, ' ', TRec(P^).N);
      Dispose(P);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, 'p1 7' + LineEnding + 'p1 7' + LineEnding +
    'p1 7' + LineEnding + 'a2 9 7' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_IncDecThroughPointer_EveryTarget;
const
  Src =
    '''
    program P;
    type
      TIn = record X: Int; A: array[0..9] of Int; end;
      PR = ^TR;
      PInt = ^Int;
      TR = record
        A: array[0..9] of Int;
        D: array of Int;
        B: array[0..3] of Byte;
        R: TIn;
        Q: PR;
        M: array[0..4] of array[0..3] of Int16;
        P: PInt;
        PA: array[0..2] of PInt;
        U: UInt32;
      end;
      TC = class
        Q: PR;
        PA: array[0..2] of PInt;
        P: PInt;
        procedure Run();
      end;
    var
      X: TR;
      Q: PR;
      C: TC;
      N: Int;

    procedure TC.Run();
    begin
      Inc(P);
      Inc(PA[N], 2);
      Inc(Q^.A[N])
    end;

    function G(): PR;
    begin
      Result := @X
    end;

    begin
      N := 3;
      Q := @X;
      X.Q := Q;
      SetLength(X.D, 5);
      C := TC.Create();
      C.Q := Q;
      Inc(Q^.A[N]);
      Inc(Q^.A[2], 5);
      Dec(Q^.A[N + 1], N);
      Inc(C.Q^.A[N]);
      Inc(G()^.A[N]);
      Inc(Q^.Q^.A[N]);
      Inc(Q^.D[N]);
      Dec(Q^.D[4], 2);
      X.B[2] := 255;
      Inc(Q^.B[2]);
      Inc(Q^.B[N], 7);
      Inc(Q^.R.A[N]);
      Inc(Q^.R.X);
      Inc(Q^.M[N, 1]);
      Dec(Q^.M[N][2]);
      Dec(Q^.U);
      X.P := @X.A[0];
      Inc(Q^.P);
      Inc(Q^.P, 2);
      Q^.P^ := Q^.P^ + 100;
      X.PA[1] := @X.A[9];
      Dec(Q^.PA[1], N);
      Q^.PA[1]^ := 60;
      C.P := @X.A[0];
      C.PA[N - 3] := @X.A[5];
      C.PA[2] := @X.A[5];
      N := 2;
      C.Run();
      C.P^ := 11;
      C.PA[2]^ := 77;
      for N := 0 to 9 do
        Write(X.A[N], ' ');
      WriteLn();
      WriteLn(X.D[0], ' ', X.D[3], ' ', X.D[4], ' ', Length(X.D));
      WriteLn(X.B[0], ' ', X.B[1], ' ', X.B[2], ' ', X.B[3]);
      WriteLn(X.R.X, ' ', X.R.A[3], ' ', X.M[3][1], ' ', X.M[3][2], ' ', X.U)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '0 11 6 104 -3 0 60 77 0 0 ' + LineEnding +
    '0 1 -2 5' + LineEnding +
    '0 0 0 7' + LineEnding +
    '1 1 1 -1 4294967295' + LineEnding, 0);
end;

procedure TE2EPointersTests.TestRun_PCharComparison_WholeAddress;
const
  Src = '''
    program P;
    type
      TBase = class
      end;
      TBaseClass = class of TBase;
    procedure Show(A, B: PChar);
    begin
      WriteLn(A = B, ' ', A <> B, ' ', A < B, ' ', A > B, ' ', A <= B, ' ', A >= B);
      if A = B then
        WriteLn('same');
      if A < B then
        WriteLn('below');
    end;
    var
      A, B: PChar;
      C: TBaseClass;
    begin
      A := PChar(Pointer(Int64(4294967296)));
      WriteLn(A = nil, ' ', nil <> A);
      if A = nil then
        WriteLn('nil');
      Show(A, A + 4294967296);
      Show(PChar(Pointer(Int64(12884901887))), PChar(Pointer(Int64(12884901889))));
      B := PChar(Pointer(Low(Int64)));
      Show(A, B);
      Show(B, B);
      C := TBase;
      WriteLn(C = TBase, ' ', C = nil);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'False True' + LE +
    'False True True False True False' + LE +
    'below' + LE +
    'False True True False True False' + LE +
    'below' + LE +
    'False True True False True False' + LE +
    'below' + LE +
    'True False False False True True' + LE +
    'same' + LE +
    'True False' + LE, 0);
end;

initialization
  RegisterTest(TE2EPointersTests);

end.
