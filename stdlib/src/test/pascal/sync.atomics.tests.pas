{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Tests for Sync.Atomics.

  TAtomicsValueTests: single-threaded results for every type and operation,
  at the boundary values (Low/High, wraparound on FetchAdd/FetchSub, a
  UInt64 above High(Int64), the sign bit of the 32-bit types), each
  operation run under EVERY memory order it accepts, so every assembler
  variant executes.

  TAtomicsOrderTests: the orders each operation rejects, the CompareExchange
  success/failure pairs, and the alignment check.

  TAtomicsStressTests: multi-threaded tests that fail if atomicity or
  ordering is wrong: counters, a CAS stack under push/pop churn (ABA is
  avoided by a version counter packed with the node index), concurrent
  pushes on a TAtomicPointer list, and acquire/release message passing.
  The instruction lowering itself is asserted by the compiler's
  cp.test.e2e.syncatomics. }

unit Sync.Atomics.Tests;

interface

uses
  blaise.testing, Classes, SysUtils, Sync.Atomics;

type
  TAtomicsValueTests = class(TTestCase)
  published
    procedure TestInt32_LoadStore_Boundaries_EveryOrder;
    procedure TestInt32_FetchAddSub_WrapAround_EveryOrder;
    procedure TestInt32_Exchange_ReturnsPrevious_EveryOrder;
    procedure TestInt32_CompareExchange_SuccessAndFailure_EveryOrder;
    procedure TestInt32_FetchAndOrXor_EveryOrder;
    procedure TestUInt32_AboveHighInt32_EveryOperation;
    procedure TestInt64_LoadStore_Boundaries_EveryOrder;
    procedure TestInt64_FetchAddSub_WrapAround_EveryOrder;
    procedure TestInt64_ExchangeAndCompareExchange_EveryOrder;
    procedure TestInt64_FetchAndOrXor_UpperBits_EveryOrder;
    procedure TestUInt64_AboveHighInt64_EveryOperation;
    procedure TestPointer_LoadStoreExchange_EveryOrder;
    procedure TestPointer_FetchAddSub_AreByteOffsets;
    procedure TestPointer_FetchAndOrXor_TagBits;
    procedure TestPointer_CompareExchange_SuccessAndFailure;
    procedure TestFields_InClassAndRecord_AreIndependent;
    procedure TestFences_EveryOrder_Return;
  end;

  TAtomicsOrderTests = class(TTestCase)
  published
    procedure TestLoad_RejectsReleaseAndAcqRel;
    procedure TestStore_RejectsAcquireAndAcqRel_ValueUnchanged;
    procedure TestCompareExchange_FailureReleaseOrAcqRel_Raises;
    procedure TestCompareExchange_FailureStrongerThanSuccess_Raises;
    procedure TestCompareExchange_ValidPairs_Accepted;
    procedure TestCompareExchange_SingleOrder_EveryOrderAccepted;
    procedure TestInvalidOrder_MessageNamesOperationAndOrder;
    procedure TestMisaligned_InPackedRecord_Raises;
    procedure TestMisaligned_ThroughPointer_Raises;
  end;

  TAtomicsStressTests = class(TTestCase)
  published
    procedure TestCounters_ManyThreads_ExactTotals;
    procedure TestVersionedStack_PushPopChurn_NoLossNoDuplicate;
    procedure TestPointerList_ConcurrentPush_AllNodesPresent;
    procedure TestMessagePassing_ReleaseAcquire_NoStaleData;
  end;

{ Message-passing litmus run, shared with the negative control in the design
  note: AStoreOrder / ALoadOrder are the flag's orders.  Returns the number
  of reader passes that saw a word older than the flag, and in APasses the
  number of passes the reader made. }
function RunMessagePassing(ARounds: Int; AStoreOrder,
  ALoadOrder: TMemoryOrder; out APasses: Int64): Int;

implementation

const
  ValidLoad = [moRelaxed, moAcquire, moSeqCst];
  ValidStore = [moRelaxed, moRelease, moSeqCst];

type
  TPackedHolder = packed record
    B: Byte;
    A: TAtomicInt64;
  end;

  TTwoCounters = class
  public
    Hits: TAtomicInt32;
    Total: TAtomicInt64;
  end;

  PAtomicInt32 = ^TAtomicInt32;

function OrderName(O: TMemoryOrder): string;
begin
  case O of
    moRelaxed: Result := 'moRelaxed';
    moAcquire: Result := 'moAcquire';
    moRelease: Result := 'moRelease';
    moAcqRel: Result := 'moAcqRel';
  else
    Result := 'moSeqCst';
  end;
end;

{ TAtomicsValueTests }

procedure TAtomicsValueTests.TestInt32_LoadStore_Boundaries_EveryOrder;
var
  A: TAtomicInt32;
  S, L: TMemoryOrder;
begin
  for S := Low(TMemoryOrder) to High(TMemoryOrder) do
    if S in ValidStore then
      for L := Low(TMemoryOrder) to High(TMemoryOrder) do
        if L in ValidLoad then
        begin
          A.Store(Low(Int32), S);
          AssertEquals('low ' + OrderName(S) + '/' + OrderName(L), Low(Int32), A.Load(L));
          A.Store(High(Int32), S);
          AssertEquals('high ' + OrderName(S) + '/' + OrderName(L), High(Int32), A.Load(L));
          A.Store(-1, S);
          AssertEquals('-1 ' + OrderName(S) + '/' + OrderName(L), -1, A.Load(L));
          A.Store(0, S);
          AssertEquals('0 ' + OrderName(S) + '/' + OrderName(L), 0, A.Load(L));
        end;
end;

procedure TAtomicsValueTests.TestInt32_FetchAddSub_WrapAround_EveryOrder;
var
  A: TAtomicInt32;
  O: TMemoryOrder;
begin
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(High(Int32));
    AssertEquals('add returns old ' + OrderName(O), High(Int32), A.FetchAdd(1, O));
    AssertEquals('add wraps ' + OrderName(O), Low(Int32), A.Load());
    AssertEquals('sub returns old ' + OrderName(O), Low(Int32), A.FetchSub(1, O));
    AssertEquals('sub wraps ' + OrderName(O), High(Int32), A.Load());
    A.Store(5);
    AssertEquals('add negative ' + OrderName(O), 5, A.FetchAdd(-7, O));
    AssertEquals('add negative result ' + OrderName(O), -2, A.Load());
    AssertEquals('sub negative ' + OrderName(O), -2, A.FetchSub(-2, O));
    AssertEquals('sub negative result ' + OrderName(O), 0, A.Load());
    A.Store(0);
    AssertEquals('sub Low(Int32) ' + OrderName(O), 0, A.FetchSub(Low(Int32), O));
    AssertEquals('0 - Low(Int32) wraps to Low ' + OrderName(O), Low(Int32), A.Load());
  end;
end;

procedure TAtomicsValueTests.TestInt32_Exchange_ReturnsPrevious_EveryOrder;
var
  A: TAtomicInt32;
  O: TMemoryOrder;
begin
  A.Store(Low(Int32));
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    AssertEquals('previous ' + OrderName(O), Low(Int32), A.Exchange(High(Int32), O));
    AssertEquals('installed ' + OrderName(O), High(Int32), A.Exchange(Low(Int32), O));
    AssertEquals('back ' + OrderName(O), Low(Int32), A.Load());
  end;
end;

procedure TAtomicsValueTests.TestInt32_CompareExchange_SuccessAndFailure_EveryOrder;
var
  A: TAtomicInt32;
  E: Int32;
  O: TMemoryOrder;
begin
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(High(Int32));
    E := High(Int32);
    AssertTrue('success ' + OrderName(O), A.CompareExchange(E, Low(Int32), O));
    AssertEquals('expected untouched on success ' + OrderName(O), High(Int32), E);
    AssertEquals('stored ' + OrderName(O), Low(Int32), A.Load());
    E := 7;
    AssertFalse('failure ' + OrderName(O), A.CompareExchange(E, 99, O));
    AssertEquals('observed on failure ' + OrderName(O), Low(Int32), E);
    AssertEquals('unchanged on failure ' + OrderName(O), Low(Int32), A.Load());
    { the observed value makes the retry succeed: the CAS-loop idiom }
    AssertTrue('retry ' + OrderName(O), A.CompareExchange(E, -1, O));
    AssertEquals('retry stored ' + OrderName(O), -1, A.Load());
  end;
end;

procedure TAtomicsValueTests.TestInt32_FetchAndOrXor_EveryOrder;
var
  A: TAtomicInt32;
  O: TMemoryOrder;
begin
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(-1);
    AssertEquals('and old ' + OrderName(O), -1, A.FetchAnd(Low(Int32), O));
    AssertEquals('and keeps the sign bit ' + OrderName(O), Low(Int32), A.Load());
    AssertEquals('or old ' + OrderName(O), Low(Int32), A.FetchOr($0F0F, O));
    AssertEquals('or ' + OrderName(O), Low(Int32) or $0F0F, A.Load());
    AssertEquals('xor old ' + OrderName(O), Low(Int32) or $0F0F, A.FetchXor(-1, O));
    AssertEquals('xor ' + OrderName(O), High(Int32) and not $0F0F, A.Load());
    AssertEquals('and zero old ' + OrderName(O), High(Int32) and not $0F0F, A.FetchAnd(0, O));
    AssertEquals('and zero ' + OrderName(O), 0, A.Load());
  end;
end;

procedure TAtomicsValueTests.TestUInt32_AboveHighInt32_EveryOperation;
var
  A: TAtomicUInt32;
  E: UInt32;
  O: TMemoryOrder;
begin
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(High(UInt32));
    AssertTrue('load high ' + OrderName(O), A.Load() = High(UInt32));
    AssertTrue('add returns old ' + OrderName(O), A.FetchAdd(1, O) = High(UInt32));
    AssertTrue('add wraps to 0 ' + OrderName(O), A.Load() = 0);
    AssertTrue('sub returns 0 ' + OrderName(O), A.FetchSub(1, O) = 0);
    AssertTrue('sub wraps to High ' + OrderName(O), A.Load() = High(UInt32));
    A.Store($80000000);
    AssertTrue('above High(Int32) ' + OrderName(O), A.Load() = UInt32(2147483648));
    AssertTrue('add across ' + OrderName(O), A.FetchAdd($7FFFFFFF, O) = $80000000);
    AssertTrue('sum ' + OrderName(O), A.Load() = High(UInt32));
    AssertTrue('exchange ' + OrderName(O), A.Exchange($80000001, O) = High(UInt32));
    E := $80000001;
    AssertTrue('cas success ' + OrderName(O), A.CompareExchange(E, $FFFFFFFE, O));
    E := 3;
    AssertFalse('cas failure ' + OrderName(O), A.CompareExchange(E, 4, O));
    AssertTrue('cas observed ' + OrderName(O), E = $FFFFFFFE);
    AssertTrue('and ' + OrderName(O), A.FetchAnd($F0000000, O) = $FFFFFFFE);
    AssertTrue('and result ' + OrderName(O), A.Load() = $F0000000);
    AssertTrue('or ' + OrderName(O), A.FetchOr($0000000F, O) = $F0000000);
    AssertTrue('xor ' + OrderName(O), A.FetchXor($F000000F, O) = $F000000F);
    AssertTrue('xor result ' + OrderName(O), A.Load() = 0);
  end;
end;

procedure TAtomicsValueTests.TestInt64_LoadStore_Boundaries_EveryOrder;
var
  A: TAtomicInt64;
  S, L: TMemoryOrder;
begin
  for S := Low(TMemoryOrder) to High(TMemoryOrder) do
    if S in ValidStore then
      for L := Low(TMemoryOrder) to High(TMemoryOrder) do
        if L in ValidLoad then
        begin
          A.Store(Low(Int64), S);
          AssertEquals('low ' + OrderName(S) + '/' + OrderName(L), Low(Int64), A.Load(L));
          A.Store(High(Int64), S);
          AssertEquals('high ' + OrderName(S) + '/' + OrderName(L), High(Int64), A.Load(L));
          A.Store($123456789A, S);
          AssertEquals('wide ' + OrderName(S) + '/' + OrderName(L), $123456789A, A.Load(L));
        end;
end;

procedure TAtomicsValueTests.TestInt64_FetchAddSub_WrapAround_EveryOrder;
var
  A: TAtomicInt64;
  O: TMemoryOrder;
begin
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(High(Int64));
    AssertEquals('add returns old ' + OrderName(O), High(Int64), A.FetchAdd(1, O));
    AssertEquals('add wraps ' + OrderName(O), Low(Int64), A.Load());
    AssertEquals('sub returns old ' + OrderName(O), Low(Int64), A.FetchSub(1, O));
    AssertEquals('sub wraps ' + OrderName(O), High(Int64), A.Load());
    A.Store($FFFFFFFF);
    AssertEquals('carry into bit 32 ' + OrderName(O), $FFFFFFFF, A.FetchAdd(1, O));
    AssertEquals('carried ' + OrderName(O), $100000000, A.Load());
    AssertEquals('borrow from bit 32 ' + OrderName(O), $100000000, A.FetchSub(1, O));
    AssertEquals('borrowed ' + OrderName(O), $FFFFFFFF, A.Load());
    A.Store(0);
    AssertEquals('sub Low(Int64) ' + OrderName(O), 0, A.FetchSub(Low(Int64), O));
    AssertEquals('0 - Low(Int64) wraps to Low ' + OrderName(O), Low(Int64), A.Load());
  end;
end;

procedure TAtomicsValueTests.TestInt64_ExchangeAndCompareExchange_EveryOrder;
var
  A: TAtomicInt64;
  E: Int64;
  S, F: TMemoryOrder;
begin
  for S := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(Low(Int64));
    AssertEquals('exchange ' + OrderName(S), Low(Int64), A.Exchange(High(Int64), S));
    AssertEquals('exchanged ' + OrderName(S), High(Int64), A.Load());
    for F := Low(TMemoryOrder) to High(TMemoryOrder) do
      if (F = moRelaxed) or ((F = moAcquire) and (S in [moAcquire, moAcqRel, moSeqCst])) or
         ((F = moSeqCst) and (S = moSeqCst)) then
      begin
        A.Store($7FFFFFFF00000000);
        E := $7FFFFFFF00000000;
        AssertTrue('success ' + OrderName(S) + '/' + OrderName(F),
          A.CompareExchange(E, $00000000FFFFFFFF, S, F));
        AssertEquals('stored ' + OrderName(S) + '/' + OrderName(F), $00000000FFFFFFFF, A.Load());
        { differs only in the upper half: a 32-bit compare would succeed }
        E := $10000000FFFFFFFF;
        AssertFalse('upper half differs ' + OrderName(S) + '/' + OrderName(F),
          A.CompareExchange(E, 1, S, F));
        AssertEquals('observed ' + OrderName(S) + '/' + OrderName(F), $00000000FFFFFFFF, E);
        AssertEquals('unchanged ' + OrderName(S) + '/' + OrderName(F), $00000000FFFFFFFF, A.Load());
      end;
  end;
end;

procedure TAtomicsValueTests.TestInt64_FetchAndOrXor_UpperBits_EveryOrder;
var
  A: TAtomicInt64;
  O: TMemoryOrder;
begin
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(-1);
    AssertEquals('and old ' + OrderName(O), -1, A.FetchAnd(Int64($FFFFFFFF00000000), O));
    AssertEquals('and ' + OrderName(O), Int64($FFFFFFFF00000000), A.Load());
    AssertEquals('or old ' + OrderName(O), Int64($FFFFFFFF00000000), A.FetchOr($FF, O));
    AssertEquals('or ' + OrderName(O), Int64($FFFFFFFF000000FF), A.Load());
    AssertEquals('xor old ' + OrderName(O), Int64($FFFFFFFF000000FF), A.FetchXor(Low(Int64), O));
    AssertEquals('xor ' + OrderName(O), $7FFFFFFF000000FF, A.Load());
  end;
end;

procedure TAtomicsValueTests.TestUInt64_AboveHighInt64_EveryOperation;
var
  A: TAtomicUInt64;
  E, Big: UInt64;
  O: TMemoryOrder;
begin
  Big := UInt64(High(Int64)) + 5;
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(Big);
    AssertTrue('above High(Int64) ' + OrderName(O), A.Load() = Big);
    AssertTrue('above High(Int64) > High(Int64) ' + OrderName(O), A.Load() > UInt64(High(Int64)));
    A.Store(High(UInt64));
    AssertTrue('add returns High ' + OrderName(O), A.FetchAdd(1, O) = High(UInt64));
    AssertTrue('add wraps to 0 ' + OrderName(O), A.Load() = 0);
    AssertTrue('sub returns 0 ' + OrderName(O), A.FetchSub(1, O) = 0);
    AssertTrue('sub wraps to High ' + OrderName(O), A.Load() = High(UInt64));
    A.Store(UInt64(High(Int64)));
    AssertTrue('add across the sign bit ' + OrderName(O), A.FetchAdd(5, O) = UInt64(High(Int64)));
    AssertTrue('sum ' + OrderName(O), A.Load() = Big);
    AssertTrue('exchange ' + OrderName(O), A.Exchange(1, O) = Big);
    E := 1;
    AssertTrue('cas success ' + OrderName(O), A.CompareExchange(E, Big, O));
    E := 2;
    AssertFalse('cas failure ' + OrderName(O), A.CompareExchange(E, 3, O));
    AssertTrue('cas observed ' + OrderName(O), E = Big);
    AssertTrue('and ' + OrderName(O), A.FetchAnd($8000000000000000, O) = Big);
    AssertTrue('and result ' + OrderName(O), A.Load() = $8000000000000000);
    AssertTrue('or ' + OrderName(O), A.FetchOr(1, O) = $8000000000000000);
    AssertTrue('xor ' + OrderName(O), A.FetchXor($8000000000000001, O) = $8000000000000001);
    AssertTrue('xor result ' + OrderName(O), A.Load() = 0);
  end;
end;

procedure TAtomicsValueTests.TestPointer_LoadStoreExchange_EveryOrder;
var
  A: TAtomicPointer;
  X, Y: Int64;
  S, L: TMemoryOrder;
begin
  for S := Low(TMemoryOrder) to High(TMemoryOrder) do
    if S in ValidStore then
      for L := Low(TMemoryOrder) to High(TMemoryOrder) do
        if L in ValidLoad then
        begin
          A.Store(@X, S);
          AssertEquals('load ' + OrderName(S) + '/' + OrderName(L), Pointer(@X), A.Load(L));
          A.Store(nil, S);
          AssertEquals('nil ' + OrderName(S) + '/' + OrderName(L), nil, A.Load(L));
        end;
  for S := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(@X);
    AssertEquals('exchange ' + OrderName(S), Pointer(@X), A.Exchange(@Y, S));
    AssertEquals('exchanged ' + OrderName(S), Pointer(@Y), A.Load());
  end;
end;

procedure TAtomicsValueTests.TestPointer_FetchAddSub_AreByteOffsets;
var
  A: TAtomicPointer;
  Buf: array[0..7] of Int64;
  O: TMemoryOrder;
begin
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(@Buf[0]);
    AssertEquals('add old ' + OrderName(O), Pointer(@Buf[0]), A.FetchAdd(8, O));
    AssertEquals('8 bytes on ' + OrderName(O), Pointer(@Buf[1]), A.Load());
    AssertEquals('add 40 old ' + OrderName(O), Pointer(@Buf[1]), A.FetchAdd(40, O));
    AssertEquals('48 bytes on ' + OrderName(O), Pointer(@Buf[6]), A.Load());
    AssertEquals('sub old ' + OrderName(O), Pointer(@Buf[6]), A.FetchSub(48, O));
    AssertEquals('back ' + OrderName(O), Pointer(@Buf[0]), A.Load());
    A.Store(@Buf[2]);
    AssertEquals('add negative ' + OrderName(O), Pointer(@Buf[2]), A.FetchAdd(-8, O));
    AssertEquals('add negative moves back ' + OrderName(O), Pointer(@Buf[1]), A.Load());
    AssertEquals('sub negative ' + OrderName(O), Pointer(@Buf[1]), A.FetchSub(-8, O));
    AssertEquals('sub negative moves on ' + OrderName(O), Pointer(@Buf[2]), A.Load());
  end;
end;

procedure TAtomicsValueTests.TestPointer_FetchAndOrXor_TagBits;
var
  A: TAtomicPointer;
  X: Int64;
  P: Pointer;
  O: TMemoryOrder;
begin
  P := @X;
  AssertEquals('an Int64 is 8-byte aligned', Int64(0), Int64(P) and 7);
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(P);
    AssertEquals('or old ' + OrderName(O), P, A.FetchOr(1, O));
    AssertEquals('tagged ' + OrderName(O), Int64(P) or 1, Int64(A.Load()));
    AssertEquals('xor old ' + OrderName(O), Int64(P) or 1, Int64(A.FetchXor(3, O)));
    AssertEquals('xor ' + OrderName(O), Int64(P) or 2, Int64(A.Load()));
    AssertEquals('and old ' + OrderName(O), Int64(P) or 2, Int64(A.FetchAnd(not UInt64(7), O)));
    AssertEquals('untagged ' + OrderName(O), P, A.Load());
  end;
end;

procedure TAtomicsValueTests.TestPointer_CompareExchange_SuccessAndFailure;
var
  A: TAtomicPointer;
  X, Y: Int64;
  E: Pointer;
  O: TMemoryOrder;
begin
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(@X);
    E := @X;
    AssertTrue('success ' + OrderName(O), A.CompareExchange(E, @Y, O));
    AssertEquals('stored ' + OrderName(O), Pointer(@Y), A.Load());
    E := @X;
    AssertFalse('failure ' + OrderName(O), A.CompareExchange(E, nil, O));
    AssertEquals('observed ' + OrderName(O), Pointer(@Y), E);
    AssertEquals('unchanged ' + OrderName(O), Pointer(@Y), A.Load());
  end;
  { the approved usage: a release CAS with a relaxed failure }
  A.Store(nil);
  E := A.Load(moRelaxed);
  while not A.CompareExchange(E, @X, moRelease, moRelaxed) do ;
  AssertEquals('loop installs', Pointer(@X), A.Load(moAcquire));
end;

procedure TAtomicsValueTests.TestFields_InClassAndRecord_AreIndependent;
var
  C: TTwoCounters;
begin
  C := TTwoCounters.Create();
  C.Hits.FetchAdd(3);
  C.Total.FetchAdd($100000000);
  C.Hits.FetchSub(1, moRelease);
  AssertEquals('hits', 2, C.Hits.Load(moAcquire));
  AssertEquals('total', $100000000, C.Total.Load(moAcquire));
end;

procedure TAtomicsValueTests.TestFences_EveryOrder_Return;
var
  O: TMemoryOrder;
  N: Int;
begin
  N := 0;
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    AtomicFence(O);
    AtomicSignalFence(O);
    N := N + 1;
  end;
  AtomicFence();
  AssertEquals('every order', 5, N);
end;

{ TAtomicsOrderTests }

var
  GOrderTarget: TAtomicInt32;
  GOrderTarget64: TAtomicInt64;

procedure TAtomicsOrderTests.TestLoad_RejectsReleaseAndAcqRel;
begin
  AssertRaises('Load(moRelease)', 'EInvalidMemoryOrder',
    procedure begin GOrderTarget.Load(moRelease) end);
  AssertRaises('Load(moAcqRel)', 'EInvalidMemoryOrder',
    procedure begin GOrderTarget.Load(moAcqRel) end);
  AssertRaises('64-bit Load(moRelease)', 'EInvalidMemoryOrder',
    procedure begin GOrderTarget64.Load(moRelease) end);
end;

procedure TAtomicsOrderTests.TestStore_RejectsAcquireAndAcqRel_ValueUnchanged;
begin
  GOrderTarget.Store(11);
  AssertRaises('Store(moAcquire)', 'EInvalidMemoryOrder',
    procedure begin GOrderTarget.Store(12, moAcquire) end);
  AssertRaises('Store(moAcqRel)', 'EInvalidMemoryOrder',
    procedure begin GOrderTarget.Store(13, moAcqRel) end);
  AssertEquals('a rejected store writes nothing', 11, GOrderTarget.Load());
end;

procedure TAtomicsOrderTests.TestCompareExchange_FailureReleaseOrAcqRel_Raises;
begin
  GOrderTarget.Store(1);
  AssertRaises('failure moRelease', 'EInvalidMemoryOrder',
    procedure
    var
      E: Int32;
    begin
      E := 1;
      GOrderTarget.CompareExchange(E, 2, moSeqCst, moRelease)
    end);
  AssertRaises('failure moAcqRel', 'EInvalidMemoryOrder',
    procedure
    var
      E: Int32;
    begin
      E := 1;
      GOrderTarget.CompareExchange(E, 2, moSeqCst, moAcqRel)
    end);
  AssertEquals('a rejected CAS writes nothing', 1, GOrderTarget.Load());
end;

procedure TAtomicsOrderTests.TestCompareExchange_FailureStrongerThanSuccess_Raises;
begin
  AssertRaises('relaxed/acquire', 'EInvalidMemoryOrder',
    procedure
    var
      E: Int32;
    begin
      E := 0;
      GOrderTarget.CompareExchange(E, 2, moRelaxed, moAcquire)
    end);
  AssertRaises('release/acquire', 'EInvalidMemoryOrder',
    procedure
    var
      E: Int32;
    begin
      E := 0;
      GOrderTarget.CompareExchange(E, 2, moRelease, moAcquire)
    end);
  AssertRaises('acquire/seqcst', 'EInvalidMemoryOrder',
    procedure
    var
      E: Int64;
    begin
      E := 0;
      GOrderTarget64.CompareExchange(E, 2, moAcquire, moSeqCst)
    end);
  AssertRaises('acqrel/seqcst', 'EInvalidMemoryOrder',
    procedure
    var
      E: Int64;
    begin
      E := 0;
      GOrderTarget64.CompareExchange(E, 2, moAcqRel, moSeqCst)
    end);
end;

procedure TAtomicsOrderTests.TestCompareExchange_ValidPairs_Accepted;
var
  A: TAtomicInt32;
  E: Int32;
  S: TMemoryOrder;
  N: Int;
begin
  N := 0;
  for S := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    A.Store(0);
    E := 0;
    AssertTrue('relaxed failure with ' + OrderName(S), A.CompareExchange(E, 1, S, moRelaxed));
    N := N + 1;
  end;
  E := 1;
  AssertTrue('acquire/acquire', A.CompareExchange(E, 2, moAcquire, moAcquire));
  E := 2;
  AssertTrue('acqrel/acquire', A.CompareExchange(E, 3, moAcqRel, moAcquire));
  E := 3;
  AssertTrue('seqcst/acquire', A.CompareExchange(E, 4, moSeqCst, moAcquire));
  E := 4;
  AssertTrue('seqcst/seqcst', A.CompareExchange(E, 5, moSeqCst, moSeqCst));
  AssertEquals('final', 5, A.Load());
  AssertEquals('every success order', 5, N);
end;

procedure TAtomicsOrderTests.TestCompareExchange_SingleOrder_EveryOrderAccepted;
var
  A: TAtomicInt64;
  E: Int64;
  O: TMemoryOrder;
  N: Int64;
begin
  N := 0;
  A.Store(0);
  for O := Low(TMemoryOrder) to High(TMemoryOrder) do
  begin
    E := N;
    AssertTrue(OrderName(O), A.CompareExchange(E, N + 1, O));
    N := N + 1;
  end;
  AssertEquals('five swaps', 5, A.Load());
end;

procedure TAtomicsOrderTests.TestInvalidOrder_MessageNamesOperationAndOrder;
var
  Msg: string;
begin
  Msg := '';
  try
    GOrderTarget.Load(moAcqRel);
  except
    on E: EInvalidMemoryOrder do
      Msg := E.Message;
  end;
  AssertEquals('Load does not accept the memory order moAcqRel', Msg);
  Msg := '';
  try
    GOrderTarget.Store(0, moAcquire);
  except
    on E: EAtomicError do
      Msg := E.Message;
  end;
  AssertEquals('Store does not accept the memory order moAcquire', Msg);
end;

var
  GPacked: TPackedHolder;

procedure TAtomicsOrderTests.TestMisaligned_InPackedRecord_Raises;
begin
  AssertEquals('the packed field is misaligned', Int64(1),
    (Int64(@GPacked.A) - Int64(@GPacked)) and 7);
  AssertRaises('FetchAdd', 'EMisalignedAtomic',
    procedure begin GPacked.A.FetchAdd(1) end);
  AssertRaises('Load', 'EMisalignedAtomic',
    procedure begin GPacked.A.Load(moRelaxed) end);
  AssertRaises('Store', 'EMisalignedAtomic',
    procedure begin GPacked.A.Store(1, moRelaxed) end);
end;

var
  GBuf: array[0..3] of Int64;

procedure TAtomicsOrderTests.TestMisaligned_ThroughPointer_Raises;
var
  P: PAtomicInt32;
begin
  P := PAtomicInt32(Pointer(@GBuf[0]) + 4);
  P^.Store(9);
  AssertEquals('4-byte aligned is aligned for 32 bits', 9, P^.Load());
  AssertRaises('offset 2', 'EMisalignedAtomic',
    procedure
    var
      Q: PAtomicInt32;
    begin
      Q := PAtomicInt32(Pointer(@GBuf[0]) + 2);
      Q^.Exchange(1)
    end);
end;

{ TAtomicsStressTests }

const
  CounterThreads = 8;
  CounterIters = 100000;
  StackNodes = 64;
  StackThreads = 6;
  StackIters = 50000;
  ListThreads = 8;
  ListPerThread = 5000;
  MessageRounds = 2000000;
  MessageWords = 8;

var
  GCount32: TAtomicInt32;
  GCount64: TAtomicInt64;
  GCountU64: TAtomicUInt64;
  GGate: TAtomicInt32;

type
  TCounterThread = class(TThread)
  protected
    procedure Execute; override;
  end;

procedure TCounterThread.Execute;
var
  I: Int;
begin
  while GGate.Load(moAcquire) = 0 do ;
  for I := 1 to CounterIters do
  begin
    GCount32.FetchAdd(1, moRelaxed);
    GCount64.FetchAdd(3, moAcqRel);
    GCountU64.FetchSub(1, moRelease);
  end;
end;

procedure TAtomicsStressTests.TestCounters_ManyThreads_ExactTotals;
var
  Threads: array[0..CounterThreads - 1] of TCounterThread;
  I: Int;
begin
  GCount32.Store(0);
  GCount64.Store($100000000);
  GCountU64.Store(0);
  GGate.Store(0);
  for I := 0 to CounterThreads - 1 do
  begin
    Threads[I] := TCounterThread.Create(True);
    Threads[I].Start();
  end;
  GGate.Store(1, moRelease);
  for I := 0 to CounterThreads - 1 do
    Threads[I].WaitFor();
  AssertEquals('Int32 total', CounterThreads * CounterIters, GCount32.Load());
  AssertEquals('Int64 total', $100000000 + 3 * CounterThreads * CounterIters,
    GCount64.Load());
  AssertTrue('UInt64 total wrapped below zero',
    GCountU64.Load() = UInt64(0) - UInt64(CounterThreads * CounterIters));
end;

{ A Treiber stack of node INDICES.  The head word packs a 32-bit version
  (upper half) with the top node's index + 1 (lower half; 0 = empty).  Every
  successful CAS bumps the version, so a thread whose CAS was delayed across
  a pop and re-push of the same node fails it instead of installing a stale
  next link (the ABA problem).  Between a pop and its push a node belongs
  to one thread only: it writes its id into Owner and checks it again later,
  so a node handed to two threads at once, or a push that published the
  node before the owner's writes, is counted. }
type
  TStackNode = record
    Next: TAtomicInt32;     { index + 1 of the next node, 0 = none }
    Owner: Int64;           { plain data, owned by the popper }
  end;

var
  GNodes: array[0..StackNodes - 1] of TStackNode;
  GHead: TAtomicUInt64;
  GStackErrors: TAtomicInt32;
  GStackOps: TAtomicInt64;

function StackPop: Int;
var
  Old, New: UInt64;
  Top: Int;
begin
  Old := GHead.Load(moAcquire);
  repeat
    Top := Int(Old and $FFFFFFFF);
    if Top = 0 then
      Exit(-1);
    New := (((Old shr 32) + 1) shl 32) or
      UInt64(UInt32(GNodes[Top - 1].Next.Load(moRelaxed)));
  until GHead.CompareExchange(Old, New, moAcquire, moAcquire);
  Result := Top - 1;
end;

procedure StackPush(AIdx: Int);
var
  Old, New: UInt64;
begin
  Old := GHead.Load(moRelaxed);
  repeat
    GNodes[AIdx].Next.Store(Int32(Old and $FFFFFFFF), moRelaxed);
    New := (((Old shr 32) + 1) shl 32) or UInt64(AIdx + 1);
  until GHead.CompareExchange(Old, New, moRelease, moRelaxed);
end;

type
  TStackThread = class(TThread)
  protected
    procedure Execute; override;
  public
    Id: Int64;
  end;

procedure TStackThread.Execute;
var
  I, Idx, K: Int;
begin
  while GGate.Load(moAcquire) = 0 do ;
  for I := 1 to StackIters do
  begin
    Idx := StackPop();
    if Idx < 0 then
      continue;
    GNodes[Idx].Owner := Self.Id;
    for K := 1 to 20 do
      if GNodes[Idx].Owner <> Self.Id then
        break;
    if GNodes[Idx].Owner <> Self.Id then
      GStackErrors.FetchAdd(1);
    GNodes[Idx].Owner := 0;
    StackPush(Idx);
    GStackOps.FetchAdd(1, moRelaxed);
  end;
end;

procedure TAtomicsStressTests.TestVersionedStack_PushPopChurn_NoLossNoDuplicate;
var
  Threads: array[0..StackThreads - 1] of TStackThread;
  Seen: array[0..StackNodes - 1] of Boolean;
  I, N, Idx: Int;
begin
  GHead.Store(0);
  GStackErrors.Store(0);
  GStackOps.Store(0);
  GGate.Store(0);
  for I := 0 to StackNodes - 1 do
  begin
    GNodes[I].Owner := 0;
    StackPush(I);
  end;
  for I := 0 to StackThreads - 1 do
  begin
    Threads[I] := TStackThread.Create(True);
    Threads[I].Id := I + 1;
    Threads[I].Start();
  end;
  GGate.Store(1, moRelease);
  for I := 0 to StackThreads - 1 do
    Threads[I].WaitFor();
  AssertEquals('no node owned by two threads', 0, GStackErrors.Load());
  AssertTrue('the threads made progress', GStackOps.Load() > 0);
  { every node is back on the stack exactly once }
  for I := 0 to StackNodes - 1 do
    Seen[I] := False;
  N := 0;
  Idx := StackPop();
  while Idx >= 0 do
  begin
    AssertFalse('node popped twice: ' + IntToStr(Idx), Seen[Idx]);
    Seen[Idx] := True;
    N := N + 1;
    Idx := StackPop();
  end;
  AssertEquals('every node present', StackNodes, N);
end;

{ Concurrent pushes onto a TAtomicPointer list, in the release-CAS idiom
  the unit header shows.  Push-only, so there is no ABA. }
type
  PListNode = ^TListNode;
  TListNode = record
    Next: Pointer;
    Value: Int64;
  end;

var
  GListHead: TAtomicPointer;

type
  TListThread = class(TThread)
  protected
    procedure Execute; override;
  public
    Base: Int64;
  end;

procedure TListThread.Execute;
var
  I: Int;
  N: PListNode;
  Old: Pointer;
begin
  while GGate.Load(moAcquire) = 0 do ;
  for I := 0 to ListPerThread - 1 do
  begin
    N := GetMem(SizeOf(TListNode));
    N^.Value := Self.Base + I;
    Old := GListHead.Load(moRelaxed);
    repeat
      N^.Next := Old;
    until GListHead.CompareExchange(Old, N, moRelease, moRelaxed);
  end;
end;

procedure TAtomicsStressTests.TestPointerList_ConcurrentPush_AllNodesPresent;
var
  Threads: array[0..ListThreads - 1] of TListThread;
  Seen: array of Boolean;
  I, Count: Int;
  N, Nx: PListNode;
begin
  GListHead.Store(nil);
  GGate.Store(0);
  for I := 0 to ListThreads - 1 do
  begin
    Threads[I] := TListThread.Create(True);
    Threads[I].Base := I * ListPerThread;
    Threads[I].Start();
  end;
  GGate.Store(1, moRelease);
  for I := 0 to ListThreads - 1 do
    Threads[I].WaitFor();
  SetLength(Seen, ListThreads * ListPerThread);
  Count := 0;
  N := PListNode(GListHead.Load(moAcquire));
  while N <> nil do
  begin
    AssertTrue('value in range', (N^.Value >= 0) and (N^.Value < ListThreads * ListPerThread));
    AssertFalse('value twice', Seen[N^.Value]);
    Seen[N^.Value] := True;
    Count := Count + 1;
    Nx := PListNode(N^.Next);
    FreeMem(N);
    N := Nx;
  end;
  AssertEquals('every push landed', ListThreads * ListPerThread, Count);
end;

{ Message passing (the MP litmus test): the writer stores round R into
  MessageWords plain words, then publishes R in GFlag; the reader loads
  GFlag, then the words.  The words only grow, so a word below the flag
  value the reader saw is stale.  With a release store and an acquire load
  that cannot happen (C11 5.1.2.4: the words' stores happen before the
  reader's loads); with relaxed orders arm64 may reorder either side.  Each
  word and the flag sit on their own 128-byte line (the arm64 Apple cache
  line), so they travel between cores independently. }
type
  TPaddedWord = record
    V: Int64;
    Pad: array[0..14] of Int64;
  end;

  TPaddedFlag = record
    Pad0: array[0..15] of Int64;
    F: TAtomicInt64;
    Pad1: array[0..14] of Int64;
  end;

var
  GMsg: array[0..MessageWords - 1] of TPaddedWord;
  GFlag: TPaddedFlag;
  GStale: TAtomicInt32;
  GPasses: Int64;
  GMsgRounds: Int;
  GMsgStoreOrder: TMemoryOrder;
  GMsgLoadOrder: TMemoryOrder;

type
  TReaderThread = class(TThread)
  protected
    procedure Execute; override;
  end;

procedure TReaderThread.Execute;
var
  F: Int64;
  W: Int;
begin
  F := 0;
  GPasses := 0;
  while F < GMsgRounds do
  begin
    F := GFlag.F.Load(GMsgLoadOrder);
    GPasses := GPasses + 1;
    for W := 0 to MessageWords - 1 do
      if GMsg[W].V < F then
      begin
        GStale.FetchAdd(1, moRelaxed);
        break;
      end;
  end;
end;

function RunMessagePassing(ARounds: Int; AStoreOrder,
  ALoadOrder: TMemoryOrder; out APasses: Int64): Int;
var
  Reader: TReaderThread;
  R, W: Int;
begin
  GMsgRounds := ARounds;
  GMsgStoreOrder := AStoreOrder;
  GMsgLoadOrder := ALoadOrder;
  for W := 0 to MessageWords - 1 do
    GMsg[W].V := 0;
  GFlag.F.Store(0);
  GStale.Store(0);
  Reader := TReaderThread.Create(False);
  for R := 1 to ARounds do
  begin
    for W := 0 to MessageWords - 1 do
      GMsg[W].V := R;
    GFlag.F.Store(R, GMsgStoreOrder);
  end;
  Reader.WaitFor();
  APasses := GPasses;
  Result := GStale.Load();
end;

procedure TAtomicsStressTests.TestMessagePassing_ReleaseAcquire_NoStaleData;
var
  Passes: Int64;
begin
  AssertEquals('release/acquire', 0,
    RunMessagePassing(MessageRounds, moRelease, moAcquire, Passes));
  AssertTrue('the reader overlapped the writer', Passes > 1);
  AssertEquals('seq_cst/seq_cst', 0,
    RunMessagePassing(MessageRounds div 4, moSeqCst, moSeqCst, Passes));
end;

initialization
  RegisterTest(TAtomicsValueTests);
  RegisterTest(TAtomicsOrderTests);
  RegisterTest(TAtomicsStressTests);
end.
