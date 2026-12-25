{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit ListOps.Tests;

{ Phase 10 (anonymous methods): eager LINQ-lite operators on TList<T> +
  closure-ordered Sort/BinarySearch.  Includes the double-monomorphisation
  probe (a generic method with its OWN type param on a generic class,
  instantiated at two different R's). }

interface

uses
  blaise.testing;

type
  TListOpsTests = class(TTestCase)
  published
    procedure TestMap_ProducesNewListOfR;
    procedure TestMap_DoubleMonomorphisation_TwoRs;
    procedure TestWhere_FiltersAndPreservesOrder;
    procedure TestWhere_EmptySource_YieldsEmpty;
    procedure TestWhere_NoneMatch_YieldsEmpty;
    procedure TestReduce_SumsWithSeed;
    procedure TestForEach_VisitsAllInOrder;
    procedure TestAnyAll_EdgeCases;
    procedure TestFind_FirstMatchAndMiss;
    procedure TestSort_OrdersByComparison;
    procedure TestSort_IsStable;
    { Every length around the runs and merges, against a check of order,
      stability and completeness }
    procedure TestSort_EveryLength_OrderedStableComplete;
    procedure TestSort_Strings_KeepsEachOnce;
    { A sort whose time grows with the square of the length made 50 million
      comparisons for each 10,000 items }
    procedure TestSort_ComparesFewTimes;
    procedure TestSort_OrderedList_ComparesOncePerItem;
    procedure TestSort_RaisingComparison_KeepsEveryItem;
    { A comparison that changes the list is refused by the change, whatever
      the change and whenever it comes, and the list keeps every item }
    procedure TestSort_ComparisonChangingList_Refused;
    procedure TestBinarySearch_HitAndMiss;
    procedure TestMap_CapturingClosure;
  end;

implementation

uses
  SysUtils, Generics.Collections, Functional;

function MakeInts(A, B, C: Int): TList<Int>;
begin
  Result := TList<Int>.Create();
  Result.Add(A);
  Result.Add(B);
  Result.Add(C)
end;

procedure TListOpsTests.TestMap_ProducesNewListOfR;
var
  L: TList<Int>;
  M: TList<string>;
begin
  L := MakeInts(3, 1, 2);
  M := L.Map<string>(N -> 'n' + IntToStr(N));
  AssertEquals('count', 3, M.Count);
  AssertEquals('first', 'n3', M[0]);
  AssertEquals('second', 'n1', M[1]);
  AssertEquals('third', 'n2', M[2]);
  AssertEquals('source untouched', 3, L.Count)
end;

procedure TListOpsTests.TestMap_DoubleMonomorphisation_TwoRs;
var
  L: TList<Int>;
  S: TList<string>;
  D: TList<Int>;
begin
  { The gate probe as a pinned test: TList<T>.Map<R> monomorphised at TWO
    different R's from the same T. }
  L := MakeInts(1, 2, 3);
  S := L.Map<string>(N -> IntToStr(N * 10));
  D := L.Map<Int>(N -> N * N);
  AssertEquals('string inst', '20', S[1]);
  AssertEquals('integer inst', 9, D[2])
end;

procedure TListOpsTests.TestWhere_FiltersAndPreservesOrder;
var
  L, W: TList<Int>;
begin
  L := MakeInts(3, 1, 2);
  W := L.Where(N -> N >= 2);
  AssertEquals('count', 2, W.Count);
  AssertEquals('order kept: 3 first', 3, W[0]);
  AssertEquals('order kept: 2 second', 2, W[1])
end;

procedure TListOpsTests.TestWhere_EmptySource_YieldsEmpty;
var
  L, W: TList<Int>;
begin
  L := TList<Int>.Create();
  W := L.Where(N -> True);
  AssertEquals('empty in, empty out', 0, W.Count)
end;

procedure TListOpsTests.TestWhere_NoneMatch_YieldsEmpty;
var
  L, W: TList<Int>;
begin
  L := MakeInts(1, 2, 3);
  W := L.Where(N -> N > 100);
  AssertEquals('none match', 0, W.Count)
end;

procedure TListOpsTests.TestReduce_SumsWithSeed;
var
  L, E: TList<Int>;
begin
  L := MakeInts(1, 2, 3);
  AssertEquals('sum with seed 10', 16,
    L.Reduce<Int>(10, (Acc, N) -> Acc + N));
  E := TList<Int>.Create();
  AssertEquals('empty list yields seed', 7,
    E.Reduce<Int>(7, (Acc, N) -> Acc + N))
end;

procedure TListOpsTests.TestForEach_VisitsAllInOrder;
var
  L: TList<Int>;
  Trace: string;
begin
  L := MakeInts(3, 1, 2);
  Trace := '';
  L.ForEach(procedure(N: Int)
    begin
      Trace := Trace + IntToStr(N)
    end);
  AssertEquals('visit order', '312', Trace)
end;

procedure TListOpsTests.TestAnyAll_EdgeCases;
var
  L, E: TList<Int>;
begin
  L := MakeInts(1, 2, 3);
  E := TList<Int>.Create();
  AssertTrue('any match', L.Any(N -> N = 2));
  AssertFalse('any no-match', L.Any(N -> N > 9));
  AssertFalse('any on empty', E.Any(N -> True));
  AssertTrue('all match', L.All(N -> N > 0));
  AssertFalse('all partial', L.All(N -> N > 1));
  AssertTrue('all on empty (vacuous)', E.All(N -> False))
end;

procedure TListOpsTests.TestFind_FirstMatchAndMiss;
var
  L: TList<Int>;
  V: Int;
begin
  L := MakeInts(3, 1, 2);
  V := 0;
  AssertTrue('finds first >= 1', L.Find(N -> N >= 1, V));
  AssertEquals('first in ORDER, not smallest', 3, V);
  AssertFalse('miss', L.Find(N -> N > 100, V))
end;

procedure TListOpsTests.TestSort_OrdersByComparison;
var
  L: TList<Int>;
begin
  L := MakeInts(3, 1, 2);
  L.Sort((A, B) -> A - B);
  AssertEquals('asc 0', 1, L[0]);
  AssertEquals('asc 1', 2, L[1]);
  AssertEquals('asc 2', 3, L[2]);
  L.Sort((A, B) -> B - A);
  AssertEquals('desc 0', 3, L[0]);
  AssertEquals('desc 2', 1, L[2])
end;

procedure TListOpsTests.TestSort_IsStable;
var
  L: TList<Int>;
begin
  { Sort by the TENS digit only: 31 and 32 compare equal, so their relative
    order (32 before 31 in the source) must survive the sort. }
  L := TList<Int>.Create();
  L.Add(52);
  L.Add(32);
  L.Add(31);
  L.Add(11);
  L.Sort((A, B) -> (A div 10) - (B div 10));
  AssertEquals('s0', 11, L[0]);
  AssertEquals('stable: 32 kept before 31', 32, L[1]);
  AssertEquals('s2', 31, L[2]);
  AssertEquals('s3', 52, L[3])
end;

procedure TListOpsTests.TestSort_EveryLength_OrderedStableComplete;
var
  L: TList<Int>;
  N, I, Seed: Int;
begin
  { An item is key * 1000 + its first position, so equal keys must end with
    their positions ascending: the whole list is then strictly ascending }
  Seed := 1;
  for N := 0 to 200 do
  begin
    L := TList<Int>.Create();
    for I := 0 to N - 1 do
    begin
      Seed := (Seed * 1103 + 12345) mod 65536;
      L.Add((Seed div 16 mod 20) * 1000 + I);
    end;
    L.Sort((A, B) -> (A div 1000) - (B div 1000));
    AssertEquals('count', N, L.Count);
    for I := 1 to N - 1 do
      AssertTrue(Format('length %d, item %d', [N, I]), L[I - 1] < L[I]);
  end
end;

procedure TListOpsTests.TestSort_Strings_KeepsEachOnce;
var
  L: TList<string>;
  I: Int;
begin
  L := TList<string>.Create();
  for I := 0 to 999 do
    L.Add(IntToStr(1000 + (I * 617) mod 1000));
  L.Sort((A, B) -> CompareStr(A, B));
  for I := 0 to 999 do
    AssertEquals(IntToStr(1000 + I), L[I]);
  L.Clear();
  AssertEquals('cleared', 0, L.Count)
end;

procedure TListOpsTests.TestSort_ComparesFewTimes;
var
  L: TList<Int>;
  I, Compared: Int;
begin
  L := TList<Int>.Create();
  for I := 0 to 9999 do
    L.Add((I * 7919) mod 10000);
  Compared := 0;
  L.Sort(
    function(A, B: Int): Int32
    begin
      Compared := Compared + 1;
      Result := A - B;
    end);
  AssertTrue('compared ' + IntToStr(Compared), Compared < 200000);
  for I := 0 to 9999 do
    AssertEquals(I, L[I])
end;

procedure TListOpsTests.TestSort_OrderedList_ComparesOncePerItem;
var
  L: TList<Int>;
  I, Compared: Int;
begin
  L := TList<Int>.Create();
  for I := 0 to 9999 do
    L.Add(I);
  Compared := 0;
  L.Sort(
    function(A, B: Int): Int32
    begin
      Compared := Compared + 1;
      Result := A - B;
    end);
  AssertEquals(9999, Compared)
end;

procedure TListOpsTests.TestSort_RaisingComparison_KeepsEveryItem;
var
  L: TList<string>;
  Stop, I, Compared: Int;
  Raised: Boolean;
begin
  Stop := 1;
  while Stop < 400 do
  begin
    L := TList<string>.Create();
    for I := 0 to 99 do
      L.Add(IntToStr(100 + (I * 37) mod 100));
    Compared := 0;
    Raised := False;
    try
      L.Sort(
        function(A, B: string): Int32
        begin
          Compared := Compared + 1;
          if Compared = Stop then
            raise EConvertError.Create('stop');
          Result := CompareStr(A, B);
        end);
    except
      on E: EConvertError do
        Raised := True;
    end;
    AssertTrue('raised', Raised);
    AssertEquals('count', 100, L.Count);
    for I := 100 to 199 do
      AssertTrue(Format('%d is kept when comparison %d raises', [I, Stop]),
        L.IndexOf(IntToStr(I)) >= 0);
    Stop := Stop + 7;
  end
end;

procedure TListOpsTests.TestSort_ComparisonChangingList_Refused;
var
  L, Other, Expected: TList<string>;
  Change, Stop, I, Compared: Int;
  Raised: Boolean;

  { the same change, to a list that is not being sorted }
  procedure Apply(AList: TList<string>);
  begin
    case Change of
      0: AList.Add(IntToStr(Stop));
      1: AList[Stop mod 100] := IntToStr(Stop);
      2: AList.Delete(Stop mod 100);
      3: AList.Clear();
      4: AList.Insert(0, IntToStr(Stop));
      5: AList.AddRange(Other);
      6: AList.Sort((P, Q) -> CompareStr(P, Q));
    end
  end;

begin
  Other := TList<string>.Create();
  Other.Add('x');
  for Change := 0 to 6 do
  begin
    Stop := 1;
    while Stop < 400 do
    begin
      L := TList<string>.Create();
      for I := 0 to 99 do
        L.Add(IntToStr(100 + (I * 37) mod 100));
      Expected := TList<string>.Create();
      Compared := 0;
      Raised := False;
      try
        L.Sort(
          function(A, B: string): Int32
          begin
            Compared := Compared + 1;
            if Compared = Stop then
            begin
              for I := 0 to L.Count - 1 do
                Expected.Add(L[I]);
              Apply(Expected);
              Apply(L)
            end;
            Result := CompareStr(A, B);
          end);
      except
        on E: EInvalidOperation do
          Raised := True;
      end;
      AssertTrue(Format('change %d at comparison %d refused', [Change, Stop]),
        Raised);
      { the list holds what it held when the change was made, changed }
      L.Sort((P, Q) -> CompareStr(P, Q));
      Expected.Sort((P, Q) -> CompareStr(P, Q));
      AssertEquals(Format('count after change %d at comparison %d',
        [Change, Stop]), Expected.Count, L.Count);
      for I := 0 to L.Count - 1 do
        AssertEquals(Format('item %d after change %d at comparison %d',
          [I, Change, Stop]), Expected[I], L[I]);
      Stop := Stop + 23;
    end
  end
end;

procedure TListOpsTests.TestBinarySearch_HitAndMiss;
var
  L: TList<Int>;
  Idx: Int;
begin
  L := MakeInts(1, 2, 3);
  L.Add(5);
  Idx := -1;
  AssertTrue('hit', L.BinarySearch(3, (A, B) -> A - B, Idx));
  AssertEquals('hit index', 2, Idx);
  AssertFalse('miss', L.BinarySearch(4, (A, B) -> A - B, Idx));
  AssertEquals('insertion point', 3, Idx)
end;

procedure TListOpsTests.TestMap_CapturingClosure;
var
  L: TList<Int>;
  M: TList<Int>;
  Base: Int;
begin
  Base := 100;
  L := MakeInts(1, 2, 3);
  M := L.Map<Int>(N -> N + Base);
  AssertEquals('captured base applied', 102, M[1])
end;

initialization
  RegisterTest(TListOpsTests);

end.
