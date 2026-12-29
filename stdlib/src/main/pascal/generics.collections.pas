{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Generics.Collections;

// Blaise RTL — generic collections (mirrors Delphi's System.Generics.Collections
// and FPC's Generics.Collections for source-level compatibility).
//
// NOTE: This file is compiled by the Blaise compiler, not FPC.

interface

uses
  SysUtils,   { EListError — raised for empty-container and missing-key access }
  Functional;

type
  { Generic forward enumerator for TList<T>.  Holds a pointer to the list's
    backing buffer and the count at the time GetEnumerator was called.
    MoveNext advances the cursor; Current returns the element at the cursor. }
  TListEnumerator<T> = class
    FData:  ^T;
    FIndex: Int;
    FCount: Int;
    constructor Create(AData: ^T; ACount: Int);
    function MoveNext: Boolean;
    function GetCurrent: T;
    property Current: T read GetCurrent;
  end;

  TList<T> = class
    FData:     ^T;
    FCount:    Int;
    FCapacity: Int;
    { Changed by every change to the list: Sort holds raw copies of items
      across calls of its comparison and refuses to go on after one }
    FVersion:  Int;
    procedure Grow;
    { Empty the collection, which releases what it holds, and free its
      storage when AFree is set: also when a destructor raises, whose
      exception leaves once all is done. }
    procedure ReleaseAll(AFree: Boolean);
    procedure FreeStorage;
    function  SortCompare(C: TComparison<T>; A, B, AVersion: Int): Int32;
    { Build a list from a literal, so a fixed sequence reads as one
      expression instead of a Create plus a run of Add calls:

        L := TList<string>.From(['alpha', 'beta', 'gamma']);

      Named From rather than Of because `of` is a reserved word.  Order is
      preserved and duplicates are kept — a list, unlike TSet.From, holds
      every occurrence.  The result is an ordinary mutable list. }
    static function From(const AItems: array of T): TList<T>;
    procedure Add(Value: T);
    function  Get(AIndex: Int): T;
    procedure SetItem(AIndex: Int; Value: T);
    function  IndexOf(const Value: T): Int;
    { Insert Value before AIndex (0..Count; Count appends). }
    procedure Insert(AIndex: Int; Value: T);
    { Append every item of AItems, in order. }
    procedure AddRange(AItems: TList<T>);
    procedure Delete(AIndex: Int);
    procedure Clear;
    destructor Destroy; override;
    function  GetEnumerator: TListEnumerator<T>;
    { Eager LINQ-lite operators (docs/anonymous-methods-design.adoc,
      Phase 10).  Map/Where allocate and return NEW lists the caller owns;
      the source list is never modified except by Sort. }
    function  Map<R>(F: TFunc<T, R>): TList<R>;
    function  Where(P: TPredicate<T>): TList<T>;
    function  Reduce<R>(AInit: R; F: TFunc2<R, T, R>): R;
    procedure ForEach(A: TAction<T>);
    function  Any(P: TPredicate<T>): Boolean;
    function  All(P: TPredicate<T>): Boolean;
    function  Find(P: TPredicate<T>; out AValue: T): Boolean;
    { STABLE merge sort ordered by the three-way comparison closure, with a
      buffer as large as the list's items.  A change to the list from the
      comparison raises EInvalidOperation; then, and when the comparison
      raises, the list keeps every item, in some order.
      BinarySearch requires the list already sorted by the same
      comparison. }
    procedure Sort(C: TComparison<T>);
    function  BinarySearch(AItem: T; C: TComparison<T>;
                           out AIndex: Int): Boolean;
    { True when the container holds nothing.  Clearer at a call site than
      `Count = 0`, and the guard the raising accessors expect you to use. }
    function  IsEmpty: Boolean;
    property Count: Int read FCount;
    { Default array property — enables List[i] for read and write. }
    property Items[AIndex: Int]: T read Get write SetItem; default;
  end;

  { Generic LIFO stack backed by a dynamic array.  Push/Pop/Peek operate on
    the top of the stack; Count reflects the number of items currently held. }
  TStack<T> = class
    FData:     ^T;
    FCount:    Int;
    FCapacity: Int;
    procedure Grow;
    { Empty the collection, which releases what it holds, and free its
      storage when AFree is set: also when a destructor raises, whose
      exception leaves once all is done. }
    procedure ReleaseAll(AFree: Boolean);
    procedure FreeStorage;
    procedure Push(Value: T);
    function  Pop: T;
    function  Peek: T;
    procedure Clear;
    destructor Destroy; override;
    { True when the container holds nothing.  Clearer at a call site than
      `Count = 0`, and the guard the raising accessors expect you to use. }
    function  IsEmpty: Boolean;
    property Count: Int read FCount;
  end;

  { Generic FIFO queue backed by a dynamic circular-buffer array.
    Enqueue appends to the tail; Dequeue removes from the head.
    The buffer doubles when full, preserving insertion order. }
  TQueue<T> = class
    FData:     ^T;
    FCount:    Int;
    FCapacity: Int;
    FHead:     Int;
    FTail:     Int;
    procedure Grow;
    { Empty the collection, which releases what it holds, and free its
      storage when AFree is set: also when a destructor raises, whose
      exception leaves once all is done. }
    procedure ReleaseAll(AFree: Boolean);
    procedure FreeStorage;
    procedure Enqueue(Value: T);
    function  Dequeue: T;
    function  Peek: T;
    procedure Clear;
    destructor Destroy; override;
    { True when the container holds nothing.  Clearer at a call site than
      `Count = 0`, and the guard the raising accessors expect you to use. }
    function  IsEmpty: Boolean;
    property Count: Int read FCount;
  end;

  { Generic unordered set backed by a dynamic array.  Membership tests use a
    hash index once the set is large enough (see GCHashOf); small sets
    keep the linear scan.  Include adds an element only if not already
    present; Exclude removes it. }
  TSet<T> = class
    FData:      ^T;
    FCount:     Int;
    FCapacity:  Int;
    FHashSlots: ^Int;
    FHashCap:   Int;
    procedure Grow;
    procedure HashInvalidate;
    { Empty the collection, which releases what it holds, and free its
      storage when AFree is set: also when a destructor raises, whose
      exception leaves once all is done. }
    procedure ReleaseAll(AFree: Boolean);
    procedure FreeStorage;
    procedure HashInsertIdx(AIdx: Int);
    procedure HashRebuild;
    function  IndexOf(const Value: T): Int;
    procedure Include(Value: T);
    procedure Exclude(Value: T);
    function  Contains(const Value: T): Boolean;
    procedure Clear;
    destructor Destroy; override;
    { Build a set from a literal list, so a fixed membership test reads as
      one expression instead of a Create plus a run of Include calls:

        if TSet<string>.From(['LINUX', 'FREEBSD']).Contains(U) then ...

      Named From rather than Of because `of` is a reserved word.  Unlike
      Java's Set.of() the result is an ordinary mutable set, not a frozen
      view; it is ARC-managed like any other object, so a temporary in an
      expression is released at scope exit.

      Repeats in the literal are folded, per set semantics.  Building the
      set costs one pass over the literal, so hoist it into a constant-like
      variable if the same membership test runs in a loop. }
    static function From(const AItems: array of T): TSet<T>;
    { True when the container holds nothing.  Clearer at a call site than
      `Count = 0`, and the guard the raising accessors expect you to use. }
    function  IsEmpty: Boolean;
    property Count: Int read FCount;
  end;

  { Generic map interface: common contract for dictionary-like types. }
  IMap<K, V> = interface
    procedure Add(Key: K; Value: V);
    { Lookups borrow the key (const): they never store it, so a borrowed key
      needs no by-value copy/release.  This also removes the arm64
      pass-borrowed-string-by-value over-release hazard on the hot FindKey
      path (FFrame.TryGetValue over-release, macOS arm64 2026-07-24).

      On a HIT, Value receives the stored value and the result is True.  On a
      MISS, Value is set to its zero value and the result is False — it is not
      left holding whatever the caller put there, which would let a stale value
      from an earlier hit pass for a successful lookup. }
    function  TryGetValue(const Key: K; var Value: V): Boolean;
    function  ContainsKey(const Key: K): Boolean;
    procedure Remove(const Key: K);
    function  GetCount: Int;
  end;

  { Generic dictionary backed by two parallel arrays (insertion-ordered
    storage).  Key lookup uses an open-addressing hash index once the
    dictionary is large enough; small dictionaries keep the linear scan.
    Key equality uses the '=' operator on the monomorphized type (content
    equality for string keys); hashing dispatches through the GCHashOf
    overloads, so a key type needs a matching GCHashOf to instantiate.
    The writers maintain the index, so a lookup never writes: any number
    of threads may read one concurrently while none writes to it (as
    TOrderedDictionary and TSet). }
  TDictionary<K, V> = class(IMap<K, V>)
    FKeys:      ^K;
    FValues:    ^V;
    { Live entries. }
    FCount:     Int;
    { Slots in use, removed ones included: a removed entry stays as a
      tombstone (FDead[I] = 1) until the arrays are compacted, so the index
      never renumbers and a Remove is O(1) amortised. }
    FUsed:      Int;
    FDead:      ^Byte;
    FCapacity:  Int;
    FHashSlots: ^Int;
    FHashCap:   Int;
    procedure Grow;
    procedure Compact;
    function  IsDead(AIdx: Int): Boolean;
    procedure HashInvalidate;
    procedure HashInsertIdx(AIdx: Int);
    procedure HashRemoveIdx(AIdx: Int);
    procedure HashRebuild;
    function  FindKey(const Key: K): Int;
    { Empty the collection, which releases what it holds, and free its
      storage when AFree is set: also when a destructor raises, whose
      exception leaves once all is done. }
    procedure ReleaseAll(AFree: Boolean);
    procedure FreeStorage;
    { Build a map from two PARALLEL literals -- keys and values positionally
      paired:

        D := TDictionary<string, Integer>.From(['one', 'two'], [1, 2]);

      Two arrays rather than one list of pairs because Blaise has no tuple
      literal; this keeps both sides fully typed (K and V checked
      independently) with no boxing.

      A repeated key is an overwrite, so the LAST value wins -- SetItem
      semantics, not two entries under one key.  If the arrays differ in
      length, pairing stops at the shorter one rather than raising: a ragged
      literal is a plausible thing to write deliberately, unlike indexing off
      the end of a container, so it is treated as "pair what lines up".
      Named From rather than Of because `of` is a reserved word. }
    static function From(const AKeys: array of K;
                         const AValues: array of V): TDictionary<K, V>;
    procedure Add(Key: K; Value: V);
    function  GetItem(const Key: K): V;
    procedure SetItem(Key: K; Value: V);
    function  TryGetValue(const Key: K; var Value: V): Boolean;
    function  ContainsKey(const Key: K): Boolean;
    procedure Remove(const Key: K);
    { Drop all entries; keeps the allocated capacity for reuse. }
    procedure Clear;
    function  GetCount: Int;
    { The keys, and the values in the same order, as new lists in insertion
      order (Remove keeps the order of the rest).  The caller owns them. }
    function  Keys: TList<K>;
    function  Values: TList<V>;
    destructor Destroy; override;
    { True when the container holds nothing.  Clearer at a call site than
      `Count = 0`, and the guard the raising accessors expect you to use. }
    function  IsEmpty: Boolean;
    property Count: Int read FCount;
    property Items[Key: K]: V read GetItem write SetItem; default;
  end;

  { Generic insertion-ordered map.  Entries are stored in the order they were
    first added; iteration and indexed access preserve that order.  Like
    TDictionary it uses linear-scan equality, so it is suitable for small maps
    where insertion order matters (e.g. preserving configuration file order,
    deterministic output). }
  TOrderedDictionary<K, V> = class(IMap<K, V>)
    FKeys:      ^K;
    FValues:    ^V;
    FCount:     Int;
    FCapacity:  Int;
    FHashSlots: ^Int;
    FHashCap:   Int;
    procedure Grow;
    procedure HashInvalidate;
    procedure HashInsertIdx(AIdx: Int);
    procedure HashRebuild;
    function  FindKey(const Key: K): Int;
    { Empty the collection, which releases what it holds, and free its
      storage when AFree is set: also when a destructor raises, whose
      exception leaves once all is done. }
    procedure ReleaseAll(AFree: Boolean);
    procedure FreeStorage;
    { Build a map from two PARALLEL literals -- keys and values positionally
      paired:

        D := TOrderedDictionary<string, Integer>.From(['one', 'two'], [1, 2]);

      Two arrays rather than one list of pairs because Blaise has no tuple
      literal; this keeps both sides fully typed (K and V checked
      independently) with no boxing.

      A repeated key is an overwrite, so the LAST value wins -- SetItem
      semantics, not two entries under one key.  If the arrays differ in
      length, pairing stops at the shorter one rather than raising: a ragged
      literal is a plausible thing to write deliberately, unlike indexing off
      the end of a container, so it is treated as "pair what lines up".
      Insertion order is preserved (that is this type's whole point), so
      the resulting iteration order is the literal's order.
      Named From rather than Of because `of` is a reserved word. }
    static function From(const AKeys: array of K;
                         const AValues: array of V): TOrderedDictionary<K, V>;
    procedure Add(Key: K; Value: V);
    function  GetItem(const Key: K): V;
    procedure SetItem(Key: K; Value: V);
    function  TryGetValue(const Key: K; var Value: V): Boolean;
    function  ContainsKey(const Key: K): Boolean;
    procedure Remove(const Key: K);
    function  GetKey(AIndex: Int): K;
    function  GetValue(AIndex: Int): V;
    function  GetCount: Int;
    destructor Destroy; override;
    { True when the container holds nothing.  Clearer at a call site than
      `Count = 0`, and the guard the raising accessors expect you to use. }
    function  IsEmpty: Boolean;
    property Count: Int read FCount;
    property Items[Key: K]: V read GetItem write SetItem; default;
    property Keys[Index: Int]: K read GetKey;
    property Values[Index: Int]: V read GetValue;
  end;

{ Key hashing for the generic containers.  Monomorphisation resolves
  GCHashOf(Key) against these overloads per instantiation, so each key type
  gets a content-appropriate hash: strings hash their bytes (matching the
  content semantics of '=' on strings), integers and pointers mix their
  value.  Instantiating a keyed container with a type that has no matching
  overload is a compile-time error — add an overload here for new key types. }
{ `const`: a hash only READS its key.  By value, the callee retains on entry
  and releases at exit — on a refcount-0 transient key (a fresh concat handed
  straight to a lookup) that pair is AddRef(0->1)/Release(1->0) = FREE, and
  the caller's still-owned string dies under it.  The value-typed overloads
  carry no ARC and need no `const`. }
function GCHashOf(const AValue: string): Int32; overload;
function GCHashOf(AValue: Int32): Int32; overload;
function GCHashOf(AValue: Int64): Int32; overload;
function GCHashOf(AValue: Pointer): Int32; overload;
function GCHashOf(AValue: Boolean): Int32; overload;
function GCHashOf(AValue: Float64): Int32; overload;

const
  { Below this size a linear scan beats building a hash table.  Interface
    visibility because generic bodies are analysed at their instantiation
    site. }
  GCHashThreshold = 16;

implementation

{ ------------------------------------------------------------------ }
{ GCHashOf — key hashing overloads                                     }
{ ------------------------------------------------------------------ }

function GCHashOf(const AValue: string): Int32; overload;
var
  I: Int;
begin
  { FNV-1a over the bytes; case-sensitive to match '=' on strings. }
  Result := -2128831035;   { FNV offset basis 2166136261 as signed 32-bit }
  for I := 0 to Length(AValue) - 1 do
    Result := (Result xor Ord(AValue[I])) * 16777619;
end;

function GCHashOf(AValue: Int32): Int32; overload;
begin
  { Knuth multiplicative mix (2654435761 as signed 32-bit). }
  Result := AValue * -1640531527;
end;

function GCHashOf(AValue: Int64): Int32; overload;
begin
  Result := Int32(AValue xor (AValue shr 32)) * -1640531527;
end;

function GCHashOf(AValue: Pointer): Int32; overload;
begin
  Result := GCHashOf(Int64(AValue));
end;

function GCHashOf(AValue: Boolean): Int32; overload;
begin
  if AValue then
    Result := 1
  else
    Result := 0;
end;

type
  PGCDoubleBits = ^Int64;

function GCHashOf(AValue: Float64): Int32; overload;
begin
  { The containers compare keys with '=', under which +0.0 and -0.0 are
    equal although their bits differ, so both hash as zero.  Any other value
    hashes its IEEE-754 bit pattern.  (A NaN key is never equal to itself,
    as with '=' anywhere, so it can be added but not found.)  A Single key
    widens to Double exactly, so it shares this overload. }
  if AValue = 0.0 then
    Exit(0);
  Result := GCHashOf(PGCDoubleBits(@AValue)^);
end;

{ ------------------------------------------------------------------ }
{ TList<T>                                                             }
{ ------------------------------------------------------------------ }

procedure TList<T>.Grow;
var
  NewCap: Int;
  OldCap: Int;
begin
  OldCap := Self.FCapacity;
  if OldCap = 0 then
    NewCap := 4
  else
    NewCap := OldCap * 2;
  Self.FData     := ReallocMem(Self.FData, NewCap * SizeOf(T));
  ZeroMem(Pointer(Self.FData) + OldCap * SizeOf(T), (NewCap - OldCap) * SizeOf(T));
  Self.FCapacity := NewCap
end;

function TList<T>.Map<R>(F: TFunc<T, R>): TList<R>;
var
  I: Int;
begin
  Result := TList<R>.Create();
  for I := 0 to FCount - 1 do
    Result.Add(F(Get(I)));
end;

function TList<T>.Where(P: TPredicate<T>): TList<T>;
var
  I: Int;
begin
  Result := TList<T>.Create();
  for I := 0 to FCount - 1 do
    if P(Get(I)) then
      Result.Add(Get(I));
end;

function TList<T>.Reduce<R>(AInit: R; F: TFunc2<R, T, R>): R;
var
  I: Int;
begin
  Result := AInit;
  for I := 0 to FCount - 1 do
    Result := F(Result, Get(I));
end;

procedure TList<T>.ForEach(A: TAction<T>);
var
  I: Int;
begin
  for I := 0 to FCount - 1 do
    A(Get(I));
end;

function TList<T>.Any(P: TPredicate<T>): Boolean;
var
  I: Int;
begin
  Result := False;
  for I := 0 to FCount - 1 do
    if P(Get(I)) then
      Exit(True);
end;

function TList<T>.All(P: TPredicate<T>): Boolean;
var
  I: Int;
begin
  Result := True;
  for I := 0 to FCount - 1 do
    if not P(Get(I)) then
      Exit(False);
end;

function TList<T>.Find(P: TPredicate<T>; out AValue: T): Boolean;
var
  I: Int;
begin
  Result := False;
  for I := 0 to FCount - 1 do
    if P(Get(I)) then
    begin
      AValue := Get(I);
      Exit(True);
    end;
end;

function TList<T>.SortCompare(C: TComparison<T>; A, B, AVersion: Int): Int32;
begin
  Result := C(Self.Get(A), Self.Get(B));
  if Self.FVersion <> AVersion then
    raise EInvalidOperation.Create('TList changed while it is sorted')
end;

procedure TList<T>.Sort(C: TComparison<T>);
const
  RUN = 8;
var
  N, Size, Width, Lo, Mid, Hi, I, J, K, Version: Int;
  Temp, Data: ^Byte;
begin
  { a sort changes the list: one that runs inside another's comparison
    stops the other }
  Self.FVersion := Self.FVersion + 1;
  Version := Self.FVersion;
  N := Self.FCount;
  if N < 2 then
    Exit;
  Size := SizeOf(T);
  { Items move as raw bytes, so no reference count changes.  The list holds
    each item exactly once whenever C is called, also when C raises.  A
    merge holds raw copies in Temp across calls of C, so after each call the
    list must be as it was (SortCompare), or nothing more is moved. }
  Temp := GetMem(N * Size);
  try
    Data := Pointer(Self.FData);
    { Runs of RUN items by insertion }
    for I := 1 to N - 1 do
    begin
      Lo := I - I mod RUN;
      J := I;
      while (J > Lo) and (Self.SortCompare(C, J - 1, I, Version) > 0) do
        J := J - 1;
      if J < I then
      begin
        Move((Data + I * Size)^, Temp^, Size);
        Move((Data + J * Size)^, (Temp + Size)^, (I - J) * Size);
        Move(Temp^, (Data + J * Size)^, (I - J + 1) * Size);
      end;
    end;
    { Merges of neighbouring runs; of equal items the left one goes first }
    Width := RUN;
    while Width < N do
    begin
      Lo := 0;
      while N - Lo > Width do
      begin
        Mid := Lo + Width;
        if N - Mid > Width then
          Hi := Mid + Width
        else
          Hi := N;
        if Self.SortCompare(C, Mid - 1, Mid, Version) > 0 then
        begin
          I := Lo;
          J := Mid;
          K := 0;
          while (I < Mid) and (J < Hi) do
          begin
            if Self.SortCompare(C, I, J, Version) <= 0 then
            begin
              Move((Data + I * Size)^, (Temp + K * Size)^, Size);
              I := I + 1;
            end
            else
            begin
              Move((Data + J * Size)^, (Temp + K * Size)^, Size);
              J := J + 1;
            end;
            K := K + 1;
          end;
          { What is left of the right run is in its place already }
          if I < Mid then
          begin
            Move((Data + I * Size)^, (Temp + K * Size)^, (Mid - I) * Size);
            K := K + Mid - I;
          end;
          Move(Temp^, (Data + Lo * Size)^, K * Size);
        end;
        Lo := Hi;
      end;
      if Width > N div 2 then
        Width := N
      else
        Width := Width * 2;
    end;
  finally
    FreeMem(Temp);
  end;
end;

function TList<T>.BinarySearch(AItem: T; C: TComparison<T>;
                               out AIndex: Int): Boolean;
var
  Lo, Hi, Mid: Int;
  Cmp: Int;
begin
  Result := False;
  Lo := 0;
  Hi := FCount - 1;
  while Lo <= Hi do
  begin
    Mid := (Lo + Hi) div 2;
    Cmp := C(Get(Mid), AItem);
    if Cmp = 0 then
    begin
      AIndex := Mid;
      Exit(True);
    end;
    if Cmp < 0 then
      Lo := Mid + 1
    else
      Hi := Mid - 1;
  end;
  AIndex := Lo;   { insertion point }
end;

static function TList<T>.From(const AItems: array of T): TList<T>;
var
  I: Int;
begin
  Result := TList<T>.Create();
  for I := Low(AItems) to High(AItems) do
    Result.Add(AItems[I])
end;

procedure TList<T>.Add(Value: T);
var
  Dest: ^T;
begin
  Self.FVersion := Self.FVersion + 1;
  if Self.FCount = Self.FCapacity then
    Self.Grow();
  Dest        := Pointer(Self.FData) + Self.FCount * SizeOf(T);
  Dest^       := Value;
  Self.FCount := Self.FCount + 1
end;

function TList<T>.Get(AIndex: Int): T;
var
  Src: ^T;
begin
  { Same family as TStack.Pop on empty: without this, an out-of-range index
    read wild memory (and on an EMPTY list FData is nil, so L[0] segfaulted). }
  if (AIndex < 0) or (AIndex >= Self.FCount) then
    raise EListError.Create('TList index out of range: ' + IntToStr(AIndex));
  Src    := Pointer(Self.FData) + AIndex * SizeOf(T);
  Result := Src^
end;

procedure TList<T>.SetItem(AIndex: Int; Value: T);
var
  Dest: ^T;
begin
  Self.FVersion := Self.FVersion + 1;
  if (AIndex < 0) or (AIndex >= Self.FCount) then
    raise EListError.Create('TList index out of range: ' + IntToStr(AIndex));
  { The ^T := Value store carries the compiler's ARC discipline for a managed
    T — the previous element is released and the new one retained. }
  Dest  := Pointer(Self.FData) + AIndex * SizeOf(T);
  Dest^ := Value
end;

function TList<T>.IndexOf(const Value: T): Int;
var
  I:   Int;
  Ptr: ^T;
begin
  Result := -1;
  I      := 0;
  while I < Self.FCount do
  begin
    Ptr := Pointer(Self.FData) + I * SizeOf(T);
    if Ptr^ = Value then
    begin
      Result := I;
      break
    end;
    I := I + 1
  end
end;

procedure TList<T>.Insert(AIndex: Int; Value: T);
var
  Src: ^T;
  Dst: ^T;
  I:   Int;
begin
  Self.FVersion := Self.FVersion + 1;
  if (AIndex < 0) or (AIndex > Self.FCount) then
    raise EListError.Create('TList index out of range: ' + IntToStr(AIndex));
  Self.Add(Value);
  I := Self.FCount - 1;
  while I > AIndex do
  begin
    Dst  := Pointer(Self.FData) + I * SizeOf(T);
    Src  := Pointer(Self.FData) + (I - 1) * SizeOf(T);
    Dst^ := Src^;
    I    := I - 1
  end;
  Dst  := Pointer(Self.FData) + AIndex * SizeOf(T);
  Dst^ := Value
end;

procedure TList<T>.AddRange(AItems: TList<T>);
var
  I, N: Int;
begin
  if AItems = nil then
    Exit;
  N := AItems.Count;
  for I := 0 to N - 1 do
    Self.Add(AItems.Get(I))
end;

procedure TList<T>.Delete(AIndex: Int);
var
  Src:   ^T;
  Dst:   ^T;
  I:     Int;
  Empty: T;
begin
  Self.FVersion := Self.FVersion + 1;
  { Guard BEFORE the shift: an out-of-range Delete still decremented FCount
    and wrote through Dst, so it corrupted the list rather than merely
    failing. }
  if (AIndex < 0) or (AIndex >= Self.FCount) then
    raise EListError.Create('TList index out of range: ' + IntToStr(AIndex));
  I := AIndex;
  while I < Self.FCount - 1 do
  begin
    Dst  := Pointer(Self.FData) + I * SizeOf(T);
    Src  := Pointer(Self.FData) + (I + 1) * SizeOf(T);
    Dst^ := Src^;
    I    := I + 1
  end;
  Self.FCount := Self.FCount - 1;
  { The shift leaves the (now unused) tail slot holding a duplicate of the last
    element; clear it so its managed ref is released, not leaked. }
  Dst  := Pointer(Self.FData) + Self.FCount * SizeOf(T);
  Dst^ := Empty
end;

procedure TList<T>.ReleaseAll(AFree: Boolean);
var
  I: Int;
  Raised: TObject;
  Slot: ^T;
  Empty: T;
begin
  I := 0;
  Raised := nil;
  while I < Self.FCount do
    { left by a destructor that raises.  Its slot is empty already, so the
      walk takes up where it stopped; the newest exception stands. }
    try
      while I < Self.FCount do
      begin
        Slot := Pointer(Self.FData) + I * SizeOf(T);
        Slot^ := Empty;
        I := I + 1
      end
    except
      on E: TObject do
        Raised := E;
    end;
  if AFree then
    Self.FreeStorage();
  Self.FCount := 0;
  if Raised <> nil then
    raise Raised
end;

procedure TList<T>.FreeStorage;
begin
  FreeMem(Self.FData);
  Self.FData := nil;
  Self.FCount := 0;
  Self.FCapacity := 0
end;

procedure TList<T>.Clear;
begin
  Self.FVersion := Self.FVersion + 1;
  Self.ReleaseAll(False)
end;

function TList<T>.IsEmpty: Boolean;
begin
  Result := Self.FCount = 0
end;

destructor TList<T>.Destroy;
begin
  Self.ReleaseAll(True)
end;

function TList<T>.GetEnumerator: TListEnumerator<T>;
begin
  Result := TListEnumerator<T>.Create(Self.FData, Self.FCount)
end;

{ ------------------------------------------------------------------ }
{ TListEnumerator<T>                                                   }
{ ------------------------------------------------------------------ }

constructor TListEnumerator<T>.Create(AData: ^T; ACount: Int);
begin
  Self.FData  := AData;
  Self.FIndex := -1;
  Self.FCount := ACount
end;

function TListEnumerator<T>.MoveNext: Boolean;
begin
  Self.FIndex := Self.FIndex + 1;
  Result      := Self.FIndex < Self.FCount
end;

function TListEnumerator<T>.GetCurrent: T;
var
  Ptr: ^T;
begin
  Ptr    := Pointer(Self.FData) + Self.FIndex * SizeOf(T);
  Result := Ptr^
end;

{ ------------------------------------------------------------------ }
{ TStack<T>                                                            }
{ ------------------------------------------------------------------ }

procedure TStack<T>.Grow;
var
  NewCap: Int;
  OldCap: Int;
begin
  OldCap := Self.FCapacity;
  if OldCap = 0 then
    NewCap := 4
  else
    NewCap := OldCap * 2;
  Self.FData     := ReallocMem(Self.FData, NewCap * SizeOf(T));
  ZeroMem(Pointer(Self.FData) + OldCap * SizeOf(T), (NewCap - OldCap) * SizeOf(T));
  Self.FCapacity := NewCap
end;

procedure TStack<T>.Push(Value: T);
var
  Dest: ^T;
begin
  if Self.FCount = Self.FCapacity then
    Self.Grow();
  Dest        := Pointer(Self.FData) + Self.FCount * SizeOf(T);
  Dest^       := Value;
  Self.FCount := Self.FCount + 1
end;

function TStack<T>.Pop: T;
var
  Src:   ^T;
  Empty: T;
begin
  { Removing from an empty stack is a caller bug, not a value to invent:
    without this guard FCount went to -1 and FData[-1] was read, so the
    stack stayed corrupt for every later call.  Guard with IsEmpty. }
  if Self.FCount = 0 then
    raise EListError.Create('TStack.Pop: stack is empty');
  Self.FCount := Self.FCount - 1;
  Src         := Pointer(Self.FData) + Self.FCount * SizeOf(T);
  Result      := Src^;
  { Ownership moves to the caller; clear the vacated slot so its managed ref
    is released rather than stranded (see TList<T>.Delete). }
  Src^        := Empty
end;

function TStack<T>.Peek: T;
var
  Src: ^T;
begin
  { Raises rather than returning Default(T): unlike Java, where peek() can
    return null because null sits outside every reference type's value
    domain, Default(T) here is a LEGITIMATE element value -- '' or 0 would
    be indistinguishable from a stored '' or 0. }
  if Self.FCount = 0 then
    raise EListError.Create('TStack.Peek: stack is empty');
  Src    := Pointer(Self.FData) + (Self.FCount - 1) * SizeOf(T);
  Result := Src^
end;

procedure TStack<T>.ReleaseAll(AFree: Boolean);
var
  I: Int;
  Raised: TObject;
  Slot: ^T;
  Empty: T;
begin
  I := 0;
  Raised := nil;
  while I < Self.FCount do
    { left by a destructor that raises.  Its slot is empty already, so the
      walk takes up where it stopped; the newest exception stands. }
    try
      while I < Self.FCount do
      begin
        Slot := Pointer(Self.FData) + I * SizeOf(T);
        Slot^ := Empty;
        I := I + 1
      end
    except
      on E: TObject do
        Raised := E;
    end;
  if AFree then
    Self.FreeStorage();
  Self.FCount := 0;
  if Raised <> nil then
    raise Raised
end;

procedure TStack<T>.FreeStorage;
begin
  FreeMem(Self.FData);
  Self.FData := nil;
  Self.FCount := 0;
  Self.FCapacity := 0
end;

procedure TStack<T>.Clear;
begin
  Self.ReleaseAll(False)
end;

function TStack<T>.IsEmpty: Boolean;
begin
  Result := Self.FCount = 0
end;

destructor TStack<T>.Destroy;
begin
  Self.ReleaseAll(True)
end;

{ ------------------------------------------------------------------ }
{ TQueue<T>                                                            }
{ ------------------------------------------------------------------ }

procedure TQueue<T>.Grow;
var
  NewCap: Int;
  OldCap: Int;
  NewData: ^T;
  I: Int;
  Src: ^T;
  Dst: ^T;
  Empty: T;
begin
  OldCap  := Self.FCapacity;
  if OldCap = 0 then
    NewCap := 4
  else
    NewCap := OldCap * 2;
  NewData := GetMem(NewCap * SizeOf(T));
  ZeroMem(NewData, NewCap * SizeOf(T));
  I := 0;
  while I < Self.FCount do
  begin
    Src  := Pointer(Self.FData) + ((Self.FHead + I) mod OldCap) * SizeOf(T);
    Dst  := Pointer(NewData) + I * SizeOf(T);
    Dst^ := Src^;
    { The copy retained a second managed ref; release the old slot before the
      buffer is freed, or every surviving element leaks a +1. }
    Src^ := Empty;
    I    := I + 1
  end;
  FreeMem(Self.FData);
  Self.FData     := NewData;
  Self.FHead     := 0;
  Self.FTail     := Self.FCount;
  Self.FCapacity := NewCap
end;

procedure TQueue<T>.Enqueue(Value: T);
var
  Dest: ^T;
begin
  if Self.FCount = Self.FCapacity then
    Self.Grow();
  Dest        := Pointer(Self.FData) + Self.FTail * SizeOf(T);
  Dest^       := Value;
  Self.FTail  := (Self.FTail + 1) mod Self.FCapacity;
  Self.FCount := Self.FCount + 1
end;

function TQueue<T>.Dequeue: T;
var
  Src:   ^T;
  Empty: T;
begin
  { Two faults without this guard on a never-used queue: FData is nil, and
    the FHead advance below computes `mod FCapacity` with FCapacity still 0
    -- a divide fault on top of the null deref.  Guard with IsEmpty. }
  if Self.FCount = 0 then
    raise EListError.Create('TQueue.Dequeue: queue is empty');
  Src         := Pointer(Self.FData) + Self.FHead * SizeOf(T);
  Result      := Src^;
  { Ownership moves to the caller; clear the vacated slot (see
    TStack<T>.Pop). }
  Src^        := Empty;
  Self.FHead  := (Self.FHead + 1) mod Self.FCapacity;
  Self.FCount := Self.FCount - 1
end;

function TQueue<T>.Peek: T;
var
  Src: ^T;
begin
  { Raises rather than returning Default(T) -- see TStack.Peek for why a
    sentinel cannot work here the way Java's null does. }
  if Self.FCount = 0 then
    raise EListError.Create('TQueue.Peek: queue is empty');
  Src    := Pointer(Self.FData) + Self.FHead * SizeOf(T);
  Result := Src^
end;

{ The storage is circular, so the live slots are (FHead + I) mod FCapacity
  for I in 0..FCount-1, not 0..FCount-1. }
procedure TQueue<T>.ReleaseAll(AFree: Boolean);
var
  I: Int;
  Raised: TObject;
  Slot: ^T;
  Empty: T;
begin
  I := 0;
  Raised := nil;
  while I < Self.FCount do
    { left by a destructor that raises.  Its slot is empty already, so the
      walk takes up where it stopped; the newest exception stands. }
    try
      while I < Self.FCount do
      begin
        Slot := Pointer(Self.FData) + ((Self.FHead + I) mod Self.FCapacity) * SizeOf(T);
        Slot^ := Empty;
        I := I + 1
      end
    except
      on E: TObject do
        Raised := E;
    end;
  if AFree then
    Self.FreeStorage();
  Self.FCount := 0;
  Self.FHead := 0;
  Self.FTail := 0;
  if Raised <> nil then
    raise Raised
end;

procedure TQueue<T>.FreeStorage;
begin
  FreeMem(Self.FData);
  Self.FData := nil;
  Self.FCount := 0;
  Self.FCapacity := 0;
  Self.FHead := 0;
  Self.FTail := 0
end;

procedure TQueue<T>.Clear;
begin
  Self.ReleaseAll(False)
end;

function TQueue<T>.IsEmpty: Boolean;
begin
  Result := Self.FCount = 0
end;

destructor TQueue<T>.Destroy;
begin
  Self.ReleaseAll(True)
end;

{ ------------------------------------------------------------------ }
{ TSet<T>                                                              }
{ ------------------------------------------------------------------ }

procedure TSet<T>.Grow;
var
  NewCap: Int;
  OldCap: Int;
begin
  OldCap := Self.FCapacity;
  if OldCap = 0 then
    NewCap := 4
  else
    NewCap := OldCap * 2;
  Self.FData     := ReallocMem(Self.FData, NewCap * SizeOf(T));
  ZeroMem(Pointer(Self.FData) + OldCap * SizeOf(T), (NewCap - OldCap) * SizeOf(T));
  Self.FCapacity := NewCap
end;

procedure TSet<T>.HashInvalidate;
begin
  if Self.FHashSlots <> nil then
  begin
    FreeMem(Self.FHashSlots);
    Self.FHashSlots := nil;
  end;
  Self.FHashCap := 0;
end;

procedure TSet<T>.HashInsertIdx(AIdx: Int);
var
  Slot:  Int;
  SlotP: ^Int;
  EPtr:  ^T;
begin
  EPtr := Pointer(Self.FData) + AIdx * SizeOf(T);
  Slot := GCHashOf(EPtr^) and (Self.FHashCap - 1);
  while True do
  begin
    SlotP := Pointer(Self.FHashSlots) + Slot * SizeOf(Int);
    if SlotP^ = -1 then
    begin
      SlotP^ := AIdx;
      Exit;
    end;
    Slot := (Slot + 1) and (Self.FHashCap - 1);
  end;
end;

procedure TSet<T>.HashRebuild;
var
  Cap: Int;
  I:   Int;
  P:   ^Int;
begin
  Cap := 16;
  while Cap < Self.FCount * 2 do
    Cap := Cap * 2;
  if Self.FHashSlots <> nil then
    FreeMem(Self.FHashSlots);
  Self.FHashSlots := GetMem(Cap * SizeOf(Int));
  Self.FHashCap   := Cap;
  for I := 0 to Cap - 1 do
  begin
    P  := Pointer(Self.FHashSlots) + I * SizeOf(Int);
    P^ := -1;
  end;
  for I := 0 to Self.FCount - 1 do
    Self.HashInsertIdx(I);
end;

function TSet<T>.IndexOf(const Value: T): Int;
var
  I:     Int;
  Ptr:   ^T;
  Slot:  Int;
  SlotP: ^Int;
begin
  { A lookup only reads: the writers keep the index live past the
    threshold.  Should it be missing, scan instead of building it here. }
  if (Self.FCount >= GCHashThreshold) and (Self.FHashCap > 0) then
  begin
    Slot := GCHashOf(Value) and (Self.FHashCap - 1);
    while True do
    begin
      SlotP := Pointer(Self.FHashSlots) + Slot * SizeOf(Int);
      if SlotP^ = -1 then
        Exit(-1);
      Ptr := Pointer(Self.FData) + SlotP^ * SizeOf(T);
      if Ptr^ = Value then
        Exit(SlotP^);
      Slot := (Slot + 1) and (Self.FHashCap - 1);
    end;
  end;
  Result := -1;
  I      := 0;
  while I < Self.FCount do
  begin
    Ptr := Pointer(Self.FData) + I * SizeOf(T);
    if Ptr^ = Value then
    begin
      Result := I;
      break
    end;
    I := I + 1
  end
end;

procedure TSet<T>.Include(Value: T);
var
  Dest: ^T;
begin
  if Self.IndexOf(Value) >= 0 then
    Exit;
  if Self.FCount = Self.FCapacity then
    Self.Grow();
  Dest        := Pointer(Self.FData) + Self.FCount * SizeOf(T);
  Dest^       := Value;
  Self.FCount := Self.FCount + 1;
  { The writer keeps the index (see TDictionary.Add). }
  if Self.FHashCap > 0 then
  begin
    if Self.FCount * 2 > Self.FHashCap then
      Self.HashRebuild()
    else
      Self.HashInsertIdx(Self.FCount - 1);
  end
  else if Self.FCount >= GCHashThreshold then
    Self.HashRebuild();
end;

procedure TSet<T>.Exclude(Value: T);
var
  Idx:   Int;
  I:     Int;
  Dst:   ^T;
  Src:   ^T;
  Empty: T;
begin
  Idx := Self.IndexOf(Value);
  if Idx < 0 then
    Exit;
  I := Idx;
  while I < Self.FCount - 1 do
  begin
    Dst  := Pointer(Self.FData) + I * SizeOf(T);
    Src  := Pointer(Self.FData) + (I + 1) * SizeOf(T);
    Dst^ := Src^;
    I    := I + 1
  end;
  Self.FCount := Self.FCount - 1;
  { The shift leaves the vacated tail slot holding a duplicate of the last
    element; clear it so its managed ref is released (see TList<T>.Delete). }
  Dst  := Pointer(Self.FData) + Self.FCount * SizeOf(T);
  Dst^ := Empty;
  { Indexes shifted: rebuild now, never in a lookup. }
  Self.HashInvalidate();
  if Self.FCount >= GCHashThreshold then
    Self.HashRebuild()
end;

function TSet<T>.Contains(const Value: T): Boolean;
begin
  Result := Self.IndexOf(Value) >= 0
end;

static function TSet<T>.From(const AItems: array of T): TSet<T>;
var
  I: Int;
begin
  Result := TSet<T>.Create();
  { Include, not a raw append: the literal may repeat a value and a set
    holds each one once.  It also keeps the hash index consistent as the
    set crosses GCHashThreshold. }
  for I := Low(AItems) to High(AItems) do
    Result.Include(AItems[I])
end;

procedure TSet<T>.ReleaseAll(AFree: Boolean);
var
  I: Int;
  Raised: TObject;
  Slot: ^T;
  Empty: T;
begin
  I := 0;
  Raised := nil;
  while I < Self.FCount do
    { left by a destructor that raises.  Its slot is empty already, so the
      walk takes up where it stopped; the newest exception stands. }
    try
      while I < Self.FCount do
      begin
        Slot := Pointer(Self.FData) + I * SizeOf(T);
        Slot^ := Empty;
        I := I + 1
      end
    except
      on E: TObject do
        Raised := E;
    end;
  if AFree then
    Self.FreeStorage();
  Self.FCount := 0;
  Self.HashInvalidate();
  if Raised <> nil then
    raise Raised
end;

procedure TSet<T>.FreeStorage;
begin
  Self.HashInvalidate();
  FreeMem(Self.FData);
  Self.FData := nil;
  Self.FCount := 0;
  Self.FCapacity := 0
end;

procedure TSet<T>.Clear;
begin
  Self.ReleaseAll(False)
end;

function TSet<T>.IsEmpty: Boolean;
begin
  Result := Self.FCount = 0
end;

destructor TSet<T>.Destroy;
begin
  Self.ReleaseAll(True)
end;

{ ------------------------------------------------------------------ }
{ TDictionary<K, V>                                                    }
{ ------------------------------------------------------------------ }

procedure TDictionary<K, V>.Grow;
var
  NewCap: Int;
  OldCap: Int;
begin
  OldCap := Self.FCapacity;
  if OldCap = 0 then
    NewCap := 8
  else
    NewCap := OldCap * 2;
  Self.FKeys     := ReallocMem(Self.FKeys,   NewCap * SizeOf(K));
  ZeroMem(Pointer(Self.FKeys) + OldCap * SizeOf(K), (NewCap - OldCap) * SizeOf(K));
  Self.FValues   := ReallocMem(Self.FValues, NewCap * SizeOf(V));
  ZeroMem(Pointer(Self.FValues) + OldCap * SizeOf(V), (NewCap - OldCap) * SizeOf(V));
  Self.FDead     := ReallocMem(Self.FDead, NewCap);
  ZeroMem(Self.FDead + OldCap, NewCap - OldCap);
  Self.FCapacity := NewCap
end;

function TDictionary<K, V>.IsDead(AIdx: Int): Boolean;
var
  P: ^Byte;
begin
  P := Self.FDead + AIdx;
  Result := P^ <> 0;
end;

{ Squeeze the tombstones out, keeping the live entries' order: each moves
  down as raw bytes (its references move with it; a tombstone holds none),
  and the index is rebuilt here, by the writer. }
procedure TDictionary<K, V>.Compact;
var
  I, J: Int;
  BSrc, BDst: ^Byte;
  Raw: Pointer;
begin
  J := 0;
  for I := 0 to Self.FUsed - 1 do
    if not Self.IsDead(I) then
    begin
      if I <> J then
      begin
        Raw := Pointer(Self.FKeys) + I * SizeOf(K);
        BSrc := Raw;
        Raw := Pointer(Self.FKeys) + J * SizeOf(K);
        BDst := Raw;
        Move(BSrc^, BDst^, SizeOf(K));
        Raw := Pointer(Self.FValues) + I * SizeOf(V);
        BSrc := Raw;
        Raw := Pointer(Self.FValues) + J * SizeOf(V);
        BDst := Raw;
        Move(BSrc^, BDst^, SizeOf(V));
      end;
      J := J + 1;
    end;
  ZeroMem(Pointer(Self.FKeys) + J * SizeOf(K), (Self.FUsed - J) * SizeOf(K));
  ZeroMem(Pointer(Self.FValues) + J * SizeOf(V), (Self.FUsed - J) * SizeOf(V));
  ZeroMem(Self.FDead, Self.FUsed);
  Self.FUsed := J;
  Self.HashInvalidate();
  if Self.FCount >= GCHashThreshold then
    Self.HashRebuild();
end;
procedure TDictionary<K, V>.HashInvalidate;
begin
  if Self.FHashSlots <> nil then
  begin
    FreeMem(Self.FHashSlots);
    Self.FHashSlots := nil;
  end;
  Self.FHashCap := 0;
end;

procedure TDictionary<K, V>.HashInsertIdx(AIdx: Int);
var
  Slot:  Int;
  SlotP: ^Int;
  KPtr:  ^K;
begin
  KPtr := Pointer(Self.FKeys) + AIdx * SizeOf(K);
  Slot := GCHashOf(KPtr^) and (Self.FHashCap - 1);
  while True do
  begin
    SlotP := Pointer(Self.FHashSlots) + Slot * SizeOf(Int);
    if SlotP^ = -1 then
    begin
      SlotP^ := AIdx;
      Exit;
    end;
    Slot := (Slot + 1) and (Self.FHashCap - 1);
  end;
end;

{ Entry AIdx leaves the index: its slot is emptied by backward-shift
  deletion, which keeps every probe chain unbroken (the entry itself stays
  where it is, a tombstone, so no other index changes).  Dropping the whole
  index instead made the next lookup rehash every key: remove and look up
  in turn was quadratic. }
procedure TDictionary<K, V>.HashRemoveIdx(AIdx: Int);
var
  Mask, Hole, J, Home: Int;
  SlotP, HoleP: ^Int;
  KPtr: ^K;
begin
  Mask := Self.FHashCap - 1;
  KPtr := Pointer(Self.FKeys) + AIdx * SizeOf(K);
  Hole := GCHashOf(KPtr^) and Mask;
  while True do
  begin
    SlotP := Pointer(Self.FHashSlots) + Hole * SizeOf(Int);
    if SlotP^ = AIdx then
      Break;
    if SlotP^ = -1 then
      Exit;
    Hole := (Hole + 1) and Mask;
  end;
  J := Hole;
  while True do
  begin
    J := (J + 1) and Mask;
    SlotP := Pointer(Self.FHashSlots) + J * SizeOf(Int);
    if SlotP^ = -1 then
      Break;
    KPtr := Pointer(Self.FKeys) + SlotP^ * SizeOf(K);
    Home := GCHashOf(KPtr^) and Mask;
    { The entry at J may fill the hole when its home is not in (Hole, J],
      cyclically. }
    if ((Hole <= J) and ((Home <= Hole) or (Home > J))) or
       ((Hole > J) and (Home <= Hole) and (Home > J)) then
    begin
      HoleP := Pointer(Self.FHashSlots) + Hole * SizeOf(Int);
      HoleP^ := SlotP^;
      Hole := J;
    end;
  end;
  HoleP := Pointer(Self.FHashSlots) + Hole * SizeOf(Int);
  HoleP^ := -1;
end;

{ Keys are unique, so occupancy equals FCount; rebuilt at <= 50% load so
  an empty slot terminates every probe chain. }
procedure TDictionary<K, V>.HashRebuild;
var
  Cap: Int;
  I:   Int;
  P:   ^Int;
begin
  Cap := 16;
  while Cap < Self.FCount * 2 do
    Cap := Cap * 2;
  if Self.FHashSlots <> nil then
    FreeMem(Self.FHashSlots);
  Self.FHashSlots := GetMem(Cap * SizeOf(Int));
  Self.FHashCap   := Cap;
  for I := 0 to Cap - 1 do
  begin
    P  := Pointer(Self.FHashSlots) + I * SizeOf(Int);
    P^ := -1;
  end;
  for I := 0 to Self.FUsed - 1 do
    if not Self.IsDead(I) then
      Self.HashInsertIdx(I);
end;

function TDictionary<K, V>.FindKey(const Key: K): Int;
var
  I:     Int;
  Ptr:   ^K;
  Slot:  Int;
  SlotP: ^Int;
begin
  { A lookup only reads: the writers keep the index live past the
    threshold.  Should it be missing, scan instead of building it here. }
  if (Self.FCount >= GCHashThreshold) and (Self.FHashCap > 0) then
  begin
    Slot := GCHashOf(Key) and (Self.FHashCap - 1);
    while True do
    begin
      SlotP := Pointer(Self.FHashSlots) + Slot * SizeOf(Int);
      if SlotP^ = -1 then
        Exit(-1);
      Ptr := Pointer(Self.FKeys) + SlotP^ * SizeOf(K);
      if Ptr^ = Key then
        Exit(SlotP^);
      Slot := (Slot + 1) and (Self.FHashCap - 1);
    end;
  end;
  Result := -1;
  I      := 0;
  while I < Self.FUsed do
  begin
    Ptr := Pointer(Self.FKeys) + I * SizeOf(K);
    if (Ptr^ = Key) and not Self.IsDead(I) then
    begin
      Result := I;
      break
    end;
    I := I + 1
  end
end;

static function TDictionary<K, V>.From(const AKeys: array of K;
                                       const AValues: array of V): TDictionary<K, V>;
var
  I, N: Int;
begin
  Result := TDictionary<K, V>.Create();
  { Pair up to the SHORTER array: a mismatched literal drops the unpaired
    tail rather than raising.  Deliberate -- a ragged literal is a plausible
    thing to write on purpose, whereas the accessors that DO raise
    (Get/Pop/Dequeue/Peek/GetItem) are reporting a genuine caller bug. }
  N := High(AKeys) - Low(AKeys) + 1;
  if High(AValues) - Low(AValues) + 1 < N then
    N := High(AValues) - Low(AValues) + 1;
  for I := 0 to N - 1 do
    { SetItem, not Add: a repeated key must overwrite so the LAST value
      wins, rather than leaving two entries under one key. }
    Result.SetItem(AKeys[Low(AKeys) + I], AValues[Low(AValues) + I])
end;

procedure TDictionary<K, V>.Add(Key: K; Value: V);
var
  Idx:  Int;
  KPtr: ^K;
  VPtr: ^V;
begin
  Idx := Self.FindKey(Key);
  if Idx >= 0 then
  begin
    { Update existing entry }
    VPtr  := Pointer(Self.FValues) + Idx * SizeOf(V);
    VPtr^ := Value
  end
  else
  begin
    { Insert new entry: at the end, after squeezing out tombstones when
      they fill the arrays. }
    if (Self.FUsed = Self.FCapacity) and (Self.FUsed > Self.FCount) then
      Self.Compact();
    if Self.FUsed = Self.FCapacity then
      Self.Grow();
    KPtr  := Pointer(Self.FKeys)   + Self.FUsed * SizeOf(K);
    VPtr  := Pointer(Self.FValues) + Self.FUsed * SizeOf(V);
    KPtr^ := Key;
    VPtr^ := Value;
    Self.FUsed := Self.FUsed + 1;
    Self.FCount := Self.FCount + 1;
    { The writer keeps the index: past the threshold it is always live
      after a write, so a lookup never has to build it (a read that wrote
      let two threads only reading race to rebuild it).  Past 50% load it
      is rebuilt at double size. }
    if Self.FHashCap > 0 then
    begin
      if Self.FCount * 2 > Self.FHashCap then
        Self.HashRebuild()
      else
        Self.HashInsertIdx(Self.FUsed - 1);
    end
    else if Self.FCount >= GCHashThreshold then
      Self.HashRebuild();
  end
end;

function TDictionary<K, V>.TryGetValue(const Key: K; var Value: V): Boolean;
var
  Idx:  Int;
  VPtr: ^V;
  Zero: V;
begin
  Idx := Self.FindKey(Key);
  if Idx >= 0 then
  begin
    VPtr   := Pointer(Self.FValues) + Idx * SizeOf(V);
    Value  := VPtr^;
    Result := True
  end
  else
  begin
    { A miss CLEARS the caller's variable, as Delphi and FPC do.  Leaving it
      untouched lets a stale value from an earlier hit masquerade as a
      successful lookup whenever the caller forgets to test the result.

      `Zero` is an ordinary local, which the language guarantees is
      zero-initialised for every type kind — scalars, strings, records with
      managed fields, the lot (docs/language-rationale.adoc,
      "Zero-Initialisation of Variables").  That is why Blaise needs no
      Default(V) intrinsic here: declaring the variable IS the zero value, and
      the assignment below carries the normal ARC semantics, releasing whatever
      Value held. }
    Value  := Zero;
    Result := False
  end
end;

function TDictionary<K, V>.Keys: TList<K>;
var
  I: Int;
  P: ^K;
begin
  Result := TList<K>.Create();
  for I := 0 to Self.FUsed - 1 do
    if not Self.IsDead(I) then
    begin
      P := Pointer(Self.FKeys) + I * SizeOf(K);
      Result.Add(P^)
    end
end;

function TDictionary<K, V>.Values: TList<V>;
var
  I: Int;
  P: ^V;
begin
  Result := TList<V>.Create();
  for I := 0 to Self.FUsed - 1 do
    if not Self.IsDead(I) then
    begin
      P := Pointer(Self.FValues) + I * SizeOf(V);
      Result.Add(P^)
    end
end;

function TDictionary<K, V>.ContainsKey(const Key: K): Boolean;
begin
  Result := Self.FindKey(Key) >= 0
end;

procedure TDictionary<K, V>.Remove(const Key: K);
var
  Idx:      Int;
  KDst:     ^K;
  VDst:     ^V;
  D:        ^Byte;
  EmptyKey: K;
  EmptyVal: V;
begin
  Idx := Self.FindKey(Key);
  if Idx >= 0 then
  begin
    if Self.FHashCap > 0 then
      Self.HashRemoveIdx(Idx);
    { Release the entry and leave a tombstone: the others keep their
      places (and their order). }
    KDst  := Pointer(Self.FKeys)   + Idx * SizeOf(K);
    VDst  := Pointer(Self.FValues) + Idx * SizeOf(V);
    KDst^ := EmptyKey;
    VDst^ := EmptyVal;
    D     := Self.FDead + Idx;
    D^    := 1;
    Self.FCount := Self.FCount - 1;
    if Self.FCount = 0 then
    begin
      ZeroMem(Self.FDead, Self.FUsed);
      Self.FUsed := 0;
      Self.HashInvalidate();
    end
    { Tombstones outnumbering the live: squeeze them out (amortised O(1)). }
    else if (Self.FUsed - Self.FCount > Self.FCount) and (Self.FUsed >= GCHashThreshold) then
      Self.Compact()
    { Below the threshold lookups scan; the index is rebuilt when it is
      reached again. }
    else if Self.FCount < GCHashThreshold then
      Self.HashInvalidate()
  end
end;
procedure TDictionary<K, V>.Clear;
begin
  Self.ReleaseAll(False)
end;

function TDictionary<K, V>.GetItem(const Key: K): V;
var
  Idx:  Int;
  VPtr: ^V;
begin
  Idx := Self.FindKey(Key);
  if Idx >= 0 then
  begin
    VPtr   := Pointer(Self.FValues) + Idx * SizeOf(V);
    Result := VPtr^
  end
  else
    { Was Halt(1): a missing key terminated the whole PROCESS, with no
      message and no chance to catch it.  Raising names the failure and
      lets a caller recover.  Use ContainsKey or TryGetValue to branch
      instead of catching. }
    raise EListError.Create('Dictionary: key not found')
end;

procedure TDictionary<K, V>.SetItem(Key: K; Value: V);
begin
  Self.Add(Key, Value)
end;

function TDictionary<K, V>.GetCount: Int;
begin
  Result := Self.FCount
end;

{ Release every live key AND value.  Both axes matter — a
  TDictionary<String, TFoo> holds a managed ref on each side. }
procedure TDictionary<K, V>.ReleaseAll(AFree: Boolean);
var
  I: Int;
  Raised: TObject;
  KSlot: ^K;
  VSlot: ^V;
  EmptyKey: K;
  EmptyVal: V;
begin
  I := 0;
  Raised := nil;
  while I < Self.FUsed do
    { left by a destructor that raises.  Its slot is empty already, so the
      walk takes up where it stopped; the newest exception stands. }
    try
      while I < Self.FUsed do
      begin
        KSlot := Pointer(Self.FKeys) + I * SizeOf(K);
        VSlot := Pointer(Self.FValues) + I * SizeOf(V);
        KSlot^ := EmptyKey;
        VSlot^ := EmptyVal;
        I := I + 1
      end
    except
      on E: TObject do
        Raised := E;
    end;
  if AFree then
    Self.FreeStorage();
  if Self.FUsed > 0 then
    ZeroMem(Self.FDead, Self.FUsed);
  Self.FCount := 0;
  Self.FUsed := 0;
  Self.HashInvalidate();
  if Raised <> nil then
    raise Raised
end;

procedure TDictionary<K, V>.FreeStorage;
begin
  Self.HashInvalidate();
  FreeMem(Self.FKeys);
  FreeMem(Self.FValues);
  FreeMem(Self.FDead);
  Self.FKeys := nil;
  Self.FValues := nil;
  Self.FDead := nil;
  Self.FCount := 0;
  Self.FUsed := 0;
  Self.FCapacity := 0
end;

function TDictionary<K, V>.IsEmpty: Boolean;
begin
  Result := Self.FCount = 0
end;

destructor TDictionary<K, V>.Destroy;
begin
  Self.ReleaseAll(True)
end;

{ ------------------------------------------------------------------ }
{ TOrderedDictionary<K, V>                                             }
{ ------------------------------------------------------------------ }

procedure TOrderedDictionary<K, V>.Grow;
var
  NewCap: Int;
  OldCap: Int;
begin
  OldCap := Self.FCapacity;
  if OldCap = 0 then
    NewCap := 8
  else
    NewCap := OldCap * 2;
  Self.FKeys     := ReallocMem(Self.FKeys,   NewCap * SizeOf(K));
  ZeroMem(Pointer(Self.FKeys) + OldCap * SizeOf(K), (NewCap - OldCap) * SizeOf(K));
  Self.FValues   := ReallocMem(Self.FValues, NewCap * SizeOf(V));
  ZeroMem(Pointer(Self.FValues) + OldCap * SizeOf(V), (NewCap - OldCap) * SizeOf(V));
  Self.FCapacity := NewCap
end;

procedure TOrderedDictionary<K, V>.HashInvalidate;
begin
  if Self.FHashSlots <> nil then
  begin
    FreeMem(Self.FHashSlots);
    Self.FHashSlots := nil;
  end;
  Self.FHashCap := 0;
end;

procedure TOrderedDictionary<K, V>.HashInsertIdx(AIdx: Int);
var
  Slot:  Int;
  SlotP: ^Int;
  KPtr:  ^K;
begin
  KPtr := Pointer(Self.FKeys) + AIdx * SizeOf(K);
  Slot := GCHashOf(KPtr^) and (Self.FHashCap - 1);
  while True do
  begin
    SlotP := Pointer(Self.FHashSlots) + Slot * SizeOf(Int);
    if SlotP^ = -1 then
    begin
      SlotP^ := AIdx;
      Exit;
    end;
    Slot := (Slot + 1) and (Self.FHashCap - 1);
  end;
end;

procedure TOrderedDictionary<K, V>.HashRebuild;
var
  Cap: Int;
  I:   Int;
  P:   ^Int;
begin
  Cap := 16;
  while Cap < Self.FCount * 2 do
    Cap := Cap * 2;
  if Self.FHashSlots <> nil then
    FreeMem(Self.FHashSlots);
  Self.FHashSlots := GetMem(Cap * SizeOf(Int));
  Self.FHashCap   := Cap;
  for I := 0 to Cap - 1 do
  begin
    P  := Pointer(Self.FHashSlots) + I * SizeOf(Int);
    P^ := -1;
  end;
  for I := 0 to Self.FCount - 1 do
    Self.HashInsertIdx(I);
end;

function TOrderedDictionary<K, V>.FindKey(const Key: K): Int;
var
  I:     Int;
  Ptr:   ^K;
  Slot:  Int;
  SlotP: ^Int;
begin
  { A lookup only reads: the writers keep the index live past the
    threshold.  Should it be missing, scan instead of building it here. }
  if (Self.FCount >= GCHashThreshold) and (Self.FHashCap > 0) then
  begin
    Slot := GCHashOf(Key) and (Self.FHashCap - 1);
    while True do
    begin
      SlotP := Pointer(Self.FHashSlots) + Slot * SizeOf(Int);
      if SlotP^ = -1 then
        Exit(-1);
      Ptr := Pointer(Self.FKeys) + SlotP^ * SizeOf(K);
      if Ptr^ = Key then
        Exit(SlotP^);
      Slot := (Slot + 1) and (Self.FHashCap - 1);
    end;
  end;
  Result := -1;
  I      := 0;
  while I < Self.FCount do
  begin
    Ptr := Pointer(Self.FKeys) + I * SizeOf(K);
    if Ptr^ = Key then
    begin
      Result := I;
      break
    end;
    I := I + 1
  end
end;

static function TOrderedDictionary<K, V>.From(const AKeys: array of K;
                                              const AValues: array of V): TOrderedDictionary<K, V>;
var
  I, N: Int;
begin
  Result := TOrderedDictionary<K, V>.Create();
  N := High(AKeys) - Low(AKeys) + 1;
  if High(AValues) - Low(AValues) + 1 < N then
    N := High(AValues) - Low(AValues) + 1;
  for I := 0 to N - 1 do
    Result.SetItem(AKeys[Low(AKeys) + I], AValues[Low(AValues) + I])
end;

procedure TOrderedDictionary<K, V>.Add(Key: K; Value: V);
var
  Idx:  Int;
  KPtr: ^K;
  VPtr: ^V;
begin
  Idx := Self.FindKey(Key);
  if Idx >= 0 then
  begin
    VPtr  := Pointer(Self.FValues) + Idx * SizeOf(V);
    VPtr^ := Value
  end
  else
  begin
    if Self.FCount = Self.FCapacity then
      Self.Grow();
    KPtr  := Pointer(Self.FKeys)   + Self.FCount * SizeOf(K);
    VPtr  := Pointer(Self.FValues) + Self.FCount * SizeOf(V);
    KPtr^ := Key;
    VPtr^ := Value;
    Self.FCount := Self.FCount + 1;
    { The writer keeps the index (see TDictionary.Add). }
    if Self.FHashCap > 0 then
    begin
      if Self.FCount * 2 > Self.FHashCap then
        Self.HashRebuild()
      else
        Self.HashInsertIdx(Self.FCount - 1);
    end
    else if Self.FCount >= GCHashThreshold then
      Self.HashRebuild();
  end
end;

function TOrderedDictionary<K, V>.TryGetValue(const Key: K; var Value: V): Boolean;
var
  Idx:  Int;
  VPtr: ^V;
  Zero: V;
begin
  Idx := Self.FindKey(Key);
  if Idx >= 0 then
  begin
    VPtr   := Pointer(Self.FValues) + Idx * SizeOf(V);
    Value  := VPtr^;
    Result := True
  end
  else
  begin
    { Clears on a miss — see TDictionary.TryGetValue for why. }
    Value  := Zero;
    Result := False
  end
end;

function TOrderedDictionary<K, V>.ContainsKey(const Key: K): Boolean;
begin
  Result := Self.FindKey(Key) >= 0
end;

procedure TOrderedDictionary<K, V>.Remove(const Key: K);
var
  Idx:      Int;
  I:        Int;
  KDst:     ^K;
  KSrc:     ^K;
  VDst:     ^V;
  VSrc:     ^V;
  EmptyKey: K;
  EmptyVal: V;
begin
  Idx := Self.FindKey(Key);
  if Idx >= 0 then
  begin
    I := Idx;
    while I < Self.FCount - 1 do
    begin
      KDst  := Pointer(Self.FKeys)   + I * SizeOf(K);
      KSrc  := Pointer(Self.FKeys)   + (I + 1) * SizeOf(K);
      VDst  := Pointer(Self.FValues) + I * SizeOf(V);
      VSrc  := Pointer(Self.FValues) + (I + 1) * SizeOf(V);
      KDst^ := KSrc^;
      VDst^ := VSrc^;
      I     := I + 1
    end;
    Self.FCount := Self.FCount - 1;
    { The shift leaves the vacated tail slots holding duplicates of the last
      entry; clear both axes so their managed refs are released. }
    KDst  := Pointer(Self.FKeys)   + Self.FCount * SizeOf(K);
    VDst  := Pointer(Self.FValues) + Self.FCount * SizeOf(V);
    KDst^ := EmptyKey;
    VDst^ := EmptyVal;
    { Indexes shifted: rebuild now, never in a lookup. }
    Self.HashInvalidate();
    if Self.FCount >= GCHashThreshold then
      Self.HashRebuild()
  end
end;

function TOrderedDictionary<K, V>.GetKey(AIndex: Int): K;
var
  Ptr: ^K;
begin
  { Positional access is bounds-checked like TList's: Keys[0] on an empty
    dictionary dereferenced a nil FKeys. }
  if (AIndex < 0) or (AIndex >= Self.FCount) then
    raise EListError.Create(
      'TOrderedDictionary index out of range: ' + IntToStr(AIndex));
  Ptr    := Pointer(Self.FKeys) + AIndex * SizeOf(K);
  Result := Ptr^
end;

function TOrderedDictionary<K, V>.GetValue(AIndex: Int): V;
var
  Ptr: ^V;
begin
  if (AIndex < 0) or (AIndex >= Self.FCount) then
    raise EListError.Create(
      'TOrderedDictionary index out of range: ' + IntToStr(AIndex));
  Ptr    := Pointer(Self.FValues) + AIndex * SizeOf(V);
  Result := Ptr^
end;

function TOrderedDictionary<K, V>.GetItem(const Key: K): V;
var
  Idx:  Int;
  VPtr: ^V;
begin
  Idx := Self.FindKey(Key);
  if Idx >= 0 then
  begin
    VPtr   := Pointer(Self.FValues) + Idx * SizeOf(V);
    Result := VPtr^
  end
  else
    { Was Halt(1): a missing key terminated the whole PROCESS, with no
      message and no chance to catch it.  Raising names the failure and
      lets a caller recover.  Use ContainsKey or TryGetValue to branch
      instead of catching. }
    raise EListError.Create('Dictionary: key not found')
end;

procedure TOrderedDictionary<K, V>.SetItem(Key: K; Value: V);
begin
  Self.Add(Key, Value)
end;

function TOrderedDictionary<K, V>.GetCount: Int;
begin
  Result := Self.FCount
end;

{ Every live key and value (see TDictionary<K,V>). }
procedure TOrderedDictionary<K, V>.ReleaseAll(AFree: Boolean);
var
  I: Int;
  Raised: TObject;
  KSlot: ^K;
  VSlot: ^V;
  EmptyKey: K;
  EmptyVal: V;
begin
  I := 0;
  Raised := nil;
  while I < Self.FCount do
    { left by a destructor that raises.  Its slot is empty already, so the
      walk takes up where it stopped; the newest exception stands. }
    try
      while I < Self.FCount do
      begin
        KSlot := Pointer(Self.FKeys) + I * SizeOf(K);
        VSlot := Pointer(Self.FValues) + I * SizeOf(V);
        KSlot^ := EmptyKey;
        VSlot^ := EmptyVal;
        I := I + 1
      end
    except
      on E: TObject do
        Raised := E;
    end;
  if AFree then
    Self.FreeStorage();
  Self.FCount := 0;
  Self.HashInvalidate();
  if Raised <> nil then
    raise Raised
end;

procedure TOrderedDictionary<K, V>.FreeStorage;
begin
  Self.HashInvalidate();
  FreeMem(Self.FKeys);
  FreeMem(Self.FValues);
  Self.FKeys := nil;
  Self.FValues := nil;
  Self.FCount := 0;
  Self.FCapacity := 0
end;

function TOrderedDictionary<K, V>.IsEmpty: Boolean;
begin
  Result := Self.FCount = 0
end;

destructor TOrderedDictionary<K, V>.Destroy;
begin
  Self.ReleaseAll(True)
end;

end.
