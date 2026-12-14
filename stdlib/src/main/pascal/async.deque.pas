{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit async.deque;

// L1 of the fiber runtime (docs/async-networking-design.adoc, [#scheduler]):
// a single-owner, multi-thief Chase-Lev work-stealing deque of task pointers.
//
// The owning worker does PushBottom / PopBottom lock-free at the BOTTOM end;
// any number of thieves do Steal at the TOP end via CAS.  This is the exact
// structure Go's scheduler, Tokio and the Java ForkJoinPool use for their
// per-worker run queues.
//
// The classic reference is Chase & Lev, "Dynamic Circular Work-Stealing
// Deque" (SPAA 2005).  The memory orders are exactly those of Le, Pop,
// Cohen and Zappa Nardelli, "Correct and Efficient Work-Stealing for Weak
// Memory Models" (PPoPP 2013), Figure 1, expressed with Sync.Atomics: every
// shared word (top, bottom, the buffer pointer and each slot) is an atomic,
// and each access carries the order the paper proves sufficient.  Their
// `consume` load of the buffer in steal is an acquire here, as C11
// compilers implement it.  The paper does not list resize; the new buffer is
// published with a release store, which the thief's acquire load of the
// buffer pairs with.
//
//   * `top`    — the index thieves steal from (monotonically increasing).
//   * `bottom` — the index the owner pushes to / pops from.
//   * a circular buffer of capacity 2^k that GROWS (never shrinks here) when
//     the owner would overflow it.
//
// The subtle case is PopBottom when the deque has exactly one element: the
// owner and a thief both target that element, and the tie is broken by the
// SAME CAS on `top` that Steal uses, so exactly one of them wins.
//
// The tasks are UNTYPED pointers (Pointer), so this unit has no dependency on
// the scheduler's TFiberTask type — the scheduler stores TFiberTask instances
// as their raw pointer.  Ownership/ARC of the tasks is the scheduler's job;
// the deque only moves pointers.
//
// NATIVE BACKEND ONLY (transitively): it is only ever driven under N worker
// OS threads, and the whole fiber runtime is native-only.  The deque itself
// uses no inline asm — the atomics live in Sync.Atomics.

interface

uses
  Sync.Atomics;

type
  { A growable circular buffer of Pointer slots.  Capacity is always a power
    of two so index-into-slot is a mask, not a modulo.  Buffers are chained
    (OldBuf) rather than freed on growth, because a concurrent thief may still
    hold a reference to the previous buffer when the owner grows it; the whole
    chain is freed when the deque is destroyed. }
  PDequeBuf = ^TDequeBuf;
  TDequeBuf = record
    Cap: Int64;         { number of slots (power of two) }
    Mask: Int64;        { Cap - 1 }
    Slots: Pointer;     { ^array of TAtomicPointer, Cap entries }
    OldBuf: PDequeBuf;  { previous buffer, retired on growth }
  end;

  { Single-owner, multi-thief Chase-Lev deque of Pointer.  One worker owns the
    bottom end (PushBottom/PopBottom); any thread may Steal from the top. }
  TWorkStealDeque = class
  private
    FTop: TAtomicInt64;     { steal index — CAS target }
    FBottom: TAtomicInt64;  { push/pop index — written by the owner only }
    FBuf: TAtomicPointer;   { current circular buffer (PDequeBuf) }
    procedure Grow;
  public
    constructor Create(AInitCap: Int64 = 64);
    destructor Destroy; override;

    { Owner-only.  Append AItem at the bottom.  Never fails (grows the buffer). }
    procedure PushBottom(AItem: Pointer);

    { Owner-only.  Remove and return the bottom item, or nil if empty.
      Resolves the last-element race with a thief via CAS on top. }
    function PopBottom: Pointer;

    { Any thread.  Remove and return the top item, or nil if empty or if a
      concurrent operation won the race (caller should retry / move on). }
    function Steal: Pointer;

    { Approximate number of queued items (owner's view; racy for thieves). }
    function ApproxCount: Int64;
  end;

implementation

type
  PAtomicPointer = ^TAtomicPointer;

function AllocBuf(ACap: Int64): PDequeBuf;
begin
  Result := GetMem(SizeOf(TDequeBuf));
  Result^.Cap := ACap;
  Result^.Mask := ACap - 1;
  Result^.Slots := GetMem(ACap * SizeOf(Pointer));
  Result^.OldBuf := nil;
end;

constructor TWorkStealDeque.Create(AInitCap: Int64);
var
  C: Int64;
begin
  { Round AInitCap up to a power of two, minimum 2. }
  C := 2;
  while C < AInitCap do
    C := C * 2;
  Self.FBuf.Store(AllocBuf(C), moRelaxed);
  Self.FTop.Store(0, moRelaxed);
  Self.FBottom.Store(0, moRelaxed);
end;

destructor TWorkStealDeque.Destroy;
var
  B, N: PDequeBuf;
begin
  B := PDequeBuf(Self.FBuf.Load(moRelaxed));
  while B <> nil do
  begin
    N := B^.OldBuf;
    FreeMem(B^.Slots);
    FreeMem(B);
    B := N;
  end;
  inherited Destroy();
end;

function Slot(ABuf: PDequeBuf; AIdx: Int64): PAtomicPointer;
begin
  Result := PAtomicPointer(ABuf^.Slots + (AIdx and ABuf^.Mask) * SizeOf(Pointer));
end;

procedure TWorkStealDeque.Grow;
var
  OldB, NewB: PDequeBuf;
  T, B, I: Int64;
begin
  OldB := PDequeBuf(Self.FBuf.Load(moRelaxed));
  NewB := AllocBuf(OldB^.Cap * 2);
  { Copy the live window [top, bottom) across, preserving absolute indices so
    thieves' in-flight top values still address the right slot. }
  T := Self.FTop.Load(moAcquire);
  B := Self.FBottom.Load(moRelaxed);
  I := T;
  while I < B do
  begin
    Slot(NewB, I)^.Store(Slot(OldB, I)^.Load(moRelaxed), moRelaxed);
    I := I + 1;
  end;
  NewB^.OldBuf := OldB;
  { Publish the new buffer with a RELEASE store: the copied slots, and NewB's
    own Cap / Mask / Slots, must be visible to a thief before the pointer is
    (it loads the pointer with acquire).  The old buffer stays valid, chained
    to the new one, for a thief that loaded it before this store; its CAS on
    top decides whether what it read there is still the item. }
  Self.FBuf.Store(NewB, moRelease);
end;

{ Le et al., Figure 1, push. }
procedure TWorkStealDeque.PushBottom(AItem: Pointer);
var
  B, T: Int64;
  A: PDequeBuf;
begin
  B := Self.FBottom.Load(moRelaxed);
  T := Self.FTop.Load(moAcquire);
  A := PDequeBuf(Self.FBuf.Load(moRelaxed));
  if B - T > A^.Cap - 1 then
  begin
    Self.Grow();
    A := PDequeBuf(Self.FBuf.Load(moRelaxed));
  end;
  Slot(A, B)^.Store(AItem, moRelaxed);
  { the slot's store must be visible before the new bottom is }
  AtomicFence(moRelease);
  Self.FBottom.Store(B + 1, moRelaxed);
end;

{ Le et al., Figure 1, take. }
function TWorkStealDeque.PopBottom: Pointer;
var
  B, T: Int64;
  A: PDequeBuf;
  Item: Pointer;
begin
  B := Self.FBottom.Load(moRelaxed) - 1;
  A := PDequeBuf(Self.FBuf.Load(moRelaxed));
  Self.FBottom.Store(B, moRelaxed);
  { the store of bottom must be ordered before the load of top (a
    store-load ordering only a seq_cst fence gives): with it, a thief that
    reads the old bottom has its CAS on top ordered against ours }
  AtomicFence(moSeqCst);
  T := Self.FTop.Load(moRelaxed);
  if T <= B then
  begin
    { non-empty }
    Item := Slot(A, B)^.Load(moRelaxed);
    if T = B then
    begin
      { the last item: race the thieves for it with the same CAS on top
        that Steal uses }
      if not Self.FTop.CompareExchange(T, T + 1, moSeqCst, moRelaxed) then
        Item := nil;
      Self.FBottom.Store(B + 1, moRelaxed);
    end;
  end
  else
  begin
    { empty: restore bottom }
    Item := nil;
    Self.FBottom.Store(B + 1, moRelaxed);
  end;
  Result := Item;
end;

{ Le et al., Figure 1, steal. }
function TWorkStealDeque.Steal: Pointer;
var
  T, B: Int64;
  A: PDequeBuf;
  Item: Pointer;
begin
  T := Self.FTop.Load(moAcquire);
  { orders the load of top before the load of bottom, pairing with the
    owner's fence in PopBottom }
  AtomicFence(moSeqCst);
  B := Self.FBottom.Load(moAcquire);
  if T >= B then
    Exit(nil);           { empty }
  { consume in the paper; acquire pairs with Grow's release store }
  A := PDequeBuf(Self.FBuf.Load(moAcquire));
  Item := Slot(A, T)^.Load(moRelaxed);
  { Claim slot T by advancing top.  On failure another thief or the owner
    took it: return nil, and the caller retries or moves on. }
  if not Self.FTop.CompareExchange(T, T + 1, moSeqCst, moRelaxed) then
    Exit(nil);
  Result := Item;
end;

function TWorkStealDeque.ApproxCount: Int64;
var
  B, T: Int64;
begin
  B := Self.FBottom.Load(moRelaxed);
  T := Self.FTop.Load(moRelaxed);
  Result := B - T;
  if Result < 0 then
    Result := 0;
end;

end.
