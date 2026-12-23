{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{
  Blaise RTL — Zeroing weak references

  A weak reference is a slot (variable or field) naming a class instance
  without contributing to its refcount.  When the instance's last strong
  reference is released and it is about to be destroyed, every weak
  reference to it reads nil from then on.

  Design: a slot does not hold the instance's address but that of a BOX, a
  small counted block that names the instance.  All weak references to one
  instance share one box (for a weak interface, one per interface table),
  found through a hash table keyed on the instance.  Destroying the instance
  empties the box, whatever the number of slots and wherever they are: the
  runtime does not know the slots.  So a slot is an ordinary counted
  reference, to its box: a record with a weak field is copied by copying its
  bytes and adding a reference (_WeakAddRef), as for a string field, and
  moved by moving its bytes, as a growing array or list does.  A slot that
  was registered by its address was left behind by both.

  The word of a slot is nil, or a box; the box's first word is the instance
  or nil.  Compiled code relies on that for a nil test, which takes no
  reference.  The second word of a weak interface slot is not used: the
  interface table is in the box, so that one word names the pair.

  The memory of a box is never given back to the allocator, only reused for
  another box of the same stripe.  A thread may therefore look into the box
  it read from a slot although another thread has just assigned that slot
  and dropped the box's last reference; it finds out under the lock.

  Thread safety: the table is split into stripes by the instance's address,
  each with a mutex, and a box belongs to one stripe for good.  The lock
  protects the stripe's table, its free boxes, and the Target of its boxes.
  Nothing is called under a lock but the allocator, and no operation holds
  two.  Two operations contend only when their targets share a stripe.

  No lock is taken to load or clear a nil slot, to add a reference to a box,
  to drop one that is not the last, or to destroy an instance whose stripe
  holds no box.  The last is safe because whoever made a box for the
  instance held a reference to it, and dropped it before the last release,
  so the count read includes that box.

  API:
    _WeakAssign(slot, target)     -- make *slot name target (nil for none).
    _WeakLoad(slot)               -- the instance *slot names, with a
                                    reference added, as one step with
                                    respect to a release of its last owner on
                                    another thread; nil if it is gone or
                                    being destroyed.  The caller owns the
                                    reference.
    _WeakAssignIntf(slot, obj, itab)
                                 -- _WeakAssign for a weak interface.
    _WeakLoadIntf(slot, itab_out) -- _WeakLoad for a weak interface: the obj
                                    returned and the itab stored at
                                    *itab_out (nil with a nil obj) belong
                                    together, whatever another thread
                                    assigns to the slot meanwhile.
    _WeakClear(slot)              -- _WeakAssign(slot, nil): at scope exit
                                    and field cleanup.
    _WeakAddRef(box)              -- the word of a slot was copied to another
                                    slot.
    _WeakRelease(box)             -- a slot that held this word is about to be
                                    overwritten.
    _WeakZeroSlots(target)        -- make every weak reference to target read
                                    nil.  Called from _ClassRelease at
                                    refcount zero, before the field-cleanup
                                    fn runs and before the block is freed.
}

unit runtime.weak;

interface

procedure _WeakAssign(Slot: Pointer; NewTarget: Pointer);
function  _WeakLoad(Slot: Pointer): Pointer;
procedure _WeakAssignIntf(Slot: Pointer; NewTarget: Pointer; NewItab: Pointer);
function  _WeakLoadIntf(Slot: Pointer; ItabOut: Pointer): Pointer;
procedure _WeakClear(Slot: Pointer);
procedure _WeakAddRef(Box: Pointer);
procedure _WeakRelease(Box: Pointer);
procedure _WeakZeroSlots(Target: Pointer);

{ RTL startup hook — every Blaise program's main calls this once, before its
  body, to run RTL initialisation that the per-unit `initialization` sections
  do not: units linked from a prebuilt archive never get their _init called,
  only units compiled into the program's own TU do.  Currently this sets up
  the weak-reference table mutexes; other RTL one-time setup belongs here too
  as it arises. }
procedure _BlaiseInit;

implementation

const
  { Initial bucket count of each table; a power of two. }
  WEAK_BUCKETS = 16;
  { Stripes of targets; a power of two. }
  WEAK_STRIPES = 64;
  WEAK_STRIPE_BITS = 6;
  { Room for a pthread_mutex_t on every target, in Int64s: a cache line. }
  MUTEX_WORDS = 8;

type
  PWeakBox = ^TWeakBox;
  TWeakBox = record
    { The instance, or nil once it is being destroyed.  First: compiled code
      reads it for a nil test. }
    Target: Pointer;
    { The interface table, for a weak interface. }
    Itab: Pointer;
    { In the bucket's chain, or among the free boxes. }
    Next: PWeakBox;
    { The slots holding this box. }
    Refs: Int32;
    { Never changes. }
    Stripe: Int32;
  end;
  PPWeakBox = ^PWeakBox;

  { The boxes of one stripe that name an instance, by instance, and those
    not in use. }
  TWeakStripe = record
    Buckets: Pointer;
    Cap: Int;
    Count: Int;
    Spare: PWeakBox;
  end;
  PWeakStripe = ^TWeakStripe;

function _BlaiseTryGetMem(Size: Int64): Pointer; external name '_BlaiseTryGetMem';
{ runtime.exc: raises EOutOfMemory, or runtime error 203 }
procedure _OutOfMemory; external name '_OutOfMemory';
procedure _BlaiseFreeMem(Ptr: Pointer); external name '_BlaiseFreeMem';
{ Bound exactly as runtime.thread binds them: through the 'pthread'
  library, so with the C convention (D6).  Library-less they were Blaise
  calls, which on Windows reach the cdecl definitions in
  runtime.thread.windows with their arguments in the wrong registers. }
function pthread_mutex_init(Mutex: Pointer; Attr: Pointer): Int32;
  external 'pthread' name 'pthread_mutex_init';
function pthread_mutex_lock(Mutex: Pointer): Int32;
  external 'pthread' name 'pthread_mutex_lock';
function pthread_mutex_unlock(Mutex: Pointer): Int32;
  external 'pthread' name 'pthread_mutex_unlock';

function _AtomicCASInt32(Ptr: Pointer; Expected, NewVal: Int32): Int32;
  external name '_AtomicCASInt32';
function _AtomicAddInt32(Ptr: Pointer; Delta: Int32): Int32;
  external name '_AtomicAddInt32';
function _AtomicSubInt32(Ptr: Pointer; Delta: Int32): Int32;
  external name '_AtomicSubInt32';
function _AtomicXchgPtr(Ptr: Pointer; NewVal: Pointer): Pointer;
  external name '_AtomicXchgPtr';

const
  { The class header and the refcount of an instance being destroyed, as
    runtime.arc defines them (CLASS_HDR, CLASS_DYING): the refcount is the
    first word of the header, CLASS_HDR bytes below the instance. }
  CLASS_HDR = 16;
  CLASS_DYING = $40000000;

var
  Stripes: array[0..WEAK_STRIPES - 1] of TWeakStripe;
  Locks: array[0..WEAK_STRIPES * MUTEX_WORDS - 1] of Int64;
  WeakLocksReady: Boolean;   { False until the mutexes have been mutex_init'd }

{ Initialise the mutexes exactly once.  Driven by _BlaiseInit at program
  startup; the WeakLocksReady guard makes it idempotent so the foot-of-unit
  `initialization` block (which runs only when runtime.weak is compiled into
  the program's own TU) and _BlaiseInit cannot double-init.  Initialising
  explicitly matters because a zero-filled mutex object is not a valid
  unlocked mutex on every platform — where it happens to be, skipping the
  init merely worked by luck.  The guard is non-atomic: both callers run
  before the program starts a thread. }
procedure EnsureWeakLocks;
var
  I: Int;
begin
  if WeakLocksReady then
    Exit;
  for I := 0 to WEAK_STRIPES - 1 do
    pthread_mutex_init(@Locks[I * MUTEX_WORDS], nil);
  WeakLocksReady := True;
end;

{ Program-startup hook (see interface comment).  Runs the RTL's one-time
  setup that the per-unit init dispatch misses for archive units.
  Idempotent — safe even if a future caller invokes it twice. }
procedure _BlaiseInit;
begin
  EnsureWeakLocks();
end;

{ Instances are at least 8-byte aligned, mostly 16, so higher bits are folded
  into the low ones. }
function WeakMix(Ptr: Pointer): UInt;
begin
  Result := UInt(Ptr) shr 3;
  Result := Result xor (Result shr 7) xor (Result shr 15);
end;

function StripeOf(ATarget: Pointer): Int;
begin
  Result := Int(WeakMix(ATarget) and UInt(WEAK_STRIPES - 1));
end;

{ The bucket of ATarget in T, from bits StripeOf does not use. }
function BucketOf(T: PWeakStripe; ATarget: Pointer): PPWeakBox;
var
  H: Int;
begin
  H := Int((WeakMix(ATarget) shr WEAK_STRIPE_BITS) and UInt(T^.Cap - 1));
  Result := PPWeakBox(T^.Buckets + H * 8);
end;

procedure LockStripe(AStripe: Int);
begin
  pthread_mutex_lock(@Locks[AStripe * MUTEX_WORDS]);
end;

procedure UnlockStripe(AStripe: Int);
begin
  pthread_mutex_unlock(@Locks[AStripe * MUTEX_WORDS]);
end;

{ Gives T a table, or one twice the size once it holds a box per bucket.
  False when it has none and memory ran out; a table that cannot grow still
  serves. }
function WeakReady(T: PWeakStripe): Boolean;
var
  Old, Fresh: Pointer;
  OldCap, NewCap, I: Int;
  P: ^Pointer;
  Box, Next: PWeakBox;
  B: PPWeakBox;
begin
  if (T^.Cap > 0) and (T^.Count < T^.Cap) then
    Exit(True);
  OldCap := T^.Cap;
  NewCap := OldCap * 2;
  if OldCap = 0 then
    NewCap := WEAK_BUCKETS;
  Fresh := _BlaiseTryGetMem(NewCap * 8);
  if Fresh = nil then
    Exit(OldCap > 0);
  for I := 0 to NewCap - 1 do
  begin
    P := Fresh + I * 8;
    P^ := nil;
  end;
  Old := T^.Buckets;
  T^.Buckets := Fresh;
  T^.Cap := NewCap;
  for I := 0 to OldCap - 1 do
  begin
    Box := PPWeakBox(Old + I * 8)^;
    while Box <> nil do
    begin
      Next := Box^.Next;
      B := BucketOf(T, Box^.Target);
      Box^.Next := B^;
      B^ := Box;
      Box := Next;
    end;
  end;
  if Old <> nil then
    _BlaiseFreeMem(Old);
  Result := True;
end;

{ True when the instance at Target is being destroyed: _ClassRelease swaps
  its refcount to CLASS_DYING, and unowned retain and release pairs only
  move it a little either side. }
function WeakTargetDying(Target: Pointer): Boolean;
var
  RC: ^Int32;
begin
  RC := Pointer(PChar(Target) - CLASS_HDR);
  Result := RC^ >= CLASS_DYING div 2;
end;

{ The box naming (ATarget, AItab), with a reference added for the caller's
  slot.  Nil for a nil target; for one already being destroyed, whose boxes
  have been, or are about to be, emptied: nil is what the slot would read
  once that happened, and a box made now would never be emptied.  Memory
  that runs out raises EOutOfMemory once the stripe is unlocked: raised
  under the lock, it left the lock held, and the next weak operation on
  the stripe waited for ever (BUG-20261223-refused-allocation-under-lock). }
function WeakBoxFor(ATarget, AItab: Pointer): PWeakBox;
var
  Stripe: Int;
  T: PWeakStripe;
  B: PPWeakBox;
  Refused: Boolean;
begin
  Result := nil;
  Refused := False;
  if ATarget = nil then
    Exit;
  Stripe := StripeOf(ATarget);
  T := @Stripes[Stripe];
  LockStripe(Stripe);
  if WeakTargetDying(ATarget) then
    { nil, as above }
  else if not WeakReady(T) then
    Refused := True
  else
  begin
    B := BucketOf(T, ATarget);
    Result := B^;
    while (Result <> nil) and
          ((Result^.Target <> ATarget) or (Result^.Itab <> AItab)) do
      Result := Result^.Next;
    if Result <> nil then
      _AtomicAddInt32(@Result^.Refs, 1)
    else
    begin
      Result := T^.Spare;
      if Result <> nil then
        T^.Spare := Result^.Next
      else
        Result := PWeakBox(_BlaiseTryGetMem(SizeOf(TWeakBox)));
      if Result <> nil then
      begin
        Result^.Target := ATarget;
        Result^.Itab := AItab;
        Result^.Refs := 1;
        Result^.Stripe := Int32(Stripe);
        Result^.Next := B^;
        B^ := Result;
        T^.Count := T^.Count + 1;
      end
      else
        Refused := True;
    end;
  end;
  UnlockStripe(Stripe);
  if Refused then
    _OutOfMemory();
end;

{ Takes ABox, which names an instance, out of T's table. }
procedure WeakUnlink(T: PWeakStripe; ABox: PWeakBox);
var
  B: PPWeakBox;
  Prev: PWeakBox;
begin
  B := BucketOf(T, ABox^.Target);
  if B^ = ABox then
    B^ := ABox^.Next
  else
  begin
    Prev := B^;
    while Prev^.Next <> ABox do
      Prev := Prev^.Next;
    Prev^.Next := ABox^.Next;
  end;
  T^.Count := T^.Count - 1;
end;

{ The copy of a box's word already holds a reference by way of the slot it
  was copied from, so the box cannot be reused meanwhile. }
procedure _WeakAddRef(Box: Pointer);
var
  P: PWeakBox;
begin
  if Box = nil then
    Exit;
  P := Box;
  _AtomicAddInt32(@P^.Refs, 1);
end;

procedure _WeakRelease(Box: Pointer);
var
  P: PWeakBox;
  T: PWeakStripe;
  Old, Seen: Int32;
  Stripe: Int;
begin
  if Box = nil then
    Exit;
  P := Box;
  Old := P^.Refs;
  while Old > 1 do
  begin
    Seen := _AtomicCASInt32(@P^.Refs, Old, Old - 1);
    if Seen = Old then
      Exit;
    Old := Seen;
  end;
  { The last one goes under the lock: WeakBoxFor may find the box and add a
    reference first }
  Stripe := P^.Stripe;
  T := @Stripes[Stripe];
  LockStripe(Stripe);
  if _AtomicSubInt32(@P^.Refs, 1) = 1 then
  begin
    if P^.Target <> nil then
      WeakUnlink(T, P);
    P^.Target := nil;
    P^.Next := T^.Spare;
    T^.Spare := P;
  end;
  UnlockStripe(Stripe);
end;

{ The exchange makes each writer of a slot drop the box it replaced, once,
  when several write it at a time. }
procedure _WeakAssignIntf(Slot: Pointer; NewTarget: Pointer; NewItab: Pointer);
begin
  if Slot <> nil then
    _WeakRelease(_AtomicXchgPtr(Slot, WeakBoxFor(NewTarget, NewItab)));
end;

procedure _WeakAssign(Slot: Pointer; NewTarget: Pointer);
begin
  _WeakAssignIntf(Slot, NewTarget, nil);
end;

procedure _WeakClear(Slot: Pointer);
var
  PP: ^Pointer;
begin
  if Slot = nil then
    Exit;
  PP := Slot;
  if PP^ <> nil then
    _WeakRelease(_AtomicXchgPtr(Slot, nil));
end;

{ Retain the instance *Slot names, as one step; with ItabOut not nil, also
  give its interface table.  A plain load followed by a retain leaves a
  window in which the target's last owner, releasing on another thread,
  destroys and frees it: the retain then lands on freed memory.  Here both
  happen under the stripe's lock.  The releasing thread must take that lock
  to empty the box (_WeakZeroSlots) before it frees the block, so while it is
  held a box that names the target names a block that is still allocated; the
  retain is a compare-and-swap that refuses an instance already swapped to
  CLASS_DYING (its box may not have been emptied yet) and otherwise cannot
  lose to the release's own swap from 1, which it would make fail.

  The box is known only from the slot, so that is read once without the lock,
  and again under it: while the slot holds the box under the lock, the box
  has that reference and is not reused.  A slot that changed in between is
  read anew. }
function _WeakLoadIntf(Slot: Pointer; ItabOut: Pointer): Pointer;
var
  PP, Itab: ^Pointer;
  Box: PWeakBox;
  Target: Pointer;
  RC: ^Int32;
  Old, Seen: Int32;
  Stripe: Int;
begin
  Result := nil;
  if ItabOut <> nil then
  begin
    Itab := ItabOut;
    Itab^ := nil;
  end;
  if Slot = nil then
    Exit;
  PP := Slot;
  repeat
    Box := PWeakBox(PP^);
    if Box = nil then
      Exit;
    Stripe := Box^.Stripe;
    LockStripe(Stripe);
    if PP^ = Pointer(Box) then
      Break;
    UnlockStripe(Stripe);
  until False;
  Target := Box^.Target;
  if Target <> nil then
  begin
    RC := Pointer(PChar(Target) - CLASS_HDR);
    Old := RC^;
    while Old < CLASS_DYING div 2 do
    begin
      Seen := _AtomicCASInt32(RC, Old, Old + 1);
      if Seen = Old then
      begin
        Result := Target;
        if ItabOut <> nil then
          Itab^ := Box^.Itab;
        Break;
      end;
      Old := Seen;
    end;
  end;
  UnlockStripe(Stripe);
end;

function _WeakLoad(Slot: Pointer): Pointer;
begin
  Result := _WeakLoadIntf(Slot, nil);
end;

procedure _WeakZeroSlots(Target: Pointer);
var
  T: PWeakStripe;
  Stripe: Int;
  Box, Next: PWeakBox;
begin
  if Target = nil then
    Exit;
  Stripe := StripeOf(Target);
  T := @Stripes[Stripe];
  { No lock: see "Thread safety" above }
  if T^.Count = 0 then
    Exit;
  LockStripe(Stripe);
  if T^.Count > 0 then
  begin
    Box := BucketOf(T, Target)^;
    while Box <> nil do
    begin
      Next := Box^.Next;
      if Box^.Target = Target then
      begin
        WeakUnlink(T, Box);
        Box^.Target := nil;
      end;
      Box := Next;
    end;
  end;
  UnlockStripe(Stripe);
end;

initialization
  { Runs only when runtime.weak is compiled into the program's own TU. }
  EnsureWeakLocks();

end.
