{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{
  blaise_mem — Pascal memory allocator for the Blaise runtime.

  Replaces libc malloc/free/realloc with an allocator backed by POSIX
  mmap/munmap.  Self-contained: no dependency on strings, ARC, or
  any stdlib unit.

  Design:

  Small allocations (up to LARGE_THRESHOLD bytes):
    Served from 64 KB arenas obtained via mmap.  Each allocation has
    a 16-byte header storing the usable size and a back-pointer to the
    owning arena (the routing key for the migration-safe cross-thread
    free path — docs/concurrent-allocator-design.adoc).  Freed blocks
    go onto a per-size-class freelist for O(1) reuse.  Size classes are
    powers of two: 16, 32, 64, 128, 256, 512, 1024, 2048.

    Only the head arena is used for bump allocation.  When it fills,
    a new arena is allocated and becomes the head.  No arena-list walk.

  Large allocations (above LARGE_THRESHOLD):
    Each gets its own mmap region with a 24-byte header.  Freed large
    blocks are cached on a LIFO freelist for O(1) reuse.  The cache
    holds up to LARGE_CACHE_MAX entries of at most LARGE_CACHE_BLOCK_MAX
    bytes each, LARGE_CACHE_BYTES_MAX in all; other blocks are munmap-ed
    immediately.  A large realloc that fits the existing mapping resizes
    in place; one that must move allocates a new region with geometric
    headroom (half again the old size), copies, and frees the old one,
    so a run of small grows moves the block O(log n) times.  All mmap
    sizes are rounded up to page granularity (4 KB) for better cache hit
    rates.

  All returned pointers are 8-byte aligned.

  Thread safety:
    All allocator state (arenas, freelists, large-block cache) is
    declared as threadvar, giving each thread its own independent
    allocator instance with zero contention and no locks on the local
    paths.  Spawned threads start with nil arenas and empty freelists;
    their first allocation creates a fresh arena via mmap.  Memory
    allocated on one thread MAY be freed on another: a foreign free is
    routed back to the owning arena through its MPSC remote-free queue
    and drained by the owner (concurrent-allocator-design.adoc).

  Teardown (phase 5, §Teardown of the design):
    Every arena is registered on a process-global registry (CAS
    spinlock).  A thread-exit hook (_BlaiseThreadAtExit for workers,
    __cxa_atexit for the main thread) unmaps the exiting thread's fully
    free arenas and marks the rest abandoned (OwnerTid = 0); abandoned
    arenas are later adopted or unmapped by the reclamation sweep, run
    from the allocation cold path and _MemReclaimAbandoned.  A per-arena
    live-block counter with decrement-at-drain semantics decides "fully
    free".
}

unit runtime.mem;

interface

uses
  runtime.atomic;

{ Never nil for a Size above zero: a request the system refuses goes to
  _OutOfMemory (runtime.exc), which raises EOutOfMemory or ends the program
  with runtime error 203.  So does a refused grow of _BlaiseReallocMem,
  which leaves the old block as it was. }
function  _BlaiseGetMem(Size: Int64): Pointer;
{ As _BlaiseGetMem, but nil when the system refuses the request: for the
  runtime's own callers that hold a lock, or can go on without the memory,
  and must not raise. }
function  _BlaiseTryGetMem(Size: Int64): Pointer;
procedure _BlaiseFreeMem(Ptr: Pointer);
function  _BlaiseReallocMem(Ptr: Pointer; NewSize: Int64): Pointer;
{ Move(Source, Dest, Count): the semantic pass passes the two operands'
  addresses in Pascal order (Source first).  Overlap-safe; a Count of zero
  or less copies nothing, as in FPC and Delphi. }
procedure _BlaiseMove(Src, Dst: Pointer; N: Int64);
{ FillByte(Dest, Count, Value): sets Count bytes at Dst to the low byte of
  Value; a Count of zero or less writes nothing. }
procedure _BlaiseFillByte(Dst: Pointer; N: Int64; Value: Int32);

{ Managed threadvars at thread exit.  For each threadvar of a managed type
  (string, dynamic array, class, interface, closure, or an aggregate holding
  one) the declaring module emits a TThreadVarNode and a parameterless
  finaliser that releases the CALLING thread's copy and nils it.  Every
  routine that touches such a variable calls _ThreadVarArm(@node) on entry,
  so a thread that ever held a value has its exit hook registered, and the
  hook runs every registered finaliser.  The main thread exits through
  exit(), so the program's _main calls _ThreadVarsRelease itself, before the
  unit finalization sections. }
procedure _ThreadVarArm(Node: Pointer);
procedure _ThreadVarsRelease;

{ Phase-5 teardown / reclamation API (concurrent-allocator-design.adoc,
  §Teardown, §Reclamation protocol).  The _Mem* functions below are
  maintenance and diagnostic entry points — none of them is on the
  allocation hot path.  The runtime test suite uses them to observe the
  global arena registry and the per-arena live-block counters. }

{ Number of arenas on the process-global arena registry. }
function _MemArenaCount: Int32;

{ Number of registered arenas that are abandoned (OwnerTid = 0: their
  owning thread has exited and no thread has adopted them yet). }
function _MemAbandonedArenaCount: Int32;

{ Live-block counter of the arena owning the given SMALL block.  The
  counter counts blocks in use or still in flight on the arena's remote
  queue — a remote push does NOT decrement it; the owner's drain does
  (decrement-at-drain).  Valid for small blocks only; the block header
  survives a free, so Ptr may name a freed block whose arena is still
  mapped. }
function _MemArenaLiveBlocks(Ptr: Pointer): Int64;

{ Drain every remote-free queue of the arenas the CALLING thread owns
  onto its local freelists (the owner-side consume step, on demand). }
procedure _MemDrainRemoteFrees;

{ The reclamation sweep: adopt every abandoned arena on the registry
  (CAS OwnerTid 0 -> caller), drain its remote queue, and either unmap
  it (fully free once drained — unlinked under the registry lock, so
  adoption and unmap are serialised) or keep it as the caller's own.
  Also run from the allocation cold path before a fresh arena is
  mapped.  Returns the number of arenas unmapped. }
function _MemReclaimAbandoned: Int32;

{ Number of large-block mappings currently mapped, in every thread, cached
  ones included: a thread's cache of freed large blocks must be unmapped when
  the thread exits. }
function _MemLargeMappingCount: Int64;

{$IFDEF BLAISE_MEMFAULT}
{ Diagnostic-only, for tests of refused requests: of the requests of at
  least AMinSize bytes, let ASkip through, then refuse ACount.  Not thread
  safe.  Compiled only under -dBLAISE_MEMFAULT; never ships. }
procedure _MemRefuse(ASkip, ACount, AMinSize: Int64);
{$ENDIF}

implementation

function  _libc_mmap(Addr: Pointer; Length: Int64; Prot, Flags, Fd: Int32;
            Offset: Int64): Pointer; external name 'mmap';
function  _libc_munmap(Addr: Pointer; Length: Int64): Int32;
            external name 'munmap';
procedure _libc_memcpy(Dst, Src: Pointer; N: Int64); external name 'memcpy';
procedure _libc_memmove(Dst, Src: Pointer; N: Int64); external name 'memmove';
procedure _libc_memset(Dst: Pointer; C: Int32; N: Int64); external name 'memset';

{$IFDEF BLAISE_MEMDEBUG}
{ Diagnostic-only: a double-free detector (BUG-20260724-arm64-classes-emit-
  string-corruption).  Marks each small block freed; a second free of an
  already-freed block writes a marker line to stderr and aborts, so the
  abort's backtrace names the OVER-RELEASING caller (the emit site whose ARC
  over-releases a string).  Compiled only under -dBLAISE_MEMDEBUG; never ships. }
function  _libc_write(Fd: Int32; Buf: Pointer; N: Int64): Int64; external name 'write';
procedure _libc_abort; external name 'abort';
const
  FREED_MARK = Int32($F2EEF2EE);   { in the freed block's Flags; != FLAG_SMALL/LARGE }
{$ENDIF}

{$IFDEF BLAISE_MEMPOISON}
{ Diagnostic-only: poison + quarantine (BUG-20260724-arm64-classes-emit-string-
  corruption).  A plain double-free detector aborts at the SECOND free (the
  victim of an aliasing cascade), not the over-releaser.  This variant instead
  makes the FIRST stale USE of an over-released block fault:
    * on free, the block's payload is memset to 0xAA and the block is held in a
      per-thread QUARANTINE ring (its reuse deferred by QUARANTINE_N frees);
    * only when evicted from the ring does the block go back on the freelist.
  So an over-released string that is still referenced keeps its 0xAA poison —
  a later read of it sees a huge/garbage length (0xAAAAAAAA) and faults AT the
  reference that outlived the free, whose backtrace names the true over-release.
  Compiled only under -dBLAISE_MEMPOISON; never ships. }
procedure _libc_memset(Dst: Pointer; Val: Int32; N: Int64); external name 'memset';
const
  QUARANTINE_N = 256;   { blocks held before reuse — deep enough to outlast a
                          stale reference, small enough to bound memory. }
{$ENDIF}

{ Thread-exit hook bindings (phase 5).  _BlaiseThreadAtExit registers a
  callback the CALLING thread runs when it exits, while its threadvars are
  still readable; the platform layout unit provides it (_tlv_atexit on
  macOS, __cxa_thread_atexit_impl on Linux and FreeBSD -- libc's, or the
  static build's own in runtime.thread.static.*).  __cxa_atexit covers the
  main thread, which ends with exit() rather than a thread exit.

  It is NOT a pthread key destructor any more.  Key destructors run in key
  order, and on macOS dyld frees a thread's TLV storage from its OWN key,
  created before ours, so our destructor read a FRESH zeroed block: the
  sweep found no arenas and every worker's arenas stayed registered for
  good (test_blaise_mem_mt failed three tests on arm64).  The static build's
  no-op key seam meant its worker sweep never ran at all. }
function _ThreadAtExit(Fn, Arg: Pointer): Int32;
  external name '_BlaiseThreadAtExit';
function _libc_cxa_atexit(Fn, Arg, DsoHandle: Pointer): Int32;
  external name '__cxa_atexit';

{ OS-specific MAP_ANONYMOUS value, provided by the linked platform layout
  unit (rtl.platform.layout.<os>).  Linux = $20, FreeBSD = $1000.  A flat
  function rather than a GPlatformLayout virtual call because the allocator
  runs before the platform layer is initialised. }
function  _MapAnonFlag: Int32; external name '_MapAnonFlag';

const
  PROT_READ       = 1;
  PROT_WRITE      = 2;
  MAP_PRIVATE     = 2;
  MAP_FAILED_VAL  = -1;

  PAGE_SIZE       = 4096;
  ARENA_SIZE      = 65536;
  LARGE_THRESHOLD = 2048;
  HEADER_SIZE     = 16;
  LARGE_HEADER    = 32;
  LARGE_CACHE_MAX = 32;
  { The cache is for the churn of middling blocks (strings and arrays that
    grow).  A bigger block is unmapped when it is freed: mapping it again
    costs little beside filling it, and a cache of 32 window-sized buffers
    per thread kept hundreds of megabytes resident. }
  LARGE_CACHE_BLOCK_MAX = 1024 * 1024;
  { Bytes of mappings one thread's cache may keep. }
  LARGE_CACHE_BYTES_MAX = 4 * 1024 * 1024;

{ CROSS-LAYOUT INVARIANT (concurrent-allocator-design.adoc, §Data
  structures): IsLarge and GetAllocSize classify a block by reading Flags
  through the SMALL layout at Ptr - HEADER_SIZE, regardless of the block
  kind.  This works only because both layouts place Flags at the same
  distance from the user pointer:

    small: Ptr - 16 + 4  = Ptr - 12
    large: Ptr - 32 + 20 = Ptr - 12

  New fields must therefore be appended AFTER Flags in both records;
  reordering either silently breaks every free.  The invariant is pinned
  by Test_FlagsOffset_Invariant in test_blaise_mem.pas. }

type
  PArena = ^TArena;

  PBlockHeader = ^TBlockHeader;
  TBlockHeader = record
    AllocSize: Int32;
    Flags:     Int32;
    Arena:     PArena;   { owning arena — the cross-thread routing key }
  end;

  PLargeHeader = ^TLargeHeader;
  TLargeHeader = record
    TotalMapped: Int64;
    AllocSize:   Int64;    { a large block may exceed 2 GiB }
    Pad:         Int32;  { keeps Flags at Ptr - 12 (the invariant above) }
    Flags:       Int32;
    OwnerTid:    Int64;  { allocating thread's tid (MyTid).  LargeFreeMem
                           caches on a local free and munmaps on a
                           foreign one (concurrent-allocator-design.adoc,
                           §The large-block remote path, option 2) }
  end;

  PFreeNode = ^TFreeNode;
  TFreeNode = record
    Next: PFreeNode;
  end;

  { One managed threadvar's teardown record, emitted by the compiler in the
    declaring module's data: Next links the process-wide list, Fini is the
    variable's finaliser, Registered is set once the node is on the list.
    The compiler writes this layout -- keep it in step with the backends'
    EmitThreadVarNode. }
  PThreadVarNode = ^TThreadVarNode;
  TThreadVarNode = record
    Next:       PThreadVarNode;
    Fini:       Pointer;
    Registered: Int64;
  end;
  TThreadVarFini = procedure;

  PLargeFreeNode = ^TLargeFreeNode;
  TLargeFreeNode = record
    Next:        PLargeFreeNode;
    TotalMapped: Int64;
  end;

  TArena = record
    Base:     Pointer;
    Offset:   Int32;
    Capacity: Int32;
    Next:     PArena;
    { Migration-safe cross-thread free path (concurrent-allocator-design.adoc).
      OwnerTid identifies the owning thread (0 = abandoned).  It is
      written at creation (before the arena is published), and afterwards
      only under the registry spinlock — abandonment stores 0 via
      _AtomicXchgPtr, adoption CASes 0 -> adopter tid — while the free
      path reads it without the lock (the owner-vs-foreign test).
      RemoteHead is the MPSC remote-free stack head, touched ONLY through
      _AtomicCASPtr (producer push) / _AtomicXchgPtr (owner drain/claim).
      RemoteList links the arena onto the process-global arena registry
      (phase 5), mutated only under the registry spinlock.
      LiveCount is the live-block counter (§Reclamation protocol):
      +1 per allocation from the arena, -1 per LOCAL free, -1 per block
      at DRAIN time (never at remote-push time — decrement-at-drain).
      All mutations go through _AtomicAddInt64; only the current owner
      mutates it, and ownership handoff is serialised by the registry
      lock, so a zero observed by the owner is stable: a remote push
      requires the pusher to hold a live (counted) block. }
    OwnerTid:   Int64;
    RemoteHead: Pointer;
    RemoteList: PArena;
    LiveCount:  Int64;
  end;

  { A foreign-freed block's intrusive node, living in the block's user
    bytes while it waits on an arena's RemoteHead.  SizeClass lets the
    draining owner file it without re-reading the block header.  16 bytes
    with default alignment — fits even the smallest (16-byte) class. }
  PRemoteNode = ^TRemoteNode;
  TRemoteNode = record
    Next:      PRemoteNode;
    SizeClass: Int32;
  end;

const
  FLAG_LARGE = 1;
  FLAG_SMALL = 0;

threadvar
  FreeLists: array[0..7] of PFreeNode;
  ArenaHead: PArena;
  LargeFreeHead: PLargeFreeNode;
  LargeFreeCount: Int;
  LargeFreeBytes: Int64;
  { Cross-thread free path state.  TidAnchor exists only for its per-thread
    TLS address (see MyTid); FreeDrainCounter and DrainCursor implement the
    periodic rotating free-side drain. }
  TidAnchor: Int64;
  FreeDrainCounter: Int;
  DrainCursor: PArena;
{$IFDEF BLAISE_MEMPOISON}
  { poison+quarantine ring (diagnostic) — QRing[QIdx] is the next slot to fill;
    filling an occupied slot first evicts its (older) block to the real free
    path.  Sized QUARANTINE_N. }
  QRing: array[0..255] of Pointer;
  QIdx:  Int;
{$ENDIF}
  { True once this thread's exit hook is registered (_ThreadAtExit). }
  ExitHookArmed: Boolean;

{ Process-global reclamation state (phase 5).  Everything below is
  mutated only while GRegLock is held; GAbandonedCount is additionally
  READ without the lock as the allocation cold path's cheap "is there
  anything to reclaim?" pre-check (a stale read is benign — it only
  skips or wastes one sweep). }
var
  GRegLock: Pointer;           { CAS spinlock word: nil = free }
  GArenaRegistry: PArena;      { all live arenas, linked via RemoteList }
  GAbandonedCount: Int64;      { registered arenas with OwnerTid = 0 }
  GHooksReady: Int;        { main-thread atexit sweep registered once }
  GThreadVarNodes: PThreadVarNode;  { registered threadvar finalisers }
  GLargeMapped: Int64;         { large mappings mapped (atomic; diagnostic) }

{ Registry spinlock — CAS built on the allocator's own atomic leaves,
  deliberately NOT a pthread_mutex, so runtime.mem stays free of libc
  object dependencies (design §Teardown).  All critical sections are
  short, cold-path walks (arena create/abandon/adopt/unmap/probes). }
procedure RegLockAcquire;
begin
  while not _AtomicCASPtr(@GRegLock, nil, @GRegLock) do ;
end;

procedure RegLockRelease;
begin
  _AtomicXchgPtr(@GRegLock, nil);
end;

{ Per-thread identity for the owner-vs-foreign test.  The address of a
  threadvar is unique among live threads (each thread has its own TLS
  block) and never zero, which is all OwnerTid needs.  This deliberately
  deviates from the design doc's pthread_self binding: it costs one leaq
  instead of a libc call, needs no pthread_self shim in the static
  (libc-free) build, and is CPU/OS-invariant. }
function MyTid: Int64;
begin
  Result := Int64(UInt(@TidAnchor));
end;

{ Producer side: push a foreign-freed block onto its owning arena's MPSC
  remote-free stack (Treiber push; one CAS, retried on contention with
  another producer).  lock cmpxchg is a full barrier on x86-64, so the
  node-field stores are published before the new head (release). }
procedure RemoteFreePush(Arena: PArena; Ptr: Pointer; SizeClass: Int);
var
  Node: PRemoteNode;
  OldHead: Pointer;
begin
  Node := PRemoteNode(Ptr);
  Node^.SizeClass := SizeClass;
  repeat
    OldHead := Arena^.RemoteHead;
    Node^.Next := PRemoteNode(OldHead);
  until _AtomicCASPtr(@Arena^.RemoteHead, OldHead, Pointer(Node));
end;

{ Consumer side: the OWNING thread claims the whole remote stack with one
  atomic exchange, then walks the now-private list with no atomics and
  files each block onto its normal freelist.  Only the owner ever drains
  its arenas — the single-consumer guarantee that makes the walk safe. }
procedure DrainRemoteFrees(Arena: PArena);
var
  Claimed, Nxt: PRemoteNode;
  FNode: PFreeNode;
  N: Int64;
begin
  if Arena^.RemoteHead = nil then Exit;
  Claimed := PRemoteNode(_AtomicXchgPtr(@Arena^.RemoteHead, nil));
  N := 0;
  while Claimed <> nil do
  begin
    Nxt := Claimed^.Next;
    FNode := PFreeNode(Claimed);
    FNode^.Next := FreeLists[Claimed^.SizeClass];
    FreeLists[Claimed^.SizeClass] := FNode;
    N := N + 1;
    Claimed := Nxt;
  end;
  { Decrement-at-drain (§Reclamation protocol): the live-block counter
    drops only now that the blocks are filed, never at push time — so
    LiveCount = 0 can never be observed while nodes still sit on the
    remote queue's backing pages. }
  if N <> 0 then
    _AtomicAddInt64(@Arena^.LiveCount, -N);
end;

{ Cold path: drain every arena the calling thread owns.  Used before
  growing the arena list — reclaiming foreign frees can avoid the mmap. }
procedure DrainAllRemoteFrees;
var
  A: PArena;
begin
  A := ArenaHead;
  while A <> nil do
  begin
    DrainRemoteFrees(A);
    A := A^.Next;
  end;
end;

{ Unlink an arena from the global registry.  Caller holds GRegLock. }
procedure RegistryUnlink(Arena: PArena);
var
  R, Prev: PArena;
begin
  Prev := nil;
  R := GArenaRegistry;
  while (R <> nil) and (R <> Arena) do
  begin
    Prev := R;
    R := R^.RemoteList;
  end;
  if R = Arena then
  begin
    if Prev = nil then
      GArenaRegistry := Arena^.RemoteList
    else
      Prev^.RemoteList := Arena^.RemoteList;
  end;
end;

{ The reclamation sweep (§Teardown, §Reclamation protocol).  Walks the
  registry under the spinlock; every abandoned arena is ADOPTED (CAS
  OwnerTid 0 -> caller tid — atomic because the free path reads OwnerTid
  without the lock), its remote queue is claimed and counted, and then:

    * fully free once drained (LiveCount - claimed = 0) — the claimed
      nodes are discarded WITH the mapping: unlink from the registry
      (under the lock, so no other sweep can adopt it) and munmap.
      LiveCount = 0 is stable — a remote push requires the pusher to
      hold a live, counted block, and none remain;
    * still-live blocks — the claimed nodes are filed onto the caller's
      freelists (with the matching counter decrement) and the arena is
      linked into the caller's working set behind the bump head; its
      future foreign frees are routed to the caller as owner.

  Returns the number of arenas unmapped. }
function ReclaimAbandonedSweep: Int;
var
  A, Nxt: PArena;
  Claimed, Node, NodeNext: PRemoteNode;
  FNode: PFreeNode;
  N: Int64;
  Tid: Int64;
begin
  Result := 0;
  Tid := MyTid();
  RegLockAcquire();
  A := GArenaRegistry;
  while A <> nil do
  begin
    Nxt := A^.RemoteList;
    if A^.OwnerTid = 0 then
    begin
      if _AtomicCASPtr(@A^.OwnerTid, nil, Pointer(UInt(Tid))) then
      begin
        GAbandonedCount := GAbandonedCount - 1;
        { Claim and count the remote queue (the adopter is now the
          single consumer). }
        Claimed := PRemoteNode(_AtomicXchgPtr(@A^.RemoteHead, nil));
        N := 0;
        Node := Claimed;
        while Node <> nil do
        begin
          N := N + 1;
          Node := Node^.Next;
        end;
        if A^.LiveCount - N = 0 then
        begin
          { Unmap-when-empty-and-abandoned: unlink first (still under
            the lock), then release the mapping — the claimed nodes'
            bytes live inside it and are discarded with it. }
          RegistryUnlink(A);
          _libc_munmap(A^.Base, Int64(A^.Capacity));
          Inc(Result);
        end
        else
        begin
          if N <> 0 then
            _AtomicAddInt64(@A^.LiveCount, -N);
          Node := Claimed;
          while Node <> nil do
          begin
            NodeNext := Node^.Next;
            FNode := PFreeNode(Node);
            FNode^.Next := FreeLists[Node^.SizeClass];
            FreeLists[Node^.SizeClass] := FNode;
            Node := NodeNext;
          end;
          if ArenaHead = nil then
          begin
            A^.Next := nil;
            ArenaHead := A;
          end
          else
          begin
            A^.Next := ArenaHead^.Next;
            ArenaHead^.Next := A;
          end;
        end;
      end;
    end;
    A := Nxt;
  end;
  RegLockRelease();
end;

{ Unmaps one large block's mapping (in use, or from a cache). }
procedure LargeUnmap(Base: Pointer; Size: Int64);
begin
  _libc_munmap(Base, Size);
  _AtomicAddInt64(@GLargeMapped, -1);
end;

{ Thread-exit sweep: run for a worker thread by its thread-exit hook
  (ThreadExitHook) and for the main thread by the __cxa_atexit handler
  (§Teardown).  Both run ON the owning thread, so its threadvars are
  still valid.  For every arena the thread owns:

    * fully free (after claiming + counting the remote queue) — unlink
      from the registry and munmap right here; no abandonment needed;
    * still-live blocks — RE-PUBLISH the claimed remote chain (a plain
      producer push of the whole chain; the count stays untouched so the
      future adopter's drain performs the decrement), then mark the
      arena abandoned (OwnerTid := 0, atomically — unlocked free-path
      readers).  It stays on the registry for adoption/reclamation.

  The thread's cache of freed large blocks is unmapped too: nothing else
  can reach it once the thread has gone.

  Afterwards the thread's allocator threadvars are reset: freelist
  entries pointing into unmapped or abandoned arenas must not survive.
  Blocks that sat on the local freelists of a NOW-ABANDONED arena lie
  fallow inside it until the arena drains empty and is unmapped —
  internal fragmentation, not a process-footprint leak (design note). }
procedure SweepThisThread;
var
  A, Nxt: PArena;
  Claimed, Node, Tail: PRemoteNode;
  N: Int64;
  OldHead: Pointer;
  I: Int;
  Large, NextLarge: PLargeFreeNode;
begin
  Large := LargeFreeHead;
  while Large <> nil do
  begin
    NextLarge := Large^.Next;
    LargeUnmap(Pointer(Large), Large^.TotalMapped);
    Large := NextLarge;
  end;
  LargeFreeHead := nil;
  LargeFreeCount := 0;
  LargeFreeBytes := 0;
  if ArenaHead <> nil then
  begin
    RegLockAcquire();
    A := ArenaHead;
    while A <> nil do
    begin
      Nxt := A^.Next;
      Claimed := PRemoteNode(_AtomicXchgPtr(@A^.RemoteHead, nil));
      N := 0;
      Tail := nil;
      Node := Claimed;
      while Node <> nil do
      begin
        N := N + 1;
        Tail := Node;
        Node := Node^.Next;
      end;
      if A^.LiveCount - N = 0 then
      begin
        RegistryUnlink(A);
        _libc_munmap(A^.Base, Int64(A^.Capacity));
      end
      else
      begin
        if Claimed <> nil then
        begin
          { Push the claimed chain back for the adopter (Treiber push of
            a whole chain; concurrent pushes may land above it). }
          repeat
            OldHead := A^.RemoteHead;
            Tail^.Next := PRemoteNode(OldHead);
          until _AtomicCASPtr(@A^.RemoteHead, OldHead, Pointer(Claimed));
        end;
        _AtomicXchgPtr(@A^.OwnerTid, nil);
        GAbandonedCount := GAbandonedCount + 1;
      end;
      A := Nxt;
    end;
    RegLockRelease();
  end;
  ArenaHead := nil;
  DrainCursor := nil;
  for I := 0 to 7 do
    FreeLists[I] := nil;
end;

{ Run every registered threadvar finaliser on the calling thread: each
  releases that thread's copy of one managed threadvar and nils it, so a
  second run is a no-op.  The list head is read under the registry lock (it
  orders the node's Next/Fini stores before this load); nodes are never
  unlinked, so the walk itself needs no lock. }
procedure _ThreadVarsRelease;
var
  N: PThreadVarNode;
  F: TThreadVarFini;
begin
  RegLockAcquire();
  N := GThreadVarNodes;
  RegLockRelease();
  while N <> nil do
  begin
    F := TThreadVarFini(N^.Fini);
    F();
    N := N^.Next;
  end;
end;

{ The per-thread exit hook (_ThreadAtExit) and the main thread's atexit
  handler.  Threadvars go first: releasing them runs destructors that may
  still allocate and free, and the sweep must see the result.  Signatures
  match void (*)(void *). }
procedure ThreadExitHook(Arg: Pointer);
begin
  _ThreadVarsRelease();
  SweepThisThread();
end;

procedure MemAtExitSweep(Arg: Pointer);
begin
  SweepThisThread();
end;

{ Arm the exit hooks: once per process, register the main thread's atexit
  sweep; once per thread, register ThreadExitHook to run when the thread
  exits (§Teardown — "Why a thread-exit hook exists, and how").  Called from
  AllocArena (the arena-creation cold path) and from _ThreadVarArm.  The flag
  is set first: registering may itself allocate. }
procedure EnsureExitHooks;
begin
  if ExitHookArmed then Exit;
  ExitHookArmed := True;
  RegLockAcquire();
  if GHooksReady = 0 then
  begin
    _libc_cxa_atexit(Pointer(@MemAtExitSweep), nil, nil);
    GHooksReady := 1;
  end;
  RegLockRelease();
  _ThreadAtExit(Pointer(@ThreadExitHook), nil);
end;

{ Called on entry to every routine that touches a managed threadvar, with
  that variable's node: puts the node on the process-wide list (once) and
  makes sure this thread's exit hook will run.  The unlocked Registered
  read is only a fast path; the decision is re-made under the lock. }
procedure _ThreadVarArm(Node: Pointer);
var
  N: PThreadVarNode;
begin
  N := PThreadVarNode(Node);
  if N^.Registered = 0 then
  begin
    RegLockAcquire();
    if N^.Registered = 0 then
    begin
      N^.Next := GThreadVarNodes;
      GThreadVarNodes := N;
      N^.Registered := 1;
    end;
    RegLockRelease();
  end;
  EnsureExitHooks();
end;

function MapFailed(P: Pointer): Boolean;
begin
  Result := (P = nil) or (UInt(P) = UInt(MAP_FAILED_VAL));
end;

function PageRound(Size: Int64): Int64;
begin
  Result := (Size + Int64(PAGE_SIZE - 1)) and Int64($FFFFFFFFFFFFF000);
end;

function MmapAlloc(Size: Int64): Pointer;
begin
  Size := PageRound(Size);
  Result := _libc_mmap(nil, Size,
    PROT_READ or PROT_WRITE,
    MAP_PRIVATE or _MapAnonFlag(),
    -1, 0);
  if MapFailed(Result) then
    Result := nil;
end;

function SizeClassIndex(Size: Int): Int;
begin
  if Size <= 16 then begin Result := 0; Exit end;
  if Size <= 32 then begin Result := 1; Exit end;
  if Size <= 64 then begin Result := 2; Exit end;
  if Size <= 128 then begin Result := 3; Exit end;
  if Size <= 256 then begin Result := 4; Exit end;
  if Size <= 512 then begin Result := 5; Exit end;
  if Size <= 1024 then begin Result := 6; Exit end;
  Result := 7;
end;

function SizeClassBytes(Index: Int): Int;
begin
  case Index of
    0: Result := 16;
    1: Result := 32;
    2: Result := 64;
    3: Result := 128;
    4: Result := 256;
    5: Result := 512;
    6: Result := 1024;
  else
    Result := 2048;
  end;
end;

function RoundUpToClass(Size: Int): Int;
begin
  Result := SizeClassBytes(SizeClassIndex(Size));
end;

function AllocArena: PArena;
var
  Base: Pointer;
  A: PArena;
begin
  Base := MmapAlloc(Int64(ARENA_SIZE));
  if Base = nil then
  begin
    Exit(nil);
  end;
  A := PArena(Base);
  A^.Base := Base;
  A^.Offset := SizeOf(TArena);
  A^.Capacity := ARENA_SIZE;
  A^.Next := ArenaHead;
  A^.OwnerTid := MyTid();
  A^.RemoteHead := nil;
  A^.RemoteList := nil;
  A^.LiveCount := 0;
  ArenaHead := A;
  { Publish on the global registry (phase 5) — fully initialised first,
    so a registry walker never sees a half-built arena. }
  RegLockAcquire();
  A^.RemoteList := GArenaRegistry;
  GArenaRegistry := A;
  RegLockRelease();
  EnsureExitHooks();
  Result := A;
end;

function ArenaAlloc(Size: Int): Pointer;
var
  A: PArena;
  BlockSize, Needed: Int;
  Hdr: PBlockHeader;
  Node: PFreeNode;
  Idx: Int;
begin
  BlockSize := RoundUpToClass(Size);
  Needed := HEADER_SIZE + BlockSize;

  A := ArenaHead;
  if (A <> nil) and (A^.Offset + Needed <= A^.Capacity) then
  begin
    Hdr := Pointer(UInt(A^.Base) + UInt(A^.Offset));
    Hdr^.AllocSize := Size;
    Hdr^.Flags := FLAG_SMALL;
    Hdr^.Arena := A;
    A^.Offset := A^.Offset + Needed;
    _AtomicAddInt64(@A^.LiveCount, 1);
    Exit(Pointer(UInt(Hdr) + HEADER_SIZE));
  end;

  { Head arena exhausted (cold path).  Drain every owned arena's remote
    queue first — a foreign-freed block of the needed class avoids the
    mmap entirely.  If abandoned arenas exist (dead workers), run the
    reclamation sweep too: adoption may recycle a whole arena instead of
    mapping fresh (§Teardown — adoption).  The GAbandonedCount pre-check
    keeps this branch a single load for every program without worker
    churn. }
  DrainAllRemoteFrees();
  if GAbandonedCount <> 0 then
    ReclaimAbandonedSweep();
  Idx := SizeClassIndex(Size);
  Node := FreeLists[Idx];
  if Node <> nil then
  begin
    FreeLists[Idx] := Node^.Next;
    Hdr := PBlockHeader(Pointer(UInt(Node) - HEADER_SIZE));
    Hdr^.AllocSize := Size;
{$IFDEF BLAISE_MEMDEBUG}
    Hdr^.Flags := FLAG_SMALL;   { block is live again — clear the freed marker }
{$ENDIF}
    A := Hdr^.Arena;
    _AtomicAddInt64(@A^.LiveCount, 1);
    Exit(Pointer(Node));
  end;

  A := AllocArena();
  if A = nil then
  begin
    Exit(nil);
  end;
  Hdr := Pointer(UInt(A^.Base) + UInt(A^.Offset));
  Hdr^.AllocSize := Size;
  Hdr^.Flags := FLAG_SMALL;
  Hdr^.Arena := A;
  A^.Offset := A^.Offset + Needed;
  _AtomicAddInt64(@A^.LiveCount, 1);
  Result := Pointer(UInt(Hdr) + HEADER_SIZE);
end;

function SmallGetMem(Size: Int): Pointer;
var
  Idx: Int;
  Node: PFreeNode;
  Hdr: PBlockHeader;
  A: PArena;
begin
  Idx := SizeClassIndex(Size);

  Node := FreeLists[Idx];
  if (Node = nil) and (ArenaHead <> nil)
     and (ArenaHead^.RemoteHead <> nil) then
  begin
    { Empty freelist: drain the head arena's remote queue first — a
      foreign free of this class satisfies the request without growing
      the arena.  The nil check above keeps the non-fiber fast path at
      one load + not-taken branch. }
    DrainRemoteFrees(ArenaHead);
    Node := FreeLists[Idx];
  end;
  if Node <> nil then
  begin
    FreeLists[Idx] := Node^.Next;
    Hdr := PBlockHeader(Pointer(UInt(Node) - HEADER_SIZE));
    Hdr^.AllocSize := Size;
{$IFDEF BLAISE_MEMDEBUG}
    Hdr^.Flags := FLAG_SMALL;   { block is live again — clear the freed marker }
{$ENDIF}
    A := Hdr^.Arena;
    _AtomicAddInt64(@A^.LiveCount, 1);
    Exit(Pointer(Node));
  end;

  Result := ArenaAlloc(Size);
end;

procedure SmallFreeMem(Ptr: Pointer);
var
  Hdr: PBlockHeader;
  Idx: Int;
  Node: PFreeNode;
  Arena: PArena;
{$IFDEF BLAISE_MEMPOISON}
  QPtr: Pointer;
{$ENDIF}
begin
  Hdr := PBlockHeader(Pointer(UInt(Ptr) - HEADER_SIZE));
{$IFDEF BLAISE_MEMDEBUG}
  if Hdr^.Flags = FREED_MARK then
  begin
    _libc_write(2, PChar('blaise memdebug: DOUBLE FREE of small block'#10), 43);
    _libc_abort();
  end;
  Hdr^.Flags := FREED_MARK;
{$ENDIF}
{$IFDEF BLAISE_MEMPOISON}
  { Poison this block's payload with 0xAA and quarantine it: swap it into the
    ring's current slot, and continue the real free with whatever OLDER block
    that slot held (nil on a cold slot → nothing more to free this call).  The
    poisoned block is thus NOT reusable for QUARANTINE_N frees, so a stale read
    of an over-released string sees 0xAAAAAAAA and faults near the culprit. }
  _libc_memset(Ptr, $AA, Hdr^.AllocSize);
  QPtr := QRing[QIdx];
  QRing[QIdx] := Ptr;
  QIdx := QIdx + 1;
  if QIdx >= QUARANTINE_N then QIdx := 0;
  if QPtr = nil then Exit;            { ring not yet full — defer this free }
  Ptr := QPtr;                        { free the evicted (oldest) block instead }
  Hdr := PBlockHeader(Pointer(UInt(Ptr) - HEADER_SIZE));
{$ENDIF}
  Idx := SizeClassIndex(Hdr^.AllocSize);
  Arena := Hdr^.Arena;

  if Arena^.OwnerTid = MyTid() then
  begin
    { LOCAL fast path — the freelist push is unchanged; the live-block
      counter decrement (phase 5, decrement-at-drain protocol: a LOCAL
      free decrements immediately, a remote push does not) is the one
      atomic the reclamation accounting costs this path. }
    Node := PFreeNode(Ptr);
    Node^.Next := FreeLists[Idx];
    FreeLists[Idx] := Node;
    _AtomicAddInt64(@Arena^.LiveCount, -1);
    { Periodic rotating drain: every 64th local free, drain ONE arena,
      walking ArenaHead -> Next and wrapping, so foreign frees to
      non-head arenas cannot starve regardless of allocation rate. }
    Inc(FreeDrainCounter);
    if (FreeDrainCounter and 63) = 0 then
    begin
      if DrainCursor = nil then
        DrainCursor := ArenaHead;
      if DrainCursor <> nil then
      begin
        DrainRemoteFrees(DrainCursor);
        DrainCursor := DrainCursor^.Next;
      end;
    end;
  end
  else
    { FOREIGN path: the block belongs to another thread's arena — route
      it back via the arena's MPSC remote-free queue; never touch this
      thread's freelists. }
    RemoteFreePush(Arena, Ptr, Idx);
end;

function LargeGetMem(Size: Int64): Pointer;
var
  Total: Int64;
  Base: Pointer;
  Hdr: PLargeHeader;
  Node: PLargeFreeNode;
  Needed, CachedSize: Int64;
begin
  Needed := PageRound(Int64(LARGE_HEADER) + Int64(Size));

  Node := LargeFreeHead;
  if Node <> nil then
  begin
    CachedSize := Node^.TotalMapped;
    LargeFreeHead := Node^.Next;
    Dec(LargeFreeCount);
    LargeFreeBytes := LargeFreeBytes - CachedSize;
    if CachedSize >= Needed then
    begin
      Hdr := PLargeHeader(Pointer(Node));
      Hdr^.TotalMapped := CachedSize;
      Hdr^.AllocSize := Size;
      Hdr^.Flags := FLAG_LARGE;
      Hdr^.OwnerTid := MyTid();
      Exit(Pointer(UInt(Hdr) + LARGE_HEADER));
    end;
    { Cached block too small — free it and fall through to a fresh mmap. }
    LargeUnmap(Pointer(Node), CachedSize);
  end;

  Total := Needed;
  Base := MmapAlloc(Total);
  if Base = nil then
  begin
    Exit(nil);
  end;
  _AtomicAddInt64(@GLargeMapped, 1);
  Hdr := PLargeHeader(Base);
  Hdr^.TotalMapped := Total;
  Hdr^.AllocSize := Size;
  Hdr^.Flags := FLAG_LARGE;
  Hdr^.OwnerTid := MyTid();
  Result := Pointer(UInt(Base) + LARGE_HEADER);
end;

procedure LargeFreeMem(Ptr: Pointer);
var
  Hdr: PLargeHeader;
  Node: PLargeFreeNode;
begin
  Hdr := PLargeHeader(Pointer(UInt(Ptr) - LARGE_HEADER));
  { Foreign free: a large block is its own private mapping, so any
    thread can munmap it directly — the design's option 2 (§The
    large-block remote path).  Only a LOCAL free may cache the block;
    otherwise a mapping allocated by thread A would sit on thread B's
    threadvar LIFO cache and be handed out from there. }
  if Hdr^.OwnerTid <> MyTid() then
  begin
    LargeUnmap(Pointer(Hdr), Hdr^.TotalMapped);
    Exit;
  end;
  if (LargeFreeCount < LARGE_CACHE_MAX) and (Hdr^.TotalMapped <= LARGE_CACHE_BLOCK_MAX)
    and (LargeFreeBytes + Hdr^.TotalMapped <= LARGE_CACHE_BYTES_MAX) then
  begin
    { The cache is this thread's: its exit hook must run to unmap it, also
      in a thread that has made no small allocation. }
    EnsureExitHooks();
    Node := PLargeFreeNode(Pointer(Hdr));
    Node^.TotalMapped := Hdr^.TotalMapped;
    Node^.Next := LargeFreeHead;
    LargeFreeHead := Node;
    Inc(LargeFreeCount);
    LargeFreeBytes := LargeFreeBytes + Node^.TotalMapped;
  end
  else
    LargeUnmap(Pointer(Hdr), Hdr^.TotalMapped);
end;

function IsLarge(Ptr: Pointer): Boolean;
var
  Hdr: PBlockHeader;
begin
  Hdr := PBlockHeader(Pointer(UInt(Ptr) - HEADER_SIZE));
  Result := Hdr^.Flags = FLAG_LARGE;
end;

function GetAllocSize(Ptr: Pointer): Int64;
var
  SmallHdr: PBlockHeader;
  LargeHdr: PLargeHeader;
begin
  SmallHdr := PBlockHeader(Pointer(UInt(Ptr) - HEADER_SIZE));
  if SmallHdr^.Flags = FLAG_LARGE then
  begin
    LargeHdr := PLargeHeader(Pointer(UInt(Ptr) - LARGE_HEADER));
    Result := LargeHdr^.AllocSize;
  end
  else
    Result := SmallHdr^.AllocSize;
end;

{ ------------------------------------------------------------------ }
{ Phase-5 maintenance / diagnostic API (see interface comments)        }
{ ------------------------------------------------------------------ }

function _MemArenaCount: Int32;
var
  A: PArena;
begin
  Result := 0;
  RegLockAcquire();
  A := GArenaRegistry;
  while A <> nil do
  begin
    Inc(Result);
    A := A^.RemoteList;
  end;
  RegLockRelease();
end;

function _MemLargeMappingCount: Int64;
begin
  Result := _AtomicAddInt64(@GLargeMapped, 0);
end;

function _MemAbandonedArenaCount: Int32;
var
  A: PArena;
begin
  Result := 0;
  RegLockAcquire();
  A := GArenaRegistry;
  while A <> nil do
  begin
    if A^.OwnerTid = 0 then
      Inc(Result);
    A := A^.RemoteList;
  end;
  RegLockRelease();
end;

function _MemArenaLiveBlocks(Ptr: Pointer): Int64;
var
  Hdr: PBlockHeader;
  A: PArena;
begin
  Hdr := PBlockHeader(Pointer(UInt(Ptr) - HEADER_SIZE));
  A := Hdr^.Arena;
  Result := A^.LiveCount;
end;

procedure _MemDrainRemoteFrees;
begin
  DrainAllRemoteFrees();
end;

function _MemReclaimAbandoned: Int32;
begin
  Result := ReclaimAbandonedSweep();
end;

{ runtime.exc: raises EOutOfMemory, or runtime error 203; never returns }
procedure _OutOfMemory; external name '_OutOfMemory';

{ ------------------------------------------------------------------ }
{ Public API                                                           }
{ ------------------------------------------------------------------ }

{$IFDEF BLAISE_MEMFAULT}
var
  GRefuseSkip, GRefuseCount, GRefuseMin: Int64;

procedure _MemRefuse(ASkip, ACount, AMinSize: Int64);
begin
  GRefuseSkip := ASkip;
  GRefuseCount := ACount;
  GRefuseMin := AMinSize;
end;
{$ENDIF}

function _BlaiseTryGetMem(Size: Int64): Pointer;
begin
  if Size <= 0 then
  begin
    Exit(nil);
  end;
{$IFDEF BLAISE_MEMFAULT}
  if (GRefuseCount > 0) and (Size >= GRefuseMin) then
  begin
    if GRefuseSkip > 0 then
      GRefuseSkip := GRefuseSkip - 1
    else
    begin
      GRefuseCount := GRefuseCount - 1;
      Exit(nil);
    end;
  end;
{$ENDIF}
  if Size > LARGE_THRESHOLD then
    Result := LargeGetMem(Size)
  else
    Result := SmallGetMem(Size);
end;

function _BlaiseGetMem(Size: Int64): Pointer;
begin
  Result := _BlaiseTryGetMem(Size);
  { A nil here was written through by the caller, or left an empty string
    or array behind (BUG-20261222-silent-out-of-memory) }
  if (Result = nil) and (Size > 0) then
    _OutOfMemory();
end;

procedure _BlaiseMove(Src, Dst: Pointer; N: Int64);
begin
  if (N > 0) and (Src <> Dst) then
    _libc_memmove(Dst, Src, N);
end;

procedure _BlaiseFillByte(Dst: Pointer; N: Int64; Value: Int32);
begin
  if N > 0 then
    _libc_memset(Dst, Value and $FF, N);
end;

procedure _BlaiseFreeMem(Ptr: Pointer);
begin
  if Ptr = nil then Exit;
  if IsLarge(Ptr) then
    LargeFreeMem(Ptr)
  else
    SmallFreeMem(Ptr);
end;

function _BlaiseReallocMem(Ptr: Pointer; NewSize: Int64): Pointer;
var
  OldSize, CopySize: Int64;
  Hdr: PBlockHeader;
  LHdr: PLargeHeader;
  OldMapped, NewMapped, Reserve: Int64;
begin
  if Ptr = nil then
  begin
    Exit(_BlaiseGetMem(NewSize));
  end;
  if NewSize <= 0 then
  begin
    _BlaiseFreeMem(Ptr);
    Exit(nil);
  end;
  OldSize := GetAllocSize(Ptr);
  if (not IsLarge(Ptr)) and (NewSize <= LARGE_THRESHOLD) then
  begin
    if RoundUpToClass(NewSize) = RoundUpToClass(OldSize) then
    begin
      Hdr := PBlockHeader(Pointer(UInt(Ptr) - HEADER_SIZE));
      Hdr^.AllocSize := NewSize;
      Exit(Ptr);
    end;
  end;
  if IsLarge(Ptr) and (NewSize > LARGE_THRESHOLD) then
  begin
    LHdr := PLargeHeader(Pointer(UInt(Ptr) - LARGE_HEADER));
    OldMapped := LHdr^.TotalMapped;
    NewMapped := PageRound(Int64(LARGE_HEADER) + Int64(NewSize));
    { Fits the mapping -- a grow into the headroom below, or a shrink that
      keeps at least half of it: resize in place.  A deeper shrink falls
      through and copies, so the surplus pages go back. }
    if (NewMapped <= OldMapped) and (NewMapped * 2 >= OldMapped) then
    begin
      LHdr^.AllocSize := NewSize;
      Exit(Ptr);
    end;
    { Fall through to the alloc-copy-free path below. }
  end;
  { A grow that must move reserves geometric headroom (half again the old
    size) once the block is large, so repeated small grows -- an append
    loop on a dynamic array -- move the block O(log n) times rather than
    on every call.  AllocSize still records exactly NewSize. }
  Reserve := NewSize;
  if (NewSize > OldSize) and (NewSize > LARGE_THRESHOLD) and
     (Reserve < OldSize + OldSize div 2) then
    Reserve := OldSize + OldSize div 2;
  Result := _BlaiseTryGetMem(Reserve);
  if (Result = nil) and (Reserve <> NewSize) then
  begin
    { the headroom refused: the size asked for may still be had }
    Reserve := NewSize;
    Result := _BlaiseTryGetMem(Reserve);
  end;
  if Result = nil then
  begin
    { A shrink never fails: the block is kept, as large as it was, so that
      a caller that released the elements it cut off keeps a consistent
      block (BUG-20261223-refused-allocation-under-lock).  A large block
      records the new size, as the shrink in place above does. }
    if NewSize < OldSize then
    begin
      if IsLarge(Ptr) then
      begin
        LHdr := PLargeHeader(Pointer(UInt(Ptr) - LARGE_HEADER));
        LHdr^.AllocSize := NewSize;
      end;
      Exit(Ptr);
    end;
    _OutOfMemory();
  end;
  if Reserve <> NewSize then
  begin
    LHdr := PLargeHeader(Pointer(UInt(Result) - LARGE_HEADER));
    LHdr^.AllocSize := NewSize;
  end;
  if OldSize < NewSize then
    CopySize := OldSize
  else
    CopySize := NewSize;
  _libc_memcpy(Result, Ptr, CopySize);
  _BlaiseFreeMem(Ptr);
end;

end.
