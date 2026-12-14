{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Sync.Atomics - atomic integers and pointers with C11 memory ordering.

  Each atomic type is a record wrapping one private, naturally aligned field.
  Every operation is a method that takes a memory order, moSeqCst when it is
  left out:

    var
      Pins: TAtomicInt32;
      Head: TAtomicPointer;
      Old: Pointer;
    ...
    Pins.FetchAdd(1, moAcqRel);
    if Pins.Load(moAcquire) = 0 then ...
    Old := Head.Load(moRelaxed);
    while not Head.CompareExchange(Old, New, moRelease, moRelaxed) do ;
    AtomicFence(moSeqCst);

  The orders have their C11 meaning (ISO/IEC 9899:2018, 7.17.3):

    moRelaxed  atomicity only; no ordering of other memory accesses
    moAcquire  no later access moves before this load
    moRelease  no earlier access moves after this store
    moAcqRel   both, for a read-modify-write
    moSeqCst   acquire and release, plus a single total order of every
               moSeqCst operation in the program

  Orders each operation accepts (C11 7.17.7):

    Load                    moRelaxed, moAcquire, moSeqCst
    Store                   moRelaxed, moRelease, moSeqCst
    Exchange, Fetch*        every order
    CompareExchange         success: every order; failure: moRelaxed,
                            moAcquire or moSeqCst, and no stronger than
                            the success order
    AtomicFence             every order (moRelaxed is a no-op)

  An order an operation does not accept raises EInvalidMemoryOrder.  C11
  leaves such a call undefined; Blaise reports it rather than silently
  strengthening the order, because a Load(moRelease) is almost always a
  mistake (a store was meant, or the wrong variable), and a program that
  relied on silent strengthening would behave differently once ported to
  C, C++ or Rust.

  Alignment.  Every operation needs its field naturally aligned (4 bytes for
  the 32-bit types, 8 for the others).  A variable, a class field or a field
  of an ordinary record is aligned already; a field of a PACKED record, or a
  record placed at an arbitrary address through a pointer, may not be.
  A misaligned atomic faults on arm64 and is a slow, bus-locking split lock
  on x86-64, so each operation checks the address and raises
  EMisalignedAtomic instead.

  Copying.  Assigning one atomic record to another (A := B), passing one by
  value, or returning one from a function copies the field with an ordinary
  load and store: the copy itself is NOT an atomic operation.  Read with
  Load and write with Store.  An atomic record must be shared through its
  address (a global, a class field, a var parameter), since a method called
  on a copy changes only the copy.

  Implementation.  The operations are calls to small assembler routines, one
  per operation, width and order, so the compiler never keeps a value in a
  register across an atomic operation, nor moves a memory access across one:
  a call is opaque to it.  docs/atomics-design.adoc gives the instruction
  each operation and order lowers to on x86-64 and arm64. }

unit Sync.Atomics;

interface

uses
  SysUtils;

type
  { C11 memory orders (memory_order_relaxed ... memory_order_seq_cst).
    memory_order_consume is omitted: compilers implement it as acquire. }
  TMemoryOrder = (moRelaxed, moAcquire, moRelease, moAcqRel, moSeqCst);

  { Base class of the errors this unit raises. }
  EAtomicError = class(Exception);

  { An operation was given a memory order it does not accept. }
  EInvalidMemoryOrder = class(EAtomicError);

  { An atomic operation was applied to a field that is not naturally aligned. }
  EMisalignedAtomic = class(EAtomicError);

  TAtomicInt32 = record
  private
    FValue: Int32;
  public
    { Atomically read the value.  AOrder: moRelaxed, moAcquire or moSeqCst;
      moRelease and moAcqRel raise EInvalidMemoryOrder. }
    function Load(AOrder: TMemoryOrder = moSeqCst): Int32;
    { Atomically write AValue.  AOrder: moRelaxed, moRelease or moSeqCst;
      moAcquire and moAcqRel raise EInvalidMemoryOrder. }
    procedure Store(AValue: Int32; AOrder: TMemoryOrder = moSeqCst);
    { Atomically replace the value with AValue and return the previous
      value.  Every order is accepted. }
    function Exchange(AValue: Int32; AOrder: TMemoryOrder = moSeqCst): Int32;
    { Strong compare-and-exchange (C11 atomic_compare_exchange_strong_explicit).
      If the value equals AExpected, store ADesired with ordering ASuccess and
      return True.  Otherwise return False and set AExpected to the value
      observed, read with ordering AFailure.  AFailure may be neither moRelease
      nor moAcqRel, nor stronger than ASuccess (moRelaxed < moAcquire <
      moSeqCst, where moAcquire is weaker than moAcqRel and moSeqCst only);
      an invalid pair raises EInvalidMemoryOrder.  Never fails spuriously. }
    function CompareExchange(var AExpected: Int32; ADesired: Int32;
      ASuccess, AFailure: TMemoryOrder): Boolean; overload;
    { CompareExchange with the failure order derived from AOrder, as in C++:
      moAcqRel fails with moAcquire, moRelease with moRelaxed, and every other
      order fails with itself. }
    function CompareExchange(var AExpected: Int32; ADesired: Int32;
      AOrder: TMemoryOrder = moSeqCst): Boolean; overload;
    { Atomically add ADelta (wrapping on overflow) and return the previous
      value.  Every order is accepted. }
    function FetchAdd(ADelta: Int32; AOrder: TMemoryOrder = moSeqCst): Int32;
    { Atomically subtract ADelta (wrapping on overflow) and return the
      previous value.  Every order is accepted. }
    function FetchSub(ADelta: Int32; AOrder: TMemoryOrder = moSeqCst): Int32;
    { Atomically replace the value with (old and AMask) and return the
      previous value.  Every order is accepted. }
    function FetchAnd(AMask: Int32; AOrder: TMemoryOrder = moSeqCst): Int32;
    { Atomically replace the value with (old or AMask) and return the
      previous value.  Every order is accepted. }
    function FetchOr(AMask: Int32; AOrder: TMemoryOrder = moSeqCst): Int32;
    { Atomically replace the value with (old xor AMask) and return the
      previous value.  Every order is accepted. }
    function FetchXor(AMask: Int32; AOrder: TMemoryOrder = moSeqCst): Int32;
  end;

  TAtomicUInt32 = record
  private
    FValue: UInt32;
  public
    { Atomically read the value.  AOrder: moRelaxed, moAcquire or moSeqCst;
      moRelease and moAcqRel raise EInvalidMemoryOrder. }
    function Load(AOrder: TMemoryOrder = moSeqCst): UInt32;
    { Atomically write AValue.  AOrder: moRelaxed, moRelease or moSeqCst;
      moAcquire and moAcqRel raise EInvalidMemoryOrder. }
    procedure Store(AValue: UInt32; AOrder: TMemoryOrder = moSeqCst);
    { Atomically replace the value with AValue and return the previous
      value.  Every order is accepted. }
    function Exchange(AValue: UInt32; AOrder: TMemoryOrder = moSeqCst): UInt32;
    { Strong compare-and-exchange (C11 atomic_compare_exchange_strong_explicit).
      If the value equals AExpected, store ADesired with ordering ASuccess and
      return True.  Otherwise return False and set AExpected to the value
      observed, read with ordering AFailure.  AFailure may be neither moRelease
      nor moAcqRel, nor stronger than ASuccess (moRelaxed < moAcquire <
      moSeqCst, where moAcquire is weaker than moAcqRel and moSeqCst only);
      an invalid pair raises EInvalidMemoryOrder.  Never fails spuriously. }
    function CompareExchange(var AExpected: UInt32; ADesired: UInt32;
      ASuccess, AFailure: TMemoryOrder): Boolean; overload;
    { CompareExchange with the failure order derived from AOrder, as in C++:
      moAcqRel fails with moAcquire, moRelease with moRelaxed, and every other
      order fails with itself. }
    function CompareExchange(var AExpected: UInt32; ADesired: UInt32;
      AOrder: TMemoryOrder = moSeqCst): Boolean; overload;
    { Atomically add ADelta (wrapping on overflow) and return the previous
      value.  Every order is accepted. }
    function FetchAdd(ADelta: UInt32; AOrder: TMemoryOrder = moSeqCst): UInt32;
    { Atomically subtract ADelta (wrapping on overflow) and return the
      previous value.  Every order is accepted. }
    function FetchSub(ADelta: UInt32; AOrder: TMemoryOrder = moSeqCst): UInt32;
    { Atomically replace the value with (old and AMask) and return the
      previous value.  Every order is accepted. }
    function FetchAnd(AMask: UInt32; AOrder: TMemoryOrder = moSeqCst): UInt32;
    { Atomically replace the value with (old or AMask) and return the
      previous value.  Every order is accepted. }
    function FetchOr(AMask: UInt32; AOrder: TMemoryOrder = moSeqCst): UInt32;
    { Atomically replace the value with (old xor AMask) and return the
      previous value.  Every order is accepted. }
    function FetchXor(AMask: UInt32; AOrder: TMemoryOrder = moSeqCst): UInt32;
  end;

  TAtomicInt64 = record
  private
    FValue: Int64;
  public
    { Atomically read the value.  AOrder: moRelaxed, moAcquire or moSeqCst;
      moRelease and moAcqRel raise EInvalidMemoryOrder. }
    function Load(AOrder: TMemoryOrder = moSeqCst): Int64;
    { Atomically write AValue.  AOrder: moRelaxed, moRelease or moSeqCst;
      moAcquire and moAcqRel raise EInvalidMemoryOrder. }
    procedure Store(AValue: Int64; AOrder: TMemoryOrder = moSeqCst);
    { Atomically replace the value with AValue and return the previous
      value.  Every order is accepted. }
    function Exchange(AValue: Int64; AOrder: TMemoryOrder = moSeqCst): Int64;
    { Strong compare-and-exchange (C11 atomic_compare_exchange_strong_explicit).
      If the value equals AExpected, store ADesired with ordering ASuccess and
      return True.  Otherwise return False and set AExpected to the value
      observed, read with ordering AFailure.  AFailure may be neither moRelease
      nor moAcqRel, nor stronger than ASuccess (moRelaxed < moAcquire <
      moSeqCst, where moAcquire is weaker than moAcqRel and moSeqCst only);
      an invalid pair raises EInvalidMemoryOrder.  Never fails spuriously. }
    function CompareExchange(var AExpected: Int64; ADesired: Int64;
      ASuccess, AFailure: TMemoryOrder): Boolean; overload;
    { CompareExchange with the failure order derived from AOrder, as in C++:
      moAcqRel fails with moAcquire, moRelease with moRelaxed, and every other
      order fails with itself. }
    function CompareExchange(var AExpected: Int64; ADesired: Int64;
      AOrder: TMemoryOrder = moSeqCst): Boolean; overload;
    { Atomically add ADelta (wrapping on overflow) and return the previous
      value.  Every order is accepted. }
    function FetchAdd(ADelta: Int64; AOrder: TMemoryOrder = moSeqCst): Int64;
    { Atomically subtract ADelta (wrapping on overflow) and return the
      previous value.  Every order is accepted. }
    function FetchSub(ADelta: Int64; AOrder: TMemoryOrder = moSeqCst): Int64;
    { Atomically replace the value with (old and AMask) and return the
      previous value.  Every order is accepted. }
    function FetchAnd(AMask: Int64; AOrder: TMemoryOrder = moSeqCst): Int64;
    { Atomically replace the value with (old or AMask) and return the
      previous value.  Every order is accepted. }
    function FetchOr(AMask: Int64; AOrder: TMemoryOrder = moSeqCst): Int64;
    { Atomically replace the value with (old xor AMask) and return the
      previous value.  Every order is accepted. }
    function FetchXor(AMask: Int64; AOrder: TMemoryOrder = moSeqCst): Int64;
  end;

  TAtomicUInt64 = record
  private
    FValue: UInt64;
  public
    { Atomically read the value.  AOrder: moRelaxed, moAcquire or moSeqCst;
      moRelease and moAcqRel raise EInvalidMemoryOrder. }
    function Load(AOrder: TMemoryOrder = moSeqCst): UInt64;
    { Atomically write AValue.  AOrder: moRelaxed, moRelease or moSeqCst;
      moAcquire and moAcqRel raise EInvalidMemoryOrder. }
    procedure Store(AValue: UInt64; AOrder: TMemoryOrder = moSeqCst);
    { Atomically replace the value with AValue and return the previous
      value.  Every order is accepted. }
    function Exchange(AValue: UInt64; AOrder: TMemoryOrder = moSeqCst): UInt64;
    { Strong compare-and-exchange (C11 atomic_compare_exchange_strong_explicit).
      If the value equals AExpected, store ADesired with ordering ASuccess and
      return True.  Otherwise return False and set AExpected to the value
      observed, read with ordering AFailure.  AFailure may be neither moRelease
      nor moAcqRel, nor stronger than ASuccess (moRelaxed < moAcquire <
      moSeqCst, where moAcquire is weaker than moAcqRel and moSeqCst only);
      an invalid pair raises EInvalidMemoryOrder.  Never fails spuriously. }
    function CompareExchange(var AExpected: UInt64; ADesired: UInt64;
      ASuccess, AFailure: TMemoryOrder): Boolean; overload;
    { CompareExchange with the failure order derived from AOrder, as in C++:
      moAcqRel fails with moAcquire, moRelease with moRelaxed, and every other
      order fails with itself. }
    function CompareExchange(var AExpected: UInt64; ADesired: UInt64;
      AOrder: TMemoryOrder = moSeqCst): Boolean; overload;
    { Atomically add ADelta (wrapping on overflow) and return the previous
      value.  Every order is accepted. }
    function FetchAdd(ADelta: UInt64; AOrder: TMemoryOrder = moSeqCst): UInt64;
    { Atomically subtract ADelta (wrapping on overflow) and return the
      previous value.  Every order is accepted. }
    function FetchSub(ADelta: UInt64; AOrder: TMemoryOrder = moSeqCst): UInt64;
    { Atomically replace the value with (old and AMask) and return the
      previous value.  Every order is accepted. }
    function FetchAnd(AMask: UInt64; AOrder: TMemoryOrder = moSeqCst): UInt64;
    { Atomically replace the value with (old or AMask) and return the
      previous value.  Every order is accepted. }
    function FetchOr(AMask: UInt64; AOrder: TMemoryOrder = moSeqCst): UInt64;
    { Atomically replace the value with (old xor AMask) and return the
      previous value.  Every order is accepted. }
    function FetchXor(AMask: UInt64; AOrder: TMemoryOrder = moSeqCst): UInt64;
  end;

  TAtomicPointer = record
  private
    FValue: Pointer;
  public
    { Atomically read the value.  AOrder: moRelaxed, moAcquire or moSeqCst;
      moRelease and moAcqRel raise EInvalidMemoryOrder. }
    function Load(AOrder: TMemoryOrder = moSeqCst): Pointer;
    { Atomically write AValue.  AOrder: moRelaxed, moRelease or moSeqCst;
      moAcquire and moAcqRel raise EInvalidMemoryOrder. }
    procedure Store(AValue: Pointer; AOrder: TMemoryOrder = moSeqCst);
    { Atomically replace the value with AValue and return the previous
      value.  Every order is accepted. }
    function Exchange(AValue: Pointer; AOrder: TMemoryOrder = moSeqCst): Pointer;
    { Strong compare-and-exchange (C11 atomic_compare_exchange_strong_explicit).
      If the value equals AExpected, store ADesired with ordering ASuccess and
      return True.  Otherwise return False and set AExpected to the value
      observed, read with ordering AFailure.  AFailure may be neither moRelease
      nor moAcqRel, nor stronger than ASuccess (moRelaxed < moAcquire <
      moSeqCst, where moAcquire is weaker than moAcqRel and moSeqCst only);
      an invalid pair raises EInvalidMemoryOrder.  Never fails spuriously. }
    function CompareExchange(var AExpected: Pointer; ADesired: Pointer;
      ASuccess, AFailure: TMemoryOrder): Boolean; overload;
    { CompareExchange with the failure order derived from AOrder, as in C++:
      moAcqRel fails with moAcquire, moRelease with moRelaxed, and every other
      order fails with itself. }
    function CompareExchange(var AExpected: Pointer; ADesired: Pointer;
      AOrder: TMemoryOrder = moSeqCst): Boolean; overload;
    { Atomically add ADelta BYTES to the address (not elements of a pointed-to
      type) and return the previous address.  Every order is accepted. }
    function FetchAdd(ADelta: Int64; AOrder: TMemoryOrder = moSeqCst): Pointer;
    { Atomically subtract ADelta BYTES from the address and return the
      previous address.  Every order is accepted. }
    function FetchSub(ADelta: Int64; AOrder: TMemoryOrder = moSeqCst): Pointer;
    { Atomically replace the address bits (for tagged pointers) with (old and AMask) and return the
      previous address.  Every order is accepted. }
    function FetchAnd(AMask: UInt64; AOrder: TMemoryOrder = moSeqCst): Pointer;
    { Atomically replace the address bits (for tagged pointers) with (old or AMask) and return the
      previous address.  Every order is accepted. }
    function FetchOr(AMask: UInt64; AOrder: TMemoryOrder = moSeqCst): Pointer;
    { Atomically replace the address bits (for tagged pointers) with (old xor AMask) and return the
      previous address.  Every order is accepted. }
    function FetchXor(AMask: UInt64; AOrder: TMemoryOrder = moSeqCst): Pointer;
  end;

{ A memory fence (C11 atomic_thread_fence).  moRelaxed does nothing;
  moAcquire orders earlier loads before later loads and stores; moRelease
  orders earlier loads and stores before later stores; moAcqRel does both;
  moSeqCst also takes part in the single total order of moSeqCst operations
  (the only fence that orders an earlier store before a later load). }
procedure AtomicFence(AOrder: TMemoryOrder = moSeqCst);

{ A compiler-only fence (C11 atomic_signal_fence): it stops the compiler
  moving memory accesses across it but emits no instruction, so it orders
  accesses only with respect to a signal handler on the same thread.  Every
  order is accepted. }
procedure AtomicSignalFence(AOrder: TMemoryOrder = moSeqCst);

implementation

const
  OrderNames: array[TMemoryOrder] of string = ('moRelaxed', 'moAcquire',
    'moRelease', 'moAcqRel', 'moSeqCst');

{ The raises live in their own routines so the operations themselves hold no
  string temporaries and need no exception frame. }
procedure RaiseInvalidOrder(const AOp: string; AOrder: TMemoryOrder);
begin
  raise EInvalidMemoryOrder.Create(Format('%s does not accept the memory order %s',
    [AOp, OrderNames[AOrder]]));
end;

procedure RaiseInvalidCasOrders(ASuccess, AFailure: TMemoryOrder);
begin
  raise EInvalidMemoryOrder.Create(Format(
    'CompareExchange does not accept the failure order %s with the success order %s',
    [OrderNames[AFailure], OrderNames[ASuccess]]));
end;

procedure RaiseMisaligned(P: Pointer);
begin
  raise EMisalignedAtomic.Create(Format(
    'atomic operation on a misaligned address $%x', [UInt(P)]));
end;

{ C11 7.17.7.4: the failure order may be neither release nor acq_rel, and no
  stronger than the success order. }
function CasOrdersValid(ASuccess, AFailure: TMemoryOrder): Boolean;
begin
  case AFailure of
    moRelaxed: Result := True;
    moAcquire: Result := (ASuccess = moAcquire) or (ASuccess = moAcqRel) or
      (ASuccess = moSeqCst);
    moSeqCst: Result := ASuccess = moSeqCst;
  else
    Result := False;
  end;
end;

(* The assembler routines.  One per operation, width and order: the Pascal
   methods below choose one by the order.  On arm64 the read-modify-write
   instructions are the ARMv8.1 LSE forms, whose suffix gives the order:
   none for relaxed, A for acquire, L for release, AL for acq_rel and
   seq_cst.  On x86-64 every locked instruction is already a full barrier, so
   the variants of one operation share their body.  Both ISAs use the
   internal (System V on x86-64, also on Windows; AAPCS64) convention:
   P in rdi / x0, the value in rsi / x1, the third argument in rdx / x2. *)

{$IFDEF CPUARM64}

function AtLoad32_Rlx(P: Pointer): Int32; assembler; nostackframe;
asm
    ldr w0, [x0]
    ret
end;

function AtLoad32_Acq(P: Pointer): Int32; assembler; nostackframe;
asm
    ldar w0, [x0]
    ret
end;

procedure AtStore32_Rlx(P: Pointer; V: Int32); assembler; nostackframe;
asm
    str w1, [x0]
    ret
end;

procedure AtStore32_Rel(P: Pointer; V: Int32); assembler; nostackframe;
asm
    stlr w1, [x0]
    ret
end;

procedure AtStore32_Sc(P: Pointer; V: Int32); assembler; nostackframe;
asm
    stlr w1, [x0]
    ret
end;

function AtXchg32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    swp w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtAdd32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldadd w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtSub32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    neg w1, w1
    ldadd w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtAnd32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    mvn w1, w1
    ldclr w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtOr32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldset w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtXor32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldeor w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtCas32_Rlx(P: Pointer; PExpected: Pointer; ADesired: Int32): Boolean; assembler; nostackframe;
asm
    ldr w9, [x1]
    mov w10, w9
    cas w10, w2, [x0]
    str w10, [x1]
    cmp w10, w9
    cset w0, eq
    ret
end;

function AtXchg32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    swpa w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtAdd32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldadda w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtSub32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    neg w1, w1
    ldadda w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtAnd32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    mvn w1, w1
    ldclra w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtOr32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldseta w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtXor32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldeora w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtCas32_Acq(P: Pointer; PExpected: Pointer; ADesired: Int32): Boolean; assembler; nostackframe;
asm
    ldr w9, [x1]
    mov w10, w9
    casa w10, w2, [x0]
    str w10, [x1]
    cmp w10, w9
    cset w0, eq
    ret
end;

function AtXchg32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    swpl w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtAdd32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldaddl w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtSub32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    neg w1, w1
    ldaddl w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtAnd32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    mvn w1, w1
    ldclrl w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtOr32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldsetl w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtXor32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldeorl w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtCas32_Rel(P: Pointer; PExpected: Pointer; ADesired: Int32): Boolean; assembler; nostackframe;
asm
    ldr w9, [x1]
    mov w10, w9
    casl w10, w2, [x0]
    str w10, [x1]
    cmp w10, w9
    cset w0, eq
    ret
end;

function AtXchg32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    swpal w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtAdd32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldaddal w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtSub32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    neg w1, w1
    ldaddal w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtAnd32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    mvn w1, w1
    ldclral w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtOr32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldsetal w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtXor32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    ldeoral w1, w9, [x0]
    mov w0, w9
    ret
end;

function AtCas32_AL(P: Pointer; PExpected: Pointer; ADesired: Int32): Boolean; assembler; nostackframe;
asm
    ldr w9, [x1]
    mov w10, w9
    casal w10, w2, [x0]
    str w10, [x1]
    cmp w10, w9
    cset w0, eq
    ret
end;

function AtLoad64_Rlx(P: Pointer): Int64; assembler; nostackframe;
asm
    ldr x0, [x0]
    ret
end;

function AtLoad64_Acq(P: Pointer): Int64; assembler; nostackframe;
asm
    ldar x0, [x0]
    ret
end;

procedure AtStore64_Rlx(P: Pointer; V: Int64); assembler; nostackframe;
asm
    str x1, [x0]
    ret
end;

procedure AtStore64_Rel(P: Pointer; V: Int64); assembler; nostackframe;
asm
    stlr x1, [x0]
    ret
end;

procedure AtStore64_Sc(P: Pointer; V: Int64); assembler; nostackframe;
asm
    stlr x1, [x0]
    ret
end;

function AtXchg64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    swp x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtAdd64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldadd x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtSub64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    neg x1, x1
    ldadd x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtAnd64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    mvn x1, x1
    ldclr x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtOr64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldset x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtXor64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldeor x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtCas64_Rlx(P: Pointer; PExpected: Pointer; ADesired: Int64): Boolean; assembler; nostackframe;
asm
    ldr x9, [x1]
    mov x10, x9
    cas x10, x2, [x0]
    str x10, [x1]
    cmp x10, x9
    cset w0, eq
    ret
end;

function AtXchg64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    swpa x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtAdd64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldadda x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtSub64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    neg x1, x1
    ldadda x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtAnd64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    mvn x1, x1
    ldclra x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtOr64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldseta x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtXor64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldeora x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtCas64_Acq(P: Pointer; PExpected: Pointer; ADesired: Int64): Boolean; assembler; nostackframe;
asm
    ldr x9, [x1]
    mov x10, x9
    casa x10, x2, [x0]
    str x10, [x1]
    cmp x10, x9
    cset w0, eq
    ret
end;

function AtXchg64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    swpl x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtAdd64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldaddl x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtSub64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    neg x1, x1
    ldaddl x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtAnd64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    mvn x1, x1
    ldclrl x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtOr64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldsetl x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtXor64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldeorl x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtCas64_Rel(P: Pointer; PExpected: Pointer; ADesired: Int64): Boolean; assembler; nostackframe;
asm
    ldr x9, [x1]
    mov x10, x9
    casl x10, x2, [x0]
    str x10, [x1]
    cmp x10, x9
    cset w0, eq
    ret
end;

function AtXchg64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    swpal x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtAdd64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldaddal x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtSub64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    neg x1, x1
    ldaddal x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtAnd64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    mvn x1, x1
    ldclral x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtOr64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldsetal x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtXor64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    ldeoral x1, x9, [x0]
    mov x0, x9
    ret
end;

function AtCas64_AL(P: Pointer; PExpected: Pointer; ADesired: Int64): Boolean; assembler; nostackframe;
asm
    ldr x9, [x1]
    mov x10, x9
    casal x10, x2, [x0]
    str x10, [x1]
    cmp x10, x9
    cset w0, eq
    ret
end;

procedure AtFence_Acq; assembler; nostackframe;
asm
    dmb ishld
    ret
end;

procedure AtFence_Rel; assembler; nostackframe;
asm
    dmb ish
    ret
end;

procedure AtFence_Sc; assembler; nostackframe;
asm
    dmb ish
    ret
end;

procedure AtFence_None; assembler; nostackframe;
asm
    ret
end;

{$ELSE}

function AtLoad32_Rlx(P: Pointer): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
    ret
end;

function AtLoad32_Acq(P: Pointer): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
    ret
end;

procedure AtStore32_Rlx(P: Pointer; V: Int32); assembler; nostackframe;
asm
    movl %esi, (%rdi)
    ret
end;

procedure AtStore32_Rel(P: Pointer; V: Int32); assembler; nostackframe;
asm
    movl %esi, (%rdi)
    ret
end;

procedure AtStore32_Sc(P: Pointer; V: Int32); assembler; nostackframe;
asm
    xchgl %esi, (%rdi)
    ret
end;

function AtXchg32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    xchgl %esi, (%rdi)
    movl %esi, %eax
    ret
end;

function AtAdd32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl %esi, %eax
    lock xaddl %eax, (%rdi)
    ret
end;

function AtSub32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    negl %esi
    movl %esi, %eax
    lock xaddl %eax, (%rdi)
    ret
end;

function AtAnd32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_and32_rlx:
    movl %eax, %ecx
    andl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_and32_rlx
    ret
end;

function AtOr32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_or32_rlx:
    movl %eax, %ecx
    orl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_or32_rlx
    ret
end;

function AtXor32_Rlx(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_xor32_rlx:
    movl %eax, %ecx
    xorl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_xor32_rlx
    ret
end;

function AtCas32_Rlx(P: Pointer; PExpected: Pointer; ADesired: Int32): Boolean; assembler; nostackframe;
asm
    movl (%rsi), %eax
    lock cmpxchgl %edx, (%rdi)
    movl %eax, (%rsi)
    sete %al
    movzbl %al, %eax
    ret
end;

function AtXchg32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    xchgl %esi, (%rdi)
    movl %esi, %eax
    ret
end;

function AtAdd32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl %esi, %eax
    lock xaddl %eax, (%rdi)
    ret
end;

function AtSub32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    negl %esi
    movl %esi, %eax
    lock xaddl %eax, (%rdi)
    ret
end;

function AtAnd32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_and32_acq:
    movl %eax, %ecx
    andl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_and32_acq
    ret
end;

function AtOr32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_or32_acq:
    movl %eax, %ecx
    orl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_or32_acq
    ret
end;

function AtXor32_Acq(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_xor32_acq:
    movl %eax, %ecx
    xorl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_xor32_acq
    ret
end;

function AtCas32_Acq(P: Pointer; PExpected: Pointer; ADesired: Int32): Boolean; assembler; nostackframe;
asm
    movl (%rsi), %eax
    lock cmpxchgl %edx, (%rdi)
    movl %eax, (%rsi)
    sete %al
    movzbl %al, %eax
    ret
end;

function AtXchg32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    xchgl %esi, (%rdi)
    movl %esi, %eax
    ret
end;

function AtAdd32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl %esi, %eax
    lock xaddl %eax, (%rdi)
    ret
end;

function AtSub32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    negl %esi
    movl %esi, %eax
    lock xaddl %eax, (%rdi)
    ret
end;

function AtAnd32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_and32_rel:
    movl %eax, %ecx
    andl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_and32_rel
    ret
end;

function AtOr32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_or32_rel:
    movl %eax, %ecx
    orl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_or32_rel
    ret
end;

function AtXor32_Rel(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_xor32_rel:
    movl %eax, %ecx
    xorl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_xor32_rel
    ret
end;

function AtCas32_Rel(P: Pointer; PExpected: Pointer; ADesired: Int32): Boolean; assembler; nostackframe;
asm
    movl (%rsi), %eax
    lock cmpxchgl %edx, (%rdi)
    movl %eax, (%rsi)
    sete %al
    movzbl %al, %eax
    ret
end;

function AtXchg32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    xchgl %esi, (%rdi)
    movl %esi, %eax
    ret
end;

function AtAdd32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl %esi, %eax
    lock xaddl %eax, (%rdi)
    ret
end;

function AtSub32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    negl %esi
    movl %esi, %eax
    lock xaddl %eax, (%rdi)
    ret
end;

function AtAnd32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_and32_al:
    movl %eax, %ecx
    andl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_and32_al
    ret
end;

function AtOr32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_or32_al:
    movl %eax, %ecx
    orl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_or32_al
    ret
end;

function AtXor32_AL(P: Pointer; V: Int32): Int32; assembler; nostackframe;
asm
    movl (%rdi), %eax
.Lsync_atomics_xor32_al:
    movl %eax, %ecx
    xorl %esi, %ecx
    lock cmpxchgl %ecx, (%rdi)
    jne .Lsync_atomics_xor32_al
    ret
end;

function AtCas32_AL(P: Pointer; PExpected: Pointer; ADesired: Int32): Boolean; assembler; nostackframe;
asm
    movl (%rsi), %eax
    lock cmpxchgl %edx, (%rdi)
    movl %eax, (%rsi)
    sete %al
    movzbl %al, %eax
    ret
end;

function AtLoad64_Rlx(P: Pointer): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
    ret
end;

function AtLoad64_Acq(P: Pointer): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
    ret
end;

procedure AtStore64_Rlx(P: Pointer; V: Int64); assembler; nostackframe;
asm
    movq %rsi, (%rdi)
    ret
end;

procedure AtStore64_Rel(P: Pointer; V: Int64); assembler; nostackframe;
asm
    movq %rsi, (%rdi)
    ret
end;

procedure AtStore64_Sc(P: Pointer; V: Int64); assembler; nostackframe;
asm
    xchgq %rsi, (%rdi)
    ret
end;

function AtXchg64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    xchgq %rsi, (%rdi)
    movq %rsi, %rax
    ret
end;

function AtAdd64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq %rsi, %rax
    lock xaddq %rax, (%rdi)
    ret
end;

function AtSub64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    negq %rsi
    movq %rsi, %rax
    lock xaddq %rax, (%rdi)
    ret
end;

function AtAnd64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_and64_rlx:
    movq %rax, %rcx
    andq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_and64_rlx
    ret
end;

function AtOr64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_or64_rlx:
    movq %rax, %rcx
    orq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_or64_rlx
    ret
end;

function AtXor64_Rlx(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_xor64_rlx:
    movq %rax, %rcx
    xorq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_xor64_rlx
    ret
end;

function AtCas64_Rlx(P: Pointer; PExpected: Pointer; ADesired: Int64): Boolean; assembler; nostackframe;
asm
    movq (%rsi), %rax
    lock cmpxchgq %rdx, (%rdi)
    movq %rax, (%rsi)
    sete %al
    movzbl %al, %eax
    ret
end;

function AtXchg64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    xchgq %rsi, (%rdi)
    movq %rsi, %rax
    ret
end;

function AtAdd64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq %rsi, %rax
    lock xaddq %rax, (%rdi)
    ret
end;

function AtSub64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    negq %rsi
    movq %rsi, %rax
    lock xaddq %rax, (%rdi)
    ret
end;

function AtAnd64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_and64_acq:
    movq %rax, %rcx
    andq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_and64_acq
    ret
end;

function AtOr64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_or64_acq:
    movq %rax, %rcx
    orq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_or64_acq
    ret
end;

function AtXor64_Acq(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_xor64_acq:
    movq %rax, %rcx
    xorq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_xor64_acq
    ret
end;

function AtCas64_Acq(P: Pointer; PExpected: Pointer; ADesired: Int64): Boolean; assembler; nostackframe;
asm
    movq (%rsi), %rax
    lock cmpxchgq %rdx, (%rdi)
    movq %rax, (%rsi)
    sete %al
    movzbl %al, %eax
    ret
end;

function AtXchg64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    xchgq %rsi, (%rdi)
    movq %rsi, %rax
    ret
end;

function AtAdd64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq %rsi, %rax
    lock xaddq %rax, (%rdi)
    ret
end;

function AtSub64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    negq %rsi
    movq %rsi, %rax
    lock xaddq %rax, (%rdi)
    ret
end;

function AtAnd64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_and64_rel:
    movq %rax, %rcx
    andq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_and64_rel
    ret
end;

function AtOr64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_or64_rel:
    movq %rax, %rcx
    orq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_or64_rel
    ret
end;

function AtXor64_Rel(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_xor64_rel:
    movq %rax, %rcx
    xorq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_xor64_rel
    ret
end;

function AtCas64_Rel(P: Pointer; PExpected: Pointer; ADesired: Int64): Boolean; assembler; nostackframe;
asm
    movq (%rsi), %rax
    lock cmpxchgq %rdx, (%rdi)
    movq %rax, (%rsi)
    sete %al
    movzbl %al, %eax
    ret
end;

function AtXchg64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    xchgq %rsi, (%rdi)
    movq %rsi, %rax
    ret
end;

function AtAdd64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq %rsi, %rax
    lock xaddq %rax, (%rdi)
    ret
end;

function AtSub64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    negq %rsi
    movq %rsi, %rax
    lock xaddq %rax, (%rdi)
    ret
end;

function AtAnd64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_and64_al:
    movq %rax, %rcx
    andq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_and64_al
    ret
end;

function AtOr64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_or64_al:
    movq %rax, %rcx
    orq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_or64_al
    ret
end;

function AtXor64_AL(P: Pointer; V: Int64): Int64; assembler; nostackframe;
asm
    movq (%rdi), %rax
.Lsync_atomics_xor64_al:
    movq %rax, %rcx
    xorq %rsi, %rcx
    lock cmpxchgq %rcx, (%rdi)
    jne .Lsync_atomics_xor64_al
    ret
end;

function AtCas64_AL(P: Pointer; PExpected: Pointer; ADesired: Int64): Boolean; assembler; nostackframe;
asm
    movq (%rsi), %rax
    lock cmpxchgq %rdx, (%rdi)
    movq %rax, (%rsi)
    sete %al
    movzbl %al, %eax
    ret
end;

procedure AtFence_Acq; assembler; nostackframe;
asm
    ret
end;

procedure AtFence_Rel; assembler; nostackframe;
asm
    ret
end;

procedure AtFence_Sc; assembler; nostackframe;
asm
    mfence
    ret
end;

procedure AtFence_None; assembler; nostackframe;
asm
    ret
end;

{$ENDIF}

{ TAtomicInt32 }

function TAtomicInt32.Load(AOrder: TMemoryOrder): Int32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtLoad32_Rlx(@Self.FValue);
    moAcquire, moSeqCst: Result := AtLoad32_Acq(@Self.FValue);
  else
    RaiseInvalidOrder('Load', AOrder);
  end;
end;

procedure TAtomicInt32.Store(AValue: Int32; AOrder: TMemoryOrder);
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: AtStore32_Rlx(@Self.FValue, AValue);
    moRelease: AtStore32_Rel(@Self.FValue, AValue);
    moSeqCst: AtStore32_Sc(@Self.FValue, AValue);
  else
    RaiseInvalidOrder('Store', AOrder);
  end;
end;

function TAtomicInt32.Exchange(AValue: Int32; AOrder: TMemoryOrder): Int32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtXchg32_Rlx(@Self.FValue, AValue);
    moAcquire: Result := AtXchg32_Acq(@Self.FValue, AValue);
    moRelease: Result := AtXchg32_Rel(@Self.FValue, AValue);
  else
    Result := AtXchg32_AL(@Self.FValue, AValue);
  end;
end;

function TAtomicInt32.CompareExchange(var AExpected: Int32; ADesired: Int32;
  ASuccess, AFailure: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  if not CasOrdersValid(ASuccess, AFailure) then
    RaiseInvalidCasOrders(ASuccess, AFailure);
  case ASuccess of
    moRelaxed: Result := AtCas32_Rlx(@Self.FValue, @AExpected, ADesired);
    moAcquire: Result := AtCas32_Acq(@Self.FValue, @AExpected, ADesired);
    moRelease: Result := AtCas32_Rel(@Self.FValue, @AExpected, ADesired);
  else
    Result := AtCas32_AL(@Self.FValue, @AExpected, ADesired);
  end;
end;

function TAtomicInt32.CompareExchange(var AExpected: Int32; ADesired: Int32;
  AOrder: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtCas32_Rlx(@Self.FValue, @AExpected, ADesired);
    moAcquire: Result := AtCas32_Acq(@Self.FValue, @AExpected, ADesired);
    moRelease: Result := AtCas32_Rel(@Self.FValue, @AExpected, ADesired);
  else
    Result := AtCas32_AL(@Self.FValue, @AExpected, ADesired);
  end;
end;

function TAtomicInt32.FetchAdd(ADelta: Int32; AOrder: TMemoryOrder): Int32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtAdd32_Rlx(@Self.FValue, ADelta);
    moAcquire: Result := AtAdd32_Acq(@Self.FValue, ADelta);
    moRelease: Result := AtAdd32_Rel(@Self.FValue, ADelta);
  else
    Result := AtAdd32_AL(@Self.FValue, ADelta);
  end;
end;

function TAtomicInt32.FetchSub(ADelta: Int32; AOrder: TMemoryOrder): Int32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtSub32_Rlx(@Self.FValue, ADelta);
    moAcquire: Result := AtSub32_Acq(@Self.FValue, ADelta);
    moRelease: Result := AtSub32_Rel(@Self.FValue, ADelta);
  else
    Result := AtSub32_AL(@Self.FValue, ADelta);
  end;
end;

function TAtomicInt32.FetchAnd(AMask: Int32; AOrder: TMemoryOrder): Int32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtAnd32_Rlx(@Self.FValue, AMask);
    moAcquire: Result := AtAnd32_Acq(@Self.FValue, AMask);
    moRelease: Result := AtAnd32_Rel(@Self.FValue, AMask);
  else
    Result := AtAnd32_AL(@Self.FValue, AMask);
  end;
end;

function TAtomicInt32.FetchOr(AMask: Int32; AOrder: TMemoryOrder): Int32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtOr32_Rlx(@Self.FValue, AMask);
    moAcquire: Result := AtOr32_Acq(@Self.FValue, AMask);
    moRelease: Result := AtOr32_Rel(@Self.FValue, AMask);
  else
    Result := AtOr32_AL(@Self.FValue, AMask);
  end;
end;

function TAtomicInt32.FetchXor(AMask: Int32; AOrder: TMemoryOrder): Int32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtXor32_Rlx(@Self.FValue, AMask);
    moAcquire: Result := AtXor32_Acq(@Self.FValue, AMask);
    moRelease: Result := AtXor32_Rel(@Self.FValue, AMask);
  else
    Result := AtXor32_AL(@Self.FValue, AMask);
  end;
end;

{ TAtomicUInt32 }

function TAtomicUInt32.Load(AOrder: TMemoryOrder): UInt32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt32(AtLoad32_Rlx(@Self.FValue));
    moAcquire, moSeqCst: Result := UInt32(AtLoad32_Acq(@Self.FValue));
  else
    RaiseInvalidOrder('Load', AOrder);
  end;
end;

procedure TAtomicUInt32.Store(AValue: UInt32; AOrder: TMemoryOrder);
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: AtStore32_Rlx(@Self.FValue, Int32(AValue));
    moRelease: AtStore32_Rel(@Self.FValue, Int32(AValue));
    moSeqCst: AtStore32_Sc(@Self.FValue, Int32(AValue));
  else
    RaiseInvalidOrder('Store', AOrder);
  end;
end;

function TAtomicUInt32.Exchange(AValue: UInt32; AOrder: TMemoryOrder): UInt32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt32(AtXchg32_Rlx(@Self.FValue, Int32(AValue)));
    moAcquire: Result := UInt32(AtXchg32_Acq(@Self.FValue, Int32(AValue)));
    moRelease: Result := UInt32(AtXchg32_Rel(@Self.FValue, Int32(AValue)));
  else
    Result := UInt32(AtXchg32_AL(@Self.FValue, Int32(AValue)));
  end;
end;

function TAtomicUInt32.CompareExchange(var AExpected: UInt32; ADesired: UInt32;
  ASuccess, AFailure: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  if not CasOrdersValid(ASuccess, AFailure) then
    RaiseInvalidCasOrders(ASuccess, AFailure);
  case ASuccess of
    moRelaxed: Result := AtCas32_Rlx(@Self.FValue, @AExpected, Int32(ADesired));
    moAcquire: Result := AtCas32_Acq(@Self.FValue, @AExpected, Int32(ADesired));
    moRelease: Result := AtCas32_Rel(@Self.FValue, @AExpected, Int32(ADesired));
  else
    Result := AtCas32_AL(@Self.FValue, @AExpected, Int32(ADesired));
  end;
end;

function TAtomicUInt32.CompareExchange(var AExpected: UInt32; ADesired: UInt32;
  AOrder: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtCas32_Rlx(@Self.FValue, @AExpected, Int32(ADesired));
    moAcquire: Result := AtCas32_Acq(@Self.FValue, @AExpected, Int32(ADesired));
    moRelease: Result := AtCas32_Rel(@Self.FValue, @AExpected, Int32(ADesired));
  else
    Result := AtCas32_AL(@Self.FValue, @AExpected, Int32(ADesired));
  end;
end;

function TAtomicUInt32.FetchAdd(ADelta: UInt32; AOrder: TMemoryOrder): UInt32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt32(AtAdd32_Rlx(@Self.FValue, Int32(ADelta)));
    moAcquire: Result := UInt32(AtAdd32_Acq(@Self.FValue, Int32(ADelta)));
    moRelease: Result := UInt32(AtAdd32_Rel(@Self.FValue, Int32(ADelta)));
  else
    Result := UInt32(AtAdd32_AL(@Self.FValue, Int32(ADelta)));
  end;
end;

function TAtomicUInt32.FetchSub(ADelta: UInt32; AOrder: TMemoryOrder): UInt32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt32(AtSub32_Rlx(@Self.FValue, Int32(ADelta)));
    moAcquire: Result := UInt32(AtSub32_Acq(@Self.FValue, Int32(ADelta)));
    moRelease: Result := UInt32(AtSub32_Rel(@Self.FValue, Int32(ADelta)));
  else
    Result := UInt32(AtSub32_AL(@Self.FValue, Int32(ADelta)));
  end;
end;

function TAtomicUInt32.FetchAnd(AMask: UInt32; AOrder: TMemoryOrder): UInt32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt32(AtAnd32_Rlx(@Self.FValue, Int32(AMask)));
    moAcquire: Result := UInt32(AtAnd32_Acq(@Self.FValue, Int32(AMask)));
    moRelease: Result := UInt32(AtAnd32_Rel(@Self.FValue, Int32(AMask)));
  else
    Result := UInt32(AtAnd32_AL(@Self.FValue, Int32(AMask)));
  end;
end;

function TAtomicUInt32.FetchOr(AMask: UInt32; AOrder: TMemoryOrder): UInt32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt32(AtOr32_Rlx(@Self.FValue, Int32(AMask)));
    moAcquire: Result := UInt32(AtOr32_Acq(@Self.FValue, Int32(AMask)));
    moRelease: Result := UInt32(AtOr32_Rel(@Self.FValue, Int32(AMask)));
  else
    Result := UInt32(AtOr32_AL(@Self.FValue, Int32(AMask)));
  end;
end;

function TAtomicUInt32.FetchXor(AMask: UInt32; AOrder: TMemoryOrder): UInt32;
begin
  if (UInt(@Self.FValue) and 3) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt32(AtXor32_Rlx(@Self.FValue, Int32(AMask)));
    moAcquire: Result := UInt32(AtXor32_Acq(@Self.FValue, Int32(AMask)));
    moRelease: Result := UInt32(AtXor32_Rel(@Self.FValue, Int32(AMask)));
  else
    Result := UInt32(AtXor32_AL(@Self.FValue, Int32(AMask)));
  end;
end;

{ TAtomicInt64 }

function TAtomicInt64.Load(AOrder: TMemoryOrder): Int64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtLoad64_Rlx(@Self.FValue);
    moAcquire, moSeqCst: Result := AtLoad64_Acq(@Self.FValue);
  else
    RaiseInvalidOrder('Load', AOrder);
  end;
end;

procedure TAtomicInt64.Store(AValue: Int64; AOrder: TMemoryOrder);
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: AtStore64_Rlx(@Self.FValue, AValue);
    moRelease: AtStore64_Rel(@Self.FValue, AValue);
    moSeqCst: AtStore64_Sc(@Self.FValue, AValue);
  else
    RaiseInvalidOrder('Store', AOrder);
  end;
end;

function TAtomicInt64.Exchange(AValue: Int64; AOrder: TMemoryOrder): Int64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtXchg64_Rlx(@Self.FValue, AValue);
    moAcquire: Result := AtXchg64_Acq(@Self.FValue, AValue);
    moRelease: Result := AtXchg64_Rel(@Self.FValue, AValue);
  else
    Result := AtXchg64_AL(@Self.FValue, AValue);
  end;
end;

function TAtomicInt64.CompareExchange(var AExpected: Int64; ADesired: Int64;
  ASuccess, AFailure: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  if not CasOrdersValid(ASuccess, AFailure) then
    RaiseInvalidCasOrders(ASuccess, AFailure);
  case ASuccess of
    moRelaxed: Result := AtCas64_Rlx(@Self.FValue, @AExpected, ADesired);
    moAcquire: Result := AtCas64_Acq(@Self.FValue, @AExpected, ADesired);
    moRelease: Result := AtCas64_Rel(@Self.FValue, @AExpected, ADesired);
  else
    Result := AtCas64_AL(@Self.FValue, @AExpected, ADesired);
  end;
end;

function TAtomicInt64.CompareExchange(var AExpected: Int64; ADesired: Int64;
  AOrder: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtCas64_Rlx(@Self.FValue, @AExpected, ADesired);
    moAcquire: Result := AtCas64_Acq(@Self.FValue, @AExpected, ADesired);
    moRelease: Result := AtCas64_Rel(@Self.FValue, @AExpected, ADesired);
  else
    Result := AtCas64_AL(@Self.FValue, @AExpected, ADesired);
  end;
end;

function TAtomicInt64.FetchAdd(ADelta: Int64; AOrder: TMemoryOrder): Int64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtAdd64_Rlx(@Self.FValue, ADelta);
    moAcquire: Result := AtAdd64_Acq(@Self.FValue, ADelta);
    moRelease: Result := AtAdd64_Rel(@Self.FValue, ADelta);
  else
    Result := AtAdd64_AL(@Self.FValue, ADelta);
  end;
end;

function TAtomicInt64.FetchSub(ADelta: Int64; AOrder: TMemoryOrder): Int64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtSub64_Rlx(@Self.FValue, ADelta);
    moAcquire: Result := AtSub64_Acq(@Self.FValue, ADelta);
    moRelease: Result := AtSub64_Rel(@Self.FValue, ADelta);
  else
    Result := AtSub64_AL(@Self.FValue, ADelta);
  end;
end;

function TAtomicInt64.FetchAnd(AMask: Int64; AOrder: TMemoryOrder): Int64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtAnd64_Rlx(@Self.FValue, AMask);
    moAcquire: Result := AtAnd64_Acq(@Self.FValue, AMask);
    moRelease: Result := AtAnd64_Rel(@Self.FValue, AMask);
  else
    Result := AtAnd64_AL(@Self.FValue, AMask);
  end;
end;

function TAtomicInt64.FetchOr(AMask: Int64; AOrder: TMemoryOrder): Int64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtOr64_Rlx(@Self.FValue, AMask);
    moAcquire: Result := AtOr64_Acq(@Self.FValue, AMask);
    moRelease: Result := AtOr64_Rel(@Self.FValue, AMask);
  else
    Result := AtOr64_AL(@Self.FValue, AMask);
  end;
end;

function TAtomicInt64.FetchXor(AMask: Int64; AOrder: TMemoryOrder): Int64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtXor64_Rlx(@Self.FValue, AMask);
    moAcquire: Result := AtXor64_Acq(@Self.FValue, AMask);
    moRelease: Result := AtXor64_Rel(@Self.FValue, AMask);
  else
    Result := AtXor64_AL(@Self.FValue, AMask);
  end;
end;

{ TAtomicUInt64 }

function TAtomicUInt64.Load(AOrder: TMemoryOrder): UInt64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt64(AtLoad64_Rlx(@Self.FValue));
    moAcquire, moSeqCst: Result := UInt64(AtLoad64_Acq(@Self.FValue));
  else
    RaiseInvalidOrder('Load', AOrder);
  end;
end;

procedure TAtomicUInt64.Store(AValue: UInt64; AOrder: TMemoryOrder);
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: AtStore64_Rlx(@Self.FValue, Int64(AValue));
    moRelease: AtStore64_Rel(@Self.FValue, Int64(AValue));
    moSeqCst: AtStore64_Sc(@Self.FValue, Int64(AValue));
  else
    RaiseInvalidOrder('Store', AOrder);
  end;
end;

function TAtomicUInt64.Exchange(AValue: UInt64; AOrder: TMemoryOrder): UInt64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt64(AtXchg64_Rlx(@Self.FValue, Int64(AValue)));
    moAcquire: Result := UInt64(AtXchg64_Acq(@Self.FValue, Int64(AValue)));
    moRelease: Result := UInt64(AtXchg64_Rel(@Self.FValue, Int64(AValue)));
  else
    Result := UInt64(AtXchg64_AL(@Self.FValue, Int64(AValue)));
  end;
end;

function TAtomicUInt64.CompareExchange(var AExpected: UInt64; ADesired: UInt64;
  ASuccess, AFailure: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  if not CasOrdersValid(ASuccess, AFailure) then
    RaiseInvalidCasOrders(ASuccess, AFailure);
  case ASuccess of
    moRelaxed: Result := AtCas64_Rlx(@Self.FValue, @AExpected, Int64(ADesired));
    moAcquire: Result := AtCas64_Acq(@Self.FValue, @AExpected, Int64(ADesired));
    moRelease: Result := AtCas64_Rel(@Self.FValue, @AExpected, Int64(ADesired));
  else
    Result := AtCas64_AL(@Self.FValue, @AExpected, Int64(ADesired));
  end;
end;

function TAtomicUInt64.CompareExchange(var AExpected: UInt64; ADesired: UInt64;
  AOrder: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtCas64_Rlx(@Self.FValue, @AExpected, Int64(ADesired));
    moAcquire: Result := AtCas64_Acq(@Self.FValue, @AExpected, Int64(ADesired));
    moRelease: Result := AtCas64_Rel(@Self.FValue, @AExpected, Int64(ADesired));
  else
    Result := AtCas64_AL(@Self.FValue, @AExpected, Int64(ADesired));
  end;
end;

function TAtomicUInt64.FetchAdd(ADelta: UInt64; AOrder: TMemoryOrder): UInt64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt64(AtAdd64_Rlx(@Self.FValue, Int64(ADelta)));
    moAcquire: Result := UInt64(AtAdd64_Acq(@Self.FValue, Int64(ADelta)));
    moRelease: Result := UInt64(AtAdd64_Rel(@Self.FValue, Int64(ADelta)));
  else
    Result := UInt64(AtAdd64_AL(@Self.FValue, Int64(ADelta)));
  end;
end;

function TAtomicUInt64.FetchSub(ADelta: UInt64; AOrder: TMemoryOrder): UInt64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt64(AtSub64_Rlx(@Self.FValue, Int64(ADelta)));
    moAcquire: Result := UInt64(AtSub64_Acq(@Self.FValue, Int64(ADelta)));
    moRelease: Result := UInt64(AtSub64_Rel(@Self.FValue, Int64(ADelta)));
  else
    Result := UInt64(AtSub64_AL(@Self.FValue, Int64(ADelta)));
  end;
end;

function TAtomicUInt64.FetchAnd(AMask: UInt64; AOrder: TMemoryOrder): UInt64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt64(AtAnd64_Rlx(@Self.FValue, Int64(AMask)));
    moAcquire: Result := UInt64(AtAnd64_Acq(@Self.FValue, Int64(AMask)));
    moRelease: Result := UInt64(AtAnd64_Rel(@Self.FValue, Int64(AMask)));
  else
    Result := UInt64(AtAnd64_AL(@Self.FValue, Int64(AMask)));
  end;
end;

function TAtomicUInt64.FetchOr(AMask: UInt64; AOrder: TMemoryOrder): UInt64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt64(AtOr64_Rlx(@Self.FValue, Int64(AMask)));
    moAcquire: Result := UInt64(AtOr64_Acq(@Self.FValue, Int64(AMask)));
    moRelease: Result := UInt64(AtOr64_Rel(@Self.FValue, Int64(AMask)));
  else
    Result := UInt64(AtOr64_AL(@Self.FValue, Int64(AMask)));
  end;
end;

function TAtomicUInt64.FetchXor(AMask: UInt64; AOrder: TMemoryOrder): UInt64;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := UInt64(AtXor64_Rlx(@Self.FValue, Int64(AMask)));
    moAcquire: Result := UInt64(AtXor64_Acq(@Self.FValue, Int64(AMask)));
    moRelease: Result := UInt64(AtXor64_Rel(@Self.FValue, Int64(AMask)));
  else
    Result := UInt64(AtXor64_AL(@Self.FValue, Int64(AMask)));
  end;
end;

{ TAtomicPointer }

function TAtomicPointer.Load(AOrder: TMemoryOrder): Pointer;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := Pointer(AtLoad64_Rlx(@Self.FValue));
    moAcquire, moSeqCst: Result := Pointer(AtLoad64_Acq(@Self.FValue));
  else
    RaiseInvalidOrder('Load', AOrder);
  end;
end;

procedure TAtomicPointer.Store(AValue: Pointer; AOrder: TMemoryOrder);
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: AtStore64_Rlx(@Self.FValue, Int64(AValue));
    moRelease: AtStore64_Rel(@Self.FValue, Int64(AValue));
    moSeqCst: AtStore64_Sc(@Self.FValue, Int64(AValue));
  else
    RaiseInvalidOrder('Store', AOrder);
  end;
end;

function TAtomicPointer.Exchange(AValue: Pointer; AOrder: TMemoryOrder): Pointer;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := Pointer(AtXchg64_Rlx(@Self.FValue, Int64(AValue)));
    moAcquire: Result := Pointer(AtXchg64_Acq(@Self.FValue, Int64(AValue)));
    moRelease: Result := Pointer(AtXchg64_Rel(@Self.FValue, Int64(AValue)));
  else
    Result := Pointer(AtXchg64_AL(@Self.FValue, Int64(AValue)));
  end;
end;

function TAtomicPointer.CompareExchange(var AExpected: Pointer; ADesired: Pointer;
  ASuccess, AFailure: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  if not CasOrdersValid(ASuccess, AFailure) then
    RaiseInvalidCasOrders(ASuccess, AFailure);
  case ASuccess of
    moRelaxed: Result := AtCas64_Rlx(@Self.FValue, @AExpected, Int64(ADesired));
    moAcquire: Result := AtCas64_Acq(@Self.FValue, @AExpected, Int64(ADesired));
    moRelease: Result := AtCas64_Rel(@Self.FValue, @AExpected, Int64(ADesired));
  else
    Result := AtCas64_AL(@Self.FValue, @AExpected, Int64(ADesired));
  end;
end;

function TAtomicPointer.CompareExchange(var AExpected: Pointer; ADesired: Pointer;
  AOrder: TMemoryOrder): Boolean;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := AtCas64_Rlx(@Self.FValue, @AExpected, Int64(ADesired));
    moAcquire: Result := AtCas64_Acq(@Self.FValue, @AExpected, Int64(ADesired));
    moRelease: Result := AtCas64_Rel(@Self.FValue, @AExpected, Int64(ADesired));
  else
    Result := AtCas64_AL(@Self.FValue, @AExpected, Int64(ADesired));
  end;
end;

function TAtomicPointer.FetchAdd(ADelta: Int64; AOrder: TMemoryOrder): Pointer;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := Pointer(AtAdd64_Rlx(@Self.FValue, ADelta));
    moAcquire: Result := Pointer(AtAdd64_Acq(@Self.FValue, ADelta));
    moRelease: Result := Pointer(AtAdd64_Rel(@Self.FValue, ADelta));
  else
    Result := Pointer(AtAdd64_AL(@Self.FValue, ADelta));
  end;
end;

function TAtomicPointer.FetchSub(ADelta: Int64; AOrder: TMemoryOrder): Pointer;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := Pointer(AtSub64_Rlx(@Self.FValue, ADelta));
    moAcquire: Result := Pointer(AtSub64_Acq(@Self.FValue, ADelta));
    moRelease: Result := Pointer(AtSub64_Rel(@Self.FValue, ADelta));
  else
    Result := Pointer(AtSub64_AL(@Self.FValue, ADelta));
  end;
end;

function TAtomicPointer.FetchAnd(AMask: UInt64; AOrder: TMemoryOrder): Pointer;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := Pointer(AtAnd64_Rlx(@Self.FValue, Int64(AMask)));
    moAcquire: Result := Pointer(AtAnd64_Acq(@Self.FValue, Int64(AMask)));
    moRelease: Result := Pointer(AtAnd64_Rel(@Self.FValue, Int64(AMask)));
  else
    Result := Pointer(AtAnd64_AL(@Self.FValue, Int64(AMask)));
  end;
end;

function TAtomicPointer.FetchOr(AMask: UInt64; AOrder: TMemoryOrder): Pointer;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := Pointer(AtOr64_Rlx(@Self.FValue, Int64(AMask)));
    moAcquire: Result := Pointer(AtOr64_Acq(@Self.FValue, Int64(AMask)));
    moRelease: Result := Pointer(AtOr64_Rel(@Self.FValue, Int64(AMask)));
  else
    Result := Pointer(AtOr64_AL(@Self.FValue, Int64(AMask)));
  end;
end;

function TAtomicPointer.FetchXor(AMask: UInt64; AOrder: TMemoryOrder): Pointer;
begin
  if (UInt(@Self.FValue) and 7) <> 0 then
    RaiseMisaligned(@Self.FValue);
  case AOrder of
    moRelaxed: Result := Pointer(AtXor64_Rlx(@Self.FValue, Int64(AMask)));
    moAcquire: Result := Pointer(AtXor64_Acq(@Self.FValue, Int64(AMask)));
    moRelease: Result := Pointer(AtXor64_Rel(@Self.FValue, Int64(AMask)));
  else
    Result := Pointer(AtXor64_AL(@Self.FValue, Int64(AMask)));
  end;
end;

procedure AtomicFence(AOrder: TMemoryOrder);
begin
  case AOrder of
    moRelaxed: ;
    moAcquire: AtFence_Acq();
    moRelease, moAcqRel: AtFence_Rel();
  else
    AtFence_Sc();
  end;
end;

procedure AtomicSignalFence(AOrder: TMemoryOrder);
begin
  { The call to an opaque routine is itself the compiler barrier. }
  AtFence_None();
end;

end.
