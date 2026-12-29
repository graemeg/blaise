{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{
  Blaise RTL — ARC management (pure Pascal)

  String layout — data-pointer convention (shared with blaise_str.pas):
    data_ptr - 12  RefCount  (Integer, 4 bytes)
    data_ptr -  8  Length    (Integer, 4 bytes)
    data_ptr -  4  Capacity  (Integer, 4 bytes)
    data_ptr +  0  UTF-8 char data + NUL terminator
    the DATA POINTER is what the variable slot holds

  Class instance layout — same offset convention for ARC header:
    +--[4 bytes]--+--[4 bytes]--+--[8 bytes]--+--[user fields...]--+
    | RefCount    | (padding)   | cleanup ptr | ...                |
    +-------------+-------------+-------------+--------------------+
                                               ^--- user pointer (what Pascal code sees)

  nil = unassigned.  RefCount = -1 = immortal (string literals).

  Thread safety: all refcount changes are atomic (runtime.atomic).  A
  string or dynamic array's decrement returns the previous value, so
  exactly one thread sees the transition to zero and frees the block.  A
  class instance can still be reached through references that do not own
  it, so its last release swaps the count from 1 straight to CLASS_DYING
  with a compare-and-swap (_ClassRelease): the count never rests at 0,
  where a retain and release through such a reference would destroy the
  instance a second time.
}

unit runtime.arc;

interface

type
  { _FieldCleanup_<T>: runs the destructor, unless AFieldsOnly is not 0,
    then releases the managed fields, nil-ing each before its release }
  TFieldCleanupProc = procedure(Self: Pointer; AFieldsOnly: Int64);
  { Signature of the compiler-synthesised attribute factory thunks stored in
    the typeinfo attrs tables — each constructs one attribute instance with
    its declared constructor arguments and returns it. }
  TAttrThunk = function: Pointer;
  PPointer = ^Pointer;
  PInteger = ^Int32;

procedure _StringAddRef(Ptr: Pointer);
procedure _StringRelease(Ptr: Pointer);
{ Give up one reference without freeing the string at zero: an owned result
  becomes the unowned transient every string built-in returns, which the
  consumer retains (or retains and releases when it only reads it).  Returns
  Ptr. }
function _StringDisown(Ptr: Pointer): Pointer;
procedure _DynArrayAddRef(Ptr: Pointer);
procedure _DynArrayRelease(Ptr: Pointer);
{ The unwinder's release of a dynamic array a frame holds. }
procedure _DynArrayUnwind(Ptr: Pointer);
{ Element hooks for dynamic arrays of managed elements.  A hook retains
  (ARetain <> 0) or releases the Count elements starting at Data; the
  array's header records it (see _DynArraySetLengthM in runtime.str) and
  _DynArrayRelease runs it when the last reference goes.  The backends emit
  their own hook for a record / static-array element with managed fields. }
procedure _DynElemsString(Data: Pointer; Count: Int64; ARetain: Int32);
procedure _DynElemsClass(Data: Pointer; Count: Int64; ARetain: Int32);
procedure _DynElemsDynArray(Data: Pointer; Count: Int64; ARetain: Int32);
procedure _DynElemsIntf(Data: Pointer; Count: Int64; ARetain: Int32);
procedure _DynElemsRefEnv(Data: Pointer; Count: Int64; ARetain: Int32);
function  _StringEquals(S1, S2: Pointer): Int32;
function  _StringConcat(S1, S2: Pointer): Pointer;
procedure TObject_Destroy(Self: Pointer);
function  TObject_ToString(Self: Pointer): Pointer;
procedure TObject_AfterConstruction(Self: Pointer);
function  _MethodAddress(Self, Name: Pointer): Pointer;
function  _InheritsFrom(AChild, AParent: Pointer): Boolean;
function  _ClassCreate(TInfo: Pointer): Pointer;
procedure _ClassAddRef(UserPtr: Pointer);
procedure _ClassRelease(UserPtr: Pointer);
{ Completes the destruction of an instance whose destructor raised; the
  unwinder's (runtime.exc, UNW_DYING). }
procedure _ClassAbandon(UserPtr: Pointer);
function  _ClassAlloc(Size: Int64; Cleanup: Pointer): Pointer;
procedure _ClassFree(UserPtr: Pointer);
function  _HasClassAttribute(AClassTI, AAttrTI: Pointer): Boolean;
{ Attribute reification.  The Get* helpers construct a FRESH attribute
  instance on every call by invoking the factory thunk stored next to the
  attribute's typeinfo pointer in the class attrs table (typeinfo slot 7,
  (typeinfo, thunk) pairs) or the method-attrs table (typeinfo slot 8,
  (method name, typeinfo, thunk) triples).  All walk the parent chain.
  AName is a Blaise string (data pointer); matching uses _StringEquals. }
function  _GetClassAttribute(AClassTI, AAttrTI: Pointer): Pointer;
function  _HasMethodAttribute(AClassTI, AName, AAttrTI: Pointer): Boolean;
function  _GetMethodAttribute(AClassTI, AName, AAttrTI: Pointer): Pointer;
function  _MethodAttributeCount(AClassTI, AName: Pointer): Int32;
function  _GetMethodAttributeAt(AClassTI, AName: Pointer; AIndex: Int32): Pointer;
procedure _AbstractMethodError;
procedure _LeakTrackerEnable;
{ A dynamic-array block made (ANew <> 0) or freed (0) by runtime.str other
  than through _DynArrayAddRef / _DynArrayRelease: SetLength, Copy, +,
  Concat, Delete and Insert build rc=1 blocks, and a uniquely owned block
  that SetLength replaces is freed directly. }
procedure _LeakTrackDynArray(Ptr: Pointer; ANew: Int32);
{ As _LeakTrackDynArray, for a string that _StringAppend moved: the old
  address is forgotten (ANew = 0) and the new one tracked (ANew <> 0). }
procedure _LeakTrackString(Ptr: Pointer; ANew: Int32);
procedure _LeakTrackerRegister(UserPtr: Pointer; ClassName: Pointer;
  UnitName: Pointer; Line: Int64);
{ Temporarily suspend / resume the leak tracker.  The tracker's table is a
  global open-addressed map with NO locking; running it while N worker OS
  threads concurrently create/release objects (the multicore fiber scheduler)
  corrupts it.  The scheduler suspends it while N>1 workers run and resumes it
  afterwards.  Suspend returns the previous enabled state so the caller can
  restore exactly (a no-op when the tracker was never enabled, e.g. a non-debug
  build).  Idempotent-safe: Resume(False) leaves it disabled. }
function  _LeakTrackerSuspend: Boolean;
procedure _LeakTrackerResume(APrevEnabled: Boolean);
{ True while the leak tracker is actively recording (used by the multicore
  leak-guard test to prove the tracker is suspended under N workers). }
function  _LeakTrackerIsEnabled: Boolean;
{ Register an at-exit handler.  Uses __cxa_atexit, NOT atexit: glibc's bare
  `atexit` lives only in the static libc_nonshared.a (it is not a dynamic export
  of libc.so.6), so a link that does not pull that archive — as the native
  backend's internal and external linkers do not — leaves `atexit` unresolved at
  load time.  __cxa_atexit is a genuine dynamic libc export and resolves on
  every link path.  Its third argument is the DSO handle; nil registers the
  handler against the main program.  The handler is passed one (ignored) arg. }
function _libc_cxa_atexit(Fn, Arg, DsoHandle: Pointer): Int32;
  external name '__cxa_atexit';

{ Static vars of GENERIC instances (TCnt<Int>.Count).  Every unit that
  instantiates the type carries the slot and a release routine for it, both
  weak, so the linker keeps one of each; the unit's initialization registers
  the pair here.  A slot is registered once however many units register it,
  and _StaticSlotsRelease -- called by the program after the LAST unit's
  finalization -- runs each release routine once, last registered first.  A
  release routine releases the value and clears the slot.  Releasing in any
  one unit's finalization instead would free the value while a unit
  finalized later may still read it (language-rationale.adoc, "Static
  variables of generic types"). }
procedure _StaticSlotRegister(ASlot, ARelease: Pointer);
procedure _StaticSlotsRelease;

implementation

{ String and dynamic-array header layout.  Every RTL unit that reads or
  writes a header declares this same block (the RTL units cannot share a
  unit of constants: a new RTL unit is unknown to the previous compiler's
  BuildRTLUnitList), so a layout change edits each copy alike.  Offsets are
  from the data pointer. }
const
  { String: Capacity, pad, RefCount, Length; data 8-aligned }
  STR_HDR_SIZE = 24;
  STR_RC_OFS   = -12;  { Int32; -1 = immortal }
  STR_LEN_OFS  = -8;
  STR_CAP_OFS  = -24;
  { Dynamic array: pad, element hook, pad, RefCount, Length; elements stay
    16-aligned }
  DA_HDR_SIZE  = 32;
  DA_HOOK_OFS  = -24;
  DA_RC_OFS    = -12;  { Int32; -1 = immortal }
  DA_LEN_OFS   = -8;
type
  TStrLen = Int64;     { the width of a string header's Length and Capacity }
  PStrLen = ^TStrLen;
  TDaLen  = Int64;     { the width of a dynamic-array header's Length }
  PDaLen  = ^TDaLen;

const
  IMMORTAL  = -1;
  CLASS_HDR = 16;   { class header:  RefCount + pad + cleanup ptr }
  CLASS_DYING = $40000000;  { the RefCount of an instance being destroyed }
  DA_DYING = $40000000;     { ...and of an array whose elements are }
  STDERR_FD = 2;
  { a length or capacity beyond any address space: a corrupted header }
  MAX_STR_LEN = Int64(1) shl 48;

procedure _libc_memcpy(Dst, Src: Pointer; N: Int64);       external name 'memcpy';
function  _libc_memcmp(P1, P2: Pointer; N: Int64): Int32; external name 'memcmp';
procedure _libc_memset(Dst: Pointer; Val: Int32; N: Int64); external name 'memset';
function  _libc_write(Fd: Int32; Buf: Pointer; Count: Int64): Int64; external name 'write';
procedure _libc_abort; external name 'abort';

function  _BlaiseGetMem(Size: Int64): Pointer; external name '_BlaiseGetMem';
function  _BlaiseTryGetMem(Size: Int64): Pointer; external name '_BlaiseTryGetMem';
{ runtime.exc: a fatal runtime error, reported and exited with ACode }
procedure _RuntimeError(ACode: Int32; const AMsg: string); external name '_RuntimeError';
procedure _BlaiseFreeMem(Ptr: Pointer);          external name '_BlaiseFreeMem';
function  _CleanupGuarded(Cleanup, Obj: Pointer; AFieldsOnly: Int64): Pointer;
  external name '_CleanupGuarded';
function  _ElemsReleaseGuarded(Hook, Data: Pointer; Count: Int64): Pointer;
  external name '_ElemsReleaseGuarded';
function  _ExcReplace(Old, New: Pointer): Pointer; external name '_ExcReplace';
procedure _Raise(Obj: Pointer); external name '_Raise';
procedure _WeakZeroSlots(Target: Pointer);       external name '_WeakZeroSlots';

function  _AtomicAddInt32(Ptr: PInteger; Delta: Int32): Int32;
            external name '_AtomicAddInt32';
function  _AtomicSubInt32(Ptr: PInteger; Delta: Int32): Int32;
            external name '_AtomicSubInt32';
function  _AtomicCASInt32(Ptr: PInteger; Expected, NewVal: Int32): Int32;
            external name '_AtomicCASInt32';

procedure MemCopy(Dst, Src: Pointer; N: Int64);
begin
  if N > 0 then
    _libc_memcpy(Dst, Src, N);
end;

function MemCompare(P1, P2: Pointer; N: Int64): Int;
begin
  if N = 0 then
    Result := 0
  else
    Result := _libc_memcmp(P1, P2, N);
end;

{ ------------------------------------------------------------------ }
{ Diagnostic helpers                                                   }
{ ------------------------------------------------------------------ }

procedure DiagAbort(Msg: Pointer; Len: Int);
var
  NL: Byte;
begin
  _libc_write(STDERR_FD, Msg, Int64(Len));
  NL := 10;
  _libc_write(STDERR_FD, @NL, 1);
  _libc_abort();
end;

procedure _AbstractMethodError;
begin
  _RuntimeError(211, 'abstract method called');
end;

{ ------------------------------------------------------------------ }
{ Leak tracker — separate hash map, zero overhead when disabled        }
{ ------------------------------------------------------------------ }
{
  Open-addressing hash map: key = UserPtr (Pointer), value = className
  string data pointer (immortal — points into the binary's typeinfo).
  Enabled only when _LeakTrackerEnable is called (i.e. --debug builds).
  _ClassAlloc registers every live object; _ClassRelease unregisters it.
  On exit, _LeakTrackerReport walks all buckets and prints survivors.

  Bucket layout (each bucket is two pointer-sized slots):
    slot[0]  key   (UserPtr; nil = empty; $DEADBEEF = tombstone)
    slot[1]  value (class-name string data ptr)

  Table is allocated via _BlaiseGetMem and never freed (debug mode only).
}

const
  LT_BUCKETS   = 4096;   { the first table's buckets; a power of two }
  LT_BUCKET_SZ = 32;     { 4 × 8-byte slots: key, classname, unitname, line }

var
  GLTEnabled:   Boolean;
  GLTTable:     PChar;    { raw bucket array, GLTCap * LT_BUCKET_SZ bytes }
  GLTCount:     Int;
  { The table grows: it had LT_BUCKETS buckets for good, so a leak made
    while they were all in use went unreported, and with no bucket left
    empty every insert and every miss probed them all
    (BUG-20261222-leak-tracker-fixed-table).  GLTCap is a power of two;
    GLTTombs counts the tombstones a rehash drops. }
  GLTCap:       Int;
  GLTTombs:     Int;
  GLTTombstone: Pointer;  { sentinel for deleted slots, set to Pointer(1) at init }
  GLTTagString:  Pointer; { sentinel classname tag for leaked strings, Pointer(2) }
  GLTTagDynArray: Pointer; { sentinel classname tag for leaked dyn-arrays, Pointer(3) }
  { held around every table change and the report: threads allocate and
    free at once, and the table and count had no lock, so lost updates
    left a count with no entries behind it, or a negative one
    (BUG-20261222-leak-tracker-unsynchronised).  A spin lock: --debug
    only, and held for a few stores. }
  GLTLock:      Int32;

function LTHashIn(P: Pointer; ACap: Int): Int;
var
  V: UInt;
begin
  V := UInt(P);
  V := V xor (V shr 13);
  V := V xor (V shr 7);
  Result := Int(V and UInt(ACap - 1));
end;

function LTHash(P: Pointer): Int;
begin
  Result := LTHashIn(P, GLTCap);
end;

procedure LTAcquire;
begin
  while _AtomicCASInt32(@GLTLock, 0, 1) <> 0 do
    ;
end;

procedure LTReleaseLock;
begin
  _AtomicCASInt32(@GLTLock, 1, 0);
end;

{ Moves the live entries to a table of ACap buckets, tombstones left
  behind; the lock is held.  Without the memory the table stays. }
procedure LTRehash(ACap: Int);
var
  NewTable: PChar;
  I, Idx: Int;
  Src, Dst: ^Pointer;
begin
  { refused, the table stays: an exception here would leave the lock held }
  NewTable := PChar(_BlaiseTryGetMem(ACap * LT_BUCKET_SZ));
  if NewTable = nil then Exit;
  _libc_memset(NewTable, 0, Int64(ACap * LT_BUCKET_SZ));
  for I := 0 to GLTCap - 1 do
  begin
    Src := Pointer(GLTTable + I * LT_BUCKET_SZ);
    if (Src^ <> nil) and (Src^ <> GLTTombstone) then
    begin
      Idx := LTHashIn(Src^, ACap);
      Dst := Pointer(NewTable + Idx * LT_BUCKET_SZ);
      while Dst^ <> nil do
      begin
        Idx := (Idx + 1) and (ACap - 1);
        Dst := Pointer(NewTable + Idx * LT_BUCKET_SZ);
      end;
      _libc_memcpy(Dst, Src, LT_BUCKET_SZ);
    end;
  end;
  _BlaiseFreeMem(GLTTable);
  GLTTable := NewTable;
  GLTCap := ACap;
  GLTTombs := 0;
end;

procedure LTInsert(Key, ClassName, UnitName: Pointer; Line: Int64);
var
  Idx, Step: Int;
  Slot: ^Pointer;
  LineSlot: ^Int64;
begin
  LTAcquire();
  { at three quarters in use, live or tombstone, a table twice the size
    when the live entries need it, else one as big without tombstones }
  if (GLTCount + GLTTombs + 1) * 4 > GLTCap * 3 then
  begin
    if (GLTCount + 1) * 2 > GLTCap then
      LTRehash(GLTCap * 2)
    else
      LTRehash(GLTCap);
  end;
  Idx := LTHash(Key);
  Step := 0;
  while Step < GLTCap do
  begin
    Slot := Pointer(GLTTable + Idx * LT_BUCKET_SZ);
    if (Slot^ = nil) or (Slot^ = GLTTombstone) then
    begin
      if Slot^ = GLTTombstone then
        Dec(GLTTombs);
      Slot^ := Key;
      Slot  := Pointer(Pointer(Slot) + 8);
      Slot^ := ClassName;
      Slot  := Pointer(Pointer(Slot) + 8);
      Slot^ := UnitName;
      LineSlot := Pointer(Pointer(Slot) + 8);
      LineSlot^ := Line;
      Inc(GLTCount);
      Break;
    end;
    Idx := (Idx + 1) and (GLTCap - 1);
    Inc(Step);
  end;
  LTReleaseLock();
end;

{ Unregister Key; the result is the name it was registered with (a class
  name's string data, or a tag), nil when Key was not tracked. }
function LTTake(Key: Pointer): Pointer;
var
  Idx, Step: Int;
  Slot: ^Pointer;
  NameSlot: ^Pointer;
begin
  Result := nil;
  { the hash after the lock: a rehash changes GLTCap }
  LTAcquire();
  Idx := LTHash(Key);
  Step := 0;
  while Step < GLTCap do
  begin
    Slot := Pointer(GLTTable + Idx * LT_BUCKET_SZ);
    if Slot^ = nil then Break;
    if Slot^ = Key then
    begin
      NameSlot := Pointer(Pointer(Slot) + 8);
      Result := NameSlot^;
      Slot^ := GLTTombstone;
      Dec(GLTCount);
      Inc(GLTTombs);
      Break;
    end;
    Idx := (Idx + 1) and (GLTCap - 1);
    Inc(Step);
  end;
  LTReleaseLock();
end;

procedure LTDelete(Key: Pointer);
begin
  LTTake(Key);
end;

procedure WriteStr(Msg: Pointer; Len: Int);
begin
  _libc_write(STDERR_FD, Msg, Int64(Len));
end;

procedure WriteNL;
var
  NL: Byte;
begin
  NL := 10;
  _libc_write(STDERR_FD, @NL, 1);
end;

procedure WriteInt(V: Int);
var
  Buf: array[0..19] of Byte;
  Pos: Int;
  N: Int;
begin
  if V = 0 then
  begin
    Buf[0] := Ord('0');
    _libc_write(STDERR_FD, @Buf[0], 1);
    Exit;
  end;
  Pos := 19;
  N := V;
  while N > 0 do
  begin
    Buf[Pos] := Ord('0') + Byte(N mod 10);
    N := N div 10;
    Dec(Pos);
  end;
  _libc_write(STDERR_FD, @Buf[Pos + 1], Int64(19 - Pos));
end;

procedure WriteSignedInt(V: Int);
var
  Neg: Byte;
begin
  if V < 0 then
  begin
    Neg := Ord('-');
    _libc_write(STDERR_FD, @Neg, 1);
    WriteInt(-V);
  end
  else
    WriteInt(V);
end;

procedure WriteStrSlot(DataPtr: Pointer);
var
  LenSlot: PStrLen;
  Len: Int64;
begin
  if DataPtr = nil then begin WriteStr('(unknown)', 9); Exit end;
  LenSlot := DataPtr + STR_LEN_OFS;
  Len := LenSlot^;
  if (Len > 0) and (Len < 256) then
    WriteStr(DataPtr, Len)
  else
    WriteStr('(unknown)', 9);
end;

procedure _LeakTrackerReport;
var
  I: Int;
  Slot: ^Pointer;
  NamePtr: ^Pointer;
  ClassName: Pointer;
  UnitSlot: ^Pointer;
  UnitName: Pointer;
  LineSlot: ^Int64;
  Line: Int64;
  RCSlot: ^Int32;
  RC: Int;
begin
  if not GLTEnabled then Exit;
  { the count and the entries as one, though a thread still runs }
  LTAcquire();
  if GLTCount = 0 then
  begin
    LTReleaseLock();
    Exit;
  end;
  WriteStr('Blaise leak report:', 19);
  WriteNL();
  WriteStr('  ', 2);
  WriteInt(GLTCount);
  WriteStr(' leak(s) not released:', 22);
  WriteNL();
  for I := 0 to GLTCap - 1 do
  begin
    Slot := Pointer(GLTTable + I * LT_BUCKET_SZ);
    if (Slot^ <> nil) and (Slot^ <> GLTTombstone) then
    begin
      NamePtr   := Pointer(Pointer(Slot) + 8);
      ClassName := NamePtr^;
      UnitSlot  := Pointer(Pointer(Slot) + 16);
      UnitName  := UnitSlot^;
      LineSlot  := Pointer(Pointer(Slot) + 24);
      Line      := LineSlot^;
      WriteStr('  - ', 4);
      if ClassName = GLTTagString then
      begin
        WriteStr('string', 6);
        RCSlot := Slot^ + STR_RC_OFS;
        RC := RCSlot^;
      end
      else if ClassName = GLTTagDynArray then
      begin
        WriteStr('dynarray', 8);
        RCSlot := Slot^ + DA_RC_OFS;
        RC := RCSlot^;
      end
      else
      begin
        WriteStrSlot(ClassName);
        RCSlot := Slot^ - CLASS_HDR;
        RC := RCSlot^;
      end;
      WriteStr(' (rc=', 5);
      WriteSignedInt(RC);
      WriteStr(')', 1);
      if UnitName <> nil then
      begin
        WriteStr(' at ', 4);
        WriteStrSlot(UnitName);
        WriteStr(':', 1);
        WriteInt(Int32(Line));
      end;
      WriteNL();
    end;
  end;
  LTReleaseLock();
end;

procedure _LeakTrackDynArray(Ptr: Pointer; ANew: Int32);
begin
  if not GLTEnabled then Exit;
  if Ptr = nil then Exit;
  if ANew <> 0 then
    LTInsert(Ptr, GLTTagDynArray, nil, 0)
  else
    LTDelete(Ptr);
end;

procedure _LeakTrackString(Ptr: Pointer; ANew: Int32);
begin
  if not GLTEnabled then Exit;
  if Ptr = nil then Exit;
  if ANew <> 0 then
    LTInsert(Ptr, GLTTagString, nil, 0)
  else
    LTDelete(Ptr);
end;

procedure _LeakTrackerRegister(UserPtr: Pointer; ClassName: Pointer;
  UnitName: Pointer; Line: Int64);
begin
  if not GLTEnabled then Exit;
  if UserPtr = nil then Exit;
  LTInsert(UserPtr, ClassName, UnitName, Line);
end;

procedure _LeakTrackerEnable;
var
  TableSize: Int;
  Sentinel: UInt;
begin
  if GLTEnabled then Exit;
  GLTEnabled := True;
  GLTCount := 0;
  { Use address 1 as tombstone — never a valid heap pointer (heap starts
    well above page 0, and address 1 is in the unmapped zero page). }
  Sentinel := 1;
  GLTTombstone := Pointer(Sentinel);
  Sentinel := 2;
  GLTTagString := Pointer(Sentinel);
  Sentinel := 3;
  GLTTagDynArray := Pointer(Sentinel);
  TableSize := LT_BUCKETS * LT_BUCKET_SZ;
  GLTTable := PChar(_BlaiseTryGetMem(TableSize));
  if GLTTable = nil then begin GLTEnabled := False; Exit end;
  _libc_memset(GLTTable, 0, Int64(TableSize));
  GLTCap := LT_BUCKETS;
  GLTTombs := 0;
  _libc_cxa_atexit(Pointer(@_LeakTrackerReport), nil, nil);
end;

function _LeakTrackerSuspend: Boolean;
begin
  Result := GLTEnabled;
  GLTEnabled := False;
end;

procedure _LeakTrackerResume(APrevEnabled: Boolean);
begin
  { Only re-enable when the table actually exists; a suspend from a build that
    never enabled tracking (GLTTable = nil) must stay disabled. }
  if APrevEnabled and (GLTTable <> nil) then
    GLTEnabled := True;
end;

function _LeakTrackerIsEnabled: Boolean;
begin
  Result := GLTEnabled;
end;

{ ------------------------------------------------------------------ }
{ Class ARC                                                            }
{ ------------------------------------------------------------------ }

function _ClassAlloc(Size: Int64; Cleanup: Pointer): Pointer;
var
  Total: Int;
  Base: PChar;
  CleanupSlot: PPointer;
begin
  Total := Int32(Size) + CLASS_HDR;
  Base := PChar(_BlaiseGetMem(Total));
  if Base = nil then begin Result := nil; Exit end;
  _libc_memset(Pointer(Base), 0, Int64(Total));
  CleanupSlot := PPointer(Base + 8);
  CleanupSlot^ := Cleanup;
  Result := Pointer(Base + CLASS_HDR);
end;

{ The instance at UserPtr was destroyed, but its count no longer reads
  CLASS_DYING, where it was parked for the destruction.  Above it, a
  reference taken during the destruction (Self stored in a global or a
  field, or captured by a closure kept for later) was never dropped, and
  would dangle once the block is freed.  Below it, the instance was
  released more often than retained while it was being destroyed: a
  reference that did not own it was dropped as if it did.  A program
  error, not memory damage -- nothing is freed yet -- so it is a runtime
  error, which is also where the debugger stops, with the releasing call
  on the stack.  The class is named when the --debug leak tracker
  registered it: nothing else is safe to read, as a closure environment
  shares this path and has no vtable. }
procedure DestructorCountMismatch(ClassName: Pointer; Count: Int);
var
  What: string;
begin
  if ClassName <> nil then
    What := string(PChar(ClassName))
  else
    What := 'an instance';
  if Count > CLASS_DYING then
    _RuntimeError(204, 'a reference to ' + What + ' outlived its destructor')
  else
    _RuntimeError(204, What + ' was released during its destructor ' +
      'by a reference that did not own it');
end;

procedure _ClassRelease(UserPtr: Pointer);
var
  Base: PChar;
  RC: PInteger;
  OldRC, NewRC, Seen: Int32;
  CleanupSlot: PPointer;
  Cleanup: TFieldCleanupProc;
  ClassName: Pointer;
begin
  if UserPtr = nil then Exit;
  Base := PChar(UserPtr) - CLASS_HDR;
  RC := PInteger(Base);
  { The last reference does not take the count to 0: it swaps 1 for
    CLASS_DYING in the same atomic step.  The instance's destructor and
    field cleanup run next, and code may still retain and release it
    through a reference that does not own it (an [Unretained] back-pointer,
    a method pointer, a receiver held for a call), on this thread or
    another.  Had the count rested at 0, even briefly, such a pair would
    pass through 1 -> 0 again and destroy the instance a second time; parked
    far from zero, it never reaches 1, and only the swap that left 1 frees
    the block.  Every other release is a plain decrement, retried when the
    count moved under it. }
  OldRC := RC^;
  repeat
    if OldRC = 1 then
      NewRC := CLASS_DYING
    else
      NewRC := OldRC - 1;
    Seen := _AtomicCASInt32(RC, OldRC, NewRC);
    if Seen = OldRC then Break;
    OldRC := Seen;
  until False;
  if OldRC = 1 then
  begin
    ClassName := nil;
    if GLTEnabled then
      ClassName := LTTake(UserPtr);
    _WeakZeroSlots(UserPtr);
    CleanupSlot := PPointer(Base + 8);
    if CleanupSlot^ <> nil then
    begin
      { a destructor that raises leaves the rest to _ClassAbandon }
      Cleanup := TFieldCleanupProc(CleanupSlot^);
      Cleanup(UserPtr, 0);
    end;
    { Every retain made while the instance was being destroyed must have
      been released by now, and nothing else: a count above CLASS_DYING
      is a reference that would dangle, one below it a release without a
      matching retain.  An assignment stores its new value before it
      releases the old one, so a destructor that clears the variable
      being released ('if G = Self then G := nil') finds the variable
      already holding the new value, and releases nothing a second time. }
    if PInteger(Base)^ <> CLASS_DYING then
      DestructorCountMismatch(ClassName, PInteger(Base)^);
    _BlaiseFreeMem(Pointer(Base));
  end;
end;

{ The destructor of the instance at UserPtr, or of a field released with it,
  raised: the unwinder passes its field cleanup and has the destruction
  completed here (UNW_DYING).  The remaining fields are released -- each is
  nil-ed before its release, so none is released twice -- and the block is
  freed.  A field whose destructor raises in turn replaces the exception in
  flight, as during unwinding (exception-unwind-cleanup-design D1).  The
  loop, not a nested walk per field, keeps the stack flat. }
procedure _ClassAbandon(UserPtr: Pointer);
var
  Base: PChar;
  CleanupSlot: PPointer;
  Raised, Again: Pointer;
begin
  Base := PChar(UserPtr) - CLASS_HDR;
  CleanupSlot := PPointer(Base + 8);
  Raised := nil;
  repeat
    Again := _CleanupGuarded(CleanupSlot^, UserPtr, 1);
    if Again <> nil then
      Raised := _ExcReplace(Raised, Again);
  until Again = nil;
  if PInteger(Base)^ <> CLASS_DYING then
    DestructorCountMismatch(nil, PInteger(Base)^);
  _BlaiseFreeMem(Pointer(Base));
  if Raised <> nil then
    _Raise(Raised);
end;

{ ------------------------------------------------------------------ }
{ String ARC                                                           }
{ ------------------------------------------------------------------ }

procedure _StringAddRef(Ptr: Pointer);
var
  RC: PInteger;
  OldRC: Int;
begin
  if Ptr = nil then Exit;
  RC := PInteger(Ptr + STR_RC_OFS);
  if RC^ = IMMORTAL then Exit;
  OldRC := _AtomicAddInt32(RC, 1);
  if (OldRC = 0) and GLTEnabled then
    LTInsert(Ptr, GLTTagString, nil, 0);
end;

procedure _StringRelease(Ptr: Pointer);
var
  RC: PInteger;
  LN, CP: PStrLen;
  OldRC: Int;
begin
  if Ptr = nil then Exit;
  RC := PInteger(Ptr + STR_RC_OFS);
  if RC^ = IMMORTAL then Exit;
  LN := Ptr + STR_LEN_OFS;
  CP := Ptr + STR_CAP_OFS;
  { Header sanity checks inlined — this is the hottest runtime function
    (one call per string release, ~350M per compiler self-compile) and the
    out-of-line _StringReleaseCheck call doubled its cost.  DiagAbort is
    the cold path. }
  if RC^ < -1 then
    DiagAbort('blaise: _StringRelease double-free (refcount < -1)', 51);
  if (LN^ < 0) or (LN^ > MAX_STR_LEN) then
    DiagAbort('blaise: _StringRelease corrupted header (bad length)', 55);
  if (CP^ < LN^) or (CP^ > MAX_STR_LEN) then
    DiagAbort('blaise: _StringRelease corrupted header (bad capacity)', 57);
  OldRC := _AtomicSubInt32(RC, 1);
  if OldRC = 1 then
  begin
    if GLTEnabled then LTDelete(Ptr);
    _BlaiseFreeMem(Ptr - STR_HDR_SIZE);
  end;
end;

function _StringDisown(Ptr: Pointer): Pointer;
var
  RC: PInteger;
begin
  Result := Ptr;
  if Ptr = nil then Exit;
  RC := PInteger(Ptr + STR_RC_OFS);
  if RC^ = IMMORTAL then Exit;
  { the next retain starts tracking it again }
  if (_AtomicSubInt32(RC, 1) = 1) and GLTEnabled then
    LTDelete(Ptr);
end;

{ Dynamic-array block: the element hook, refcount and length sit before
  element 0, at DA_HOOK_OFS, DA_RC_OFS and DA_LEN_OFS from the data pointer.
  Blocks are built by _DynArraySetLengthM in runtime.str. }

type
  TDynElemHook = procedure(Data: Pointer; Count: Int64; ARetain: Int32);

procedure _DynArrayAddRef(Ptr: Pointer);
var
  RC: PInteger;
  OldRC: Int;
begin
  if Ptr = nil then Exit;
  RC := PInteger(Ptr + DA_RC_OFS);
  if RC^ = IMMORTAL then Exit;
  OldRC := _AtomicAddInt32(RC, 1);
  if (OldRC = 0) and GLTEnabled then
    LTInsert(Ptr, GLTTagDynArray, nil, 0);
end;

{ Release the managed elements of the array at Ptr, whose last reference is
  gone.  Its count is parked at DA_DYING and Held covers it meanwhile: when
  an element's destructor raises, the unwinder comes to Held, and
  _DynArrayUnwind has AbandonElements do the rest.
  Without a raise that costs nothing but the store. }
procedure ReleaseElements(Ptr: Pointer; Hook: TDynElemHook);
var
  Held: array of Pointer;
  Slot: PPointer;
begin
  PInteger(Ptr + DA_RC_OFS)^ := DA_DYING;
  Slot := PPointer(@Held);
  Slot^ := Ptr;
  Hook(Ptr, PDaLen(Ptr + DA_LEN_OFS)^, 0);
  Slot^ := nil;
end;

{ An element's destructor raised while the array at Ptr was destroyed: the
  hook runs again for the remaining elements (every hook nils an element
  before releasing it, so none is released twice), and the block is freed.
  An exception raised here replaces the one in flight, as in
  _ClassAbandon. }
procedure AbandonElements(Ptr: Pointer);
var
  Hook: PPointer;
  Raised, Again: Pointer;
begin
  Hook := PPointer(Ptr + DA_HOOK_OFS);
  Raised := nil;
  repeat
    Again := _ElemsReleaseGuarded(Hook^, Ptr, PDaLen(Ptr + DA_LEN_OFS)^);
    if Again <> nil then
      Raised := _ExcReplace(Raised, Again);
  until Again = nil;
  _BlaiseFreeMem(Ptr - DA_HDR_SIZE);
  if Raised <> nil then
    _Raise(Raised);
end;

procedure _DynArrayRelease(Ptr: Pointer);
var
  RC:     PInteger;
  OldRC:  Int;
  HookP:  PPointer;
begin
  if Ptr = nil then Exit;
  RC := PInteger(Ptr + DA_RC_OFS);
  if RC^ = IMMORTAL then Exit;
  OldRC := _AtomicSubInt32(RC, 1);
  if OldRC = 1 then
  begin
    if GLTEnabled then LTDelete(Ptr);
    { the last reference: release the managed elements first }
    HookP := PPointer(Ptr + DA_HOOK_OFS);
    if HookP^ = Pointer(@_DynElemsString) then
      { a string's release runs no code that can raise }
      _DynElemsString(Ptr, PDaLen(Ptr + DA_LEN_OFS)^, 0)
    else if HookP^ <> nil then
      ReleaseElements(Ptr, TDynElemHook(HookP^));
    _BlaiseFreeMem(Ptr - DA_HDR_SIZE);
  end;
end;

procedure _DynArrayUnwind(Ptr: Pointer);
begin
  { DA_DYING exactly: ReleaseElements' own hold.  A frame that shares the
    dying array counts above it, and only drops its reference. }
  if PInteger(Ptr + DA_RC_OFS)^ = DA_DYING then
    AbandonElements(Ptr)
  else
    _DynArrayRelease(Ptr);
end;

procedure _DynElemsString(Data: Pointer; Count: Int64; ARetain: Int32);
var
  I: Int64;
  P: ^Pointer;
begin
  P := Data;
  for I := 0 to Count - 1 do
  begin
    if ARetain <> 0 then _StringAddRef(P^) else _StringRelease(P^);
    P := Pointer(P) + 8;
  end;
end;

procedure _DynElemsClass(Data: Pointer; Count: Int64; ARetain: Int32);
var
  I: Int64;
  P: ^Pointer;
  Q: Pointer;
begin
  P := Data;
  for I := 0 to Count - 1 do
  begin
    if ARetain <> 0 then
      _ClassAddRef(P^)
    else
    begin
      { nil first: a destructor that raises leaves the rest to a second
        pass (AbandonElements), which must not release this one again }
      Q := P^;
      P^ := nil;
      _ClassRelease(Q);
    end;
    P := Pointer(P) + 8;
  end;
end;

procedure _DynElemsDynArray(Data: Pointer; Count: Int64; ARetain: Int32);
var
  I: Int64;
  P: ^Pointer;
  Q: Pointer;
begin
  P := Data;
  for I := 0 to Count - 1 do
  begin
    if ARetain <> 0 then
      _DynArrayAddRef(P^)
    else
    begin
      Q := P^;
      P^ := nil;
      _DynArrayRelease(Q);
    end;
    P := Pointer(P) + 8;
  end;
end;

procedure _DynElemsIntf(Data: Pointer; Count: Int64; ARetain: Int32);
var
  I: Int64;
  P: ^Pointer;
  Q: Pointer;
begin
  { an interface element is the 16-byte (obj, itab) pair; only the obj
    half is counted }
  P := Data;
  for I := 0 to Count - 1 do
  begin
    if ARetain <> 0 then
      _ClassAddRef(P^)
    else
    begin
      Q := P^;
      P^ := nil;
      _ClassRelease(Q);
    end;
    P := Pointer(P) + 16;
  end;
end;

procedure _DynElemsRefEnv(Data: Pointer; Count: Int64; ARetain: Int32);
var
  I: Int64;
  P: ^Pointer;
  Q: Pointer;
begin
  { a 'reference to' closure element is (Code, Env); the Env at +8 is the
    counted object }
  P := Data + 8;
  for I := 0 to Count - 1 do
  begin
    if ARetain <> 0 then
      _ClassAddRef(P^)
    else
    begin
      Q := P^;
      P^ := nil;
      _ClassRelease(Q);
    end;
    P := Pointer(P) + 16;
  end;
end;

function _StringEquals(S1, S2: Pointer): Int32;
var
  Len1, Len2: Int64;
  LN:         PStrLen;
  C1, C2:     PChar;
begin
  if S1 = S2 then
  begin
    Exit(1);
  end;
  if S1 = nil then
    Len1 := 0
  else
  begin
    LN   := S1 + STR_LEN_OFS;
    Len1 := LN^;
  end;
  if S2 = nil then
    Len2 := 0
  else
  begin
    LN   := S2 + STR_LEN_OFS;
    Len2 := LN^;
  end;
  if Len1 <> Len2 then
  begin
    Exit(0);
  end;
  if Len1 = 0 then
  begin
    Exit(1);
  end;
  C1 := PChar(S1);    { data IS the pointer }
  C2 := PChar(S2);
  if MemCompare(C1, C2, Len1) = 0 then
    Result := 1
  else
    Result := 0;
end;

function _StringConcat(S1, S2: Pointer): Pointer;
var
  Len1, Len2, Total: Int64;
  LN:                PStrLen;
  Base:              Pointer;
  RC:                ^Int32;
  LenF, CapF:        PStrLen;
  Dst:               PChar;
begin
  if S1 = nil then
    Len1 := 0
  else
  begin
    LN   := S1 + STR_LEN_OFS;
    Len1 := LN^;
  end;
  if S2 = nil then
    Len2 := 0
  else
  begin
    LN   := S2 + STR_LEN_OFS;
    Len2 := LN^;
  end;
  Total  := Len1 + Len2;
  Base   := _BlaiseGetMem(STR_HDR_SIZE + Total + 1);
  if Base = nil then Exit;
  Result := Base + STR_HDR_SIZE; { DATA POINTER }
  RC    := Result + STR_RC_OFS;
  RC^   := 0;
  LenF  := Result + STR_LEN_OFS;
  LenF^ := Total;
  CapF  := Result + STR_CAP_OFS;
  CapF^ := Total;
  Dst    := PChar(Result);
  if Len1 > 0 then
    MemCopy(Dst, PChar(S1), Len1);
  if Len2 > 0 then
    MemCopy(Dst + Len1, PChar(S2), Len2);
  Dst[Total] := 0;
end;

{ ------------------------------------------------------------------ }
{ TObject virtuals                                                     }
{ ------------------------------------------------------------------ }

procedure TObject_Destroy(Self: Pointer);
begin
end;

{ TObject.AfterConstruction: nothing to do.  The compiler calls the slot on
  a new instance after its outermost constructor has returned; a class that
  does not override it gets no call at all. }
procedure TObject_AfterConstruction(Self: Pointer);
begin
end;

{ TObject_ToString: returns the class name as an immortal string.
  Instance layout: Self[0] = vptr -> vtable.
  Vtable layout:   vtable[0] = typeinfo, vtable[1] = Destroy, vtable[2] = ToString,
                   vtable[3] = AfterConstruction.
  Typeinfo layout: typeinfo[0]=parent, typeinfo[1]=impllist, typeinfo[2]=classname ptr. }
function TObject_ToString(Self: Pointer): Pointer;
var
  Slot:   ^Pointer;
  VTable: Pointer;
  TInfo:  Pointer;
begin
  if Self = nil then
    begin
    Exit(nil);
    end;
  Slot   := Self;         { instance: first 8 bytes = vptr }
  VTable := Slot^;        { VTable points to vtable data }
  Slot   := VTable;       { vtable[0] = typeinfo ptr }
  TInfo  := Slot^;        { TInfo points to typeinfo data }
  Slot   := TInfo + 16;   { typeinfo[2] = classname, at byte offset 16 }
  Result := Slot^;
end;

{ _MethodAddress: walk the typeinfo chain for an instance, looking up
  Name in each class's published-method table.  Layout:
    instance[0]  = vptr -> vtable
    vtable[0]    = typeinfo
    typeinfo[3]  = published-methods table (or 0)
    methods[0]   = count (Int64)
    methods[1+]  = triples of (name-string-data-ptr, code-ptr,
                   param-sig-string-data-ptr or 0)
  Returns nil when no match is found.  Equality on names uses
  _StringEquals so the caller passes a Blaise string. }
function _MethodAddress(Self, Name: Pointer): Pointer;
var
  Slot:    ^Pointer;
  VTable:  Pointer;
  TInfo:   Pointer;
  Methods: Pointer;
  Count:   ^Int64;
  Entry:   ^Pointer;
  EntName: Pointer;
  EntAddr: Pointer;
  I:       Int;
begin
  Result := nil;
  if (Self = nil) or (Name = nil) then Exit;
  Slot   := Self;
  VTable := Slot^;
  if VTable = nil then Exit;
  Slot  := VTable;
  TInfo := Slot^;
  while TInfo <> nil do
  begin
    Slot    := TInfo + 24;   { typeinfo[3] = methods table ptr }
    Methods := Slot^;
    if Methods <> nil then
    begin
      Count := Methods;
      Entry := Methods + 8;  { skip 8-byte count }
      for I := 0 to Int32(Count^) - 1 do
      begin
        EntName := Entry^;
        Entry   := Pointer(Entry) + 8;
        EntAddr := Entry^;
        Entry   := Pointer(Entry) + 16;  { skip code ptr + param-sig ptr }
        if _StringEquals(EntName, Name) <> 0 then
        begin
          Exit(EntAddr);
        end;
      end;
    end;
    Slot  := TInfo;          { typeinfo[0] = parent }
    TInfo := Slot^;
  end;
end;

{ _InheritsFrom: class-identity walk for TObject.InheritsFrom.
  AChild and AParent are both typeinfo pointers (the values returned by
  Obj.ClassType or a bare class-identifier reference).
  Returns True when AChild equals AParent or is a descendant of AParent.
  A nil AParent always returns False; a nil AChild always returns False. }
function _InheritsFrom(AChild, AParent: Pointer): Boolean;
var
  TI: ^Pointer;
  Current: Pointer;
begin
  Result := False;
  if (AChild = nil) or (AParent = nil) then Exit;
  Current := AChild;
  while Current <> nil do
  begin
    if Current = AParent then
    begin
      Exit(True);
    end;
    TI      := Current;   { typeinfo[0] = parent pointer }
    Current := TI^;
  end;
end;

{ _ClassCreate: runtime equivalent of the inline EmitConstructorCall
  lowering the codegen produces for the static 'TFoo.Create' form.
  Reads totalsize, fieldcleanup pointer, and vtable pointer from the
  expanded class typeinfo (see typeinfo layout in blaise.codegen.qbe.pas's
  EmitTypeInfoDefs).  Allocates an instance, installs the vtable
  pointer at slot 0, and bumps the refcount once.

  Typeinfo offsets read here:
    typeinfo[ 4]  +32  -> totalsize  (Int64)
    typeinfo[ 5]  +40  -> $_FieldCleanup_<T>
    typeinfo[ 6]  +48  -> $vtable_<T> }
function _ClassCreate(TInfo: Pointer): Pointer;
var
  SizeSlot:   ^Int64;
  PtrSlot:    ^Pointer;
  Size:       Int64;
  Cleanup:    Pointer;
  VTable:     Pointer;
  UserPtr:    Pointer;
  VTableSlot: ^Pointer;
begin
  Result := nil;
  if TInfo = nil then Exit;

  SizeSlot := TInfo + 32;
  Size     := SizeSlot^;

  PtrSlot  := TInfo + 40;
  Cleanup  := PtrSlot^;

  PtrSlot  := TInfo + 48;
  VTable   := PtrSlot^;

  UserPtr  := _ClassAlloc(Size, Cleanup);
  if UserPtr = nil then Exit;

  { Install the vtable pointer at instance[0] — the codegen emits
    'storel $vtable_T, %self' immediately after _ClassAlloc; mirror
    that here. }
  VTableSlot  := UserPtr;
  VTableSlot^ := VTable;

  _ClassAddRef(UserPtr);
  Result := UserPtr;
end;

procedure _ClassAddRef(UserPtr: Pointer);
var
  Hdr: Pointer;
begin
  if UserPtr = nil then Exit;
  Hdr := UserPtr - CLASS_HDR;
  _AtomicAddInt32(PInteger(Hdr), 1);
end;

procedure _ClassFree(UserPtr: Pointer);
begin
  _ClassRelease(UserPtr);
end;

{ _HasClassAttribute: check whether a class (identified by its typeinfo pointer
  AClassTI) carries the custom attribute identified by AAttrTI.  Reads typeinfo
  slot 7 (offset 56) for the attribute table, then walks the parent chain via
  slot 0 so attributes on a parent class are visible on derived classes.

  Class attribute table layout (emitted by EmitTypeInfoDefs):
    table[0]  = count (Int64/l-slot)
    table[1+] = (attr typeinfo ptr, factory thunk ptr) pairs }
function _HasClassAttribute(AClassTI, AAttrTI: Pointer): Boolean;
var
  Current: Pointer;
  Slot:    ^Pointer;
  Attrs:   Pointer;
  Count:   ^Int64;
  Entry:   ^Pointer;
  I:       Int;
begin
  Result := False;
  if (AClassTI = nil) or (AAttrTI = nil) then Exit;
  Current := AClassTI;
  while Current <> nil do
  begin
    Slot  := Current + 56;   { typeinfo slot 7 = attribute table ptr }
    Attrs := Slot^;
    if Attrs <> nil then
    begin
      Count := Attrs;        { first l-slot = count }
      Entry := Attrs + 8;    { entries start after 8-byte count }
      for I := 0 to Int32(Count^) - 1 do
      begin
        if Entry^ = AAttrTI then
        begin
          Exit(True);
        end;
        Entry := Pointer(Entry) + 16;  { pair stride: typeinfo + thunk }
      end;
    end;
    Slot    := Current;      { typeinfo slot 0 = parent typeinfo ptr }
    Current := Slot^;
  end;
end;

{ _GetClassAttribute: reify the class attribute identified by AAttrTI — find
  its (typeinfo, thunk) pair in the class attrs table (walking the parent
  chain like _HasClassAttribute) and call the factory thunk, which constructs
  the attribute instance with its declared constructor arguments.  Returns a
  FRESH instance on every call, or nil when the attribute is absent. }
function _GetClassAttribute(AClassTI, AAttrTI: Pointer): Pointer;
var
  Current: Pointer;
  Slot:    ^Pointer;
  Attrs:   Pointer;
  Count:   ^Int64;
  Entry:   ^Pointer;
  Thunk:   ^Pointer;
  Make:    TAttrThunk;
  I:       Int;
begin
  Result := nil;
  if (AClassTI = nil) or (AAttrTI = nil) then Exit;
  Current := AClassTI;
  while Current <> nil do
  begin
    Slot  := Current + 56;   { typeinfo slot 7 = attribute table ptr }
    Attrs := Slot^;
    if Attrs <> nil then
    begin
      Count := Attrs;
      Entry := Attrs + 8;
      for I := 0 to Int32(Count^) - 1 do
      begin
        if Entry^ = AAttrTI then
        begin
          Thunk := Pointer(Entry) + 8;
          Make  := TAttrThunk(Thunk^);
          Exit(Make());
        end;
        Entry := Pointer(Entry) + 16;
      end;
    end;
    Slot    := Current;
    Current := Slot^;
  end;
end;

{ Method-attrs table lookups.  Table layout (typeinfo slot 8, offset 64):
    table[0]  = count (Int64/l-slot)
    table[1+] = (method name string-data ptr, attr typeinfo ptr,
                 factory thunk ptr) triples
  The name is compared with _StringEquals against the caller's Blaise
  string.  The parent chain is walked so attributes on inherited published
  methods remain visible on derived classes. }

function _MethodAttributeCount(AClassTI, AName: Pointer): Int32;
var
  Current: Pointer;
  Slot:    ^Pointer;
  Attrs:   Pointer;
  Count:   ^Int64;
  Entry:   ^Pointer;
  I:       Int;
begin
  Result := 0;
  if (AClassTI = nil) or (AName = nil) then Exit;
  Current := AClassTI;
  while Current <> nil do
  begin
    Slot  := Current + 64;   { typeinfo slot 8 = method-attrs table ptr }
    Attrs := Slot^;
    if Attrs <> nil then
    begin
      Count := Attrs;
      Entry := Attrs + 8;
      for I := 0 to Int32(Count^) - 1 do
      begin
        if _StringEquals(Entry^, AName) <> 0 then
          Result := Result + 1;
        Entry := Pointer(Entry) + 24;  { triple stride }
      end;
    end;
    Slot    := Current;
    Current := Slot^;
  end;
end;

function _HasMethodAttribute(AClassTI, AName, AAttrTI: Pointer): Boolean;
var
  Current: Pointer;
  Slot:    ^Pointer;
  Attrs:   Pointer;
  Count:   ^Int64;
  Entry:   ^Pointer;
  AttrPtr: ^Pointer;
  I:       Int;
begin
  Result := False;
  if (AClassTI = nil) or (AName = nil) or (AAttrTI = nil) then Exit;
  Current := AClassTI;
  while Current <> nil do
  begin
    Slot  := Current + 64;
    Attrs := Slot^;
    if Attrs <> nil then
    begin
      Count := Attrs;
      Entry := Attrs + 8;
      for I := 0 to Int32(Count^) - 1 do
      begin
        AttrPtr := Pointer(Entry) + 8;
        if (AttrPtr^ = AAttrTI) and (_StringEquals(Entry^, AName) <> 0) then
        begin
          Exit(True);
        end;
        Entry := Pointer(Entry) + 24;
      end;
    end;
    Slot    := Current;
    Current := Slot^;
  end;
end;

function _GetMethodAttribute(AClassTI, AName, AAttrTI: Pointer): Pointer;
var
  Current: Pointer;
  Slot:    ^Pointer;
  Attrs:   Pointer;
  Count:   ^Int64;
  Entry:   ^Pointer;
  AttrPtr: ^Pointer;
  Thunk:   ^Pointer;
  Make:    TAttrThunk;
  I:       Int;
begin
  Result := nil;
  if (AClassTI = nil) or (AName = nil) or (AAttrTI = nil) then Exit;
  Current := AClassTI;
  while Current <> nil do
  begin
    Slot  := Current + 64;
    Attrs := Slot^;
    if Attrs <> nil then
    begin
      Count := Attrs;
      Entry := Attrs + 8;
      for I := 0 to Int32(Count^) - 1 do
      begin
        AttrPtr := Pointer(Entry) + 8;
        if (AttrPtr^ = AAttrTI) and (_StringEquals(Entry^, AName) <> 0) then
        begin
          Thunk := Pointer(Entry) + 16;
          Make  := TAttrThunk(Thunk^);
          Exit(Make());
        end;
        Entry := Pointer(Entry) + 24;
      end;
    end;
    Slot    := Current;
    Current := Slot^;
  end;
end;

{ _GetMethodAttributeAt: reify the AIndex'th (0-based) attribute on the named
  method, counting across the parent chain in declaration order (own class
  first).  Pairs with _MethodAttributeCount for enumeration.  Returns nil
  when AIndex is out of range. }
function _GetMethodAttributeAt(AClassTI, AName: Pointer; AIndex: Int32): Pointer;
var
  Current: Pointer;
  Slot:    ^Pointer;
  Attrs:   Pointer;
  Count:   ^Int64;
  Entry:   ^Pointer;
  Thunk:   ^Pointer;
  Make:    TAttrThunk;
  I:       Int;
  Seen:    Int;
begin
  Result := nil;
  if (AClassTI = nil) or (AName = nil) or (AIndex < 0) then Exit;
  Seen    := 0;
  Current := AClassTI;
  while Current <> nil do
  begin
    Slot  := Current + 64;
    Attrs := Slot^;
    if Attrs <> nil then
    begin
      Count := Attrs;
      Entry := Attrs + 8;
      for I := 0 to Int32(Count^) - 1 do
      begin
        if _StringEquals(Entry^, AName) <> 0 then
        begin
          if Seen = AIndex then
          begin
            Thunk := Pointer(Entry) + 16;
            Make  := TAttrThunk(Thunk^);
            Exit(Make());
          end;
          Seen := Seen + 1;
        end;
        Entry := Pointer(Entry) + 24;
      end;
    end;
    Slot    := Current;
    Current := Slot^;
  end;
end;

{ ---- static slots of generic instances ---- }

type
  TStaticSlotRelease = procedure;

var
  GStaticSlots: Pointer;      { pairs of (slot, release routine) }
  GStaticSlotCount: Int64;
  GStaticSlotCap: Int64;

procedure _StaticSlotRegister(ASlot, ARelease: Pointer);
var
  I, NewCap: Int64;
  Grown: Pointer;
begin
  for I := 0 to GStaticSlotCount - 1 do
    if PPointer(GStaticSlots + I * 16)^ = ASlot then
      Exit;
  if GStaticSlotCount = GStaticSlotCap then
  begin
    { the capacity changes only once the memory is had: a refusal raises
      here and leaves the table as it was }
    if GStaticSlotCap = 0 then
      NewCap := 16
    else
      NewCap := GStaticSlotCap * 2;
    Grown := _BlaiseGetMem(NewCap * 16);
    if GStaticSlotCount > 0 then
    begin
      _libc_memcpy(Grown, GStaticSlots, GStaticSlotCount * 16);
      _BlaiseFreeMem(GStaticSlots);
    end;
    GStaticSlots := Grown;
    GStaticSlotCap := NewCap;
  end;
  PPointer(GStaticSlots + GStaticSlotCount * 16)^ := ASlot;
  PPointer(GStaticSlots + GStaticSlotCount * 16 + 8)^ := ARelease;
  GStaticSlotCount := GStaticSlotCount + 1;
end;

procedure _StaticSlotsRelease;
var
  I: Int64;
  Release: TStaticSlotRelease;
begin
  I := GStaticSlotCount - 1;
  while I >= 0 do
  begin
    Release := TStaticSlotRelease(PPointer(GStaticSlots + I * 16 + 8)^);
    Release();
    I := I - 1;
  end;
  if GStaticSlots <> nil then
    _BlaiseFreeMem(GStaticSlots);
  GStaticSlots := nil;
  GStaticSlotCount := 0;
  GStaticSlotCap := 0;
end;

end.
