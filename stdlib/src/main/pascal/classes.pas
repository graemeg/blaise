{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit Classes;

// Blaise RTL — Classes unit.
//
// Provides TComponent, TStringList with a method-based API compatible with
// the Blaise compiler source for self-hosting.  TObjectList has been moved
// to the Contnrs unit to match FPC's layout.
//
// Design notes:
//   - TObjectList has been moved to the Contnrs unit (uses Contnrs).
//   - TDuplicates is a proper Pascal enum (dupAccept, dupIgnore, dupError).
//   - TStringList stores strings as ^string; ARC is emitted by the compiler
//     for pointer-dereference writes (EmitPointerWrite). ZeroMem is used to
//     zero-initialise newly grown string slots so no garbage is ever released.
//   - Text property: getter = GetText (each line followed by LineEnding);
//     setter = Clear + SplitLinesIntoList(AText, Self), which ends a line at
//     LF, CR LF or a lone CR, as FPC and Delphi do: the getter writes CR LF on
//     Windows, and a file from another platform must load without a CR left
//     on each line.
//   - LoadFromFile/SaveToFile use the ReadFile/WriteFile built-ins.
//   - TComponent: minimal owner-component pattern (Name, Owner, Components[]).
//     Children list uses a raw ^Pointer array (same pattern as TStringList) to
//     avoid a circular dependency with generics.collections in this unit.
//   - TStringListSortCompare: function type for CustomSort.
//   - CommaText: getter joins items with commas, quoting items that contain
//     commas or spaces; setter splits on commas respecting double-quote groups.

interface

uses
  SysUtils, runtime.arc, runtime.thread, StrUtils;

const
  { The stack of a TThread that sets no StackSize: 8 MiB, as a main thread
    has on most systems.  The systems' own defaults for a thread run from
    512 KiB (macOS) to 8 MiB (Linux with libc), so a recursion that fits on
    one would overflow on another. }
  DefaultThreadStackSize = 8 * 1024 * 1024;

  { TEvent.WaitFor without a time limit }
  INFINITE = UInt32($FFFFFFFF);

type
  TDuplicates = (dupAccept, dupIgnore, dupError);

  TStringListSortCompare = function(const A: string; const B: string): Int32;

  { ------------------------------------------------------------------ }
  { TComponent                                                           }
  { ------------------------------------------------------------------ }

  TComponent = class
  private
    FName:     string;
    { Non-owning back-reference: the owner keeps its children alive (via the
      raw FChildren array), not the other way round.  A strong ARC ref here
      would form an owner<->child cycle and, worse, make the child's field
      cleanup release the owner mid-destruction — re-entering the owner's
      Destroy and crashing. }
    [Unretained] FOwner: TComponent;
    FChildren: ^Pointer;
    FChildCap: Int;
    FChildCnt: Int;
    procedure GrowChildren;
    procedure AddComponent(AComp: TComponent);
    procedure RemoveComponent(AComp: TComponent);
    function  GetComponent(AIndex: Int): TComponent;
  public
    constructor Create(AOwner: TComponent);
    destructor Destroy; override;
    property Name:           string     read FName     write FName;
    property Owner:          TComponent read FOwner;
    property ComponentCount: Int    read FChildCnt;
    property Components[Index: Int]: TComponent read GetComponent;
  end;

  { ------------------------------------------------------------------ }
  { TCriticalSection                                                     }
  { ------------------------------------------------------------------ }

  TCriticalSection = class
  private
    FMutexBuf: array[0..7] of Int64;
  public
    constructor Create;
    destructor Destroy; override;
    procedure Enter;
    { Enters when no thread holds the lock, without waiting: False when
      another thread holds it.  Like Enter, it is not recursive: the
      holder must not call it again. }
    function TryEnter: Boolean;
    procedure Leave;
  end;

  { ------------------------------------------------------------------ }
  { TEvent                                                               }
  { ------------------------------------------------------------------ }

  TWaitResult = (wrSignaled, wrTimeout, wrAbandoned, wrError);

  { An event threads wait on until another thread sets it, as SyncObjs'
    TEvent in Delphi and FPC, without the Windows-only security attributes
    and name.  A manual-reset event stays set, releasing every waiter, until
    ResetEvent; an auto-reset event releases one wait and clears itself.

    The lock guards the state; the waiter parks on Generation, which every
    SetEvent advances, so a set that lands between the waiter's check and
    its park is not lost: the park returns at once when the word has moved. }
  TEvent = class
  private
    FLock: TCriticalSection;
    FManualReset: Boolean;
    FSignalled: Boolean;
    FGeneration: Int32;
  public
    constructor Create(AManualReset, AInitialState: Boolean);
    procedure SetEvent;
    procedure ResetEvent;
    { Waits until the event is set or ATimeout milliseconds pass; INFINITE
      waits without a limit.  wrSignaled, or wrTimeout. }
    function WaitFor(ATimeout: UInt32): TWaitResult;
  end;

  { ------------------------------------------------------------------ }
  { TThread                                                              }
  { ------------------------------------------------------------------ }

  { Lightweight wrapper around a POSIX thread.
    Lifetime is managed by ARC, and a running thread does NOT keep its own
    instance alive: when the last reference is released, Destroy sets
    Terminated and joins the OS thread before the memory is reclaimed.  A
    thread that loops until Terminated therefore stops when its owner lets
    go of it.

    Typical usage:

      T := TMyThread.Create(False);   // starts immediately
      // ... do other work ...
      T := nil;                       // terminates, then waits for Execute

    Or simply let ARC handle it:

      procedure SpawnWork;
      var T: TMyThread;
      begin
        T := TMyThread.Create(False);
      end;  // scope exit terminates, joins and frees

    A fire-and-forget thread opts in with FreeOnTerminate, set before the
    thread starts: the thread then holds a reference of its own until
    Execute returns, so the owner may drop its reference at once.

      T := TMyThread.Create(True);
      T.FreeOnTerminate := True;
      T.Start();
      T := nil;                       // the thread frees itself when done

    Execute must not store Self anywhere that outlives the call: a
    reference the worker holds when the owner lets go makes the worker's
    release the last one, and the instance is destroyed under the running
    Execute.  Calls on Self and reads of its fields take no reference. }

  TThreadProc = procedure(Arg: Pointer);

  { Raised for a thread that cannot be created, or not as asked. }
  EThread = class(Exception)
  end;

  TThread = class
  private
    FHandle:          Int64;
    FFinished:        Boolean;
    FTerminated:      Boolean;
    FFreeOnTerminate: Boolean;
    FStackSize:       Int64;
    { Create(False): AfterConstruction starts the thread }
    FStartWhenConstructed: Boolean;
    { The OS thread's start routine (see Start). }
    procedure Run;
    procedure SetFreeOnTerminate(AValue: Boolean);
    procedure SetStackSize(AValue: Int64);
  protected
    { Override this method with the thread's workload. Check Terminated
      periodically in long-running loops to support cooperative shutdown. }
    procedure Execute; virtual;
  public
    { Pass False to start the thread once the instance is constructed, or
      True to defer execution until Start is called.  With False the thread
      starts in AfterConstruction -- after the outermost constructor has
      returned, as in Delphi and FPC -- so a subclass constructor that sets
      fields after inherited Create(False) has finished before Execute
      runs. }
    constructor Create(ACreateSuspended: Boolean);
    { Starts the thread when it was created with Create(False).  An override
      must call inherited AfterConstruction(). }
    procedure AfterConstruction; override;
    { Sets Terminated and joins the OS thread (if still running), then
      frees the object.  Called automatically by ARC when the last
      reference is released. }
    destructor Destroy; override;
    { Spawns the OS thread. Called automatically after Create(False).
      Has no effect if the thread is already running.  Raises EThread, with
      the system's reason, when the thread cannot be created: Execute has
      not run and will not, and the instance is as before the call, so it
      may be started again or released.  Raised from Create(False) like any
      exception of a constructor: the instance is destroyed. }
    procedure Start;
    { Sets the Terminated flag. Does not forcibly stop the thread —
      Execute must poll Terminated and exit cooperatively. }
    procedure Terminate;
    { Blocks until the thread has finished. Called automatically by
      Destroy; call it explicitly when you need the result before
      releasing the reference.  Raises when called from the thread
      itself, which would wait for ever. }
    procedure WaitFor;
    property Finished:        Boolean read FFinished;
    property Terminated:      Boolean read FTerminated;
    { When True, the running thread holds a reference to its own instance
      until Execute returns.  Read when the thread starts -- for
      Create(False), after construction, so a subclass constructor may set
      it after inherited Create(False); setting it once started raises. }
    property FreeOnTerminate: Boolean read FFreeOnTerminate write SetFreeOnTerminate;
    { The size in bytes of the stack the thread is given, which bounds how
      deep Execute can recurse; 0, the default, takes DefaultThreadStackSize,
      the same on every platform.  The system may give more, never less: the
      size is rounded up to a multiple of 64 KiB, and glibc hands on the
      stack of a thread that has ended if it is large enough.  Memory is
      taken as the stack is used, so a large stack costs only address space.
      Set, like FreeOnTerminate, before the thread starts; setting it once
      started, or to a negative size, raises EThread. }
    property StackSize:       Int64 read FStackSize write SetStackSize;
  end;

  { ------------------------------------------------------------------ }
  { TStringListEnumerator                                                }
  { ------------------------------------------------------------------ }

  TStringListEnumerator = class
    FList:  TStringList;
    FIndex: Int;
    constructor Create(AList: TStringList);
    function MoveNext: Boolean;
    function GetCurrent: string;
    property Current: string read GetCurrent;
  end;

  { ------------------------------------------------------------------ }
  { TStringList                                                          }
  { ------------------------------------------------------------------ }

  TStringList = class
    FStrings:       ^string;
    FObjects:       ^Pointer;
    FCount:         Int;
    FCapacity:      Int;
    FCaseSensitive: Boolean;
    FSorted:        Boolean;
    FDuplicates:    TDuplicates;
    { Lazy hash index for UNSORTED lists: open-addressing table mapping a
      case-folded FNV-1a hash of the string to its list index.  Built on the
      first Find once Count reaches the threshold; duplicate keys keep the
      first-added index (IndexOf contract).  Any structural mutation
      (Delete, Insert, Put, Clear, sort, case-sensitivity change)
      invalidates it; appends update it in place.  Sorted lists never use
      it — they binary-search. }
    FHashSlots:     ^Int;   { slot -> list index; -1 = empty }
    FHashCap:       Int;    { power of two; 0 = index not built }
    FHashUsed:      Int;    { occupied slots (excludes duplicate keys) }
    procedure Grow;
    function  Compare(const S1: string; const S2: string): Int32;
    function  FindSorted(const S: string; var Idx: Int): Boolean;
    function  HashOf(const S: string): Int32;
    function  KeyEquals(const S1: string; const S2: string): Boolean;
    procedure HashInvalidate;
    procedure HashInsertIdx(AIdx: Int);
    procedure HashRebuild;
    procedure SetSorted(AValue: Boolean);
    procedure SetCaseSensitive(AValue: Boolean);
    constructor Create;
    destructor Destroy; override;
    function    Add(S: string): Int;
    { Objects[] is NON-OWNING by design: slots hold raw, untyped pointers
      with no ARC retain/release.  Callers commonly store integer payloads
      cast to pointers (TObject(PtrUInt(N))), which makes blind retention
      impossible.  When storing real objects, the caller must keep a strong
      reference alive for the lifetime of the entry (e.g. an owning
      TObjectList keep-alive) — see docs/language-rationale.adoc,
      "Collection Ownership". }
    procedure   AddObject(S: string; AObject: Pointer);
    function    Find(const S: string; var Index: Int): Boolean;
    function    IndexOf(const S: string): Int;
    function    Get(AIndex: Int): string;
    procedure   Put(AIndex: Int; S: string);
    function    GetObject(AIndex: Int): Pointer;
    procedure   SetObject(AIndex: Int; AObject: Pointer);
    procedure   Delete(AIndex: Int);
    procedure   Clear;
    procedure   Insert(AIndex: Int; S: string);
    procedure   AddStrings(ASource: TStringList);
    function    GetText: string;
    procedure   SetText(AText: string);
    procedure   LoadFromFile(APath: string);
    procedure   SaveToFile(APath: string);
    function    GetEnumerator: TStringListEnumerator;
    procedure   CustomSort(ACompare: TStringListSortCompare);
    { Sort by the list's own comparison (CaseSensitive).  Setting Sorted to
      True sorts the entries already there, as does changing CaseSensitive
      on a sorted list -- the FPC / Delphi behaviour. }
    procedure   Sort;
    function    GetCommaText: string;
    procedure   SetCommaText(const S: string);
    property Count:         Int read FCount;
    property CaseSensitive: Boolean read FCaseSensitive write SetCaseSensitive;
    property Sorted:        Boolean read FSorted        write SetSorted;
    property Duplicates:    TDuplicates read FDuplicates write FDuplicates;
    property Text:          string  read GetText        write SetText;
    property CommaText:     string  read GetCommaText   write SetCommaText;
    property Strings[Index: Int]: string  read Get  write Put; default;
    property Objects[Index: Int]: Pointer read GetObject write SetObject;
  end;

{ AList given the ASep-separated parts of S (ASep is a byte value). }
procedure SplitIntoList(const S: string; ASep: Int; AList: TStringList);
{ AList given the lines of S; a line ends at LF, CR LF or a lone CR. }
procedure SplitLinesIntoList(const S: string; AList: TStringList);

implementation

{ ================================================================== }
{ TComponent                                                           }
{ ================================================================== }

procedure TComponent.GrowChildren;
var
  NewCap: Int;
  OldCap: Int;
begin
  OldCap := Self.FChildCap;
  if OldCap = 0 then
    NewCap := 4
  else
    NewCap := OldCap * 2;
  Self.FChildren := ReallocMem(Self.FChildren, NewCap * SizeOf(Pointer));
  ZeroMem(Pointer(Self.FChildren) + OldCap * SizeOf(Pointer),
          (NewCap - OldCap) * SizeOf(Pointer));
  Self.FChildCap := NewCap
end;

procedure TComponent.AddComponent(AComp: TComponent);
var
  Slot: ^Pointer;
begin
  if Self.FChildCnt = Self.FChildCap then
    Self.GrowChildren();
  Slot  := Pointer(Self.FChildren) + Self.FChildCnt * SizeOf(Pointer);
  Slot^ := Pointer(AComp);
  Self.FChildCnt := Self.FChildCnt + 1;
  { The owner holds a strong reference to each child: that is what keeps the
    child alive for as long as the owner lives and lets the owner free its
    children on destruction.  The matching release happens in RemoveComponent
    and Destroy.  FChildren is a raw pointer array, so the ref must be taken
    manually here. }
  _ClassAddRef(Pointer(AComp))
end;

procedure TComponent.RemoveComponent(AComp: TComponent);
var
  I:   Int;
  Dst: ^Pointer;
  Src: ^Pointer;
begin
  I := 0;
  while I < Self.FChildCnt do
  begin
    Dst := Pointer(Self.FChildren) + I * SizeOf(Pointer);
    if Dst^ = Pointer(AComp) then
    begin
      while I < Self.FChildCnt - 1 do
      begin
        Dst  := Pointer(Self.FChildren) + I * SizeOf(Pointer);
        Src  := Pointer(Self.FChildren) + (I + 1) * SizeOf(Pointer);
        Dst^ := Src^;
        I    := I + 1
      end;
      Dst  := Pointer(Self.FChildren) + (Self.FChildCnt - 1) * SizeOf(Pointer);
      Dst^ := nil;
      Self.FChildCnt := Self.FChildCnt - 1;
      Exit
    end;
    I := I + 1
  end
end;

function TComponent.GetComponent(AIndex: Int): TComponent;
var
  Slot: ^Pointer;
begin
  Slot   := Pointer(Self.FChildren) + AIndex * SizeOf(Pointer);
  Result := TComponent(Slot^)
end;

constructor TComponent.Create(AOwner: TComponent);
begin
  Self.FOwner    := nil;
  Self.FChildren := nil;
  Self.FChildCap := 0;
  Self.FChildCnt := 0;
  if AOwner <> nil then
  begin
    Self.FOwner := AOwner;
    AOwner.AddComponent(Self)
  end
end;

destructor TComponent.Destroy;
var
  Slot:  ^Pointer;
  Child: TComponent;
begin
  { Release the owner's strong reference to each child in reverse order.
    Detaching FOwner first means the child's own Destroy (if this release
    takes it to zero) skips the RemoveComponent call-back into this object,
    which is already being torn down.  Releasing — rather than Free — is what
    keeps a child alive that the caller still holds a reference to: the owner
    only drops its hold, it does not force destruction. }
  while Self.FChildCnt > 0 do
  begin
    Slot   := Pointer(Self.FChildren) + (Self.FChildCnt - 1) * SizeOf(Pointer);
    Child  := TComponent(Slot^);
    Slot^  := nil;
    Self.FChildCnt := Self.FChildCnt - 1;
    if Child <> nil then
    begin
      Child.FOwner := nil;
      _ClassRelease(Pointer(Child))
    end
  end;
  FreeMem(Self.FChildren);
  Self.FChildren := nil;
  { Detach from owner so its array does not keep a dangling pointer.  This
    object's strong ref held by the owner is the one that just reached zero,
    so RemoveComponent must only unlink the slot — it must not release again. }
  if Self.FOwner <> nil then
    Self.FOwner.RemoveComponent(Self)
end;

procedure SplitIntoList(const S: string; ASep: Int; AList: TStringList);
var
  I:     Int;
  Start: Int;
begin
  { Each segment between separators is added verbatim — leading and trailing
    whitespace is preserved. }
  AList.Clear();
  Start := 0;
  I     := 0;
  while I < Length(S) do
  begin
    if OrdAt(S, I) = ASep then
    begin
      AList.Add(Copy(S, Start, I - Start));
      Start := I + 1;
    end;
    I := I + 1;
  end;
  if Start < Length(S) then
    AList.Add(Copy(S, Start, Length(S) - Start));
end;

procedure SplitLinesIntoList(const S: string; AList: TStringList);
var
  I:     Int;
  Start: Int;
begin
  { Line-splitter for TStringList.Text / LoadFromFile.  A line ends at LF,
    CR LF or a lone CR.  Each line is added verbatim — leading and trailing
    whitespace is part of the line and must be preserved (standard TStringList
    semantics).  Trimming here previously stripped indentation, which silently
    corrupted any whitespace-significant text round-tripped through Text. }
  AList.Clear();
  Start := 0;
  I     := 0;
  while I < Length(S) do
  begin
    if (OrdAt(S, I) = 10) or (OrdAt(S, I) = 13) then
    begin
      AList.Add(Copy(S, Start, I - Start));
      if (OrdAt(S, I) = 13) and (I + 1 < Length(S)) and (OrdAt(S, I + 1) = 10) then
        I := I + 1;
      Start := I + 1;
    end;
    I := I + 1;
  end;
  if Start < Length(S) then
    AList.Add(Copy(S, Start, Length(S) - Start));
end;


{ ================================================================== }
{ TStringList                                                          }
{ ================================================================== }

procedure TStringList.Grow;
var
  NewCap: Int;
  OldCap: Int;
begin
  OldCap := Self.FCapacity;
  if OldCap = 0 then
    NewCap := 4
  else
    NewCap := OldCap * 2;
  Self.FStrings  := ReallocMem(Self.FStrings, NewCap * SizeOf(string));
  Self.FObjects  := ReallocMem(Self.FObjects, NewCap * SizeOf(Pointer));
  { Zero-initialise new string slots so ARC release of "old" value is safe }
  ZeroMem(Pointer(Self.FStrings) + OldCap * SizeOf(string),
          (NewCap - OldCap) * SizeOf(string));
  Self.FCapacity := NewCap
end;

function TStringList.Compare(const S1: string; const S2: string): Int32;
begin
  if Self.FCaseSensitive then
    Result := CompareStr(S1, S2)
  else
    Result := CompareText(S1, S2)
end;

{ Equality-only comparison for hash probing.  Cheaper than Compare: both
  RTL helpers reject on length before touching the bytes. }
function TStringList.KeyEquals(const S1: string; const S2: string): Boolean;
begin
  if Self.FCaseSensitive then
    Result := S1 = S2
  else
    Result := SameText(S1, S2)
end;

{ FNV-1a over the string bytes, folding A..Z to a..z when the list is
  case-insensitive so equal-modulo-case keys land in the same bucket. }
function TStringList.HashOf(const S: string): Int32;
var
  I: Int;
  C: Int;
begin
  Result := -2128831035;   { FNV offset basis 2166136261 as signed 32-bit }
  for I := 0 to Length(S) - 1 do
  begin
    C := Ord(S[I]);
    if (not Self.FCaseSensitive) and (C >= 65) and (C <= 90) then
      C := C + 32;
    Result := (Result xor C) * 16777619;
  end;
end;

procedure TStringList.HashInvalidate;
begin
  if Self.FHashSlots <> nil then
  begin
    FreeMem(Self.FHashSlots);
    Self.FHashSlots := nil;
  end;
  Self.FHashCap  := 0;
  Self.FHashUsed := 0;
end;

{ Insert list index AIdx into the hash table.  A slot already holding an
  equal key is left untouched so IndexOf keeps returning the first-added
  occurrence (overload registration relies on this). }
procedure TStringList.HashInsertIdx(AIdx: Int);
var
  Slot:  Int;
  SlotP: ^Int;
  SPtr:  ^string;
  NPtr:  ^string;
begin
  NPtr := Pointer(Self.FStrings) + AIdx * SizeOf(string);
  Slot := Self.HashOf(NPtr^) and (Self.FHashCap - 1);
  while True do
  begin
    SlotP := Pointer(Self.FHashSlots) + Slot * SizeOf(Int);
    if SlotP^ = -1 then
    begin
      SlotP^ := AIdx;
      Self.FHashUsed := Self.FHashUsed + 1;
      Exit;
    end;
    SPtr := Pointer(Self.FStrings) + SlotP^ * SizeOf(string);
    if Self.KeyEquals(NPtr^, SPtr^) then
      Exit;   { duplicate key — keep the first-added index }
    Slot := (Slot + 1) and (Self.FHashCap - 1);
  end;
end;

{ (Re)build the table at <= 50% load so probe chains stay short and the
  probe loop in Find always terminates on an empty slot. }
procedure TStringList.HashRebuild;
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
  Self.FHashUsed  := 0;
  for I := 0 to Cap - 1 do
  begin
    P  := Pointer(Self.FHashSlots) + I * SizeOf(Int);
    P^ := -1;
  end;
  for I := 0 to Self.FCount - 1 do
    Self.HashInsertIdx(I);
end;

function SortCompareStr(const A: string; const B: string): Int32;
begin
  Result := CompareStr(A, B)
end;

function SortCompareText(const A: string; const B: string): Int32;
begin
  Result := CompareText(A, B)
end;

procedure TStringList.Sort;
begin
  if Self.FCaseSensitive then
    Self.CustomSort(@SortCompareStr)
  else
    Self.CustomSort(@SortCompareText)
end;

procedure TStringList.SetSorted(AValue: Boolean);
begin
  if AValue <> Self.FSorted then
  begin
    Self.FSorted := AValue;
    Self.HashInvalidate();
    { a list made sorted must BE sorted: Find and Add binary-search it.  The
      entries already there were left in insertion order, so lookups missed
      and the order came from whatever filled the list (a directory
      listing came back in filesystem order). }
    if AValue then
      Self.Sort();
  end;
end;

procedure TStringList.SetCaseSensitive(AValue: Boolean);
begin
  if AValue <> Self.FCaseSensitive then
  begin
    Self.FCaseSensitive := AValue;
    Self.HashInvalidate();
    { a sorted list's order depends on the comparison }
    if Self.FSorted then
      Self.Sort();
  end;
end;

function TStringList.FindSorted(const S: string; var Idx: Int): Boolean;
var
  Lo:   Int;
  Hi:   Int;
  Mid:  Int;
  Cmp:  Int;
  Ptr:  ^string;
begin
  { Compare against the slot in place via the CompareStr/CompareText
    builtins (raw-pointer RTL calls, no ARC): copying the probe string
    into a local and dispatching through Compare cost several ARC
    operations per binary-search step on the hottest lookup path. }
  Lo := 0;
  Hi := Self.FCount - 1;
  while Lo <= Hi do
  begin
    Mid := (Lo + Hi) div 2;
    Ptr := Pointer(Self.FStrings) + Mid * SizeOf(string);
    if Self.FCaseSensitive then
      Cmp := CompareStr(S, Ptr^)
    else
      Cmp := CompareText(S, Ptr^);
    if Cmp = 0 then
    begin
      Idx    := Mid;
      Result := True;
      Exit
    end
    else if Cmp < 0 then
      Hi := Mid - 1
    else
      Lo := Mid + 1
  end;
  Idx    := Lo;
  Result := False
end;

constructor TStringList.Create;
begin
  Self.FCaseSensitive := True;
  Self.FSorted        := False;
  Self.FDuplicates    := dupAccept
end;

destructor TStringList.Destroy;
var
  I:   Int;
  Ptr: ^string;
begin
  { Release all strings before freeing the backing store }
  I := 0;
  while I < Self.FCount do
  begin
    Ptr  := Pointer(Self.FStrings) + I * SizeOf(string);
    Ptr^ := nil;
    I    := I + 1
  end;
  FreeMem(Self.FStrings);
  FreeMem(Self.FObjects);
  Self.FStrings  := nil;
  Self.FObjects  := nil;
  Self.FCount    := 0;
  Self.FCapacity := 0;
  Self.HashInvalidate()
end;

function TStringList.Add(S: string): Int;
var
  Idx:  Int;
  StrP: ^string;
  ObjP: ^Pointer;
begin
  if Self.FSorted then
  begin
    Self.FindSorted(S, Idx);
    if (Self.FDuplicates = dupIgnore) and
       (Idx < Self.FCount) then
    begin
      { Check for exact match at Idx }
      StrP := Pointer(Self.FStrings) + Idx * SizeOf(string);
      if Self.Compare(S, StrP^) = 0 then
      begin
        Result := Idx;
        Exit
      end
    end;
    Self.Insert(Idx, S);
    Result := Idx
  end
  else
  begin
    if Self.FCount = Self.FCapacity then
      Self.Grow();
    StrP        := Pointer(Self.FStrings) + Self.FCount * SizeOf(string);
    ObjP        := Pointer(Self.FObjects) + Self.FCount * SizeOf(Pointer);
    StrP^       := S;
    ObjP^       := nil;
    Result      := Self.FCount;
    Self.FCount := Self.FCount + 1;
    { Keep the hash index live across appends; once the table would pass
      50% load, drop it and let the next Find rebuild at double size. }
    if Self.FHashCap > 0 then
    begin
      if (Self.FHashUsed + 1) * 2 > Self.FHashCap then
        Self.HashInvalidate()
      else
        Self.HashInsertIdx(Result);
    end;
  end
end;

procedure TStringList.AddObject(S: string; AObject: Pointer);
var
  Idx:  Int;
  ObjP: ^Pointer;
begin
  Idx  := Self.Add(S);
  ObjP := Pointer(Self.FObjects) + Idx * SizeOf(Pointer);
  ObjP^ := AObject
end;

function TStringList.Find(const S: string; var Index: Int): Boolean;
const
  cHashThreshold = 16;   { below this a linear scan beats building a table }
var
  I:     Int;
  Ptr:   ^string;
  Slot:  Int;
  SlotP: ^Int;
begin
  if Self.FSorted then
    Result := Self.FindSorted(S, Index)
  else if Self.FCount >= cHashThreshold then
  begin
    { Hash probe for large unsorted lists.  The table is at most half
      full (HashRebuild / the Add guard), so an empty slot terminates
      every probe chain. }
    if Self.FHashCap = 0 then
      Self.HashRebuild();
    Slot := Self.HashOf(S) and (Self.FHashCap - 1);
    while True do
    begin
      SlotP := Pointer(Self.FHashSlots) + Slot * SizeOf(Int);
      if SlotP^ = -1 then
      begin
        Index := -1;
        Exit(False);
      end;
      Ptr := Pointer(Self.FStrings) + SlotP^ * SizeOf(string);
      if Self.KeyEquals(S, Ptr^) then
      begin
        Index := SlotP^;
        Exit(True);
      end;
      Slot := (Slot + 1) and (Self.FHashCap - 1);
    end;
  end
  else
  begin
    { Linear search for small unsorted list }
    I := 0;
    while I < Self.FCount do
    begin
      Ptr := Pointer(Self.FStrings) + I * SizeOf(string);
      if Self.Compare(S, Ptr^) = 0 then
      begin
        Index  := I;
        Result := True;
        Exit
      end;
      I := I + 1
    end;
    Index  := -1;
    Result := False
  end
end;

function TStringList.IndexOf(const S: string): Int;
var
  Idx: Int;
begin
  if Self.Find(S, Idx) then
    Result := Idx
  else
    Result := -1
end;

function TStringList.Get(AIndex: Int): string;
var
  Ptr: ^string;
begin
  Ptr    := Pointer(Self.FStrings) + AIndex * SizeOf(string);
  Result := Ptr^
end;

procedure TStringList.Put(AIndex: Int; S: string);
var
  Ptr: ^string;
begin
  Ptr  := Pointer(Self.FStrings) + AIndex * SizeOf(string);
  Ptr^ := S;
  Self.HashInvalidate()
end;

function TStringList.GetObject(AIndex: Int): Pointer;
var
  Ptr: ^Pointer;
begin
  Ptr    := Pointer(Self.FObjects) + AIndex * SizeOf(Pointer);
  Result := Ptr^
end;

procedure TStringList.SetObject(AIndex: Int; AObject: Pointer);
var
  Ptr: ^Pointer;
begin
  Ptr  := Pointer(Self.FObjects) + AIndex * SizeOf(Pointer);
  Ptr^ := AObject
end;

procedure TStringList.Delete(AIndex: Int);
var
  I:    Int;
  SDst: ^string;
  SSrc: ^string;
  ODst: ^Pointer;
  OSrc: ^Pointer;
begin
  I := AIndex;
  while I < Self.FCount - 1 do
  begin
    SDst  := Pointer(Self.FStrings) + I * SizeOf(string);
    SSrc  := Pointer(Self.FStrings) + (I + 1) * SizeOf(string);
    ODst  := Pointer(Self.FObjects) + I * SizeOf(Pointer);
    OSrc  := Pointer(Self.FObjects) + (I + 1) * SizeOf(Pointer);
    SDst^ := SSrc^;
    ODst^ := OSrc^;
    I     := I + 1
  end;
  { Release the last (duplicate) string slot and clear the object slot }
  SDst  := Pointer(Self.FStrings) + (Self.FCount - 1) * SizeOf(string);
  SDst^ := nil;
  ODst  := Pointer(Self.FObjects) + (Self.FCount - 1) * SizeOf(Pointer);
  ODst^ := nil;
  Self.FCount := Self.FCount - 1;
  Self.HashInvalidate()
end;

procedure TStringList.Clear;
var
  I:   Int;
  Ptr: ^string;
begin
  I := 0;
  while I < Self.FCount do
  begin
    Ptr  := Pointer(Self.FStrings) + I * SizeOf(string);
    Ptr^ := nil;
    I    := I + 1
  end;
  Self.FCount := 0;
  Self.HashInvalidate()
end;

procedure TStringList.Insert(AIndex: Int; S: string);
var
  I:    Int;
  SDst: ^string;
  SSrc: ^string;
  ODst: ^Pointer;
  OSrc: ^Pointer;
  Ptr:  ^string;
  OPtr: ^Pointer;
begin
  if Self.FCount = Self.FCapacity then
    Self.Grow();
  { Shift elements right from FCount-1 down to AIndex }
  I := Self.FCount;
  while I > AIndex do
  begin
    SDst  := Pointer(Self.FStrings) + I * SizeOf(string);
    SSrc  := Pointer(Self.FStrings) + (I - 1) * SizeOf(string);
    ODst  := Pointer(Self.FObjects) + I * SizeOf(Pointer);
    OSrc  := Pointer(Self.FObjects) + (I - 1) * SizeOf(Pointer);
    SDst^ := SSrc^;
    ODst^ := OSrc^;
    I     := I - 1
  end;
  { Zero the source slot that was shifted (now duplicated at AIndex+1) }
  SSrc  := Pointer(Self.FStrings) + AIndex * SizeOf(string);
  SSrc^ := nil;  { release the "old" value ARC wrote there during shift }
  { Write the new string at AIndex }
  Ptr   := Pointer(Self.FStrings) + AIndex * SizeOf(string);
  OPtr  := Pointer(Self.FObjects) + AIndex * SizeOf(Pointer);
  Ptr^  := S;
  OPtr^ := nil;
  Self.FCount := Self.FCount + 1;
  Self.HashInvalidate()
end;

procedure TStringList.AddStrings(ASource: TStringList);
var
  I: Int;
begin
  I := 0;
  while I < ASource.FCount do
  begin
    Self.Add(ASource.Get(I));
    I := I + 1
  end;
end;

function TStringList.GetText: string;
var
  SB:  TStringBuilder;
  I:   Int;
  Ptr: ^string;
begin
  SB := TStringBuilder.Create();
  try
    I := 0;
    while I < Self.FCount do
    begin
      Ptr := Pointer(Self.FStrings) + I * SizeOf(string);
      SB.AppendLine(Ptr^);
      I := I + 1
    end;
    Result := SB.ToString();
  finally
    SB.Free()
  end
end;

procedure TStringList.SetText(AText: string);
begin
  Self.Clear();
  SplitLinesIntoList(AText, Self)
end;

procedure TStringList.LoadFromFile(APath: string);
begin
  Self.SetText(ReadFile(APath))
end;

procedure TStringList.SaveToFile(APath: string);
begin
  WriteFile(APath, Self.GetText())
end;

function TStringList.GetEnumerator: TStringListEnumerator;
begin
  Result := TStringListEnumerator.Create(Self)
end;

procedure TStringList.CustomSort(ACompare: TStringListSortCompare);
var
  { Iterative bottom-up merge sort on the string+object arrays }
  Width:  Int;
  Lo:     Int;
  Mid:    Int;
  Hi:     Int;
  N:      Int;
  { merge workspace }
  TmpStr: ^string;
  TmpObj: ^Pointer;
  I:      Int;
  J:      Int;
  K:      Int;
  SA:     ^string;
  SB:     ^string;
  OA:     ^Pointer;
  OB:     ^Pointer;
  WS:     ^string;
  WO:     ^Pointer;
  DS:     ^string;
  DO_:    ^Pointer;
begin
  N := Self.FCount;
  if N < 2 then Exit;
  TmpStr := GetMem(N * SizeOf(string));
  TmpObj := GetMem(N * SizeOf(Pointer));
  ZeroMem(TmpStr, N * SizeOf(string));
  ZeroMem(TmpObj, N * SizeOf(Pointer));
  Width := 1;
  while Width < N do
  begin
    Lo := 0;
    while Lo < N do
    begin
      Mid := Lo + Width;
      if Mid > N then Mid := N;
      Hi  := Lo + Width * 2;
      if Hi > N then Hi := N;
      { merge [Lo..Mid) and [Mid..Hi) into TmpStr/TmpObj }
      I := Lo;
      J := Mid;
      K := Lo;
      while (I < Mid) and (J < Hi) do
      begin
        SA := Pointer(Self.FStrings) + I * SizeOf(string);
        SB := Pointer(Self.FStrings) + J * SizeOf(string);
        if ACompare(SA^, SB^) <= 0 then
        begin
          WS  := Pointer(TmpStr) + K * SizeOf(string);
          WO  := Pointer(TmpObj) + K * SizeOf(Pointer);
          OA  := Pointer(Self.FObjects) + I * SizeOf(Pointer);
          WS^ := SA^;
          WO^ := OA^;
          I   := I + 1
        end
        else
        begin
          WS  := Pointer(TmpStr) + K * SizeOf(string);
          WO  := Pointer(TmpObj) + K * SizeOf(Pointer);
          OB  := Pointer(Self.FObjects) + J * SizeOf(Pointer);
          WS^ := SB^;
          WO^ := OB^;
          J   := J + 1
        end;
        K := K + 1
      end;
      while I < Mid do
      begin
        SA  := Pointer(Self.FStrings) + I * SizeOf(string);
        OA  := Pointer(Self.FObjects) + I * SizeOf(Pointer);
        WS  := Pointer(TmpStr) + K * SizeOf(string);
        WO  := Pointer(TmpObj) + K * SizeOf(Pointer);
        WS^ := SA^;
        WO^ := OA^;
        I   := I + 1;
        K   := K + 1
      end;
      while J < Hi do
      begin
        SB  := Pointer(Self.FStrings) + J * SizeOf(string);
        OB  := Pointer(Self.FObjects) + J * SizeOf(Pointer);
        WS  := Pointer(TmpStr) + K * SizeOf(string);
        WO  := Pointer(TmpObj) + K * SizeOf(Pointer);
        WS^ := SB^;
        WO^ := OB^;
        J   := J + 1;
        K   := K + 1
      end;
      { copy merged run back }
      K := Lo;
      while K < Hi do
      begin
        WS  := Pointer(TmpStr) + K * SizeOf(string);
        WO  := Pointer(TmpObj) + K * SizeOf(Pointer);
        DS  := Pointer(Self.FStrings) + K * SizeOf(string);
        DO_ := Pointer(Self.FObjects) + K * SizeOf(Pointer);
        DS^ := WS^;
        DO_^ := WO^;
        K   := K + 1
      end;
      Lo := Lo + Width * 2
    end;
    Width := Width * 2
  end;
  { Release temp arrays — zero strings first so ARC doesn't double-release }
  I := 0;
  while I < N do
  begin
    WS  := Pointer(TmpStr) + I * SizeOf(string);
    WS^ := nil;
    I   := I + 1
  end;
  FreeMem(TmpStr);
  FreeMem(TmpObj);
  Self.HashInvalidate()
end;

function TStringList.GetCommaText: string;
var
  SB:   TStringBuilder;
  I:    Int;
  Item: string;
  Need: Boolean;
  J:    Int;
  Ch:   Int;
begin
  SB := TStringBuilder.Create();
  try
    I := 0;
    while I < Self.FCount do
    begin
      Item := Self.Get(I);
      { Quote if item contains comma, space, or double-quote }
      Need := False;
      J := 0;
      while J < Length(Item) do
      begin
        Ch := OrdAt(Item, J);
        if (Ch = Ord(',')) or (Ch = Ord(' ')) or (Ch = Ord('"')) then
        begin
          Need := True;
          Break
        end;
        J := J + 1
      end;
      if I > 0 then SB.AppendByte(Ord(','));
      if Need then
      begin
        { Wrap in double quotes; escape inner double-quotes as "" }
        SB.AppendByte(Ord('"'));
        J := 0;
        while J < Length(Item) do
        begin
          Ch := OrdAt(Item, J);
          if Ch = Ord('"') then
          begin
            SB.AppendByte(Ord('"'));
            SB.AppendByte(Ord('"'))
          end
          else
            SB.AppendByte(Ch);
          J := J + 1
        end;
        SB.AppendByte(Ord('"'))
      end
      else
        SB.Append(Item);
      I := I + 1
    end;
    Result := SB.ToString();
  finally
    SB.Free()
  end
end;

procedure TStringList.SetCommaText(const S: string);
var
  I:    Int;
  N:    Int;
  Item: string;
  InQ:  Boolean;
  Ch:   Int;
begin
  Self.Clear();
  N    := Length(S);
  I    := 0;
  Item := '';
  while I <= N do
  begin
    if I = N then
    begin
      Self.Add(Item);
      I := I + 1
    end
    else
    begin
      Ch := OrdAt(S, I);
      if Ch = Ord('"') then
      begin
        { quoted token }
        I    := I + 1;
        Item := '';
        InQ  := True;
        while (I < N) and InQ do
        begin
          Ch := OrdAt(S, I);
          if Ch = Ord('"') then
          begin
            if (I + 1 < N) and (OrdAt(S, I + 1) = Ord('"')) then
            begin
              { escaped double-quote }
              Item := Item + '"';
              I    := I + 2
            end
            else
            begin
              InQ := False;
              I   := I + 1
            end
          end
          else
          begin
            Item := Item + Chr(Ch);
            I    := I + 1
          end
        end;
        Self.Add(Item);
        { skip trailing comma if present }
        if (I < N) and (OrdAt(S, I) = Ord(',')) then
          I := I + 1;
        Item := ''
      end
      else if Ch = Ord(',') then
      begin
        Self.Add(Item);
        Item := '';
        I    := I + 1
      end
      else
      begin
        Item := Item + Chr(Ch);
        I    := I + 1
      end
    end
  end
end;

{ ================================================================== }
{ TCriticalSection                                                     }
{ ================================================================== }

constructor TCriticalSection.Create;
var P: Pointer;
begin
  P := Pointer(Self) + 8;
  ZeroMem(P, 64);
  pthread_mutex_init(P, nil)
end;

destructor TCriticalSection.Destroy;
var P: Pointer;
begin
  P := Pointer(Self) + 8;
  pthread_mutex_destroy(P)
end;

procedure TCriticalSection.Enter;
var P: Pointer;
begin
  P := Pointer(Self) + 8;
  pthread_mutex_lock(P)
end;

function TCriticalSection.TryEnter: Boolean;
var P: Pointer;
begin
  P := Pointer(Self) + 8;
  Result := pthread_mutex_trylock(P) = 0
end;

procedure TCriticalSection.Leave;
var P: Pointer;
begin
  P := Pointer(Self) + 8;
  pthread_mutex_unlock(P)
end;

{ ================================================================== }
{ TEvent                                                               }
{ ================================================================== }

{ The per-OS park seam from rtl.platform.layout.<os> (futex, _umtx_op,
  a condition variable, WaitOnAddress): _ParkWait blocks while the 32-bit
  word at AAddr equals AExpected, at most for the relative timespec at ATs,
  and may return early. }
procedure _ParkWait(AAddr: Pointer; AExpected: Int32; ATs: Pointer);
  external name '_ParkWait';
procedure _ParkWake(AAddr: Pointer; ACount: Int32);
  external name '_ParkWake';
function _ClockMonotonicId: Int32; external name '_ClockMonotonicId';
function _EventClockGetTime(AClockId: Int32; ATs: Pointer): Int32;
  external name 'clock_gettime';

type
  TEventTimeSpec = record
    Sec: Int64;
    NSec: Int64;
  end;

function EventNowNs: Int64;
var
  Ts: TEventTimeSpec;
begin
  Ts.Sec := 0;
  Ts.NSec := 0;
  _EventClockGetTime(_ClockMonotonicId(), @Ts);
  Result := Ts.Sec * Int64(1000000000) + Ts.NSec
end;

constructor TEvent.Create(AManualReset, AInitialState: Boolean);
begin
  Self.FLock := TCriticalSection.Create();
  Self.FManualReset := AManualReset;
  Self.FSignalled := AInitialState
end;

procedure TEvent.SetEvent;
begin
  Self.FLock.Enter();
  Self.FSignalled := True;
  Self.FGeneration := Self.FGeneration + 1;
  Self.FLock.Leave();
  _ParkWake(@Self.FGeneration, High(Int32))
end;

procedure TEvent.ResetEvent;
begin
  Self.FLock.Enter();
  Self.FSignalled := False;
  Self.FLock.Leave()
end;

function TEvent.WaitFor(ATimeout: UInt32): TWaitResult;
var
  Seen: Int32;
  Deadline, Left: Int64;
  Ts: TEventTimeSpec;
begin
  Deadline := 0;
  if ATimeout <> INFINITE then
    Deadline := EventNowNs() + Int64(ATimeout) * Int64(1000000);
  while True do
  begin
    Self.FLock.Enter();
    if Self.FSignalled then
    begin
      if not Self.FManualReset then
        Self.FSignalled := False;
      Self.FLock.Leave();
      Exit(wrSignaled)
    end;
    Seen := Self.FGeneration;
    Self.FLock.Leave();
    if ATimeout = INFINITE then
      { a park is always bounded; an unlimited wait parks a second at a time }
      Left := Int64(1000000000)
    else
    begin
      Left := Deadline - EventNowNs();
      if Left <= 0 then
        Exit(wrTimeout)
    end;
    Ts.Sec := Left div Int64(1000000000);
    Ts.NSec := Left mod Int64(1000000000);
    _ParkWait(@Self.FGeneration, Seen, @Ts)
  end
end;

{ ================================================================== }
{ TThread                                                              }
{ ================================================================== }

type
  TThreadRunMethod = procedure of object;

threadvar
  { The TThread whose Execute this OS thread runs (nil on a thread no
    TThread started).  Not a counted reference. }
  CurrentThreadObj: Pointer;

var
  { OS threads whose TThread was destroyed on the thread itself: a thread
    cannot join itself, so its handle is parked here and joined by the next
    Start, or when the unit finalizes.  Each such thread has finished
    Execute and is only returning, so the join is brief. }
  ParkedLock: TCriticalSection;
  ParkedHandles: array of Int64;

procedure JoinParkedThreads;
var
  Handles: array of Int64;
  I: Int;
begin
  if ParkedLock = nil then
    Exit;
  ParkedLock.Enter();
  Handles := ParkedHandles;
  ParkedHandles := nil;
  ParkedLock.Leave();
  for I := 0 to Length(Handles) - 1 do
    pthread_join(Handles[I], nil)
end;

procedure ParkThread(AHandle: Int64);
var
  N: Int;
begin
  { a thread destroyed on itself after the unit finalized: the process is
    exiting, nothing is left to join it }
  if ParkedLock = nil then
    Exit;
  ParkedLock.Enter();
  N := Length(ParkedHandles);
  SetLength(ParkedHandles, N + 1);
  ParkedHandles[N] := AHandle;
  ParkedLock.Leave()
end;

constructor TThread.Create(ACreateSuspended: Boolean);
begin
  Self.FHandle := 0;
  Self.FFinished := False;
  Self.FTerminated := False;
  Self.FFreeOnTerminate := False;
  Self.FStackSize := 0;
  Self.FStartWhenConstructed := not ACreateSuspended
end;

procedure TThread.AfterConstruction;
begin
  inherited AfterConstruction();
  if Self.FStartWhenConstructed then
  begin
    Self.FStartWhenConstructed := False;
    Self.Start()
  end
end;

destructor TThread.Destroy;
begin
  if Self.FHandle = 0 then
    Exit;
  { As Delphi's TThread: ask a still-running worker to stop before joining
    it.  Without the Terminate, releasing the last reference to a thread
    that loops until Terminated waited for it for ever. }
  if not Self.FFinished then
    Self.Terminate();
  if CurrentThreadObj = Pointer(Self) then
  begin
    { destroyed on its own thread (FreeOnTerminate, or a reference Execute
      held when the owner let go): it cannot join itself.  Clearing the
      thread's marker tells Run that the instance is gone. }
    ParkThread(Self.FHandle);
    Self.FHandle := 0;
    CurrentThreadObj := nil
  end
  else
    { joined even when Finished, so the OS thread's resources are freed }
    Self.WaitFor()
end;

procedure TThread.Execute;
begin
end;

{ The OS thread's start routine.  A method takes Self where a start routine
  takes its argument (the first argument register, on every target), so
  the system is handed Run's code and the instance as the argument.
  Running as a method is what keeps the worker off the instance's reference
  count: a call on Self takes no reference, where a call through a cast
  pointer is held for its duration -- and a worker holding the instance for
  the whole of Execute kept a released thread running
  (BUG-20261113-thread-trampoline-pins-receiver).  Only FreeOnTerminate
  gives the worker a reference, taken by Start and released here.

  Without one, Execute's own release of a reference it held when the owner
  let go can destroy the instance on this thread, before Execute returns;
  Destroy then clears CurrentThreadObj, and Run leaves the freed instance
  alone. }
procedure TThread.Run;
begin
  CurrentThreadObj := Pointer(Self);
  try
    Self.Execute()
  finally
    if CurrentThreadObj = Pointer(Self) then
    begin
      Self.FFinished := True;
      { the last touch of the instance: this release may destroy it }
      if Self.FFreeOnTerminate then
        _ClassRelease(Pointer(Self))
    end;
    CurrentThreadObj := nil
  end
end;

procedure TThread.Start;
var
  Entry: TThreadRunMethod;
  H: Int64;
  Size: Int64;
  Rc: Int32;
begin
  if Self.FHandle <> 0 then Exit;
  JoinParkedThreads();
  Entry := @Self.Run;
  { the thread's own reference, taken here so the owner cannot drop the
    last one before the thread is running }
  if Self.FFreeOnTerminate then
    _ClassAddRef(Pointer(Self));
  H := 0;
  Size := Self.FStackSize;
  if Size = 0 then
    Size := DefaultThreadStackSize;
  Rc := CreateThreadWithStack(@H, Size, PPointer(@Entry)^, Pointer(Self));
  if Rc <> 0 then
  begin
    { no thread will release its reference.  It is never the last one: the
      caller holds the instance, in AfterConstruction too }
    if Self.FFreeOnTerminate then
      _ClassRelease(Pointer(Self));
    raise EThread.Create('Thread creation error: ' + SysErrorMessage(Rc))
  end;
  Self.FHandle := H
end;

procedure TThread.SetFreeOnTerminate(AValue: Boolean);
begin
  if Self.FHandle <> 0 then
    raise Exception.Create('TThread.FreeOnTerminate must be set before the thread starts');
  Self.FFreeOnTerminate := AValue
end;

procedure TThread.SetStackSize(AValue: Int64);
begin
  if Self.FHandle <> 0 then
    raise EThread.Create('TThread.StackSize must be set before the thread starts');
  if AValue < 0 then
    raise EThread.Create('TThread.StackSize must not be negative');
  Self.FStackSize := AValue
end;

procedure TThread.Terminate;
begin
  Self.FTerminated := True
end;

procedure TThread.WaitFor;
begin
  { Checked before the handle: the thread can be running before Start has
    stored the handle pthread_create returned. }
  if CurrentThreadObj = Pointer(Self) then
    raise Exception.Create('TThread.WaitFor called from the thread itself');
  if Self.FHandle = 0 then
    Exit;
  pthread_join(Self.FHandle, nil);
  Self.FHandle := 0
end;

{ ================================================================== }
{ TStringListEnumerator                                                }
{ ================================================================== }

constructor TStringListEnumerator.Create(AList: TStringList);
begin
  Self.FList  := AList;
  Self.FIndex := -1
end;

function TStringListEnumerator.MoveNext: Boolean;
begin
  Self.FIndex := Self.FIndex + 1;
  Result := Self.FIndex < Self.FList.Count
end;

function TStringListEnumerator.GetCurrent: string;
begin
  Result := Self.FList.Get(Self.FIndex)
end;

initialization
  ParkedLock := TCriticalSection.Create();

finalization
  JoinParkedThreads();
  ParkedLock := nil;

end.
