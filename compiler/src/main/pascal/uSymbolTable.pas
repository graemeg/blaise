{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit uSymbolTable;

interface

uses
  Classes, SysUtils, contnrs, Generics.Collections;

type
  { Member visibility — class/record field, method, and property access scope.
    Default (a member declared before any visibility keyword) is mvPublic, to
    match Blaise's previous behaviour where visibility was parsed but never
    enforced (everything was effectively public).
      mvPublic / mvPublished — visible everywhere the type is.
      mvPrivate              — visible only within the declaring UNIT
                               (classic Pascal unit-scoped privacy).
      mvProtected            — as mvPrivate plus descendant types' methods,
                               regardless of unit.
      mvStrictPrivate        — visible only from the declaring TYPE's methods.
      mvStrictProtected      — declaring type plus its descendants' methods.
    Declared here (not in uAST) so the symbol-table descriptors can carry it;
    uAST uses uSymbolTable, so the type flows up to the AST member decls. }
  TMemberVisibility = (
    mvPublic,
    mvPrivate,
    mvProtected,
    mvPublished,
    mvStrictPrivate,
    mvStrictProtected
  );

  { ------------------------------------------------------------------ }
  {  Type descriptors                                                   }
  { ------------------------------------------------------------------ }

  TTypeKind = (
    tyInteger,    { Int32  — 32-bit signed }
    tyInt64,      { Int64  — 64-bit signed }
    tyUInt32,     { UInt32 — 32-bit unsigned }
    tyUInt64,     { UInt64 / QWord — 64-bit unsigned }
    tySmallInt,   { SmallInt / Int16 — 16-bit signed }
    tyWord,       { Word / UInt16 — 16-bit unsigned }
    tyByte,       { Byte   — 8-bit unsigned }
    tyBoolean,    { Boolean — stored as byte, 0/1 only }
    tyString,     { ARC-managed UTF-8 string }
    tyRecord,     { Stack-allocated aggregate (Phase 2) }
    tyClass,      { Heap-allocated, single-inheritance (Phase 2) }
    tyInterface,  { Zero-GUID interface reference (Phase 3) }
    tyVoid,       { No value — used as procedure return type }
    tyNil,        { Pseudo-type for the nil literal; compatible with tyClass }
    tyPointer,    { Typed or untyped pointer — 8 bytes; see TPointerTypeDesc }
    tyEnum,       { Enumeration type — stored as a 32-bit Integer; see TEnumTypeDesc }
    tyOpenArray,   { Open-array parameter — two-register ABI: data ptr + high index }
    tyStaticArray, { Fixed-size array: stack-allocated, compile-time bounds }
    tyDynArray,    { Dynamic array: heap-allocated, ref-counted, runtime length }
    tyPChar, { Opaque C pointer for interop: PChar(str) / string(pchar) }
    tySet,   { Bit-set over an enum base type — 32-bit (≤32 members) or 64-bit (≤64) }
    tyProcedural, { Bare procedural pointer — 8 bytes; see TProceduralTypeDesc.
                   Not 'of object' (method ptr), not 'reference to' (closure). }
    tyDouble,    { 64-bit IEEE 754 float }
    tySingle,    { 32-bit IEEE 754 float }
    tyMetaClass, { 'class of TFoo' — typeinfo pointer, see TMetaClassTypeDesc }
    tyInt8       { Int8 — 8-bit signed (appended: existing ordinals stay put) }
  );

  TSymbol = class;

  TTypeDesc = class
  public
    Kind: TTypeKind;
    Name: string;
    { Name of the unit that declared this named type (empty for builtins and
      program-scope types).  Set by TSymbolTable.Define when the type symbol is
      registered.  Codegen mangles the type's storage symbols (typeinfo,
      vtable, _FieldCleanup, itab) with this owner so two used units exporting a
      same-named type emit distinct, non-colliding symbols. }
    OwningUnit: string;
    { The program-wide name of a type declared inside a routine ('TRec$1'),
      which TypeKeyName returns; empty for any other type.  Two routines may
      declare different types of one name, so the bare name does not identify
      a local type.  Set by TSymbolTable.KeyLocalType. }
    LocalKey: string;
    { A type that contains a static array indexed by an enumeration: the key it
      is registered under, 'array[0..2:TEn] of T', which TypeKeyName returns,
      and the same type without the enumeration, 'array[0..2] of T'.  Name is
      the plain type's.  '' and nil for any other type.  The two, and two that
      differ only in the enumeration, are one type everywhere but in an index
      (PlainType, SameType; ADR-0152). }
    IndexKey: string;
    [Unretained] Plain: TTypeDesc;
    { True when this descriptor was created for a NAMED integer subrange
      (type TIdx = lo..hi;).  Layout/Kind/RawSize remain those of the narrowest
      fitting standard integer type — the value behaves as an ordinary unchecked
      int — but the lo..hi bounds are retained as compile-time metadata so the
      array-index resolver can fold array[TIdx] -> array[lo..hi] and the
      semantic pass can range-check a CONSTANT stored into the subrange
      (CheckConstValueInRange).  A non-constant value is still unchecked:
      there is no runtime range check.  Codegen and IsNumeric/IsOrdinal do
      not consult these. }
    IsSubrange: Boolean;
    SubrangeLow: Int64;
    SubrangeHigh: Int64;
    { The TGenericInstance (uAST) this descriptor was instantiated as, or nil
      for a type that is not a generic instance.  Set by uSemantic; lets a
      lookup that returns the type report the instance as used (see
      TUsesChainProvider.NoteInstanceUse). }
    GenericInst: TObject;
    function IsNumeric: Boolean;
    function IsFloat: Boolean;
    function IsString: Boolean;
    function IsOrdinal: Boolean;
    { True when this type may index an array subscript: any integer-family
      type, an enum, or Boolean (a 2-element ordinal).  Floats are numeric
      but not valid indices; historically IsNumeric was used here and let
      them slip through — index checks should prefer this predicate. }
    function IsArrayIndex: Boolean;
    function IsRecord: Boolean;
    { True when a value of this type transitively contains any ARC-managed
      leaf: a string, class, interface, dynamic array or 'reference to'
      closure, a static array of managed elements (at any nesting depth), or
      a record with such content.  The one copy of the rule: the backends'
      ArcTypeHasManagedContent delegates here, and the semantic pass uses it
      to refuse a raw byte copy (Move) that would bypass reference counting. }
    function HasManagedContent: Boolean;
    { True byte size of a value: 1 for Byte/Boolean, 4 for Integer/Single, 8
      for pointer/string/Int64/Double, sum-of-fields for records (with natural
      alignment padding).  Currently identical to RawSize. }
    function ByteSize: Int;
    { Natural alignment requirement: 1 for Byte/Boolean, 4 for Integer, 8 for
      pointer/string/Int64.  Used to pad field offsets inside records and to
      align stack slots. }
    function AllocAlign: Int;
    { Same as ByteSize.  Retained for call sites that semantically want
      "storage footprint of a single value" — e.g. static-array element
      stride. }
    function RawSize: Int;
  end;

  { Typed or untyped pointer descriptor.
    BaseType = nil means untyped 'Pointer'; non-nil means '^BaseType'. }
  TPointerTypeDesc = class(TTypeDesc)
  public
    [Unretained] BaseType: TTypeDesc;  { not owned; nil = untyped Pointer }
  end;

  { Metaclass descriptor — 'class of TFoo'.  The runtime value of any
    metaclass-typed expression is the typeinfo pointer of a class
    descended from BaseClass.  Stored as a pointer (8 bytes). }
  TMetaClassTypeDesc = class(TTypeDesc)
  public
    [Unretained] BaseClass: TTypeDesc;  { not owned; the class type after 'class of' }
  end;

  { Open-array parameter descriptor.
    Carries the element type; the two-register ABI (data ptr + high index)
    is handled entirely in the parser, semantic pass, and codegen. }
  TOpenArrayTypeDesc = class(TTypeDesc)
  public
    [Unretained] ElementType: TTypeDesc;  { not owned }
  end;

  { Dynamic array descriptor: heap-allocated, reference-counted, runtime length.
    Layout: [refcount:4][length:4][element 0][element 1]...
    The variable slot holds a pointer to element 0 (nil = empty/unassigned).
    Element access: data_ptr + I × ElementType.RawSize.
    Length is stored at data_ptr − 4; RefCount at data_ptr − 8. }
  TDynArrayTypeDesc = class(TTypeDesc)
  public
    [Unretained] ElementType: TTypeDesc;  { not owned }
  end;

  { Static array descriptor: fixed-size, stack-allocated, compile-time bounds.
    Element access: base_ptr + (I − LowBound) × ElementType.ByteSize. }
  TStaticArrayTypeDesc = class(TTypeDesc)
  public
    [Unretained] ElementType: TTypeDesc;  { not owned }
    LowBound:    Int;
    HighBound:   Int;
    [Unretained] IndexEnum: TTypeDesc;    { the enumeration that indexes it, or
                                            nil; the host of a subrange }
  end;

  { Enum type descriptor.  Members are ordered; ordinal values are 0..N-1.
    Stored as a 32-bit value (same as Integer).  Members are NOT registered as bare
    global skConstants; a bare member name resolves through the semantic
    analyser's type-keyed reverse index (see ResolveEnumMember). }
  TEnumTypeDesc = class(TTypeDesc)
  public
    { Owned — ordered member names.  Each member's explicit (or auto-continued)
      ordinal is stored alongside the name in Members.Objects[] as a
      PtrInt-boxed integer, mirroring the AST-level TEnumTypeDef.  This lets
      High/Low fold from the real max/min ordinal rather than assuming a
      contiguous 0-based enum (BUG-20260720-enum-explicit-ordinal-highlow). }
    Members: TStringList;
    { Owned — display names parallel to Members, '' where a member has none
      (ADR-0143). }
    DisplayNames: TStringList;
    { The enumeration a subrange (eB..eC) is of; nil for an enumeration. }
    [Unretained] HostEnum: TEnumTypeDesc;
    constructor Create(const AName: string);
    destructor  Destroy; override;
    { Append a member with its ordinal.  Use this in preference to
      Members.Add (which would box ordinal 0) so explicit ordinals survive. }
    procedure   AddMember(const AMember: string; AOrdinal: Int);
    { Ordinal stored for the member at position AIndex. }
    function    OrdinalAt(AIndex: Int): Int;
    { Ordinal of a member by name, or -1 if not a member.  Returns the stored
      ordinal (which may differ from the positional index for an
      explicit-ordinal enum), NOT the index. }
    function    OrdinalOf(const AMember: string): Int;
    { Max / min stored ordinal — what High(TE) / Low(TE) must fold to.  Both
      return 0 for an empty enum (never occurs — every enum has >= 1 member). }
    function    MaxOrdinal: Int;
    function    MinOrdinal: Int;
    { The name TEnum.NameOf gives the member at AIndex: its display name, or
      else its own name. }
    function    NameAt(AIndex: Int): string;
    { The member of ordinal AOrdinal; '' where explicit ordinals leave a gap. }
    function    MemberAtOrdinal(AOrdinal: Int): string;
    { The enumeration whose values this type has: HostEnum or itself. }
    function    Host: TEnumTypeDesc;
  end;

  { Set type descriptor.  BaseType is the element type (enum or ordinal such
    as Byte/Word).  BitCount is the number of bits required.  Each member
    ordinal N maps to bit N of the bitmap.  Representation depends on BitCount:
      BitCount <= 32  -> 32-bit value, bit (1 shl N)
      BitCount <= 64  -> 64-bit value, bit (1 shl N)
      BitCount  > 64  -> JUMBO: an inline byte-array bitmap of RawByteSize
                          bytes, treated as an aggregate (like a record): bit N
                          lives at byte (N shr 3), mask (1 shl (N and 7)).
                          Operated on via the _Set* RTL helpers, never a single
                          register.  Max 256 members -> 32 bytes. }
  TSetTypeDesc = class(TTypeDesc)
  public
    [Unretained] BaseType: TTypeDesc;  { not owned — enum or ordinal type }
    BitCount: Int;
    { True when this set is too wide for a single 64-bit register and must use
      the inline byte-array (aggregate) representation + _Set* RTL helpers. }
    function IsJumbo: Boolean;
    { Number of bitmap bytes for the jumbo representation = ceil(BitCount/8).
      Only meaningful when IsJumbo; <= 32 for the 256-member ceiling. }
    function RawByteSize: Int;
  end;

  { One parameter of a procedural type signature. }
  TProcParamInfo = class
  public
    Name:         string;
    [Unretained] TypeDesc:     TTypeDesc;  { not owned }
    IsVarParam:   Boolean;
    IsConstParam: Boolean;
  end;

  { Procedural (function or procedure) type descriptor.

    Bare procedural pointer: 8-byte slot, holds a function code pointer.
    Used for callback values such as `type T = function: Integer`.

    Method pointer (IsMethodPtr=True): 16-byte slot, holds (Code, Data).
    Layout: Code at offset 0, Data at offset 8.  The variable's symbol
    refers to the address of the 16-byte block, mirroring how records
    are represented.  A method-pointer call loads both halves and emits
    `call code(l data, args...)`.  Set when the type was declared with
    the 'of object' suffix. }
  TProceduralTypeDesc = class(TTypeDesc)
  public
    Params:      TObjectList;  { owned TProcParamInfo }
    [Unretained] ReturnType:  TTypeDesc;    { not owned; nil = procedure (no return) }
    IsMethodPtr: Boolean;      { True for 'procedure of object' types }
    IsReference: Boolean;      { True for 'reference to' anonymous-method
                                 types — a 16-byte (Code, Env) fat value
                                 whose Data half is an ARC-managed
                                 environment record (nil when capture-free).
                                 Mutually exclusive with IsMethodPtr. }
    CallingConv: string;       { 'cdecl' for the C convention, '' for the
                                 Blaise one.  Not part of IsCompatibleWith:
                                 a mismatch is an error only where the two
                                 conventions differ (CheckConventionsAgree). }
    RoutineName: string;       { the routine an '@Routine' value names, for
                                 diagnostics; '' for a declared type }
    constructor Create(const AName: string);
    destructor  Destroy; override;
    { Two procedural types are compatible iff their return types match
      (both nil or both same TTypeDesc), their method-pointer flags
      match, and their parameter lists match pairwise on type and on
      parameter mode (var/const/value).  Parameter names do not
      participate. }
    function    IsCompatibleWith(AOther: TProceduralTypeDesc): Boolean;
    function    SignatureMatches(AOther: TProceduralTypeDesc): Boolean;
  end;

  { Field entry inside a record type descriptor. }
  TFieldInfo = class
  private
    FOffset: Int;
    function GetOffset: Int;
  public
    Name:     string;
    [Unretained] TypeDesc: TTypeDesc;  { not owned }
    [Unretained] Owner: TTypeDesc;     { the TRecordTypeDesc holding the field }
    { Byte offset from the record's base, worked out when it is first read:
      a field may be added while the record its type names, declared later
      in the block, has no fields and so no size yet. }
    property Offset: Int read GetOffset;
  public
    IsWeak:   Boolean;    { set when the class field was declared [Weak];
                            field cleanup emits _WeakClear for weak fields
                            and field assignment bypasses addref/release. }
    IsUnretained: Boolean; { set when the class field was declared [Unretained];
                             a non-owning reference to an object owned elsewhere.
                             Unlike [Weak] there is NO weak-registry registration
                             and NO auto-nil: field assignment stores the pointer
                             with neither addref nor release, and field cleanup
                             does nothing.  Use only when the referent is
                             guaranteed to outlive this field. }
    Visibility: TMemberVisibility; { access scope; default mvPublic }
    DeclaringUnit: string; { name of the unit that declares the owning type — the
                             privacy boundary for mvPrivate/mvProtected }
    DeclaringType: string; { name of the class/record that DECLARED this field; for
                             an inherited field this is the ancestor, not the
                             subclass that copied it — protected/strict checks walk
                             the descendant chain up to this type }
  end;

  { One entry in a class vtable — tracks slot index and implementing method. }
  TVTableEntry = class
  public
    Slot:       Int;  { index in vtable }
    MethName:   string;   { unqualified method name }
    ImplName:   string;   { fully-qualified label, e.g. TDog_Speak }
    IsAbstract: Boolean;  { True = slot has no implementation; codegen emits abort stub }
    { The result type of the slot's methods (nil for a procedure, or when not
      recorded).  An itab thunk that dispatches through the slot needs it on a
      target whose hidden result buffer moves Self to another register. }
    [Unretained] RetType: TTypeDesc;
  end;

  { Property descriptor — one per declared property on a class. }
  TPropertyInfo = class
  public
    Name:           string;
    [Unretained] TypeDesc:       TTypeDesc;   { not owned — resolved by semantic analysis }
    ReadField:      string;      { '' if method-backed read }
    ReadMethod:     string;      { '' if field-backed read }
    WriteField:     string;      { '' if method-backed write or read-only }
    WriteMethod:    string;      { '' if field-backed write or read-only }
    ReadIsStaticVar:  Boolean;   { ReadField names a static var of the type }
    WriteIsStaticVar: Boolean;   { WriteField names a static var of the type }
    IndexParamName: string;  { '' = non-indexed property }
    [Unretained] IndexTypeDesc: TTypeDesc;  { not owned; non-nil when IndexParamName <> '' }
    IsDefault:      Boolean; { declared with the `default` directive (Obj[I] sugar) }
    IsStatic:       Boolean; { declared `static property` — accessors are static (no Self) }
    Visibility:     TMemberVisibility; { access scope; default mvPublic }
    DeclaringUnit:  string;  { unit that declares the owning type — privacy boundary }
    DeclaringType:  string;  { class/record that DECLARED this property (ancestor for inherited) }
    { The access needs no instance, even through one: the property is static,
      or this accessor is a static var. }
    function ReadsWithoutSelf(): Boolean;
    function WritesWithoutSelf(): Boolean;
  end;

  { Type descriptor for zero-GUID interface types (Phase 3). }
  { One declared parameter of an interface method.  The type is carried by
    NAME (substituted for a generic instance) and resolved by the semantic
    pass -- at registration when it can, else at the first call site, where
    every type is known.  TypeDesc stays nil when the name cannot be resolved
    from either scope. }
  TIntfParamInfo = class
  public
    TypeName:    string;   { element type name when IsOpenArray }
    IsVar:       Boolean;
    IsConst:     Boolean;
    IsOpenArray: Boolean;
    [Unretained] TypeDesc: TTypeDesc;   { TOpenArrayTypeDesc when IsOpenArray }
    { The declaring parameter (a uAST TMethodParam) when it has a default
      value, else nil: a call that leaves the parameter out takes the
      default from it, as a direct call takes it from the declaration. }
    DefaultParam: TObject;
    { The unit that declared the method, whose uses the default's names
      resolve in; '' for the program. }
    DeclUnit: string;
    { The interface that declares the method, set by its AddMethod. }
    [Unretained] Owner: TTypeDesc;
  end;

  TInterfaceTypeDesc = class(TTypeDesc)
  private
    FMethods:     TStringList;  { method names, case-insensitive }
    FReturnTypes: TStringList;  { parallel: return type name, '' = procedure }
    FReturnDescs: TObjectList;  { parallel, not owned: that type once it was
                                  looked up, else nil }
    FArgNames:    TStringList;  { an instance's type arguments }
    FArgTypes:    TObjectList;  { parallel, not owned }
    FDeclUnits:   TStringList;  { parallel to FMethods: the unit that declared the method,
                                  '<program>' or '' for the program }
    FParamIsVar:  TStringList;  { parallel: comma-separated '1'/'0' per param; '1' = var param }
    FParamInfos:  TObjectList;  { parallel, owned: a TObjectList of owned
                                  TIntfParamInfo per method, or nil when the
                                  declared parameters are unknown }
    FProperties:  TObjectList;  { owned TPropertyInfo — accessors are interface methods }
    [Unretained] FParent:      TInterfaceTypeDesc;  { not owned; nil if no parent }
  public
    { What is still to be filled in, the analyser's TOpenInterface; nil for an
      interface that has all its members. }
    [Unretained] Open: TObject;
    { The importer's: its methods have not been read yet. }
    MethodsPending: Boolean;
    constructor Create(const AName: string);
    destructor Destroy; override;
    { AParams (owned TIntfParamInfo list, may be nil) passes to the type. }
    procedure AddMethod(const AName: string; const AReturnTypeName: string;
                        const AParamIsVar: string = '';
                        AParams: TObjectList = nil;
                        const ADeclUnit: string = '');
    { Adds the methods of AParent, whose methods come first. }
    procedure InheritMethods(AParent: TInterfaceTypeDesc);
    { An instance's type argument, as its name spells it, and what that was
      where the instance was written. }
    procedure AddTypeArg(const AName: string; AType: TTypeDesc);
    function  TypeArgCount(): Int;
    function  TypeArgName(AIndex: Int): string;
    function  TypeArg(AIndex: Int): TTypeDesc;
    function  HasMethod(const AName: string): Boolean;
    function  MethodCount: Int;
    function  MethodName(AIndex: Int): string;
    function  MethodReturnTypeName(AIndex: Int): string;
    { The interface that declares the method: an inherited one has the index
      it has in the parent, and its types are found there. }
    function  MethodOwner(AIndex: Int): TInterfaceTypeDesc;
    { its type, nil for a procedure or until SetMethodReturnType }
    function  MethodReturnType(AIndex: Int): TTypeDesc;
    procedure SetMethodReturnType(AIndex: Int; AType: TTypeDesc);
    { where the names of the method's types mean what they say }
    function  MethodDeclUnit(AIndex: Int): string;
    function  MethodIndex(const AName: string): Int;
    function  MethodParamIsVar(AMethodIndex: Int; AParamIndex: Int): Boolean;
    function  MethodParamVarFlagsStr(AMethodIndex: Int): string;
    { the declared parameters of a method (TIntfParamInfo), nil if unknown }
    function  MethodParams(AMethodIndex: Int): TObjectList;
    { number of methods registered under AName (an inherited method that is
      redeclared appears twice) }
    function  MethodNameCount(const AName: string): Int;
    procedure AddProperty(AInfo: TPropertyInfo);
    { Whether the interface itself declares the property AName. }
    function  HasOwnProperty(const AName: string): Boolean;
    { Walks the parent chain — a child interface sees inherited properties. }
    function  FindProperty(const AName: string): TPropertyInfo;
    function  FindDefaultProperty: TPropertyInfo;
    property  Parent: TInterfaceTypeDesc read FParent write FParent;
  end;

  { The method of a class that implements one of an interface. }
  TIntfBinding = class
  public
    [Unretained] Intf: TInterfaceTypeDesc;
    Index: Int;
    EmitName: string;
  end;

  { Extended type descriptor for record types. }
  TRecordTypeDesc = class(TTypeDesc)
  private
    FIntfBindings:    TObjectList;  { owned TIntfBinding; nil if none }
    FFields:          TObjectList;  { owned TFieldInfo }
    FKeys:            TStringList;  { sorted, case-insensitive; Objects[] = TFieldInfo (not owned) }
    [Unretained] FParent:          TRecordTypeDesc;   { not owned; nil for root classes }
    FVTable:          TObjectList;  { owned TVTableEntry; nil if no virtual methods }
    FImplements:      TObjectList;  { not owned — TInterfaceTypeDesc references }
    FProperties:      TObjectList;  { owned TPropertyInfo }
    FHasDestroyMethod:      Boolean; { True when the class declares a 'Destroy' method }
    FDestroyResolvedEmitName: string; { Mangled symbol of the no-arg Destroy when this
                                       class declares its own destructor; empty otherwise.
                                       Codegen reads this for ARC field cleanup so the
                                       call target matches the emitted method symbol when
                                       Destroy is overloaded (e.g. 'TFoo_Destroy$'). }
    FMethodSyms:            TDictionary<string, string>; { method name -> emitted symbol.
                                       Generalises FDestroyResolvedEmitName to EVERY
                                       method, because a NON-VIRTUAL method has no
                                       vtable slot and therefore no other place on the
                                       descriptor that records the symbol its body was
                                       emitted under.  Codegen needs exactly that when
                                       naming an itab entry for an interface method a
                                       class inherits from an ancestor -- especially a
                                       cross-unit ancestor, whose AST it cannot see.
                                       Carries the full mangled form (unit prefix,
                                       declaring-class casing, overload '$sig' suffix),
                                       so no call site has to reconstruct it. }
    FMembers: TOrderedDictionary<string, TSymbol>; { static vars, member constants and
                                       nested types this type declares, by
                                       lower-case bare name }
    FGenericMethods: TStringList; { name -> template; nil until one is recorded }
    FHasAbstractMethods:    Boolean; { True when any vtable slot is abstract (no impl) }
    FClassAttributes:       TStringList; { resolved attribute type names e.g. 'ThreadedAttribute' }
    FIsPacked:              Boolean; { True for `packed record` — skip per-field
                                       alignment and tail padding (records only) }
    FLaidOut:               Boolean; { the fields' offsets are worked out }
  public
    { True from the declaration of a record type until its fields are added:
      its size is not known. }
    FieldsPending: Boolean;
    { True while a class of the block being analysed, or a generic instance,
      lacks members: nothing may be built on it yet. }
    MembersPending: Boolean;
    { Whether it declares types of its own. }
    HasNestedTypes: Boolean;
    { Its record of an unfinished generic instance (uSemantic), or nil. }
    [Unretained] OpenInstance: TObject;
    { The types a generic instance was made with, not owned: TTypeDesc, nil
      for one that is not known. }
    TypeArgs: array of Pointer;
    { Set once the class has its turn among those of its block. }
    MembersOrdered: Boolean;
    { True once the record's fields, and those of the records they hold, are
      all known (TSemanticAnalyser.EnsureSized). }
    SizeKnown: Boolean;
    { Works out the offset of every field, unless that is done. }
    procedure LayOutFields;
    property IsPacked: Boolean read FIsPacked write FIsPacked;
    constructor Create(const AName: string; AKind: TTypeKind);
    destructor Destroy; override;
    procedure AddField(const AName: string; AType: TTypeDesc);
    function  FindField(const AName: string): TFieldInfo;
    function  PackedSize: Int;
    function  TotalSize: Int;
    function  MaxAlign: Int;
    function  FieldAlign(AType: TTypeDesc): Int;

    { Vtable management }
    function  HasVTable: Boolean;
    function  VTableCount: Int;
    function  VTableEntryAt(ASlot: Int): TVTableEntry;
    { Record / look up the symbol a method's body is emitted under.  Empty
      result means this class does not declare AName (walk to Parent). }
    procedure AddMethodSym(const AName, AEmitName: string);
    function  FindMethodSym(const AName: string): string;
    { Record / find a static var, member constant or nested type this type
      itself declares; nil when it declares none of the name. }
    procedure AddMember(const AName: string; ASym: TSymbol);
    function  FindMember(const AName: string): TSymbol;
    property Members: TOrderedDictionary<string, TSymbol> read FMembers;
    { Record / find the template (a TMethodDecl, not owned) of a generic
      method this type itself declares, by its name without '<T>'.  The first
      one recorded under a name stays. }
    procedure AddGenericMethod(const AName: string; ATemplate: TObject);
    function  FindGenericMethod(const AName: string): TObject;
    function  FindVTableSlot(const AMethodName: string): Int;
    function  AddVTableSlot(const AMethodName, AImplName: string): Int;
    procedure OverrideVTableSlot(ASlot: Int; const AImplName: string);
    { Record the result type of the methods occupying ASlot (see
      TVTableEntry.RetType); a no-op for an invalid slot. }
    procedure SetVTableRetType(ASlot: Int; AType: TTypeDesc);
    { Place a method at an explicit slot index, growing the table with
      placeholder entries if necessary.  Used by the cached-unit importer,
      which knows each method's authoritative slot from the .bif rather than
      relying on registration order. }
    procedure SetVTableSlotAt(ASlot: Int;
                              const AMethodName, AImplName: string);
    procedure CopyVTableFrom(AParent: TRecordTypeDesc);

    { Interface implements tracking }
    procedure AddImplements(AIntf: TInterfaceTypeDesc);
    { Records that the method emitted as AEmitName implements method AIndex of
      AIntf for this class. }
    procedure BindIntfMethod(AIntf: TInterfaceTypeDesc; AIndex: Int;
      const AEmitName: string);
    { The emitted symbol of that method, '' when none was recorded. }
    function IntfMethodSym(AIntf: TInterfaceTypeDesc; AIndex: Int): string;
    function  ImplementsCount: Int;
    function  ImplementsIntfAt(AIndex: Int): TInterfaceTypeDesc;

    { Property tracking }
    procedure AddProperty(AProp: TPropertyInfo);
    function  FindProperty(const AName: string): TPropertyInfo;
    function  FindIndexedProperty: TPropertyInfo;
    function  FindDefaultProperty: TPropertyInfo;

    { Custom attribute tracking }
    procedure AddClassAttribute(const AName: string);
    function  ClassAttributeCount: Int;
    function  ClassAttributeAt(AIndex: Int): string;

    property  Fields:      TObjectList read FFields;
    property  Properties: TObjectList read FProperties;
    property  Parent: TRecordTypeDesc read FParent write FParent;
    property  HasDestroyMethod: Boolean
              read FHasDestroyMethod write FHasDestroyMethod;
    property  DestroyResolvedEmitName: string
              read FDestroyResolvedEmitName write FDestroyResolvedEmitName;
    property  HasAbstractMethods: Boolean
              read FHasAbstractMethods write FHasAbstractMethods;
  end;

  { ------------------------------------------------------------------ }
  {  Symbols                                                            }
  { ------------------------------------------------------------------ }

  TSymbolKind = (
    skVariable,
    skType,
    skProcedure,
    skFunction,
    skParameter,
    skVarParameter,
    skConstant,    { built-in or user-declared constant; ConstValue holds the integer value }
    skModule       { reserved module name — the program/unit's own name or a
                     directly used unit's name (issue #84).  Exists only so
                     TScope.Define rejects same-scope redeclarations; Lookup
                     treats a hit as unresolvable, so the name is reserved
                     but is not a value.  TypeDesc is nil. }
  );

  TParamDesc = class
  public
    Name:     string;
    [Unretained] TypeDesc: TTypeDesc;  { not owned }
    IsConst:  Boolean;
    IsVar:    Boolean;
  end;

  TSymbol = class
  public
    Name:       string;
    Kind:       TSymbolKind;
    [Unretained] TypeDesc:   TTypeDesc;    { not owned; nil for procedures }
    Params:     TObjectList;  { owned TParamDesc; populated for procedures/functions }
    ConstValue:  Int64;       { valid when Kind = skConstant; integer/bool/enum value }
    ConstString: string;      { valid when Kind = skConstant and type is tyString }
    ConstArray:  TStringList; { owned; non-nil for array-typed const; raw element values }
    ConstArrayLabel: string;    { canonical data label for an array const; mangled
                                to avoid collisions across scopes and with the RTL }
    ConstSetBytes: TStringList; { owned; non-nil for a JUMBO (>64-member) set
                                  const; one decimal byte value per bitmap byte
                                  (RawByteSize entries).  Small sets keep using
                                  ConstValue (the Int64 mask) instead. }
    ConstSetLabel: string;      { canonical, mangled data label for a jumbo set
                                const's byte blob (mirrors ConstArrayLabel) }
    IsWeak:     Boolean;      { true for variables declared [Weak]; codegen
                                keys off this to emit _WeakAssign instead
                                of the strong addref/release pattern. }
    IsUnretained: Boolean;    { true for variables declared [Unretained]:
                                stores take no reference and drop none }
    IsGlobal:   Boolean;      { true for program-level variables; codegen uses
                                data-section storage instead of stack alloc }
    StorageName: string;      { when non-empty, the local this name stands for:
                                an 'on E:' variable that would share the slot
                                of a visible local of the same name is stored
                                under a hidden name, and uSemantic rewrites
                                each use to it }
    IsClassVar: Boolean;      { true for a STATIC (class-level) variable.  Stored
                                as a single shared global (IsGlobal is also True),
                                under the mangled GlobalEmitName, not as a
                                per-instance field. }
    GlobalEmitName: string;   { when non-empty, the mangled data-label this symbol
                                emits/loads/stores under (e.g. 'TFoo_FInstance').
                                Lets a bare lookup key ('FInstance') and a
                                qualified one ('TFoo.FInstance') resolve to ONE
                                storage slot.  Mirrors ConstArrayLabel for consts.
                                Empty = emit under Name. }
    AliasOwner: string;       { non-empty only on the alias uSemantic defines for a
                                contested module var's owner-prefixed emit name
                                ('uva_V'): the unit that really declares and
                                defines the variable.  OwningUnit stays empty so
                                a backend uses the name verbatim, while this
                                tells it the storage belongs to that unit. }
    IsConstParam: Boolean;    { a 'const' parameter: its slot BORROWS the
                                caller's value (no reference of its own), so
                                nothing may replace or release what it holds
                                (BUG-20261217-const-string-byte-addr) }
    IsCapturedConstParam: Boolean; { an anonymous method's copy of an
                                enclosing const parameter: it owns its value
                                (not borrowed), but stays read-only
                                (ADR-0150) }
    IsTypedConst: Boolean;    { a record constant: a read-only global variable
                                with an initialiser.  The semantic pass rejects
                                every write to its storage. }
    IsThreadVar: Boolean;     { true for threadvar declarations; codegen emits
                                TLS storage instead of plain global data }
    [Unretained] BlockSite: TObject; { TVarDeclStmt — non-owning; set for a
                                BLOCK-SCOPED var (Phase 4 of the anonymous-
                                methods design): identifies the declaration
                                site whose per-execution environment the
                                variable belongs to when captured.  nil for
                                ordinary symbols. }
    IsBuiltin:    Boolean;    { true for a name RegisterBuiltins defined: one
                                of the implicit System unit's.  See
                                ShadowsBuiltin. }
    IsOverload:   Boolean;    { true when declared with the 'overload' directive;
                                same-named overload symbols form a NextOverload chain }
    [Unretained] NextOverload: TSymbol;    { not owned — link to next overload in the chain;
                                nil = last (or only) overload }
    [Unretained] Decl:         TObject;    { not owned — TMethodDecl backing this proc/func symbol;
                                nil for non-callable symbols }
    OwningUnit:   string;     { name of the unit that exported this symbol; empty
                                for builtins, program-local symbols, and locals.
                                Populated by uSemanticImport when registering an
                                imported iface, and by AnalyseUnitForExport for
                                symbols owned by the unit being analysed.  Read
                                by per-unit visibility and by unit-prefix
                                mangling on cross-unit references. }
    IsImplPrivate: Boolean;   { true for a symbol declared in the IMPLEMENTATION
                                section of its owning unit.  Such a symbol is
                                visible only inside that unit — never to a used
                                unit (it is not in the unit's interface) — so
                                Lookup suppresses it whenever the viewing unit is
                                not the owner.  Prevents an impl-section class/
                                type from leaking into an unrelated unit through
                                the flat global scope. }
    Visibility: TMemberVisibility; { for a STATIC (class-level) variable: the
                                declared member visibility (private/protected/
                                strict/public).  Default mvPublic.  Read by the
                                qualified-access visibility checks. }
    OwnerTypeName: string;    { for a STATIC (class-level) variable: the class/
                                record that declared it.  Empty for non-members.
                                Lets strict/protected checks resolve the owning
                                type the same way TFieldInfo.DeclaringType does. }
    constructor Create(const AName: string; AKind: TSymbolKind; AType: TTypeDesc);
    destructor Destroy; override;
  end;

  { ------------------------------------------------------------------ }
  {  Scope                                                              }
  { ------------------------------------------------------------------ }

  TScope = class
  private
    [Weak] FParent: TScope;  { non-owning back-pointer; parent outlives child }
    FSymbols: TObjectList;  { owns all TSymbol in this scope }
    FKeys:    TStringList;  { sorted, case-insensitive; Objects[] = TSymbol (not owned) }
  public
    constructor Create(AParent: TScope);
    destructor Destroy; override;
    property Parent: TScope read FParent;
    { Returns False if name already defined in this scope; caller must free ASymbol. }
    function Define(ASymbol: TSymbol): Boolean;
    function LookupLocal(const AName: string): TSymbol;
    function Lookup(const AName: string): TSymbol;
    { Iteration over symbols defined directly in this scope (no
      parent walk).  Used by the analyser to harvest unit-imported
      symbols into per-unit caches without threading semantic
      references through every Register* helper. }
    function SymbolCount: Int;
    function SymbolAt(AIdx: Int): TSymbol;
    { Detach a directly-defined symbol from this scope WITHOUT freeing
      it (FSymbols owns, so Extract not Remove).  Returns the detached
      symbol, or nil if not present.  Caller takes responsibility for
      the object's lifetime — used so a duplicate import can hand the
      flat-scope slot to a later unit while a per-unit cache keeps the
      original alive. }
    function ExtractLocal(const AName: string): TSymbol;
  end;

  { ------------------------------------------------------------------ }
  {  Symbol table                                                       }
  { ------------------------------------------------------------------ }

  { Abstract chain-lookup provider.  TSemanticAnalyser inherits from
    this and overrides LookupViaUsesChain so TSymbolTable can call
    back without depending on uSemantic.  Returns nil when the chain
    has no visible binding for AName. }
  TUsesChainProvider = class
  public
    function LookupViaUsesChain(const AName: string): TSymbol; virtual;
    { True when a symbol owned by AUnit may be named by the code being
      analysed: AUnit is the current unit, is in its uses chain, or (inside a
      generic instantiation) is visible from the generic's declaring unit or
      from an enclosing instantiation's context. }
    function IsUnitVisible(const AUnit: string): Boolean; virtual;
    { Inside a generic instantiation: True when AUnit is in the uses chain of
      the generic's declaring unit. }
    function IsUnitInViewChain(const AUnit: string): Boolean; virtual;
    { Inside a generic instantiation: the uses-chain walk of the contexts the
      instantiation was entered from (innermost first). }
    function LookupViaOuterChains(const AName: string): TSymbol; virtual;
    { What AUnit itself declares as AName, in either section, also when a later
      module's declaration took the name in the global scope; nil if nothing. }
    function FindUnitSymbol(const AUnit, AName: string): TSymbol; virtual;
    { The nested type AName of the class or record whose body is being
      analysed; nil if it has none or none is. }
    function FindBodyType(const AName: string): TSymbol; virtual;
    { The nested type AName of the class or record whose method is being
      analysed, or of an ancestor of it. }
    function FindMethodOwnerType(const AName: string): TSymbol; virtual;
    { A lookup returned a generic instance's type (AInst is its
      TGenericInstance).  The analyser makes the instance part of the unit
      being analysed, so each unit that uses an instance emits its own weak
      copy rather than relying on another unit's. }
    procedure NoteInstanceUse(AInst: TObject); virtual;
  end;

  { A thread's private copy of a symbol table's lookup context.  Incremental
    builds run one codegen worker thread per unit against the SAME table, and
    each worker re-points DefineOwningUnit at the unit it is emitting while the
    uses-chain walker flips BypassUsesChain around its callbacks.  Shared, those
    two fields raced: concurrent stores to the string field released its old
    value twice (a "_StringRelease double-free" abort on x86-64), and a worker
    could resolve names under another worker's unit or bypass state.  A worker
    enters a view (TSymbolTable.EnterThreadView) before it touches the table;
    from then on its reads and writes of both properties go to the view.
    Threads that never enter one -- the main thread included -- use the
    table's own fields, as before. }
  TSymbolTableView = class
    FTable: Pointer;                 { the table this is a view of (non-owning) }
    FDefineOwningUnit: string;
    FBypassUsesChain: Boolean;
  end;

  TSymbolTable = class
  private
    FScopeStack: TObjectList;   { owned TScope, index 0 = global }
    { the mangled data labels of every static (class-level) var registered
      this session, from source or a cached interface: a backend references
      such a label as a global even when the var's owning unit is another
      translation unit (arm64 refused a cross-unit TFoo.StaticVar) }
    FClassVarEmits: TStringList;
    { of those, label to declaring unit; not the static vars of generic
      instances, which every instantiating object defines }
    FClassVarOwners: TDictionary<string, string>;
    FAllTypes:   TObjectList;   { owned TTypeDesc }
    FGenerics:   TStringList;   { base name → template object (in FGenericTemplates) }
    { Owns a strong reference to every registered generic template.  The
      template AST nodes are originally owned by their unit's TypeDecls list,
      but FGenerics must outlive any single instantiation; retaining them here
      keeps FGenerics' pointers valid for the symbol table's whole lifetime.
      Without this an early instantiation could see the slot reused (the node
      freed, its memory becoming an unrelated object), so a later lookup of
      the same generic returns a wrong-class object and silently mis-wires the
      instance (no parent, no vtable). }
    FGenericTemplates: TObjectList;
    FGenericRoutines: TStringList; { non-owning: routine name → TMethodDecl
                                     (generic free-routine templates, populated
                                     by AnalyseStandaloneDecl and by
                                     uSemanticImport when registering a unit
                                     interface's generic free routines) }
    { Declaring unit of each FGenerics / FGenericRoutines entry (lockstep
      indices).  Generic-instance symbols are mangled BARE (the BUG-004
      COMDAT model), so one template base name may only ever come from ONE
      unit program-wide — a same-named template in a second unit would
      produce byte-identical instance symbols that the linker silently
      folds.  Register* returns the earlier unit on a cross-unit conflict
      so the caller can diagnose. }
    FGenericDeclUnits: TStringList;
    FGenericRoutineDeclUnits: TStringList;
    { The names of those that an implementation section declares. }
    FPrivateGenerics: TStringList;
    { The generics of units that are linked from their cached objects, whether
      their interfaces are imported or not: 'T' or 'R' (type, routine) and the
      name, and in parallel the declaring unit. }
    FLinkedGenerics: TStringList;
    FLinkedGenericUnits: TStringList;
    FImportedDecls:   TObjectList; { owned TMethodDecl — synthesised by
                                     uSemanticImport when materialising
                                     routines / methods that came in via a
                                     .bif (no source TUnit holds them). }

    { Builtin-type caches: borrowed views into FAllTypes (the owning pool).
      [Unretained] keeps the pool's single reference authoritative; the
      owned +1 a NewType call returns is released by the Unretained-store
      lowering at the assignment site. }
    [Unretained] FTypeInteger:  TTypeDesc;
    [Unretained] FTypeInt64:    TTypeDesc;
    [Unretained] FTypeUInt32:   TTypeDesc;
    [Unretained] FTypeUInt64:   TTypeDesc;
    [Unretained] FTypeSmallInt: TTypeDesc;
    [Unretained] FTypeWord:     TTypeDesc;
    [Unretained] FTypeByte:     TTypeDesc;
    [Unretained] FTypeInt8:     TTypeDesc;
    [Unretained] FTypeBoolean: TTypeDesc;
    [Unretained] FTypeString:  TTypeDesc;
    [Unretained] FTypeVoid:    TTypeDesc;
    [Unretained] FTypeNil:     TTypeDesc;
    [Unretained] FTypeDouble:  TTypeDesc;
    [Unretained] FTypeSingle:  TTypeDesc;
    [Unretained] FTypePointer: TPointerTypeDesc;  { untyped Pointer }
    [Unretained] FTypePChar:   TTypeDesc;         { opaque C pointer }

    { Optional hook into uses-chain lookup.  Set by TSemanticAnalyser
      so Lookup() can consult per-unit visibility after exhausting the
      pushed scopes but BEFORE falling back to the global scope.
      Task #44 step 7.

      [Unretained]: the provider is the TSemanticAnalyser that OWNS this
      symbol table (TSemanticAnalyser.FTable).  A strong reference here
      would form an analyser<->table cycle that refcount ARC cannot
      collect, so Semantic.Free() would never run the analyser destructor
      and the whole AST + symbol-table graph (~325 objects) would leak.
      The analyser always outlives the table — its destructor is what
      frees the table — so a non-owning reference is safe. }
    [Unretained] FUsesChainProvider: TUsesChainProvider;

    { Recursion guard.  TSemanticAnalyser.LookupViaUsesChain (which
      sits behind FUsesChainLookup) calls FTable.Lookup itself to
      retrieve the canonical TSymbol — without this flag we'd loop. }
    FBypassUsesChain: Boolean;

    { 'Unit'#1'OtherUnit' for every symbol a unit resolved that is owned by a
      unit NOT in its uses chain -- the BUG-20261005-unit-symbol-leak path.
      Exported as the unit's implicit dependencies, so a cached unit is
      invalidated when a unit it silently relies on is recompiled.  Sorted,
      duplicates ignored. }
    FLeakedDeps: TStringList;

    { Generic view (see SetGenericView).  FGenericViewFloor is the scope-stack
      depth at which the instantiation was entered; 0 when no view is active. }
    FGenericViewUnit: string;
    FGenericViewFloor: Int;
    { Pushed scopes with an index in [FHideFrom, FHideTo) are not searched
      (see HideScopes).  FHideFrom >= FHideTo hides nothing. }
    FHideFrom: Int;
    FHideTo: Int;
    [Unretained] FGenericViewPins: TStringList;  { type-argument spelling ->
                                                   TSymbol, owned by the analyser }
    FSuppressVisibility: Int;  { > 0: GH #248 visibility not enforced }

    { The last plain name Lookup refused because its owning unit is not
      visible (GH #248); lets the analyser's error say which unit to use. }
    FLastHiddenName: string;
    FLastHiddenUnit: string;

    { System names a declaration displaced from the global scope, by name
      (sorted, case-insensitive; the objects are not retained).  A unit that
      cannot see the displacing declaration still resolves the System name
      through ShadowedBuiltin.  FShadowedBuiltinsKeep owns the symbols. }
    FShadowedBuiltins: TStringList;
    FShadowedBuiltinsKeep: TObjectList;
    { owns the members that gave up their flat slot (DefineMember) }
    FDisplacedMembers: TObjectList;
    { the names of System's routines (RegisterBuiltins), which a unit's or
      program's own routine may shadow (ADR-0147) }
    FBuiltinRoutines: TStringList;

    FHasNestedTypes: Boolean;    { any class or record declares a type }
    FInCodegen: Boolean;             { True while a backend is emitting code.
                                       Disables the Layer-6 impl-private
                                       suppression in Lookup: that guard exists
                                       only to stop an implementation-section
                                       symbol of unit A leaking into a different
                                       unit B DURING ANALYSIS.  At codegen time a
                                       backend legitimately resolves a unit's own
                                       impl-section classes (to emit their
                                       typeinfo/vtable/_FieldCleanup and the
                                       references to them), but FDefineOwningUnit
                                       can have drifted to a dependency unit
                                       mid-emit, which made the suppression wrongly
                                       fire and silently drop the class's typeinfo
                                       — a dangling symbol the linker binds to
                                       garbage.  Set by the native
                                       backends around Generate/GenerateUnit. }

    FLocalTypeCount: Int;            { numbers the keys of KeyLocalType }
    FDefineOwningUnit: string;       { auto-applied to Sym.OwningUnit on Define
                                       when the symbol has no explicit value;
                                       set by AnalyseUnit/AnalyseUnitForExport
                                       so semantic-side Define sites don't
                                       each need to thread the unit name. }

    FDefineAtGlobalDepth: Int;       { see DefineAtGlobalDepth }
    FDefineImplPrivate: Boolean;     { when True, Define()/DefineGlobal() mark the
                                       symbol IsImplPrivate.  Set by the analyser
                                       around impl-section type/const registration
                                       so those symbols stay unit-private. }

    function GetCurrentScope: TScope;
    function GetScopeDepth: Int;
    function ThreadView: TSymbolTableView;
    function LinkedGenericUnit(const AKey, AUnit: string): string;
    function GetDefineOwningUnit: string;
    procedure SetDefineOwningUnit(const AValue: string);
    function GetBypassUsesChain: Boolean;
    procedure SetBypassUsesChain(AValue: Boolean);
    procedure RegisterBuiltins;
    { Define each of ANames as the canonical ^ABase pointer type (the very
      descriptor a '^Base' spelling resolves to), creating it when absent. }
    procedure DefinePointerAliases(const ANames: array of string; ABase: TTypeDesc);
  public
    { A new type descriptor of AKind named AName, owned by the table; the
      analyser makes subrange aliases with it. }
    function NewType(AKind: TTypeKind; const AName: string): TTypeDesc;
    { Note AName as a static var's mangled data label (see FClassVarEmits);
      AOwner is the unit whose object defines it, if there is just one. }
    procedure NoteClassVarEmit(const AName: string; const AOwner: string = '');
    { The unit whose object defines the static var's label AName, or ''. }
    function  ClassVarOwner(const AName: string): string;
    function  IsClassVarEmit(const AName: string): Boolean;
    constructor Create;
    destructor Destroy; override;

    { Scope management }
    function  PushScope: TScope;
    procedure PopScope;
    property  CurrentScope: TScope read GetCurrentScope;
    property  ScopeDepth: Int read GetScopeDepth;
    function  GlobalScope: TScope;

    { Symbol management — owns ASymbol on success; caller must free on False }
    function Define(ASymbol: TSymbol): Boolean;
    { Define static var, member constant or nested type ASym ('TFoo.Name') of
      AOwner, whose member AName it becomes.  Another unit's symbol of that
      qualified name -- its type shares AOwner's name -- gives up the flat
      slot, and stays reachable through its own type.  False when AOwner's
      unit defined the name already: the caller frees ASym. }
    function DefineMember(AOwner: TRecordTypeDesc; const AName: string;
      ASym: TSymbol): Boolean;
    { Define in global (outermost) scope regardless of current push depth. }
    function DefineGlobal(ASymbol: TSymbol): Boolean;
    { Detach a symbol from the current scope without freeing it (see
      TScope.ExtractLocal).  Returns the detached symbol or nil. }
    function ExtractLocal(const AName: string): TSymbol;
    { If the current scope's AName is a System constant a declaration may
      reuse (ShadowsBuiltin), set it aside so the declaration can take its
      place.  True when it did. }
    function DisplaceBuiltin(const AName: string): Boolean;
    { The System symbol a declaration displaced under AName, or nil. }
    function ShadowedBuiltin(const AName: string): TSymbol;
    { AName names a System routine, displaced or not. }
    function IsSystemRoutine(const AName: string): Boolean;
    function LookupCore(const AName: string): TSymbol;
    function Lookup(const AName: string): TSymbol;

    { The scope that holds ASym under its name: 0 the global one, -1 none (a
      symbol of a unit cache). }
    function  ScopeIndexOf(ASym: TSymbol): Int;
    { Auto-OwningUnit context.  When set, Define()/DefineGlobal() will
      populate Sym.OwningUnit from this string if the symbol has no
      explicit value.  Empty string clears the context. }
    property DefineOwningUnit: string read GetDefineOwningUnit
                                       write SetDefineOwningUnit;

    { Give the calling thread a private copy of DefineOwningUnit and
      BypassUsesChain, seeded from the table's current values (see
      TSymbolTableView).  The caller keeps the returned view alive and calls
      LeaveThreadView, on the same thread, when done with the table. }
    function EnterThreadView: TSymbolTableView;
    procedure LeaveThreadView;

    { Impl-private context.  When True, Define()/DefineGlobal() mark the symbol
      IsImplPrivate so it stays visible only to its owning unit.  Set by the
      analyser around implementation-section type/const registration. }
    property DefineImplPrivate: Boolean read FDefineImplPrivate
                                         write FDefineImplPrivate;
    { Global-define context.  While the scope stack is exactly this deep,
      CurrentScope is the GLOBAL scope: symbols Define()d there, and the
      LookupLocal / ExtractLocal checks around them, act as at unit level,
      while Lookup still walks the pushed scopes.  The analyser sets it while
      it hoists a unit's implementation-section types, which must be global
      (codegen resolves them by name) yet may size themselves on that
      section's constants, which live in the pushed implementation scope.
      0 = off.  A scope pushed on top of it is an ordinary local scope. }
    property DefineAtGlobalDepth: Int read FDefineAtGlobalDepth
                                      write FDefineAtGlobalDepth;

    { Hook into the analyser's uses-chain lookup.  When non-nil,
      Lookup() consults the chain after pushed scopes and before the
      global scope.  Wired by TSemanticAnalyser.  Task #44 step 7. }
    property UsesChainProvider: TUsesChainProvider read FUsesChainProvider
                                                    write FUsesChainProvider;

    { Recursion guard for the chain hook.  TSemanticAnalyser's chain
      walker calls Lookup itself to retrieve the canonical TSymbol;
      flipping this flag for the duration of that call bypasses the
      hook to break recursion. }
    property BypassUsesChain: Boolean read GetBypassUsesChain
                                       write SetBypassUsesChain;

    { Set by a backend for the duration of code emission; see FInCodegen. }
    property InCodegen: Boolean read FInCodegen write FInCodegen;

    { Generic view.  While a generic is instantiated its bodies resolve names
      as written in the generic's DECLARING unit: the scopes pushed since the
      instantiation began, then that unit's own symbols, then its uses chain
      (the provider's active chain).  Only then does lookup fall back to the
      instantiating context -- the scopes below AFloor and the outer chains --
      which a body reaches through its type arguments' names.  Without the
      view a consumer's same-named declaration silently replaced the one the
      body was written against.  AFloor = 0 clears the view. }
    procedure SetGenericView(const AUnit: string; AFloor: Int;
                             APins: TStringList);
    property GenericViewUnit: string read FGenericViewUnit;
    property GenericViewFloor: Int read FGenericViewFloor;
    property GenericViewPins: TStringList read FGenericViewPins;
    { Lookup skips the pushed scopes with an index in [AFrom, ATo).  A
      generic routine's instance is analysed on top of the scopes of the
      routine that instantiated it, whose locals the body must not see
      (BUG-20261203-generic-func-inherits-method-context): hide from the
      innermost program/unit scope up to ScopeDepth, then restore the
      previous range (HideFrom/HideTo) afterwards. }
    procedure HideScopes(AFrom, ATo: Int);
    { Takes the scopes above the first ADepth off the stack, for code that
      belongs outside them; PutBackScopes returns them. }
    function TakeScopes(ADepth: Int): TObjectList;
    procedure PutBackScopes(AScopes: TObjectList);
    { Works out the layout of every record and class, which is otherwise
      done when an offset is first read: before threads share the table. }
    procedure LayOutTypes;
    property HideFrom: Int read FHideFrom;
    property HideTo: Int read FHideTo;

    { While > 0, names of units outside the uses chain resolve as before GH
      #248.  Used when re-resolving the type arguments of an instance that a
      cached unit wrote -- that unit already checked them. }
    property SuppressVisibility: Int read FSuppressVisibility
                                         write FSuppressVisibility;

    { See FLastHiddenName.  ClearLastHidden forgets it. }
    property LastHiddenName: string read FLastHiddenName;
    property LastHiddenUnit: string read FLastHiddenUnit;
    procedure ClearLastHidden;
    procedure NoteHidden(const AName, AUnit: string);

    { The units AUnit reached through the uses-chain leak (see FLeakedDeps),
      appended to ADest. }
    procedure LeakedDepsOf(const AUnit: string; ADest: TStringList);

    { Type lookup — case-insensitive, returns nil if not found }
    { True when a dotted name's qualifier names a TYPE, not a unit — see the
      implementation comment.  Public because uSemantic asks the same question
      on the other half of the qualified-resolution path. }
    function QualifierNamesAType(const AName: string): Boolean;
    function FindType(const AName: string): TTypeDesc;

    { Creates a new TRecordTypeDesc, registers it in FAllTypes, and returns it.
      Caller must then add fields and register it as a skType symbol. }
    function NewRecordType(const AName: string): TRecordTypeDesc;

    { Creates a named integer-subrange descriptor: a DISTINCT type carrying
      the base integer's Kind (so layout, assignment and ordinal-ness all
      behave as that int) plus the lo..hi bounds.  The public counterpart of
      the internal NewType for the one shape an IMPORTER also has to build —
      a nested subrange arriving from a .bif (GH #175 Stage 3). }
    function NewSubrangeType(const AName: string; ABase: TTypeDesc;
                             ALow, AHigh: Int64): TTypeDesc;

    { Creates a new class type descriptor (tyClass, heap-allocated). }
    function NewClassType(const AName: string): TRecordTypeDesc;

    { Creates a new interface type descriptor (tyInterface). }
    function NewInterfaceType(const AName: string): TInterfaceTypeDesc;

    { Creates a typed pointer descriptor '^BaseType'. Registered in FAllTypes. }
    function NewPointerType(const AName: string; ABase: TTypeDesc): TPointerTypeDesc;
    function NewMetaClassType(const AName: string; ABase: TTypeDesc): TMetaClassTypeDesc;
    function NewEnumType(const AName: string): TEnumTypeDesc;
    { The subrange of ABase's values with ordinals ALow..AHigh. }
    function NewEnumSubrangeType(const AName: string; ABase: TEnumTypeDesc;
      ALow, AHigh: Int64): TEnumTypeDesc;
    function NewSetType(const AName: string; ABase: TEnumTypeDesc): TSetTypeDesc;
    function NewOrdinalSetType(const AName: string; ABase: TTypeDesc;
      ABitCount: Int): TSetTypeDesc;
    function NewProceduralType(const AName: string): TProceduralTypeDesc;

    { Creates an open-array type descriptor for element type AElementType.
      Registered in FAllTypes so the table owns the lifetime. }
    function NewOpenArrayType(AElementType: TTypeDesc): TOpenArrayTypeDesc;

    { The type of a declared parameter: AType itself, or -- when the parameter
      is written 'array of AType' -- a fresh open array of it.  The single rule
      every parameter resolver applies (routine, procedural type, generic
      procedural type, imported procedural type); a resolver that looked up
      the element type and stopped there silently turned 'array of Integer'
      into 'Integer' (BUG-20260923-addr-of-openarray-proc). }
    function ParamTypeFor(AType: TTypeDesc; AIsOpenArray: Boolean): TTypeDesc;

    { Creates a static array type descriptor. Registered in FAllTypes. }
    function NewStaticArrayType(AElementType: TTypeDesc;
      ALow, AHigh: Int): TStaticArrayTypeDesc;

    procedure KeyByIndex(AType, APlain: TTypeDesc; const AKey: string);

    { The one type 'array[ALow..AHigh] of AElementType': created on first use
      and registered globally under its canonical spelling, so every mention
      of the shape -- a variable, a type alias, a constant, an imported
      unit's declaration -- is the same descriptor.  Types are compared by
      identity: a site that made its own copy got "expected 'array[0..1] of
      string' but got 'array[0..1] of string'" (GH #287). }
    function StaticArrayTypeFor(AElementType: TTypeDesc;
      ALow, AHigh: Int; AIndexEnum: TTypeDesc = nil): TStaticArrayTypeDesc;
    { The one types 'array of AElementType', '^ABase' and 'set of ABase' (ABase
      an enum, Byte or Boolean), found or created as for StaticArrayTypeFor.
      The importer of a cached unit uses them too: a 'TPcm = array of Int16'
      it built for itself was another type than the 'array of Int16' of a
      TDictionary<string, TPcm> (GH #258). }
    function DynArrayTypeFor(AElementType: TTypeDesc): TDynArrayTypeDesc;
    function PointerTypeFor(ABase: TTypeDesc): TPointerTypeDesc;
    function SetTypeFor(ABase: TTypeDesc): TSetTypeDesc;
    { The types named in the scopes inside the global one, innermost first
      and without the names an inner scope hides: names to ANames, their
      descriptors to ATypes. }
    procedure CollectLocalTypes(ANames: TStringList; ATypes: TObjectList);
    { The names visible in the scopes inside the global one that stand for
      a hidden slot (StorageName), innermost first and without the names an
      inner scope hides: names to ANames, their StorageName to ASlots. }
    procedure CollectStoredNames(ANames, ASlots: TStringList);
    { True when a scope inside the global one declares AType under its name. }
    function IsLocalTypeInScope(AType: TTypeDesc): Boolean;
    { ASymbol names a type declared inside a routine of unit AUnit: give its
      descriptor a LocalKey, and register it globally under that key.  The
      key makes the types built from it ('array of TRec$1', 'TList<TRec$1>')
      distinct from those built from another routine's TRec, and lets code
      analysed outside the routine -- a generic instance's body -- find the
      type by name.  '$' keeps the key out of reach of source text. }
    procedure KeyLocalType(ASymbol: TSymbol; const AUnit: string);

    { Creates a dynamic array type descriptor. Registered in FAllTypes. }
    function NewDynArrayType(AElementType: TTypeDesc): TDynArrayTypeDesc;

    { Generic template registry — stores TGenericTypeDef as TObject to avoid
      circular unit dependency with uAST. Callers cast the result.
      ADeclUnit is the unit DECLARING the template ('<program>' for a
      program-level declaration).  Returns '' on success, or the name of the
      unit that already registered the same base name — a cross-unit
      collision the caller must report (see FGenericDeclUnits above). }
    function  RegisterGeneric(const AName: string; ATempl: TObject;
                              const ADeclUnit: string): string;
    function  FindGeneric(const AName: string): TObject;
    { Unit that declared the generic base name AName, or '' if unknown.
      Used to record which units a consumer monomorphised from, so an
      incremental rebuild can detect a generic BODY edit
      (BUG-20260918-generic-body-edit-skips-consumer-rebuild). }
    function  GenericDeclUnit(const AName: string): string;
    function  RegisterGenericRoutine(const AName: string; ATempl: TObject;
                                     const ADeclUnit: string): string;
    { ATempl, the body of a 'forward' generic routine, takes the place of the
      declaration registered under AName. }
    procedure ReplaceGenericRoutine(const AName: string; ATempl: TObject);
    function  FindGenericRoutine(const AName: string): TObject;
    { Every generic type and routine unit AUnit declares, in either section,
      as 'T' or 'R' and the name. }
    procedure GenericNamesOf(const AUnit: string; ADest: TStringList);
    { Notes that the program links a unit AUnit declaring the generic AKey
      (as GenericNamesOf spells it).  Returns the unit that declares one of
      that name already, or ''. }
    function  LinkGeneric(const AKey, AUnit: string): string;
    { Declaring unit of generic routine AName as registered ('' if unknown). }
    function  GenericRoutineDeclUnit(const AName: string): string;
    { The generic AName, a type or a routine, is one of its unit's
      implementation section. }
    procedure NotePrivateGeneric(const AName: string);
    function  IsPrivateGeneric(const AName: string): Boolean;
    { Take ownership of a synthesised TMethodDecl produced during
      .bif import.  Lifetime tracks the symbol table; callers do
      not free.  Returns the same pointer for caller convenience. }
    function  OwnImportedDecl(ADecl: TObject): TObject;

    { Convenience type accessors }
    property TypeInteger:  TTypeDesc read FTypeInteger;
    property TypeInt64:    TTypeDesc read FTypeInt64;
    property TypeUInt32:   TTypeDesc read FTypeUInt32;
    property TypeUInt64:   TTypeDesc read FTypeUInt64;
    property TypeSmallInt: TTypeDesc read FTypeSmallInt;
    property TypeWord:     TTypeDesc read FTypeWord;
    property TypeByte:    TTypeDesc read FTypeByte;
    property TypeBoolean: TTypeDesc read FTypeBoolean;
    property TypeString:  TTypeDesc read FTypeString;
    property TypeVoid:    TTypeDesc    read FTypeVoid;
    property TypeNil:     TTypeDesc    read FTypeNil;
    property TypePointer: TPointerTypeDesc read FTypePointer;
    property TypePChar:   TTypeDesc        read FTypePChar;
    property TypeDouble:  TTypeDesc        read FTypeDouble;
    property TypeSingle:  TTypeDesc        read FTypeSingle;
  end;

{ The name a type contributes to the identity of the types built from it
  (generic instances, dynamic and static arrays, pointers, sets).  A record,
  class, interface or enum declared in a unit is qualified with the unit
  (ua.TOutcome), so two units' same-named types make distinct instances and
  every spelling and scope names the same one; a type declared inside a
  routine is its LocalKey, for the same reason; any other type is its Name.
  BUG-20261103-generic-arg-same-name-cross-unit.  The program's are qualified
  with the program's name (prg.TRec): a generic's body reads an instance's
  name again in its own unit, where an unqualified TRec is the unit's. }
function TypeKeyName(AType: TTypeDesc): string;

{ True for a type the program declares. }
function IsProgramType(AType: TTypeDesc): Boolean;

{ AText, a diagnostic, with each local type's key written as its name:
  'array of TRec$1' reads 'array of TRec'; and the program's types as
  declared (WithoutProgramQualifier). }
function WithoutLocalKeys(const AText: string): string;

{ AText without the qualifier TypeKeyName gives the program's types in the
  names of instances and derived types: 'TBox<prg.TRec>' reads
  'TBox<TRec>', as the program declares it. }
function WithoutProgramQualifier(const AText: string): string;

{ AType without the enumerations that index its arrays (TTypeDesc.Plain). }
function PlainType(AType: TTypeDesc): TTypeDesc;
{ A and B are one type, whatever enumerations index their arrays. }
function SameType(A, B: TTypeDesc): Boolean;

{ Do two procedural-signature params have the same type?  Identity, or one
  of the STRUCTURAL equivalences that a fresh descriptor per declaration
  site would otherwise defeat:
    * pointers -- PSuite and ^TSuite share a BaseType;
    * open arrays -- every 'array of T' param gets its own TOpenArrayTypeDesc,
      so two are the same type when their element types are
      (BUG-20260923-addr-of-openarray-proc; 'array of const' is an open
      array of TVarRec and follows the same rule). }
function ProcParamTypesMatch(A, B: TTypeDesc): Boolean;

var
  { The program being compiled, whose name qualifies its types in
    TypeKeyName. }
  GProgramOwner: string;
  { The units whose names start with the program's and a dot: 'wire.tcp' in
    a program 'wire'.  Their types' qualifier is not the program's. }
  GUnitsUnderProgram: TStringList;

{ True for a unit of the RTL, and for no unit at all.  Its definitions are
  bound weak: a whole-program-per-unit build inlines them into every object
  that uses the unit (GH #174, #180). }
function IsRtlUnit(const AUnitName: string): Boolean;

{ The prefix of the symbols of a unit's declarations: the unit's name and
  '.0.' ('Net.Tcp.0.Connect'), in lower case for a unit of the RTL
  ('runtime.str.0.WriteDecimal'), '' for the program and the built-ins.  No
  name contains '.0', so the prefix ends where it is first found, and no
  other symbol has it.  Both the defining and the using site take it, so they
  agree on the symbol. }
function MangleUnitPrefix(const AUnitName: string): string;

{ The symbol of a unit's routine or variable: its name behind that prefix,
  except for the RTL's names that must stay bare (uRtlNames). }
function UnitSymName(const AUnitName, AName: string): string;

{ Shared diagnostic text for a cross-unit generic-template collision, so the
  source-analysis path (uSemantic) and the cached-.bif import path
  (uSemanticImport) report identically.  AKind is 'Generic type' or
  'Generic routine'. }
function GenericCollisionMsg(const AKind, AName, APrevUnit, ANewUnit: string): string;

{ True when ASym is a System name that a unit or program may reuse for its
  own routine, variable, type or constant: a built-in CONSTANT (TargetOS,
  PathSeparator, MaxInt, ...) other than True and False.  A built-in routine
  is excluded: its calls are recognised by name, and only a NESTED routine's
  calls are marked to skip that (TFuncCallExpr.ResolvesToUserRoutine), so a
  unit-level declaration of the same name would be silently bypassed. }
function ShadowsBuiltin(ASym: TSymbol): Boolean;

const
  { Sentinel owning-unit value meaning "this global's emit name is ALREADY a
    fully-mangled symbol — codegen must add no further unit prefix".  Used for
    static class/record vars, whose label (Unit_Class_Field) is class-qualified
    and complete; the module-var prefixing must not double-apply.  The leading
    control byte can never collide with a real unit name. }
  PreMangledGlobalOwner = #1'premangled';

  { TObject's third built-in virtual slot, after Destroy (0) and ToString
    (1).  The vtable's word 0 is the typeinfo, so slot N lives at offset
    (N + 1) * 8. }
  AFTER_CONSTRUCTION_SLOT = 2;

{ The part of the qualified name AName after its last dot; '' when AName is
  not a qualified name. }
function UnitQualifierTail(const AName: string): string;

implementation

uses
  blaise.codegen.target, uStrCompat, uRtlNames;

{ ------------------------------------------------------------------ }
{ TUsesChainProvider                                                  }
{ ------------------------------------------------------------------ }

function TUsesChainProvider.LookupViaUsesChain(const AName: string): TSymbol;
begin
  { Base impl never matches; descendants override.  Provided so a
    standalone TSymbolTable (no analyser attached) still behaves
    sensibly if a provider isn't wired. }
  Result := nil;
end;

function TUsesChainProvider.IsUnitVisible(const AUnit: string): Boolean;
begin
  Result := True;
end;

function TUsesChainProvider.IsUnitInViewChain(const AUnit: string): Boolean;
begin
  Result := False;
end;

function TUsesChainProvider.LookupViaOuterChains(const AName: string): TSymbol;
begin
  Result := nil;
end;

function TUsesChainProvider.FindBodyType(const AName: string): TSymbol;
begin
  Result := nil;
end;

function TUsesChainProvider.FindMethodOwnerType(const AName: string): TSymbol;
begin
  Result := nil;
end;

function TUsesChainProvider.FindUnitSymbol(const AUnit, AName: string): TSymbol;
begin
  Result := nil;
end;

procedure TUsesChainProvider.NoteInstanceUse(AInst: TObject);
begin
end;

{ ------------------------------------------------------------------ }
{ TTypeDesc                                                           }
{ ------------------------------------------------------------------ }

function TTypeDesc.IsNumeric: Boolean;
begin
  Result := Kind in [tyInteger, tyInt64, tyUInt32, tyUInt64, tyInt8, tySmallInt, tyWord, tyByte, tyEnum, tyDouble, tySingle];
end;

function TTypeDesc.IsFloat: Boolean;
begin
  Result := Kind in [tyDouble, tySingle];
end;

function TTypeDesc.IsString: Boolean;
begin
  Result := Kind = tyString;
end;

function TTypeDesc.IsArrayIndex: Boolean;
begin
  Result := Kind in [tyInteger, tyInt64, tyUInt32, tyUInt64, tyInt8, tySmallInt,
                     tyWord, tyByte, tyBoolean, tyEnum];
end;

function TTypeDesc.HasManagedContent: Boolean;
var
  I: Int;
  RT: TRecordTypeDesc;
begin
  Result := False;
  if IsString() or (Kind in [tyClass, tyInterface, tyDynArray]) then
    Exit(True);
  { 'reference to' closure: the Env half at +8 is a strong ARC reference
    (BUG-20260922-record-closure-field-not-managed). }
  if (Kind = tyProcedural) and TProceduralTypeDesc(Self).IsReference then
    Exit(True);
  if Kind = tyStaticArray then
    Exit((TStaticArrayTypeDesc(Self).ElementType <> nil) and
      TStaticArrayTypeDesc(Self).ElementType.HasManagedContent());
  if Kind = tyRecord then
  begin
    RT := TRecordTypeDesc(Self);
    for I := 0 to RT.Fields.Count - 1 do
      if (TFieldInfo(RT.Fields.Items[I]).TypeDesc <> nil) and
         TFieldInfo(RT.Fields.Items[I]).TypeDesc.HasManagedContent() then
        Exit(True);
  end;
end;

function TTypeDesc.IsOrdinal: Boolean;
begin
  Result := Kind in [tyInteger, tyInt64, tyUInt32, tyUInt64, tyInt8, tySmallInt, tyWord, tyByte, tyBoolean, tyEnum];
end;

function TTypeDesc.IsRecord: Boolean;
begin
  Result := Kind = tyRecord;
end;

function TSetTypeDesc.IsJumbo: Boolean;
begin
  Result := BitCount > 64;
end;

function TSetTypeDesc.RawByteSize: Int;
begin
  Result := (BitCount + 7) div 8;
end;

function TTypeDesc.RawSize: Int;
begin
  case Kind of
    tyByte, tyInt8, tyBoolean: Result := 1;
    tySmallInt, tyWord: Result := 2;
    tyInteger, tyUInt32, tyEnum: Result := 4;
    tyInt64, tyUInt64, tyString, tyClass, tyPointer, tyNil, tyDouble: Result := 8;
    tySingle: Result := 4;
    tyRecord: Result := TRecordTypeDesc(Self).TotalSize();
    tySet:
      if TSetTypeDesc(Self).BitCount <= 32 then Result := 4
      else if TSetTypeDesc(Self).BitCount <= 64 then Result := 8
      else Result := (TSetTypeDesc(Self).RawByteSize() + 7) and (not 7);
    tyStaticArray:
      Result := (TStaticArrayTypeDesc(Self).HighBound -
                 TStaticArrayTypeDesc(Self).LowBound + 1) *
                 TStaticArrayTypeDesc(Self).ElementType.RawSize();
    tyProcedural:
      if TProceduralTypeDesc(Self).IsMethodPtr or
         TProceduralTypeDesc(Self).IsReference then Result := 16
      else Result := 8;
    tyInterface: Result := 16;  { fat pointer: obj@+0, itab@+8 }
  else
    Result := 8;
  end;
end;

function TTypeDesc.ByteSize: Int;
begin
  case Kind of
    tyInteger, tyUInt32, tyEnum: Result := 4;
    tyInt64, tyUInt64:   Result := 8;
    tySmallInt, tyWord:  Result := 2;
    tyByte, tyInt8, tyBoolean: Result := 1;  { true byte; stack slots are alloc4-padded by codegen }
    tyString:            Result := 8;  { pointer size on 64-bit }
    tyRecord:            Result := TRecordTypeDesc(Self).TotalSize();
    tyNil:               Result := 8;
    tyDouble:            Result := 8;
    tySingle:            Result := 4;
    tySet:
      if TSetTypeDesc(Self).BitCount <= 32 then Result := 4
      else if TSetTypeDesc(Self).BitCount <= 64 then Result := 8
      else Result := (TSetTypeDesc(Self).RawByteSize() + 7) and (not 7);
    tyStaticArray:
      Result := (TStaticArrayTypeDesc(Self).HighBound -
                 TStaticArrayTypeDesc(Self).LowBound + 1) *
                 TStaticArrayTypeDesc(Self).ElementType.RawSize();
    tyProcedural:
      if TProceduralTypeDesc(Self).IsMethodPtr or
         TProceduralTypeDesc(Self).IsReference then Result := 16
      else Result := 8;
    tyInterface: Result := 16;  { fat pointer: obj@+0, itab@+8 }
  else
    Result := 8;
  end;
end;

function TTypeDesc.AllocAlign: Int;
begin
  case Kind of
    tyInteger, tyUInt32, tyEnum: Result := 4;
    tyByte, tyInt8, tyBoolean: Result := 1;  { natural alignment }
    tySmallInt, tyWord:  Result := 2;
    tySingle:            Result := 4;
    tyInt64, tyUInt64, tyString:   Result := 8;
    tyRecord:            Result := TRecordTypeDesc(Self).MaxAlign();
    { Sets: 4-byte alignment for the 32-bit register form, else 8 (the 64-bit
      register form and the jumbo byte-array, which we keep 8-aligned). }
    tySet: if TSetTypeDesc(Self).BitCount <= 32 then Result := 4 else Result := 8;
    tyStaticArray: Result := TStaticArrayTypeDesc(Self).ElementType.AllocAlign();
  else
    Result := 8;
  end;
end;

{ ------------------------------------------------------------------ }
{ TRecordTypeDesc                                                     }
{ ------------------------------------------------------------------ }

constructor TRecordTypeDesc.Create(const AName: string; AKind: TTypeKind);
begin
  inherited Create();
  Kind        := AKind;
  Name        := AName;
  FFields     := TObjectList.Create(True);
  FKeys       := TStringList.Create();
  FKeys.Sorted        := True;
  FKeys.CaseSensitive := False;
  FKeys.Duplicates    := dupIgnore;
  FVTable     := nil;  { allocated on first use }
  FImplements := TObjectList.Create(False);  { not owned }
  FProperties := TObjectList.Create(True);   { owned TPropertyInfo }
  FClassAttributes := TStringList.Create();
  FMethodSyms := TDictionary<string, string>.Create();
  FMembers := TOrderedDictionary<string, TSymbol>.Create();
end;

destructor TRecordTypeDesc.Destroy;
begin
  FMembers.Free();
  FGenericMethods.Free();
  FMethodSyms.Free();
  FIntfBindings.Free();
  FClassAttributes.Free();
  FProperties.Free();
  FImplements.Free();
  FKeys.Free();
  FFields.Free();
  FVTable.Free();
  inherited Destroy();
end;

{ Returns the alignment required for AType when laid out inside this record.
  Normally that is AType.AllocAlign.  For a `packed record` the alignment
  drops to 1 — except for ARC-managed fields (string / class / interface /
  dynamic array), which must remain at their natural alignment because the
  runtime helpers (`_StringRelease`, `_ClassRelease`, etc.) perform 64-bit
  loads through the field pointer. }
function TRecordTypeDesc.FieldAlign(AType: TTypeDesc): Int;
begin
  Result := AType.AllocAlign();
  if not FIsPacked then Exit;
  case AType.Kind of
    tyString, tyClass, tyInterface, tyDynArray: { keep natural alignment } ;
  else
    Result := 1;
  end;
end;

{ Cumulative byte position immediately after the last field (or after the
  vptr if no fields have been added yet).  Excludes the record's tail
  padding — that is only applied in TotalSize. }
function TRecordTypeDesc.PackedSize: Int;
var
  I, A: Int;
  FT:   TTypeDesc;
begin
  if HasVTable() then
    Result := 8
  else
    Result := 0;
  for I := 0 to FFields.Count - 1 do
  begin
    FT := TFieldInfo(FFields.Items[I]).TypeDesc;
    A  := FieldAlign(FT);
    if (A > 1) and (Result mod A <> 0) then
      Inc(Result, A - Result mod A);
    Inc(Result, FT.ByteSize());
  end;
end;

procedure TRecordTypeDesc.AddField(const AName: string; AType: TTypeDesc);
var
  Info: TFieldInfo;
begin
  Info := TFieldInfo.Create();
  Info.Name := AName;
  Info.TypeDesc := AType;
  Info.Owner := Self;
  FFields.Add(Info);
  FKeys.AddObject(AName, Info);
  FLaidOut := False;
end;

procedure TRecordTypeDesc.LayOutFields;
var
  I, A, Pos: Int;
  Info: TFieldInfo;
begin
  if FLaidOut then
    Exit;
  if HasVTable() then
    Pos := 8
  else
    Pos := 0;
  for I := 0 to FFields.Count - 1 do
  begin
    Info := TFieldInfo(FFields.Items[I]);
    A := FieldAlign(Info.TypeDesc);
    if (A > 1) and (Pos mod A <> 0) then
      Pos := Pos + (A - Pos mod A);
    Info.FOffset := Pos;
    Pos := Pos + Info.TypeDesc.ByteSize();
  end;
  FLaidOut := True;
end;

function TFieldInfo.GetOffset: Int;
begin
  TRecordTypeDesc(Owner).LayOutFields();
  Result := FOffset;
end;

function TRecordTypeDesc.FindField(const AName: string): TFieldInfo;
var
  Idx: Int;
begin
  if FKeys.Find(AName, Idx) then
    Result := TFieldInfo(FKeys.Objects[Idx])
  else
    Result := nil;
end;

function TRecordTypeDesc.TotalSize: Int;
var
  Algn: Int;
begin
  Result := PackedSize();
  { Tail-pad records up to their own alignment so that arrays of records
    and back-to-back fields stay naturally aligned.  Class instances are
    heap-allocated singletons (never directly in arrays — only references
    to them are), so we leave their size unpadded to match FPC/Delphi
    InstanceSize semantics.  `packed record` similarly suppresses tail
    padding. }
  if Kind = tyClass then Exit;
  if FIsPacked then Exit;
  Algn := MaxAlign();
  if (Algn > 1) and (Result mod Algn <> 0) then
    Inc(Result, Algn - Result mod Algn);
end;

function TRecordTypeDesc.MaxAlign: Int;
var
  I, A: Int;
  FT:   TTypeDesc;
begin
  Result := 1;
  if HasVTable() then
    Result := 8;  { vptr requires 8-byte alignment }
  for I := 0 to FFields.Count - 1 do
  begin
    FT := TFieldInfo(FFields.Items[I]).TypeDesc;
    if FIsPacked then
      A := FieldAlign(FT)        { ARC fields keep natural align; PODs become 1 }
    else
      A := FT.AllocAlign();
    if A > Result then
      Result := A;
  end;
end;

function TRecordTypeDesc.HasVTable: Boolean;
begin
  Result := (FVTable <> nil) and (FVTable.Count > 0);
end;

function TRecordTypeDesc.VTableCount: Int;
begin
  if FVTable = nil then
    Result := 0
  else
    Result := FVTable.Count;
end;

function TRecordTypeDesc.VTableEntryAt(ASlot: Int): TVTableEntry;
begin
  if (FVTable = nil) or (ASlot < 0) or (ASlot >= FVTable.Count) then
    Result := nil
  else
    Result := TVTableEntry(FVTable.Items[ASlot]);
end;

{ The NEWEST slot of that name: a method declared 'reintroduce; virtual;'
  appends a slot that hides the ancestor's, and from this class down the name
  means the new one (an override fills it, a call through this type reaches
  it).  The ancestor's slot stays reachable through the ancestor's own
  descriptor, which never sees the newer entry. }
function TRecordTypeDesc.FindVTableSlot(const AMethodName: string): Int;
var
  I: Int;
  E: TVTableEntry;
begin
  Result := -1;
  if FVTable = nil then Exit;
  for I := FVTable.Count - 1 downto 0 do
  begin
    E := TVTableEntry(FVTable.Items[I]);
    if SameText(E.MethName, AMethodName) then
    begin
      Exit(I);
    end;
  end;
end;

function TRecordTypeDesc.AddVTableSlot(const AMethodName, AImplName: string): Int;
var
  E: TVTableEntry;
begin
  if FVTable = nil then
    FVTable := TObjectList.Create(True);
  E            := TVTableEntry.Create();
  E.Slot       := FVTable.Count;
  E.MethName := AMethodName;
  E.ImplName   := AImplName;
  FVTable.Add(E);
  Result := E.Slot;
end;

procedure TRecordTypeDesc.OverrideVTableSlot(ASlot: Int; const AImplName: string);
begin
  if (FVTable <> nil) and (ASlot >= 0) and (ASlot < FVTable.Count) then
    TVTableEntry(FVTable.Items[ASlot]).ImplName := AImplName;
end;

procedure TRecordTypeDesc.SetVTableRetType(ASlot: Int; AType: TTypeDesc);
begin
  if (FVTable <> nil) and (ASlot >= 0) and (ASlot < FVTable.Count) then
    TVTableEntry(FVTable.Items[ASlot]).RetType := AType;
end;

procedure TRecordTypeDesc.AddImplements(AIntf: TInterfaceTypeDesc);
begin
  FImplements.Add(AIntf);
end;

procedure TRecordTypeDesc.BindIntfMethod(AIntf: TInterfaceTypeDesc;
  AIndex: Int; const AEmitName: string);
var
  Binding: TIntfBinding;
begin
  if FIntfBindings = nil then
    FIntfBindings := TObjectList.Create(True);
  Binding := TIntfBinding.Create();
  Binding.Intf := AIntf;
  Binding.Index := AIndex;
  Binding.EmitName := AEmitName;
  FIntfBindings.Add(Binding);
end;

function TRecordTypeDesc.IntfMethodSym(AIntf: TInterfaceTypeDesc;
  AIndex: Int): string;
var
  I: Int;
  Binding: TIntfBinding;
begin
  Result := '';
  if FIntfBindings = nil then
    Exit;
  for I := 0 to FIntfBindings.Count - 1 do
  begin
    Binding := TIntfBinding(FIntfBindings.Items[I]);
    if (Binding.Intf = AIntf) and (Binding.Index = AIndex) then
      Exit(Binding.EmitName);
  end;
end;

function TRecordTypeDesc.ImplementsCount: Int;
begin
  Result := FImplements.Count;
end;

function TRecordTypeDesc.ImplementsIntfAt(AIndex: Int): TInterfaceTypeDesc;
begin
  Result := TInterfaceTypeDesc(FImplements.Items[AIndex]);
end;

procedure TRecordTypeDesc.SetVTableSlotAt(ASlot: Int;
  const AMethodName, AImplName: string);
var
  E: TVTableEntry;
begin
  if ASlot < 0 then Exit;
  if FVTable = nil then
    FVTable := TObjectList.Create(True);
  { Grow with placeholder slots so ASlot is a valid index.  Placeholders
    carry an empty MethName so FindVTableSlot never matches them. }
  while FVTable.Count <= ASlot do
  begin
    E      := TVTableEntry.Create();
    E.Slot := FVTable.Count;
    E.MethName := '';
    E.ImplName := '';
    FVTable.Add(E);
  end;
  E := TVTableEntry(FVTable.Items[ASlot]);
  E.MethName := AMethodName;
  E.ImplName := AImplName;
end;

procedure TRecordTypeDesc.AddMethodSym(const AName, AEmitName: string);
begin
  if (AName = '') or (AEmitName = '') then Exit;
  { SetItem, not Add: the semantic pass may revisit a method, and the later
    value is the resolved one.  Keys are LOWER-CASED on the way in and out --
    Pascal identifiers are case-insensitive, but TDictionary hashes the exact
    bytes, so an interface declaring `Id` must still find a class that spells
    it `ID`. }
  FMethodSyms.SetItem(LowerCase(AName), AEmitName);
end;

{ Empty means "not declared here" -- the caller walks to Parent.  Deliberately
  NOT recursive: the caller needs to know WHICH class in the chain declared the
  method, and a recursive lookup would hide that. }
function TRecordTypeDesc.FindMethodSym(const AName: string): string;
begin
  if not FMethodSyms.TryGetValue(LowerCase(AName), Result) then
    Result := '';
end;

procedure TRecordTypeDesc.AddMember(const AName: string; ASym: TSymbol);
begin
  FMembers.SetItem(LowerCase(AName), ASym);
end;

procedure TRecordTypeDesc.AddGenericMethod(const AName: string;
  ATemplate: TObject);
begin
  if FGenericMethods = nil then
  begin
    FGenericMethods := TStringList.Create();
    FGenericMethods.CaseSensitive := False;
  end;
  if FGenericMethods.IndexOf(AName) < 0 then
    FGenericMethods.AddObject(AName, ATemplate);
end;

function TRecordTypeDesc.FindGenericMethod(const AName: string): TObject;
var
  I: Int;
begin
  Result := nil;
  if FGenericMethods = nil then Exit;
  I := FGenericMethods.IndexOf(AName);
  if I >= 0 then
    Result := FGenericMethods.Objects[I];
end;

function TRecordTypeDesc.FindMember(const AName: string): TSymbol;
begin
  if not FMembers.TryGetValue(LowerCase(AName), Result) then
    Result := nil;
end;

procedure TRecordTypeDesc.CopyVTableFrom(AParent: TRecordTypeDesc);
var
  I: Int;
  Src, Dst: TVTableEntry;
begin
  if (AParent = nil) or (AParent.VTableCount() = 0) then Exit;
  if FVTable = nil then
    FVTable := TObjectList.Create(True);
  for I := 0 to AParent.VTableCount() - 1 do
  begin
    Src      := AParent.VTableEntryAt(I);
    Dst      := TVTableEntry.Create();
    Dst.Slot       := Src.Slot;
    Dst.MethName   := Src.MethName;
    Dst.ImplName   := Src.ImplName;
    Dst.IsAbstract := Src.IsAbstract;
    Dst.RetType    := Src.RetType;
    FVTable.Add(Dst);
  end;
end;

{ ------------------------------------------------------------------ }
{ TInterfaceTypeDesc                                                  }
{ ------------------------------------------------------------------ }

procedure TRecordTypeDesc.AddProperty(AProp: TPropertyInfo);
begin
  FProperties.Add(AProp);
end;

function TRecordTypeDesc.FindProperty(const AName: string): TPropertyInfo;
var
  I:    Int;
  Walk: TRecordTypeDesc;
begin
  Walk := Self;
  while Walk <> nil do
  begin
    for I := 0 to Walk.FProperties.Count - 1 do
      if SameText(TPropertyInfo(Walk.FProperties.Items[I]).Name, AName) then
      begin
        Exit(TPropertyInfo(Walk.FProperties.Items[I]));
      end;
    Walk := Walk.Parent;
  end;
  Result := nil;
end;

function TRecordTypeDesc.FindIndexedProperty: TPropertyInfo;
var
  I:    Int;
  P:    TPropertyInfo;
  Walk: TRecordTypeDesc;
begin
  Walk := Self;
  while Walk <> nil do
  begin
    for I := 0 to Walk.FProperties.Count - 1 do
    begin
      P := TPropertyInfo(Walk.FProperties.Items[I]);
      if (P.IndexParamName <> '') and (P.ReadMethod <> '') then
      begin
        Exit(P);
      end;
    end;
    Walk := Walk.Parent;
  end;
  Result := nil;
end;

function TRecordTypeDesc.FindDefaultProperty: TPropertyInfo;
{ Returns the property marked `default` (Obj[I] sugar), walking the inheritance
  chain; nil if the class has no default property. }
var
  I:    Int;
  P:    TPropertyInfo;
  Walk: TRecordTypeDesc;
begin
  Walk := Self;
  while Walk <> nil do
  begin
    for I := 0 to Walk.FProperties.Count - 1 do
    begin
      P := TPropertyInfo(Walk.FProperties.Items[I]);
      if P.IsDefault then Exit(P);
    end;
    Walk := Walk.Parent;
  end;
  Result := nil;
end;

procedure TRecordTypeDesc.AddClassAttribute(const AName: string);
begin
  FClassAttributes.Add(AName);
end;

function TRecordTypeDesc.ClassAttributeCount: Int;
begin
  Result := FClassAttributes.Count;
end;

function TRecordTypeDesc.ClassAttributeAt(AIndex: Int): string;
begin
  Result := FClassAttributes.Strings[AIndex];
end;

constructor TInterfaceTypeDesc.Create(const AName: string);
begin
  inherited Create();
  Kind         := tyInterface;
  Name         := AName;
  FMethods     := TStringList.Create();
  FMethods.CaseSensitive := False;
  FReturnTypes := TStringList.Create();
  FReturnDescs := TObjectList.Create(False);
  FDeclUnits   := TStringList.Create();
  FArgNames    := TStringList.Create();
  FArgTypes    := TObjectList.Create(False);
  FParamIsVar  := TStringList.Create();
  FParamInfos  := TObjectList.Create(True);
  FProperties  := TObjectList.Create(True);
  FParent      := nil;
end;

destructor TInterfaceTypeDesc.Destroy;
begin
  FProperties.Free();
  FParamInfos.Free();
  FParamIsVar.Free();
  FReturnTypes.Free();
  FReturnDescs.Free();
  FDeclUnits.Free();
  FArgNames.Free();
  FArgTypes.Free();
  FMethods.Free();
  inherited Destroy();
end;

procedure TInterfaceTypeDesc.AddProperty(AInfo: TPropertyInfo);
begin
  FProperties.Add(AInfo);
end;

function TInterfaceTypeDesc.HasOwnProperty(const AName: string): Boolean;
var
  I: Int;
begin
  for I := 0 to FProperties.Count - 1 do
    if SameText(TPropertyInfo(FProperties.Items[I]).Name, AName) then
      Exit(True);
  Result := False;
end;

function TInterfaceTypeDesc.FindProperty(const AName: string): TPropertyInfo;
var
  I: Int;
begin
  for I := 0 to FProperties.Count - 1 do
  begin
    Result := TPropertyInfo(FProperties.Items[I]);
    if SameText(Result.Name, AName) then
      Exit;
  end;
  if FParent <> nil then
    Exit(FParent.FindProperty(AName));
  Result := nil;
end;

function TInterfaceTypeDesc.FindDefaultProperty: TPropertyInfo;
{ the property marked `default` (I[K] sugar), own then inherited; nil if
  the interface has none }
var
  I: Int;
begin
  for I := 0 to FProperties.Count - 1 do
  begin
    Result := TPropertyInfo(FProperties.Items[I]);
    if Result.IsDefault then
      Exit;
  end;
  if FParent <> nil then
    Exit(FParent.FindDefaultProperty());
  Result := nil;
end;

procedure TInterfaceTypeDesc.AddMethod(const AName: string;
  const AReturnTypeName: string; const AParamIsVar: string;
  AParams: TObjectList; const ADeclUnit: string);
var
  I: Int;
begin
  if AParams <> nil then
    for I := 0 to AParams.Count - 1 do
      TIntfParamInfo(AParams.Items[I]).Owner := Self;
  FMethods.Add(AName);
  FReturnTypes.Add(AReturnTypeName);
  FReturnDescs.Add(nil);
  FDeclUnits.Add(ADeclUnit);
  FParamIsVar.Add(AParamIsVar);
  FParamInfos.Add(AParams);
end;

procedure TInterfaceTypeDesc.AddTypeArg(const AName: string;
  AType: TTypeDesc);
begin
  FArgNames.Add(AName);
  FArgTypes.Add(AType);
end;

function TInterfaceTypeDesc.TypeArgCount: Int;
begin
  Result := FArgNames.Count;
end;

function TInterfaceTypeDesc.TypeArgName(AIndex: Int): string;
begin
  Result := FArgNames.Strings[AIndex];
end;

function TInterfaceTypeDesc.TypeArg(AIndex: Int): TTypeDesc;
begin
  Result := TTypeDesc(FArgTypes.Items[AIndex]);
end;

procedure TInterfaceTypeDesc.InheritMethods(AParent: TInterfaceTypeDesc);
var
  I: Int;
begin
  for I := 0 to AParent.MethodCount() - 1 do
  begin
    Self.AddMethod(AParent.MethodName(I), AParent.MethodReturnTypeName(I),
      AParent.MethodParamVarFlagsStr(I), nil, AParent.MethodDeclUnit(I));
  end;
end;

function TInterfaceTypeDesc.MethodOwner(AIndex: Int): TInterfaceTypeDesc;
begin
  Result := Self;
  while (Result.Parent <> nil) and (AIndex < Result.Parent.MethodCount()) do
    Result := Result.Parent;
end;

function TInterfaceTypeDesc.MethodReturnType(AIndex: Int): TTypeDesc;
begin
  if Self.MethodOwner(AIndex) <> Self then
    Exit(FParent.MethodReturnType(AIndex));
  Result := TTypeDesc(FReturnDescs.Items[AIndex]);
end;

procedure TInterfaceTypeDesc.SetMethodReturnType(AIndex: Int;
  AType: TTypeDesc);
begin
  FReturnDescs.Items[AIndex] := AType;
end;

function TInterfaceTypeDesc.MethodDeclUnit(AIndex: Int): string;
begin
  Result := FDeclUnits.Strings[AIndex];
end;

function TInterfaceTypeDesc.MethodParams(AMethodIndex: Int): TObjectList;
begin
  if (AMethodIndex >= 0) and (Self.MethodOwner(AMethodIndex) <> Self) then
    Exit(FParent.MethodParams(AMethodIndex));
  Result := nil;
  if (AMethodIndex >= 0) and (AMethodIndex < FParamInfos.Count) then
    Result := TObjectList(FParamInfos.Items[AMethodIndex]);
end;

function TInterfaceTypeDesc.MethodNameCount(const AName: string): Int;
var
  I: Int;
begin
  Result := 0;
  for I := 0 to FMethods.Count - 1 do
    if SameText(FMethods.Strings[I], AName) then
      Inc(Result);
end;

function TInterfaceTypeDesc.HasMethod(const AName: string): Boolean;
begin
  Result := FMethods.IndexOf(AName) >= 0;
end;

function TInterfaceTypeDesc.MethodCount: Int;
begin
  Result := FMethods.Count;
end;

function TInterfaceTypeDesc.MethodName(AIndex: Int): string;
begin
  Result := FMethods.Strings[AIndex];
end;

function TInterfaceTypeDesc.MethodReturnTypeName(AIndex: Int): string;
begin
  Result := FReturnTypes.Strings[AIndex];
end;

function TInterfaceTypeDesc.MethodIndex(const AName: string): Int;
begin
  Result := FMethods.IndexOf(AName);
end;

function TInterfaceTypeDesc.MethodParamIsVar(AMethodIndex: Int;
  AParamIndex: Int): Boolean;
var
  Flags:  string;
  Idx:    Int;
  CurPar: Int;
begin
  Result := False;
  if (AMethodIndex < 0) or (AMethodIndex >= FParamIsVar.Count) then Exit;
  Flags := FParamIsVar.Strings[AMethodIndex];
  if Flags = '' then Exit;
  { Walk through comma-separated '0'/'1' flags to find AParamIndex.
    Blaise strings are 0-based — starting at index 1 skipped the first
    parameter's flag entirely (var/out at position 0 was never seen). }
  CurPar := 0;
  Idx    := 0;
  while Idx < Length(Flags) do
  begin
    if Flags[Idx] = ',' then
      CurPar := CurPar + 1
    else if CurPar = AParamIndex then
    begin
      Exit(Flags[Idx] = '1');
    end;
    Idx := Idx + 1;
  end;
end;

function TInterfaceTypeDesc.MethodParamVarFlagsStr(AMethodIndex: Int): string;
begin
  if (AMethodIndex >= 0) and (AMethodIndex < FParamIsVar.Count) then
    Result := FParamIsVar.Strings[AMethodIndex]
  else
    Result := '';
end;

{ ------------------------------------------------------------------ }
{ TSymbol                                                             }
{ ------------------------------------------------------------------ }

constructor TSymbol.Create(const AName: string; AKind: TSymbolKind; AType: TTypeDesc);
begin
  inherited Create();
  Name     := AName;
  Kind     := AKind;
  TypeDesc := AType;
  Params   := TObjectList.Create(True);
  IsWeak   := False;
end;

destructor TSymbol.Destroy;
begin
  { Params and ConstArray are owned class fields — released by ARC field
    cleanup. }
  inherited Destroy();
end;

{ ------------------------------------------------------------------ }
{ TScope                                                              }
{ ------------------------------------------------------------------ }

constructor TScope.Create(AParent: TScope);
begin
  inherited Create();
  FParent  := AParent;
  FSymbols := TObjectList.Create(True);
  FKeys    := TStringList.Create();
  FKeys.Sorted        := True;
  FKeys.CaseSensitive := False;
  FKeys.Duplicates    := dupIgnore;  { we check manually before inserting }
end;

destructor TScope.Destroy;
begin
  { FKeys and FSymbols are owned class fields — ARC field cleanup releases
    them automatically.  Swift-style: destructors handle side-effects only,
    not the release of owned storage. }
  inherited Destroy();
end;

function TScope.Define(ASymbol: TSymbol): Boolean;
var
  Idx: Int;
  Existing, Tail: TSymbol;
begin
  if FKeys.Find(ASymbol.Name, Idx) then
  begin
    Existing := TSymbol(FKeys.Objects[Idx]);
    { Overload chaining: both old and new must be overload-marked
      procedures or functions.  Mixing overload + non-overload is a
      duplicate-identifier error. }
    if ASymbol.IsOverload and Existing.IsOverload and
       (ASymbol.Kind in [skProcedure, skFunction]) and
       (Existing.Kind in [skProcedure, skFunction]) then
    begin
      Tail := Existing;
      while Tail.NextOverload <> nil do
        Tail := Tail.NextOverload;
      Tail.NextOverload := ASymbol;
      FSymbols.Add(ASymbol);  { take ownership; lookup walks the chain via Existing }
      Exit(True);
    end;
    Exit(False);
  end;
  FSymbols.Add(ASymbol);
  { Store the TSymbol pointer directly in the string list's Objects slot. }
  FKeys.AddObject(ASymbol.Name, ASymbol);
  Result := True;
end;

function TScope.ExtractLocal(const AName: string): TSymbol;
var
  Idx: Int;
begin
  Result := nil;
  if not FKeys.Find(AName, Idx) then Exit;
  Result := TSymbol(FKeys.Objects[Idx]);
  FKeys.Delete(Idx);              { free the name }
  FSymbols.Extract(Result);       { detach without freeing }
end;

function TScope.LookupLocal(const AName: string): TSymbol;
var
  Idx: Int;
begin
  if FKeys.Find(AName, Idx) then
    Result := TSymbol(FKeys.Objects[Idx])
  else
    Result := nil;
end;

function TScope.Lookup(const AName: string): TSymbol;
var
  S: TScope;
begin
  S := Self;
  while S <> nil do
  begin
    Result := S.LookupLocal(AName);
    if Result <> nil then
      Exit;
    S := S.FParent;
  end;
  Result := nil;
end;

function TScope.SymbolCount: Int;
begin
  Result := FSymbols.Count;
end;

function TScope.SymbolAt(AIdx: Int): TSymbol;
begin
  Result := TSymbol(FSymbols.Items[AIdx]);
end;

{ ------------------------------------------------------------------ }
{ TEnumTypeDesc                                                       }
{ ------------------------------------------------------------------ }

constructor TEnumTypeDesc.Create(const AName: string);
begin
  inherited Create();
  Kind    := tyEnum;
  Name    := AName;
  Members := TStringList.Create();
  DisplayNames := TStringList.Create();
end;

destructor TEnumTypeDesc.Destroy;
begin
  Members.Free();
  DisplayNames.Free();
  inherited Destroy();
end;

procedure TEnumTypeDesc.AddMember(const AMember: string; AOrdinal: Int);
begin
  Members.AddObject(AMember, TObject(Pointer(UInt(AOrdinal))));
end;

function TEnumTypeDesc.NameAt(AIndex: Int): string;
begin
  Result := '';
  if AIndex < DisplayNames.Count then
    Result := DisplayNames.Strings[AIndex];
  if Result = '' then
    Result := Members.Strings[AIndex];
end;

function TEnumTypeDesc.MemberAtOrdinal(AOrdinal: Int): string;
var
  I: Int;
begin
  Result := '';
  for I := 0 to Members.Count - 1 do
    if Self.OrdinalAt(I) = AOrdinal then
      Exit(Members.Strings[I]);
end;

function TEnumTypeDesc.Host: TEnumTypeDesc;
begin
  Result := HostEnum;
  if Result = nil then
    Result := Self;
end;

function TEnumTypeDesc.OrdinalAt(AIndex: Int): Int;
begin
  Result := Int(UInt(Pointer(Members.Objects[AIndex])));
end;

function TEnumTypeDesc.OrdinalOf(const AMember: string): Int;
var
  I: Int;
begin
  for I := 0 to Members.Count - 1 do
    if SameText(Members.Strings[I], AMember) then
    begin
      Exit(Self.OrdinalAt(I));
    end;
  Result := -1;
end;

function TEnumTypeDesc.MaxOrdinal: Int;
var
  I, V: Int;
begin
  if Members.Count = 0 then
    Exit(0);
  Result := Self.OrdinalAt(0);
  for I := 1 to Members.Count - 1 do
  begin
    V := Self.OrdinalAt(I);
    if V > Result then
      Result := V;
  end;
end;

function TEnumTypeDesc.MinOrdinal: Int;
var
  I, V: Int;
begin
  if Members.Count = 0 then
    Exit(0);
  Result := Self.OrdinalAt(0);
  for I := 1 to Members.Count - 1 do
  begin
    V := Self.OrdinalAt(I);
    if V < Result then
      Result := V;
  end;
end;

constructor TProceduralTypeDesc.Create(const AName: string);
begin
  inherited Create();
  Kind       := tyProcedural;
  Name       := AName;
  Params     := TObjectList.Create(True);
  ReturnType := nil;
end;

destructor TProceduralTypeDesc.Destroy;
begin
  Params.Free();
  inherited Destroy();
end;

function PlainType(AType: TTypeDesc): TTypeDesc;
begin
  Result := AType;
  if (AType <> nil) and (AType.Plain <> nil) then
    Result := AType.Plain;
end;

function SameType(A, B: TTypeDesc): Boolean;
begin
  Result := PlainType(A) = PlainType(B);
end;

function ProcParamTypesMatch(A, B: TTypeDesc): Boolean;
begin
  if SameType(A, B) then Exit(True);
  Result := False;
  if (A = nil) or (B = nil) then Exit;
  if (A.Kind = tyPointer) and (B.Kind = tyPointer) then
    Result := SameType(TPointerTypeDesc(A).BaseType,
      TPointerTypeDesc(B).BaseType)
  { 'set of TE' written out, beside a name for it }
  else if (A.Kind = tySet) and (B.Kind = tySet) then
    Result := (TSetTypeDesc(A).BitCount = TSetTypeDesc(B).BitCount) and
      (TSetTypeDesc(A).BaseType <> nil) and
      SameType(TSetTypeDesc(A).BaseType, TSetTypeDesc(B).BaseType)
  else if (A.Kind = tyOpenArray) and (B.Kind = tyOpenArray) then
    Result := ProcParamTypesMatch(TOpenArrayTypeDesc(A).ElementType,
      TOpenArrayTypeDesc(B).ElementType);
end;

function TProceduralTypeDesc.IsCompatibleWith(AOther: TProceduralTypeDesc): Boolean;
var
  I: Int;
  PA, PB: TProcParamInfo;
begin
  Result := False;
  if AOther = nil then Exit;
  if IsMethodPtr <> AOther.IsMethodPtr then Exit;
  if IsReference <> AOther.IsReference then Exit;
  if (ReturnType = nil) <> (AOther.ReturnType = nil) then Exit;
  if (ReturnType <> nil) and not SameType(ReturnType, AOther.ReturnType) then Exit;
  if Params.Count <> AOther.Params.Count then Exit;
  for I := 0 to Params.Count - 1 do
  begin
    PA := TProcParamInfo(Params.Items[I]);
    PB := TProcParamInfo(AOther.Params.Items[I]);
    if not ProcParamTypesMatch(PA.TypeDesc, PB.TypeDesc) then Exit;
    if PA.IsVarParam <> PB.IsVarParam then Exit;
    if PA.IsConstParam <> PB.IsConstParam then Exit;
  end;
  Result := True;
end;

function TProceduralTypeDesc.SignatureMatches(AOther: TProceduralTypeDesc): Boolean;
{ Flag-agnostic signature comparison: params and return type must match,
  but IsMethodPtr/IsReference may differ.  Used by the method-pointer →
  'reference to' coercion (docs/anonymous-methods-design.adoc, Conversions):
  a method pointer becomes a closure whose Env is the strong-retained
  receiver, so only the CALLABLE shape has to agree. }
var
  I: Int;
  PA, PB: TProcParamInfo;
begin
  Result := False;
  if AOther = nil then Exit;
  if (ReturnType = nil) <> (AOther.ReturnType = nil) then Exit;
  if (ReturnType <> nil) and not SameType(ReturnType, AOther.ReturnType) then Exit;
  if Params.Count <> AOther.Params.Count then Exit;
  for I := 0 to Params.Count - 1 do
  begin
    PA := TProcParamInfo(Params.Items[I]);
    PB := TProcParamInfo(AOther.Params.Items[I]);
    if not ProcParamTypesMatch(PA.TypeDesc, PB.TypeDesc) then Exit;
    if PA.IsVarParam <> PB.IsVarParam then Exit;
    if PA.IsConstParam <> PB.IsConstParam then Exit;
  end;
  Result := True;
end;

{ ------------------------------------------------------------------ }
{ TSymbolTable                                                        }
{ ------------------------------------------------------------------ }

procedure TSymbolTable.NoteClassVarEmit(const AName: string;
  const AOwner: string);
begin
  if (AName = '') or (FClassVarEmits.IndexOf(AName) >= 0) then
    Exit;
  FClassVarEmits.Add(AName);
  if AOwner <> '' then
    FClassVarOwners.Add(AName, AOwner);
end;

function TSymbolTable.ClassVarOwner(const AName: string): string;
begin
  if not FClassVarOwners.TryGetValue(AName, Result) then
    Result := '';
end;

function TSymbolTable.IsClassVarEmit(const AName: string): Boolean;
begin
  Result := (AName <> '') and (FClassVarEmits.IndexOf(AName) >= 0);
end;

constructor TSymbolTable.Create;
var
  I: Int;
begin
  inherited Create();
  FClassVarEmits := TStringList.Create();
  FClassVarOwners := TDictionary<string, string>.Create();
  FScopeStack := TObjectList.Create(True);
  FAllTypes   := TObjectList.Create(True);
  FGenerics   := TStringList.Create();
  { Case-INsensitive, like every other name lookup in the language: Pascal
    identifiers are case-insensitive, so `tbox<Integer>` names the same generic
    as `TBox<Integer>` (GH #212).  This list was the one registry created
    case-sensitive, which made a generic reference resolve or not depending on
    how it happened to be spelled at the use site — while the non-generic types
    beside it resolved from any spelling.  FGenericRoutines below is already
    case-insensitive; this matches it. }
  FGenerics.CaseSensitive := False;
  { Owns (retains) registered generic templates so FGenerics' references stay
    valid even after the originating AST is torn down. }
  FGenericTemplates := TObjectList.Create(True);
  FGenericDeclUnits := TStringList.Create();
  FGenericRoutines := TStringList.Create();
  FGenericRoutines.CaseSensitive := False;
  FGenericRoutineDeclUnits := TStringList.Create();
  FPrivateGenerics := TStringList.Create();
  FPrivateGenerics.CaseSensitive := False;
  FLinkedGenerics := TStringList.Create();
  FLinkedGenerics.CaseSensitive := False;
  FLinkedGenericUnits := TStringList.Create();
  FImportedDecls   := TObjectList.Create(True);
  FLeakedDeps := TStringList.Create();
  FLeakedDeps.Sorted := True;
  FLeakedDeps.Duplicates := dupIgnore;
  FLeakedDeps.CaseSensitive := False;
  FShadowedBuiltins := TStringList.Create();
  FShadowedBuiltins.Sorted := True;
  FShadowedBuiltins.CaseSensitive := False;
  FShadowedBuiltinsKeep := TObjectList.Create(True);
  FDisplacedMembers := TObjectList.Create(True);
  FBuiltinRoutines := TStringList.Create();
  FBuiltinRoutines.Sorted := True;
  FBuiltinRoutines.CaseSensitive := False;
  FBuiltinRoutines.Duplicates := dupIgnore;
  { Global scope — parent = nil }
  FScopeStack.Add(TScope.Create(nil));
  RegisterBuiltins();
  { Everything defined so far is the implicit System unit. }
  for I := 0 to GlobalScope().SymbolCount() - 1 do
  begin
    GlobalScope().SymbolAt(I).IsBuiltin := True;
    if GlobalScope().SymbolAt(I).Kind in [skProcedure, skFunction] then
      FBuiltinRoutines.Add(GlobalScope().SymbolAt(I).Name);
  end;
end;

destructor TSymbolTable.Destroy;
begin
  FShadowedBuiltins.Free();
  FShadowedBuiltinsKeep.Free();
  FDisplacedMembers.Free();
  FBuiltinRoutines.Free();
  FLeakedDeps.Free();
  FImportedDecls.Free();
  FGenericRoutines.Free();
  { FGenerics, FGenericTemplates, FScopeStack, FAllTypes are owned class fields — released by
    ARC field cleanup. }
  inherited Destroy();
end;

function TSymbolTable.NewType(AKind: TTypeKind; const AName: string): TTypeDesc;
begin
  Result      := TTypeDesc.Create();
  Result.Kind := AKind;
  Result.Name := AName;
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewRecordType(const AName: string): TRecordTypeDesc;
begin
  Result := TRecordTypeDesc.Create(AName, tyRecord);
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewSubrangeType(const AName: string; ABase: TTypeDesc;
                                      ALow, AHigh: Int64): TTypeDesc;
begin
  if ABase is TEnumTypeDesc then
    Exit(Self.NewEnumSubrangeType(AName, TEnumTypeDesc(ABase), ALow, AHigh));
  Result := NewType(ABase.Kind, AName);
  Result.IsSubrange   := True;
  Result.SubrangeLow  := ALow;
  Result.SubrangeHigh := AHigh;
end;

function TSymbolTable.NewClassType(const AName: string): TRecordTypeDesc;
begin
  Result := TRecordTypeDesc.Create(AName, tyClass);
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewInterfaceType(const AName: string): TInterfaceTypeDesc;
begin
  Result := TInterfaceTypeDesc.Create(AName);
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewPointerType(const AName: string; ABase: TTypeDesc): TPointerTypeDesc;
begin
  Result          := TPointerTypeDesc.Create();
  Result.Kind     := tyPointer;
  Result.Name     := AName;
  Result.BaseType := ABase;
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewMetaClassType(const AName: string; ABase: TTypeDesc): TMetaClassTypeDesc;
begin
  Result           := TMetaClassTypeDesc.Create();
  Result.Kind      := tyMetaClass;
  Result.Name      := AName;
  Result.BaseClass := ABase;
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewEnumSubrangeType(const AName: string;
  ABase: TEnumTypeDesc; ALow, AHigh: Int64): TEnumTypeDesc;
var
  I: Int;
begin
  Result := Self.NewEnumType(AName);
  Result.HostEnum := ABase.Host();
  { the members are copied, so every reader of an enumeration's works }
  for I := 0 to ABase.Members.Count - 1 do
    Result.AddMember(ABase.Members.Strings[I], ABase.OrdinalAt(I));
  Result.DisplayNames.AddStrings(ABase.DisplayNames);
  Result.IsSubrange   := True;
  Result.SubrangeLow  := ALow;
  Result.SubrangeHigh := AHigh;
end;

function TSymbolTable.NewEnumType(const AName: string): TEnumTypeDesc;
begin
  Result := TEnumTypeDesc.Create(AName);
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewSetType(const AName: string; ABase: TEnumTypeDesc): TSetTypeDesc;
begin
  Result          := TSetTypeDesc.Create();
  Result.Kind     := tySet;
  Result.Name     := AName;
  Result.BaseType := ABase;
  { A member's bit is its declared ORDINAL, so the bitmap spans bits
    0..MaxOrdinal -- not 0..Members.Count-1, which an enum with explicit
    ordinals such as (sA = 5, sB = 10) would overrun. }
  if ABase.Members.Count = 0 then
    Result.BitCount := 0
  else
    Result.BitCount := ABase.MaxOrdinal() + 1;
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewOrdinalSetType(const AName: string; ABase: TTypeDesc;
  ABitCount: Int): TSetTypeDesc;
begin
  Result          := TSetTypeDesc.Create();
  Result.Kind     := tySet;
  Result.Name     := AName;
  Result.BaseType := ABase;
  Result.BitCount := ABitCount;
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewProceduralType(const AName: string): TProceduralTypeDesc;
begin
  Result := TProceduralTypeDesc.Create(AName);
  FAllTypes.Add(Result);
end;

function TSymbolTable.NewOpenArrayType(AElementType: TTypeDesc): TOpenArrayTypeDesc;
begin
  Result             := TOpenArrayTypeDesc.Create();
  Result.Kind        := tyOpenArray;
  Result.Name        := 'array of ' + TypeKeyName(PlainType(AElementType));
  Result.ElementType := AElementType;
  FAllTypes.Add(Result);
end;

function TSymbolTable.ParamTypeFor(AType: TTypeDesc;
  AIsOpenArray: Boolean): TTypeDesc;
begin
  if AIsOpenArray and (AType <> nil) then
    Result := NewOpenArrayType(AType)
  else
    Result := AType;
end;

function TSymbolTable.NewStaticArrayType(AElementType: TTypeDesc;
  ALow, AHigh: Int): TStaticArrayTypeDesc;
begin
  Result             := TStaticArrayTypeDesc.Create();
  Result.Kind        := tyStaticArray;
  Result.Name        := Format('array[%d..%d] of %s', [ALow, AHigh, TypeKeyName(AElementType)]);
  Result.ElementType := AElementType;
  Result.LowBound    := ALow;
  Result.HighBound   := AHigh;
  FAllTypes.Add(Result);
end;

{ AType, registered as AKey, is APlain with the enumerations of its arrays. }
procedure TSymbolTable.KeyByIndex(AType, APlain: TTypeDesc; const AKey: string);
begin
  AType.IndexKey := AKey;
  AType.Plain := APlain;
  AType.Name := APlain.Name;
  Self.DefineGlobal(TSymbol.Create(AType.IndexKey, skType, AType));
end;

function TSymbolTable.StaticArrayTypeFor(AElementType: TTypeDesc;
  ALow, AHigh: Int; AIndexEnum: TTypeDesc): TStaticArrayTypeDesc;
var
  Found: TTypeDesc;
  Key: string;
begin
  if (AIndexEnum <> nil) or (AElementType.IndexKey <> '') then
  begin
    Key := Format('array[%d..%d', [ALow, AHigh]);
    if AIndexEnum <> nil then
      Key := Key + ':' + TypeKeyName(AIndexEnum);
    Key := Key + '] of ' + TypeKeyName(AElementType);
    Result := TStaticArrayTypeDesc(Self.FindType(Key));
    if Result = nil then
    begin
      Result := Self.NewStaticArrayType(AElementType, ALow, AHigh);
      Result.IndexEnum := AIndexEnum;
      Self.KeyByIndex(Result, Self.StaticArrayTypeFor(PlainType(AElementType),
        ALow, AHigh), Key);
    end;
    Exit;
  end;
  Found := Self.FindType(Format('array[%d..%d] of %s',
    [ALow, AHigh, TypeKeyName(AElementType)]));
  if Found = nil then
  begin
    Result := Self.NewStaticArrayType(AElementType, ALow, AHigh);
    Self.DefineGlobal(TSymbol.Create(Result.Name, skType, Result));
    Exit;
  end;
  Result := TStaticArrayTypeDesc(Found);
end;

function TSymbolTable.DynArrayTypeFor(AElementType: TTypeDesc): TDynArrayTypeDesc;
begin
  Result := TDynArrayTypeDesc(Self.FindType(
    'array of ' + TypeKeyName(AElementType)));
  if Result = nil then
  begin
    Result := Self.NewDynArrayType(AElementType);
    if AElementType.IndexKey <> '' then
      Self.KeyByIndex(Result, Self.DynArrayTypeFor(PlainType(AElementType)),
        Result.Name)
    else
      Self.DefineGlobal(TSymbol.Create(Result.Name, skType, Result));
  end;
end;

function TSymbolTable.PointerTypeFor(ABase: TTypeDesc): TPointerTypeDesc;
var
  CanonName: string;
begin
  CanonName := '^' + TypeKeyName(ABase);
  Result := TPointerTypeDesc(Self.FindType(CanonName));
  if Result = nil then
  begin
    Result := Self.NewPointerType(CanonName, ABase);
    if ABase.IndexKey <> '' then
      Self.KeyByIndex(Result, Self.PointerTypeFor(PlainType(ABase)), CanonName)
    else
      Self.DefineGlobal(TSymbol.Create(CanonName, skType, Result));
  end;
end;

function TSymbolTable.SetTypeFor(ABase: TTypeDesc): TSetTypeDesc;
var
  CanonName: string;
begin
  CanonName := 'set of ' + TypeKeyName(ABase);
  Result := TSetTypeDesc(Self.FindType(CanonName));
  if Result = nil then
  begin
    case ABase.Kind of
      tyEnum:    Result := Self.NewSetType(CanonName, TEnumTypeDesc(ABase));
      tyBoolean: Result := Self.NewOrdinalSetType(CanonName, ABase, 2);
    else
      Result := Self.NewOrdinalSetType(CanonName, ABase, 256);
    end;
    Self.DefineGlobal(TSymbol.Create(CanonName, skType, Result));
  end;
end;

procedure TSymbolTable.CollectLocalTypes(ANames: TStringList;
  ATypes: TObjectList);
var
  I, J: Int;
  Scope: TScope;
  Sym: TSymbol;
begin
  for I := FScopeStack.Count - 1 downto 1 do
  begin
    if (I >= FHideFrom) and (I < FHideTo) then
      Continue;
    Scope := TScope(FScopeStack.Items[I]);
    for J := 0 to Scope.SymbolCount() - 1 do
    begin
      Sym := Scope.SymbolAt(J);
      if (Sym.Kind = skType) and (Sym.TypeDesc <> nil) and
         (ANames.IndexOf(Sym.Name) < 0) then
      begin
        ANames.Add(Sym.Name);
        ATypes.Add(Sym.TypeDesc);
      end;
    end;
  end;
end;

procedure TSymbolTable.CollectStoredNames(ANames, ASlots: TStringList);
var
  I, J: Int;
  Scope: TScope;
  Sym: TSymbol;
  Seen: TStringList;
begin
  Seen := TStringList.Create();
  try
    Seen.CaseSensitive := False;
    for I := FScopeStack.Count - 1 downto 1 do
    begin
      Scope := TScope(FScopeStack.Items[I]);
      for J := 0 to Scope.SymbolCount() - 1 do
      begin
        Sym := Scope.SymbolAt(J);
        if Seen.IndexOf(Sym.Name) >= 0 then
          Continue;
        Seen.Add(Sym.Name);
        if Sym.StorageName <> '' then
        begin
          ANames.Add(Sym.Name);
          ASlots.Add(Sym.StorageName);
        end;
      end;
    end;
  finally
    Seen.Free();
  end;
end;

function TSymbolTable.IsLocalTypeInScope(AType: TTypeDesc): Boolean;
var
  I: Int;
  Sym: TSymbol;
begin
  for I := FScopeStack.Count - 1 downto 1 do
  begin
    Sym := TScope(FScopeStack.Items[I]).LookupLocal(AType.Name);
    if (Sym <> nil) and (Sym.TypeDesc = AType) then
      Exit(True);
  end;
  Result := False;
end;

procedure TSymbolTable.KeyLocalType(ASymbol: TSymbol; const AUnit: string);
var
  I: Int;
  Key: string;
begin
  if ASymbol.TypeDesc.LocalKey <> '' then Exit;
  { the unit is part of the key: a generic instance over the type is a weak
    symbol, which another unit's must not match.  Its dots become '$', as a
    dotted name reads as a qualified one. }
  Key := ASymbol.Name + '$';
  for I := 0 to Length(AUnit) - 1 do
    if StrAt(AUnit, I) = Ord('.') then
      Key := Key + '$'
    else
      Key := Key + Chr(StrAt(AUnit, I));
  if AUnit <> '' then
    Key := Key + '$';
  Inc(FLocalTypeCount);
  ASymbol.TypeDesc.LocalKey := Key + IntToStr(FLocalTypeCount);
  Self.DefineGlobal(TSymbol.Create(ASymbol.TypeDesc.LocalKey, skType,
    ASymbol.TypeDesc));
end;

function TSymbolTable.NewDynArrayType(AElementType: TTypeDesc): TDynArrayTypeDesc;
begin
  Result             := TDynArrayTypeDesc.Create();
  Result.Kind        := tyDynArray;
  Result.Name        := 'array of ' + TypeKeyName(AElementType);
  Result.ElementType := AElementType;
  FAllTypes.Add(Result);
end;

{ The unit other than AUnit that a linked object declares AKey in, or ''. }
function TSymbolTable.LinkedGenericUnit(const AKey, AUnit: string): string;
var
  Idx: Int;
begin
  Idx := FLinkedGenerics.IndexOf(AKey);
  if (Idx >= 0) and not SameText(FLinkedGenericUnits.Strings[Idx], AUnit) then
    Result := FLinkedGenericUnits.Strings[Idx]
  else
    Result := '';
end;

function TSymbolTable.LinkGeneric(const AKey, AUnit: string): string;
var
  Prev: string;
begin
  if StrAt(AKey, 0) = Ord('T') then
    Prev := Self.GenericDeclUnit(StrCopyTail(AKey, 1))
  else
    Prev := Self.GenericRoutineDeclUnit(StrCopyTail(AKey, 1));
  if (Prev <> '') and not SameText(Prev, AUnit) then
    Exit(Prev);
  Result := Self.LinkedGenericUnit(AKey, AUnit);
  if (Result = '') and (FLinkedGenerics.IndexOf(AKey) < 0) then
  begin
    FLinkedGenerics.Add(AKey);
    FLinkedGenericUnits.Add(AUnit);
  end;
end;

procedure TSymbolTable.GenericNamesOf(const AUnit: string; ADest: TStringList);
var
  I: Int;
begin
  for I := 0 to FGenerics.Count - 1 do
    if SameText(FGenericDeclUnits.Strings[I], AUnit) then
      ADest.Add('T' + FGenerics.Strings[I]);
  for I := 0 to FGenericRoutines.Count - 1 do
    if SameText(FGenericRoutineDeclUnits.Strings[I], AUnit) then
      ADest.Add('R' + FGenericRoutines.Strings[I]);
end;

function TSymbolTable.RegisterGeneric(const AName: string; ATempl: TObject;
                                      const ADeclUnit: string): string;
var
  Idx: Int;
begin
  Result := '';
  Idx := FGenerics.IndexOf(AName);
  if (Idx >= 0) and (not SameText(FGenericDeclUnits.Strings[Idx], ADeclUnit)) then
  begin
    { Cross-unit collision: the first registration stays authoritative and
      the caller reports the conflict (compilation aborts). }
    Result := FGenericDeclUnits.Strings[Idx];
    Exit;
  end;
  Result := Self.LinkedGenericUnit('T' + AName, ADeclUnit);
  if Result <> '' then
    Exit;
  FGenerics.AddObject(AName, ATempl);
  FGenericDeclUnits.Add(ADeclUnit);
  if FDefineImplPrivate then
    Self.NotePrivateGeneric(AName);
  FGenericTemplates.Add(ATempl);
end;

function TSymbolTable.FindGeneric(const AName: string): TObject;
var
  Idx: Int;
begin
  Idx := FGenerics.IndexOf(AName);
  if Idx >= 0 then
    Result := TObject(FGenerics.Objects[Idx])
  else
    Result := nil;
end;

function TSymbolTable.GenericDeclUnit(const AName: string): string;
var
  Idx: Int;
begin
  Result := '';
  Idx := FGenerics.IndexOf(AName);
  if (Idx >= 0) and (Idx < FGenericDeclUnits.Count) then
    Result := FGenericDeclUnits.Strings[Idx];
end;

function TSymbolTable.RegisterGenericRoutine(const AName: string; ATempl: TObject;
                                             const ADeclUnit: string): string;
var
  Idx: Int;
begin
  Result := '';
  Idx := FGenericRoutines.IndexOf(AName);
  if (Idx >= 0) and (not SameText(FGenericRoutineDeclUnits.Strings[Idx], ADeclUnit)) then
  begin
    Result := FGenericRoutineDeclUnits.Strings[Idx];
    Exit;
  end;
  Result := Self.LinkedGenericUnit('R' + AName, ADeclUnit);
  if Result <> '' then
    Exit;
  FGenericRoutines.AddObject(AName, ATempl);
  FGenericRoutineDeclUnits.Add(ADeclUnit);
end;

procedure TSymbolTable.ReplaceGenericRoutine(const AName: string;
  ATempl: TObject);
begin
  FGenericRoutines.Objects[FGenericRoutines.IndexOf(AName)] := ATempl;
end;

function GenericCollisionMsg(const AKind, AName, APrevUnit, ANewUnit: string): string;
begin
  Result := Format(
    '%s ''%s'' is declared in both ''%s'' and ''%s'': generic instances ' +
    'share one program-wide symbol per instantiation, so same-named ' +
    'generics from different units would silently alias at link time; ' +
    'rename one of them', [AKind, AName, APrevUnit, ANewUnit]);
end;

function TSymbolTable.FindGenericRoutine(const AName: string): TObject;
var
  Idx: Int;
begin
  Idx := FGenericRoutines.IndexOf(AName);
  if Idx >= 0 then
    Result := FGenericRoutines.Objects[Idx]
  else
    Result := nil;
end;

function TSymbolTable.GenericRoutineDeclUnit(const AName: string): string;
var
  Idx: Int;
begin
  Idx := FGenericRoutines.IndexOf(AName);
  if Idx >= 0 then
    Result := FGenericRoutineDeclUnits.Strings[Idx]
  else
    Result := '';
end;

procedure TSymbolTable.NotePrivateGeneric(const AName: string);
begin
  FPrivateGenerics.Add(AName);
end;

function TSymbolTable.IsPrivateGeneric(const AName: string): Boolean;
begin
  Result := FPrivateGenerics.IndexOf(AName) >= 0;
end;

function TSymbolTable.OwnImportedDecl(ADecl: TObject): TObject;
begin
  FImportedDecls.Add(ADecl);
  Result := ADecl;
end;

procedure TSymbolTable.DefinePointerAliases(const ANames: array of string;
                                            ABase: TTypeDesc);
var
  CanonName: string;
  Sym:       TSymbol;
  PT:        TTypeDesc;
  I:         Int;
begin
  CanonName := '^' + ABase.Name;
  Sym := TScope(FScopeStack.Items[0]).LookupLocal(CanonName);
  if Sym <> nil then
    PT := Sym.TypeDesc
  else
  begin
    PT := NewPointerType(CanonName, ABase);
    Define(TSymbol.Create(CanonName, skType, PT));
  end;
  for I := 0 to High(ANames) do
  begin
    { Owned by System, like FPC's and Delphi's: a unit that declares its own
      PInteger takes the flat slot for itself and its users, while the uses
      chain (System is always in it) still reaches this one. }
    Sym := TSymbol.Create(ANames[I], skType, PT);
    Sym.OwningUnit := 'System';
    Define(Sym);
  end;
end;

procedure TSymbolTable.RegisterBuiltins;
var
  Sym:              TSymbol;
  TObjectDesc:      TRecordTypeDesc;
  FCustomAttrDesc:  TRecordTypeDesc;
  TMethodDesc:      TRecordTypeDesc;
  VarRecDesc:       TRecordTypeDesc;
begin
  { Primitive types }
  FTypeInteger  := NewType(tyInteger,  'Int32');
  FTypeInt64    := NewType(tyInt64,    'Int64');
  FTypeUInt32   := NewType(tyUInt32,   'UInt32');
  FTypeUInt64   := NewType(tyUInt64,   'UInt64');
  FTypeSmallInt := NewType(tySmallInt, 'Int16');
  FTypeWord     := NewType(tyWord,     'UInt16');
  FTypeByte     := NewType(tyByte,     'Byte');
  FTypeInt8 := NewType(tyInt8, 'Int8');
  FTypeBoolean := NewType(tyBoolean, 'Boolean');
  FTypeString  := NewType(tyString,  'string');
  FTypeVoid    := NewType(tyVoid,    'void');
  FTypeNil     := NewType(tyNil,     'nil');
  FTypePointer := NewPointerType('Pointer', nil);  { untyped pointer }
  FTypePChar   := NewType(tyPChar, 'PChar');
  FTypeDouble  := NewType(tyDouble, 'Float64');
  FTypeSingle  := NewType(tySingle, 'Float32');

  { Register type names as skType symbols in global scope.  The classic
    names (Integer, Cardinal, SmallInt, Word, QWord, PtrUInt, Single, Double)
    are not builtins: ClassicPascalTypes provides them for ported code
    (docs/type-standardisation-design.adoc, D8 and D11). }
  Define(TSymbol.Create('Int64',   skType, FTypeInt64));
  Define(TSymbol.Create('UInt32',  skType, FTypeUInt32));
  Define(TSymbol.Create('UInt64',  skType, FTypeUInt64));
  Define(TSymbol.Create('Int16',    skType, FTypeSmallInt));
  Define(TSymbol.Create('UInt16',   skType, FTypeWord));
  Define(TSymbol.Create('Byte',    skType, FTypeByte));
  Define(TSymbol.Create('Int8',    skType, FTypeInt8));
  Define(TSymbol.Create('Boolean', skType, FTypeBoolean));
  Define(TSymbol.Create('string',  skType, FTypeString));
  Define(TSymbol.Create('Pointer', skType, FTypePointer));
  Define(TSymbol.Create('PChar',   skType, FTypePChar));
  Define(TSymbol.Create('TClass',  skType, FTypePointer));  { class metareference; placeholder until tyMetaClass lands }

  { The pointer-sized and float names (docs/type-standardisation-design.adoc).
    Int / UInt are pointer-sized (64-bit on every current target) and name
    the same descriptor as Int64 / UInt64; Float is always Float64, never
    platform-sized; UInt8 is Byte. }
  Define(TSymbol.Create('Int',     skType, FTypeInt64));
  Define(TSymbol.Create('UInt',    skType, FTypeUInt64));
  Define(TSymbol.Create('Int32',   skType, FTypeInteger));
  Define(TSymbol.Create('UInt8',   skType, FTypeByte));
  Define(TSymbol.Create('Float',   skType, FTypeDouble));
  Define(TSymbol.Create('Float32', skType, FTypeSingle));
  Define(TSymbol.Create('Float64', skType, FTypeDouble));

  { System's pointer aliases: P + each builtin type name.  Each is the same
    type as its ^Base form, so PInt32 and ^Int32 interchange freely, and the
    aliases of one type (PInt64, PInt) share one descriptor.  A unit or
    program may still declare its own same-named alias (see
    DefinePointerAliases).  The classic ones (PInteger, PCardinal, ...) are
    ClassicPascalTypes', with their base names. }
  DefinePointerAliases(['PInt32'], FTypeInteger);
  DefinePointerAliases(['PUInt32'], FTypeUInt32);
  DefinePointerAliases(['PInt64', 'PInt'], FTypeInt64);
  DefinePointerAliases(['PUInt64', 'PUInt'], FTypeUInt64);
  DefinePointerAliases(['PInt16'], FTypeSmallInt);
  DefinePointerAliases(['PUInt16'], FTypeWord);
  DefinePointerAliases(['PUInt8', 'PByte'], FTypeByte);
  DefinePointerAliases(['PInt8'], FTypeInt8);
  DefinePointerAliases(['PBoolean'], FTypeBoolean);
  DefinePointerAliases(['PFloat64', 'PFloat'], FTypeDouble);
  DefinePointerAliases(['PFloat32'], FTypeSingle);
  DefinePointerAliases(['PPointer'], FTypePointer);
  DefinePointerAliases(['PPChar'], FTypePChar);

  { TObject — root of the class hierarchy; no fields, no parent }
  TObjectDesc := NewClassType('TObject');
  TObjectDesc.AddVTableSlot('Destroy',  '$TObject_Destroy');
  TObjectDesc.AddVTableSlot('ToString', '$TObject_ToString');
  { called once on a new instance after its outermost constructor returns
    (the backends' EmitAfterConstruction); slot 2, after the two above, so
    their offsets are unchanged }
  TObjectDesc.AddVTableSlot('AfterConstruction', '$TObject_AfterConstruction');
  Define(TSymbol.Create('TObject', skType, TObjectDesc));

  { TCustomAttribute — base class for user-defined custom attributes.
    Inherits from TObject; no additional fields or methods. }
  FCustomAttrDesc := NewClassType('TCustomAttribute');
  FCustomAttrDesc.CopyVTableFrom(TObjectDesc);
  FCustomAttrDesc.Parent := TObjectDesc;
  Define(TSymbol.Create('TCustomAttribute', skType, FCustomAttrDesc));

  { TMethod — record carrying a (Code, Data) pair, byte-for-byte
    identical to a 'procedure of object' value's representation.  The
    cast 'TMyMethod(m)' (m: TMethod, TMyMethod a method-pointer type)
    is a no-op at the machine level: both share the 16-byte (Code at +0,
    Data at +8) layout. }
  TMethodDesc := NewRecordType('TMethod');
  TMethodDesc.AddField('Code', FTypePointer);
  TMethodDesc.AddField('Data', FTypePointer);
  Define(TSymbol.Create('TMethod', skType, TMethodDesc));

  { TVarRec — one element of an 'array of const' argument list.  A 16-byte
    tagged value: VType (a vt* discriminant) at +0, and a single pointer-sized
    VValue slot at +8 holding the boxed value (or a pointer to it).  The
    compiler builds these at the call site from a bracket literal; the callee
    reads each element by switching on VType and reinterpret-casting VValue:
      vtInteger / vtBoolean / vtEnum  → Integer(v.VValue)
      vtInt64                         → Int64(v.VValue)
      vtPointer / vtObject            → Pointer/TObject(v.VValue)
      vtAnsiString                    → string(v.VValue)
      vtExtended                      → PDouble(v.VValue)^   (heap-boxed double)
    Layout matches FPC's TVarRec (VType at +0, value slot at +8). }
  VarRecDesc := NewRecordType('TVarRec');
  VarRecDesc.AddField('VType',  FTypeByte);
  VarRecDesc.AddField('VValue', FTypePointer);
  Define(TSymbol.Create('TVarRec', skType, VarRecDesc));

  { vt* discriminant constants for TVarRec.VType.  Values follow FPC where a
    direct equivalent exists, so ported case statements line up. }
  Sym := TSymbol.Create('vtInteger', skConstant, FTypeInteger);
  Sym.ConstValue := 0;  Define(Sym);
  Sym := TSymbol.Create('vtBoolean', skConstant, FTypeInteger);
  Sym.ConstValue := 1;  Define(Sym);
  Sym := TSymbol.Create('vtExtended', skConstant, FTypeInteger);  { Double (heap-boxed) }
  Sym.ConstValue := 3;  Define(Sym);
  Sym := TSymbol.Create('vtPointer', skConstant, FTypeInteger);
  Sym.ConstValue := 5;  Define(Sym);
  Sym := TSymbol.Create('vtObject', skConstant, FTypeInteger);
  Sym.ConstValue := 7;  Define(Sym);
  Sym := TSymbol.Create('vtInt64', skConstant, FTypeInteger);
  Sym.ConstValue := 16;  Define(Sym);
  Sym := TSymbol.Create('vtAnsiString', skConstant, FTypeInteger);  { the UTF-8 string }
  Sym.ConstValue := 20;  Define(Sym);
  Sym := TSymbol.Create('vtEnum', skConstant, FTypeInteger);  { Blaise enum ordinal }
  Sym.ConstValue := 24;  Define(Sym);

  { IInterface — root of the interface hierarchy; no methods }
  Define(TSymbol.Create('IInterface', skType, NewInterfaceType('IInterface')));

  { Boolean constants }
  Sym := TSymbol.Create('True',  skConstant, FTypeBoolean);
  Sym.ConstValue := 1;
  Define(Sym);
  Sym := TSymbol.Create('False', skConstant, FTypeBoolean);
  Sym.ConstValue := 0;
  Define(Sym);

  { MaxInt is High(Int) (type standardisation 4.7): typed Int and valued
    after it, the Int64 maximum on every current target.  As a Copy or
    Delete count it means "to the end" at any string length. }
  Sym := TSymbol.Create('MaxInt', skConstant, FTypeInt64);
  Sym.ConstValue := High(Int64);
  Define(Sym);

  { Platform constants — values derived from the compilation target (GTarget).
    They belong to the implicit System unit, which has no source file: its
    symbols are defined here. }
  Sym := TSymbol.Create('LineEnding', skConstant, FTypeString);
  Sym.ConstString := TargetLineEnding(GTarget);
  Define(Sym);
  Sym := TSymbol.Create('DirectorySeparator', skConstant, FTypeString);
  Sym.ConstString := TargetDirectorySeparator(GTarget);
  Define(Sym);
  Sym := TSymbol.Create('PathSeparator', skConstant, FTypeString);
  Sym.ConstString := TargetPathSeparator(GTarget);
  Define(Sym);
  { The target the program is built for ("--target"), as the canonical
    lower-case tokens of TargetName: linux / freebsd / windows / macos and
    x86_64 / i386 / arm64.  Folded at compile time, so a cross-compiled
    program reports its target and no conditional compilation is needed. }
  Sym := TSymbol.Create('TargetOS', skConstant, FTypeString);
  Sym.ConstString := TargetOSName(GTarget);
  Define(Sym);
  Sym := TSymbol.Create('TargetCPU', skConstant, FTypeString);
  Sym.ConstString := TargetCPUName(GTarget);
  Define(Sym);

  { Built-in I/O procedures }
  Sym := TSymbol.Create('Write',   skProcedure, nil);
  Define(Sym);
  Sym := TSymbol.Create('WriteLn', skProcedure, nil);
  Define(Sym);
  Sym := TSymbol.Create('StdErr', skConstant, FTypeInteger);
  Sym.ConstValue := 2;
  Define(Sym);

  { Built-in set procedures }
  Sym := TSymbol.Create('Include', skProcedure, nil);
  Define(Sym);
  Sym := TSymbol.Create('Exclude', skProcedure, nil);
  Define(Sym);

  { Built-in memory management }
  Sym := TSymbol.Create('GetMem',     skFunction,  FTypePointer);
  Define(Sym);
  Sym := TSymbol.Create('ReallocMem', skFunction,  FTypePointer);
  Define(Sym);
  Sym := TSymbol.Create('FreeMem',    skProcedure, nil);
  Define(Sym);
  Sym := TSymbol.Create('New',        skProcedure, nil);
  Define(Sym);
  Sym := TSymbol.Create('Dispose',    skProcedure, nil);
  Define(Sym);

  { Built-in string operations }
  Sym := TSymbol.Create('Format',    skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('Length',    skFunction, FTypeInt64);
  Define(Sym);
  Sym := TSymbol.Create('Pos',       skFunction, FTypeInt64);
  Define(Sym);
  Sym := TSymbol.Create('PosEx',     skFunction, FTypeInt64);
  Define(Sym);
  Sym := TSymbol.Create('Copy',      skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('UpperCase', skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('LowerCase', skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('Trim',      skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('SameText',  skFunction, FTypeBoolean);
  Define(Sym);
  Sym := TSymbol.Create('IntToStr',  skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('Int64ToStr',  skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('UInt64ToStr', skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('DoubleToStr', skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('SingleToStr', skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('StrToDouble', skFunction, FTypeDouble);
  Define(Sym);
  Sym := TSymbol.Create('StrToInt',  skFunction, FTypeInteger);
  Define(Sym);
  Sym := TSymbol.Create('StrToInt64', skFunction, FTypeInt64);
  Define(Sym);
  Sym := TSymbol.Create('CompareStr',  skFunction, FTypeInteger);
  Define(Sym);
  Sym := TSymbol.Create('CompareText', skFunction, FTypeInteger);
  Define(Sym);
  Sym := TSymbol.Create('OrdAt',       skFunction, FTypeInteger);
  Define(Sym);
  Sym := TSymbol.Create('Ord',         skFunction, FTypeInt64);
  Define(Sym);
  Sym := TSymbol.Create('Chr',         skFunction, FTypeString);
  Define(Sym);
  Sym := TSymbol.Create('UpCase',      skFunction, FTypeString);
  Define(Sym);
  { Abs — absolute value; return type matches argument type (resolved in semantic) }
  Sym := TSymbol.Create('Abs', skFunction, FTypeInteger); Define(Sym);
  { MethodAddress(Obj, Name) — published-method lookup via typeinfo chain }
  Sym := TSymbol.Create('MethodAddress', skFunction, FTypePointer); Define(Sym);
  { ClassCreate(Cls, ...args) — runtime construction from a metaclass value.
    Calls _ClassCreate to allocate + install vtable, then invokes the
    constructor on Cls.BaseClass with the supplied args.  Result type is
    the BaseClass; resolved by AnalyseFuncCallExpr in uSemantic. }
  Sym := TSymbol.Create('ClassCreate', skFunction, FTypePointer); Define(Sym);
  { Inc/Dec — in-place increment/decrement (var param, 1 or 2 args) }
  Sym := TSymbol.Create('Inc', skProcedure, nil); Define(Sym);
  Sym := TSymbol.Create('Dec', skProcedure, nil); Define(Sym);
  { Delete(var S: string; Idx, Count: Integer) — string mutator }
  Sym := TSymbol.Create('Delete', skProcedure, nil); Define(Sym);
  { SetLength(var S: string; N: Integer) — string truncate/grow }
  Sym := TSymbol.Create('SetLength', skProcedure, nil); Define(Sym);
  { Assigned(P): Boolean — True if P <> nil; accepts pointer/class/proc types }
  Sym := TSymbol.Create('Assigned', skFunction, FTypeBoolean); Define(Sym);
  { Memory utilities }
  Sym := TSymbol.Create('ZeroMem', skProcedure, nil); Define(Sym);
  { Move(Source, Dest, Count) — overlap-safe byte copy between two variables }
  Sym := TSymbol.Create('Move', skProcedure, nil); Define(Sym);
  { FillByte(Dest, Count, Value) — set Count bytes of a variable to Value }
  Sym := TSymbol.Create('FillByte', skProcedure, nil); Define(Sym);
  { CLI arguments }
  Sym := TSymbol.Create('ParamCount', skFunction,  FTypeInteger); Define(Sym);
  Sym := TSymbol.Create('ParamStr',   skFunction,  FTypeString);  Define(Sym);
  { File I/O }
  Sym := TSymbol.Create('ReadFile',   skFunction,  FTypeString);  Define(Sym);
  Sym := TSymbol.Create('WriteFile',  skProcedure, nil);          Define(Sym);
  Sym := TSymbol.Create('AppendFile', skProcedure, nil);          Define(Sym);
  Sym := TSymbol.Create('FileExists',             skFunction,  FTypeBoolean); Define(Sym);
  Sym := TSymbol.Create('FileAge',               skFunction,  FTypeInt64);   Define(Sym);
  Sym := TSymbol.Create('DeleteFile',             skProcedure, nil);          Define(Sym);
  Sym := TSymbol.Create('CurrentExceptionMessage', skFunction,  FTypeString);  Define(Sym);
  { Environment and process }
  Sym := TSymbol.Create('GetEnvVar',  skFunction,  FTypeString);  Define(Sym);
  Sym := TSymbol.Create('GetEnvironmentVariable', skFunction, FTypeString); Define(Sym);
  Sym := TSymbol.Create('Exec',       skFunction,  FTypeInteger); Define(Sym);
  Sym := TSymbol.Create('Halt',       skProcedure, nil);          Define(Sym);
  { OS utility functions }
  Sym := TSymbol.Create('GetProcessID',      skFunction,  FTypeInteger); Define(Sym);
  Sym := TSymbol.Create('GetTempDir',        skFunction,  FTypeString);  Define(Sym);
  Sym := TSymbol.Create('DirectoryExists',   skFunction,  FTypeBoolean); Define(Sym);
  Sym := TSymbol.Create('ForceDirectories',  skFunction,  FTypeBoolean); Define(Sym);
  Sym := TSymbol.Create('GetCurrentDir',     skFunction,  FTypeString);  Define(Sym);
  Sym := TSymbol.Create('ListDir',           skFunction,  FTypeString);  Define(Sym);
  Sym := TSymbol.Create('GetTempFileName',   skFunction,  FTypeString);  Define(Sym);
  Sym := TSymbol.Create('Sleep',             skProcedure, nil);          Define(Sym);
  { File path manipulation }
  Sym := TSymbol.Create('ChangeFileExt',                skFunction, FTypeString); Define(Sym);
  Sym := TSymbol.Create('ExtractFileName',              skFunction, FTypeString); Define(Sym);
  Sym := TSymbol.Create('ExtractFilePath',              skFunction, FTypeString); Define(Sym);
  Sym := TSymbol.Create('ExtractFileExt',               skFunction, FTypeString); Define(Sym);
  Sym := TSymbol.Create('IncludeTrailingPathDelimiter', skFunction, FTypeString); Define(Sym);
  Sym := TSymbol.Create('ExtractFileDir',               skFunction, FTypeString); Define(Sym);
  Sym := TSymbol.Create('ExcludeTrailingPathDelimiter', skFunction, FTypeString); Define(Sym);
  Sym := TSymbol.Create('RemoveDir',                    skProcedure, nil);        Define(Sym);
  Sym := TSymbol.Create('RenameFile',                   skFunction, FTypeBoolean); Define(Sym);
  Sym := TSymbol.Create('SetCurrentDir',                skFunction, FTypeBoolean); Define(Sym);
  { Process management (used by Process.pas RTL) }
  Sym := TSymbol.Create('ProcessCreate',     skFunction,  FTypePointer); Define(Sym);
  Sym := TSymbol.Create('ProcessSetExe',     skProcedure, nil);          Define(Sym);
  Sym := TSymbol.Create('ProcessAddArg',     skProcedure, nil);          Define(Sym);
  Sym := TSymbol.Create('ProcessExecute',    skProcedure, nil);          Define(Sym);
  Sym := TSymbol.Create('ProcessRunning',    skFunction,  FTypeBoolean); Define(Sym);
  Sym := TSymbol.Create('ProcessReadOutput', skFunction,  FTypeString);  Define(Sym);
  Sym := TSymbol.Create('ProcessWaitOnExit', skProcedure, nil);          Define(Sym);
  Sym := TSymbol.Create('ProcessExitCode',   skFunction,  FTypeInteger); Define(Sym);
  Sym := TSymbol.Create('ProcessFree',       skProcedure, nil);          Define(Sym);
  { Math builtins: Sqrt/Ceil/Floor/Round/Trunc.  Return types marked here
    are overridden in uSemantic.AnalyseFuncCallExpr (Ceil/Floor/Round/Trunc
    return Int64, Sqrt the argument's float type).  Ln, Exp, Power, Sin and
    the other transcendental functions live in the Math unit, so they are
    not reserved here: see docs/language-rationale.adoc, "Builtins and the
    Math Unit". }
  Sym := TSymbol.Create('Sqrt',       skFunction, FTypeDouble);  Define(Sym);
  Sym := TSymbol.Create('Ceil',       skFunction, FTypeInt64);   Define(Sym);
  Sym := TSymbol.Create('Floor',      skFunction, FTypeInt64);   Define(Sym);
  Sym := TSymbol.Create('Round',      skFunction, FTypeInt64);   Define(Sym);
  Sym := TSymbol.Create('Trunc',      skFunction, FTypeInt64);   Define(Sym);
end;

{ Whether a symbol defined now is private to the unit being analysed: a name
  that unit's implementation section declares.  Never a generic instance
  (TBox<Int>, TBox<Int>.TNode), though one may be first written there: an
  instance is shared by its spelling with every unit that writes it, owned by
  whichever unit created it first (see IsPlainIdentName).  Marked private, a
  later unit could not see it, built it again and could not register the copy
  under the taken name, so the copy's own methods that name the instance
  instantiated it again until the compiler's stack overflowed.

  The same holds for every other spelling the compiler synthesises and
  interns by name: 'array of T', 'array[0..3] of T', '^T', 'set of T',
  'class of T', a procedural signature.  None is a declaration -- no unit
  owns it -- so only a name a declaration can carry (an identifier, or a
  dotted nested-type path) is private.  A private 'array of Int64' from an
  impl-section field made every later unit's use of that spelling a fresh,
  unregistered descriptor, so a global and a local of it did not match. }
function IsDeclaredSymbolName(const AName: string): Boolean;
var
  I, B: Int;
begin
  Result := AName <> '';
  for I := 0 to Length(AName) - 1 do
  begin
    B := StrAt(AName, I);
    if not (((B >= Ord('A')) and (B <= Ord('Z'))) or
            ((B >= Ord('a')) and (B <= Ord('z'))) or
            ((B >= Ord('0')) and (B <= Ord('9'))) or
            (B = Ord('_')) or (B = Ord('.'))) then
      Exit(False);
  end;
end;

function MarksImplPrivate(AImplPrivate: Boolean; ASymbol: TSymbol): Boolean;
begin
  Result := AImplPrivate and IsDeclaredSymbolName(ASymbol.Name);
end;

function TSymbolTable.DefineGlobal(ASymbol: TSymbol): Boolean;
var
  DOU: string;
begin
  DOU := Self.GetDefineOwningUnit();
  if (ASymbol.OwningUnit = '') and (DOU <> '') then
    ASymbol.OwningUnit := DOU;
  if MarksImplPrivate(FDefineImplPrivate, ASymbol) then
    ASymbol.IsImplPrivate := True;
  Result := TScope(FScopeStack.Items[0]).Define(ASymbol);
end;

threadvar
  { the TSymbolTableView the calling thread entered, or nil }
  GSymTableView: Pointer;

function TSymbolTable.ThreadView: TSymbolTableView;
begin
  Result := nil;
  if (GSymTableView <> nil) and
     (TSymbolTableView(GSymTableView).FTable = Pointer(Self)) then
    Result := TSymbolTableView(GSymTableView);
end;

function TSymbolTable.EnterThreadView: TSymbolTableView;
begin
  Result := TSymbolTableView.Create();
  Result.FTable := Pointer(Self);
  Result.FDefineOwningUnit := FDefineOwningUnit;
  Result.FBypassUsesChain := FBypassUsesChain;
  GSymTableView := Pointer(Result);
end;

procedure TSymbolTable.LeaveThreadView;
begin
  if Self.ThreadView() <> nil then
    GSymTableView := nil;
end;

function TSymbolTable.GetDefineOwningUnit: string;
var
  V: TSymbolTableView;
begin
  V := Self.ThreadView();
  if V <> nil then
    Result := V.FDefineOwningUnit
  else
    Result := FDefineOwningUnit;
end;

procedure TSymbolTable.SetDefineOwningUnit(const AValue: string);
var
  V: TSymbolTableView;
begin
  V := Self.ThreadView();
  if V <> nil then
    V.FDefineOwningUnit := AValue
  else
    FDefineOwningUnit := AValue;
end;

function TSymbolTable.GetBypassUsesChain: Boolean;
var
  V: TSymbolTableView;
begin
  V := Self.ThreadView();
  if V <> nil then
    Result := V.FBypassUsesChain
  else
    Result := FBypassUsesChain;
end;

procedure TSymbolTable.SetBypassUsesChain(AValue: Boolean);
var
  V: TSymbolTableView;
begin
  V := Self.ThreadView();
  if V <> nil then
    V.FBypassUsesChain := AValue
  else
    FBypassUsesChain := AValue;
end;

function TSymbolTable.GlobalScope: TScope;
begin
  Result := TScope(FScopeStack.Items[0]);
end;

function TSymbolTable.GetCurrentScope: TScope;
begin
  if (FDefineAtGlobalDepth > 0) and (FScopeStack.Count = FDefineAtGlobalDepth) then
    Result := TScope(FScopeStack.Items[0])
  else
    Result := TScope(FScopeStack.Items[FScopeStack.Count - 1]);
end;

function TPropertyInfo.ReadsWithoutSelf(): Boolean;
begin
  Result := IsStatic or ReadIsStaticVar;
end;

function TPropertyInfo.WritesWithoutSelf(): Boolean;
begin
  Result := IsStatic or WriteIsStaticVar;
end;

function TSymbolTable.ScopeIndexOf(ASym: TSymbol): Int;
begin
  for Result := FScopeStack.Count - 1 downto 0 do
    if TScope(FScopeStack.Items[Result]).LookupLocal(ASym.Name) = ASym then
      Exit;
  Result := -1;
end;

function TSymbolTable.GetScopeDepth: Int;
begin
  Result := FScopeStack.Count;
end;

function TSymbolTable.PushScope: TScope;
begin
  Result := TScope.Create(CurrentScope);
  FScopeStack.Add(Result);
end;

procedure TSymbolTable.PopScope;
begin
  if FScopeStack.Count > 1 then
    FScopeStack.Delete(FScopeStack.Count - 1);
end;

{ True when type symbol ASymbol is an alias: its name is not the name of the
  descriptor it points at (TEnvironment = TDictionary<string, string>).  The
  descriptor belongs to the aliased type, and to the unit that declared or
  instantiated it, never to the alias's unit.  Stamping the alias's unit
  onto a shared generic instance hid that instance's methods from every
  other unit: method resolution keeps only the candidates of the type's
  owning unit ("has no method 'TryGetValue'"). }
function IsAliasSymbol(ASymbol: TSymbol): Boolean;
begin
  Result := (ASymbol.TypeDesc.Name <> '') and
    not SameText(ASymbol.TypeDesc.Name, ASymbol.Name);
end;

function TSymbolTable.Define(ASymbol: TSymbol): Boolean;
var
  DOU: string;
  AtGlobal: Boolean;
begin
  { Only auto-tag global-scope symbols.  Locals (parameters, var
    blocks inside method bodies, etc.) live in pushed scopes and
    must remain OwningUnit='' — uses-chain visibility doesn't apply
    to them. }
  DOU := Self.GetDefineOwningUnit();
  AtGlobal := CurrentScope = TScope(FScopeStack.Items[0]);
  if (ASymbol.OwningUnit = '') and (DOU <> '') and AtGlobal then
    ASymbol.OwningUnit := DOU;
  if MarksImplPrivate(FDefineImplPrivate, ASymbol) and AtGlobal then
    ASymbol.IsImplPrivate := True;
  { Propagate the owning unit onto the type descriptor so codegen can mangle a
    type's storage symbols by the declaring unit even after a same-named type
    from another used unit wins the flat slot (cross-unit type last-wins). }
  if (ASymbol.Kind = skType) and (ASymbol.TypeDesc <> nil)
     and (ASymbol.TypeDesc.OwningUnit = '') and (ASymbol.OwningUnit <> '')
     and not IsAliasSymbol(ASymbol) then
    ASymbol.TypeDesc.OwningUnit := ASymbol.OwningUnit;
  Result := CurrentScope.Define(ASymbol);
end;

function TSymbolTable.DefineMember(AOwner: TRecordTypeDesc;
  const AName: string; ASym: TSymbol): Boolean;
var
  Prev: TSymbol;
begin
  if ASym.OwningUnit = '' then
    ASym.OwningUnit := Self.GetDefineOwningUnit();
  Prev := CurrentScope.LookupLocal(ASym.Name);
  if (Prev <> nil) and (Prev.OwningUnit <> '') and
     not SameText(Prev.OwningUnit, ASym.OwningUnit) then
  begin
    CurrentScope.ExtractLocal(ASym.Name);
    FDisplacedMembers.Add(Prev);
  end;
  Result := Self.Define(ASym);
  if not Result then
    Exit;
  AOwner.AddMember(AName, ASym);
  if ASym.Kind = skType then
  begin
    AOwner.HasNestedTypes := True;
    FHasNestedTypes := True;
  end;
end;

function ShadowsBuiltin(ASym: TSymbol): Boolean;
begin
  Result := (ASym <> nil) and ASym.IsBuiltin and (ASym.Kind = skConstant)
    and ((ASym.TypeDesc = nil) or (ASym.TypeDesc.Kind <> tyBoolean));
end;

function TSymbolTable.ExtractLocal(const AName: string): TSymbol;
begin
  Result := CurrentScope.ExtractLocal(AName);
  { Every displacement of a System name passes through here (the source
    path's last-wins and the cached-import Register* routines alike), so this
    is where the System symbol is kept for the units that do not see the
    declaration that displaced it. }
  if (Result <> nil) and Result.IsBuiltin
     and (FShadowedBuiltins.IndexOf(Result.Name) < 0) then
  begin
    FShadowedBuiltinsKeep.Add(Result);
    FShadowedBuiltins.AddObject(Result.Name, Result);
  end;
end;

function TSymbolTable.DisplaceBuiltin(const AName: string): Boolean;
begin
  Result := ShadowsBuiltin(CurrentScope.LookupLocal(AName));
  if Result then
    Self.ExtractLocal(AName);
end;

function TSymbolTable.ShadowedBuiltin(const AName: string): TSymbol;
var
  Idx: Int;
begin
  Idx := FShadowedBuiltins.IndexOf(AName);
  if Idx >= 0 then
    Result := TSymbol(FShadowedBuiltins.Objects[Idx])
  else
    Result := nil;
end;

function TSymbolTable.IsSystemRoutine(const AName: string): Boolean;
begin
  Result := FBuiltinRoutines.IndexOf(AName) >= 0;
end;

function IsPlainIdentName(const AName: string): Boolean; forward;

{ Lookup, reporting a generic instance's type to the analyser as used by the
  code being analysed (never during codegen, which walks the instance lists). }
function TSymbolTable.Lookup(const AName: string): TSymbol;
begin
  Result := Self.LookupCore(AName);
  if (Result <> nil) and (Result.Kind = skType) and (Result.TypeDesc <> nil)
     and (Result.TypeDesc.GenericInst <> nil)
     and (FUsesChainProvider <> nil) and not FInCodegen then
    FUsesChainProvider.NoteInstanceUse(Result.TypeDesc.GenericInst);
end;

function TSymbolTable.LookupCore(const AName: string): TSymbol;
var
  I: Int;
  Top: Int;
  Sym: TSymbol;
  DOU: string;
  Bypass: Boolean;
  ViewOn: Boolean;
  Members: Boolean;
begin
  { Resolution layers, highest to lowest priority:

      1. Pushed scopes (locals, params, nested-routine outer locals)
      2. Class context — class members, walked via the parent chain.
         Nested types are found here; the other members at caller sites
         (FCurrentClass.FindField fallback) because TFieldInfo isn't a
         TSymbol; promotion into this function lands with the step-9
         refactor.
      3. Current compilation unit's own symbols
      4. Uses chain, right-to-left (last in `uses` wins)
      5. System — implicitly prepended to the chain at index 0, so
         it falls out of layer 4 naturally
      6. True global — language builtins from RegisterBuiltins, and
         (today) any flat-merged unit symbols not caught by layer 3
         or 4.  The flat residue goes away in step 9. }

  Bypass := Self.GetBypassUsesChain();
  Members := FHasNestedTypes and not Bypass and not FInCodegen and
    (FUsesChainProvider <> nil) and (Self.ThreadView() = nil) and
    IsPlainTypeIdent(AName);
  { The nested types of a body stand inside every scope around it. }
  if Members then
  begin
    Result := FUsesChainProvider.FindBodyType(AName);
    if Result <> nil then
      Exit;
  end;
  DOU := Self.GetDefineOwningUnit();
  ViewOn := (FGenericViewFloor > 0) and (FUsesChainProvider <> nil)
            and not FInCodegen and (Self.ThreadView() = nil);
  Top := FScopeStack.Count - 1;

  { Generic view (see SetGenericView): the body's own scopes, its declaring
    unit, then that unit's uses chain -- before anything of the instantiating
    context. }
  if ViewOn and not Bypass then
  begin
    for I := FScopeStack.Count - 1 downto FGenericViewFloor do
    begin
      if (I >= FHideFrom) and (I < FHideTo) then
        Continue;
      Result := TScope(FScopeStack.Items[I]).LookupLocal(AName);
      if Result <> nil then
      begin
        if Result.Kind = skModule then
          Result := nil;
        Exit;
      end;
    end;
    { The instance's type arguments, as resolved where the instantiation was
      written.  Instantiation substitutes them into the template by name, so
      they must keep that meaning here, ahead of the declaring unit's names. }
    if FGenericViewPins <> nil then
    begin
      I := FGenericViewPins.IndexOf(AName);
      if I >= 0 then
      begin
        Result := TSymbol(FGenericViewPins.Objects[I]);
        Exit;
      end;
    end;
    if Members then
    begin
      Result := FUsesChainProvider.FindMethodOwnerType(AName);
      if Result <> nil then
        Exit;
    end;
    Top := FGenericViewFloor - 1;
    Sym := TScope(FScopeStack.Items[0]).LookupLocal(AName);
    if (Sym <> nil) and (Sym.Kind <> skModule)
       and SameText(Sym.OwningUnit, FGenericViewUnit) then
      Result := Sym
    else
    begin
      { its own, whose name the instantiating module took }
      Result := FUsesChainProvider.FindUnitSymbol(FGenericViewUnit, AName);
      if Result = nil then
        Result := FUsesChainProvider.LookupViaUsesChain(AName);
      if (Result = nil) and (Sym <> nil) and (Sym.Kind <> skModule)
         and (Sym.OwningUnit <> '') and not Sym.IsImplPrivate
         and FUsesChainProvider.IsUnitInViewChain(Sym.OwningUnit) then
        Result := Sym;
    end;
    if Result <> nil then
    begin
      { The body's code lands in the instantiating unit's object, so that unit
        now depends on the unit that owns the symbol. }
      if (Result.OwningUnit <> '') and (DOU <> '')
         and not SameText(Result.OwningUnit, DOU)
         and IsPlainIdentName(AName) then
        FLeakedDeps.Add(DOU + #1 + Result.OwningUnit);
      Exit;
    end;
  end;

  { Layer 1. }
  for I := Top downto 1 do
  begin
    if (I >= FHideFrom) and (I < FHideTo) then
      Continue;
    Result := TScope(FScopeStack.Items[I]).LookupLocal(AName);
    if Result <> nil then
    begin
      { A module-name marker reserves the identifier but is not a
        value — the name resolves to nothing, and it shadows any
        same-named symbol in lower layers (issue #84). }
      if Result.Kind = skModule then
        Result := nil;
      Exit;
    end;
  end;

  { Layer 2. }
  if Members then
  begin
    Result := FUsesChainProvider.FindMethodOwnerType(AName);
    if Result <> nil then
      Exit;
  end;

  { Layer 3 — probe the global scope but only return a hit when the
    symbol is owned by the unit currently being analysed.  This makes
    `MyUnit.X` declared in the interface section beat an X from a
    used unit, the same way it would have if we'd stored current-unit
    symbols in a dedicated pool.  Builtins (OwningUnit = '') and
    symbols owned by other units fall through to later layers. }
  Sym := TScope(FScopeStack.Items[0]).LookupLocal(AName);
  { Module-name marker at global scope: same rule as layer 1 — the
    name is reserved, resolves to nothing, and blocks lower layers. }
  if (Sym <> nil) and (Sym.Kind = skModule) then
  begin
    Result := nil;
    Exit;
  end;
  if (Sym <> nil) and (DOU <> '')
     and SameText(Sym.OwningUnit, DOU) then
  begin
    Result := Sym;
    Exit;
  end;

  { Layer 4 + 5 — the chain walker prepends System so we don't probe
    it separately.  Bypassed when the chain walker itself is calling
    us back to retrieve a canonical TSymbol. }
  if (FUsesChainProvider <> nil) and not Bypass then
  begin
    if ViewOn then
      Result := FUsesChainProvider.LookupViaOuterChains(AName)
    else
      Result := FUsesChainProvider.LookupViaUsesChain(AName);
    if Result <> nil then Exit;
  end;

  { Layer 6 — whatever the global walk produced earlier (builtins, or
    flat-merged residue not yet caught above).

    Suppress one specific leak: an IMPLEMENTATION-section symbol of unit A is
    private to A and must never resolve while a DIFFERENT unit B is being
    analysed.  Without this, a class declared in A's implementation section
    leaks into an unrelated B through the flat global scope (the root blocker
    for "classes in unit implementation section").  Interface symbols are left
    untouched here so existing transitive-visibility behaviour is unchanged.

    The check only runs while a unit is being analysed (FDefineOwningUnit <>
    ''), or a generic's body for whatever module instantiates it, and the
    chain walker is not mid-callback; outside analysis (some codegen-side
    lookups clear FDefineOwningUnit) the residue is
    returned unchanged so unit-prefix mangling still resolves owned symbols.

    It is also disabled during code emission (FInCodegen): the leak it guards is
    purely an analysis-time concern, whereas a backend legitimately resolves a
    unit's own implementation-section classes to emit their typeinfo/vtable/
    _FieldCleanup.  FDefineOwningUnit can have drifted to a dependency unit
    mid-emit, which would otherwise make this suppression wrongly fire and drop
    the class's typeinfo, leaving a dangling symbol the linker binds to garbage. }
  if (Sym <> nil) and Sym.IsImplPrivate and ((DOU <> '') or ViewOn)
     and not Bypass and not FInCodegen
     and not SameText(Sym.OwningUnit, DOU)
     and not (ViewOn and SameText(Sym.OwningUnit, FGenericViewUnit)) then
  begin
    { the System name it displaced, if any, is what this unit sees }
    Result := Self.ShadowedBuiltin(AName);
    Exit;
  end;
  { Another unit's symbol that the uses chain did not supply.  When its unit
    is not visible from here at all -- not this unit, not in its uses (GH
    #248) -- the name does not resolve, exactly as in FPC and Delphi: a unit
    used only BY a used unit contributes no names.  Remember it so the error
    can name the unit to add.

    Not inside a generic view: there the fallback is how a body reaches its
    type arguments, which may name any type -- an instance imported from a
    cached unit carries arguments that only the unit which wrote it could
    see.  The view already gives the declaring unit's own names priority. }
  if (Sym <> nil) and (Sym.OwningUnit <> '') and (DOU <> '') and not ViewOn
     and (FSuppressVisibility = 0)
     and (FUsesChainProvider <> nil) and not Bypass and not FInCodegen
     and (Self.ThreadView() = nil)
     and not SameText(Sym.OwningUnit, DOU)
     and IsPlainIdentName(AName)
     and not FUsesChainProvider.IsUnitVisible(Sym.OwningUnit) then
  begin
    { Overload-marked routines of one name are one chain, whichever units
      they are from: the first of a unit that is visible heads it here. }
    Result := Sym.NextOverload;
    while Result <> nil do
    begin
      if FUsesChainProvider.IsUnitVisible(Result.OwningUnit) then
        Exit;
      Result := Result.NextOverload;
    end;
    { A declaration that displaced a System name hides it only where that
      declaration is visible; everywhere else the System name resolves. }
    Result := Self.ShadowedBuiltin(AName);
    if Result = nil then
    begin
      FLastHiddenName := AName;
      FLastHiddenUnit := Sym.OwningUnit;
    end;
    Exit;
  end;
  { Another unit's symbol that the uses chain did not supply: the unit being
    analysed depends on that unit without importing it.  Record it so the
    unit cache sees the dependency (BUG-20261004-warmcache-overload-lost-
    after-dep-edit).  Main-thread analysis only: codegen workers carry their
    own view, and emission (FInCodegen) resolves for other reasons. }
  if (Sym <> nil) and (Sym.OwningUnit <> '') and (DOU <> '')
     and (FUsesChainProvider <> nil) and not Bypass and not FInCodegen
     and (Self.ThreadView() = nil)
     and not SameText(Sym.OwningUnit, DOU)
     and IsPlainIdentName(AName) then
    FLeakedDeps.Add(DOU + #1 + Sym.OwningUnit);
  Result := Sym;
end;

{ True for a declared name; False for a synthesised type spelling -- a
  generic instance (TList<Int64>), a pointer (^string), an inline array.
  Those are shared, owned by whichever unit created them first, so reusing
  one is not a dependency on that unit. }
function IsPlainIdentName(const AName: string): Boolean;
var
  I, B: Int;
begin
  Result := AName <> '';
  for I := 0 to Length(AName) - 1 do
  begin
    B := AName[I];
    if not (((B >= Ord('A')) and (B <= Ord('Z'))) or
            ((B >= Ord('a')) and (B <= Ord('z'))) or
            ((B >= Ord('0')) and (B <= Ord('9'))) or
            (B = Ord('_'))) then
      Exit(False);
  end;
end;

procedure TSymbolTable.HideScopes(AFrom, ATo: Int);
begin
  FHideFrom := AFrom;
  FHideTo := ATo;
end;

function TSymbolTable.TakeScopes(ADepth: Int): TObjectList;
begin
  Result := TObjectList.Create(True);
  while FScopeStack.Count > ADepth do
    Result.Add(FScopeStack.Extract(FScopeStack.Items[FScopeStack.Count - 1]));
end;

procedure TSymbolTable.PutBackScopes(AScopes: TObjectList);
begin
  while AScopes.Count > 0 do
    FScopeStack.Add(AScopes.Extract(AScopes.Items[AScopes.Count - 1]));
end;

procedure TSymbolTable.LayOutTypes;
var
  I: Int;
begin
  for I := 0 to FAllTypes.Count - 1 do
    if TTypeDesc(FAllTypes.Items[I]) is TRecordTypeDesc then
      TRecordTypeDesc(FAllTypes.Items[I]).LayOutFields();
end;

procedure TSymbolTable.SetGenericView(const AUnit: string; AFloor: Int;
                                      APins: TStringList);
begin
  FGenericViewUnit := AUnit;
  FGenericViewFloor := AFloor;
  FGenericViewPins := APins;
end;

procedure TSymbolTable.NoteHidden(const AName, AUnit: string);
begin
  FLastHiddenName := AName;
  FLastHiddenUnit := AUnit;
end;

procedure TSymbolTable.ClearLastHidden;
begin
  FLastHiddenName := '';
  FLastHiddenUnit := '';
end;

procedure TSymbolTable.LeakedDepsOf(const AUnit: string; ADest: TStringList);
var
  I, Sep: Int;
  E: string;
begin
  for I := 0 to FLeakedDeps.Count - 1 do
  begin
    E := FLeakedDeps.Strings[I];
    Sep := StrPos(#1, E);
    if (Sep > 0) and SameText(Copy(E, 0, Sep), AUnit) then
      ADest.Add(StrCopyTail(E, Sep + 1));
  end;
end;

{ For a plain dotted identifier path 'A.B.C' (every component an identifier,
  single-dot separators) return the final component 'C'.  In a qualified type
  reference 'UnitName.TypeName' the type is always that final identifier and
  the leading components name the (possibly dotted) unit.  Returns '' when
  AName is not such a path — e.g. the bracket/space/caret/angle-bracket forms
  used to encode array, pointer, set and generic-instance types — leaving
  those untouched for the on-demand resolver. }
function UnitQualifierTail(const AName: string): string;
var
  I, LastDot: Int;
  B: Int;
begin
  Result  := '';
  LastDot := -1;
  for I := 0 to Length(AName) - 1 do
  begin
    B := AName[I];
    if B = Ord('.') then
      LastDot := I
    else if not (((B >= Ord('A')) and (B <= Ord('Z'))) or
                 ((B >= Ord('a')) and (B <= Ord('z'))) or
                 ((B >= Ord('0')) and (B <= Ord('9'))) or
                 (B = Ord('_'))) then
      Exit;  { contains a non-identifier byte — not a qualified name }
  end;
  if (LastDot >= 0) and (LastDot < Length(AName) - 1) then
    Result := Copy(AName, LastDot + 1, MaxInt);
end;

{ True when the part of AName before its LAST dot names a TYPE rather than a
  unit — i.e. the qualifier is authoritative and the tail-only fallback in
  FindType must not run.  Mirrors UnitQualifierTail's split exactly (last dot,
  identifier bytes only) so the two never disagree about where the name
  divides. }
function TSymbolTable.QualifierNamesAType(const AName: string): Boolean;
var
  I, LastDot: Int;
  Sym: TSymbol;
begin
  Result  := False;
  LastDot := -1;
  for I := 0 to Length(AName) - 1 do
    if StrAt(AName, I) = Ord('.') then
      LastDot := I;
  if LastDot <= 0 then Exit;
  Sym := Lookup(Copy(AName, 0, LastDot));
  Result := (Sym <> nil) and (Sym.Kind = skType);
end;

function TSymbolTable.FindType(const AName: string): TTypeDesc;
var
  Sym:  TSymbol;
  Tail: string;
begin
  Sym := Lookup(AName);  { honour uses-chain visibility }
  if (Sym <> nil) and (Sym.Kind = skType) then
    Exit(Sym.TypeDesc);
  { Qualified type name 'UnitName.TypeName' — resolve by the final dotted
    component through the same uses chain (the qualifier names a used unit).

    Only when the qualifier really is a UNIT, though.  A qualifier that names
    a TYPE is authoritative — `TOuter.TInner` means the TInner declared inside
    TOuter and nothing else — so the tail fallback must not run, or it binds
    whatever unrelated symbol shares the final component
    (BUG-20260921-qualified-type-binds-unrelated-tail; the same guard exists
    in uSemantic.ResolveQualified, which is the other half of this path). }
  Tail := UnitQualifierTail(AName);
  if (Tail <> '') and not QualifierNamesAType(AName) then
  begin
    Sym := Lookup(Tail);
    if (Sym <> nil) and (Sym.Kind = skType) then
      Exit(Sym.TypeDesc);
  end;
  Result := nil;
end;

function IsPlainTypeIdent(const AName: string): Boolean;
var
  I: Int;
  C: Int;
begin
  Result := AName <> '';
  for I := 0 to Length(AName) - 1 do
  begin
    C := StrAt(AName, I);
    if not (((C >= 65) and (C <= 90)) or ((C >= 97) and (C <= 122)) or ((C >= 48) and (C <= 57)) or (C = 95)) then
      Exit(False);
  end;
end;

function IsIdentByte(C: Int): Boolean;
begin
  Result := ((C >= Ord('A')) and (C <= Ord('Z'))) or
    ((C >= Ord('a')) and (C <= Ord('z'))) or
    ((C >= Ord('0')) and (C <= Ord('9'))) or (C = Ord('_'));
end;

{ True when AText starts with the name of a unit of GUnitsUnderProgram and a
  dot. }
function StartsWithUnit(const AText: string): Boolean;
var
  I: Int;
  U: string;
begin
  Result := False;
  if GUnitsUnderProgram = nil then
    Exit;
  for I := 0 to GUnitsUnderProgram.Count - 1 do
  begin
    U := GUnitsUnderProgram.Strings[I] + '.';
    if SameText(Copy(AText, 0, Length(U)), U) then
      Exit(True);
  end;
end;

function WithoutProgramQualifier(const AText: string): string;
var
  Q: string;
  I: Int;
begin
  Result := AText;
  if GProgramOwner = '' then
    Exit;
  Q := GProgramOwner + '.';
  I := 0;
  while I + Length(Q) <= Length(Result) do
  begin
    { a type's qualifier starts the text or follows a bracket, a comma, a
      space, a caret or a quote }
    if SameText(Copy(Result, I, Length(Q)), Q) and
       ((I = 0) or (Pos(Copy(Result, I - 1, 1), '<, ^[(''"') >= 0)) and
       not StartsWithUnit(StrCopyTail(Result, I)) then
      Result := Copy(Result, 0, I) + StrCopyTail(Result, I + Length(Q))
    else
      Inc(I);
  end;
end;

function WithoutLocalKeys(const AText: string): string;
var
  I, Start: Int;
begin
  if StrPos('$', AText) < 0 then
    Exit(WithoutProgramQualifier(AText));
  Result := '';
  Start := 0;
  I := 1;
  while I < Length(AText) do
  begin
    { a key's '$' follows the type's name; any other ('$FF') does not follow
      an identifier }
    if (StrAt(AText, I) = Ord('$')) and IsIdentByte(StrAt(AText, I - 1)) then
    begin
      Result := Result + Copy(AText, Start, I - Start);
      while (I < Length(AText)) and
            ((StrAt(AText, I) = Ord('$')) or IsIdentByte(StrAt(AText, I))) do
        Inc(I);
      Start := I;
    end;
    Inc(I);
  end;
  Result := WithoutProgramQualifier(Result + StrCopyTail(AText, Start));
end;

function IsProgramType(AType: TTypeDesc): Boolean;
begin
  Result := (AType.OwningUnit = '<program>') or
    ((GProgramOwner <> '') and SameText(AType.OwningUnit, GProgramOwner));
end;

function TypeKeyName(AType: TTypeDesc): string;
begin
  if AType.LocalKey <> '' then
    Exit(AType.LocalKey);
  if AType.IndexKey <> '' then
    Exit(AType.IndexKey);
  Result := AType.Name;
  if (AType.OwningUnit = '') or SameText(AType.OwningUnit, 'System') then
    Exit;
  if not (AType.Kind in [tyRecord, tyClass, tyInterface, tyEnum]) and
     not AType.IsSubrange then
    Exit;
  { 'TOuter.TInner', a nested type, as well }
  if not IsPlainTypeIdent(AType.Name) and
     (UnitQualifierTail(AType.Name) = '') then
    Exit;
  { The program's types are qualified too: an instance's name is read
    again in the generic's unit, where a type of that unit could take an
    unqualified name. }
  if IsProgramType(AType) then
  begin
    if GProgramOwner = '' then
      Exit;
    Exit(GProgramOwner + '.' + AType.Name);
  end;
  Result := AType.OwningUnit + '.' + AType.Name;
end;

function IsRtlUnit(const AUnitName: string): Boolean;
begin
  { no unit at all counts too: a built-in has none }
  Result := (AUnitName = '') or IsRtlUnitName(AUnitName);
end;

function MangleUnitPrefix(const AUnitName: string): string;
begin
  { built-ins, and what the backends emit for System themselves }
  if (AUnitName = '') or SameText(AUnitName, 'System') then
    Exit('');
  { A prefix no declaration can spell (ADR-0154): with underscores, unit ua's
    Foo was a program's ua_Foo, and unit a's b_c unit a_b's c. }
  if IsRtlUnit(AUnitName) then
    Exit(LowerCase(AUnitName) + '.0.');
  Result := AUnitName + '.0.';
end;

function UnitSymName(const AUnitName, AName: string): string;
begin
  if IsRtlUnit(AUnitName) and IsReservedSymbol(AName) then
    Result := AName
  else if IsRtlUnit(AUnitName) then
    Result := MangleUnitPrefix(AUnitName) + AName
  else
    { unit `pthread` with a routine `join` }
    Result := ProgramSymName(MangleUnitPrefix(AUnitName) + AName);
end;

end.
