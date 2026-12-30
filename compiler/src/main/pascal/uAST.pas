{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit uAST;

interface

uses
  Classes, SysUtils, contnrs, uSymbolTable, uStrCompat;

type
  { Base node — all AST nodes carry source position. }
  TASTNode = class
  public
    Line: Int;
    Col:  Int;
  end;

  { ------------------------------------------------------------------ }
  {  Expressions                                                        }
  { ------------------------------------------------------------------ }

  { Semantic analyser fills ResolvedType on every expression node. }
  TASTExpr = class(TASTNode)
  public
    [Unretained] ResolvedType: TTypeDesc;  { not owned — points into the
                                              symbol table's type pool, which
                                              outlives the AST. }
  end;

  TIntLiteral = class(TASTExpr)
  public
    Value:    Int64;
    IsUInt64: Boolean;  { True when the source literal exceeds MaxInt64 and
                          must be interpreted as an unsigned 64-bit value.
                          Set by the parser; Value carries the bit pattern. }
  end;

  TFloatLiteral = class(TASTExpr)
  public
    Value: string;   { raw text e.g. '3.14' or '1.5E-3'; parsed at codegen }
  end;

  TStringLiteral = class(TASTExpr)
  public
    Value: string;
    IsCharCoerce: Boolean;  { set by uSemantic when used as Byte in a comparison }
    CharOrdValue: Int32;  { OrdAt(Value, 0) — valid only when IsCharCoerce = True }
  end;

  TStringSubscriptExpr = class(TASTExpr)
  public
    StrExpr:   TASTExpr;  { owned }
    IndexExpr: TASTExpr;  { owned }
    destructor Destroy; override;
  end;

  TArrayLiteralExpr = class(TASTExpr)
  public
    Elements: TObjectList;  { owned list of TASTExpr }
    IsConstArray: Boolean;  { set by uSemantic when this bracket literal is an
                              'array of const' argument — its elements are boxed
                              into TVarRec records at the call site rather than
                              forming a homogeneous open array. }
    constructor Create;
    destructor Destroy; override;
  end;

  { A `lo..hi` range appearing as an element of a set literal, e.g.
    [1..3] or [Red..Blue].  Both bounds must be compile-time constants;
    uSemantic.AnalyseSetLiteralExpr expands the range into individual
    member nodes (so codegen never sees this node), and rejects reversed
    or non-constant ranges.  Carried through the .bif serialiser because a
    generic template body may contain an unexpanded range. }
  TSetRangeExpr = class(TASTExpr)
  public
    LowExpr:  TASTExpr;  { owned }
    HighExpr: TASTExpr;  { owned }
    destructor Destroy; override;
  end;

  TNilLiteral = class(TASTExpr);  { nil keyword — type is tyNil }

  TParamMode = (
    pmNone,
    pmVar,
    pmRecordValue,
    pmStaticArrayValue,
    pmJumboSetValue       { by-value jumbo (>64) set param: by-ref aggregate ABI }
  );

  { TMemberVisibility is declared in uSymbolTable (so the symbol-table
    descriptors can carry it without a circular unit dependency); uAST re-uses
    that type for the parser-level AST member decls. }

  TIdentExpr = class(TASTExpr)
  public
    Name:              string;
    ParamMode:         TParamMode; { set by uSemantic — how the param slot is laid out }
    IsConstant:        Boolean;  { set by uSemantic — True if this ident is a skConstant symbol }
    ConstValue:        Int64;    { valid when IsConstant = True; integer/bool/enum value }
    ConstString:       string;   { valid when IsConstant = True and type is tyString }
    IsGlobal:          Boolean;  { set by uSemantic — this ident is a program-level global var }
    IsThreadVar:       Boolean;  { set by uSemantic — threadvar (TLS) global }
    IsImplicitSelf:    Boolean;  { set by uSemantic — bare field name implicitly referencing Self }
    [Unretained] ImplicitFieldInfo: TObject;  { TFieldInfo — not owned; valid when IsImplicitSelf }
    IsImplicitSelfMethod: Boolean; { set by uSemantic — bare zero-arg method call on Self }
    IsWeakRef:         Boolean;  { set by uSemantic — names a [Weak] variable or a
                                   [Weak] field of Self: codegen reads it through
                                   _WeakLoad, never as a plain load }
    IsUnretainedRef:   Boolean;  { set by uSemantic -- names an [Unretained] variable
                                   or field of Self: a slot that holds no reference }
    [Unretained] ImplicitMethodDecl:   TObject;  { TMethodDecl — not owned; set when IsImplicitSelfMethod }
    IsMetaclassRef:    Boolean;     { set by uSemantic — bare class type identifier used as
                                      metaclass value (typeinfo ptr); codegen emits
                                      $typeinfo.<Name> instead of loading a variable. }
    ConstArraySymbol:  string;      { set by uSemantic — non-empty when this ident resolves
                                      to an array const; the mangled data label codegen
                                      must reference instead of $Name. }
    QualifierUnit:     string;      { set by the parser — non-empty when written as a
                                      unit-qualified reference 'Unit.Symbol'.  uSemantic
                                      resolves the name against this specific unit's
                                      exports (per-unit cache) instead of the uses chain,
                                      so a same-named const in another unit can't shadow it. }
    ResolvedOwnerUnit: string;      { set by uSemantic — for a module-scope global var,
                                      the owning unit of the symbol actually resolved (the
                                      uses-chain last-wins winner for a bare ref, or the
                                      named unit for a qualified ref).  Codegen mangles the
                                      global's storage symbol with this owner so two used
                                      units exporting the same var name reference distinct
                                      slots.  Not serialised — recomputed at analysis time;
                                      empty falls back to the bare-name resolution. }
    { A bare method-backed PROPERTY read inside a method (Prop, meaning
      Self.Prop): uSemantic builds the explicit 'Self.Prop' field access here
      and the analyser's slot helpers swap it into the parent slot, so the
      read takes the same getter path (virtual dispatch, aggregate result
      buffer) as the explicit form.  An ident no slot helper reaches keeps its
      IsImplicitSelfMethod annotation as the fallback. }
    LoweredExpr: TASTExpr;          { owned — nil unless lowered }
  end;

  TFieldAccessExpr = class(TASTExpr)
  public
    RecordName:        string;         { used when Base = nil (leaf access) }
    FieldName:         string;
    { Where the member's name is written (0 when unknown), for --emit-xref:
      Line and Col are the whole access's. }
    MemberLine, MemberCol: Int;
    QualifierUnit:     string;         { set by the parser — non-empty when the
                                         base type was written unit-qualified, e.g.
                                         'Unit.TEnum.Member' or 'Unit.TFoo.StaticVar'.
                                         uSemantic resolves RecordName against this
                                         specific unit's exports (directed lookup)
                                         instead of the flat last-wins winner. }
    Base:              TASTExpr;       { owned — when non-nil, chained access (e.g. A.B.C) }
    FieldInfo:         TFieldInfo;    { set by uSemantic — nil for constructor calls }
    IsConstant:        Boolean;       { set by uSemantic — TypeName.ConstName resolves to a class constant }
    ConstValue:        Int64;         { valid when IsConstant = True }
    ConstString:       string;        { valid when IsConstant = True and type is tyString }
    ConstArraySymbol:  string;        { non-empty for class-level array const — global data label }
    [Unretained] ConstSet:          TStringList;   { the bitmap of a member set constant too large
                                                      for ConstValue (TSymbol.ConstSetBytes) }
    [Unretained] ConstArrayType:    TObject;       { TStaticArrayTypeDesc — not owned; set when ConstArraySymbol is set }
    IsConstructorCall: Boolean;       { set by uSemantic — TypeName.Create }
    IsClassAccess:     Boolean;       { set by uSemantic — pointer deref needed }
    PropRead:          TPropertyInfo; { non-nil if this is a method-backed property read }
    PropOwnerType:     string;        { class type name for method-backed property calls }
    [Unretained] PropOwnerDesc: TTypeDesc; { not owned; set by uSemantic -- the class
                                          PropOwnerType names, so codegen need not
                                          re-resolve the name (a program type with
                                          the same name as a unit's would win) }
    PropAccessorVSlot: Int;       { set by uSemantic — getter vtable slot, -1 = static call }
    [Unretained] PropReadDecl: TObject; { TMethodDecl of the getter — not owned; set by
                                          uSemantic so codegen can sret a record-returning
                                          property read via the record-method-call path }
    IsImplicitSelf:    Boolean;       { set by uSemantic — RecordName is a field of Self }
    [Unretained] ImplicitBaseInfo:  TFieldInfo;    { non-owned — the field of Self holding the record/class }
    IsMethodCall:        Boolean;     { set by uSemantic — FieldName is a zero-arg method }
    [Unretained] ResolvedMethod:      TObject;     { TMethodDecl — not owned; set when IsMethodCall }
    IsInterfaceCall:     Boolean;     { set by uSemantic — zero-arg method call through interface itab }
    [Unretained] ResolvedClassType:   TTypeDesc;  { not owned; set when IsInterfaceCall — the interface descriptor }
    { set by uSemantic with an interface dispatch: the method, by its index in
      the interface (its name may be overloaded); -1 otherwise }
    IntfMethod: Int;
    IsGlobal:            Boolean;     { set by uSemantic — RecordName is a program-level global }
    IsClassNameAccess:   Boolean;     { set by uSemantic — .ClassName built-in on a class instance or class reference }
    IsClassTypeAccess:   Boolean;     { set by uSemantic — .ClassType built-in: returns metaclass (typeinfo ptr) }
    IsBuiltinToString:   Boolean;     { set by uSemantic — .ToString built-in: virtual dispatch via vtable slot 1 }
    IsVarParam:          Boolean;     { set by uSemantic — RecordName is a var parameter (record by-ref) }
    PropIndexExpr: TASTExpr;  { owned — non-nil = indexed property read (e.g. List.Items[i]) }
    IsCharAccess:  Boolean;   { set by uSemantic — PropIndexExpr indexes a string field: S.Field[N] }
    IsArrayAccess: Boolean;   { set by uSemantic — PropIndexExpr subscripts an array field: R.Arr[I] }
    IsClassVarRead:   Boolean; { set by uSemantic — TypeName.StaticVar read; lower as a global load of ClassVarEmitName.
                                 A Base is then evaluated first, for its effects only }
    ClassVarEmitName: string;  { mangled global label for an IsClassVarRead access }
    [Unretained] ClassVarSym: TSymbol;  { set by uSemantic with IsClassVarRead -- the static var }
    IsWeakRef:        Boolean; { set by uSemantic with IsClassVarRead -- the static
                                 var is [Weak]: codegen reads it through _WeakLoad,
                                 never as a plain load }
    IsStaticPropGet:  Boolean; { set by uSemantic — TypeName.StaticProp read; ResolvedMethod is the static getter }
    BackingFieldRedirect: Boolean; { set by uSemantic — FieldName was rewritten from a
                                     property name to its (possibly private) backing
                                     field; visibility was already enforced on the
                                     property, so re-analysis of this node must NOT
                                     re-check the backing field's visibility.  Transient
                                     analysis flag — not serialised. }
    { Subscript of a NON-indexed property's value, Obj.Prop[I]: the parser folds
      '[I]' into PropIndexExpr, which only an indexed property consumes.
      uSemantic rewrites the read as the TStringSubscriptExpr '(Obj.Prop)[I]'
      held here, and the analyser's slot helpers swap it into the parent slot
      (as with TBinaryExpr.LoweredCall), so codegen never sees this node. }
    LoweredSubscript: TASTExpr;       { owned — nil unless lowered }
    constructor Create;
    destructor Destroy; override;
  end;

  TIsExpr = class(TASTExpr)
  public
    Obj:                TASTExpr;   { owned — left-hand side; must be class instance }
    TypeName:           string;     { right-hand side type name; resolved by uSemantic }
    [Unretained] ResolvedTargetType: TTypeDesc;  { set by uSemantic — class or interface descriptor }
    destructor Destroy; override;
  end;

  TAsExpr = class(TASTExpr)
  public
    Obj:      TASTExpr;  { owned — left-hand side; must be class instance }
    TypeName: string;    { right-hand side type name; resolved by uSemantic }
    destructor Destroy; override;
  end;

  { Supports(Obj, IFoo) — Boolean interface-membership test.
    Supports(Obj, IFoo, Ref) — test + assign fat pointer to Ref on success. }
  TSupportsExpr = class(TASTExpr)
  public
    Obj:                TASTExpr;  { owned — object being tested }
    IntfTypeName:       string;    { interface type name (second arg) }
    OutVarName:         string;    { variable to receive fat pointer (third arg; empty = 2-arg form) }
    [Unretained] ResolvedIntfType:   TTypeDesc; { set by uSemantic — must be tyInterface }
    OutVarIsGlobal:     Boolean;   { set by uSemantic }
    destructor Destroy; override;
  end;

  { `inherited Method(args)` used in EXPRESSION position (the value of the
    parent method's result is needed).  The statement form is
    TInheritedCallStmt; this is its expression sibling.  Resolved and lowered
    the same way (static dispatch to the parent slot), but yields a value. }
  TInheritedCallExpr = class(TASTExpr)
  public
    Name:               string;        { parent method name to call }
    Args:               TObjectList;   { owned TASTExpr items }
    { Set by uSemantic: }
    [Unretained] ResolvedParentType: TObject;   { TRecordTypeDesc — not owned }
    [Unretained] ResolvedMethod:     TObject;   { TMethodDecl — not owned }
    constructor Create;
    destructor Destroy; override;
  end;

  { boSlash is the `/` operator: real division, always yields a float.
    boDiv is the `div` operator: integer division between integer operands. }
  TBinaryOp = (boAdd, boSub, boMul, boSlash, boDiv, boMod,
               boEQ, boNE, boLT, boGT, boLE, boGE,
               boAnd, boOr, boXor, boIn, boShl, boShr, boSar);

  { Overloadable operator kinds.  The enum is the full v1+v2 set: okImplicit
    and okExplicit are RESERVED (parsed as unknown names today) so a later
    conversion-operator release needs no .bif format bump. }
  TOperatorKind = (
    okNone,            { not an operator method }
    okAdd, okSubtract, okMultiply, okDivide,
    okEqual, okNotEqual, okLessThan, okGreaterThan,
    okLessThanOrEqual, okGreaterThanOrEqual,
    okNegative,
    okImplicit, okExplicit);   { reserved — not implemented }

  TBinaryExpr = class(TASTExpr)
  public
    Op:    TBinaryOp;
    Left:  TASTExpr;  { owned }
    Right: TASTExpr;  { owned }
    { Operator overloading.  When the built-in rules do not apply and an
      operand is a record or class, uSemantic resolves a `class operator`
      method and LOWERS the expression into a synthesised TMethodCallExpr
      held in LoweredCall (which takes ownership of Left/Right, moved into
      its Args).  Codegen delegates to LoweredCall, so the record/sret/ARC
      machinery is reached through the ordinary method-call path rather than
      being reimplemented per backend. }
    [Unretained] ResolvedOperator: TObject;  { TMethodDecl — not owned }
    LoweredCall: TASTExpr;                   { owned — nil for built-in operators }
    { Set by uSemantic once it has lowered this typed-pointer step or
      difference to byte arithmetic (P + N * SizeOf(T), (P - Q) div
      SizeOf(T)), so a second analysis of the node does not scale it again
      (GH #262). }
    IsPointerStepScaled: Boolean;
    { Set by uSemantic once it has found this constant operation to be a real
      one, so that folding a long chain does not search it again from every
      operator. }
    IsFloatConst: Boolean;
    destructor Destroy; override;
  end;

  TNotExpr = class(TASTExpr)
  public
    Expr: TASTExpr;  { owned — must be Boolean }
    destructor Destroy; override;
  end;

  { Unary minus, -Expr.  Its own node rather than the binary 0 - Expr the
    parser used to synthesise: IEEE 754 negation flips the sign bit, so
    -(+0.0) is -0.0 while 0.0 - 0.0 is +0.0, and a record operand means the
    unary `class operator Negative`, not Subtract(Integer, T).  As for
    TBinaryExpr, uSemantic lowers a resolved operator into LoweredCall (which
    takes ownership of Expr, moved into its Args). }
  TNegExpr = class(TASTExpr)
  public
    Expr: TASTExpr;  { owned — numeric, or a record/class with Negative }
    [Unretained] ResolvedOperator: TObject;  { TMethodDecl — not owned }
    LoweredCall: TASTExpr;                   { owned — nil for built-in negation }
    destructor Destroy; override;
  end;

  { ------------------------------------------------------------------ }
  {  Statements                                                         }
  { ------------------------------------------------------------------ }

  TASTStmt = class(TASTNode);

  TAssignment = class(TASTStmt)
  public
    Name:            string;
    { Made by the compiler (Exit(V), an arrow body: Result := V), not
      written: not a use of Result in the source. }
    IsSynthetic:     Boolean;
    QualifierUnit:   string;     { set by the parser — non-empty when the target
                                   is written unit-qualified, 'Unit.Var := ...';
                                   uSemantic resolves it against that unit's own
                                   exports, as for TIdentExpr.QualifierUnit }
    Expr:            TASTExpr;   { owned }
    IsVarParam:      Boolean;    { set by uSemantic — True if target is a var parameter }
    IsGlobal:        Boolean;    { set by uSemantic — True if target is a program-level global }
    IsThreadVar:     Boolean;    { set by uSemantic — True if target is a threadvar }
    [Unretained] ResolvedLhsType: TTypeDesc;  { set by uSemantic — type of the target variable }
    IsWeakLhs:       Boolean;    { set by uSemantic — True if the LHS symbol
                                   was declared [Weak]; codegen emits a
                                   _WeakAssign in place of the strong
                                   addref/release pattern. }
    IsUnretainedLhs: Boolean;    { set by uSemantic — True if the LHS symbol
                                   was declared [Unretained]: a plain store,
                                   no retain of the new value and no release
                                   of the old }
    ImplicitSelfField: TObject;  { TFieldInfo — non-nil when LHS is bare field (implicit Self) }
    ResolvedOwnerUnit: string;   { set by uSemantic — owning unit of a module-scope global
                                   var target; codegen mangles the store address with it so
                                   same-named cross-unit globals write distinct slots.  See
                                   the matching field on TIdentExpr. }
    { A bare property write inside a method (Prop := V, meaning
      Self.Prop := V) whose setter is a method: lowered by uSemantic to the
      call statement Self.SetProp(V), emitted instead of the node. }
    SetterCall: TASTStmt;        { owned — nil unless lowered }
    destructor Destroy; override;
  end;

  TIfStmt = class(TASTStmt)
  public
    Condition: TASTExpr;   { owned }
    ThenStmt:  TASTStmt;   { owned }
    ElseStmt:  TASTStmt;   { owned; nil if no else }
    destructor Destroy; override;
  end;

  TCompoundStmt = class(TASTStmt)
  public
    Stmts: TObjectList;  { owned TASTStmt }
    constructor Create;
    destructor Destroy; override;
  end;

  { An inline-assembler block: the verbatim text of one `asm` ... `end` body.
    The front end never interprets Code — it is GNU/AT&T assembly handed to the
    backend's assembler verbatim (see docs/inline-asm-design.adoc). }
  TAsmStmt = class(TASTStmt)
  public
    Code: string;   { verbatim assembly text between asm and end }
  end;

  TWhileStmt = class(TASTStmt)
  public
    Condition: TASTExpr;  { owned }
    Body:      TASTStmt;  { owned }
    destructor Destroy; override;
  end;

  TRepeatStmt = class(TASTStmt)
  public
    Body:      TCompoundStmt;  { owned — statements between repeat and until }
    Condition: TASTExpr;       { owned — the until condition }
    destructor Destroy; override;
  end;

  TForStmt = class(TASTStmt)
  public
    VarName:   string;
    IsGlobal:  Boolean;   { set by uSemantic — VarName is a program-level global }
    [Unretained] VarType: TTypeDesc;  { set by uSemantic — the loop variable's
                            declared type (a captured counter lives in a packed
                            closure env, so its access width comes from here) }
    StartExpr: TASTExpr;  { owned }
    EndExpr:   TASTExpr;  { owned }
    IsDownTo:  Boolean;
    Body:      TASTStmt;  { owned }
    destructor Destroy; override;
  end;

  TForInStmt = class(TASTStmt)
  public
    VarName:              string;
    VarIsGlobal:          Boolean;    { set by semantic — VarName is program-level global }
    CollExpr:             TASTExpr;   { owned — collection expression }
    Body:                 TASTStmt;   { owned }
    { Annotations set by the semantic pass }
    [Unretained] ResolvedVarType:      TTypeDesc;  { element type }
    { Class-enumerator path (IsArrayIter = False) }
    IsArrayIter:          Boolean;    { True when collection is a static array }
    EnumVarName:          string;     { synthetic enumerator slot, e.g. __forin.0 }
    { synthetic managed slot (e.g. __ficoll.1) holding a collection the
      loop owns (for X in MakeList() do) until the loop ends; being a
      local of the collection's class type, the routine's scope-exit
      release covers Exit and Exit(X) from inside the loop.  '' when no
      local block was open (a backend then keeps its own scratch) }
    CollVarName:          string;
    ResolvedEnumTypeName: string;     { enumerator class type name }
    [Unretained] GetEnumDecl:          TObject;    { TMethodDecl — not owned }
    [Unretained] MoveNextDecl:         TObject;    { TMethodDecl — not owned }
    [Unretained] CurrentDecl:          TObject;    { TMethodDecl getter — not owned }
    { Static-array iteration path (IsArrayIter = True) }
    IdxVarName:           string;     { synthetic index slot — shared with string/dynarray path }
    ArrayLow:             Int;    { compile-time lower bound }
    ArrayHigh:            Int;    { compile-time upper bound }
    { Dynamic-array iteration path (IsDynArrayIter = True) }
    IsDynArrayIter:       Boolean;
    { Open-array parameter iteration path (IsOpenArrayIter = True): the
      collection is a plain open-array parameter; the bound is its
      companion high slot, not a dyn-array header (GH #233) }
    IsOpenArrayIter:      Boolean;
    { String byte-iteration path (IsStringIter = True) }
    IsStringIter:         Boolean;
    { String codepoint-iteration path (IsCodePointIter = True) }
    IsCodePointIter:      Boolean;
    AdvVarName:           string;    { synthetic slot for byte-advance count }
    { Set iteration path (IsSetIter = True) }
    IsSetIter:            Boolean;
    SetBitCount:          Int;   { number of bits in the set (= enum member count) }
    SetMaskVarName:       string;    { synthetic slot: holds the evaluated set mask
                                       (small set), or the set's ADDRESS (jumbo) }
    SetIsJumbo:           Boolean;   { True when the set is >64 members: the slot
                                       holds a pointer and membership is tested via
                                       the _SetIn RTL helper, not a register shift }
    { Record / interface enumerator path: the semantic pass lowers the loop
      to  E := Coll.GetEnumerator(); while E.MoveNext() do begin
      X := E.Current; Body end  over a synthetic enumerator variable, and
      codegen emits that instead.  Body is shared with the lowered tree. }
    Lowered:              TASTStmt;  { owned -- nil on every other path }
    { The statement a tree walker should visit for this loop: the lowered
      form when there is one (it holds the enumerator calls too), else Body. }
    function WalkBody: TASTStmt;
    destructor Destroy; override;
  end;

  TTryFinallyStmt = class(TASTStmt)
  public
    TryBody:     TCompoundStmt;  { owned }
    FinallyBody: TCompoundStmt;  { owned }
    destructor Destroy; override;
  end;

  { One 'on [VarName :] TypeName do Stmt' arm inside a try/except block.
    VarName is empty when the source uses the no-binding form 'on TFoo do'. }
  TExceptHandlerClause = class
  public
    VarName:  string;         { bound variable name, or '' }
    { The name the source binds, when uSemantic gave the handler a hidden
      VarName because the source's would share the slot of a visible
      local, parameter or enclosing handler variable; '' otherwise }
    SourceName: string;
    TypeName: string;         { exception class name }
    [Unretained] ResolvedType: TTypeDesc; { not owned; set by uSemantic -- the class
                                TypeName names, for the handler's typeinfo }
    Body:     TCompoundStmt;  { owned }
    destructor Destroy; override;
  end;

  TTryExceptStmt = class(TASTStmt)
  public
    TryBody:    TCompoundStmt;  { owned }
    { Typed handlers (on E: T do): non-empty when the except block contains
      'on' clauses.  Mutually exclusive with ExceptBody. }
    Handlers:   TObjectList;    { owned list of TExceptHandlerClause }
    ElseBody:   TCompoundStmt;  { owned; catch-all after typed handlers, or nil }
    { Plain catch-all body: non-nil only when the except block has no 'on' clauses. }
    ExceptBody: TCompoundStmt;  { owned }
    constructor Create;
    destructor Destroy; override;
  end;

  TRaiseStmt = class(TASTStmt)
  public
    Expr: TASTExpr;  { owned; nil = bare re-raise }
    destructor Destroy; override;
  end;

  { 'exit' statement — returns from the current procedure/function.
    Value is the Exit(X) function-result shorthand: the parser stores the raw
    X here.  The semantic pass validates it and builds ResultAssign (a
    synthesised 'Result := X'); codegen emits ResultAssign before the exit
    jump.  Both nil = bare Exit. }
  TExitStmt = class(TASTStmt)
  public
    Value:        TASTExpr;     { owned; nil = bare exit; raw parsed expr }
    ResultAssign: TASTStmt;     { owned; synthesised 'Result := Value' (TAssignment) }
    destructor Destroy; override;
  end;

  { 'break' statement — exits the innermost loop. }
  TBreakStmt = class(TASTStmt);

  { 'continue' statement — jumps to next iteration of the innermost loop. }
  TContinueStmt = class(TASTStmt);

  { One arm of a case statement: one or more ordinal values → body }
  TCaseBranch = class
  public
    Values: TObjectList;  { owned list of TASTExpr (integer/enum literal values) }
    Stmt:   TASTStmt;     { owned }
    constructor Create;
    destructor Destroy; override;
  end;

  TCaseStmt = class(TASTStmt)
  public
    Selector: TASTExpr;    { owned — ordinal or string }
    Branches: TObjectList; { owned list of TCaseBranch }
    ElseStmt: TASTStmt;    { owned; nil if no else clause }
    IsStringCase: Boolean; { set by uSemantic when Selector resolves to string;
                             codegen uses _StringEquals instead of ceqw }
    constructor Create;
    destructor Destroy; override;
  end;

  TFieldAssignment = class(TASTStmt)
  public
    RecordName:    string;
    FieldName:     string;
    { Where the member's name is written (0 when unknown), for --emit-xref:
      Line and Col are the whole access's. }
    MemberLine, MemberCol: Int;
    Expr:          TASTExpr;   { owned }
    ObjExpr:       TASTExpr;   { owned — when non-nil, receiver is this expression (e.g. typecast) }
    FieldInfo:     TFieldInfo; { set by uSemantic — carries offset + type }
    IsClassAccess: Boolean;    { set by uSemantic — pointer deref needed }
    IsImplicitSelf:    Boolean; { set by uSemantic — RecordName is a field of Self }
    [Unretained] ImplicitBaseInfo:  TFieldInfo; { non-owned — the field of Self that holds the record/class }
    IsGlobal:          Boolean; { set by uSemantic — RecordName is a program-level global }
    IsVarParam:        Boolean; { set by uSemantic — RecordName is a var parameter (record by-ref) }
    PropIndexExpr: TASTExpr;  { owned — non-nil = indexed property write via setter,
                                OR (IsElemWrite) the element index into an array-typed field }
    [Unretained] PropWriteInfo: TPropertyInfo;  { non-owned — set by semantic when PropIndexExpr is set }
    [Unretained] FieldProp: TPropertyInfo;  { set by uSemantic: the property for
                                     whose field FieldName stands }
    PropOwnerType: string;  { owner class name for setter call; valid when PropIndexExpr set }
    [Unretained] PropOwnerDesc: TTypeDesc;  { not owned; the class PropOwnerType names }
    PropAccessorVSlot: Int;  { set by uSemantic — setter vtable slot, -1 = static call }
    IsElemWrite: Boolean;   { set by uSemantic — FieldName is an array-typed field and
                              PropIndexExpr selects the element to store into }
    IsClassVarWrite: Boolean; { set by uSemantic — qualified STATIC (class-level)
                              variable write 'TFoo.StaticVar := V'.  The target is
                              the single shared global emitted under
                              ClassVarEmitName; codegen lowers it exactly like a
                              bare global store (delegates to EmitAssignment),
                              ignoring RecordName/FieldName. }
    [Unretained] ClassVarLhsType: TTypeDesc;  { set with IsClassVarWrite — the
                              static var's type, for the delegated store. }
    ClassVarEmitName: string; { set with IsClassVarWrite — the mangled data-label
                              of the static var's storage slot. }
    ClassVarIsWeak:       Boolean; { set with IsClassVarWrite — the static var is
                                     [Weak]: the store registers the slot }
    ClassVarIsUnretained: Boolean; { set with IsClassVarWrite — the static var is
                                     [Unretained]: a plain store, no ARC }
    { A class-receiver SETTER write lowered by uSemantic to the ordinary
      method-call statement Recv.SetX([Index,] Value) -- with the already
      analysed value and index as its arguments -- so every value kind
      (interface pair, owned transient, record, float) and every receiver
      (owned transient included) takes the call path's marshalling.  Codegen
      emits it instead of the node when non-nil. }
    SetterCall: TASTStmt;       { owned — nil unless lowered }
    destructor Destroy; override;
  end;

  { Static-array element write: 'ArrayName[IndexExpr] := ValueExpr' }
  TStaticSubscriptAssign = class(TASTStmt)
  public
    ArrayName: string;
    IndexExpr: TASTExpr;  { owned }
    ValueExpr: TASTExpr;  { owned }
    BaseExpr:  TASTExpr;  { owned — when non-nil, the element being written is
                            the IndexExpr-th element of the array yielded by
                            BaseExpr (an l-value subscript chain whose result
                            is an inner static-array address).  Used to lower
                            multi-dimensional / chained writes A[i][j] := v;
                            ArrayName is then unused for base resolution. }
    IsGlobal: Boolean;    { set by uSemantic }
    IsVarParam: Boolean;  { set by uSemantic — ArrayName is a var/out
                            parameter, so the local slot holds the ADDRESS
                            of the caller's variable; codegen needs one
                            extra dereference to reach the array }
    [Unretained] ResolvedArrayType: TTypeDesc;  { set by uSemantic; not owned }
    IsImplicitSelf: Boolean;  { set by uSemantic — ArrayName is an array-typed field of Self }
    [Unretained] ImplicitFieldInfo: TFieldInfo;  { non-owned — the Self field; set with IsImplicitSelf }
    { Default array property write: Obj[I] := V where Obj's class has a
      `default` indexed property — lowered to a setter call.  When
      PropWriteInfo is non-nil, ArrayName is the receiver variable, IndexExpr
      is the index arg, ValueExpr is the value arg. }
    [Unretained] PropWriteInfo: TObject;  { TPropertyInfo — non-owned; nil = plain array write }
    PropOwnerType:     string;  { declaring class of the setter }
    [Unretained] PropOwnerDesc: TTypeDesc; { not owned; the class PropOwnerType names }
    PropAccessorVSlot: Int; { setter vtable slot, -1 = static call }
    { A class-receiver SETTER write lowered by uSemantic to the ordinary
      method-call statement Recv.SetX([Index,] Value) -- with the already
      analysed value and index as its arguments -- so every value kind
      (interface pair, owned transient, record, float) and every receiver
      (owned transient included) takes the call path's marshalling.  Codegen
      emits it instead of the node when non-nil. }
    SetterCall: TASTStmt;       { owned — nil unless lowered }
    destructor Destroy; override;
  end;

  { Write a value through a pointer: 'PtrExpr^ := ValueExpr' }
  { Block-scoped variable declaration STATEMENT (Phase 4 of
    docs/anonymous-methods-design.adoc):  'var Name: Type [:= Expr];'
    inside a begin..end block.  The name is visible from this statement to
    the end of the enclosing block.  The declaration statement re-runs on
    every execution (each loop iteration re-initialises), and a variable
    captured by an anonymous method gets a FRESH environment record per
    execution of its block — the per-iteration snapshot idiom. }
  TVarDeclStmt = class(TASTStmt)
  public
    Decl:     TVarDecl;   { single name + type; IsBlockScoped set.  Owned
                            until the semantic pass MOVES it into the
                            enclosing routine's Body.Decls for frame-slot
                            allocation (DeclOwned tracks this). }
    DeclOwned: Boolean;
    InitExpr: TASTExpr;   { owned; nil = zero-initialised only }
    { Semantic outputs (never serialised): }
    InitAssign: TASTStmt; { owned — synthesised 'Name := InitExpr' (TAssignment) }
    IsEnvAllocSite: Boolean; { first captured block-var decl of its block —
                               codegen allocates the block's fresh env here }
    [Unretained] EnvType: TObject; { TRecordTypeDesc — env this block allocates;
                                     nil when no capture }
    EnvSlotName: string;  { '__envp_b<i>' — the frame slot tracking the
                            current env for release/refill }
    constructor Create;
    destructor Destroy; override;
  end;

  TPointerWriteStmt = class(TASTStmt)
  public
    PtrExpr:  TASTExpr;  { owned — pointer expression }
    ValExpr:  TASTExpr;  { owned — value to store }
    [Unretained] BaseTy:   TTypeDesc; { non-owned — element type; set by uSemantic }
    destructor Destroy; override;
  end;

  { A call expression run as a statement, its result (if any) discarded.
    Call is either a TIndirectFuncCallExpr -- a call through a procedural
    VALUE: L[I](args); and P^(args); (a procedural array element or a
    dereferenced pointer to a procedural variable) -- or a TFuncCallExpr of a
    builtin function used as a statement, e.g. Exec(Cmd); (built by the
    semantic pass as TProcCall.LoweredCall). }
  TExprCallStmt = class(TASTStmt)
  public
    Call: TASTExpr;  { owned }
  end;

  TProcCall = class(TASTStmt)
  public
    Name:         string;
    Args:         TObjectList;  { owned TASTExpr items }
    QualifierUnit: string;      { set by the parser -- the unit of a qualified
                                  call 'Unit.Proc(..)'; only that unit's
                                  routines are candidates }
    [Unretained] ResolvedDecl: TObject;      { TMethodDecl — not owned; set by uSemantic for user-defined procs }
    IsImplicitSelfMethod: Boolean; { set by uSemantic — call is on Self }
    IsIndirectCall:       Boolean; { set by uSemantic — Name is a procedural-typed variable }
    IndirectCallIsGlobal: Boolean; { set by uSemantic — when IsIndirectCall, variable is global }
    [Unretained] ResolvedProcType:     TObject; { TProceduralTypeDesc — not owned; valid when IsIndirectCall }
    IsProcFieldCall:      Boolean; { set by uSemantic — unqualified Name is a
                                     procedural-typed field of the current class
                                     (implicit Self.Field), called as a statement }
    [Unretained] ProcFieldInfo: TFieldInfo; { not owned — the procedural field, when IsProcFieldCall }
    { set by uSemantic: Name(X) inside a method, Name a GETTER-backed
      procedural property, lowered to the TExprCallStmt that calls the value
      the getter returns.  Codegen emits it in place of this node. }
    LoweredCall: TASTStmt;
    { set by uSemantic: the call names a routine declared inside another
      routine (a nested routine).  It is always a direct call to that
      declaration, even when the name is also a built-in's (Length, Copy,
      SetLength, ...), so nothing may lower it as the built-in: see
      IsBuiltinCall. }
    ResolvesToUserRoutine: Boolean;
    { set by uSemantic: Inc / Dec of a typed pointer whose step it has
      already scaled by SizeOf(T), so a second analysis does not scale it
      again (GH #262) }
    IsPointerStepScaled: Boolean;
    InferredArgs: Boolean;  { set by uSemantic: Name's type arguments were
                              inferred, not written }
    constructor Create;
    destructor Destroy; override;
  end;

  TFuncCallExpr = class(TASTExpr)
  public
    Name:         string;
    Args:         TObjectList;  { owned TASTExpr items }
    QualifierUnit: string;      { set by the parser -- the unit of a qualified
                                  call 'Unit.Func(..)'; only that unit's
                                  routines are candidates }
    [Unretained] ResolvedDecl: TObject;      { TMethodDecl — not owned; set by uSemantic }
    { set by uSemantic: the call names a routine declared inside another
      routine (a nested routine).  It is always a direct call to that
      declaration, even when the name is also a built-in's (Length, Copy,
      SetLength, ...), so nothing may lower it as the built-in: see
      IsBuiltinCall. }
    ResolvesToUserRoutine: Boolean;
    IsImplicitSelfMethod: Boolean; { set by uSemantic — call is on Self }
    IsIndirectCall:       Boolean; { set by uSemantic — Name resolves to a
                                     variable of procedural type; codegen
                                     loads the function pointer and calls
                                     through it. ResolvedProcType holds
                                     the signature. }
    IndirectCallIsGlobal: Boolean; { set by uSemantic — when IsIndirectCall,
                                     True if the holding variable is a
                                     program-level global. }
    [Unretained] ResolvedProcType: TObject;     { TProceduralTypeDesc — not owned;
                                     valid when IsIndirectCall }
    IsBuiltinHasClassAttr: Boolean; { set by uSemantic — HasClassAttribute builtin }
    HasClassAttrClass:     string;  { class name for arg 1 (class being queried) }
    HasClassAttrAttr:      string;  { attribute class name for arg 2 }
    AttrRTTIBuiltin:       string;  { set by uSemantic — one of the attribute-RTTI
                                      builtins: 'GetClassAttribute',
                                      'HasMethodAttribute', 'GetMethodAttribute',
                                      'MethodAttributeCount',
                                      'GetMethodAttributeAt'.  '' = not one.
                                      Codegen lowers to a call of the runtime
                                      helper '_<name>'. }
    IsProcFieldCall:       Boolean; { set by uSemantic — unqualified Name is a
                                      procedural-typed field of the current class
                                      (implicit Self.Field), used as an expression }
    [Unretained] ProcFieldInfo: TFieldInfo; { not owned — the procedural field, when IsProcFieldCall }
    IsIntfConversion:      Boolean; { set by uSemantic — IFoo(X), a checked
                                      conversion to an interface; the slot
                                      unwrap replaces the node by X }
    InferredArgs:          Boolean; { set by uSemantic: Name's type arguments
                                      were inferred, not written }
    IsTypeCast:            Boolean; { set by uSemantic — Name(X) with Name
                                      a type: a value cast.  The backends
                                      read it rather than re-resolving
                                      Name, which they cannot for a type
                                      local to a unit's implementation }
    { set by uSemantic: Name(X) inside a method, Name a GETTER-backed
      procedural property -- the TIndirectFuncCallExpr calling the value the
      getter returns; the slot unwrap replaces the node by it }
    LoweredCall: TASTExpr;
    constructor Create;
    destructor Destroy; override;
  end;

  { Call through an arbitrary expression of procedural type: Expr(args).
    Used when the callee is not a simple identifier — e.g. an array element
    (Fns[I]()) or a field access result.  ResolvedProcType is set by uSemantic. }
  TIndirectFuncCallExpr = class(TASTExpr)
  public
    CalleeExpr:      TASTExpr;   { owned — the expression that yields the proc pointer }
    Args:            TObjectList; { owned TASTExpr items }
    [Unretained] ResolvedProcType: TObject;   { TProceduralTypeDesc — not owned; set by uSemantic }
    constructor Create;
    destructor Destroy; override;
  end;

  { Pointer dereference expression: 'PtrExpr^' — result type is BaseType of pointer }
  TDerefExpr = class(TASTExpr)
  public
    Expr: TASTExpr;  { owned — the pointer expression }
    destructor Destroy; override;
  end;

  { Address-of expression: '@Expr' — result type is ^ElemType }
  TAddrOfExpr = class(TASTExpr)
  public
    Expr: TASTExpr;  { owned — the inner expression whose address is taken }
    ResolvedFreeRoutine: TObject;  { TMethodDecl — not owned; populated by
                                    uSemantic when Expr is a bare identifier
                                    naming a standalone routine.  Lets codegen
                                    emit @<MDecl.ResolvedEmitName> instead of
                                    @<source-name>, which matters once routine
                                    names get unit-prefixed. }
    BorrowedStr: Boolean;          { set by uSemantic for @S[I] / @R.S[I]
                                    when the string's slot is borrowed: S is
                                    a const parameter, or R a const record
                                    parameter.  The slot owns no reference,
                                    so the string is not made unique (a copy
                                    would release a reference the slot never
                                    held, and leak the copy); the address is
                                    taken in the string as it is. }
    destructor Destroy; override;
  end;

  TMethodCallStmt = class(TASTStmt)
  public
    ObjectName: string;
    Name:       string;   { method name }
    { Where the member's name is written (0 when unknown), for --emit-xref:
      Line and Col are the whole access's. }
    MemberLine, MemberCol: Int;
    Args:       TObjectList;   { owned TASTExpr items }
    ObjExpr:    TASTExpr;  { owned — when non-nil, receiver is this expression }
    { Set by uSemantic: }
    [Unretained] ResolvedClassType:  TTypeDesc;   { not owned }
    [Unretained] ResolvedMethod:     TObject;     { TMethodDecl — not owned; avoids forward ref }
    { set by uSemantic with an interface dispatch: the method, by its index in
      the interface (its name may be overloaded); -1 otherwise }
    IntfMethod: Int;
    { Set by uSemantic: the method's resolved return type.  A discarded
      aggregate-returning call in statement position still needs the sret
      calling convention, and an owned result must be released — codegen
      reads this to allocate a throwaway buffer and drop what it holds. }
    [Unretained] ResolvedReturnTypeDesc: TTypeDesc;  { not owned; nil for procedures }
    IsImplicitSelf:     Boolean;     { ObjectName is a field of Self }
    [Unretained] ImplicitBaseInfo:   TFieldInfo;  { not owned — the field of Self }
    IsGlobal:           Boolean;     { set by uSemantic — ObjectName is a program-level global }
    IsVarParam:         Boolean;     { set by uSemantic — ObjectName is a var/out parameter }
    IsBuiltinToString:  Boolean;     { set by uSemantic — built-in TObject.ToString virtual dispatch }
    IsConstructorCall:  Boolean;     { set by uSemantic — metaclass-var Create in stmt position }
    IsMetaclassDispatch: Boolean;    { set by uSemantic — receiver is a metaclass var }
    IsStaticCall:       Boolean;     { set by uSemantic — TypeName.StaticMethod(): a static
                                       (class-level) call with NO Self.  Codegen lowers it as a
                                       plain call to the mangled method symbol, no receiver. }
    IsProcFieldCall:    Boolean;     { set by uSemantic — Name is a procedural-typed field of
                                       the receiver, invoked directly (F.Handler;).  Codegen
                                       loads the (Code, Data) pair from the field slot and
                                       dispatches indirectly instead of calling a method. }
    [Unretained] ProcFieldInfo:      TFieldInfo;  { not owned — the procedural field, when IsProcFieldCall }
    [Unretained] ResolvedProcType:   TObject;     { TProceduralTypeDesc — not owned; the field's signature }
    { set by uSemantic: a call through a GETTER-backed procedural property
      (Obj.OnEvent(X) with read GetOnEvent), lowered to the TExprCallStmt
      that calls the value the getter returns.  Codegen emits it in place of
      this node; nil otherwise. }
    LoweredCall: TASTStmt;
    constructor Create;
    destructor Destroy; override;
  end;

  { Static dispatch to the parent class's method: 'inherited MethodName(args)'.
    Legal only inside a method body; resolved by uSemantic using the enclosing
    class's parent chain. }
  TInheritedCallStmt = class(TASTStmt)
  public
    Name:               string;        { parent method name to call }
    Args:               TObjectList;   { owned TASTExpr items }
    { Set by uSemantic: }
    [Unretained] ResolvedParentType: TObject;       { TRecordTypeDesc — not owned }
    [Unretained] ResolvedMethod:     TObject;       { TMethodDecl — not owned }
    constructor Create;
    destructor Destroy; override;
  end;

  { ------------------------------------------------------------------ }
  {  Declarations                                                       }
  { ------------------------------------------------------------------ }

  { Constant declaration: const Name = Value; or const Name: Type = Value;
    or const Name: array[IndexType] of ElemType = (v0, v1, ...).
    Also carries a variable initialiser (var G: T = value) — see
    TVarDecl.InitConst — which is why it is declared ahead of TVarDecl. }
  { How an element of an array constant was written (TConstDecl.ArrayElements),
    since a name B1, a string 'B1' and a folded value are the same text. }
const
  cekFolded = 0;   { a value, checked against the element type }
  cekName = 1;     { a constant's name }
  cekString = 2;   { a string literal }
  cekNumber = 3;   { an integer or real literal }

type
  TConstDecl = class(TASTNode)
  public
    Name:           string;
    { set by uSemantic: a type's member constant already registered, early,
      for the types that name it in their bounds }
    MemberRegistered: Boolean;
    TypeName:       string;   { non-empty when a type annotation was written }
    IntVal:         Int64;    { used when kind = integer (bit pattern when IsUInt64) }
    IsUInt64:       Boolean;  { value exceeded High(Int64): IntVal is the UInt64 bit pattern }
    StrVal:         string;   { used when IsString = True or IsFloat = True (raw text) }
    IsString:       Boolean;
    IsFloat:        Boolean;  { set when the rhs is a float literal }
    ConstParts:     TStringList; { non-nil when const expr has ident refs;
                                   Objects[i] = nil → string literal,
                                   Objects[i] <> nil → ident reference }
    { Array-typed constants — set when TypeName starts with 'array' }
    IsArrayConst:   Boolean;
    ArrayIndexType: string;   { enum type name used as index, e.g. 'TWeather' }
    ArrayElemType:  string;   { element type name, e.g. 'string', 'Integer' }
    [Unretained] ArrayElemDesc: TTypeDesc;  { set by uSemantic: that type }
    ArrayElements:  TStringList; { ordered list of raw element values (strings or int literals);
                                   Objects[i] says how it was written, one of
                                   the cek constants, until semantic folds it }
    ArrayIsRangeIndexed: Boolean; { True when index is Low..High integer range }
    ArrayLowBound:  Int;
    ArrayHighBound: Int;
    { True when the declaration was written 'array of T' with no explicit
      bounds, so the parser derived 0..Count-1 from the value list.  Set by
      the EMBED path, where the length is the embedded file's size.  Recorded
      rather than inferred because the bounds themselves are indistinguishable
      from a hand-written 0..N-1 once filled in. }
    ArrayBoundsFromValue: Boolean;
    { Multi-dimensional range-indexed const arrays.  When the declaration is
      array[L0..H0, L1..H1, ...] of T (comma form) or the equivalent nested
      array[L0..H0] of array[L1..H1] of T, each dimension's bounds are pushed
      onto these parallel lists (one entry per dimension, integer text).  When
      non-nil and Count > 1 the constant is multi-dimensional; ArrayElements
      holds the values flattened in row-major order.  Count <= 1 (or nil) means
      single-dimension — ArrayLowBound/ArrayHighBound are authoritative. }
    ArrayDimLows:   TStringList;
    ArrayDimHighs:  TStringList;
    { Integer constant expression in the value position — non-nil when the RHS
      is a compile-time arithmetic/bitwise expression with operator precedence
      and/or parentheses (e.g. '2 + 3 * 4', '(1 shl 8) or 7', 'BASE * 2').
      Stored as a normal expression AST so precedence and grouping are encoded
      structurally; the semantic pass folds it to CD.IntVal via EvalConstIntExpr
      (resolving any named-constant references after all consts are declared). }
    IntValueExpr:   TASTExpr;
    { nil, or parallel to ArrayElements: the expression of an element that is
      not a lone literal or name.  Semantic folds it into ArrayElements[i] and
      then drops the list. }
    ArrayElementExprs: TObjectList;
    { Member visibility, for a const declared inside a class or record body.
      Set by the parser from the enclosing visibility section; mvPublic for a
      unit- or block-level const (which has no owning type and is therefore
      never visibility-checked).  Read by uSemantic when registering the const
      so that private/strict-private are ENFORCED — before this existed the
      visibility keyword was discarded at parse time and a `private const` was
      readable from anywhere (GH #175 Stage 0). }
    Visibility: TMemberVisibility;
    { Set-valued constant — set when the RHS is a set literal '[a, b, ...]'.
      SetElements holds the member identifier names (empty for '[]').
      Semantic resolves each to its enum ordinal, ORs (1 shl ord) into IntVal
      (the bitmask), and gives the symbol a tySet type — either CD.TypeName's
      declared set type or the set type inferred from the members' enum. }
    IsSet:       Boolean;
    SetElements: TStringList;   { non-nil when IsSet; member ident names }
    { JUMBO (>64-member) set constant: the bitmap as one decimal byte value per
      bitmap byte (RawByteSize entries).  Set by uSemantic when IsSet and the
      set type is jumbo, because the bitmask no longer fits in IntVal (Int64).
      Nil for small sets (which keep using IntVal). }
    ConstSetBytes: TStringList;
    { Canonical data label for an array const, set by uSemantic.  Mangled
      to a unique symbol so identically-named consts in different scopes (and
      RTL-internal consts) do not collide at link time.  Empty for non-array
      consts. }
    ResolvedEmitName: string;
    { The array const's RESOLVED type as a type spelling the importer can
      rebuild -- 'array[0..2] of Integer', nested for a multi-dimensional
      const -- set by uSemantic.  Every index form (range, enum, Boolean,
      named type, EMBED) is reduced to its ordinal bounds here, so the .bif
      carries one shape.  Empty for non-array consts. }
    ResolvedArrayType: string;
    { The type of a folded set constant copied into a closure
      (uSemantic.InheritEnclosingConsts), whose SetElements are ordinals: its
      name may mean another type there.  Nil otherwise. }
    [Unretained] FoldedSetType: TTypeDesc;
    { Canonical, mangled data label for a JUMBO set const's byte blob
      (mirrors ResolvedEmitName for array consts). Empty otherwise. }
    ResolvedSetEmitName: string;
    { True when this const is declared in a unit's INTERFACE section (or is a
      class/record const, which is always cross-unit visible).  Its backing
      data label (ResolvedEmitName/ResolvedSetEmitName) is then referenced from
      other separately-compiled .o files and must be emitted with .globl/
      export — set by uSemantic. }
    IsExportedConst: Boolean;
    { Record aggregate value, (Field: value; ...), set by the parser for a
      record constant or a record variable initialiser.  Items holds one
      carrier TConstDecl per named field, in source order, its Name the field
      name.  A carrier's value is a nested record aggregate (IsRecordConst),
      a parenthesised value list for an array field (IsValueList, Items the
      elements, unnamed) or a scalar parsed by ParseConstValue. }
    IsRecordConst: Boolean;
    IsValueList: Boolean;
    Items: TObjectList;       { owned TConstDecl carriers; nil otherwise }
    { The folded record image, set by uSemantic: one entry per initialised
      scalar, ascending by offset, as '<offset> <kind> <value>'.  Kind is
      b/h/w/q (1/2/4/8-byte integer), f (Float32), d (Float64) or s (a string
      literal, the value its text).  Unlisted bytes are zero.  Codegen emits
      the data from it. }
    RecordImage: TStringList;
    destructor Destroy; override;
  end;

  TVarDecl = class(TASTNode)
  public
    IsBlockScoped: Boolean;     { set by uParser — declared by a block-scoped
                                  'var' STATEMENT (TVarDeclStmt), not a decl
                                  section; scoped to its enclosing block }
    Names:        TStringList;  { owned — one or more names: x, y: Integer }
    TypeName:     string;
    [Unretained] ResolvedType: TTypeDesc;    { set by uSemantic; nil until analysed }
    Attributes:   TStringList;  { owned — raw attribute names as written in
                                  source, e.g. 'Weak', 'SomeOther'; the
                                  Attribute suffix (if present) is preserved
                                  verbatim — normalisation happens in
                                  semantic analysis. }
    IsWeak:       Boolean;      { set by uSemantic when [Weak] is resolved
                                  on this declaration.  Codegen keys off
                                  this instead of walking Attributes. }
    IsUnretained: Boolean;      { set by uSemantic when [Unretained] is resolved.
                                  Non-owning reference, no ARC and no weak
                                  registry.  See TFieldInfo.IsUnretained. }
    IsGlobal:     Boolean;      { set by uSemantic when this is a program-level global variable }
    IsThreadVar:  Boolean;      { set by parser when declared in a threadvar section }
    { set by the parser for a record constant, const C: TRec = (F: v; ...),
      which is lowered to this read-only, initialised variable: it has the
      storage of a variable and the write rules of a constant }
    IsTypedConst: Boolean;
    InitConst:    TConstDecl;   { owned — optional initialiser for an initialised
                                  variable (var G: T = value).  nil when the
                                  declaration has no initialiser.  Reuses the
                                  const value/fold/data-emit pipeline; semantic
                                  type-checks it against ResolvedType and (for
                                  aggregates) mints InitConst.ResolvedEmitName. }
    constructor Create;
    destructor Destroy; override;
  end;

  { ------------------------------------------------------------------ }
  {  Type section                                                       }
  { ------------------------------------------------------------------ }

  { Abstract base for type definitions. }
  TASTTypeDef = class(TASTNode);

  { Type alias / pointer-type alias: type PFoo = ^TFoo; or type TMyInt = Integer;
    TypeName holds the right-hand side as parsed by ParseTypeName, e.g. '^TFoo'. }
  TTypeAliasDef = class(TASTTypeDef)
  public
    TypeName: string;
    { When the RHS was a named integer subrange (type TIdx = lo..hi;) the alias
      target is the narrowest fitting standard integer type (in TypeName), but
      the original lo..hi bounds are retained here as compile-time metadata so
      the array-index resolver can fold array[TIdx] -> array[lo..hi].  The value
      still behaves as its underlying int (unchecked); only the bounds are kept. }
    IsSubrange: Boolean;
    SubrangeLow: Int64;
    SubrangeHigh: Int64;
    { An ENUM-member subrange (type TSub = zwei..drei;) can't know its bounds'
      ordinals at parse time — store the member NAMES here (both empty for the
      integer form).  The semantic pass resolves them to ordinals + the enum
      base, then fills IsSubrange/SubrangeLow/SubrangeHigh (GH #182). }
    SubrangeLowName: string;
    SubrangeHighName: string;
  end;

  { Set type definition: type TOptions = set of TEnum; }
  TSetTypeDef = class(TASTTypeDef)
  public
    BaseTypeName: string;  { element type name — must resolve to an enum }
  end;

  { Enum type definition: type TDir = (dNorth, dSouth, dEast, dWest);
    or with explicit ordinals: type TCode = (Idle=10, Running=20, Done=30);
    Members holds the member names; Members.Objects[I] carries the ordinal
    value as Pointer(PtrUInt(Value)).  When no explicit value is given for a
    member the parser assigns previous+1 (auto-increment), matching Delphi/FPC. }
  TEnumTypeDef = class(TASTTypeDef)
  public
    Members: TStringList;  { owned — ordered member names; Objects[I] = ordinal }
    { owned — the display name of each member, parallel to Members, '' where
      a member has none (its own name is then its name).  Given only in the
      enum ... end form: dOk = ('OK') (ADR-0143). }
    DisplayNames: TStringList;
    { Its place among the types of its unit in the source, set for the unit
      interface: of two enumerations with a member of one name the later is
      meant. }
    Place: Int;
    constructor Create;
    destructor Destroy; override;
    procedure AddMember(const AName: string; AValue: Int);
    function OrdinalAt(AIndex: Int): Int;
    { The display name of the member at AIndex; '' when it has none. }
    function DisplayNameAt(AIndex: Int): string;
    procedure SetDisplayName(AIndex: Int; const AName: string);
  end;

  TFieldDecl = class(TASTNode)
  public
    Names:        TStringList;  { owned — e.g. X, Y: Integer }
    TypeName:     string;
    [Unretained] ResolvedType: TTypeDesc;    { set by uSemantic }
    Attributes:   TStringList;  { owned — see TVarDecl.Attributes. }
    IsWeak:       Boolean;      { set by uSemantic when [Weak] is resolved. }
    IsUnretained: Boolean;      { set by uSemantic when [Unretained] is resolved. }
    Added: Boolean;             { set by uSemantic: the record's descriptor has
                                  these fields.  They are added one by one, and
                                  a size asked for in between adds the rest. }
    IsClassVar:   Boolean;      { set by uParser — declared `static var` (a.k.a.
                                  class variable): one shared storage slot for the
                                  whole type, not a per-instance field.  Lowered to
                                  a global slot by uSemantic; never gets an instance
                                  offset. }
    ClassVarEmitName: string;   { set by uSemantic for an IsClassVar field — the
                                  mangled global data-label (CurrentUnitPrefix +
                                  MemberSymName(Class, Name)).  Single source of truth so
                                  BOTH backends emit the slot under the exact label
                                  the read/write sites use, without re-deriving the
                                  unit prefix. }
    Visibility:   TMemberVisibility; { set by uParser from the enclosing visibility
                                       section; default mvPublic.  Enforced by
                                       uSemantic's member-access checks. }
    constructor Create;
    destructor Destroy; override;
  end;

  TRecordTypeDef = class(TASTTypeDef)
  public
    Fields:     TObjectList;  { owned TFieldDecl }
    Methods:    TObjectList;  { owned TMethodDecl }
    ConstDecls: TObjectList;  { owned TConstDecl — record-level constants (static const) }
    { Types declared inside the record body — `type TInner = ...` (GH #175).
      Owned TTypeDecl.  The enclosing record is a NAMESPACE for these: each
      is registered under its qualified name (TOuter.TInner) and obeys the
      visibility section it was declared in. }
    NestedTypeDecls: TObjectList;
    Properties: TObjectList;  { owned TPropertyDecl — record properties
                                (Delphi/FPC advanced records) }
    IsPacked: Boolean;      { True iff declared `packed record` — disables
                              field alignment padding and tail padding;
                              ARC-managed fields (string/class/intf) still
                              retain 8-byte storage alignment }
    constructor Create;
    destructor Destroy; override;
  end;

  { Procedural type definition: type T = function(...): X;  or
                                 type T = procedure(...);
    Three flavours (see docs/anonymous-methods-design.adoc):
      bare procedural pointer          — 8-byte code pointer;
      'of object' method pointer      — 16-byte (Code, Self) fat value;
      'reference to' anonymous method — 16-byte (Code, Env) fat value whose
        Data half is an ARC-managed environment record (nil for capture-free
        closures and coerced plain routines). }
  TProceduralTypeDef = class(TASTTypeDef)
  public
    Params:         TObjectList;  { owned TMethodParam }
    ReturnTypeName: string;       { '' = procedure, non-empty = function }
    IsFunction:     Boolean;
    IsMethodPtr:    Boolean;       { True iff declared with the 'of object'
                                     suffix.  Method-pointer values carry a
                                     16-byte (Code, Data) pair instead of a
                                     bare code pointer. }
    IsReference:    Boolean;       { True iff declared with the 'reference to'
                                     prefix.  Mutually exclusive with
                                     IsMethodPtr. }
    CallingConv:    string;        { 'cdecl' when the directive follows the
                                     signature, '' for the Blaise convention.
                                     Part of the type: a value of the other
                                     convention does not convert to it. }
    constructor Create;
    destructor Destroy; override;
  end;

  TBlock = class(TASTNode)
  public
    TypeDecls:  TObjectList;  { owned TTypeDecl }
    ConstDecls: TObjectList;  { owned TConstDecl }
    Decls:      TObjectList;  { owned TVarDecl }
    ProcDecls:  TObjectList;  { owned TMethodDecl — standalone procs/funcs }
    Stmts:      TObjectList;  { owned TASTStmt }
    constructor Create;
    destructor Destroy; override;
  end;

  { One attribute application '[Name]' or '[Name(args)]' captured together
    with its constructor arguments, so custom attributes can be reified into
    typeinfo.  The parallel name-only Attributes: TStringList remains the
    source for name-driven compiler behaviour ([Weak], BIF export); this node
    additionally carries the argument expressions and the semantic products
    needed by codegen: the resolved attribute class and the synthesised
    parameterless factory function ('thunk') whose body constructs the
    attribute instance with the literal arguments baked in.  Typeinfo attrs
    tables store (attr typeinfo ptr, thunk ptr) pairs; the runtime reifies an
    attribute by calling the thunk. }
  TAttributeUse = class(TASTNode)
  public
    Name: string;          { as written, e.g. 'TestCase' or 'Threaded' }
    Args: TObjectList;     { owned TASTExpr — constructor arguments }
    ResolvedClassName: string;   { set by uSemantic — resolved attribute class
                                   (suffix convention applied), e.g.
                                   'TestCaseAttribute'; '' when the name is not
                                   a TCustomAttribute class ([Weak] etc.) }
    [Unretained] ResolvedClassType: TTypeDesc; { not owned; set by uSemantic --
                                   the class ResolvedClassName names }
    [Unretained] ThunkDecl: TObject; { TMethodDecl — not owned; the synthesised
                                   factory function appended to the enclosing
                                   block's ProcDecls by uSemantic.  Codegen
                                   references it by ResolvedEmitName in the
                                   typeinfo attrs tables. }
    constructor Create;
    destructor Destroy; override;
  end;

  TMethodParam = class(TASTNode)
  public
    ParamName:    string;
    TypeName:     string;      { element type name when IsOpenArray = True }
    IsVarParam:   Boolean;    { True = passed by reference ('var' or 'out' keyword) }
    IsConstParam: Boolean;    { True = 'const' keyword present }
    IsOutParam:   Boolean;    { True = 'out' keyword (write-only by-reference); IsVarParam is also True }
    IsOpenArray:  Boolean;    { True = 'array of T'; TypeName is the element type }
    [Unretained] ResolvedType: TTypeDesc;  { set by uSemantic — TOpenArrayTypeDesc when IsOpenArray }
    DefaultValue: TASTExpr;   { owned — non-nil when the param has a default value
                                ('= expr' after the type); restricted to literal forms
                                (int/float/string/nil) and named-constant idents. }
    HasDefault:   Boolean;    { set when this param has a default value but the value
                                AST itself is unavailable — e.g. a method imported
                                from a cached .bif, which records only that a default
                                exists (so MinArity/overload resolution accept fewer
                                args) without serialising the default expression. }
    destructor Destroy; override;
  end;

  TMethodDecl = class(TASTNode)
  public
    Name:               string;      { method name }
    OwnerTypeName:      string;      { set by uSemantic — class that defines this method }
    Params:             TObjectList; { owned TMethodParam }
    ReturnTypeName:     string;      { empty = procedure }
    [Unretained] ResolvedReturnType: TTypeDesc;   { set by uSemantic; nil = procedure }
    Body:               TBlock;      { owned unless OwnBody = False }
    OwnBody:            Boolean;     { False for cloned generic method stubs that share the body }
    IsVirtual:          Boolean;     { declared with 'virtual' directive }
    IsOverride:         Boolean;     { declared with 'override' directive }
    IsAbstract:         Boolean;     { declared with 'abstract' directive; implies virtual }
    IsOverload:         Boolean;     { declared with 'overload' directive }
    IsPublished:        Boolean;     { declared inside a 'published' visibility
                                       section of a class.  Used by codegen to
                                       emit an entry in the published-method
                                       table, which TObject.MethodAddress
                                       walks at runtime. }
    ResolvedEmitName:    string;      { set by uSemantic — mangled symbol name;
                                       empty string means use Name verbatim }
    OwningUnit:         string;      { name of the unit that exported this routine;
                                       empty for program-scope.  Set by uSemantic;
                                       consumed by codegen for cross-unit references. }
    VisibilityUnit:     string;      { unit that DECLARED this method, for the
                                       member-visibility check.  Normally the same
                                       as OwningUnit, but they diverge for a
                                       generic instance: OwningUnit there is the
                                       ANALYSING compilation (every unit that
                                       touches TFoo<Bar> materialises it, and they
                                       must agree on one bare symbol — BUG-004),
                                       whereas visibility must be judged against
                                       the unit that wrote the template.  Empty =
                                       fall back to OwningUnit. }
    IsExternal:         Boolean;     { declared with 'external' directive — no body }
    IsVarArgs:          Boolean;     { declared 'varargs' — a C variadic external:
                                       call sites may pass extra arguments after the
                                       declared (fixed) parameters.  Only valid
                                       together with 'external' (enforced by
                                       uSemantic); the backends apply the platform's
                                       variadic calling convention past the
                                       fixed/variadic boundary. }
    ExternalName:       string;      { C symbol name from 'external name ''c_foo'''; empty = use Pascal name }
    ExternalLib:        string;      { library from 'external ''c'' name ''malloc'''; bare name, link layer expands per platform. Also recorded unit-level in LinkLibs. }
    NoStackFrame:       Boolean;     { declared 'nostackframe' — body is an asm
                                       block that owns the whole frame; codegen
                                       emits no compiler prologue/epilogue }
    IsRecordMethod:     Boolean;     { set by uSemantic — owner type is a record (not a class) }
    IsStatic:           Boolean;     { set by uParser — declared `static` (class method):
                                       no implicit Self; type-associated dispatch.
                                       Distinct from VTableSlot's "static dispatch"
                                       (= non-virtual); a static method also never
                                       receives a Self pointer. }
    IsConstructor:      Boolean;     { set by uParser — declared `constructor`.
                                       A constructor is what is DECLARED one,
                                       whatever its name: a static factory
                                       named Create* is a plain static method,
                                       and `constructor Init` constructs. }
    IsOperator:         Boolean;     { set by uParser — declared `class operator`.
                                       An operator method IS a static method
                                       (IsStatic is set too), so mangling, .bif
                                       and codegen treat it as one; the flag only
                                       marks it as a candidate for operator
                                       resolution in AnalyseBinaryExpr. }
    OperatorKind:       TOperatorKind; { okNone unless IsOperator }
    UnavailableReason:  string;      { set by uSemantic -- non-empty when this
                                       generic-instance routine cannot be used
                                       for its type arguments: its body needs an
                                       operator the argument lacks (TList<TRec>
                                       .IndexOf with no Equal on TRec), or it
                                       calls a routine that does.  A call from
                                       outside generic bodies is then an error
                                       naming the reason. }
    VTableSlot:         Int;     { -1 = static; >=0 = vtable index (set by uSemantic) }
    TypeParams:         TStringList; { non-nil = generic function template; owns param names }
    TypeParamConstraints: TStringList; { parallel to TypeParams; '' = unconstrained,
                                         'class', 'record', or a concrete type name }
    OwnerTypeParams:    TStringList; { non-nil = generic owner: 'T' in TList<T>.Add }
    IsUnitSection:      Boolean;     { set by uSemantic — the hidden procedure a unit's
                                       initialization or finalization section was lowered
                                       into (LowerUnitSection) }
    IsInlineCandidate:  Boolean;     { set by uSemantic — body is small, leaf-only, primitive
                                       params and locals, no try/loops/raise/nested defs.
                                       Codegen may inline calls to this function at the call
                                       site instead of emitting a real call instruction. }
    { Nested procedures (procedure declared inside another procedure's var block):
      CapturedVars lists the names of outer-scope variables that this nested
      proc reads or writes (set by uSemantic).  Codegen passes each as an
      implicit leading 'var' (by-pointer) parameter so the nested function can
      share the outer variable's storage.  EnclosingDecl points to the directly
      enclosing standalone proc/function (nil for top-level decls). }
    CapturedVars:  TStringList; { owned; nil when no captures }
    [Unretained] EnclosingDecl: TMethodDecl; { not owned — enclosing standalone proc, or nil }
    { Anonymous-method capture (Phase 2, docs/anonymous-methods-design.adoc):
      captured enclosing locals/params are promoted into ONE heap-allocated,
      ARC-managed environment record per enclosing frame.  All three fields
      are semantic-pass outputs (never serialised to .bif).
      On the ENCLOSING routine: EnvCaptured is the union of names its
      literals capture — the fields of the env record the frame allocates.
      On a lifted THUNK (IsAnonThunk): EnvCaptured is the names the body
      reads through the hidden '__env.' first parameter. }
    EnvCaptured: TStringList;      { owned; nil = no env involvement }
    { On a lifted THUNK: the counters of the counted for loops enclosing
      the literal, which its body may not write either.  Owned; nil = none. }
    ForCounterNames: TStringList;
    { On a lifted THUNK: the names visible at the literal that stand for
      a hidden slot (TSymbol.StorageName: an 'on E:' variable that shadows
      another), without those the literal declares itself, and in
      AnonRenameSlots the slot each stands for; its capture walk and body
      read the slot.  Both owned; nil = none. }
    AnonRenames: TStringList;
    AnonRenameSlots: TStringList;
    { On a lifted THUNK: the enclosing routines' const parameters visible
      at the literal, which stay read-only in its body when captured
      (ADR-0150).  Owned; nil = none. }
    ConstParamNames: TStringList;
    [Unretained] EnvType: TObject; { TRecordTypeDesc — synthetic env record,
                                     table-owned; nil when EnvCaptured = nil }
    IsAnonThunk: Boolean;          { set by uSemantic — lifted '__closure.<n>'
                                     thunk; env arrives as hidden first param }
    WantsWeakSelf: Boolean;        { set by uSemantic on the THUNK — the
                                     literal carried a '[Weak Self]' capture
                                     list (Phase 5): the shared env's Self
                                     field is weak }
    AnonViewUnit: string;          { set by uSemantic on a THUNK lifted inside
                                     a generic instantiation's body: the unit
                                     declaring the generic, and the instance
                                     (AnonViewInst).  DrainPendingAnonDecls
                                     analyses the thunk in that generic view,
                                     as the instance's own methods are; ''
                                     outside a generic. }
    AnonViewInst: string;
    AnonTypeNames: TStringList;    { set by uSemantic on a THUNK: the names of
                                     the types in scope where it was lifted
                                     that its module does not declare -- the
                                     enclosing routines' types, a generic
                                     body's type parameters -- and the types
                                     themselves in AnonTypes (a non-owning
                                     list of TTypeDesc).
                                     DrainPendingAnonDecls binds them again
                                     around the body. }
    AnonTypes: TObjectList;
    [Unretained] RecordMethodHost: TObject; { TMethodDecl — not owned; set by
                                     uSemantic on a THUNK lifted from a RECORD
                                     method: that method.  The thunk may use
                                     its locals and params, never Self (the
                                     caller's record, which it could outlive) }
    [Unretained] RecordSelfType: TObject; { TRecordTypeDesc — not owned; that
                                     method's record type, the implicit-Self
                                     context the thunk body is analysed in }
    [Unretained] StaticOwnerType: TObject; { TRecordTypeDesc — not owned; set
                                     by uSemantic on a THUNK lifted from a
                                     STATIC method (or a nested routine or
                                     literal of one): that method's type, whose
                                     static members the body names bare, as
                                     the method itself may.  No Self. }
    { A nested routine's own part of its symbol, after its enclosing
      routine's and an underscore: its Name, or Name plus '$' and its
      parameter signature for an overload, so two overloads of one nested
      name get distinct symbols (GH #274).  Set by uSemantic; '' means
      Name. }
    NestedEmitName: string;
    IsRoutineAdapter: Boolean;     { set by uSemantic — the literal (and its
                                     THUNK) is the forwarding adapter built
                                     for '@Routine' into a 'reference to'
                                     target: it names only its own params and
                                     a standalone routine, so a method body
                                     does not capture Self for it }
    EnvSlotName: string;           { set by uSemantic on the THUNK — where the
                                     creation site finds the env base in the
                                     ENCLOSING frame: '' = the frame env
                                     ('__envp.'); '__envp_b<i>' = a block-scoped
                                     env (Phase 4) }
    BlockEnvCaptured: TStringList; { owned; nil = none — on the ENCLOSING
                                     routine: names captured from block-scoped
                                     declarations (redirected like EnvCaptured,
                                     but allocated at the block, not the frame) }
    BlockEnvTypes: TObjectList;    { owned list container, NON-owning items
                                     (table-owned TRecordTypeDesc) — one entry
                                     per block env this routine allocates;
                                     index i ↔ slot '__envp_b<i>' }
    IsInline: Boolean;    { set by uParser — 'inline' directive present }
    CallingConv: string;  { set by uParser — 'cdecl' when the directive is written,
                            '' = the Blaise convention (the only other directive) }
    OwningUnit: string;   { set by uSemantic / uSemanticImport — unit that declares this routine }
    IsImplOnly: Boolean;  { set by uSemantic — standalone routine declared only in a unit's
                            implementation section (no interface forward).  Such routines are
                            PRIVATE to the unit; overload resolution must not treat another
                            unit's same-named impl-only routine as a competing candidate. }
    Visibility: TMemberVisibility; { set by uParser from the enclosing visibility section
                                     when this is a class/record method; default mvPublic. }
    AttrUses:   TObjectList; { owned TAttributeUse — attributes applied to this
                               method declaration ('[TestCase(...)] procedure ...').
                               Reified into the typeinfo method-attrs table for
                               published methods. }
    constructor Create;
    destructor Destroy; override;
    { True when this nested routine captured AName as an enclosing routine's
      OPEN-ARRAY parameter: the semantic pass then also captures its
      companion '<AName>.high' slot, and codegen copies the (data, high) pair
      into real local slots at entry so every open-array path reads them
      unchanged.  The nearest enclosing declaration of AName decides. }
    function CapturesOpenArray(const AName: string): Boolean;
    { The PARAMETER a captured name resolves to -- the nearest enclosing
      level that owns AName declares it as a parameter -- or nil when it is
      a local there (or not captured at all).  Tells a nested routine how
      the owner stores it: a var/out param's storage holds the caller's
      address. }
    function CapturedParam(const AName: string): TMethodParam;
  end;

  { Anonymous procedure/function literal as an expression:
      procedure(...) begin ... end   /   function(...): T begin ... end
    (docs/anonymous-methods-design.adoc).  The literal produces a
    'reference to' fat value (Code, Env).  Phase 1 supports CAPTURE-FREE
    literals: uSemantic lifts Decl into the enclosing module's ProcDecls as
    a hidden thunk '__closure.<n>' with a hidden 'AEnv: Pointer' first
    parameter, and the creation site materialises (Code = @thunk,
    Env = nil).  Capture analysis / environment records are Phase 2. }
  TAnonMethodExpr = class(TASTExpr)
  public
    Decl:         TMethodDecl;   { owned — params, return type, Body }
    WeakCaptures: TStringList;   { owned; names in a '[Weak a, b]' capture
                                   list; nil = none.  Parsed now, used from
                                   Phase 5. }
    LiftedName:   string;        { set by uSemantic — source-level name of
                                   the lifted thunk routine }
    [Unretained] LiftedDecl: TObject; { TMethodDecl — not owned; the lifted
                                   thunk appended to the module's ProcDecls
                                   by uSemantic; codegen references it via
                                   ResolvedEmitName }
    IsArrow:      Boolean;       { True for the terse '->' form: params may
                                   be untyped (TypeName = '') and the return
                                   type is unknown until target-typed
                                   inference fills them in (Phase 9a). }
    ArrowExpr:    TASTExpr;      { owned; the single-expression body of an
                                   arrow lambda ('(X) -> X + 1').  Desugared
                                   by uSemantic into 'Result := ArrowExpr'
                                   (function targets) or a call statement
                                   (procedure targets) once the target type
                                   is known.  nil when the arrow used a full
                                   begin..end block (stored in Decl.Body). }
    ValueSlotName: string;       { set by uSemantic — name of the hidden
                                   16-byte local reserved in the enclosing
                                   frame for materialising this literal in
                                   VALUE position (argument passing).  The
                                   native backend builds the fat value there;
                                   the slot's env reference is balanced by
                                   the normal reference-local scope-exit
                                   release.  Semantic product, not
                                   serialised. }
    constructor Create;
    destructor Destroy; override;
  end;

  TMethodCallExpr = class(TASTExpr)
  public
    ObjectName:        string;
    Name:              string;     { method name }
    { Where the member's name is written (0 when unknown), for --emit-xref:
      Line and Col are the whole access's. }
    MemberLine, MemberCol: Int;
    QualifierUnit:     string;     { set by the parser — unit of a qualified
                                     receiver type 'Unit.Type.Method(...)', so a
                                     constructor on a cross-unit same-named type
                                     resolves against that specific unit. }
    Args:              TObjectList; { owned TASTExpr }
    ObjExpr:           TASTExpr;   { owned — receiver expression when ObjectName = '' }
    [Unretained] ResolvedClassType:  TTypeDesc;   { not owned; set by uSemantic }
    [Unretained] ResolvedMethod:     TObject;     { TMethodDecl — not owned }
    { set by uSemantic with an interface dispatch: the method, by its index in
      the interface (its name may be overloaded); -1 otherwise }
    IntfMethod: Int;
    IsConstructorCall:  Boolean;    { set by uSemantic — TypeName.Create(args) }
    IsMetaclassDispatch: Boolean;  { set by uSemantic — receiver is a metaclass var }
    IsStaticCall:       Boolean;    { set by uSemantic — TypeName.StaticMethod(): static
                                      (class-level) call with NO Self; plain call to mangled name }
    IsGlobal:           Boolean;    { set by uSemantic — ObjectName is a program-level global }
    IsVarParam:         Boolean;    { set by uSemantic — ObjectName is a var/out parameter }
    IsBuiltinToString:    Boolean;  { set by uSemantic — built-in TObject.ToString virtual dispatch }
    IsBuiltinInheritsFrom: Boolean; { set by uSemantic — SomeClass.InheritsFrom(OtherClass) }
    IsProcFieldCall:    Boolean;    { set by uSemantic — Name is a procedural-typed field }
    [Unretained] ProcFieldInfo:      TFieldInfo;  { not owned — the procedural field }
    [Unretained] ResolvedProcType:   TObject;     { TProceduralTypeDesc — not owned }
    { set by uSemantic: Recv.Name(X), Name a GETTER-backed procedural
      property -- the TIndirectFuncCallExpr calling the value the getter
      returns; the slot unwrap replaces the node by it }
    LoweredCall: TASTExpr;
    constructor Create;
    destructor Destroy; override;
  end;

  { One property declaration inside a class body. }
  TPropertyDecl = class(TASTNode)
  public
    Name:           string;  { property name }
    TypeName:       string;  { declared type }
    ReadName:       string;  { backing field or getter method; '' = no read accessor }
    WriteName:      string;  { backing field or setter method; '' = read-only }
    IndexParamName: string;  { '' = non-indexed property }
    IndexTypeName: string;  { type name of the index parameter; '' when non-indexed }
    IsDefault:      Boolean; { declared with the `default` directive (Obj[I] sugar) }
    IsStatic:       Boolean; { set by uParser — declared `static`: sugar over a
                               static getter/setter; no implicit Self. }
    Visibility:     TMemberVisibility; { set by uParser from the enclosing visibility
                                         section; default mvPublic. }
  end;

  TClassTypeDef = class(TASTTypeDef)
  public
    ParentName:      string;
    ImplementsNames: TStringList;  { owned — names of implemented interfaces }
    ConstDecls:      TObjectList;  { owned TConstDecl — class-level constants }
    { Types declared inside the class body — `type TInner = ...` (GH #175).
      Owned TTypeDecl.  See TRecordTypeDef.NestedTypeDecls. }
    NestedTypeDecls: TObjectList;
    Fields:          TObjectList;  { owned TFieldDecl }
    Methods:         TObjectList;  { owned TMethodDecl }
    Properties:      TObjectList;  { owned TPropertyDecl }
    Attributes:      TStringList;  { owned — class-level custom attribute names e.g. 'Threaded' }
    AttrUses:        TObjectList;  { owned TAttributeUse — class-level attribute
                                     applications with argument expressions;
                                     parallel to Attributes }
    IsForward:       Boolean;      { True for a forward decl 'TFoo = class;' (no ancestor,
                                     no body) — completed by the full decl later in scope }
    constructor Create;
    destructor Destroy; override;
  end;

  { Generic type template: type TBox<T> = class ... end }
  TGenericTypeDef = class(TASTTypeDef)
  public
    ParamNames:       TStringList;   { owned — type parameter names, e.g. ['T'] or ['K','V'] }
    ParamConstraints: TStringList;   { owned — parallel to ParamNames; '' = unconstrained }
    ClassDef:         TClassTypeDef; { owned — template class body with unresolved param types }
    DefUnitName:      string;        { set by uSemantic/uSemanticImport at registration —
                                       unit (or program) that declares the template; the
                                       Line fields of cloned method bodies refer to THIS
                                       unit's source, so codegen attributes allocation
                                       sites to it }
    constructor Create;
    destructor Destroy; override;
  end;

  { One concrete instantiation of a standalone generic function — stored on TProgram.
    Codegen iterates this list to emit function bodies. }
  TGenericFuncInstance = class
  public
    InstName:   string;       { raw name e.g. 'Identity<Integer>' }
    MethodDecl: TMethodDecl;  { owned — concrete method decl with substituted types }
    DefUnitName: string;      { unit that DECLARES the template; body Line fields
                                refer to that unit's source }
    constructor Create;
    destructor Destroy; override;
  end;

  { A monomorphised generic METHOD instance (method-level <T>): a method that
    declares its own type parameters, instantiated at a call site.  OwnerType
    is the class/record the method belongs to; the instance keeps an implicit
    Self and is emitted as OwnerType_Method_<args>. }
  TGenericMethodInstance = class
  public
    OwnerType:  string;       { the class/record, as TypeKeyName gives it }
    InstName:   string;       { method name with type args, e.g. 'Pick<Integer>' }
    MethodDecl: TMethodDecl;  { owned — concrete method decl with substituted types }
    constructor Create;
    destructor Destroy; override;
  end;

  { One concrete instantiation produced by monomorphization — stored on TProgram.
    Codegen iterates this list to emit typeinfo, vtables, and method bodies. }
  { Common to a generic class, record or interface instance: the instances
    its methods and fields refer to, found or created while it was
    instantiated.  A unit that emits this instance emits them too.  Plain
    pointers, so two instances that refer to each other do not keep each
    other alive. }
  TGenericInstanceBase = class
  public
    Deps: array of Pointer;
    TypeName: string;        { e.g. 'TBox<Integer>'; unused by an interface }
    [Unretained] TypeDesc: TTypeDesc;  { its descriptor, in the symbol table }
    DefUnitName: string;     { unit that DECLARES the template; method-body
                               Line fields refer to that unit's source }
    procedure AddDep(AInst: TGenericInstanceBase);
  end;

  TGenericInstance = class(TGenericInstanceBase)
  public
    ClassDef: TClassTypeDef; { owned — cloned class body with substituted type names }
    constructor Create;
    destructor Destroy; override;
  end;

  TInterfaceTypeDef = class(TASTTypeDef)
  public
    ParentName: string;
    Methods:    TObjectList;  { owned TMethodDecl — forward signatures only }
    Properties: TObjectList;  { owned TPropertyDecl — accessors are interface methods }
    IsForward:  Boolean;      { True for a forward decl 'IFoo = interface;' — completed later in scope }
    constructor Create;
    destructor Destroy; override;
  end;

  { Generic interface template: type IFoo<T> = interface ... end }
  TGenericInterfaceDef = class(TASTTypeDef)
  public
    ParamNames:       TStringList;      { owned — type parameter names, e.g. ['T'] }
    ParamConstraints: TStringList;      { owned — parallel to ParamNames; '' = unconstrained }
    IntfDef:          TInterfaceTypeDef; { owned — template interface body with unresolved param types }
    constructor Create;
    destructor Destroy; override;
  end;

  { Generic record template: type TMyVal<T> = record ... end }
  TGenericRecordDef = class(TASTTypeDef)
  public
    ParamNames:       TStringList;      { owned — type parameter names, e.g. ['T'] }
    ParamConstraints: TStringList;      { owned — parallel to ParamNames; '' = unconstrained }
    RecordDef:        TRecordTypeDef;   { owned — template record body with unresolved param types }
    DefUnitName:      string;           { unit (or '' for the program) that declares the
                                          template — see TGenericTypeDef.DefUnitName }
    constructor Create;
    destructor Destroy; override;
  end;

  { Generic procedural-type template:
      type TGetter<T> = reference to function(): T;
    Also covers plain 'procedure'/'function' and 'of object' forms.  There is
    no instance list: a monomorphised procedural type is pure type metadata
    (a TProceduralTypeDesc in the symbol table) — it emits no code. }
  TGenericProcDef = class(TASTTypeDef)
  public
    ParamNames:       TStringList;         { owned — type parameter names }
    ParamConstraints: TStringList;         { owned — parallel; '' = unconstrained }
    ProcDef:          TProceduralTypeDef;  { owned — template with unresolved param types }
    constructor Create;
    destructor Destroy; override;
  end;

  { One concrete instantiation of a generic record — stored on TProgram.
    Codegen iterates this list to emit method bodies and field cleanup. }
  TGenericRecordInstance = class(TGenericInstanceBase)
  public
    RecordDef: TRecordTypeDef;  { owned — cloned record body with substituted type names }
    constructor Create;
    destructor Destroy; override;
  end;

  { One concrete instantiation of a generic interface — stored on TProgram.
    Codegen iterates this list to emit typeinfo data. }
  TGenericInterfaceInstance = class(TGenericInstanceBase)
  public
    InstName: string;          { e.g. 'IEqualityComparer<Int64>' }
    IntfDef:  TInterfaceTypeDef; { owned — cloned with substituted type names }
    constructor Create;
    destructor Destroy; override;
  end;

  TTypeDecl = class(TASTNode)
  public
    Name: string;
    Def:  TASTTypeDef;  { owned }
    [Unretained] ResolvedDesc: TObject;  { TTypeDesc — set by uSemantic to the
                                           descriptor created for THIS decl.  Lets
                                           codegen emit a unit's own type even when
                                           a same-named type from another used unit
                                           won the flat-table slot (FindType by name
                                           would return the other unit's desc). }
    { Member visibility, for a type declared inside a class or record body
      (GH #175).  Set by the parser from the enclosing visibility section;
      mvPublic for an ordinary unit- or block-level type declaration, which
      has no owning type and is never visibility-checked. }
    Visibility: TMemberVisibility;
    { Its place in the order in which the types of the block are registered:
      that of the source, but for a type an earlier alias needs. }
    Turn: Int;
    { The types of other units that an alias or a set names, and their units;
      nil for none.  The unit interface qualifies them. }
    OtherNames: TStringList;
    OtherUnits: TStringList;
    destructor Destroy; override;
  end;

  { A library this compilation unit must be linked against — collected by the
    parser from every 'external ''lib''' declaration (interface OR
    implementation).  Hoisted to the unit level so an implementation-private
    import still records its link dependency: the private routine stays out of
    the .bif, but the library it needs is serialised via
    TUnitInterface.LinkLibs and propagates to any program that uses the unit.
    LibName is the bare name ('c', 'kernel32') — the link layer expands it per
    platform (-l<name> on ELF, <name>.dll on PE). }
  TLinkLibDecl = class(TASTNode)
  public
    LibName: string;
  end;

  { ------------------------------------------------------------------ }
  {  Block and Program                                                  }
  { ------------------------------------------------------------------ }

  TProgram = class(TASTNode)
  public
    Name:                 string;
    UsedUnits:            TStringList;    { owned }
    Block:                TBlock;         { owned }
    SymbolTable:          TSymbolTable;   { owned after semantic analysis; nil before }
    GenericInstances:       TObjectList;    { owned TGenericInstance — populated by uSemantic }
    GenericFuncInstances:   TObjectList;    { owned TGenericFuncInstance — populated by uSemantic }
    GenericMethodInstances: TObjectList;    { owned TGenericMethodInstance — populated by uSemantic }
    GenericIntfInstances:   TObjectList;    { owned TGenericInterfaceInstance — populated by uSemantic }
    GenericRecordInstances: TObjectList;    { owned TGenericRecordInstance — populated by uSemantic }
    LinkLibs:               TObjectList;    { owned TLinkLibDecl — libraries to link, collected by the parser }
    BoundNames:             TStringList;    { owned; the symbols its external 'lib' routines bind }
    constructor Create;
    destructor Destroy; override;
  end;

  TUnit = class(TASTNode)
  public
    Name:        string;
    SourceFile:  string;       { absolute path of the .pas file this unit was loaded from }
    UsedUnits:     TStringList; { owned — unit names from the interface uses clause }
    ImplUsedUnits: TStringList; { owned — unit names from the implementation
                                  uses clause (loaded but not re-exported) }
    IntfBlock:   TBlock;      { owned — forward decls + type decls }
    ImplBlock:   TBlock;      { owned — full implementations }
    InitStmts:   TObjectList; { owned — statements in the initialization section (may be nil) }
    FinalStmts:  TObjectList; { owned — statements in the finalization section (may be nil) }
    SymbolTable: TSymbolTable; { owned after standalone semantic analysis;
                                 nil when the unit is analysed as part of a
                                 program (program owns the table). }
    GenericInstances:       TObjectList;
    GenericFuncInstances:   TObjectList;
    GenericMethodInstances: TObjectList;
    GenericIntfInstances:   TObjectList;
    GenericRecordInstances: TObjectList;
    LinkLibs:               TObjectList; { owned TLinkLibDecl — libraries to link, collected by the parser }
    BoundNames:             TStringList;    { owned; the symbols its external 'lib' routines bind }
    constructor Create;
    destructor Destroy; override;
  end;

function BinaryOpName(AOp: TBinaryOp): string;
function IsComparisonOp(AOp: TBinaryOp): Boolean;

{ Operator-overloading name mapping.  The operator NAME is a contextual
  identifier recognised only after `class operator`; these two helpers are
  the single source of truth for the reserved set.
    OperatorKindFromName  — 'Add' → okAdd; okNone for an unknown name.
    OperatorKindName      — okAdd → 'Add'; '' for okNone.
    OperatorKindArity     — 2 for binary, 1 for unary/conversion. }
function OperatorKindFromName(const AName: string): TOperatorKind;
function OperatorKindName(AKind: TOperatorKind): string;
function OperatorKindArity(AKind: TOperatorKind): Int;
{ A nested routine's own part of its symbol (TMethodDecl.NestedEmitName,
  or its Name when that is unset) }
function NestedOwnEmitName(ADecl: TMethodDecl): string;
{ The symbol of ANested, declared in the routine whose symbol is AOuter. }
function NestedEmitName(const AOuter: string; ANested: TMethodDecl): string;
function BinaryOpToOperatorKind(AOp: TBinaryOp): TOperatorKind;

{ Deep-clone helpers for generic-instance method body re-analysis.
  Clones structure + raw textual fields (names, type names, operators).
  Resolved* / FieldInfo / IsXxx semantic annotations are NOT copied: each
  instance must re-run semantic analysis to populate them correctly for
  its own concrete type arguments. }
function CloneExpr(AExpr: TASTExpr): TASTExpr;
function CloneStmt(AStmt: TASTStmt): TASTStmt;
function CloneBlock(ABlock: TBlock): TBlock;

{ Granular clone helpers — exposed for uSemanticExport to assemble
  TUnitInterface entries without re-implementing the cloning logic.
  Same deep-copy semantics as CloneBlock: structural + raw textual
  fields are copied, semantic Resolved* annotations are NOT. }
function CloneTypeDecl(ASrc: TTypeDecl): TTypeDecl;
{ Decode one TConstDecl.RecordImage entry, '<offset> <kind> <value>'.  ASize
  is the entry's byte size; AKind its kind letter as a byte. }
procedure DecodeRecordImageEntry(const AEntry: string; out AOffset: Int;
  out AKind: Int; out ASize: Int; out AValue: string);
function CloneConstDecl(ASrc: TConstDecl): TConstDecl;
function CloneMethodDecl(ASrc: TMethodDecl): TMethodDecl;
function CloneMethodParam(ASrc: TMethodParam): TMethodParam;
function CloneTypeDef(ASrc: TASTTypeDef): TASTTypeDef;
function CloneClassTypeDef(ASrc: TClassTypeDef): TClassTypeDef;
function CloneAttributeUse(ASrc: TAttributeUse): TAttributeUse;
function ClonePropertyDecl(ASrc: TPropertyDecl): TPropertyDecl;

{ True when a call statement named Write or WriteLn is the built-in: not a
  method of that name on the implicit Self, a routine the program declares,
  or a call through a procedural value.  Code generation asks this before
  lowering the call as text output. }
function IsBuiltinWrite(ACall: TProcCall): Boolean;

{ True when ACall is a call of the built-in named AName: its name matches
  and it is not a call of a user routine of that name: a nested routine
  (ResolvesToUserRoutine), a method on the implicit Self, or a call through
  a procedural value (BUG-20261128-x86-builtin-replaces-self-method).  Every check that lowers a call as a built-in by
  its name goes through here, so a nested routine named like a built-in is
  never silently replaced by it. }
function IsBuiltinCall(ACall: TFuncCallExpr; const AName: string): Boolean; overload;
function IsBuiltinCall(ACall: TProcCall; const AName: string): Boolean; overload;

const
  { The checked index the semantic pass puts in place of a static or open
    array's index (ADR-0144): __IndexCheck(I, Lo, Hi) for a static array,
    whose bounds are constants, and __IndexCheck(I, High(A)) for an open
    array.  Its value is I; a backend emits it inline, raising a range
    error when I is outside the bounds.  No source can name it. }
  INDEX_CHECK_NAME = '__IndexCheck';

  { The conversion of an array constant to a dynamic array (ADR-0151):
    __ArrayConstCopy(C), typed as the dynamic array.  Its value is a new
    array (refcount 1) holding a copy of C's elements, which the consumer
    owns as it owns a function's result.  No source can name it. }
  ARRAY_CONST_COPY_NAME = '__ArrayConstCopy';

{ AExpr is a conversion the semantic pass made (ARRAY_CONST_COPY_NAME). }
function IsArrayConstCopy(AExpr: TASTExpr): Boolean;

{ AExpr is an index check the semantic pass made (INDEX_CHECK_NAME). }
function IsIndexCheck(AExpr: TASTExpr): Boolean;

function ConstElemMark(AKind: Int64; ALine, ACol: Int): Int64;
function ConstElemKind(ACD: TConstDecl; AIndex: Int): Int;
function ConstElemLine(ACD: TConstDecl; AIndex: Int): Int;
function ConstElemCol(ACD: TConstDecl; AIndex: Int): Int;

{ The narrowest standard integer type that holds the subrange ALow..AHigh. }
function SubrangeBaseName(ALow, AHigh: Int64): string;

implementation

uses
  uRtlNames;

function SubrangeBaseName(ALow, AHigh: Int64): string;
begin
  if ALow >= 0 then
  begin
    if AHigh <= 255 then Exit('Byte');
    if AHigh <= 65535 then Exit('UInt16');
    if AHigh <= 4294967295 then Exit('UInt32');
    Exit('UInt64');
  end;
  { The narrowest signed target is 16-bit: a signed subrange predates Int8,
    and moving it to 8 bits would change existing layouts. }
  if (ALow >= -32768) and (AHigh <= 32767) then Exit('Int16');
  if (ALow >= -2147483648) and (AHigh <= 2147483647) then Exit('Int32');
  Result := 'Int64';
end;

{ The mark of an element of an array constant (TConstDecl.ArrayElements):
  AKind, a cek value, and where the element stands. }
function ConstElemMark(AKind: Int64; ALine, ACol: Int): Int64;
begin
  Result := AKind or (Int64(ALine) shl 2) or (Int64(ACol) shl 34);
end;

function ConstElemKind(ACD: TConstDecl; AIndex: Int): Int;
begin
  Result := Int(Int64(Pointer(ACD.ArrayElements.Objects[AIndex])) and 3);
end;

{ The line and column of element AIndex, else those of the declaration. }
function ConstElemLine(ACD: TConstDecl; AIndex: Int): Int;
begin
  Result := Int((Int64(Pointer(ACD.ArrayElements.Objects[AIndex])) shr 2) and $FFFFFFFF);
  if Result = 0 then
    Result := ACD.Line;
end;

function ConstElemCol(ACD: TConstDecl; AIndex: Int): Int;
begin
  Result := Int(Int64(Pointer(ACD.ArrayElements.Objects[AIndex])) shr 34);
  if Result = 0 then
    Result := ACD.Col;
end;

function BinaryOpName(AOp: TBinaryOp): string;
begin
  case AOp of
    boAdd: Result := '+';
    boSub: Result := '-';
    boMul: Result := '*';
    boSlash: Result := '/';
    boDiv: Result := 'div';
    boMod: Result := 'mod';
    boEQ:  Result := '=';
    boNE:  Result := '<>';
    boLT:  Result := '<';
    boGT:  Result := '>';
    boLE:  Result := '<=';
    boGE:  Result := '>=';
    boAnd: Result := 'and';
    boOr:  Result := 'or';
    boXor: Result := 'xor';
    boIn:  Result := 'in';
    boShl: Result := 'shl';
    boShr: Result := 'shr';
    boSar: Result := 'sar';
  else
    Result := '?';
  end;
end;

function IsComparisonOp(AOp: TBinaryOp): Boolean;
begin
  Result := AOp in [boEQ, boNE, boLT, boGT, boLE, boGE];
end;

function OperatorKindFromName(const AName: string): TOperatorKind;
begin
  if      SameText(AName, 'Add')                then Result := okAdd
  else if SameText(AName, 'Subtract')           then Result := okSubtract
  else if SameText(AName, 'Multiply')           then Result := okMultiply
  else if SameText(AName, 'Divide')             then Result := okDivide
  else if SameText(AName, 'Equal')              then Result := okEqual
  else if SameText(AName, 'NotEqual')           then Result := okNotEqual
  else if SameText(AName, 'LessThan')           then Result := okLessThan
  else if SameText(AName, 'GreaterThan')        then Result := okGreaterThan
  else if SameText(AName, 'LessThanOrEqual')    then Result := okLessThanOrEqual
  else if SameText(AName, 'GreaterThanOrEqual') then Result := okGreaterThanOrEqual
  else if SameText(AName, 'Negative')           then Result := okNegative
  else Result := okNone;
  { okImplicit / okExplicit are deliberately NOT recognised: the enum values
    are reserved for a future release, but `class operator Implicit` must be
    rejected today rather than silently accepted and ignored. }
end;

function OperatorKindName(AKind: TOperatorKind): string;
begin
  case AKind of
    okAdd:                Result := 'Add';
    okSubtract:           Result := 'Subtract';
    okMultiply:           Result := 'Multiply';
    okDivide:             Result := 'Divide';
    okEqual:              Result := 'Equal';
    okNotEqual:           Result := 'NotEqual';
    okLessThan:           Result := 'LessThan';
    okGreaterThan:        Result := 'GreaterThan';
    okLessThanOrEqual:    Result := 'LessThanOrEqual';
    okGreaterThanOrEqual: Result := 'GreaterThanOrEqual';
    okNegative:           Result := 'Negative';
    okImplicit:           Result := 'Implicit';
    okExplicit:           Result := 'Explicit';
  else
    Result := '';
  end;
end;

function OperatorKindArity(AKind: TOperatorKind): Int;
begin
  if AKind in [okNegative, okImplicit, okExplicit] then
    Result := 1
  else
    Result := 2;
end;

function BinaryOpToOperatorKind(AOp: TBinaryOp): TOperatorKind;
begin
  case AOp of
    boAdd:   Result := okAdd;
    boSub:   Result := okSubtract;
    boMul:   Result := okMultiply;
    boSlash: Result := okDivide;
    boEQ:    Result := okEqual;
    boNE:    Result := okNotEqual;
    boLT:    Result := okLessThan;
    boGT:    Result := okGreaterThan;
    boLE:    Result := okLessThanOrEqual;
    boGE:    Result := okGreaterThanOrEqual;
  else
    Result := okNone;
  end;
end;

{ TIfStmt }

destructor TIfStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TCompoundStmt }

constructor TCompoundStmt.Create;
begin
  inherited Create();
  Stmts := TObjectList.Create(True);
end;

destructor TCompoundStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TWhileStmt }

destructor TWhileStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TRepeatStmt }

destructor TRepeatStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TForStmt }

destructor TForStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TForInStmt }

function TForInStmt.WalkBody: TASTStmt;
begin
  if Lowered <> nil then
    Result := Lowered
  else
    Result := Body;
end;

destructor TForInStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TTryFinallyStmt }

destructor TTryFinallyStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TExceptHandlerClause }

destructor TExceptHandlerClause.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TTryExceptStmt }

constructor TTryExceptStmt.Create;
begin
  inherited Create();
  Handlers := TObjectList.Create(True);
end;

destructor TTryExceptStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TRaiseStmt }

destructor TRaiseStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

destructor TExitStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TFieldAccessExpr }

constructor TFieldAccessExpr.Create;
begin
  inherited Create();
  IntfMethod := -1;
end;

destructor TFieldAccessExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TIsExpr }

destructor TIsExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TAsExpr }

destructor TAsExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TSupportsExpr }

destructor TSupportsExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TBinaryExpr }

destructor TBinaryExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TNotExpr }

destructor TNotExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TNegExpr }

destructor TNegExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TAssignment }

destructor TAssignment.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TFieldAssignment }

destructor TFieldAssignment.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TStaticSubscriptAssign }

destructor TStaticSubscriptAssign.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TPointerWriteStmt }

constructor TVarDeclStmt.Create;
begin
  inherited Create();
  DeclOwned := True;
end;

destructor TVarDeclStmt.Destroy;
begin
  if DeclOwned then Decl.Free();
  InitExpr.Free();
  InitAssign.Free();
  inherited Destroy();
end;

destructor TPointerWriteStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TDerefExpr }

destructor TDerefExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

destructor TAddrOfExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

destructor TStringSubscriptExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TArrayLiteralExpr }

constructor TArrayLiteralExpr.Create;
begin
  inherited Create();
  Elements := TObjectList.Create(True);
end;

destructor TArrayLiteralExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

destructor TSetRangeExpr.Destroy;
begin
  { LowExpr/HighExpr released by ARC field cleanup. }
  inherited Destroy();
end;

{ TProcCall }

constructor TProcCall.Create;
begin
  inherited Create();
  Args := TObjectList.Create(True);
end;

destructor TProcCall.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TFuncCallExpr }

constructor TFuncCallExpr.Create;
begin
  inherited Create();
  Args := TObjectList.Create(True);
end;

destructor TFuncCallExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TIndirectFuncCallExpr }

constructor TIndirectFuncCallExpr.Create;
begin
  inherited Create();
  Args := TObjectList.Create(True);
end;

destructor TIndirectFuncCallExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TMethodCallStmt }

constructor TMethodCallStmt.Create;
begin
  inherited Create();
  IntfMethod := -1;
  Args := TObjectList.Create(True);
end;

destructor TMethodCallStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TInheritedCallStmt }

constructor TInheritedCallStmt.Create;
begin
  inherited Create();
  Args := TObjectList.Create(True);
end;

destructor TInheritedCallStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TInheritedCallExpr }

constructor TInheritedCallExpr.Create;
begin
  inherited Create();
  Args := TObjectList.Create(True);
end;

destructor TInheritedCallExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TMethodParam }

destructor TMethodParam.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TVarDecl }

constructor TVarDecl.Create;
begin
  inherited Create();
  Names      := TStringList.Create();
  Attributes := TStringList.Create();
  IsWeak     := False;
end;

destructor TVarDecl.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TFieldDecl }

constructor TFieldDecl.Create;
begin
  inherited Create();
  Names      := TStringList.Create();
  Attributes := TStringList.Create();
  IsWeak       := False;
  IsUnretained := False;
end;

destructor TFieldDecl.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TRecordTypeDef }

constructor TRecordTypeDef.Create;
begin
  inherited Create();
  Fields     := TObjectList.Create(True);
  Methods    := TObjectList.Create(True);
  ConstDecls := TObjectList.Create(True);
  NestedTypeDecls := TObjectList.Create(True);
  Properties := TObjectList.Create(True);
end;

destructor TRecordTypeDef.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TProceduralTypeDef }

constructor TProceduralTypeDef.Create;
begin
  inherited Create();
  Params     := TObjectList.Create(True);
  IsFunction := False;
end;

destructor TProceduralTypeDef.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TAnonMethodExpr }

constructor TAnonMethodExpr.Create;
begin
  inherited Create();
  { Decl is assigned by the parser (or by CloneExpr). }
end;

destructor TAnonMethodExpr.Destroy;
begin
  ArrowExpr.Free();
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TMethodDecl }

constructor TMethodDecl.Create;
begin
  inherited Create();
  Params     := TObjectList.Create(True);
  AttrUses   := TObjectList.Create(True);
  VTableSlot := -1;
  OwnBody    := True;
end;

function TMethodDecl.CapturesOpenArray(const AName: string): Boolean;
begin
  Result := (CapturedVars <> nil) and
            (CapturedVars.IndexOf(AName + '.high') >= 0) and
            (CapturedParam(AName) <> nil) and
            CapturedParam(AName).IsOpenArray;
end;

function TMethodDecl.CapturedParam(const AName: string): TMethodParam;
var
  D: TMethodDecl;
  I, J: Int;
  VD: TVarDecl;
begin
  Result := nil;
  if (CapturedVars = nil) or (CapturedVars.IndexOf(AName) < 0) then
    Exit;
  D := EnclosingDecl;
  while D <> nil do
  begin
    for I := 0 to D.Params.Count - 1 do
      if SameText(TMethodParam(D.Params.Items[I]).ParamName, AName) then
        Exit(TMethodParam(D.Params.Items[I]));
    if D.Body <> nil then
      for I := 0 to D.Body.Decls.Count - 1 do
      begin
        VD := TVarDecl(D.Body.Decls.Items[I]);
        for J := 0 to VD.Names.Count - 1 do
          if SameText(VD.Names.Strings[J], AName) then
            Exit;
      end;
    D := D.EnclosingDecl;
  end;
end;

destructor TMethodDecl.Destroy;
begin
  Params.Free();
  TypeParams.Free();
  TypeParamConstraints.Free();
  OwnerTypeParams.Free();
  CapturedVars.Free();
  EnvCaptured.Free();
  ForCounterNames.Free();
  AnonRenames.Free();
  AnonRenameSlots.Free();
  ConstParamNames.Free();
  BlockEnvCaptured.Free();
  BlockEnvTypes.Free();
  if OwnBody then Body.Free();
  inherited Destroy();
end;

{ TMethodCallExpr }

constructor TMethodCallExpr.Create;
begin
  inherited Create();
  IntfMethod := -1;
  Args := TObjectList.Create(True);
end;

destructor TMethodCallExpr.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TClassTypeDef }

constructor TClassTypeDef.Create;
begin
  inherited Create();
  ImplementsNames := TStringList.Create();
  ConstDecls      := TObjectList.Create(True);
  NestedTypeDecls := TObjectList.Create(True);
  Fields          := TObjectList.Create(True);
  Methods         := TObjectList.Create(True);
  Properties      := TObjectList.Create(True);
  Attributes      := TStringList.Create();
  AttrUses        := TObjectList.Create(True);
end;

destructor TClassTypeDef.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TInterfaceTypeDef }

constructor TInterfaceTypeDef.Create;
begin
  inherited Create();
  Methods := TObjectList.Create(True);
  Properties := TObjectList.Create(True);
end;

destructor TInterfaceTypeDef.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TGenericTypeDef }

constructor TGenericTypeDef.Create;
begin
  inherited Create();
  ParamNames       := TStringList.Create();
  ParamConstraints := TStringList.Create();
  ClassDef         := TClassTypeDef.Create();
end;

destructor TGenericTypeDef.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TGenericInstance }

{ TGenericFuncInstance }

constructor TGenericFuncInstance.Create;
begin
  inherited Create();
end;

destructor TGenericFuncInstance.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

constructor TGenericMethodInstance.Create;
begin
  inherited Create();
end;

destructor TGenericMethodInstance.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TGenericInterfaceDef }

constructor TGenericInterfaceDef.Create;
begin
  inherited Create();
  ParamNames       := TStringList.Create();
  ParamConstraints := TStringList.Create();
  IntfDef          := TInterfaceTypeDef.Create();
end;

destructor TGenericInterfaceDef.Destroy;
begin
  inherited Destroy();
end;

{ TGenericRecordDef }

constructor TGenericRecordDef.Create;
begin
  inherited Create();
  ParamNames       := TStringList.Create();
  ParamConstraints := TStringList.Create();
  RecordDef        := TRecordTypeDef.Create();
end;

destructor TGenericRecordDef.Destroy;
begin
  inherited Destroy();
end;

{ TGenericProcDef }

constructor TGenericProcDef.Create;
begin
  inherited Create();
  ParamNames       := TStringList.Create();
  ParamConstraints := TStringList.Create();
  ProcDef          := nil;
end;

destructor TGenericProcDef.Destroy;
begin
  inherited Destroy();
end;

{ TGenericRecordInstance }

constructor TGenericRecordInstance.Create;
begin
  inherited Create();
  RecordDef := TRecordTypeDef.Create();
end;

destructor TGenericRecordInstance.Destroy;
begin
  inherited Destroy();
end;

{ TGenericInterfaceInstance }

constructor TGenericInterfaceInstance.Create;
begin
  inherited Create();
  IntfDef := TInterfaceTypeDef.Create();
end;

destructor TGenericInterfaceInstance.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TGenericInstance }

constructor TGenericInstance.Create;
begin
  inherited Create();
  ClassDef := TClassTypeDef.Create();
end;

procedure TGenericInstanceBase.AddDep(AInst: TGenericInstanceBase);
var
  I: Int;
begin
  if Pointer(AInst) = Pointer(Self) then Exit;
  for I := 0 to Length(Deps) - 1 do
    if Deps[I] = Pointer(AInst) then Exit;
  SetLength(Deps, Length(Deps) + 1);
  Deps[Length(Deps) - 1] := Pointer(AInst);
end;

destructor TGenericInstance.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TTypeDecl }

destructor TTypeDecl.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TBlock }

constructor TBlock.Create;
begin
  inherited Create();
  TypeDecls  := TObjectList.Create(True);
  ConstDecls := TObjectList.Create(True);
  Decls      := TObjectList.Create(True);
  ProcDecls  := TObjectList.Create(True);
  Stmts      := TObjectList.Create(True);
end;

destructor TBlock.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TAttributeUse }

constructor TAttributeUse.Create;
begin
  inherited Create();
  Args := TObjectList.Create(True);
end;

destructor TAttributeUse.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TEnumTypeDef }

constructor TEnumTypeDef.Create;
begin
  inherited Create();
  Members := TStringList.Create();
  DisplayNames := TStringList.Create();
end;

destructor TEnumTypeDef.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

procedure TEnumTypeDef.AddMember(const AName: string; AValue: Int);
begin
  Members.AddObject(AName, TObject(Pointer(UInt(AValue))));
end;

function TEnumTypeDef.OrdinalAt(AIndex: Int): Int;
begin
  Result := Int(UInt(Pointer(Members.Objects[AIndex])));
end;

function TEnumTypeDef.DisplayNameAt(AIndex: Int): string;
begin
  Result := '';
  if AIndex < DisplayNames.Count then
    Result := DisplayNames.Strings[AIndex];
end;

procedure TEnumTypeDef.SetDisplayName(AIndex: Int; const AName: string);
begin
  while DisplayNames.Count <= AIndex do
    DisplayNames.Add('');
  DisplayNames.Strings[AIndex] := AName;
end;

{ TCaseBranch }

constructor TCaseBranch.Create;
begin
  inherited Create();
  Values := TObjectList.Create(True);
end;

destructor TCaseBranch.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TCaseStmt }

constructor TCaseStmt.Create;
begin
  inherited Create();
  Branches := TObjectList.Create(True);
end;

destructor TCaseStmt.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TProgram }

constructor TProgram.Create;
begin
  inherited Create();
  UsedUnits              := TStringList.Create();
  GenericInstances       := TObjectList.Create(True);
  GenericFuncInstances   := TObjectList.Create(True);
  GenericMethodInstances := TObjectList.Create(True);
  GenericIntfInstances   := TObjectList.Create(True);
  GenericRecordInstances := TObjectList.Create(True);
  LinkLibs               := TObjectList.Create(True);
  BoundNames := TStringList.Create();
end;

destructor TConstDecl.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

destructor TProgram.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ TUnit }

constructor TUnit.Create;
begin
  inherited Create();
  UsedUnits     := TStringList.Create();
  ImplUsedUnits := TStringList.Create();
  IntfBlock  := TBlock.Create();
  ImplBlock  := TBlock.Create();
  InitStmts  := nil;
  FinalStmts := nil;
  GenericInstances       := TObjectList.Create(True);
  GenericFuncInstances   := TObjectList.Create(True);
  GenericMethodInstances := TObjectList.Create(True);
  GenericIntfInstances   := TObjectList.Create(True);
  GenericRecordInstances := TObjectList.Create(True);
  LinkLibs               := TObjectList.Create(True);
  BoundNames := TStringList.Create();
end;

destructor TUnit.Destroy;
begin
  { Owned class fields released by ARC field cleanup. }
  inherited Destroy();
end;

{ ------------------------------------------------------------------ }
{ Deep clone for generic-instance method body re-analysis              }
{ ------------------------------------------------------------------ }

function CloneVarDecl(ASrc: TVarDecl): TVarDecl; forward;
function CloneFieldDecl(ASrc: TFieldDecl): TFieldDecl; forward;
{ CloneTypeDecl, CloneConstDecl, CloneMethodDecl, CloneMethodParam,
  CloneTypeDef are now declared in the interface section. }
function CloneRecordTypeDef(ASrc: TRecordTypeDef): TRecordTypeDef; forward;
function CloneGenericRecordDef(ASrc: TGenericRecordDef): TGenericRecordDef; forward;
function CloneGenericTypeDef(ASrc: TGenericTypeDef): TGenericTypeDef; forward;
function CloneInterfaceTypeDef(ASrc: TInterfaceTypeDef): TInterfaceTypeDef; forward;
function CloneGenericInterfaceDef(ASrc: TGenericInterfaceDef): TGenericInterfaceDef; forward;
function CloneProceduralTypeDef(ASrc: TProceduralTypeDef): TProceduralTypeDef; forward;
function CloneGenericProcDef(ASrc: TGenericProcDef): TGenericProcDef; forward;
function CloneExceptHandler(ASrc: TExceptHandlerClause): TExceptHandlerClause; forward;
function CloneCaseBranch(ASrc: TCaseBranch): TCaseBranch; forward;
function CloneCompound(ASrc: TCompoundStmt): TCompoundStmt; forward;

procedure CopyExprPos(ADst, ASrc: TASTExpr);
begin
  ADst.Line := ASrc.Line;
  ADst.Col  := ASrc.Col;
end;

procedure CopyStmtPos(ADst, ASrc: TASTStmt);
begin
  ADst.Line := ASrc.Line;
  ADst.Col  := ASrc.Col;
end;

function CloneExprList(ASrc: TObjectList): TObjectList;
var
  I: Int;
begin
  Result := TObjectList.Create(True);
  for I := 0 to ASrc.Count - 1 do
    Result.Add(CloneExpr(TASTExpr(ASrc.Items[I])));
end;

function CloneExpr(AExpr: TASTExpr): TASTExpr;
var
  IL:  TIntLiteral;
  FL:  TFloatLiteral;
  SL:  TStringLiteral;
  SS:  TStringSubscriptExpr;
  AL:  TArrayLiteralExpr;
  SRE: TSetRangeExpr;
  IE:  TIdentExpr;
  FA:  TFieldAccessExpr;
  IsE: TIsExpr;
  InhE: TInheritedCallExpr;
  CloneI: Int;
  AsE: TAsExpr;
  SuE: TSupportsExpr;
  BE:  TBinaryExpr;
  NE:  TNotExpr;
  NgE: TNegExpr;
  ICE: TIndirectFuncCallExpr;
  FCE: TFuncCallExpr;
  DE:  TDerefExpr;
  AoE: TAddrOfExpr;
  MCE: TMethodCallExpr;
  AME: TAnonMethodExpr;
  I:   Int;
begin
  if AExpr = nil then
  begin Result := nil; Exit; end;

  if AExpr is TIntLiteral then
  begin
    IL := TIntLiteral.Create();
    IL.Value := TIntLiteral(AExpr).Value;
    IL.IsUInt64 := TIntLiteral(AExpr).IsUInt64;
    Result := IL;
  end
  else if AExpr is TFloatLiteral then
  begin
    FL := TFloatLiteral.Create();
    FL.Value := TFloatLiteral(AExpr).Value;
    Result := FL;
  end
  else if AExpr is TStringLiteral then
  begin
    SL := TStringLiteral.Create();
    SL.Value := TStringLiteral(AExpr).Value;
    Result := SL;
  end
  else if AExpr is TNilLiteral then
  begin
    Result := TNilLiteral.Create();
  end
  else if AExpr is TStringSubscriptExpr then
  begin
    SS := TStringSubscriptExpr.Create();
    SS.StrExpr   := CloneExpr(TStringSubscriptExpr(AExpr).StrExpr);
    SS.IndexExpr := CloneExpr(TStringSubscriptExpr(AExpr).IndexExpr);
    Result := SS;
  end
  else if AExpr is TArrayLiteralExpr then
  begin
    AL := TArrayLiteralExpr.Create();
    for I := 0 to TArrayLiteralExpr(AExpr).Elements.Count - 1 do
      AL.Elements.Add(CloneExpr(TASTExpr(TArrayLiteralExpr(AExpr).Elements.Items[I])));
    AL.IsConstArray := TArrayLiteralExpr(AExpr).IsConstArray;
    Result := AL;
  end
  else if AExpr is TSetRangeExpr then
  begin
    SRE := TSetRangeExpr.Create();
    SRE.LowExpr  := CloneExpr(TSetRangeExpr(AExpr).LowExpr);
    SRE.HighExpr := CloneExpr(TSetRangeExpr(AExpr).HighExpr);
    Result := SRE;
  end
  else if AExpr is TIdentExpr then
  begin
    IE := TIdentExpr.Create();
    IE.QualifierUnit := TIdentExpr(AExpr).QualifierUnit;
    IE.Name := TIdentExpr(AExpr).Name;
    { Note: leave IsConstant/ParamMode/IsImplicitSelf/etc. nil/false —
      semantic analyser must re-resolve in the new instance's scope. }
    Result := IE;
  end
  else if AExpr is TFieldAccessExpr then
  begin
    FA := TFieldAccessExpr.Create();
    FA.QualifierUnit := TFieldAccessExpr(AExpr).QualifierUnit;
    FA.RecordName    := TFieldAccessExpr(AExpr).RecordName;
    FA.FieldName     := TFieldAccessExpr(AExpr).FieldName;
    FA.Base          := CloneExpr(TFieldAccessExpr(AExpr).Base);
    FA.PropIndexExpr := CloneExpr(TFieldAccessExpr(AExpr).PropIndexExpr);
    Result := FA;
  end
  else if AExpr is TIsExpr then
  begin
    IsE := TIsExpr.Create();
    IsE.Obj      := CloneExpr(TIsExpr(AExpr).Obj);
    IsE.TypeName := TIsExpr(AExpr).TypeName;
    Result := IsE;
  end
  else if AExpr is TInheritedCallExpr then
  begin
    InhE := TInheritedCallExpr.Create();
    InhE.Name := TInheritedCallExpr(AExpr).Name;
    for CloneI := 0 to TInheritedCallExpr(AExpr).Args.Count - 1 do
      InhE.Args.Add(CloneExpr(TASTExpr(TInheritedCallExpr(AExpr).Args.Items[CloneI])));
    Result := InhE;
  end
  else if AExpr is TAsExpr then
  begin
    AsE := TAsExpr.Create();
    AsE.Obj      := CloneExpr(TAsExpr(AExpr).Obj);
    AsE.TypeName := TAsExpr(AExpr).TypeName;
    Result := AsE;
  end
  else if AExpr is TSupportsExpr then
  begin
    SuE := TSupportsExpr.Create();
    SuE.Obj          := CloneExpr(TSupportsExpr(AExpr).Obj);
    SuE.IntfTypeName := TSupportsExpr(AExpr).IntfTypeName;
    SuE.OutVarName   := TSupportsExpr(AExpr).OutVarName;
    Result := SuE;
  end
  else if AExpr is TBinaryExpr then
  begin
    BE := TBinaryExpr.Create();
    BE.Op    := TBinaryExpr(AExpr).Op;
    BE.Left  := CloneExpr(TBinaryExpr(AExpr).Left);
    BE.Right := CloneExpr(TBinaryExpr(AExpr).Right);
    Result := BE;
  end
  else if AExpr is TNotExpr then
  begin
    NE := TNotExpr.Create();
    NE.Expr := CloneExpr(TNotExpr(AExpr).Expr);
    Result := NE;
  end
  else if AExpr is TNegExpr then
  begin
    NgE := TNegExpr.Create();
    NgE.Expr := CloneExpr(TNegExpr(AExpr).Expr);
    Result := NgE;
  end
  else if AExpr is TFuncCallExpr then
  begin
    FCE := TFuncCallExpr.Create();
    FCE.Name := TFuncCallExpr(AExpr).Name;
    FCE.QualifierUnit := TFuncCallExpr(AExpr).QualifierUnit;
    for I := 0 to TFuncCallExpr(AExpr).Args.Count - 1 do
      FCE.Args.Add(CloneExpr(TASTExpr(TFuncCallExpr(AExpr).Args.Items[I])));
    Result := FCE;
  end
  else if AExpr is TDerefExpr then
  begin
    DE := TDerefExpr.Create();
    DE.Expr := CloneExpr(TDerefExpr(AExpr).Expr);
    Result := DE;
  end
  else if AExpr is TAddrOfExpr then
  begin
    AoE := TAddrOfExpr.Create();
    AoE.Expr := CloneExpr(TAddrOfExpr(AExpr).Expr);
    Result := AoE;
  end
  else if AExpr is TMethodCallExpr then
  begin
    MCE := TMethodCallExpr.Create();
    MCE.QualifierUnit := TMethodCallExpr(AExpr).QualifierUnit;
    MCE.ObjectName := TMethodCallExpr(AExpr).ObjectName;
    MCE.Name       := TMethodCallExpr(AExpr).Name;
    MCE.ObjExpr    := CloneExpr(TMethodCallExpr(AExpr).ObjExpr);
    for I := 0 to TMethodCallExpr(AExpr).Args.Count - 1 do
      MCE.Args.Add(CloneExpr(TASTExpr(TMethodCallExpr(AExpr).Args.Items[I])));
    Result := MCE;
  end
  else if AExpr is TIndirectFuncCallExpr then
  begin
    { F()(args), P(args) through a procedural variable, and similar: the
      callee expression and the arguments are owned; ResolvedProcType is a
      semantic product, recomputed on analysis. }
    ICE := TIndirectFuncCallExpr.Create();
    ICE.CalleeExpr := CloneExpr(TIndirectFuncCallExpr(AExpr).CalleeExpr);
    for I := 0 to TIndirectFuncCallExpr(AExpr).Args.Count - 1 do
      ICE.Args.Add(CloneExpr(TASTExpr(TIndirectFuncCallExpr(AExpr).Args.Items[I])));
    Result := ICE;
  end
  else if AExpr is TAnonMethodExpr then
  begin
    AME := TAnonMethodExpr.Create();
    AME.Decl := CloneMethodDecl(TAnonMethodExpr(AExpr).Decl);
    if TAnonMethodExpr(AExpr).WeakCaptures <> nil then
    begin
      AME.WeakCaptures := TStringList.Create();
      for I := 0 to TAnonMethodExpr(AExpr).WeakCaptures.Count - 1 do
        AME.WeakCaptures.Add(TAnonMethodExpr(AExpr).WeakCaptures.Strings[I]);
    end;
    { A '->' lambda's arrow facts are parse products: without them a clone
      (each generic instantiation of the body around it) is an ordinary
      literal with untyped params and no body, and fails with "Unknown type
      '' for parameter" (BUG-20261106-lambda-in-generic-body). }
    AME.IsArrow := TAnonMethodExpr(AExpr).IsArrow;
    if TAnonMethodExpr(AExpr).ArrowExpr <> nil then
      AME.ArrowExpr := CloneExpr(TAnonMethodExpr(AExpr).ArrowExpr);
    { LiftedName/LiftedDecl are semantic products — NOT copied. }
    Result := AME;
  end
  else
    raise Exception.CreateFmt('CloneExpr: unhandled expression node %s',
      [AExpr.ClassName]);

  CopyExprPos(Result, AExpr);
end;

function CloneCompound(ASrc: TCompoundStmt): TCompoundStmt;
var
  I: Int;
begin
  if ASrc = nil then
  begin Result := nil; Exit; end;
  Result := TCompoundStmt.Create();
  CopyStmtPos(Result, ASrc);
  for I := 0 to ASrc.Stmts.Count - 1 do
    Result.Stmts.Add(CloneStmt(TASTStmt(ASrc.Stmts.Items[I])));
end;

function CloneExceptHandler(ASrc: TExceptHandlerClause): TExceptHandlerClause;
begin
  Result := TExceptHandlerClause.Create();
  Result.VarName  := ASrc.VarName;
  Result.SourceName := ASrc.SourceName;
  Result.TypeName := ASrc.TypeName;
  Result.Body     := CloneCompound(ASrc.Body);
end;

function CloneCaseBranch(ASrc: TCaseBranch): TCaseBranch;
var
  I: Int;
begin
  Result := TCaseBranch.Create();
  for I := 0 to ASrc.Values.Count - 1 do
    Result.Values.Add(CloneExpr(TASTExpr(ASrc.Values.Items[I])));
  Result.Stmt := CloneStmt(ASrc.Stmt);
end;

function CloneStmt(AStmt: TASTStmt): TASTStmt;
var
  VDS_: TVarDeclStmt;
  AS_:  TAssignment;
  IF_:  TIfStmt;
  CS_:  TCompoundStmt;
  WS_:  TWhileStmt;
  RS_:  TRepeatStmt;
  FS_:  TForStmt;
  FIS_: TForInStmt;
  TFS_: TTryFinallyStmt;
  TES_: TTryExceptStmt;
  RaS_: TRaiseStmt;
  ExS_: TExitStmt;
  CSS_: TCaseStmt;
  FAS_: TFieldAssignment;
  SSA_: TStaticSubscriptAssign;
  PWS_: TPointerWriteStmt;
  PC_:  TProcCall;
  ECS_: TExprCallStmt;
  MCS_: TMethodCallStmt;
  ICS_: TInheritedCallStmt;
  I:    Int;
begin
  if AStmt = nil then
  begin Result := nil; Exit; end;

  if AStmt is TAssignment then
  begin
    AS_ := TAssignment.Create();
    AS_.QualifierUnit := TAssignment(AStmt).QualifierUnit;
    AS_.Name := TAssignment(AStmt).Name;
    AS_.Expr := CloneExpr(TAssignment(AStmt).Expr);
    Result := AS_;
  end
  else if AStmt is TIfStmt then
  begin
    IF_ := TIfStmt.Create();
    IF_.Condition := CloneExpr(TIfStmt(AStmt).Condition);
    IF_.ThenStmt  := CloneStmt(TIfStmt(AStmt).ThenStmt);
    IF_.ElseStmt  := CloneStmt(TIfStmt(AStmt).ElseStmt);
    Result := IF_;
  end
  else if AStmt is TCompoundStmt then
  begin
    CS_ := TCompoundStmt.Create();
    for I := 0 to TCompoundStmt(AStmt).Stmts.Count - 1 do
      CS_.Stmts.Add(CloneStmt(TASTStmt(TCompoundStmt(AStmt).Stmts.Items[I])));
    Result := CS_;
  end
  else if AStmt is TWhileStmt then
  begin
    WS_ := TWhileStmt.Create();
    WS_.Condition := CloneExpr(TWhileStmt(AStmt).Condition);
    WS_.Body      := CloneStmt(TWhileStmt(AStmt).Body);
    Result := WS_;
  end
  else if AStmt is TRepeatStmt then
  begin
    RS_ := TRepeatStmt.Create();
    RS_.Body      := CloneCompound(TRepeatStmt(AStmt).Body);
    RS_.Condition := CloneExpr(TRepeatStmt(AStmt).Condition);
    Result := RS_;
  end
  else if AStmt is TForStmt then
  begin
    FS_ := TForStmt.Create();
    FS_.VarName   := TForStmt(AStmt).VarName;
    FS_.StartExpr := CloneExpr(TForStmt(AStmt).StartExpr);
    FS_.EndExpr   := CloneExpr(TForStmt(AStmt).EndExpr);
    FS_.IsDownTo  := TForStmt(AStmt).IsDownTo;
    FS_.Body      := CloneStmt(TForStmt(AStmt).Body);
    Result := FS_;
  end
  else if AStmt is TForInStmt then
  begin
    FIS_ := TForInStmt.Create();
    FIS_.VarName  := TForInStmt(AStmt).VarName;
    FIS_.CollExpr := CloneExpr(TForInStmt(AStmt).CollExpr);
    FIS_.Body     := CloneStmt(TForInStmt(AStmt).Body);
    Result := FIS_;
  end
  else if AStmt is TTryFinallyStmt then
  begin
    TFS_ := TTryFinallyStmt.Create();
    TFS_.TryBody     := CloneCompound(TTryFinallyStmt(AStmt).TryBody);
    TFS_.FinallyBody := CloneCompound(TTryFinallyStmt(AStmt).FinallyBody);
    Result := TFS_;
  end
  else if AStmt is TTryExceptStmt then
  begin
    TES_ := TTryExceptStmt.Create();
    TES_.TryBody := CloneCompound(TTryExceptStmt(AStmt).TryBody);
    for I := 0 to TTryExceptStmt(AStmt).Handlers.Count - 1 do
      TES_.Handlers.Add(
        CloneExceptHandler(
          TExceptHandlerClause(TTryExceptStmt(AStmt).Handlers.Items[I])));
    TES_.ElseBody   := CloneCompound(TTryExceptStmt(AStmt).ElseBody);
    TES_.ExceptBody := CloneCompound(TTryExceptStmt(AStmt).ExceptBody);
    Result := TES_;
  end
  else if AStmt is TRaiseStmt then
  begin
    RaS_ := TRaiseStmt.Create();
    RaS_.Expr := CloneExpr(TRaiseStmt(AStmt).Expr);
    Result := RaS_;
  end
  else if AStmt is TExitStmt then
  begin
    ExS_       := TExitStmt.Create();
    ExS_.Value := CloneExpr(TExitStmt(AStmt).Value);
    Result     := ExS_;
  end
  else if AStmt is TBreakStmt then
    Result := TBreakStmt.Create()
  else if AStmt is TContinueStmt then
    Result := TContinueStmt.Create()
  else if AStmt is TCaseStmt then
  begin
    CSS_ := TCaseStmt.Create();
    CSS_.Selector := CloneExpr(TCaseStmt(AStmt).Selector);
    for I := 0 to TCaseStmt(AStmt).Branches.Count - 1 do
      CSS_.Branches.Add(
        CloneCaseBranch(TCaseBranch(TCaseStmt(AStmt).Branches.Items[I])));
    CSS_.ElseStmt := CloneStmt(TCaseStmt(AStmt).ElseStmt);
    Result := CSS_;
  end
  else if AStmt is TFieldAssignment then
  begin
    FAS_ := TFieldAssignment.Create();
    FAS_.RecordName    := TFieldAssignment(AStmt).RecordName;
    FAS_.FieldName     := TFieldAssignment(AStmt).FieldName;
    FAS_.Expr          := CloneExpr(TFieldAssignment(AStmt).Expr);
    FAS_.ObjExpr       := CloneExpr(TFieldAssignment(AStmt).ObjExpr);
    FAS_.PropIndexExpr := CloneExpr(TFieldAssignment(AStmt).PropIndexExpr);
    Result := FAS_;
  end
  else if AStmt is TStaticSubscriptAssign then
  begin
    SSA_ := TStaticSubscriptAssign.Create();
    SSA_.ArrayName := TStaticSubscriptAssign(AStmt).ArrayName;
    SSA_.IndexExpr := CloneExpr(TStaticSubscriptAssign(AStmt).IndexExpr);
    SSA_.ValueExpr := CloneExpr(TStaticSubscriptAssign(AStmt).ValueExpr);
    SSA_.BaseExpr  := CloneExpr(TStaticSubscriptAssign(AStmt).BaseExpr);
    Result := SSA_;
  end
  else if AStmt is TPointerWriteStmt then
  begin
    PWS_ := TPointerWriteStmt.Create();
    PWS_.PtrExpr := CloneExpr(TPointerWriteStmt(AStmt).PtrExpr);
    PWS_.ValExpr := CloneExpr(TPointerWriteStmt(AStmt).ValExpr);
    Result := PWS_;
  end
  else if AStmt is TProcCall then
  begin
    PC_ := TProcCall.Create();
    PC_.Name := TProcCall(AStmt).Name;
    PC_.QualifierUnit := TProcCall(AStmt).QualifierUnit;
    for I := 0 to TProcCall(AStmt).Args.Count - 1 do
      PC_.Args.Add(CloneExpr(TASTExpr(TProcCall(AStmt).Args.Items[I])));
    Result := PC_;
  end
  else if AStmt is TExprCallStmt then
  begin
    ECS_ := TExprCallStmt.Create();
    ECS_.Call := CloneExpr(TExprCallStmt(AStmt).Call);
    Result := ECS_;
  end
  else if AStmt is TMethodCallStmt then
  begin
    MCS_ := TMethodCallStmt.Create();
    MCS_.ObjectName := TMethodCallStmt(AStmt).ObjectName;
    MCS_.Name       := TMethodCallStmt(AStmt).Name;
    MCS_.ObjExpr    := CloneExpr(TMethodCallStmt(AStmt).ObjExpr);
    for I := 0 to TMethodCallStmt(AStmt).Args.Count - 1 do
      MCS_.Args.Add(CloneExpr(TASTExpr(TMethodCallStmt(AStmt).Args.Items[I])));
    Result := MCS_;
  end
  else if AStmt is TInheritedCallStmt then
  begin
    ICS_ := TInheritedCallStmt.Create();
    ICS_.Name := TInheritedCallStmt(AStmt).Name;
    for I := 0 to TInheritedCallStmt(AStmt).Args.Count - 1 do
      ICS_.Args.Add(CloneExpr(TASTExpr(TInheritedCallStmt(AStmt).Args.Items[I])));
    Result := ICS_;
  end
  else if AStmt is TVarDeclStmt then
  begin
    { a block-scoped 'var Name: Type [:= Expr]': the declaration and its
      initialiser; the semantic outputs are rebuilt when the clone is
      analysed }
    VDS_ := TVarDeclStmt.Create();
    VDS_.Decl := CloneVarDecl(TVarDeclStmt(AStmt).Decl);
    VDS_.Decl.IsBlockScoped := True;
    VDS_.InitExpr := CloneExpr(TVarDeclStmt(AStmt).InitExpr);
    Result := VDS_;
  end
  else
    raise Exception.CreateFmt('CloneStmt: unhandled statement node %s',
      [AStmt.ClassName]);

  CopyStmtPos(Result, AStmt);
end;

function CloneVarDecl(ASrc: TVarDecl): TVarDecl;
var
  I: Int;
begin
  Result := TVarDecl.Create();
  Result.Line     := ASrc.Line;
  Result.Col      := ASrc.Col;
  Result.TypeName := ASrc.TypeName;
  for I := 0 to ASrc.Names.Count - 1 do
    Result.Names.Add(ASrc.Names.Strings[I]);
  for I := 0 to ASrc.Attributes.Count - 1 do
    Result.Attributes.Add(ASrc.Attributes.Strings[I]);
  Result.IsTypedConst := ASrc.IsTypedConst;
  if ASrc.InitConst <> nil then
    Result.InitConst := CloneConstDecl(ASrc.InitConst);
end;

function CloneFieldDecl(ASrc: TFieldDecl): TFieldDecl;
var
  I: Int;
begin
  Result := TFieldDecl.Create();
  Result.Line     := ASrc.Line;
  Result.Col      := ASrc.Col;
  Result.TypeName := ASrc.TypeName;
  for I := 0 to ASrc.Names.Count - 1 do
    Result.Names.Add(ASrc.Names.Strings[I]);
  for I := 0 to ASrc.Attributes.Count - 1 do
    Result.Attributes.Add(ASrc.Attributes.Strings[I]);
  { Carry the resolved semantic flags through the export clone.  Without
    these, the .bif encoder sees defaults: a [Weak]/[Unretained] field
    round-trips as a plain owning field, and a `static var` loses both its
    class-var marker and its mangled emit label — so a cross-unit consumer
    cannot register the shared global. }
  Result.IsWeak          := ASrc.IsWeak;
  Result.IsUnretained    := ASrc.IsUnretained;
  Result.IsClassVar      := ASrc.IsClassVar;
  Result.ClassVarEmitName := ASrc.ClassVarEmitName;
  { Visibility must survive the export clone or a cross-unit consumer would see
    every imported field as public and enforcement would silently disappear at
    the unit boundary. }
  Result.Visibility      := ASrc.Visibility;
end;

function ClonePropertyDecl(ASrc: TPropertyDecl): TPropertyDecl;
begin
  Result := TPropertyDecl.Create();
  Result.Name           := ASrc.Name;
  Result.TypeName       := ASrc.TypeName;
  Result.ReadName       := ASrc.ReadName;
  Result.WriteName      := ASrc.WriteName;
  Result.IndexParamName := ASrc.IndexParamName;
  Result.IndexTypeName  := ASrc.IndexTypeName;
  { IsDefault round-trips the `default` directive; IsStatic marks a static
    property whose accessors take no Self.  Both were silently dropped. }
  Result.IsDefault      := ASrc.IsDefault;
  Result.IsStatic       := ASrc.IsStatic;
  Result.Visibility     := ASrc.Visibility;
end;

function CloneTypeDecl(ASrc: TTypeDecl): TTypeDecl;
begin
  Result := TTypeDecl.Create();
  Result.Line := ASrc.Line;
  Result.Col  := ASrc.Col;
  Result.Name := ASrc.Name;
  Result.Def  := CloneTypeDef(ASrc.Def);
  { Member visibility must survive a clone — dropping it would silently turn
    a strict-private nested type public in the cloned type (GH #175). }
  Result.Visibility := ASrc.Visibility;
end;

procedure DecodeRecordImageEntry(const AEntry: string; out AOffset: Int;
  out AKind: Int; out ASize: Int; out AValue: string);
var
  Sp: Int;
begin
  Sp := Pos(' ', AEntry);
  AOffset := StrToInt(Copy(AEntry, 0, Sp));
  AKind := StrAt(AEntry, Sp + 1);
  AValue := Copy(AEntry, Sp + 3, Length(AEntry) - Sp - 3);
  if AKind = Ord('b') then
    ASize := 1
  else if AKind = Ord('h') then
    ASize := 2
  else if (AKind = Ord('w')) or (AKind = Ord('f')) then
    ASize := 4
  else
    ASize := 8;
end;

function CloneConstDecl(ASrc: TConstDecl): TConstDecl;
var
  I: Int;
begin
  Result := TConstDecl.Create();
  Result.Line     := ASrc.Line;
  Result.Col      := ASrc.Col;
  Result.Name     := ASrc.Name;
  Result.TypeName := ASrc.TypeName;
  Result.IntVal   := ASrc.IntVal;
  Result.StrVal   := ASrc.StrVal;
  Result.IsString := ASrc.IsString;
  Result.IsFloat  := ASrc.IsFloat;
  Result.IsUInt64 := ASrc.IsUInt64;
  { Member visibility must survive a clone — dropping it would silently
    turn a strict-private const public in the cloned type. }
  Result.Visibility := ASrc.Visibility;
  if ASrc.ConstParts <> nil then
  begin
    Result.ConstParts := TStringList.Create();
    for I := 0 to ASrc.ConstParts.Count - 1 do
      Result.ConstParts.AddObject(
        ASrc.ConstParts.Strings[I], ASrc.ConstParts.Objects[I]);
  end;
  Result.IsArrayConst        := ASrc.IsArrayConst;
  Result.ArrayIndexType      := ASrc.ArrayIndexType;
  Result.ArrayElemType       := ASrc.ArrayElemType;
  Result.ArrayElemDesc       := ASrc.ArrayElemDesc;
  Result.ArrayIsRangeIndexed := ASrc.ArrayIsRangeIndexed;
  Result.ArrayLowBound       := ASrc.ArrayLowBound;
  Result.ArrayHighBound      := ASrc.ArrayHighBound;
  if ASrc.ArrayDimLows <> nil then
  begin
    Result.ArrayDimLows := TStringList.Create();
    for I := 0 to ASrc.ArrayDimLows.Count - 1 do
      Result.ArrayDimLows.Add(ASrc.ArrayDimLows.Strings[I]);
  end;
  if ASrc.ArrayDimHighs <> nil then
  begin
    Result.ArrayDimHighs := TStringList.Create();
    for I := 0 to ASrc.ArrayDimHighs.Count - 1 do
      Result.ArrayDimHighs.Add(ASrc.ArrayDimHighs.Strings[I]);
  end;
  if ASrc.ArrayElements <> nil then
  begin
    Result.ArrayElements := TStringList.Create();
    for I := 0 to ASrc.ArrayElements.Count - 1 do
      Result.ArrayElements.AddObject(ASrc.ArrayElements.Strings[I],
        ASrc.ArrayElements.Objects[I]);
  end;
  if ASrc.ArrayElementExprs <> nil then
  begin
    Result.ArrayElementExprs := TObjectList.Create(True);
    for I := 0 to ASrc.ArrayElementExprs.Count - 1 do
      Result.ArrayElementExprs.Add(
        CloneExpr(TASTExpr(ASrc.ArrayElementExprs.Items[I])));
  end;
  if ASrc.IntValueExpr <> nil then
    Result.IntValueExpr := CloneExpr(ASrc.IntValueExpr);
  Result.IsRecordConst := ASrc.IsRecordConst;
  Result.IsValueList := ASrc.IsValueList;
  if ASrc.Items <> nil then
  begin
    Result.Items := TObjectList.Create(True);
    for I := 0 to ASrc.Items.Count - 1 do
      Result.Items.Add(CloneConstDecl(TConstDecl(ASrc.Items.Items[I])));
  end;
  Result.IsSet := ASrc.IsSet;
  if ASrc.SetElements <> nil then
  begin
    Result.SetElements := TStringList.Create();
    for I := 0 to ASrc.SetElements.Count - 1 do
      Result.SetElements.Add(ASrc.SetElements.Strings[I]);
  end;
  if ASrc.ConstSetBytes <> nil then
  begin
    Result.ConstSetBytes := TStringList.Create();
    for I := 0 to ASrc.ConstSetBytes.Count - 1 do
      Result.ConstSetBytes.Add(ASrc.ConstSetBytes.Strings[I]);
  end;
  Result.ResolvedSetEmitName := ASrc.ResolvedSetEmitName;
  Result.IsExportedConst := ASrc.IsExportedConst;
end;

function CloneMethodParam(ASrc: TMethodParam): TMethodParam;
begin
  Result := TMethodParam.Create();
  Result.Line         := ASrc.Line;
  Result.Col          := ASrc.Col;
  Result.ParamName    := ASrc.ParamName;
  Result.TypeName     := ASrc.TypeName;
  Result.IsVarParam   := ASrc.IsVarParam;
  Result.IsConstParam := ASrc.IsConstParam;
  Result.IsOutParam   := ASrc.IsOutParam;
  Result.IsOpenArray  := ASrc.IsOpenArray;
  Result.DefaultValue := CloneExpr(ASrc.DefaultValue);
  Result.HasDefault   := ASrc.HasDefault;
end;

function CloneAttributeUse(ASrc: TAttributeUse): TAttributeUse;
var
  I: Int;
begin
  Result := TAttributeUse.Create();
  Result.Line := ASrc.Line;
  Result.Col  := ASrc.Col;
  Result.Name := ASrc.Name;
  for I := 0 to ASrc.Args.Count - 1 do
    Result.Args.Add(CloneExpr(TASTExpr(ASrc.Args.Items[I])));
  { ResolvedClassName / ThunkDecl are semantic products — deliberately NOT
    copied; the clone's consumer re-runs semantic analysis. }
end;

function CloneMethodDecl(ASrc: TMethodDecl): TMethodDecl;
var
  I: Int;
begin
  Result := TMethodDecl.Create();
  Result.Line           := ASrc.Line;
  Result.Col            := ASrc.Col;
  Result.Name           := ASrc.Name;
  Result.OwnerTypeName  := ASrc.OwnerTypeName;
  Result.ReturnTypeName := ASrc.ReturnTypeName;
  Result.IsVirtual      := ASrc.IsVirtual;
  Result.IsOverride     := ASrc.IsOverride;
  Result.IsAbstract     := ASrc.IsAbstract;
  Result.IsOverload     := ASrc.IsOverload;
  Result.IsPublished    := ASrc.IsPublished;
  Result.IsExternal     := ASrc.IsExternal;
  Result.IsVarArgs      := ASrc.IsVarArgs;
  Result.ExternalName   := ASrc.ExternalName;
  Result.ExternalLib    := ASrc.ExternalLib;
  Result.CallingConv    := ASrc.CallingConv;
  Result.IsRecordMethod := ASrc.IsRecordMethod;
  { Static (class-level) methods take no implicit Self.  Dropping this in the
    export clone made every cross-unit static method look like a normal
    instance method, so TypeName.StaticMethod() resolution failed. }
  Result.IsStatic       := ASrc.IsStatic;
  Result.IsConstructor  := ASrc.IsConstructor;
  Result.IsOperator     := ASrc.IsOperator;
  Result.OperatorKind   := ASrc.OperatorKind;
  Result.Visibility     := ASrc.Visibility;
  for I := 0 to ASrc.Params.Count - 1 do
    Result.Params.Add(CloneMethodParam(TMethodParam(ASrc.Params.Items[I])));
  if ASrc.TypeParams <> nil then
  begin
    Result.TypeParams := TStringList.Create();
    for I := 0 to ASrc.TypeParams.Count - 1 do
      Result.TypeParams.Add(ASrc.TypeParams.Strings[I]);
  end;
  if ASrc.TypeParamConstraints <> nil then
  begin
    Result.TypeParamConstraints := TStringList.Create();
    for I := 0 to ASrc.TypeParamConstraints.Count - 1 do
      Result.TypeParamConstraints.Add(ASrc.TypeParamConstraints.Strings[I]);
  end;
  if ASrc.OwnerTypeParams <> nil then
  begin
    Result.OwnerTypeParams := TStringList.Create();
    for I := 0 to ASrc.OwnerTypeParams.Count - 1 do
      Result.OwnerTypeParams.Add(ASrc.OwnerTypeParams.Strings[I]);
  end;
  for I := 0 to ASrc.AttrUses.Count - 1 do
    Result.AttrUses.Add(CloneAttributeUse(TAttributeUse(ASrc.AttrUses.Items[I])));
  if (ASrc.Body <> nil) and ASrc.OwnBody then
  begin
    Result.Body    := CloneBlock(ASrc.Body);
    Result.OwnBody := True;
  end
  else
  begin
    Result.Body    := ASrc.Body;
    Result.OwnBody := False;
  end;
end;

function CloneTypeDef(ASrc: TASTTypeDef): TASTTypeDef;
var
  TA: TTypeAliasDef;
  ST: TSetTypeDef;
  ET: TEnumTypeDef;
  I:  Int;
begin
  if ASrc = nil then
  begin Result := nil; Exit; end;
  if ASrc is TTypeAliasDef then
  begin
    TA := TTypeAliasDef.Create();
    TA.TypeName := TTypeAliasDef(ASrc).TypeName;
    TA.IsSubrange := TTypeAliasDef(ASrc).IsSubrange;
    TA.SubrangeLow := TTypeAliasDef(ASrc).SubrangeLow;
    TA.SubrangeHigh := TTypeAliasDef(ASrc).SubrangeHigh;
    TA.SubrangeLowName := TTypeAliasDef(ASrc).SubrangeLowName;
    TA.SubrangeHighName := TTypeAliasDef(ASrc).SubrangeHighName;
    Result := TA;
  end
  else if ASrc is TSetTypeDef then
  begin
    ST := TSetTypeDef.Create();
    ST.BaseTypeName := TSetTypeDef(ASrc).BaseTypeName;
    Result := ST;
  end
  else if ASrc is TEnumTypeDef then
  begin
    ET := TEnumTypeDef.Create();
    for I := 0 to TEnumTypeDef(ASrc).Members.Count - 1 do
      ET.Members.AddObject(
        TEnumTypeDef(ASrc).Members.Strings[I],
        TEnumTypeDef(ASrc).Members.Objects[I]);
    ET.DisplayNames.AddStrings(TEnumTypeDef(ASrc).DisplayNames);
    ET.Place := TEnumTypeDef(ASrc).Place;
    Result := ET;
  end
  else if ASrc is TRecordTypeDef then
  begin
    Result := CloneRecordTypeDef(TRecordTypeDef(ASrc));
  end
  else if ASrc is TClassTypeDef then
  begin
    Result := CloneClassTypeDef(TClassTypeDef(ASrc));
  end
  else if ASrc is TGenericTypeDef then
  begin
    Result := CloneGenericTypeDef(TGenericTypeDef(ASrc));
  end
  else if ASrc is TGenericInterfaceDef then
  begin
    Result := CloneGenericInterfaceDef(TGenericInterfaceDef(ASrc));
  end
  else if ASrc is TGenericRecordDef then
  begin
    Result := CloneGenericRecordDef(TGenericRecordDef(ASrc));
  end
  else if ASrc is TInterfaceTypeDef then
  begin
    Result := CloneInterfaceTypeDef(TInterfaceTypeDef(ASrc));
  end
  else if ASrc is TProceduralTypeDef then
  begin
    Result := CloneProceduralTypeDef(TProceduralTypeDef(ASrc));
  end
  else if ASrc is TGenericProcDef then
  begin
    Result := CloneGenericProcDef(TGenericProcDef(ASrc));
  end
  else
    raise Exception.CreateFmt(
      'CloneTypeDef: unsupported type def %s', [ASrc.ClassName]);

  Result.Line := ASrc.Line;
  Result.Col  := ASrc.Col;
end;

function CloneClassTypeDef(ASrc: TClassTypeDef): TClassTypeDef;
var
  I: Int;
begin
  if ASrc = nil then begin Result := nil; Exit; end;
  Result := TClassTypeDef.Create();
  Result.ParentName := ASrc.ParentName;
  Result.IsForward  := ASrc.IsForward;
  for I := 0 to ASrc.ImplementsNames.Count - 1 do
    Result.ImplementsNames.Add(ASrc.ImplementsNames.Strings[I]);
  for I := 0 to ASrc.ConstDecls.Count - 1 do
    Result.ConstDecls.Add(CloneConstDecl(TConstDecl(ASrc.ConstDecls.Items[I])));
  { Nested types are members like any other — a clone that loses them loses
    part of the type (GH #175). }
  for I := 0 to ASrc.NestedTypeDecls.Count - 1 do
    Result.NestedTypeDecls.Add(
      CloneTypeDecl(TTypeDecl(ASrc.NestedTypeDecls.Items[I])));
  for I := 0 to ASrc.Fields.Count - 1 do
    Result.Fields.Add(CloneFieldDecl(TFieldDecl(ASrc.Fields.Items[I])));
  for I := 0 to ASrc.Methods.Count - 1 do
    Result.Methods.Add(CloneMethodDecl(TMethodDecl(ASrc.Methods.Items[I])));
  for I := 0 to ASrc.Attributes.Count - 1 do
    Result.Attributes.Add(ASrc.Attributes.Strings[I]);
  for I := 0 to ASrc.AttrUses.Count - 1 do
    Result.AttrUses.Add(CloneAttributeUse(TAttributeUse(ASrc.AttrUses.Items[I])));
  for I := 0 to ASrc.Properties.Count - 1 do
    Result.Properties.Add(ClonePropertyDecl(TPropertyDecl(ASrc.Properties.Items[I])));
end;

function CloneRecordTypeDef(ASrc: TRecordTypeDef): TRecordTypeDef;
var
  I: Int;
begin
  { Deep-clone a record body.  Factored out of CloneTypeDef because
    CloneGenericRecordDef needs exactly the same walk for the template body —
    two copies of it would drift. }
  if ASrc = nil then begin Result := nil; Exit; end;
  Result := TRecordTypeDef.Create();
  Result.IsPacked := ASrc.IsPacked;
  for I := 0 to ASrc.Fields.Count - 1 do
    Result.Fields.Add(CloneFieldDecl(TFieldDecl(ASrc.Fields.Items[I])));
  for I := 0 to ASrc.Methods.Count - 1 do
    Result.Methods.Add(CloneMethodDecl(TMethodDecl(ASrc.Methods.Items[I])));
  { ConstDecls were dropped by the older inline version of this walk.  Record
    consts now resolve (they were never registered at all until the const
    registration path was unified), so this is load-bearing rather than
    merely defensive: a clone that loses them loses real members. }
  for I := 0 to ASrc.ConstDecls.Count - 1 do
    Result.ConstDecls.Add(CloneConstDecl(TConstDecl(ASrc.ConstDecls.Items[I])));
  { Nested types — see CloneClassTypeDef (GH #175). }
  for I := 0 to ASrc.NestedTypeDecls.Count - 1 do
    Result.NestedTypeDecls.Add(
      CloneTypeDecl(TTypeDecl(ASrc.NestedTypeDecls.Items[I])));
  for I := 0 to ASrc.Properties.Count - 1 do
    Result.Properties.Add(ClonePropertyDecl(TPropertyDecl(ASrc.Properties.Items[I])));
end;

function CloneGenericRecordDef(ASrc: TGenericRecordDef): TGenericRecordDef;
var
  I: Int;
begin
  { Mirrors CloneGenericTypeDef exactly — same parallel ParamNames /
    ParamConstraints walk, same replace-the-autoctor's-blank-body step — with
    RecordDef in place of ClassDef.  Its absence is what made a generic RECORD
    declared in a unit INTERFACE fail to compile at all
    (BUG-20260919-clonetypedef-generic-record-in-unit): every other generic
    form had an arm in CloneTypeDef and this one did not. }
  if ASrc = nil then begin Result := nil; Exit; end;
  Result := TGenericRecordDef.Create();
  for I := 0 to ASrc.ParamNames.Count - 1 do
  begin
    Result.ParamNames.Add(ASrc.ParamNames.Strings[I]);
    if I < ASrc.ParamConstraints.Count then
      Result.ParamConstraints.Add(ASrc.ParamConstraints.Strings[I])
    else
      Result.ParamConstraints.Add('');
  end;
  { Replace the autoctor's blank RecordDef with a real clone. }
  Result.RecordDef.Free();
  Result.RecordDef := CloneRecordTypeDef(ASrc.RecordDef);
end;

function CloneGenericTypeDef(ASrc: TGenericTypeDef): TGenericTypeDef;
var
  I: Int;
begin
  if ASrc = nil then begin Result := nil; Exit; end;
  Result := TGenericTypeDef.Create();
  for I := 0 to ASrc.ParamNames.Count - 1 do
  begin
    Result.ParamNames.Add(ASrc.ParamNames.Strings[I]);
    if I < ASrc.ParamConstraints.Count then
      Result.ParamConstraints.Add(ASrc.ParamConstraints.Strings[I])
    else
      Result.ParamConstraints.Add('');
  end;
  { Replace the autoctor's blank ClassDef with a real clone. }
  Result.ClassDef.Free();
  Result.ClassDef := CloneClassTypeDef(ASrc.ClassDef);
end;

function CloneInterfaceTypeDef(ASrc: TInterfaceTypeDef): TInterfaceTypeDef;
var
  I: Int;
begin
  if ASrc = nil then begin Result := nil; Exit; end;
  Result := TInterfaceTypeDef.Create();
  Result.ParentName := ASrc.ParentName;
  Result.IsForward  := ASrc.IsForward;
  for I := 0 to ASrc.Methods.Count - 1 do
    Result.Methods.Add(CloneMethodDecl(TMethodDecl(ASrc.Methods.Items[I])));
  for I := 0 to ASrc.Properties.Count - 1 do
    Result.Properties.Add(ClonePropertyDecl(TPropertyDecl(ASrc.Properties.Items[I])));
end;

function CloneGenericInterfaceDef(ASrc: TGenericInterfaceDef): TGenericInterfaceDef;
var
  I: Int;
begin
  if ASrc = nil then begin Result := nil; Exit; end;
  Result := TGenericInterfaceDef.Create();
  for I := 0 to ASrc.ParamNames.Count - 1 do
  begin
    Result.ParamNames.Add(ASrc.ParamNames.Strings[I]);
    if I < ASrc.ParamConstraints.Count then
      Result.ParamConstraints.Add(ASrc.ParamConstraints.Strings[I])
    else
      Result.ParamConstraints.Add('');
  end;
  Result.IntfDef.Free();
  Result.IntfDef := CloneInterfaceTypeDef(ASrc.IntfDef);
end;

function CloneGenericProcDef(ASrc: TGenericProcDef): TGenericProcDef;
begin
  Result := TGenericProcDef.Create();
  Result.ParamNames.AddStrings(ASrc.ParamNames);
  Result.ParamConstraints.AddStrings(ASrc.ParamConstraints);
  if ASrc.ProcDef <> nil then
    Result.ProcDef := CloneProceduralTypeDef(ASrc.ProcDef);
end;

function CloneProceduralTypeDef(ASrc: TProceduralTypeDef): TProceduralTypeDef;
var
  I: Int;
begin
  if ASrc = nil then begin Result := nil; Exit; end;
  Result := TProceduralTypeDef.Create();
  Result.ReturnTypeName := ASrc.ReturnTypeName;
  Result.IsFunction     := ASrc.IsFunction;
  Result.IsMethodPtr    := ASrc.IsMethodPtr;
  Result.IsReference    := ASrc.IsReference;
  Result.CallingConv    := ASrc.CallingConv;
  for I := 0 to ASrc.Params.Count - 1 do
    Result.Params.Add(CloneMethodParam(TMethodParam(ASrc.Params.Items[I])));
end;

function CloneBlock(ABlock: TBlock): TBlock;
var
  I: Int;
begin
  if ABlock = nil then
  begin Result := nil; Exit; end;
  Result := TBlock.Create();
  Result.Line := ABlock.Line;
  Result.Col  := ABlock.Col;
  for I := 0 to ABlock.TypeDecls.Count - 1 do
    Result.TypeDecls.Add(CloneTypeDecl(TTypeDecl(ABlock.TypeDecls.Items[I])));
  for I := 0 to ABlock.ConstDecls.Count - 1 do
    Result.ConstDecls.Add(CloneConstDecl(TConstDecl(ABlock.ConstDecls.Items[I])));
  for I := 0 to ABlock.Decls.Count - 1 do
    Result.Decls.Add(CloneVarDecl(TVarDecl(ABlock.Decls.Items[I])));
  for I := 0 to ABlock.ProcDecls.Count - 1 do
    Result.ProcDecls.Add(CloneMethodDecl(TMethodDecl(ABlock.ProcDecls.Items[I])));
  for I := 0 to ABlock.Stmts.Count - 1 do
    Result.Stmts.Add(CloneStmt(TASTStmt(ABlock.Stmts.Items[I])));
end;

function IsBuiltinCall(ACall: TFuncCallExpr; const AName: string): Boolean;
begin
  Result := not ACall.ResolvesToUserRoutine and not ACall.IsImplicitSelfMethod and
    not ACall.IsIndirectCall and SameText(ACall.Name, AName);
end;

function IsArrayConstCopy(AExpr: TASTExpr): Boolean;
begin
  Result := (AExpr is TFuncCallExpr) and
    (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
    (TFuncCallExpr(AExpr).ResolvedType <> nil) and
    IsBuiltinCall(TFuncCallExpr(AExpr), ARRAY_CONST_COPY_NAME);
end;

function IsIndexCheck(AExpr: TASTExpr): Boolean;
begin
  Result := (AExpr is TFuncCallExpr) and
    (TFuncCallExpr(AExpr).ResolvedDecl = nil) and
    (TFuncCallExpr(AExpr).ResolvedType <> nil) and
    IsBuiltinCall(TFuncCallExpr(AExpr), INDEX_CHECK_NAME);
end;

function IsBuiltinCall(ACall: TProcCall; const AName: string): Boolean;
begin
  Result := not ACall.ResolvesToUserRoutine and not ACall.IsImplicitSelfMethod and
    not ACall.IsIndirectCall and not ACall.IsProcFieldCall and
    SameText(ACall.Name, AName);
end;

function IsBuiltinWrite(ACall: TProcCall): Boolean;
begin
  Result := (ACall.ResolvedDecl = nil) and not ACall.IsImplicitSelfMethod and
    not ACall.IsIndirectCall and not ACall.IsProcFieldCall;
end;


function NestedEmitName(const AOuter: string; ANested: TMethodDecl): string;
begin
  { `join` in a procedure pthread }
  Result := ProgramSymName(MemberSymName(AOuter, NestedOwnEmitName(ANested)));
end;

function NestedOwnEmitName(ADecl: TMethodDecl): string;
begin
  if ADecl.NestedEmitName <> '' then
    Result := ADecl.NestedEmitName
  else
    Result := ADecl.Name;
end;

end.
