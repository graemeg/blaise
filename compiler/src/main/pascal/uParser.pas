{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit uParser;

// Recursive-descent parser for the Blaise grammar:
//   Program        ::= 'program' Ident ';' [Uses] Block '.'
//   Uses           ::= 'uses' Ident {',' Ident} ';'
//   Block          ::= [TypeSection] [VarSection] 'begin' StmtList 'end'
//   TypeSection    ::= 'type' TypeDecl {TypeDecl}
//   TypeDecl       ::= Ident '=' (RecordDef | ClassDef) ';'
//   RecordDef      ::= 'record' FieldList 'end'
//   ClassDef       ::= 'class' ['(' Ident ')'] FieldList MethodList 'end'
//   FieldList      ::= {FieldDecl}
//   FieldDecl      ::= IdentList ':' TypeName ';'
//   MethodList     ::= {MethodDecl}
//   MethodDecl     ::= 'procedure' Ident ['(' ParamList ')'] ';' Block ';'
//   ParamList      ::= ParamGroup {';' ParamGroup}
//   ParamGroup     ::= IdentList ':' TypeName
//   VarSection     ::= 'var' VarDecl {VarDecl}
//   VarDecl        ::= IdentList ':' TypeName ';'
//   StmtList       ::= Stmt {';' Stmt} [';']
//   Stmt           ::= FieldAssignment | MethodCall | Assignment | ProcCall | empty
//   FieldAssign    ::= Ident '.' Ident ':=' Expr
//   MethodCall     ::= Ident '.' Ident ['(' [ExprList] ')']
//   Assignment     ::= Ident ':=' Expr
//   ProcCall       ::= Ident ['(' [ExprList] ')']
//   ExprList       ::= Expr {',' Expr}
//   Expr           ::= Term (('+' | '-') Term)*
//   Term           ::= Factor (('*' | '/' | 'div') Factor)*
//   Factor         ::= IntLit | StringLit | Ident '.' Ident | Ident | '(' Expr ')'
//   TypeName       ::= Ident

interface

uses
  SysUtils, Classes, contnrs, uLexer, uAST, uSymbolTable, uStrCompat;

const
  { The deepest an expression may nest, counting each bracket, call,
    subscript, field, dereference and unary operator as a level.  The
    operators of a chain are no nesting: a chain of any length is one
    level above its deepest operand.  The parser and the passes after it
    recurse on nesting, about 6 KiB of stack a level in the costliest
    shape, nested subscripts: the limit takes an eighth of the 256 MiB
    the compiler runs on (CompilerStackSize), and is far beyond what
    source text needs; the compiler's own nests less than 64. }
  MaxExprDepth = 5000;
  { The deepest statements may nest: each block, branch, loop, try and
    case arm a level; the ifs of an else-if chain are one.  The parser
    takes about 10 KiB of stack a level. }
  MaxStmtDepth = 1000;

type
  EParseError = class(Exception);

  TParser = class
  private
    FLexer:      TLexer;
    FCurrent:    TToken;
    FLookahead:  TToken;  { one-token lookahead }
    FLookahead2: TToken;  { two-token lookahead for generic disambiguation }
    FAhead:      array of TToken;  { tokens beyond FLookahead2 (FIFO), filled on
                                     demand by PeekTok for unbounded lookahead }
    FUsedUnits:  TStringList; { unit names from every 'uses' clause, plus implicit
                                'System' and the module's own name.  Consulted
                                purely as a syntactic name list to recognise
                                'UnitName.Symbol' — no symbol lookup. }
    { Names declared in the scopes enclosing the current point: parameters,
      variables, constants and types of the routines and blocks being parsed, the
      unit's or program's globals so far, and, inside a method, the members
      of its type.  A declared name shadows a unit of the same name, as in
      Delphi, so 'Name.Member' is then not unit-qualified
      (BUG-20261214-local-named-system-resolves-as-unit).  A stack: a
      routine or block truncates it back to its length on entry. }
    FScopeNames: TStringList;
    { Class and record types declared so far, by name, with their definition
      (not owned), so a method implementation can declare its type's members
      and those of ancestors declared in the same source. }
    FTypeDefs:   TStringList;
    FBoundNames: TStringList; { non-owning ref to the current module's
                                BoundNames; nil outside a module }
    FLinkLibs:   TObjectList; { non-owning ref to the current TUnit/TProgram.LinkLibs;
                                external 'lib' decls append a TLinkLibDecl here as they
                                are parsed (any section). nil outside a unit/program. }
    FGenericTypeDepth: Int; { > 0 while parsing the body of a generic record /
                                  class template.  `class operator` declarations
                                  are rejected there: operator resolution would
                                  need per-instantiation FMethodGroups keying and
                                  a generic-template .bif round-trip, neither of
                                  which is designed yet. }
    { The depth of expressions, held to MaxExprDepth.  FExprNest counts the
      factors being parsed, one inside the other; FDeepest is the deepest
      subexpression finished inside the factor being parsed; FResultDepth
      is the depth of the expression the last parse function returned. }
    FExprNest: Int;
    FDeepest: Int;
    FResultDepth: Int;
    { The statements being parsed, one inside the other, held to
      MaxStmtDepth. }
    FStmtNest: Int;

    { Record a 'link library X' dependency on the unit/program being parsed. }
    procedure AddLinkLib(const ALibName: string; ALine, ACol: Int);
    procedure NoteBoundName(ADecl: TMethodDecl);
    function  IsUsedUnit(const AName: string): Boolean;
    { The comma or bracket that ends the dimension when it is only the name of
      an index type (TE, U.TE), else tkEOF. }
    function  IndexTypeEnd: TTokenKind;
    function  IsUnitPrefix(const AName: string): Boolean;
    { Scope tracking for unit-name shadowing: see FScopeNames. }
    procedure DeclareName(const AName: string);
    procedure DeclareNames(ANames: TStringList);
    procedure DeclareMembersOf(const ATypeName: string);
    procedure DeclareParams(AParams: TObjectList);
    procedure PopScopeNames(AMark: Int);
    { Unbounded lookahead, exposed as scalar accessors (0 = FCurrent).  A
      TToken-returning peek is deliberately avoided — TToken carries a managed
      string, and returning it by value would create transient managed records
      in the hot matcher path. }
    procedure EnsureAhead(N: Int);
    function  PeekKindAt(N: Int): TTokenKind;
    { The token AOpen positions ahead is '(': the group it opens holds a
      comma at its own level, so it is a value list -- Pascal has no comma
      operator }
    function  ParenGroupHasTopComma(AOpen: Int): Boolean;
    { FCurrent is '(': it, or a group opening it directly (a row of a
      multi-dimensional value), holds a comma at its own level }
    function  ParenOpensValueList(): Boolean;
    function  PeekValueAt(N: Int): string;
    function  PeekLineAt(N: Int): Int;
    function  PeekColAt(N: Int): Int;
    { True when the '<' at lookahead position APos opens a generic
      type-argument list: well formed, closed by '>', and followed by '.' or
      '('.  Scans ahead without consuming anything. }
    function  GenericArgsAhead(APos: Int): Boolean;
    { When GenericArgsAhead(0), consume the type-argument list and append it
      to AName ('Pick' -> 'Pick<Int>'), the form the semantic pass
      instantiates a generic method or function from. }
    procedure FoldGenericArgs(var AName: string);
    function  TryCollapseUnitQualifier(var AName: string;
                                       var ALine, ACol: Int;
                                       out AUnit: string): Boolean;
    procedure Advance;
    function  PeekKind(): TTokenKind;
    function  PeekKind2(): TTokenKind;  { two tokens ahead }
    procedure Expect(AKind: TTokenKind);
    { an FPC/Delphi construct Blaise omits: raise its targeted message }
    procedure RejectForeignConstruct;
    { True when the current token is a calling-convention directive Blaise
      removed (stdcall, safecall, register, pascal). }
    function  IsRemovedCallingConvention: Boolean;
    { Raise the targeted message for a removed calling-convention directive. }
    procedure RejectCallingConvention;
    function  Check(AKind: TTokenKind): Boolean;
    function  CheckUnitNamePart: Boolean;
    function  ParseTypeName: string;  { reads Ident optionally followed by '<' ArgList '>' }
    function  ParseQualifiedIdent: string;  { Ident ('.' Ident)* -- an is/as type operand }
    function  SubrangeAhead: Boolean; { the right side of a type declaration is a subrange: lo..hi }
    function  LiteralSubrangeAhead: Boolean; { a subrange with two integer literals }
    function  ParseSubrangeDef: TTypeAliasDef;
    function  ParseSetSubrange: string;
    function  ParseIntegerSubrangeBaseType(out ALo, AHi: Int64): string; { parse lo..hi, return narrowest fitting standard integer type and the bounds }
    { a name, qualified by a type and a unit: K, TEnum.Member, Unit.TEnum.Member }
    function  ReadQualifiedName: string;
    function  ReadConstBoundText: string;  { read an array bound: literal, ident, or expr }
    function  ParseAnonEnumName: string;  { parse '(a,b,c)' → encoded member-list string }

    function  ParseProgram: TProgram;
    procedure ParseUsesList(AList: TStringList);
    procedure ParseUses(AProg: TProgram);
    function  ParseBlock: TBlock;
    function  ParseAsmBody: TBlock;
    procedure ParseTypeSection(ABlock: TBlock);
    procedure ParseTypeDecl(ABlock: TBlock);
    { Parse one type declaration into an arbitrary list.  ParseTypeDecl is the
      TBlock-shaped wrapper; this is the form a nested `type` section inside a
      class/record body uses, since it has no TBlock to write into (GH #175). }
    procedure ParseTypeDeclInto(AList: TObjectList);
    { Parse a `type` section inside a class or record body: the `type` keyword
      followed by one or more type declarations, each appended to AList and
      stamped with AVis.  Stops at the next member-section keyword or `end`. }
    procedure ParseNestedTypeSection(AList: TObjectList;
                                     AVis: TMemberVisibility);
    { True when the CURRENT token begins a member-section qualifier —
      private/protected/public/published, or `strict`/`static` acting as one.
      These are contextual identifiers, so a nested `type` section must stop
      on them rather than read them as the next type's name. }
    function AtMemberSectionKeyword: Boolean;
    function SectionOpensBody(): Boolean;
    { AVars receives the record constants of the section, which are lowered
      to read-only initialised variables; nil in a class or record body,
      where a record constant is rejected. }
    procedure ParseConstBlock(AList: TObjectList; AVars: TObjectList);
    function  AtRecordAggregate(): Boolean;
    function  AtRecordList(): Boolean;
    procedure ParseRecordAggregate(CD: TConstDecl);
    procedure ParseAggregateValue(CD: TConstDecl);
    function  ConstArrayTypeName(CD: TConstDecl): string;
    { Stamp AVis onto every TConstDecl appended to AList from AFromIdx onward.
      ParseConstBlock appends without knowing the enclosing visibility section,
      so a class/record body records the section's visibility afterwards — the
      same shape already used for fields (see the FieldIdx loop in
      ParseRecordDef).  Without this a `private const` loses its visibility at
      parse time and cannot be enforced downstream (GH #175 Stage 0). }
    procedure StampConstVisibility(AList: TObjectList; AFromIdx: Int;
                                   AVis: TMemberVisibility);
    procedure ParseConstArrayType(CD: TConstDecl);
    procedure ReadConstArrayDim(CD: TConstDecl);
    procedure ParseConstArrayScalar(CD: TConstDecl);
    procedure ParseConstArrayGroup(CD: TConstDecl);
    procedure ParseConstValue(CD: TConstDecl);
    { The integer literal S written after a unary minus, negated.  Its
      magnitude may be 2^63, whose negation Low(Int64) is the one Int64 value
      with no Int64 magnitude; anything larger is a parse error. }
    function  NegatedIntLiteral(const S: string): Int64;
    { The integer literal S, negated when ANegative }
    function  SignedIntLiteral(const S: string; ANegative: Boolean): Int64;
    function  IsConstExprOp(AKind: TTokenKind): Boolean;
    { At the '[' of a set literal that an operator follows, as in [a] + X. }
    function  SetLiteralIsOperand: Boolean;
    function  ConstRhsStartsIntExpr: Boolean;
    function  IsConstIntTypecastName(const AName: string): Boolean;
    { True when the array constant element at the current token is an
      expression, not a lone literal or name. }
    function  ArrayElementIsExpr: Boolean;
    { Refuse the member at the current token when the enumeration being parsed
      has it already, in any case. }
    procedure RejectDuplicateMember(AMembers: TStringList);
    { Read the enumeration member at the current token and return its ordinal:
      the one written after '=', else ANext.  One outside Int32, the type an
      enumeration is held in, is an error. }
    function  ParseMemberOrdinal(ANext: Int): Int;
    function  ParseEnumDef: TEnumTypeDef;
    function  ParseEnumForm: TEnumTypeDef;
    function  ParseSetDef: TSetTypeDef;
    function  ParseRecordDef: TRecordTypeDef;
    function  ParseProceduralTypeDef: TProceduralTypeDef;
    procedure ParseProcTypeConvention(ADef: TProceduralTypeDef);
    procedure RejectCdeclReference(ADef: TProceduralTypeDef);
    { An inline procedural type in a type position, as its encoded name }
    function  ParseInlineProcTypeName: string;
    function  ParseGenericName: string;  { reads IDENT optionally followed by '<' TypeArgs '>' }
    function  ParseClassDef: TClassTypeDef;
    function  ParseInterfaceDef: TInterfaceTypeDef;
    procedure ParseFieldDecl(AFields: TObjectList);
    procedure ParseAttributeList(AAttrs: TStringList; AUses: TObjectList = nil);
    function  ParsePropertyDecl: TPropertyDecl;
    function  ParseMethodDecl(IsFunction: Boolean; ACanHaveNestedProcs: Boolean = False;
                              AIsOperator: Boolean = False): TMethodDecl;
    { True when the token stream is at `class operator` — the only position in
      which the operator NAME identifiers (Add, Equal, ...) are special. }
    function  AtClassOperator: Boolean;
    { True when the token stream is at a Delphi/FPC `class function`,
      `class procedure`, `class var`, `class property` or class constructor or
      destructor: a member of the type itself, which Blaise declares `static`. }
    function  AtClassKeywordMember: Boolean;
    { Reject the member AtClassKeywordMember found, naming `static`. }
    procedure RejectClassKeywordMember;
    { Reject FPC's global `operator + (...)`, naming class operator. }
    procedure RejectGlobalOperator;
    { Consume `class operator`, parse the decl through ParseMethodDecl, then
      validate the operator name and arity.  ACanHaveNestedProcs is passed
      through for out-of-line bodies. }
    function  ParseClassOperatorDecl(ACanHaveNestedProcs: Boolean = False): TMethodDecl;
    procedure ParseParamList(AParams: TObjectList);
    procedure ParseStandaloneDecl(ABlock: TBlock);
    procedure ParseVarBlock(ABlock: TBlock);
    procedure ParseVarDecl(ABlock: TBlock; AIsThreadVar: Boolean = False);
    procedure ParseStmtList(ABlock: TBlock);
    function  ParseStmt: TASTStmt;
    function  ParseStmtBody: TASTStmt;
    { Refuses a statement whose target or receiver chains deeper than
      MaxExprDepth: the statement parsers build those chains in loops. }
    procedure CheckStmtChain(AStmt: TASTStmt);
    function  ParseIfStmt: TIfStmt;
    function  ParseWhileStmt: TWhileStmt;
    function  ParseRepeatStmt: TRepeatStmt;
    function  ParseForStmt: TASTStmt;
    function  ParseTryStmt: TASTStmt;
    function  ParseExceptHandlerClause: TExceptHandlerClause;
    procedure ParseBodyInto(ATarget: TCompoundStmt; AStop1, AStop2: TTokenKind);
    function  ParseRaiseStmt: TRaiseStmt;
    function  ParseInheritedStmt: TInheritedCallStmt;
    function  ParseCaseLabel: TASTExpr;
    function  ParseCaseStmt: TCaseStmt;
    function  ParseForwardDecl(IsFunction: Boolean): TMethodDecl;
    function  ParseCompoundStmt: TCompoundStmt;
    function  ParseBlockVarDeclStmt: TASTStmt;
    function  ParseExpr: TASTExpr;
    function  ParseAnonMethodLiteral: TAnonMethodExpr;
    { Terse lambda: 'x -> expr', '(a, b) -> expr', '(a: T) -> begin ... end'.
      Desugars to a TAnonMethodExpr with IsArrow set; untyped params and the
      return type are filled by target-typed inference (Phase 9a). }
    function  ParseArrowLambda: TAnonMethodExpr;
    { True when the token stream at the current position starts an arrow
      lambda: 'ident ->' or a parenthesised (possibly empty) parameter list
      whose matching ')' is immediately followed by '->'. }
    function  ArrowLambdaAhead: Boolean;
    function  ParseSetOrArrayElement: TASTExpr;
    function  ParseAddSub: TASTExpr;
    function  ParseTerm: TASTExpr;
    function  ParseFactor: TASTExpr;
    function  ParseFactorBody: TASTExpr;
    { Refuses ADepth beyond MaxExprDepth, at ALine and ACol. }
    procedure CheckExprDepth(ADepth, ALine, ACol: Int);
    { The depth of a binary operation whose left operand is ALeft deep
      and whose right operand was the last parsed: an operator of a chain
      adds no level.  ALine and ACol are the operator's. }
    function  ChainDepth(ALeft: Int): Int;
    { Ends a chain ADepth deep: the result of the parse function, and a
      part of the factor being parsed. }
    procedure EndChain(ADepth: Int);
    { One more link of a chain parsed in a loop (A.B.C, a statement's
      target): ADepth, the depth below the link, grows by one, and the
      link above it is refused beyond MaxExprDepth. }
    procedure ChainLink(var ADepth: Int; ALine, ACol: Int);
    { ABaseDepth is the depth of ABase. }
    function  ParsePostfixChain(ABase: TASTExpr; ABaseDepth: Int): TASTExpr;
    procedure ParseArgList(ACall: TProcCall);
    { One call argument.  Inside Write / WriteLn an argument may carry a
      field width and, for a real, a decimal count -- X:W or X:W:D -- which
      becomes the internal call __WriteFmt(X, W[, D]) for the semantic pass
      to lower. }
    function ParseCallArg(const ACallee: string): TASTExpr;
    procedure ParseMethodCallArgList(ACall: TMethodCallStmt);
    function  ParseExprCallStmt(ACallee: TASTExpr; ALine, ACol: Int): TASTStmt;
    function  CallChainStmt(AExpr: TASTExpr; ALine, ACol: Int): TASTStmt;
    function  MethodCallStmtAsExpr(AMCall: TMethodCallStmt): TMethodCallExpr;
    function  ChainTailStmt(ABase: TASTExpr; const ARootName: string;
      ALine, ACol: Int): TASTStmt;
    function  FoldFieldSubscript(ASub: TStringSubscriptExpr): TASTExpr;
    function  ParseIndexTail(ABase: TASTExpr): TASTExpr;
    function  FieldIndexChainStmt(AAssign: TFieldAssignment;
      const ARootName: string; ALine, ACol: Int): TASTStmt;
  public
    constructor Create(ALexer: TLexer);
    { AName counts as named in a uses clause: for a text taken from a source
      that uses it. }
    procedure AddUsedUnit(const AName: string);
    destructor Destroy; override;
    function Parse: TProgram;
    function ParseUnit: TUnit;
    { True iff the primed first token is `unit` — caller forks to
      ParseUnit instead of Parse.  Safe to call straight after Create. }
    function IsUnitTopLevel: Boolean;
  end;

implementation

{ `static var A, B: T`: one declaration per name, since each names its slot
  (TFieldDecl.ClassVarEmitName). }
procedure SplitStaticVars(AFields: TObjectList; AFrom: Int);
var
  I: Int;
  F, One: TFieldDecl;
begin
  for I := AFrom to AFields.Count - 1 do
  begin
    F := TFieldDecl(AFields.Items[I]);
    while F.IsClassVar and (F.Names.Count > 1) do
    begin
      One := TFieldDecl.Create();
      One.Names.Add(F.Names.Strings[1]);
      F.Names.Delete(1);
      One.TypeName := F.TypeName;
      One.Attributes.AddStrings(F.Attributes);
      One.IsClassVar := True;
      One.Visibility := F.Visibility;
      One.Line := F.Line;
      One.Col := F.Col;
      AFields.Add(One);
    end;
  end;
end;

constructor TParser.Create(ALexer: TLexer);
begin
  inherited Create();
  FLexer      := ALexer;
  FUsedUnits  := TStringList.Create();
  { 'System' is implicitly used by every compilation unit. }
  FUsedUnits.Add('System');
  FScopeNames := TStringList.Create();
  FScopeNames.CaseSensitive := False;
  FTypeDefs   := TStringList.Create();
  FTypeDefs.CaseSensitive := False;
  FCurrent    := FLexer.Next();
  FLookahead  := FLexer.Next();
  FLookahead2 := FLexer.Next();
end;

destructor TParser.Destroy;
begin
  FUsedUnits.Free();
  FScopeNames.Free();
  FTypeDefs.Free();
  inherited Destroy();
end;

procedure TParser.Advance;
var
  I: Int;
begin
  FCurrent    := FLookahead;
  FLookahead  := FLookahead2;
  { Drain the on-demand lookahead buffer first (tokens PeekTok pre-read), so
    consumption order is preserved; fall back to the lexer when it is empty. }
  if Length(FAhead) > 0 then
  begin
    FLookahead2 := FAhead[0];
    for I := 1 to High(FAhead) do
      FAhead[I - 1] := FAhead[I];
    SetLength(FAhead, Length(FAhead) - 1);
  end
  else
    FLookahead2 := FLexer.Next();
end;

function TParser.PeekKind(): TTokenKind;
begin
  Result := FLookahead.Kind;
end;

function TParser.PeekKind2(): TTokenKind;
begin
  Result := FLookahead2.Kind;
end;

{ Ensure the on-demand lookahead buffer holds enough tokens that conceptual
  index N (>= 3) maps to FAhead[N - 3].  Tokens are pulled from the lexer and
  held (FIFO) until consumed by Advance.  Lets the unit-qualifier matcher
  inspect a whole dotted chain of any depth before consuming any of it. }
procedure TParser.EnsureAhead(N: Int);
var
  T: TToken;
begin
  while Length(FAhead) < (N - 2) do
  begin
    T := FLexer.Next();
    SetLength(FAhead, Length(FAhead) + 1);
    FAhead[High(FAhead)] := T;
  end;
end;

{ Kind of the token N positions ahead of FCurrent (0=FCurrent, 1=FLookahead,
  2=FLookahead2, 3+ from FAhead). }
function TParser.PeekKindAt(N: Int): TTokenKind;
begin
  case N of
    0: Exit(FCurrent.Kind);
    1: Exit(FLookahead.Kind);
    2: Exit(FLookahead2.Kind);
  end;
  EnsureAhead(N);
  Result := FAhead[N - 3].Kind;
end;

function TParser.ParenGroupHasTopComma(AOpen: Int): Boolean;
var
  N, Depth: Int;
  K: TTokenKind;
begin
  Result := False;
  Depth := 1;
  N := AOpen + 1;
  while True do
  begin
    K := PeekKindAt(N);
    if K = tkEOF then
      Exit;
    if (K = tkLParen) or (K = tkLBracket) then
      Inc(Depth)
    else if (K = tkRParen) or (K = tkRBracket) then
    begin
      Dec(Depth);
      if Depth = 0 then
        Exit;
    end
    else if (K = tkComma) and (Depth = 1) then
      Exit(True);
    Inc(N);
  end;
end;

function TParser.ParenOpensValueList(): Boolean;
var
  N: Int;
begin
  Result := False;
  N := 0;
  while PeekKindAt(N) = tkLParen do
  begin
    if ParenGroupHasTopComma(N) then
      Exit(True);
    Inc(N);
  end;
end;

{ Value text of the token N positions ahead. }
function TParser.PeekValueAt(N: Int): string;
begin
  case N of
    0: Exit(FCurrent.Value);
    1: Exit(FLookahead.Value);
    2: Exit(FLookahead2.Value);
  end;
  EnsureAhead(N);
  Result := FAhead[N - 3].Value;
end;

function TParser.PeekLineAt(N: Int): Int;
begin
  case N of
    0: Exit(FCurrent.Line);
    1: Exit(FLookahead.Line);
    2: Exit(FLookahead2.Line);
  end;
  EnsureAhead(N);
  Result := FAhead[N - 3].Line;
end;

function TParser.PeekColAt(N: Int): Int;
begin
  case N of
    0: Exit(FCurrent.Col);
    1: Exit(FLookahead.Col);
    2: Exit(FLookahead2.Col);
  end;
  EnsureAhead(N);
  Result := FAhead[N - 3].Col;
end;

{ In an expression, IDENT '<' is either the start of generic type arguments
  (TList<Integer>.Create, Identity<Integer>(5)) or a comparison (A < B).
  Decide by scanning the whole would-be argument list before consuming any of
  it: each argument is IDENT ('.' IDENT)* with an optional nested list, the
  list closes with '>', and generic arguments are always followed by '.' or
  '('.  Anything else -- "A < B, C" or "A < B, 'x'" -- is a comparison.
  Peeking at a fixed two tokens (the previous rule) committed on "A < B,"
  and then failed (BUG-20261006-generic-lt-comma-parse). }
function TParser.GenericArgsAhead(APos: Int): Boolean;
var
  P: Int;
  Depth: Int;
begin
  Result := False;
  if PeekKindAt(APos) <> tkLessThan then Exit;
  P := APos + 1;
  Depth := 1;
  while True do
  begin
    { one type argument: IDENT ('.' IDENT)* }
    if PeekKindAt(P) <> tkIdent then Exit;
    P := P + 1;
    while (PeekKindAt(P) = tkDot) and (PeekKindAt(P + 1) = tkIdent) do
      P := P + 2;
    if PeekKindAt(P) = tkLessThan then
    begin
      { a nested argument list opens; its first argument follows }
      Depth := Depth + 1;
      P := P + 1;
    end
    else
    begin
      { close every list that ends here }
      while PeekKindAt(P) = tkGreaterThan do
      begin
        Depth := Depth - 1;
        P := P + 1;
        if Depth = 0 then
        begin
          Result := PeekKindAt(P) in [tkDot, tkLParen];
          Exit;
        end;
      end;
      if PeekKindAt(P) <> tkComma then Exit;
      P := P + 1;
    end;
  end;
end;

procedure TParser.FoldGenericArgs(var AName: string);
begin
  if not GenericArgsAhead(0) then Exit;
  Advance();  { consume '<' }
  AName := AName + '<' + Self.ParseTypeName();
  while Check(tkComma) do
  begin
    Advance();
    AName := AName + ',' + Self.ParseTypeName();
  end;
  Expect(tkGreaterThan);
  AName := AName + '>';
end;

{ Case-insensitive membership test against the parsed 'uses' names. }
{ Append a 'link library ALibName' dependency to the unit/program being parsed.
  Duplicates are tolerated — the exporter dedupes when building the .bif set. }
procedure TParser.AddLinkLib(const ALibName: string; ALine, ACol: Int);
var
  LL: TLinkLibDecl;
begin
  if (FLinkLibs = nil) or (ALibName = '') then Exit;
  LL := TLinkLibDecl.Create();
  LL.LibName := ALibName;
  LL.Line := ALine;
  LL.Col  := ACol;
  FLinkLibs.Add(LL);
end;

{ Record the symbol that the external routine ADecl binds in a library. }
procedure TParser.NoteBoundName(ADecl: TMethodDecl);
begin
  if (FBoundNames = nil) or (ADecl.ExternalLib = '') then
    Exit;
  if ADecl.ExternalName <> '' then
    FBoundNames.Add(ADecl.ExternalName)
  else
    FBoundNames.Add(ADecl.Name);
end;

function TParser.IsUsedUnit(const AName: string): Boolean;
var
  I: Int;
begin
  for I := 0 to FUsedUnits.Count - 1 do
    if SameText(FUsedUnits.Strings[I], AName) then
      Exit(True);
  Result := False;
end;

{ True iff AName is a used unit OR a dotted prefix of one (some used unit equals
  AName or begins with 'AName.').  Lets the matcher stop extending a candidate
  the moment it can no longer complete any unit name. }
function TParser.IsUnitPrefix(const AName: string): Boolean;
var
  I: Int;
  U: string;
begin
  for I := 0 to FUsedUnits.Count - 1 do
  begin
    U := FUsedUnits.Strings[I];
    if SameText(U, AName) then Exit(True);
    { U begins with 'AName.' — StrHead is 0-based (Blaise strings are 0-indexed). }
    if (Length(U) > Length(AName) + 1) and
       SameText(StrHead(U, Length(AName) + 1), AName + '.') then Exit(True);
  end;
  Result := False;
end;

procedure TParser.DeclareName(const AName: string);
begin
  FScopeNames.Add(AName);
end;

procedure TParser.DeclareNames(ANames: TStringList);
var
  I: Int;
begin
  for I := 0 to ANames.Count - 1 do
    FScopeNames.Add(ANames.Strings[I]);
end;

procedure TParser.DeclareMembersOf(const ATypeName: string);
var
  Name: string;
  Idx, I, Depth: Int;
  Def: TObject;
  CD: TClassTypeDef;
  RD: TRecordTypeDef;
begin
  Name := ATypeName;
  Depth := 0;
  while (Name <> '') and (Depth < 64) do
  begin
    Idx := FTypeDefs.IndexOf(Name);
    if Idx < 0 then Exit;
    Def := FTypeDefs.Objects[Idx];
    Name := '';
    if Def is TClassTypeDef then
    begin
      CD := TClassTypeDef(Def);
      for I := 0 to CD.Fields.Count - 1 do
        Self.DeclareNames(TFieldDecl(CD.Fields.Items[I]).Names);
      for I := 0 to CD.Methods.Count - 1 do
        Self.DeclareName(TMethodDecl(CD.Methods.Items[I]).Name);
      for I := 0 to CD.Properties.Count - 1 do
        Self.DeclareName(TPropertyDecl(CD.Properties.Items[I]).Name);
      for I := 0 to CD.ConstDecls.Count - 1 do
        Self.DeclareName(TConstDecl(CD.ConstDecls.Items[I]).Name);
      Name := CD.ParentName;
    end
    else if Def is TRecordTypeDef then
    begin
      RD := TRecordTypeDef(Def);
      for I := 0 to RD.Fields.Count - 1 do
        Self.DeclareNames(TFieldDecl(RD.Fields.Items[I]).Names);
      for I := 0 to RD.Methods.Count - 1 do
        Self.DeclareName(TMethodDecl(RD.Methods.Items[I]).Name);
      for I := 0 to RD.ConstDecls.Count - 1 do
        Self.DeclareName(TConstDecl(RD.ConstDecls.Items[I]).Name);
    end;
    Depth := Depth + 1;
  end;
end;

procedure TParser.DeclareParams(AParams: TObjectList);
var
  I: Int;
begin
  for I := 0 to AParams.Count - 1 do
    FScopeNames.Add(TMethodParam(AParams.Items[I]).ParamName);
end;

procedure TParser.PopScopeNames(AMark: Int);
begin
  while FScopeNames.Count > AMark do
    FScopeNames.Delete(FScopeNames.Count - 1);
end;

{ Recognise a unit-qualified reference 'Unit.Symbol' where Unit is the LONGEST
  dotted prefix (starting at AName) that exactly names a used unit and is
  followed by a trailing '.Symbol'.  The 'uses' name list bounds how far to
  scan, so any unit-name depth works (System.SysUtils.Foo, A.B.C.D.Sym, ...).

  Cursor on entry: AName has just been consumed, so FCurrent is the '.' before
  the first extra component.  Component idents after AName therefore sit at peek
  indices 1, 3, 5, ... with the separating dots at 0, 2, 4, ...

  On a match the unit name and its trailing dot are consumed, AName/ALine/ACol
  become the bare Symbol (cursor left just past it), and the caller proceeds as
  if it had read an unqualified reference.  On no match NOTHING is consumed, so
  a same-prefixed record/field chain (My.Pkg := x) is left intact — the required
  trailing '.Symbol' is what distinguishes the two. }
function TParser.TryCollapseUnitQualifier(var AName: string;
  var ALine, ACol: Int; out AUnit: string): Boolean;
var
  Cand, BestUnit: string;
  Comps, BestComps, J, DotIdx, IdentIdx: Int;
begin
  Result := False;
  AUnit  := '';
  BestUnit := '';
  { A declared name shadows a unit of the same name: 'Name.Member' is then a
    member of that variable, constant or field. }
  if FScopeNames.IndexOf(AName) >= 0 then Exit;
  Cand := AName;
  Comps := 0;
  if IsUsedUnit(Cand) then
  begin
    BestComps := 0;
    BestUnit  := Cand;
  end
  else
    BestComps := -1;
  { Greedily absorb '.ident' components while the candidate stays a viable unit
    prefix; remember the longest position that is an exact used-unit match. }
  J := 1;
  while True do
  begin
    DotIdx   := 2 * (J - 1);
    IdentIdx := 2 * J - 1;
    if (PeekKindAt(DotIdx) <> tkDot) or (PeekKindAt(IdentIdx) <> tkIdent) then
      Break;
    if not IsUnitPrefix(Cand + '.' + PeekValueAt(IdentIdx)) then
      Break;
    Cand := Cand + '.' + PeekValueAt(IdentIdx);
    Comps := J;
    if IsUsedUnit(Cand) then
    begin
      BestComps := Comps;
      BestUnit  := Cand;
    end;
    Inc(J);
  end;
  if BestComps < 0 then Exit;  { AName does not lead to a used unit }
  { A trailing '.Symbol' must follow the matched unit, else this is a bare unit
    reference or a same-prefixed value chain — leave it for the normal parser. }
  DotIdx   := 2 * BestComps;
  IdentIdx := 2 * BestComps + 1;
  if (PeekKindAt(DotIdx) <> tkDot) or (PeekKindAt(IdentIdx) <> tkIdent) then
    Exit;
  AName := PeekValueAt(IdentIdx);
  ALine := PeekLineAt(IdentIdx);
  ACol  := PeekColAt(IdentIdx);
  AUnit := BestUnit;
  for J := 1 to IdentIdx + 1 do Advance();  { consume unit name, dot, symbol }
  Result := True;
end;

function TParser.ReadQualifiedName: string;
begin
  Result := FCurrent.Value;
  Expect(tkIdent);
  while Check(tkDot) and (PeekKind() = tkIdent) do
  begin
    Advance();
    Result := Result + '.' + FCurrent.Value;
    Advance();
  end;
end;

procedure TParser.AddUsedUnit(const AName: string);
begin
  FUsedUnits.Add(AName);
end;

function TParser.IndexTypeEnd: TTokenKind;
var
  N: Int;
begin
  if not Check(tkIdent) then Exit(tkEOF);
  N := 1;
  while (PeekKindAt(N) = tkDot) and (PeekKindAt(N + 1) = tkIdent) do
    N := N + 2;
  Result := PeekKindAt(N);
  if (Result <> tkComma) and (Result <> tkRBracket) then
    Result := tkEOF;
end;

function TParser.ReadConstBoundText: string;
var
  Depth: Int;
begin
  Result := '';
  Depth := 0;
  while True do
  begin
    if (Depth = 0) and ((Check(tkDotDot)) or (Check(tkRBracket))
       or (Check(tkComma)) or Check(tkSemicolon) or Check(tkRParen)
       or Check(tkEquals)) then
      Break;
    if Check(tkLParen) then
    begin
      Depth := Depth + 1;
      Result := Result + '(';
      Advance();
    end
    else if Check(tkRParen) then
    begin
      Depth := Depth - 1;
      Result := Result + ')';
      Advance();
    end
    else if Check(tkIntLit) then
    begin
      Result := Result + FCurrent.Value;
      Advance();
    end
    else if Check(tkIdent) and SameText(FCurrent.Value, 'Ord') and
      (PeekKind() = tkLParen) and (PeekKind2() = tkStringLit) and
      (PeekKindAt(3) = tkRParen) then
    begin
      { Ord('a') goes into the text as the character's code: the text is
        split at brackets and dots later, which the literal may hold }
      Advance();
      Advance();
      if FCurrent.Value = '' then
        Result := Result + '0'
      else
        Result := Result + IntToStr(OrdAt(FCurrent.Value, 0));
      Advance();
      Advance();
    end
    else if Check(tkIdent) then
      Result := Result + Self.ReadQualifiedName()
    else if Check(tkMinus) then
    begin
      Result := Result + '-';
      Advance();
    end
    else if Check(tkPlus) then
    begin
      Result := Result + '+';
      Advance();
    end
    else if Check(tkStar) then
    begin
      Result := Result + '*';
      Advance();
    end
    else if Check(tkDiv) then
    begin
      Result := Result + ' div ';
      Advance();
    end
    else if Check(tkMod) then
    begin
      Result := Result + ' mod ';
      Advance();
    end
    else if Check(tkShl) then
    begin
      Result := Result + ' shl ';
      Advance();
    end
    else if Check(tkShr) then
    begin
      Result := Result + ' shr ';
      Advance();
    end
    else if Check(tkSar) then
    begin
      Result := Result + ' sar ';
      Advance();
    end
    else
      raise EParseError.Create(Format(
        'Expected constant bound expression at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
  if Result = '' then
    raise EParseError.Create(Format(
      'Expected constant bound expression at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
end;

{ Parse a type name, including generic instantiations.
  Returns 'Integer', 'TBox<Integer>', 'TPair<string,Integer>', etc.
  Spaces around commas are stripped for a canonical representation. }
function TParser.ParseTypeName: string;
var
  LStr, HStr, IdxName, ElemTypeName: string;
  Lows, Highs: TStringList;
  I: Int;
begin
  { Inline procedural type: 'procedure(...)', 'function(...): T', either with
    'of object', or 'reference to ...' (GH #222).  Encoded as a type-name
    string the semantic resolver decodes on demand. }
  if Check(tkProcedure) or Check(tkFunction) or
     (Check(tkIdent) and SameText(FCurrent.Value, 'reference') and
      (PeekKind() = tkTo)) then
    Exit(Self.ParseInlineProcTypeName());
  { Array type: static 'array[L..H] of T' or dynamic 'array of T' }
  if Check(tkArray) then
  begin
    Advance();  { consume 'array' }
    if Check(tkLBracket) then
    begin
      { Static array: array[L..H] of T (range-indexed) or
        array[TEnum] of T (ordinal-indexed).  Multi-dimensional with
        comma-separated dimensions: array[L1..H1, L2..H2] of T.  The
        multi-dim form is desugared into nested single-dimension arrays
        (array[L1..H1] of array[L2..H2] of T) so the rest of the pipeline
        sees only the already-supported nested form. }
      Advance();  { consume '[' }
      Lows := TStringList.Create();
      Highs := TStringList.Create();
      try
        repeat
          { An enum-type dimension is a bare identifier NOT followed by '..'
            (e.g. the TEnum dimensions in 'array[TEnum, 0..1]').  Encode BOTH
            bounds as self-describing markers '@L:TEnum' / '@H:TEnum' so the
            resolver derives low and high from the type — a full enum spans
            its MIN..MAX declared ordinal, an enum-subrange type spans its
            own ordinal bounds
            (GH #182; hardcoding low=0 mis-sized a subrange dimension).
            Only a name that ends the dimension is one: a low bound that
            starts with a name -- Low(Int8)..High(Int8), N - 1..M -- is a
            constant expression (BUG-20261124-high-type-array-bound). }
          if Self.IndexTypeEnd() <> tkEOF then
          begin
            IdxName := Self.ReadQualifiedName();
            Lows.Add('@L:' + IdxName);
            Highs.Add('@H:' + IdxName);
          end
          else
          begin
            Lows.Add(Self.ReadConstBoundText());
            Expect(tkDotDot);
            Highs.Add(Self.ReadConstBoundText());
          end;
          if not Check(tkComma) then
            Break;
          Advance();  { consume ',' — next dimension }
        until False;
        Expect(tkRBracket);
        Expect(tkOf);
        ElemTypeName := Self.ParseTypeName();
        { one index type alone: array[TEnum] of T }
        if (Lows.Count = 1) and (StrHead(Lows.Strings[0], 3) = '@L:') then
          Exit('array[@' + StrCopyTail(Lows.Strings[0], 3) + '] of ' + ElemTypeName);
        { Build nested type from the innermost dimension outwards. }
        Result := ElemTypeName;
        for I := Highs.Count - 1 downto 0 do
        begin
          LStr := Lows.Strings[I];
          HStr := Highs.Strings[I];
          Result := Format('array[%s..%s] of %s', [LStr, HStr, Result]);
        end;
      finally
        Lows.Free();
        Highs.Free();
      end;
    end
    else
    begin
      { Dynamic array: array of T }
      Expect(tkOf);
      ElemTypeName := Self.ParseTypeName();
      Result := 'array of ' + ElemTypeName;
    end;
    Exit;
  end;
  { Pointer-to type: '^TypeName' }
  if Check(tkCaret) then
  begin
    Advance();  { consume '^' }
    Result := '^' + Self.ParseTypeName();  { Self. forces recursive call, not result-var read }
    Exit;
  end;
  { Metaclass reference: 'class of TFoo' — encoded as 'class of <Name>'.
    The base class name is parsed via ParseTypeName so that 'class of
    TList<Integer>' (a metaclass of a generic instance) is also valid. }
  if Check(tkClass) then
  begin
    Advance();  { consume 'class' }
    Expect(tkOf);
    Exit('class of ' + Self.ParseTypeName());
  end;
  { Inline set type: 'set of <NamedEnum>' or 'set of (a, b, c)'.  The element
    is either a named enum (encoded as 'set of <Name>') or an anonymous enum
    written in place.  An anonymous enum is parsed and wrapped in a synthetic
    type declaration with a minted unique name; the declaration is staged in
    FPendingTypeDecls and flushed into the enclosing block so the normal type
    pass registers it.  The set then references that synthetic name. }
  if Check(tkSet) then
  begin
    Advance();  { consume 'set' }
    Expect(tkOf);
    if Check(tkLParen) and not Self.SubrangeAhead() then
      { Anonymous enum element: encode the member list directly in the type
        name as 'set of (a,b,c)'.  The semantic pass synthesises the enum and
        the set from this string on demand — no parser-side symbol table is
        needed, and the encoding is self-contained. }
      Exit('set of ' + Self.ParseAnonEnumName())
    else if Self.SubrangeAhead() then
      { 'set of 0..255', 'set of Lo..Hi', 'set of 1..N * 2' }
      Exit('set of ' + Self.ParseSetSubrange())
    else if Check(tkIdent) then
      { Named base type: 'set of Byte', 'set of Boolean', 'set of TEnum',
        'set of Unit.TEnum'. }
      Exit('set of ' + Self.ParseTypeName())
    else
      raise EParseError.Create(Format(
        'Expected enum type, integer subrange, or ''('' after ''set of'' ' +
        'at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
  if not Check(tkIdent) then
    raise EParseError.Create(Format('Expected type name at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  Self.RejectForeignConstruct();  { specialize TList<T> }
  Result := FCurrent.Value;
  Advance();
  { Qualified type name: 'UnitName.TypeName'.  The unit qualifier may itself
    be dotted (e.g. System.SysUtils.TFormatSettings).  A type is always the
    final identifier; the leading components name the (possibly dotted) unit.
    Carry the full dotted form through — the semantic type resolver strips the
    unit qualifier and resolves the tail via the uses chain. }
  while Check(tkDot) and (PeekKind() = tkIdent) do
  begin
    Advance();  { consume '.' }
    Result := Result + '.' + FCurrent.Value;
    Advance();
  end;
  if Check(tkLessThan) then
  begin
    Advance();  { consume '<' }
    Result := Result + '<';
    if not Check(tkIdent) then
      raise EParseError.Create(Format(
        'Expected type argument after ''<'' at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    { Each type argument is itself a (possibly-generic) type name, so recurse
      — this is what makes nested generics like TList<TList<Integer>> and
      TBox<TPair<Integer, string>> parse. }
    Result := Result + Self.ParseTypeName();
    while Check(tkComma) do
    begin
      Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format(
          'Expected type argument after '','' at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Result := Result + ',' + Self.ParseTypeName();
    end;
    Expect(tkGreaterThan);
    Result := Result + '>';
  end;
end;

function TParser.SubrangeAhead: Boolean;
var
  N, Depth: Int;
begin
  { `0..255`, `-10..10`, `First..Last`, `1..N * 2`, `(N + 1)..High(Byte)`: a
    '..' outside brackets before the declaration ends.  An enumeration
    `(A, B = 2)` and a type name have none.  Pure lookahead. }
  if not (Check(tkIntLit) or Check(tkMinus) or Check(tkPlus) or
          Check(tkIdent) or Check(tkLParen)) then
    Exit(False);
  Depth := 0;
  if Check(tkLParen) then
    Depth := 1;
  N := 1;
  repeat
    case PeekKindAt(N) of
      tkLParen: Inc(Depth);
      tkRParen:
        begin
          Dec(Depth);
          if Depth < 0 then
            Exit(False);
        end;
      tkDotDot:
        if Depth = 0 then
          Exit(True);
      tkSemicolon, tkEOF:
        Exit(False);
      tkEquals, tkComma:
        if Depth = 0 then
          Exit(False);
    end;
    Inc(N);
  until False;
end;

function TParser.LiteralSubrangeAhead: Boolean;
var
  N: Int;
begin
  N := 0;
  if Check(tkMinus) then
    N := 1;
  if (N = 0) and not Check(tkIntLit) then
    Exit(False);
  if (N = 1) and (PeekKindAt(1) <> tkIntLit) then
    Exit(False);
  if PeekKindAt(N + 1) <> tkDotDot then
    Exit(False);
  N := N + 2;
  if PeekKindAt(N) = tkMinus then
    N := N + 1;
  Result := (PeekKindAt(N) = tkIntLit) and (PeekKindAt(N + 1) = tkSemicolon);
end;

function TParser.ParseSetSubrange: string;
begin
  Result := Self.ReadConstBoundText();
  Expect(tkDotDot);
  Result := Result + '..' + Self.ReadConstBoundText();
end;

function TParser.ParseSubrangeDef: TTypeAliasDef;
begin
  { The name is an alias to the narrowest standard integer type that holds
    both bounds, which keeps record and array layout correct, while the value
    behaves as an ordinary integer at run time.  The bounds ride along so that
    the semantic pass can reject an out-of-range CONSTANT; there is no range
    check at run time. }
  Result := TTypeAliasDef.Create();
  Result.IsSubrange := True;
  if Self.LiteralSubrangeAhead() then
  begin
    Result.TypeName := Self.ParseIntegerSubrangeBaseType(Result.SubrangeLow,
      Result.SubrangeHigh);
    Exit;
  end;
  { Enumeration members or constant expressions: what they are only the
    semantic pass knows, so their text is kept and the base type left empty
    (ResolveSubrange). }
  Result.SubrangeLowName := Self.ReadConstBoundText();
  Expect(tkDotDot);
  Result.SubrangeHighName := Self.ReadConstBoundText();
end;

function TParser.ParseIntegerSubrangeBaseType(out ALo, AHi: Int64): string;
var
  Lo, Hi: Int64;
  Neg: Boolean;
begin
  { Parse `lo..hi` (each an integer literal, lo optionally negative) and return
    the name of the narrowest STANDARD integer type that holds both bounds.
    Blaise performs no range checking, so a named subrange is just an alias to
    this base type; the choice keeps record/array element layout correct
    (e.g. 0..255 is byte-sized). }
  Neg := False;
  if Check(tkMinus) then begin Neg := True; Advance(); end;
  if not Check(tkIntLit) then
    raise EParseError.Create(Format(
      'Expected integer literal as subrange lower bound at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  Lo := Self.SignedIntLiteral(FCurrent.Value, Neg);
  Advance();
  Expect(tkDotDot);
  Neg := False;
  if Check(tkMinus) then begin Neg := True; Advance(); end;
  if not Check(tkIntLit) then
    raise EParseError.Create(Format(
      'Expected integer literal as subrange upper bound at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  Hi := Self.SignedIntLiteral(FCurrent.Value, Neg);
  Advance();
  if Hi < Lo then
    raise EParseError.Create(Format(
      'Subrange %d..%d is descending at line %d col %d in %s',
      [Lo, Hi, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  ALo := Lo;
  AHi := Hi;
  Result := SubrangeBaseName(Lo, Hi);
end;

function TParser.ParseAnonEnumName: string;
var
  Members: TStringList;
begin
  { Encode an inline '(a, b, c)' enumeration as the literal text '(a,b,c)'
    (no whitespace).  The semantic pass parses the member list out of this
    string, synthesises the enum type and its member constants, and builds the
    enclosing set — so no symbol-table access is needed here in the parser. }
  Expect(tkLParen);
  Result := '(';
  if not Check(tkIdent) then
    raise EParseError.Create(Format('Expected enum member at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  Members := TStringList.Create();
  Members.Add(FCurrent.Value);
  Result := Result + FCurrent.Value;
  Advance();
  while Check(tkComma) do
  begin
    Advance();
    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected enum member at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Self.RejectDuplicateMember(Members);
    Members.Add(FCurrent.Value);
    Result := Result + ',' + FCurrent.Value;
    Advance();
  end;
  Expect(tkRParen);
  Result := Result + ')';
end;

{ "Recognise, reject, explain" (language-rationale.adoc): an FPC or Delphi
  construct Blaise deliberately omits is reported as what it is, with the
  Blaise form, instead of the unrelated error the parser would otherwise
  reach.  goto, label, generic and specialize are ordinary identifiers in
  Blaise, so each fires only on a following token no identifier use allows:

    goto <number|identifier>         label <number|identifier>
    specialize <identifier>          generic <identifier|procedure|function>
    with <identifier>

  Called where the keyword would otherwise be consumed as a name, and from
  Expect, so a construct met in a declaration section is caught too. }
function TParser.IsRemovedCallingConvention: Boolean;
begin
  Result := Check(tkIdent) and
    (SameText(FCurrent.Value, 'stdcall')  or
     SameText(FCurrent.Value, 'safecall') or
     SameText(FCurrent.Value, 'register') or
     SameText(FCurrent.Value, 'pascal'));
end;

procedure TParser.RejectCallingConvention;
var
  Word, Advice: string;
begin
  { cdecl is the only calling-convention directive: the distinctions the
    others drew exist only on 32-bit x86, and every 64-bit target treats them
    as the C convention or as noise (windows-x86_64-backend-design.adoc, D5).
    stdcall and safecall mark C interop, so they point to cdecl; register and
    pascal asked for the language's own convention, which is the default. }
  Word := LowerCase(FCurrent.Value);
  if (Word = 'stdcall') or (Word = 'safecall') then
    Advice := 'write ''cdecl'' for a routine in a C library or one that ' +
      'foreign code calls back'
  else
    Advice := 'delete it: a routine without a directive uses the Blaise ' +
      'convention, and ''cdecl'' is only for C interop';
  raise EParseError.Create(Format('''%s'' is not supported in Blaise: ' +
    '''cdecl'' is the only calling-convention directive; %s at line %d ' +
    'col %d in %s (see ADR-0018)',
    [Word, Advice, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
end;

procedure TParser.RejectForeignConstruct;
var
  Kw, Where: string;
begin
  if not Check(tkIdent) then
    Exit;
  Kw := FCurrent.Value;
  Where := Format(' at line %d col %d in %s',
    [FCurrent.Line, FCurrent.Col, FLexer.Filename]);
  if SameText(Kw, 'goto') and (PeekKind() in [tkIntLit, tkIdent]) then
    raise EParseError.Create('''goto'' is not supported in Blaise: use Exit ' +
      '(or Exit(Value)) to leave a routine, Break or Continue in a loop, and ' +
      'try ... finally for clean-up' + Where +
      ' (see ADR-0139)');
  if SameText(Kw, 'label') and (PeekKind() in [tkIntLit, tkIdent]) then
    raise EParseError.Create('''label'' declarations are not supported in ' +
      'Blaise, because there is no goto: use Exit (or Exit(Value)) to leave a ' +
      'routine, Break or Continue in a loop' + Where +
      ' (see ADR-0139)');
  if SameText(Kw, 'with') and (PeekKind() = tkIdent) then
    raise EParseError.Create('''with'' is not supported in Blaise: name the ' +
      'record or object in each access (R.Field), assigning a long ' +
      'expression to a local variable first' + Where +
      ' (see ADR-0140)');
  if SameText(Kw, 'specialize') and (PeekKind() = tkIdent) then
    raise EParseError.Create(Format('''specialize'' is not needed in Blaise: ' +
      'generics use the Delphi syntax, so write ''%s<...>'' without the ' +
      'keyword', [PeekValueAt(1)]) + Where);
  if SameText(Kw, 'generic') and (PeekKind() = tkIdent) then
    raise EParseError.Create(Format('''generic'' is not needed in Blaise: ' +
      'generics use the Delphi syntax, so declare ''%s<T> = ...'' without the ' +
      'keyword', [PeekValueAt(1)]) + Where);
  if SameText(Kw, 'generic') and (PeekKind() in [tkFunction, tkProcedure]) then
    raise EParseError.Create('''generic'' is not needed in Blaise: a generic ' +
      'routine is declared without the keyword, as in ' +
      '''function Name<T>(...)''' + Where);
end;

{ Called where a declaration may start, and when Expect fails, but not inside
  an expression, where `operator + 1` reads a variable named operator. }
procedure TParser.RejectGlobalOperator;
begin
  if not Check(tkIdent) then
    Exit;
  { FPC's global operator: `operator + (const A, B: TV): TV;`.  An operator
    symbol or word other than := and = may follow it, which no use of an
    identifier named `operator` allows.  After := or = (an assignment to a
    variable named operator, or a type named operator) it is a global
    operator only when a parameter declaration follows: `(const A ...` or
    `(A: ...`. }
  if SameText(FCurrent.Value, 'operator') and
     ((PeekKind() in [tkPlus, tkMinus, tkStar, tkSlash, tkDiv, tkMod,
                      tkNotEquals, tkLessThan, tkGreaterThan, tkLessEqual,
                      tkGreaterEqual, tkAnd, tkOr, tkXor, tkNot, tkIn, tkShl,
                      tkShr, tkSar]) or
      ((PeekKind() in [tkAssign, tkEquals]) and (PeekKind2() = tkLParen) and
       ((PeekKindAt(3) in [tkConst, tkVar, tkOut]) or
        ((PeekKindAt(3) = tkIdent) and (PeekKindAt(4) = tkColon))))) then
    raise EParseError.Create('A global operator is not supported in Blaise: ' +
      'declare it inside the record or class it works on, as a class ' +
      'operator (class operator Add(const A, B: TV): TV) at line ' +
      Format('%d col %d in %s', [FCurrent.Line, FCurrent.Col,
      FLexer.Filename]) + ' (see ADR-0128)');
end;

procedure TParser.Expect(AKind: TTokenKind);
var
  gotName, gotDetail: string;
begin
  if FCurrent.Kind <> AKind then
  begin
    Self.RejectForeignConstruct();
    Self.RejectGlobalOperator();
    gotName := TokenKindName(FCurrent.Kind);
    if FCurrent.Value <> gotName then
      gotDetail := ' (''' + FCurrent.Value + ''')'
    else
      gotDetail := '';
    raise EParseError.Create(Format(
      'Expected ''%s'' but got ''%s''%s at line %d col %d in %s',
      [TokenKindName(AKind), gotName, gotDetail,
       FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
  Advance();
end;

function TParser.Check(AKind: TTokenKind): Boolean;
begin
  Result := FCurrent.Kind = AKind;
end;

function TParser.CheckUnitNamePart: Boolean;
begin
  Result := (FCurrent.Kind = tkIdent) or
            (FCurrent.Kind in [tkInitialization, tkFinalization, tkProgram,
              tkUses, tkType, tkRecord, tkClass, tkProcedure, tkFunction,
              tkVar, tkBegin, tkEnd, tkIf, tkThen, tkElse, tkWhile, tkDo,
              tkFor, tkTo, tkDownto, tkRepeat, tkUntil, tkTry, tkFinally,
              tkExcept, tkRaise, tkNil, tkUnit, tkIntf, tkImplementation,
              tkVirtual, tkOverride, tkExternal, tkIs, tkAs, tkAnd, tkOr,
              tkNot, tkExit, tkBreak, tkContinue, tkInherited, tkCase,
              tkOf, tkArray, tkSet, tkIn, tkShl, tkShr, tkSar, tkXor, tkConst,
              tkOut, tkConstructor, tkDestructor, tkDiv, tkMod,
              tkThreadvar]);
end;

{ ------------------------------------------------------------------ }

function TParser.Parse: TProgram;
begin
  Result := ParseProgram();
end;

function TParser.IsUnitTopLevel: Boolean;
begin
  Result := FCurrent.Kind = tkUnit;
end;

function TParser.ParseProgram: TProgram;
begin
  Result := TProgram.Create();
  FLinkLibs := Result.LinkLibs;   { collect external 'lib' deps into the program }
  FBoundNames := Result.BoundNames;
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;

    Expect(tkProgram);

    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected program name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Result.Name := FCurrent.Value;
    Advance();
    { The program's own name qualifies its own declarations (P.Total), as a
      used unit's name qualifies that unit's (ADR-0117). }
    FUsedUnits.Add(Result.Name);

    Expect(tkSemicolon);

    if Check(tkUses) then
      ParseUses(Result);

    Result.Block := ParseBlock();

    Expect(tkDot);

    if not Check(tkEOF) then
      raise EParseError.Create(Format(
        'Unexpected tokens after program end at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  except
    Result.Free();
    raise;
  end;
end;

procedure TParser.ParseUsesList(AList: TStringList);
var
  UName: string;
begin
  Expect(tkUses);
  if not CheckUnitNamePart() then
    raise EParseError.Create(Format('Expected unit name after ''uses'' at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  UName := FCurrent.Value;
  Advance();
  while Check(tkDot) do
  begin
    Advance();
    if not CheckUnitNamePart() then
      raise EParseError.Create(Format('Expected identifier after ''.'' in unit name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    UName := UName + '.' + FCurrent.Value;
    Advance();
  end;
  AList.Add(UName);
  FUsedUnits.Add(UName);
  while Check(tkComma) do
  begin
    Advance();
    if not CheckUnitNamePart() then
      raise EParseError.Create(Format('Expected unit name after '','' at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    UName := FCurrent.Value;
    Advance();
    while Check(tkDot) do
    begin
      Advance();
      if not CheckUnitNamePart() then
        raise EParseError.Create(Format('Expected identifier after ''.'' in unit name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      UName := UName + '.' + FCurrent.Value;
      Advance();
    end;
    AList.Add(UName);
    FUsedUnits.Add(UName);
  end;
  Expect(tkSemicolon);
end;

procedure TParser.ParseUses(AProg: TProgram);
begin
  ParseUsesList(AProg.UsedUnits);
end;

function TParser.ParseBlock: TBlock;
var
  Mark: Int;
begin
  Mark := FScopeNames.Count;
  Result := TBlock.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;

    { Accept any number of type/var/procedure/function sections in any order,
      as required when concatenating multiple Pascal units into one file. }
    while Check(tkType) or Check(tkVar) or Check(tkThreadVar) or
          Check(tkProcedure) or Check(tkFunction) or Check(tkConst) or
          Check(tkConstructor) or Check(tkDestructor) or
          AtClassOperator() or AtClassKeywordMember() or
          (Check(tkIdent) and SameText(FCurrent.Value, 'static') and
           (PeekKind() in [tkFunction, tkProcedure])) do
    begin
      if AtClassKeywordMember() then
        RejectClassKeywordMember();
      if Check(tkType) then
        ParseTypeSection(Result)
      else if Check(tkVar) or Check(tkThreadVar) then
        ParseVarBlock(Result)
      else if Check(tkConst) then
        ParseConstBlock(Result.ConstDecls, Result.Decls)
      else
        ParseStandaloneDecl(Result);
    end;

    Expect(tkBegin);
    ParseStmtList(Result);
    Expect(tkEnd);
    Self.PopScopeNames(Mark);
  except
    Result.Free();
    raise;
  end;
end;

{ ------------------------------------------------------------------ }
{ Type section                                                        }
{ ------------------------------------------------------------------ }

procedure TParser.ParseTypeSection(ABlock: TBlock);
begin
  Expect(tkType);
  while (Check(tkIdent) or Check(tkLBracket)) and
        { Stop the type section at a leading `static function/procedure` — that
          is an out-of-line static-method implementation, not a type decl. }
        not (Check(tkIdent) and SameText(FCurrent.Value, 'static') and
             (PeekKind() in [tkFunction, tkProcedure])) do
    ParseTypeDecl(ABlock);
end;

procedure TParser.ParseTypeDecl(ABlock: TBlock);
begin
  Self.ParseTypeDeclInto(ABlock.TypeDecls);
end;

function TParser.AtMemberSectionKeyword: Boolean;
begin
  Result := False;
  if not Check(tkIdent) then Exit;
  if SameText(FCurrent.Value, 'private') or
     SameText(FCurrent.Value, 'protected') or
     SameText(FCurrent.Value, 'public') or
     SameText(FCurrent.Value, 'published') then
    Exit(True);
  { `strict` qualifies private/protected; `static` qualifies a var/const/
     routine section.  Both are ordinary identifiers elsewhere, so each is a
     section keyword only in front of the token that makes it one. }
  if SameText(FCurrent.Value, 'strict') and (PeekKind() = tkIdent) and
     (SameText(PeekValueAt(1), 'private') or
      SameText(PeekValueAt(1), 'protected')) then
    Exit(True);
  if SameText(FCurrent.Value, 'static') and
     (PeekKind() in [tkVar, tkConst, tkFunction, tkProcedure]) then
    Exit(True);
end;

{ At a var, const or type straight after a method heading in a type
  declaration: True when it opens the method's inline body (its locals,
  then `begin`), False when it opens the next section of the type.  Scans
  ahead without consuming: the first `begin` outside a local record or
  class means a body; the type's `end`, or the start of another member (a
  routine after a `;`, a constructor, a visibility section, a property)
  means a section. }
function TParser.SectionOpensBody(): Boolean;
var
  N, Depth: Int;
  K, Prev: TTokenKind;
  V: string;
begin
  Depth := 0;
  N := 1;
  Prev := PeekKindAt(0);
  while True do
  begin
    K := PeekKindAt(N);
    case K of
      tkEOF:
        Exit(False);
      tkBegin:
        if Depth = 0 then
          Exit(True);
      tkRecord:
        Depth := Depth + 1;
      tkClass:
        if (Prev = tkEquals) and not (PeekKindAt(N + 1) in [tkOf, tkSemicolon]) then
          Depth := Depth + 1
        else if (Depth = 0) and (Prev = tkSemicolon) then
          Exit(False);
      tkEnd:
        if Depth = 0 then
          Exit(False)
        else
          Depth := Depth - 1;
      tkConstructor, tkDestructor:
        if Depth = 0 then
          Exit(False);
      tkProcedure, tkFunction:
        if (Depth = 0) and (Prev = tkSemicolon) then
          Exit(False);
      tkIdent:
        if (Depth = 0) and (Prev = tkSemicolon) and
           not (PeekKindAt(N + 1) in [tkColon, tkEquals, tkComma]) then
        begin
          V := PeekValueAt(N);
          if SameText(V, 'private') or SameText(V, 'protected') or
             SameText(V, 'public') or SameText(V, 'published') or
             SameText(V, 'strict') or SameText(V, 'property') or
             SameText(V, 'static') then
            Exit(False);
        end;
    end;
    Prev := K;
    N := N + 1;
  end;
end;

procedure TParser.ParseNestedTypeSection(AList: TObjectList;
                                         AVis: TMemberVisibility);
var
  FromIdx: Int;
  I:       Int;
begin
  Expect(tkType);
  FromIdx := AList.Count;
  { A nested section runs until the next member-section keyword, the next
    non-type member, or the body's `end`.

    Two guards are needed, and each catches a distinct failure:

    * AtMemberSectionKeyword — the visibility keywords are contextual
      IDENTIFIERS, so a following `public` would otherwise be read as the name
      of the next type declaration.

    * the `=` lookahead — a type declaration is `Name = ...`, whereas the next
      member is typically a FIELD, `Name: Type`.  Both start with an
      identifier, so without this the section swallows the first field and
      fails with "Expected '=' but got ':'".  A generic nested type
      (`TInner<T> = ...`) opens with '<' rather than '=', so that is accepted
      too and the type parser reports anything genuinely malformed. }
  while Check(tkIdent) and not AtMemberSectionKeyword() and
        ((PeekKind() = tkEquals) or (PeekKind() = tkLessThan)) do
    Self.ParseTypeDeclInto(AList);
  { Stamp the enclosing section's visibility, as ParseRecordDef/ParseClassDef
    already do for fields and consts.  Without this the keyword is discarded
    at parse time and semantic cannot enforce it. }
  for I := FromIdx to AList.Count - 1 do
    TTypeDecl(AList.Items[I]).Visibility := AVis;
end;

procedure TParser.ParseTypeDeclInto(AList: TObjectList);
var
  TD:               TTypeDecl;
  GD:               TGenericTypeDef;
  GRD:              TGenericRecordDef;
  GID:              TGenericInterfaceDef;
  GPD:              TGenericProcDef;
  AD:               TTypeAliasDef;
  ParamNames:       TStringList;
  ParamConstraints: TStringList;
  IsGeneric:        Boolean;
  Constraint:       string;
  ClassAttrs:       TStringList;
  ClassAttrUses:    TObjectList;  { non-owning transfer list; the class def's
                                    owning AttrUses list adopts the items }
  AUIdx:            Int;
begin
  ClassAttrs    := TStringList.Create();
  ClassAttrUses := TObjectList.Create(False);
  try
  ParseAttributeList(ClassAttrs, ClassAttrUses);
  TD := TTypeDecl.Create();
  TD.Line := FCurrent.Line;
  TD.Col  := FCurrent.Col;
  try
    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected type name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Self.RejectForeignConstruct();  { generic TBox<T> = ... }
    Self.RejectGlobalOperator();    { operator + (...) after a type section }
    TD.Name := FCurrent.Value;
    Advance();
    { Check for generic type parameters: TBox<T>, TPair<K,V>, IFoo<T> }
    IsGeneric := Check(tkLessThan);
    if IsGeneric then
    begin
      Advance();  { consume '<' }
      ParamNames       := TStringList.Create();
      ParamConstraints := TStringList.Create();
      try
        if not Check(tkIdent) then
          raise EParseError.Create(Format(
            'Expected type parameter name at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        ParamNames.Add(FCurrent.Value);
        Advance();
        { Optional constraint: T : (class | record | TypeName) }
        Constraint := '';
        if Check(tkColon) then
        begin
          Advance();
          if      Check(tkClass)  then begin Constraint := 'class';  Advance(); end
          else if Check(tkRecord) then begin Constraint := 'record'; Advance(); end
          else if Check(tkIdent)  then begin Constraint := FCurrent.Value; Advance(); end
          else
            raise EParseError.Create(Format(
              'Expected ''class'', ''record'', or a type name after '':'' at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        end;
        ParamConstraints.Add(Constraint);
        while Check(tkComma) do
        begin
          Advance();
          if not Check(tkIdent) then
            raise EParseError.Create(Format(
              'Expected type parameter name at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          ParamNames.Add(FCurrent.Value);
          Advance();
          Constraint := '';
          if Check(tkColon) then
          begin
            Advance();
            if      Check(tkClass)  then begin Constraint := 'class';  Advance(); end
            else if Check(tkRecord) then begin Constraint := 'record'; Advance(); end
            else if Check(tkIdent)  then begin Constraint := FCurrent.Value; Advance(); end
            else
              raise EParseError.Create(Format(
                'Expected ''class'', ''record'', or a type name after '':'' at line %d col %d in %s',
                [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          end;
          ParamConstraints.Add(Constraint);
        end;
        Expect(tkGreaterThan);
        Expect(tkEquals);
        if Check(tkIntf) then
        begin
          GID            := TGenericInterfaceDef.Create();
          GID.Line       := TD.Line;
          GID.Col        := TD.Col;
          GID.ParamNames.AddStrings(ParamNames);
          GID.ParamConstraints.AddStrings(ParamConstraints);
          GID.IntfDef := ParseInterfaceDef();
          TD.Def := GID;
        end
        else if Check(tkRecord) then
        begin
          GRD            := TGenericRecordDef.Create();
          GRD.Line       := TD.Line;
          GRD.Col        := TD.Col;
          GRD.ParamNames.AddStrings(ParamNames);
          GRD.ParamConstraints.AddStrings(ParamConstraints);
          Inc(FGenericTypeDepth);
          try
            GRD.RecordDef := ParseRecordDef();
          finally
            Dec(FGenericTypeDepth);
          end;
          TD.Def := GRD;
        end
        else if Check(tkClass) then
        begin
          GD            := TGenericTypeDef.Create();
          GD.Line       := TD.Line;
          GD.Col        := TD.Col;
          GD.ParamNames.AddStrings(ParamNames);
          GD.ParamConstraints.AddStrings(ParamConstraints);
          Inc(FGenericTypeDepth);
          try
            GD.ClassDef := ParseClassDef();
          finally
            Dec(FGenericTypeDepth);
          end;
          GD.ClassDef.Attributes.AddStrings(ClassAttrs);
          for AUIdx := 0 to ClassAttrUses.Count - 1 do
            GD.ClassDef.AttrUses.Add(ClassAttrUses.Get(AUIdx));
          TD.Def := GD;
        end
        else if Check(tkFunction) or Check(tkProcedure) or
                (Check(tkIdent) and SameText(FCurrent.Value, 'reference') and
                 (PeekKind() = tkTo)) then
        begin
          { Generic procedural-type alias:
              TGetter<T> = reference to function(): T;
            'reference' is the same soft keyword as in the non-generic
            procedural-type branch of ParseTypeSection. }
          GPD := TGenericProcDef.Create();
          GPD.Line := TD.Line;
          GPD.Col  := TD.Col;
          GPD.ParamNames.AddStrings(ParamNames);
          GPD.ParamConstraints.AddStrings(ParamConstraints);
          if Check(tkIdent) then
          begin
            Advance();  { consume 'reference' }
            Advance();  { consume 'to' }
            if not (Check(tkFunction) or Check(tkProcedure)) then
              raise EParseError.Create(Format(
                'Expected ''procedure'' or ''function'' after ''reference to'' ' +
                'at line %d col %d in %s',
                [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
            GPD.ProcDef := ParseProceduralTypeDef();
            if GPD.ProcDef.IsMethodPtr then
              raise EParseError.Create(Format(
                '''reference to'' and ''of object'' are mutually exclusive ' +
                'at line %d col %d in %s',
                [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
            GPD.ProcDef.IsReference := True;
            Self.RejectCdeclReference(GPD.ProcDef);
          end
          else
            GPD.ProcDef := ParseProceduralTypeDef();
          TD.Def := GPD;
        end
        else
          raise EParseError.Create(Format(
            'Generic type must be a class, record, or interface, or a ' +
            'procedural type at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      finally
        ParamConstraints.Free();
        ParamNames.Free();
      end;
    end
    else
    begin
      Expect(tkEquals);
      { `bitpacked` is an FPC-only keyword (bit-level packing); Delphi has no
        equivalent and Blaise does not support it.  It lexes as a plain
        identifier, so catch it here and point users at the supported idiom
        (`set of` for boolean flags) rather than letting it fall through to a
        confusing "expected ..." error. }
      if (FCurrent.Kind = tkIdent) and SameText(FCurrent.Value, 'bitpacked') then
        raise EParseError.Create(Format(
          '''bitpacked'' is not supported in Blaise (FPC-only, bit-level ' +
          'packing). Use ''set of'' for packed boolean flags, or an integer ' +
          'with explicit bit operations, at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      { FPC's and Turbo Pascal's old-style object type, replaced by records
        with methods and by classes.  `TAlias = object;` would name a type
        called object, so only a body or an ancestor list is rejected. }
      if Check(tkIdent) and SameText(FCurrent.Value, 'object') and
         (PeekKind() <> tkSemicolon) then
        raise EParseError.Create(Format('Old-style ''object'' types are not ' +
          'supported in Blaise: use a record with methods for a value type, ' +
          'or a class for one with inheritance and virtual methods, at line ' +
          '%d col %d in %s (see ADR-0140)',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      if Check(tkPacked) then
      begin
        { Only `packed record` is supported.  `packed class` and `packed
          array` are legal Delphi/FPC syntax but Blaise rejects them
          explicitly so users get a clear error rather than silent no-op. }
        Advance();
        if Check(tkArray) then
          raise EParseError.Create(Format(
            '''packed array'' is not supported in Blaise. Use ''set of'' for ' +
            'packed boolean flags, or a plain array, at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        if not Check(tkRecord) then
          raise EParseError.Create(Format(
            '''packed'' may only precede ''record'' at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        TD.Def := ParseRecordDef();
        TRecordTypeDef(TD.Def).IsPacked := True;
      end
      else if Check(tkRecord) then
        TD.Def := ParseRecordDef()
      else if Check(tkClass) and (PeekKind() = tkOf) then
      begin
        { Metaclass alias: type TFooClass = class of TFoo;  Use the
          generic type-name parser, which already encodes the metaclass
          form as 'class of <Name>'. }
        AD := TTypeAliasDef.Create();
        AD.TypeName := Self.ParseTypeName();
        TD.Def := AD;
      end
      else if Check(tkClass) then
      begin
        TD.Def := ParseClassDef();
        TClassTypeDef(TD.Def).Attributes.AddStrings(ClassAttrs);
        for AUIdx := 0 to ClassAttrUses.Count - 1 do
          TClassTypeDef(TD.Def).AttrUses.Add(ClassAttrUses.Get(AUIdx));
      end
      else if Check(tkIntf) then
        TD.Def := ParseInterfaceDef()
      else if Check(tkLParen) and not Self.SubrangeAhead() then
        TD.Def := ParseEnumDef()
      { 'enum' is contextual: it opens the enum ... end form only when a
        member name follows; a type named Enum still aliases as before }
      else if Check(tkIdent) and SameText(FCurrent.Value, 'enum') and
              (PeekKind() = tkIdent) then
        TD.Def := ParseEnumForm()
      else if Check(tkSet) then
        TD.Def := ParseSetDef()
      else if Check(tkFunction) or Check(tkProcedure) then
        TD.Def := ParseProceduralTypeDef()
      { 'reference to procedure/function' — anonymous-method (closure) type.
        'reference' is a soft keyword: it introduces a reference type only
        when immediately followed by 'to'; a type alias to a type literally
        named Reference still parses via the ident branch below. }
      else if Check(tkIdent) and SameText(FCurrent.Value, 'reference') and
              (PeekKind() = tkTo) then
      begin
        Advance();  { consume 'reference' }
        Advance();  { consume 'to' }
        if not (Check(tkFunction) or Check(tkProcedure)) then
          raise EParseError.Create(Format(
            'Expected ''procedure'' or ''function'' after ''reference to'' ' +
            'at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        TD.Def := ParseProceduralTypeDef();
        if TProceduralTypeDef(TD.Def).IsMethodPtr then
          raise EParseError.Create(Format(
            '''reference to'' and ''of object'' are mutually exclusive ' +
            'at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        TProceduralTypeDef(TD.Def).IsReference := True;
        Self.RejectCdeclReference(TProceduralTypeDef(TD.Def));
      end
      else if Self.SubrangeAhead() then
        TD.Def := Self.ParseSubrangeDef()
      else if Check(tkArray) or Check(tkCaret) or Check(tkIdent) then
      begin
        { Array alias:   type TArr = array[L..H] of T;
          Pointer alias: type PFoo = ^TFoo;
          Simple alias:  type TMyInt = Integer;  (ident rhs) }
        AD := TTypeAliasDef.Create();
        AD.TypeName := Self.ParseTypeName();
        TD.Def := AD;
      end
      else
        raise EParseError.Create(Format(
          'Expected ''record'', ''class'', ''interface'', ''('', ''set'', ''function'', ''procedure'', subrange, or type name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    end;
    Expect(tkSemicolon);
    AList.Add(TD);
    Self.DeclareName(TD.Name);
    if (TD.Def is TClassTypeDef) or (TD.Def is TRecordTypeDef) then
      FTypeDefs.AddObject(TD.Name, TD.Def)
    else if (TD.Def is TGenericTypeDef) and
            (TGenericTypeDef(TD.Def).ClassDef <> nil) then
      FTypeDefs.AddObject(TD.Name, TGenericTypeDef(TD.Def).ClassDef)
    else if TD.Def is TGenericRecordDef then
      FTypeDefs.AddObject(TD.Name, TGenericRecordDef(TD.Def).RecordDef);
  except
    TD.Free();
    raise;
  end;
  finally
    ClassAttrs.Free();
    ClassAttrUses.Free();
  end;
end;

{ True when the const RHS is a multi-token integer expression that must be
  parsed with full operator precedence (via ParseExpr) rather than the
  single-literal / single-precedence bit-op fast paths.  Recognises:
    - a leading '(' (always an arithmetic grouping in const position),
    - an integer literal followed by any binary operator,
    - a leading minus + integer literal followed by any binary operator.
  A lone integer literal (no trailing operator) is deliberately NOT matched,
  so the simple 'const X = 5;' fast path is preserved. }
function TParser.IsConstExprOp(AKind: TTokenKind): Boolean;
begin
  Result := (AKind = tkPlus) or (AKind = tkMinus) or (AKind = tkStar)
         or (AKind = tkSlash) or (AKind = tkDiv)  or (AKind = tkMod)
         or (AKind = tkOr)   or (AKind = tkAnd)   or (AKind = tkXor)
         or (AKind = tkShl)  or (AKind = tkShr)   or (AKind = tkSar);
end;

{ True when AName is an integer type a constant may be cast to. }
function TParser.IsConstIntTypecastName(const AName: string): Boolean;
const
  Names: array[0..19] of string = ('Byte', 'UInt8', 'ShortInt', 'Int8',
    'SmallInt', 'Int16', 'Word', 'UInt16', 'Integer', 'LongInt', 'Int32',
    'Cardinal', 'LongWord', 'UInt32', 'Int64', 'Int', 'UInt64', 'QWord',
    'PtrUInt', 'UInt');
var
  I: Int;
begin
  for I := 0 to High(Names) do
    if SameText(AName, Names[I]) then
      Exit(True);
  Result := False;
end;

function TParser.ConstRhsStartsIntExpr: Boolean;
begin
  Result := False;
  if Check(tkLParen) then
    Result := True
  { not X: a logical (Boolean) or bitwise (integer) constant expression --
    it did not parse at all }
  else if Check(tkNot) then
    Result := True
  else if Check(tkIntLit) and Self.IsConstExprOp(PeekKind()) then
    Result := True
  else if Check(tkFloatLit) and Self.IsConstExprOp(PeekKind()) then
    Result := True
  { -N, -Ord('a'), -(A + B), -(-3), -not N: anything but a literal after the
    sign }
  else if Check(tkMinus) and
          (PeekKind() in [tkIdent, tkLParen, tkMinus, tkNot]) then
    Result := True
  else if Check(tkMinus) and (PeekKind() = tkIntLit)
       and Self.IsConstExprOp(PeekKind2()) then
    Result := True
  else if Check(tkMinus) and (PeekKind() = tkFloatLit)
       and Self.IsConstExprOp(PeekKind2()) then
    Result := True
  { An integer-type cast, UInt64(-1) or Int8(M) or UInt32(M) shr 4: the
    expression path folds any operand and types the constant from the cast
    (ConstExprOrdinalType).  The literal-only fast path kept the value but
    not the type, so UInt64(-1) was an Int64. }
  else if Check(tkIdent) and (PeekKind() = tkLParen) and
          Self.IsConstIntTypecastName(FCurrent.Value) then
    Result := True
  { Ident-led integer expression (e.g. BASE * 2, M shr 60).  '+' is left to
    the string path so that string-concat consts ('a' + b) keep their
    existing behaviour.  A bit operator after an ident takes this path too,
    as it does after a literal: the legacy ident-bitop chain folded left to
    right with no operator precedence and lost the operand's type, so
    High(UInt64)-typed M shr 60 was an Int64. }
  else if Check(tkIdent) and
          ((PeekKind() = tkStar) or (PeekKind() = tkSlash) or
           (PeekKind() = tkDiv)  or (PeekKind() = tkMod) or
           (PeekKind() = tkMinus) or (PeekKind() = tkOr) or
           (PeekKind() = tkAnd) or (PeekKind() = tkXor) or
           (PeekKind() = tkShl) or (PeekKind() = tkShr) or
           (PeekKind() = tkSar)) then
    Result := True;
end;

function TParser.SetLiteralIsOperand: Boolean;
var
  N: Int;
begin
  if not Check(tkLBracket) then
    Exit(False);
  { a set constant's members have no brackets of their own }
  N := 1;
  while not (PeekKindAt(N) in [tkRBracket, tkSemicolon, tkEOF]) do
    N := N + 1;
  Result := (PeekKindAt(N) = tkRBracket) and
    Self.IsConstExprOp(PeekKindAt(N + 1));
end;

function TParser.ArrayElementIsExpr: Boolean;
var
  N: Int;
begin
  if Check(tkMinus) and (PeekKind() in [tkIntLit, tkFloatLit]) then
    Exit(Self.IsConstExprOp(PeekKind2()));
  if Check(tkIntLit) or Check(tkFloatLit) or Check(tkStringLit) then
    Exit(Self.IsConstExprOp(PeekKind()));
  if not Check(tkIdent) then
    Exit(Check(tkMinus) or Check(tkNot));
  { a name may be qualified: N, Unit.N, TType.N }
  N := 1;
  while (PeekKindAt(N) = tkDot) and (PeekKindAt(N + 1) = tkIdent) do
    N := N + 2;
  Result := (PeekKindAt(N) = tkLParen) or Self.IsConstExprOp(PeekKindAt(N));
end;

procedure TParser.StampConstVisibility(AList: TObjectList; AFromIdx: Int;
                                       AVis: TMemberVisibility);
var
  I: Int;
begin
  for I := AFromIdx to AList.Count - 1 do
    TConstDecl(AList.Items[I]).Visibility := AVis;
end;

procedure TParser.ParseConstBlock(AList: TObjectList; AVars: TObjectList);
var
  CD:          TConstDecl;
  VD:          TVarDecl;
begin
  Expect(tkConst);
  while Check(tkIdent) do
  begin
    { Stop at a class/record section keyword: a const section inside a class or
      record body is terminated by the next visibility/`static` section or by a
      `property` member.  A genuine const decl is always `IDENT (':' | '=')`, so
      if the current identifier is a section keyword and is NOT immediately
      followed by `:` or `=`, it begins the next section, not another const.
      (Top-level const blocks never hit this: they are followed by `var`/`type`/
      `begin`, which are not tkIdent.) }
    if (SameText(FCurrent.Value, 'private')   or
        SameText(FCurrent.Value, 'protected') or
        SameText(FCurrent.Value, 'public')    or
        SameText(FCurrent.Value, 'published') or
        SameText(FCurrent.Value, 'static')    or
        SameText(FCurrent.Value, 'property')) and
       not (PeekKind() in [tkColon, tkEquals]) then
      Break;
    CD      := TConstDecl.Create();
    CD.Line := FCurrent.Line;
    CD.Col  := FCurrent.Col;
    CD.Name := FCurrent.Value;
    Self.DeclareName(CD.Name);
    Advance();
    { Typed constant: const Name: TypeName = Value
      or:             const Name: array[IndexType] of ElemType = (v, ...) }
    if Check(tkColon) then
    begin
      Advance();
      if Check(tkArray) then
        Self.ParseConstArrayType(CD)
      else if Check(tkIdent) then
      begin
        CD.TypeName := FCurrent.Value;
        Advance();
      end
      else
        raise EParseError.Create(Format(
          'Expected type name after '':'' in const at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    end;
    Expect(tkEquals);
    { A record constant, const C: TRec = (F: v; ...), and an array of them,
      const A: array[0..1] of TRec = ((F: v), (F: v)), are lowered to a
      read-only variable with an initialiser: it needs storage, as a
      variable has, and the write rules of a constant (IsTypedConst). }
    if ((CD.TypeName <> '') and Self.AtRecordAggregate()) or
       ((CD.IsArrayConst or (CD.TypeName <> '')) and Self.AtRecordList()) then
    begin
      if AVars = nil then
        raise EParseError.Create(Format(
          'A record constant cannot be declared in a class or record body ' +
          'at line %d col %d in %s', [CD.Line, CD.Col, FLexer.Filename]));
      VD := TVarDecl.Create();
      VD.Line := CD.Line;
      VD.Col := CD.Col;
      VD.Names.Add(CD.Name);
      VD.IsTypedConst := True;
      VD.InitConst := CD;
      Self.ParseAggregateValue(CD);
      { after the value, whose element count bounds an 'array of T' }
      if CD.IsArrayConst then
      begin
        CD.TypeName := Self.ConstArrayTypeName(CD);
        CD.IsArrayConst := False;
      end;
      VD.TypeName := CD.TypeName;
      Expect(tkSemicolon);
      AVars.Add(VD);
      Continue;
    end;
    Self.ParseConstValue(CD);
    Expect(tkSemicolon);
    AList.Add(CD);
  end;
end;

{ True at '(' Ident ':', which opens a record aggregate.  Nothing else in a
  value position has that shape: neither an array value list nor a
  parenthesised expression puts a colon after a leading identifier. }
function TParser.AtRecordAggregate(): Boolean;
begin
  Result := Check(tkLParen) and (PeekKind() = tkIdent) and
    (PeekKind2() = tkColon);
end;

{ True at a parenthesised list whose first leaf is a record aggregate:
  '((' Ident ':', with one more parenthesis per further dimension.  Only the
  value of an array of records starts so. }
function TParser.AtRecordList(): Boolean;
var
  N: Int;
begin
  N := 0;
  while PeekKindAt(N) = tkLParen do
    Inc(N);
  Result := (N >= 2) and (PeekKindAt(N) = tkIdent) and
    (PeekKindAt(N + 1) = tkColon);
end;

{ The inline array type ParseConstArrayType read into CD, as the type name
  ParseTypeName gives the same type in a variable declaration.  An 'array of
  T' takes its bounds from the value, already parsed into CD.Items. }
function TParser.ConstArrayTypeName(CD: TConstDecl): string;
var
  I: Int;
begin
  if CD.ArrayIndexType <> '' then
    Exit(Format('array[@%s] of %s', [CD.ArrayIndexType, CD.ArrayElemType]));
  if CD.ArrayBoundsFromValue then
  begin
    if CD.ArrayDimLows.Count > 0 then
      raise EParseError.Create(Format(
        'An inner dimension of an array constant needs its bounds ' +
        'at line %d col %d in %s', [CD.Line, CD.Col, FLexer.Filename]));
    Exit(Format('array[0..%d] of %s', [CD.Items.Count - 1, CD.ArrayElemType]));
  end;
  Result := CD.ArrayElemType;
  for I := CD.ArrayDimLows.Count - 1 downto 0 do
    Result := Format('array[%s..%s] of %s',
      [CD.ArrayDimLows.Strings[I], CD.ArrayDimHighs.Strings[I], Result]);
end;

{ Parse a record aggregate, (Field: value; Field: value), into CD.Items, one
  named carrier per field in source order.  A ';' may follow the last field.
  The field names, their order and the values are checked by the semantic
  pass, which knows the record type. }
procedure TParser.ParseRecordAggregate(CD: TConstDecl);
var
  Item: TConstDecl;
begin
  CD.IsRecordConst := True;
  CD.Items := TObjectList.Create(True);
  Expect(tkLParen);
  while Check(tkIdent) do
  begin
    Item := TConstDecl.Create();
    Item.Line := FCurrent.Line;
    Item.Col := FCurrent.Col;
    Item.Name := FCurrent.Value;
    CD.Items.Add(Item);
    Advance();
    Expect(tkColon);
    Self.ParseAggregateValue(Item);
    if Check(tkSemicolon) then
      Advance()
    else
      Break;
  end;
  Expect(tkRParen);
end;

{ Parse the value of a record or of an array of records, or one value inside
  it: a record aggregate, a parenthesised value list for an array (its
  elements parsed the same way), or a scalar constant value. }
procedure TParser.ParseAggregateValue(CD: TConstDecl);
var
  Item: TConstDecl;
begin
  if Self.AtRecordAggregate() then
    Self.ParseRecordAggregate(CD)
  else if Check(tkNil) then
    CD.IntValueExpr := Self.ParseExpr()
  { a one-element list has no comma: ((F: v)) is told by its record }
  else if Check(tkLParen) and
    (Self.AtRecordList() or Self.ParenOpensValueList()) then
  begin
    CD.IsValueList := True;
    CD.Items := TObjectList.Create(True);
    Expect(tkLParen);
    while True do
    begin
      Item := TConstDecl.Create();
      Item.Line := FCurrent.Line;
      Item.Col := FCurrent.Col;
      CD.Items.Add(Item);
      Self.ParseAggregateValue(Item);
      if Check(tkComma) then
        Advance()
      else
        Break;
    end;
    Expect(tkRParen);
  end
  else
    Self.ParseConstValue(CD);
end;

{ Parse the TYPE of an array-typed constant, starting at 'array'.  Supports:

    array[L..H] of T                       single, range-indexed
    array[E] of T                          single, enum-indexed (E an enum type)
    array[L0..H0, L1..H1, ...] of T        multi-dim, comma form
    array[L0..H0] of array[L1..H1] of T    multi-dim, nested form

  Each range dimension's bounds are pushed onto CD.ArrayDimLows /
  ArrayDimHighs.  For the single range-indexed case ArrayLowBound /
  ArrayHighBound are also set so the existing single-dim path is unchanged.
  Enum indexing is only supported for a single dimension (CD.ArrayIndexType);
  it cannot be mixed with multi-dimensional ranges. }
procedure TParser.ReadConstArrayDim(CD: TConstDecl);
var
  LoText, HiText: string;
begin
  { An enum-type dimension is a bare identifier NOT followed by '..' (e.g. the
    TEnum in 'array[TEnum, 0..1]').  Encode BOTH bounds as self-describing
    markers '@L:TEnum' / '@H:TEnum' so the semantic pass derives the low and
    high from the type: a full enum spans its MIN..MAX declared ordinal (so
    not always 0-based), and an ENUM-SUBRANGE type
    (TSub = a..b) spans its own ordinal bounds SubrangeLow..SubrangeHigh —
    hardcoding the low to 0 mis-sized a subrange dimension (GH #182).
    Only a name that ends the dimension is one: a low bound that starts with
    a name -- Low(TE)..High(TE) -- is a constant expression, as in the type
    grammar (BUG-20261124-high-type-array-bound). }
  if Self.IndexTypeEnd() <> tkEOF then
  begin
    LoText := Self.ReadQualifiedName();
    CD.ArrayDimLows.Add('@L:' + LoText);
    CD.ArrayDimHighs.Add('@H:' + LoText);
    CD.ArrayIsRangeIndexed := True;
    Exit;
  end;
  LoText := Self.ReadConstBoundText();
  Expect(tkDotDot);
  HiText := Self.ReadConstBoundText();
  CD.ArrayDimLows.Add(LoText);
  CD.ArrayDimHighs.Add(HiText);
  CD.ArrayIsRangeIndexed := True;
end;

procedure TParser.ParseConstArrayType(CD: TConstDecl);
begin
  CD.IsArrayConst := True;
  CD.ArrayDimLows  := TStringList.Create();
  CD.ArrayDimHighs := TStringList.Create();
  { Outer loop walks one or more 'array[...] of' headers — the nested form
    contributes one iteration per 'array' keyword; the comma form contributes
    several dimensions within a single header. }
  while True do
  begin
    Expect(tkArray);
    { Unbounded form: 'array of T' with no '[...]'.  Written by a constant
      whose value comes from an EMBED directive, where the element count is
      the embedded file's size and stating it by hand would be redundant and
      error-prone.  Bounds are filled in from the element count once the
      value list has been parsed (see ParseConstValue). }
    if Check(tkOf) then
    begin
      Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format(
          'Expected element type name in array const at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      CD.ArrayElemType := FCurrent.Value;
      CD.ArrayBoundsFromValue := True;
      Advance();
      Break;
    end;
    Expect(tkLBracket);
    if Self.IndexTypeEnd() = tkRBracket then
    begin
      { Enum-indexed: 'array[TEnum]' — a type name alone followed by ']'. }
      if (CD.ArrayDimLows.Count > 0) or (CD.ArrayIndexType <> '') then
        raise EParseError.Create(Format(
          'Enum-indexed dimension cannot be combined with other dimensions ' +
          'in array const at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      CD.ArrayIndexType := Self.ReadQualifiedName();
    end
    else if Check(tkIntLit) or Check(tkIdent) or Check(tkMinus)
         or Check(tkLParen) then
    begin
      Self.ReadConstArrayDim(CD);
      while Check(tkComma) do
      begin
        Advance();
        Self.ReadConstArrayDim(CD);
      end;
    end
    else
      raise EParseError.Create(Format(
        'Expected index type or range in array const at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Expect(tkRBracket);
    Expect(tkOf);
    { A nested 'array' continues the dimension chain; anything else is the
      scalar element type that terminates it. }
    if Check(tkArray) then
      Continue;
    if not Check(tkIdent) then
      raise EParseError.Create(Format(
        'Expected element type name in array const at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    CD.ArrayElemType := FCurrent.Value;
    Advance();
    Break;
  end;
  { Legacy single-dim fields (ArrayLowBound / ArrayHighBound) are resolved
    from ArrayDimLows/ArrayDimHighs by the semantic pass, which can evaluate
    named constants and constant expressions. }
end;

{ Parse a constant value (everything after '=', up to but excluding the
  terminating ';') into CD.  CD.IsArrayConst / CD.TypeName must already be set
  by the caller when they were declared.  Shared by const declarations and
  initialised variable declarations (var G: T = value). }
{ Parse one element that is not a nested group and append it to
  CD.ArrayElements in row-major order: a literal, with an optional minus, or
  a name as its text, and any other constant expression as a placeholder with
  its expression in CD.ArrayElementExprs.  Shared by the flat and nested
  (multi-dimensional) array-const value forms. }
procedure TParser.ParseConstArrayScalar(CD: TConstDecl);
var
  Expr: TASTExpr;
  Sign: string;
  Line, Col: Int;
begin
  Expr := nil;
  Line := FCurrent.Line;
  Col := FCurrent.Col;
  if Self.ArrayElementIsExpr() then
  begin
    Expr := Self.ParseExpr();
    CD.ArrayElements.Add('0');
  end
  else if Check(tkIdent) then
    { named constant or boolean literal; marked, so a string element type
      can tell it from a string literal of the same spelling }
    CD.ArrayElements.AddObject(Self.ReadQualifiedName(),
      TObject(ConstElemMark(cekName, Line, Col)))
  else
  begin
    Sign := '';
    if Check(tkMinus) then
    begin
      Sign := '-';
      Advance();
    end;
    if not (FCurrent.Kind in [tkStringLit, tkIntLit, tkFloatLit]) then
      raise EParseError.Create(Format(
        'Expected constant value in array const at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    if (Sign <> '') and Check(tkIntLit) then
      Self.NegatedIntLiteral(FCurrent.Value);   { below Low(Int64): an error }
    if Check(tkStringLit) then
      CD.ArrayElements.AddObject(Sign + FCurrent.Value,
        TObject(ConstElemMark(cekString, Line, Col)))
    else
      { without the digit separators, which only the literal parsers read }
      CD.ArrayElements.AddObject(Sign + StripUnderscores(FCurrent.Value),
        TObject(ConstElemMark(cekNumber, Line, Col)));
    Advance();
  end;
  if (Expr <> nil) and (CD.ArrayElementExprs = nil) then
  begin
    CD.ArrayElementExprs := TObjectList.Create(True);
    while CD.ArrayElementExprs.Count < CD.ArrayElements.Count - 1 do
      CD.ArrayElementExprs.Add(nil);
  end;
  if CD.ArrayElementExprs <> nil then
    CD.ArrayElementExprs.Add(Expr);
end;

{ Parse a parenthesised group of comma-separated items.  Each item is either a
  nested group (multi-dimensional initialiser) or a scalar element.  Leaves
  accumulate into CD.ArrayElements in row-major order, which matches the
  contiguous in-memory layout the codegen emitters expect. }
procedure TParser.ParseConstArrayGroup(CD: TConstDecl);
begin
  Expect(tkLParen);
  { Empty list '()' — reachable when an EMBED directive names a zero-length
    file.  A hand-written '()' is equally accepted; the resulting constant
    has no elements, and the unbounded form gives it bounds 0..-1 (length 0).
    Returning early avoids ParseConstArrayScalar rejecting the ')'. }
  if Check(tkRParen) then
  begin
    Advance();
    Exit;
  end;
  while True do
  begin
    if Self.AtRecordAggregate() then
      raise EParseError.Create(Format(
        'A (Field: value) element follows an element that is not a record ' +
        'at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    if Check(tkLParen) then
    begin
      Self.ParseConstArrayGroup(CD);
      if Self.IsConstExprOp(FCurrent.Kind) then
        raise EParseError.Create(Format(
          'An element of an array constant cannot begin with a parenthesis, ' +
          'which opens a row: write 2 * (N + 1), not (N + 1) * 2 ' +
          'at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    end
    else
      Self.ParseConstArrayScalar(CD);
    if Check(tkComma) then
      Advance()
    else
      Break;
  end;
  Expect(tkRParen);
end;

function TParser.NegatedIntLiteral(const S: string): Int64;
var
  V: Int64;
  IsU: Boolean;
begin
  try
    ParseIntOrUInt64Literal(S, V, IsU);
  except
    on E: EConvertError do
      raise EParseError.Create(Format('%s at line %d col %d in %s',
        [E.Message, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
  if IsU and (V <> Low(Int64)) then
    raise EParseError.Create(Format(
      'Integer literal -%s is below Low(Int64) at line %d col %d in %s',
      [S, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  { the bit pattern of 2^63 is Low(Int64) already }
  if IsU then
    Result := V
  else
    Result := -V;
end;

function TParser.SignedIntLiteral(const S: string; ANegative: Boolean): Int64;
begin
  if ANegative then
    Exit(Self.NegatedIntLiteral(S));
  try
    Result := ParseIntLiteral(S);
  except
    on E: EConvertError do
      raise EParseError.Create(Format('%s at line %d col %d in %s',
        [E.Message, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
end;

procedure TParser.ParseConstValue(CD: TConstDecl);
var
  ElemStr: string;
begin
    { Array const value list: flat (e, e, ...) or nested ((..),(..)). }
    if CD.IsArrayConst then
    begin
      CD.ArrayElements := TStringList.Create();
      Self.ParseConstArrayGroup(CD);
      { 'array of T' — the element count IS the length, so fill in the
        bounds the explicit-range form would have carried.  Done here, after
        the value list, because that is the first point the count is known. }
      if CD.ArrayBoundsFromValue then
      begin
        CD.ArrayIsRangeIndexed := True;
        CD.ArrayLowBound  := 0;
        CD.ArrayHighBound := CD.ArrayElements.Count - 1;
        if CD.ArrayDimLows = nil then
          CD.ArrayDimLows := TStringList.Create();
        if CD.ArrayDimHighs = nil then
          CD.ArrayDimHighs := TStringList.Create();
        CD.ArrayDimLows.Add('0');
        CD.ArrayDimHighs.Add(IntToStr(CD.ArrayElements.Count - 1));
      end;
      Exit;
    end;
    { Named-type array const: const A: TArr = (10, 20, 30).  The type is
      a named alias for a static array.  Detect the value-list shape by
      lookahead: a comma at the group's own level makes it a
      comma-separated list (Pascal has no comma operator), whatever the
      first element is -- only a one-token first element was seen, so
      (-1, 2) and (1 + 1, 2) failed (GH #274).  A group opening it
      directly is a row when it is a list itself, as in ((1, 2)) for a
      one-row array; a parenthesised operand, as in ((1 + 2) * 3), is an
      expression. }
    if (CD.TypeName <> '') and Check(tkLParen) and ParenOpensValueList() then
    begin
      CD.IsArrayConst := True;
      CD.ArrayElements := TStringList.Create();
      Self.ParseConstArrayGroup(CD);
      Exit;
    end;
    { Compile-time integer expression with precedence / parentheses
      (e.g. 2 * 3, 2 + 3 * 4, (1 shl 8) or 7).  Parsed into a normal
      expression AST and folded by the semantic pass (EvalConstIntExpr),
      which also resolves any named-constant references.  A bare literal
      without a trailing operator skips this and uses the fast path below. }
    if Self.ConstRhsStartsIntExpr() or Self.SetLiteralIsOperand() then
    begin
      CD.IsString    := False;
      CD.IntValueExpr := Self.ParseExpr();
      Exit;
    end;
    if Check(tkMinus) then
    begin
      Advance();
      if Check(tkFloatLit) then
      begin
        CD.StrVal  := '-' + StripUnderscores(FCurrent.Value);
        CD.IsFloat := True;
        Advance();
      end
      else
      begin
        if not Check(tkIntLit) then
          raise EParseError.Create(Format('Expected numeric literal after minus in const at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        CD.IntVal   := Self.NegatedIntLiteral(FCurrent.Value);
        CD.IsString := False;
        Advance();
      end;
    end
    else if Check(tkFloatLit) then
    begin
      CD.StrVal  := StripUnderscores(FCurrent.Value);
      CD.IsFloat := True;
      Advance();
    end
    else if Check(tkIntLit) then
    begin
      { Accept the full 64-bit unsigned range as a bit pattern (e.g.
        $8080808080808080): ParseIntOrUInt64Literal yields the bit pattern and
        flags when the value exceeded High(Int64).  This is the Int64/UInt64
        hex-constant case from issue #133. }
      ParseIntOrUInt64Literal(FCurrent.Value, CD.IntVal, CD.IsUInt64);
      CD.IsString := False;
      Advance();
    end
    else if Check(tkIdent)
         and (SameText(FCurrent.Value, 'True') or SameText(FCurrent.Value, 'False'))
         and (PeekKind() <> tkPlus) then
    begin
      { Boolean literal constant: const Enabled = True.  TypeName is set to
        Boolean so the debug emitter can type it (renders True/False, not
        1/0); a type that was written stays, for the semantic pass to check
        the value, kept as an expression, against it. }
      CD.IsString := False;
      if CD.TypeName = '' then
        CD.TypeName := 'Boolean';
      CD.IntVal := Ord(SameText(FCurrent.Value, 'True'));
      CD.IntValueExpr := Self.ParseExpr();
    end
    else if Check(tkLBracket) then
    begin
      { Set-valued constant: const Name [: SetType] = [member, member, ...]
        or the empty set [].  A member is an enum-constant identifier, an integer
        literal, or an inclusive range `lo..hi` (either endpoint an identifier or
        an integer literal).  Each member is stored as a string in SetElements; a
        range is stored as the two endpoints joined by '..' so the semantic pass
        (AnalyseSetConstDecl) can resolve and expand it.  Semantic folds the
        bitmask. }
      CD.IsSet       := True;
      CD.SetElements := TStringList.Create();
      Advance();   { consume '[' }
      if not Check(tkRBracket) then
        while True do
        begin
          if Check(tkIdent) then
            ElemStr := Self.ReadQualifiedName()
          else if Check(tkIntLit) then
          begin
            ElemStr := FCurrent.Value;
            Advance();
          end
          else
            raise EParseError.Create(Format(
              'Expected set member (identifier or integer) at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          { Optional range continuation: lo..hi. }
          if Check(tkDotDot) then
          begin
            Advance();
            if Check(tkIdent) then
              ElemStr := ElemStr + '..' + Self.ReadQualifiedName()
            else if Check(tkIntLit) then
            begin
              ElemStr := ElemStr + '..' + FCurrent.Value;
              Advance();
            end
            else
              raise EParseError.Create(Format(
                'Expected set range upper bound at line %d col %d in %s',
                [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          end;
          CD.SetElements.Add(ElemStr);
          if Check(tkComma) then
            Advance()
          else
            Break;
        end;
      Expect(tkRBracket);
    end
    else if Check(tkIdent) then
    begin
      { Any other identifier-led value -- an alias (B = A), arithmetic
        (A + 1), a string concat (S + 'x'), an enum member (eB), Ord(eC):
        an expression the semantic pass folds BY TYPE (FoldScalarConst).
        Sending it to the string-concat path typed B = A as a string. }
      CD.IsString := False;
      CD.IntValueExpr := Self.ParseExpr();
    end
    else if Check(tkStringLit) then
    begin
      CD.IsString := True;
      CD.StrVal := FCurrent.Value;
      Advance();
      while Check(tkPlus) do
      begin
        Advance();
        if Check(tkStringLit) or Check(tkIdent) then
        begin
          if CD.ConstParts <> nil then
          begin
            if Check(tkIdent) then
              CD.ConstParts.AddObject(FCurrent.Value, TObject(1))
            else
              CD.ConstParts.AddObject(FCurrent.Value, nil);
          end
          else if Check(tkIdent) then
          begin
            CD.ConstParts := TStringList.Create();
            CD.ConstParts.AddObject(CD.StrVal, nil);
            CD.ConstParts.AddObject(FCurrent.Value, TObject(1));
            CD.StrVal := '';
          end
          else
            CD.StrVal := CD.StrVal + FCurrent.Value;
          Advance();
        end
        else
          raise EParseError.Create(Format(
            'Expected string literal after ''+'' in const at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      end;
    end
    else
      raise EParseError.Create(Format(
        'Expected numeric or string constant at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
end;

procedure TParser.RejectDuplicateMember(AMembers: TStringList);
var
  I: Int;
begin
  for I := 0 to AMembers.Count - 1 do
    if SameText(AMembers.Strings[I], FCurrent.Value) then
      raise EParseError.Create(Format(
        'Duplicate identifier ''%s'' at line %d col %d in %s',
        [FCurrent.Value, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
end;

function TParser.ParseMemberOrdinal(ANext: Int): Int;
var
  Name: string;
  Line, Col: Int;
  Negative: Boolean;
begin
  Name := FCurrent.Value;
  Line := FCurrent.Line;
  Col := FCurrent.Col;
  Advance();
  Result := ANext;
  if Check(tkEquals) then
  begin
    Advance();
    Negative := Check(tkMinus);
    if Negative then
      Advance();
    if not Check(tkIntLit) then
      raise EParseError.Create(Format('Expected integer after ''='' in enum at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Result := Self.SignedIntLiteral(FCurrent.Value, Negative);
    Advance();
  end;
  if (Result < Low(Int32)) or (Result > High(Int32)) then
    raise EParseError.Create(Format('Ordinal %d of enumeration member ''%s'' ' +
      'is out of range: an enumeration is an Int32 (%d..%d) at line %d col %d in %s',
      [Result, Name, Low(Int32), High(Int32), Line, Col, FLexer.Filename]));
end;

function TParser.ParseEnumDef: TEnumTypeDef;
var
  MName: string;
  NextVal: Int;
begin
  Result := TEnumTypeDef.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    NextVal := 0;
    Expect(tkLParen);
    while True do
    begin
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected enum member at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Self.RejectDuplicateMember(Result.Members);
      MName := FCurrent.Value;
      NextVal := Self.ParseMemberOrdinal(NextVal);
      Result.AddMember(MName, NextVal);
      Inc(NextVal);
      if not Check(tkComma) then
        Break;
      Advance();
    end;
    Expect(tkRParen);
  except
    Result.Free();
    raise;
  end;
end;

{ The enum ... end form (ADR-0143): members as in (A, B, C), each of which
  may give its display name in parentheses, for TEnum.NameOf and FromName:
    TStatus = enum sOk = ('OK'), sNotFound = ('Not Found'), sTeapot end;
  A ';' may follow the last member.  Ordinals count from 0; explicit
  ordinals are given in the (A = 10, ...) form. }
function TParser.ParseEnumForm: TEnumTypeDef;
var
  MName: string;
  NextVal: Int;
begin
  Result := TEnumTypeDef.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Advance();  { consume the contextual 'enum' }
    NextVal := 0;
    while True do
    begin
      if not Check(tkIdent) then
        raise EParseError.Create(Format(
          'Expected enum member at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Self.RejectDuplicateMember(Result.Members);
      MName := FCurrent.Value;
      Advance();
      Result.AddMember(MName, NextVal);
      Inc(NextVal);
      if Check(tkEquals) then
      begin
        Advance();
        if not Check(tkLParen) then
          raise EParseError.Create(Format(
            'In an enum ... end type a member gives its name in parentheses, ' +
            '%s = (''Name''); explicit ordinals are written in the ' +
            '(%s = 10, ...) form, at line %d col %d in %s',
            [MName, MName, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        Advance();
        if not Check(tkStringLit) then
          raise EParseError.Create(Format(
            'Expected the name of %s as a string literal at line %d col %d in %s',
            [MName, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        if FCurrent.Value = '' then
          raise EParseError.Create(Format(
            '%s has an empty name: give it a name, or leave out the ' +
            'parentheses to use %s itself, at line %d col %d in %s',
            [MName, MName, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        Result.SetDisplayName(Result.Members.Count - 1, FCurrent.Value);
        Advance();
        Expect(tkRParen);
      end;
      if not Check(tkComma) then
        Break;
      Advance();
    end;
    if Check(tkSemicolon) then
      Advance();
    Expect(tkEnd);
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseSetDef: TSetTypeDef;
begin
  Result := TSetTypeDef.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkSet);
    Expect(tkOf);
    if Self.SubrangeAhead() then
      { set of 0..255 / 1..10 / Lo..Hi: stored as 'lo..hi' in BaseTypeName;
        the semantic pass resolves and validates it. }
      Result.BaseTypeName := Self.ParseSetSubrange()
    else if Check(tkIdent) then
      { Named base type: set of Byte / Boolean / TEnum / Unit.TEnum. }
      Result.BaseTypeName := Self.ParseTypeName()
    else
      raise EParseError.Create(Format(
        'Expected base type or integer subrange after ''set of'' ' +
        'at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseInlineProcTypeName: string;
var
  Def: TProceduralTypeDef;
  IsRef: Boolean;
  I: Int;
  Par: TMethodParam;
  Line, Col: Int;
begin
  { An inline procedural type has no declaration to hang a TProceduralTypeDef
    on, so it travels as an encoded type name, like 'set of (a,b)' or
    'array of T' -- valid in every type position and carried through a .bif
    unchanged.  The encoding (decoded by TSemanticAnalyser.InstantiateInlineProcType):

      <kind>(<param>;<param>...)[:<return type>]

    <kind> is 'procedure' / 'function', optionally followed by ' of object' or
    ' cdecl', or preceded by 'reference to ', so the flags sit before the
    parameter list
    (a trailing ' of object' would be ambiguous when the return type is
    itself a procedural type).  Each <param> is
    [var |const |out ]<name>:[array of ]<type name>, with 'array of ' marking
    an open array.  Type names are already-encoded strings, so nested forms
    nest; the decoder splits on ';' and ':' only outside brackets. }
  Line := FCurrent.Line;
  Col := FCurrent.Col;
  IsRef := Check(tkIdent);
  if IsRef then
  begin
    Advance();  { consume 'reference' }
    Advance();  { consume 'to' }
    if not (Check(tkFunction) or Check(tkProcedure)) then
      raise EParseError.Create(Format(
        'Expected ''procedure'' or ''function'' after ''reference to'' ' +
        'at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
  Def := Self.ParseProceduralTypeDef();
  try
    if IsRef and Def.IsMethodPtr then
      raise EParseError.Create(Format(
        '''reference to'' and ''of object'' are mutually exclusive ' +
        'at line %d col %d in %s',
        [Line, Col, FLexer.Filename]));
    if IsRef then
    begin
      Def.IsReference := True;
      Self.RejectCdeclReference(Def);
    end;
    if Def.IsFunction then
      Result := 'function'
    else
      Result := 'procedure';
    if IsRef then
      Result := 'reference to ' + Result
    else if Def.IsMethodPtr then
      Result := Result + ' of object'
    else if Def.CallingConv = 'cdecl' then
      Result := Result + ' cdecl';
    Result := Result + '(';
    for I := 0 to Def.Params.Count - 1 do
    begin
      Par := TMethodParam(Def.Params.Items[I]);
      { A default would be accepted here and then silently dropped from the
        encoding, so a call relying on it would fail with a confusing arity
        error; reject it where it is written. }
      if Par.DefaultValue <> nil then
        raise EParseError.Create(Format(
          'Default value not allowed in an inline procedural type ' +
          'at line %d col %d in %s; declare a named type for it',
          [Line, Col, FLexer.Filename]));
      if I > 0 then
        Result := Result + ';';
      if Par.IsOutParam then
        Result := Result + 'out '
      else if Par.IsVarParam then
        Result := Result + 'var '
      else if Par.IsConstParam then
        Result := Result + 'const ';
      Result := Result + Par.ParamName + ':';
      if Par.IsOpenArray then
        Result := Result + 'array of ';
      Result := Result + Par.TypeName;
    end;
    Result := Result + ')';
    if Def.IsFunction then
      Result := Result + ':' + Def.ReturnTypeName;
  finally
    Def.Free();
  end;
end;

function TParser.ParseProceduralTypeDef: TProceduralTypeDef;
begin
  Result := TProceduralTypeDef.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    if Check(tkFunction) then
    begin
      Result.IsFunction := True;
      Advance();
    end
    else if Check(tkProcedure) then
    begin
      Result.IsFunction := False;
      Advance();
    end
    else
      raise EParseError.Create(Format(
        'Expected ''function'' or ''procedure'' at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    if Check(tkLParen) then
    begin
      Advance();  { '(' }
      if not Check(tkRParen) then
        ParseParamList(Result.Params);
      Expect(tkRParen);
    end;
    if Result.IsFunction then
    begin
      Expect(tkColon);
      Result.ReturnTypeName := ParseTypeName();
    end;
    { Optional 'of object' modifier — turns the bare procedural type into
      a method-pointer type, with a 16-byte (Code, Data) representation. }
    if Check(tkOf) then
    begin
      Advance();  { consume 'of' }
      if not (Check(tkIdent) and SameText(FCurrent.Value, 'object')) then
        raise EParseError.Create(Format(
          'Expected ''object'' after ''of'' in procedural-type declaration at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Advance();  { consume 'object' }
      Result.IsMethodPtr := True;
    end;
    Self.ParseProcTypeConvention(Result);
  except
    Result.Free();
    raise;
  end;
end;

{ A 'reference to' value is a code pointer and an environment; a C caller
  supplies no environment, so such a type cannot be cdecl. }
procedure TParser.RejectCdeclReference(ADef: TProceduralTypeDef);
begin
  if ADef.CallingConv = 'cdecl' then
    raise EParseError.Create(Format('A ''reference to'' type cannot be ' +
      'cdecl: a C caller passes no environment at line %d col %d in %s',
      [ADef.Line, ADef.Col, FLexer.Filename]));
end;

{ The calling convention of a procedural type: cdecl after the signature,
  with or without the semicolon FPC and Delphi both accept --
    function(X: Int32): Int32; cdecl
    function(X: Int32): Int32 cdecl
  The semicolon is consumed only when a directive follows it, so the caller
  still finds the one that ends the declaration.  A name that is followed by
  ':' or ',' is the next field or variable, not a directive. }
procedure TParser.ParseProcTypeConvention(ADef: TProceduralTypeDef);
var
  Word: string;
begin
  if Check(tkSemicolon) and (PeekKind() = tkIdent) and
     not (PeekKindAt(2) in [tkColon, tkComma]) then
  begin
    Word := PeekValueAt(1);
    if SameText(Word, 'cdecl') or SameText(Word, 'stdcall') or
       SameText(Word, 'safecall') or SameText(Word, 'register') or
       SameText(Word, 'pascal') then
      Advance();  { the ';' before the directive }
  end;
  if Self.IsRemovedCallingConvention() and
     not (PeekKind() in [tkColon, tkComma]) then
    Self.RejectCallingConvention();
  if Check(tkIdent) and SameText(FCurrent.Value, 'cdecl') and
     not (PeekKind() in [tkColon, tkComma]) then
  begin
    { a C caller passes no receiver and no environment }
    if ADef.IsMethodPtr then
      raise EParseError.Create(Format('An ''of object'' method pointer ' +
        'cannot be cdecl: a C caller passes no object at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    ADef.CallingConv := 'cdecl';
    Advance();
  end;
end;

function TParser.ParseRecordDef: TRecordTypeDef;
var
  MethDecl:         TMethodDecl;
  ConstIdx:         Int;   { first const appended by this section's ParseConstBlock }
  CurrStatic:       Boolean;   { current section's static (class-level) association }
  VisLine:          Int;       { line of the last visibility keyword }
  CurrStaticBlock:  Boolean;   { bare `static var`/`static const` block (see
                                 ParseClassDef; BUG-036) }
  CurrVisibility:   TMemberVisibility; { current section's visibility }
  LocalStatic:      Boolean;
  FieldCountBefore: Int;
  FieldIdx:         Int;
  PropDecl:         TPropertyDecl;
begin
  Result := TRecordTypeDef.Create();
  CurrStatic     := False;
  CurrStaticBlock := False;
  CurrVisibility := mvPublic;
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkRecord);
    repeat
      { A variant part is recognised and rejected with what to write instead
        (ADR-0106, ADR-0140): its overlapping fields cannot hold the
        reference-counted values every Blaise record may contain. }
      if Check(tkCase) then
        raise EParseError.Create(Format('A variant part (''case'' in a ' +
          'record) is not supported in Blaise: give the record a kind field ' +
          'and a field for each kind, or use a class for each kind; for a C ' +
          'union, read the bytes through a typed pointer at line %d col %d ' +
          'in %s (see ADR-0106)',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      { Bare `static var` / `static const` SECTION keyword.  `static` is a soft
        keyword: a section qualifier only when followed by `var`/`const`; a
        field literally named `Static` (`Static: Integer;`) falls through. }
      if Check(tkIdent) and SameText(FCurrent.Value, 'static') and
         (PeekKind() in [tkVar, tkConst]) then
      begin
        CurrStatic := True;
        CurrStaticBlock := True;
        Advance();  { the following var/const section belongs to this static section }
      end
      { Optional `strict` soft keyword before private/protected (record fields). }
      else if Check(tkIdent) and SameText(FCurrent.Value, 'strict') and
              (PeekKind() = tkIdent) and
              (SameText(PeekValueAt(1), 'private') or
               SameText(PeekValueAt(1), 'protected')) then
      begin
        Advance();  { consume `strict` }
        if SameText(FCurrent.Value, 'private') then
          CurrVisibility := mvStrictPrivate
        else
          CurrVisibility := mvStrictProtected;
        CurrStatic := False;
        CurrStaticBlock := False;
        VisLine := FCurrent.Line;
        Advance();  { consume private/protected }
        { `static` on the keyword's own line qualifies the section; on a
          later line it prefixes one member (handled below). }
        if Check(tkIdent) and SameText(FCurrent.Value, 'static') and
           (FCurrent.Line = VisLine) and
           ((PeekKind() in [tkVar, tkConst, tkFunction, tkProcedure]) or
            ((PeekKind() = tkIdent) and SameText(PeekValueAt(1), 'property'))) then
        begin
          CurrStatic := True;
          CurrStaticBlock := PeekKind() in [tkVar, tkConst];
          Advance();
        end;
      end
      else if Check(tkIdent) and SameText(FCurrent.Value, 'strict') and
              (PeekKind() = tkIdent) and
              (SameText(PeekValueAt(1), 'public') or
               SameText(PeekValueAt(1), 'published')) then
        raise EParseError.Create(Format(
          'Only ''private'' or ''protected'' may be ''strict'' at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]))
      { Visibility section keywords, with an optional trailing `static`.
        A new visibility section resets static. }
      else if Check(tkIdent) and (SameText(FCurrent.Value, 'private') or
                                  SameText(FCurrent.Value, 'public') or
                                  SameText(FCurrent.Value, 'protected')) then
      begin
        if SameText(FCurrent.Value, 'private') then
          CurrVisibility := mvPrivate
        else if SameText(FCurrent.Value, 'protected') then
          CurrVisibility := mvProtected
        else
          CurrVisibility := mvPublic;
        CurrStatic := False;
        CurrStaticBlock := False;
        VisLine := FCurrent.Line;
        Advance();
        if Check(tkIdent) and SameText(FCurrent.Value, 'static') and
           (FCurrent.Line = VisLine) and
           ((PeekKind() in [tkVar, tkConst, tkFunction, tkProcedure]) or
            ((PeekKind() = tkIdent) and SameText(PeekValueAt(1), 'property'))) then
        begin
          CurrStatic := True;
          CurrStaticBlock := PeekKind() in [tkVar, tkConst];
          Advance();
        end;
      end
      else if Check(tkConst) then
      begin
        ConstIdx := Result.ConstDecls.Count;
        ParseConstBlock(Result.ConstDecls, nil);
        Self.StampConstVisibility(Result.ConstDecls, ConstIdx, CurrVisibility);
      end
      { Nested `type` section — types declared inside the record body (GH #175). }
      else if Check(tkType) then
        Self.ParseNestedTypeSection(Result.NestedTypeDecls, CurrVisibility)
      else if Check(tkVar) then
        Advance()  { optional `var` keyword before field declarations }
      { `class operator Add(const A, B: TFoo): TFoo;` — a static method whose
        name is a reserved operator name. }
      else if AtClassKeywordMember() then
        RejectClassKeywordMember()
      else if AtClassOperator() then
      begin
        MethDecl := ParseClassOperatorDecl();
        MethDecl.Visibility := CurrVisibility;
        Result.Methods.Add(MethDecl);
      end
      { `property` member (Delphi/FPC advanced records) -- the same
        declaration as in a class: read/write a field or a method, optionally
        indexed, `default`, or `static`.  Before the field branch, which would
        take `property` for a field name. }
      else if (Check(tkIdent) and SameText(FCurrent.Value, 'property') and
               (PeekKind() = tkIdent)) or
              (Check(tkIdent) and SameText(FCurrent.Value, 'static') and
               (PeekKind() = tkIdent) and SameText(PeekValueAt(1), 'property')) then
      begin
        if CurrStatic and CurrStaticBlock then
        begin
          { a bare `static var`/`static const` block ends at the first
            method/property member (BUG-036) }
          CurrStatic := False;
          CurrStaticBlock := False;
        end;
        LocalStatic := CurrStatic;
        if Check(tkIdent) and SameText(FCurrent.Value, 'static') then
        begin
          LocalStatic := True;
          Advance();  { consume per-member `static` prefix }
        end;
        PropDecl := ParsePropertyDecl();
        PropDecl.IsStatic := LocalStatic;
        PropDecl.Visibility := CurrVisibility;
        Result.Properties.Add(PropDecl);
      end
      { Method declarations — before the field branch so a leading `static`
        prefix is not mistaken for a field name. }
      else if Check(tkFunction) or Check(tkProcedure) or
              (Check(tkIdent) and SameText(FCurrent.Value, 'static') and
               (PeekKind() in [tkFunction, tkProcedure])) then
      begin
        if CurrStatic and CurrStaticBlock then
        begin
          { a bare `static var`/`static const` block ends at the first
            method/property member (BUG-036) }
          CurrStatic := False;
          CurrStaticBlock := False;
        end;
        LocalStatic := CurrStatic;
        if Check(tkIdent) and SameText(FCurrent.Value, 'static') then
        begin
          LocalStatic := True;
          Advance();
        end;
        if Check(tkFunction) then
          MethDecl := ParseMethodDecl(True)
        else
          MethDecl := ParseMethodDecl(False);
        MethDecl.IsStatic := LocalStatic;
        MethDecl.Visibility := CurrVisibility;
        Result.Methods.Add(MethDecl);
      end
      else if Check(tkIdent) or Check(tkLBracket) then
      begin
        FieldCountBefore := Result.Fields.Count;
        ParseFieldDecl(Result.Fields);
        for FieldIdx := FieldCountBefore to Result.Fields.Count - 1 do
        begin
          if CurrStatic then
            TFieldDecl(Result.Fields.Items[FieldIdx]).IsClassVar := True;
          TFieldDecl(Result.Fields.Items[FieldIdx]).Visibility := CurrVisibility;
        end;
        SplitStaticVars(Result.Fields, FieldCountBefore);
      end
      else
        Break;
    until False;
    Expect(tkEnd);
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseGenericName: string;
var
  TypeArgs: string;
begin
  if not Check(tkIdent) then
    raise EParseError.Create(Format('Expected identifier at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  Result := FCurrent.Value;
  Advance();
  if Check(tkNotEquals) then
  begin
    { Diamond in type-name context: TFoo<> — lexer folds '<>' into tkNotEquals }
    Advance();
    Exit(Result + '<>');
  end;
  if Check(tkLessThan) then
  begin
    Advance();  { consume '<' }
    TypeArgs := FCurrent.Value;
    Advance();
    while Check(tkComma) do
    begin
      Advance();
      TypeArgs := TypeArgs + ',' + FCurrent.Value;
      Advance();
    end;
    Expect(tkGreaterThan);
    Result := Result + '<' + TypeArgs + '>';
  end;
end;

function TParser.ParseClassDef: TClassTypeDef;
var
  CurrPublished:    Boolean;
  ConstIdx:         Int;   { first const appended by this section's ParseConstBlock }
  CurrVisibility:   TMemberVisibility; { current section's visibility }
  CurrStatic:       Boolean;   { current section's static (class-level) association }
  VisLine:          Int;       { line of the last visibility keyword }
  CurrStaticBlock:  Boolean;   { CurrStatic came from a bare `static var`/
                                 `static const` BLOCK (not a `public static`
                                 section) — such a block ends at the first
                                 method/property, so a member declared after
                                 it must not silently become static (BUG-036) }
  LocalStatic:      Boolean;   { effective static for the member being parsed }
  MethDecl:         TMethodDecl;
  PropDecl:         TPropertyDecl;
  FieldCountBefore: Int;
  FieldIdx:         Int;
  PendAttrNames:    TStringList; { attribute list captured at the top of the
                                   member loop, attached to the next field or
                                   method declaration }
  PendAttrUses:     TObjectList; { non-owning; parallel TAttributeUse items }
  AUIdx:            Int;
begin
  PendAttrNames := TStringList.Create();
  PendAttrUses  := TObjectList.Create(False);
  Result := TClassTypeDef.Create();
  try
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkClass);
    { Delphi's `class abstract` enforces nothing there (the class can still
      be created); Blaise marks the methods instead, and refuses to create a
      class that still has an abstract one.  A field named abstract
      (`class abstract: Int;`) is still a field. }
    if Check(tkIdent) and SameText(FCurrent.Value, 'abstract') and
       not (PeekKind() in [tkColon, tkComma]) then
      raise EParseError.Create(Format('''class abstract'' is not supported ' +
        'in Blaise: Delphi and FPC do not enforce it, as an instance can ' +
        'still be created; declare each method a descendant must supply ' +
        '''virtual; abstract;'', and Blaise refuses to create a class that ' +
        'still has one, at line %d col %d in %s (see ADR-0140)',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    { Forward class declaration: the keyword `class` immediately followed by
      `;` (no ancestor clause, no body).  `class(TBase);` and `class end;` are
      complete empty classes, not forwards.  The full declaration later in the
      same type scope completes it (see uSemantic.AnalyseTypeDecls). }
    if Check(tkSemicolon) then
    begin
      Result.IsForward := True;
      Exit;
    end;
    if Check(tkLParen) then
    begin
      Advance();
      { First name may be a plain class name, a unit-qualified ancestor
        (Unit.TParent), or a generic interface name like IFoo<T>.  ParseTypeName
        already absorbs the unit qualifier and (nested) generic arguments, so a
        qualified ancestor disambiguates a same-named type via the resolver. }
      Result.ParentName := ParseTypeName();
      { Additional names after a comma are implemented interface names }
      while Check(tkComma) do
      begin
        Advance();
        Result.ImplementsNames.Add(ParseTypeName());
      end;
      Expect(tkRParen);
    end;
    { Class body: fields, properties, and methods in any order.  A field
      declaration may be preceded by an attribute list, so accept
      `[` as a legal field-start token too.  Visibility keywords
      (private/public/protected/published) update CurrPublished, which
      is then attached to each method decl so codegen can emit a
      published-method table entry. }
    CurrPublished  := False;
    CurrVisibility := mvPublic;
    CurrStatic     := False;
    CurrStaticBlock := False;
    repeat
      { An attribute list may precede a field or a method declaration.
        Capture it here and attach it to whichever member follows. }
      if Check(tkLBracket) then
        ParseAttributeList(PendAttrNames, PendAttrUses);
      { Optional `strict` soft keyword preceding `private`/`protected`.  `strict`
        is not a real token — recognise it only at section start, immediately
        before `private` or `protected`, so an ordinary identifier named `strict`
        elsewhere is unaffected.  `strict public`, `strict published` and bare
        `strict` are errors. }
      if Check(tkIdent) and SameText(FCurrent.Value, 'strict') and
         (PeekKind() = tkIdent) and
         (SameText(PeekValueAt(1), 'private') or
          SameText(PeekValueAt(1), 'protected')) then
      begin
        Advance();  { consume `strict`; the following private/protected sets visibility }
        if SameText(FCurrent.Value, 'private') then
          CurrVisibility := mvStrictPrivate
        else
          CurrVisibility := mvStrictProtected;
        CurrPublished := False;
        CurrStatic    := False;
        VisLine := FCurrent.Line;
        Advance();  { consume the private/protected keyword }
        { Optional trailing `static` section qualifier — `strict private static var`.
          Only on the keyword's own line: `static` starting a later line is
          the prefix of one member. }
        if Check(tkIdent) and SameText(FCurrent.Value, 'static') and
           (FCurrent.Line = VisLine) and
           ((PeekKind() in [tkVar, tkConst, tkFunction, tkProcedure,
                            tkConstructor, tkDestructor]) or
            ((PeekKind() = tkIdent) and SameText(PeekValueAt(1), 'property'))) then
        begin
          CurrStatic := True;
          { `<visibility> static var/const` is the BLOCK form (ends at the
            first method/property — BUG-036); followed by a routine or
            property it is the section form applying until the next
            visibility keyword. }
          CurrStaticBlock := PeekKind() in [tkVar, tkConst];
          Advance();
        end;
      end
      { `strict` not followed by private/protected is an error inside a class body. }
      else if Check(tkIdent) and SameText(FCurrent.Value, 'strict') and
              (PeekKind() = tkIdent) and
              (SameText(PeekValueAt(1), 'public') or
               SameText(PeekValueAt(1), 'published')) then
        raise EParseError.Create(Format(
          'Only ''private'' or ''protected'' may be ''strict'' at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]))
      { Visibility section keyword (private/public/protected/published),
        optionally followed by a `static` qualifier.  A visibility keyword
        resets the static section (you must re-state `static` after it). }
      else if Check(tkIdent) and (SameText(FCurrent.Value, 'private') or
                              SameText(FCurrent.Value, 'public') or
                              SameText(FCurrent.Value, 'protected') or
                              SameText(FCurrent.Value, 'published')) then
      begin
        CurrPublished := SameText(FCurrent.Value, 'published');
        if SameText(FCurrent.Value, 'private') then
          CurrVisibility := mvPrivate
        else if SameText(FCurrent.Value, 'protected') then
          CurrVisibility := mvProtected
        else if SameText(FCurrent.Value, 'published') then
          CurrVisibility := mvPublished
        else
          CurrVisibility := mvPublic;
        CurrStatic    := False;  { a new visibility section is non-static unless
                                   `static` follows }
        CurrStaticBlock := False;
        VisLine := FCurrent.Line;
        Advance();  { consume the visibility modifier }
        { Optional trailing `static` section qualifier.  `static` is a soft
          keyword: treat it as a qualifier only when it introduces a static
          member (followed by var/const/method/property), NOT when it is a
          field literally named `Static` (`private Static: Boolean;`), and
          only on the visibility keyword's own line: `public` then, on the
          next line, `static function F` makes F static, not the section
          (language-rationale.adoc, "static"). }
        if Check(tkIdent) and SameText(FCurrent.Value, 'static') and
           (FCurrent.Line = VisLine) and
           ((PeekKind() in [tkVar, tkConst, tkFunction, tkProcedure,
                            tkConstructor, tkDestructor]) or
            ((PeekKind() = tkIdent) and SameText(PeekValueAt(1), 'property'))) then
        begin
          CurrStatic := True;
          { `<visibility> static var/const` is the BLOCK form (ends at the
            first method/property — BUG-036); followed by a routine or
            property it is the section form applying until the next
            visibility keyword. }
          CurrStaticBlock := PeekKind() in [tkVar, tkConst];
          Advance();
        end;
      end
      { Bare `static` SECTION keyword — `static var` / `static const` only.
        `static` is a soft keyword: it acts as a section qualifier only when
        immediately followed by `var` or `const`.  Followed by anything else
        (e.g. `Static: Boolean;` — a field literally named Static, or `Static,`)
        it is an ordinary field identifier and falls through to the field
        branch.  The `static function/procedure/property` PREFIX forms are
        handled in the method/property branches below. }
      else if Check(tkIdent) and SameText(FCurrent.Value, 'static') and
              (PeekKind() in [tkVar, tkConst]) then
      begin
        CurrStatic := True;
        CurrStaticBlock := True;
        Advance();  { consume `static`; the following `var`/`const` section is
                     part of this static section }
      end
      else if Check(tkConst) then
      begin
        ConstIdx := Result.ConstDecls.Count;
        ParseConstBlock(Result.ConstDecls, nil);
        Self.StampConstVisibility(Result.ConstDecls, ConstIdx, CurrVisibility);
      end
      { Nested `type` section — types declared inside the class body (GH #175). }
      else if Check(tkType) then
        Self.ParseNestedTypeSection(Result.NestedTypeDecls, CurrVisibility)
      else if Check(tkVar) then
        Advance()  { optional 'var' keyword before field declarations — consume and continue }
      else if (Check(tkIdent) and SameText(FCurrent.Value, 'property')) or
              (Check(tkIdent) and SameText(FCurrent.Value, 'static') and
               (PeekKind() = tkIdent) and SameText(PeekValueAt(1), 'property')) then
      begin
        if CurrStatic and CurrStaticBlock then
        begin
          { a bare `static var`/`static const` block ends at the first
            method/property member (BUG-036) }
          CurrStatic := False;
          CurrStaticBlock := False;
        end;
        LocalStatic := CurrStatic;
        if Check(tkIdent) and SameText(FCurrent.Value, 'static') then
        begin
          LocalStatic := True;
          Advance();  { consume per-member `static` prefix }
        end;
        PropDecl := ParsePropertyDecl();
        PropDecl.IsStatic := LocalStatic;
        PropDecl.Visibility := CurrVisibility;
        Result.Properties.Add(PropDecl);
      end
      { `class operator Add(const A, B: TFoo): TFoo;` — a static method whose
        name is a reserved operator name. }
      else if AtClassKeywordMember() then
        RejectClassKeywordMember()
      else if AtClassOperator() then
      begin
        MethDecl := ParseClassOperatorDecl();
        MethDecl.Visibility := CurrVisibility;
        Result.Methods.Add(MethDecl);
      end
      { Method declarations — checked BEFORE the generic field branch so that a
        leading `static` prefix on a method is not mistaken for a field name. }
      else if Check(tkFunction) or Check(tkProcedure) or
              Check(tkConstructor) or Check(tkDestructor) or
              (Check(tkIdent) and SameText(FCurrent.Value, 'static') and
               (PeekKind() in [tkFunction, tkProcedure, tkConstructor, tkDestructor])) then
      begin
        if CurrStatic and CurrStaticBlock then
        begin
          { a bare `static var`/`static const` block ends at the first
            method/property member (BUG-036) }
          CurrStatic := False;
          CurrStaticBlock := False;
        end;
        LocalStatic := CurrStatic;
        if Check(tkIdent) and SameText(FCurrent.Value, 'static') then
        begin
          LocalStatic := True;
          Advance();  { consume per-member `static` prefix }
        end;
        if Check(tkConstructor) or Check(tkDestructor) then
        begin
          if LocalStatic then
            raise EParseError.Create(Format(
              'A constructor or destructor cannot be declared static at line %d col %d in %s'
              + ' — Blaise has no type-initialiser (class constructor); use the unit'
              + ' initialization/finalization sections',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          MethDecl := ParseMethodDecl(False);
        end
        else if Check(tkFunction) then
          MethDecl := ParseMethodDecl(True)
        else
          MethDecl := ParseMethodDecl(False);
        MethDecl.IsPublished := CurrPublished;
        MethDecl.IsStatic    := LocalStatic;
        MethDecl.Visibility  := CurrVisibility;
        { Attach the pending attribute list, if any, to this method. }
        for AUIdx := 0 to PendAttrUses.Count - 1 do
          MethDecl.AttrUses.Add(PendAttrUses.Get(AUIdx));
        PendAttrUses.Clear();
        PendAttrNames.Clear();
        Result.Methods.Add(MethDecl);
      end
      else if Check(tkIdent) or Check(tkLBracket) then
      begin
        FieldCountBefore := Result.Fields.Count;
        ParseFieldDecl(Result.Fields);
        { Stamp class-var flag and visibility on every field this decl produced. }
        for FieldIdx := FieldCountBefore to Result.Fields.Count - 1 do
        begin
          if CurrStatic then
            TFieldDecl(Result.Fields.Items[FieldIdx]).IsClassVar := True;
          TFieldDecl(Result.Fields.Items[FieldIdx]).Visibility := CurrVisibility;
        end;
        SplitStaticVars(Result.Fields, FieldCountBefore);
        { A pending attribute list captured at the loop top belongs to this
          field decl ([Weak] etc.).  Field attributes stay name-driven — the
          TAttributeUse items are discarded. }
        if PendAttrNames.Count > 0 then
        begin
          for FieldIdx := FieldCountBefore to Result.Fields.Count - 1 do
            TFieldDecl(Result.Fields.Items[FieldIdx]).Attributes.AddStrings(PendAttrNames);
          PendAttrNames.Clear();
          PendAttrUses.Clear();
        end;
      end
      else
        Break;
    until False;
    { Empty class declaration: TFoo = class(TBase); has no body, no 'end' }
    if Check(tkEnd) then
      Advance()
    else if not (Check(tkSemicolon) or Check(tkEOF)) then
      raise EParseError.Create(Format(
        'Expected ''end'' in class definition at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  except
    Result.Free();
    raise;
  end;
  finally
    PendAttrNames.Free();
    PendAttrUses.Free();
  end;
end;

function TParser.ParseInterfaceDef: TInterfaceTypeDef;
begin
  Result := TInterfaceTypeDef.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkIntf);
    { Forward interface declaration `IFoo = interface;` — no parent, no body,
      completed later in the same type scope. }
    if Check(tkSemicolon) then
    begin
      Result.IsForward := True;
      Exit;
    end;
    if Check(tkLParen) then
    begin
      Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected parent interface name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      { ParseTypeName (not a bare identifier) so the parent may be a
        unit-qualified name or a GENERIC instantiation — IDeriv<T> =
        interface(IBase<T>), forwarding the parameter, or a concrete
        interface(IBase<Integer>).  This is the Delphi spelling, and the
        same call the CLASS parent list has always used; reading a bare
        identifier here made the '<' a parse error
        (BUG-20260920-generic-intf-parent-not-parsed). }
      Result.ParentName := ParseTypeName();
      Expect(tkRParen);
    end;
    { Delphi's interface GUID in square brackets: Blaise identifies an interface by
      its type, so there is nothing for a GUID to do (ADR-0055). }
    if Check(tkLBracket) then
      raise EParseError.Create(Format('An interface GUID is not supported ' +
        'in Blaise: an interface is identified by its type, so Supports, as ' +
        'and is need no GUID; delete the bracketed GUID at line %d col %d ' +
        'in %s (see ADR-0055)', [FCurrent.Line, FCurrent.Col,
        FLexer.Filename]));
    while Check(tkProcedure) or Check(tkFunction) or
          Check(tkConstructor) or Check(tkDestructor) or
          (Check(tkIdent) and SameText(FCurrent.Value, 'property')) do
    begin
      if Check(tkIdent) then
        Result.Properties.Add(ParsePropertyDecl())
      else if Check(tkFunction) then
        Result.Methods.Add(ParseMethodDecl(True))
      else
        Result.Methods.Add(ParseMethodDecl(False));
    end;
    Expect(tkEnd);
  except
    Result.Free();
    raise;
  end;
end;

function TParser.AtClassKeywordMember: Boolean;
begin
  Result := Check(tkClass) and
    ((PeekKind() in [tkFunction, tkProcedure, tkConstructor, tkDestructor,
                     tkVar, tkThreadVar]) or
     ((PeekKind() = tkIdent) and SameText(PeekValueAt(1), 'property')));
end;

procedure TParser.RejectClassKeywordMember;
begin
  raise EParseError.Create(Format(
    '''class %s'' is not supported in Blaise: a member of the type itself ' +
    'is declared ''static'' (static function, static var, static property), ' +
    'and ''class'' is kept for ''class operator'' at line %d col %d in %s',
    [LowerCase(PeekValueAt(1)), FCurrent.Line, FCurrent.Col, FLexer.Filename]));
end;

function TParser.AtClassOperator: Boolean;
begin
  { `operator` is a CONTEXTUAL identifier — special only directly after
    `class` and followed by the operator name.  A field or method named
    `Operator` still parses normally. }
  Result := Check(tkClass) and (PeekKind() = tkIdent) and
            SameText(PeekValueAt(1), 'operator') and
            (PeekKind2() = tkIdent);
end;

function TParser.ParseClassOperatorDecl(ACanHaveNestedProcs: Boolean): TMethodDecl;
var
  OpLine, OpCol: Int;
  OpName:        string;
  Kind:          TOperatorKind;
  WantArity:     Int;
  GotArity:      Int;
begin
  OpLine := FCurrent.Line;
  OpCol  := FCurrent.Col;
  if FGenericTypeDepth > 0 then
    raise EParseError.Create(Format(
      'A ''class operator'' cannot be declared inside a generic type at line %d col %d in %s'
      + ' — operators on generic types are deferred',
      [OpLine, OpCol, FLexer.Filename]));
  Expect(tkClass);
  Advance();   { consume the contextual `operator` identifier }
  { The operator NAME is validated AFTER parsing, off Result.Name: for an
    out-of-line body (`class operator TFoo.Add(...)`) the identifier here is
    the OWNER type, and ParseMethodDecl moves the post-dot name into Name. }
  Result := ParseMethodDecl(True, ACanHaveNestedProcs, True);
  OpName := Result.Name;
  Kind   := OperatorKindFromName(OpName);
  if Kind = okNone then
  begin
    Result.Free();
    Result := nil;
    raise EParseError.Create(Format(
      'Unknown operator name ''%s'' at line %d col %d in %s — expected one of'
      + ' Add, Subtract, Multiply, Divide, Equal, NotEqual, LessThan, GreaterThan,'
      + ' LessThanOrEqual, GreaterThanOrEqual, Negative',
      [OpName, OpLine, OpCol, FLexer.Filename]));
  end;
  Result.OperatorKind := Kind;
  WantArity := OperatorKindArity(Kind);
  GotArity  := Result.Params.Count;
  if GotArity <> WantArity then
  begin
    Result.Free();
    Result := nil;
    raise EParseError.Create(Format(
      'Operator ''%s'' must take exactly %d parameter(s), got %d, at line %d col %d in %s',
      [OpName, WantArity, GotArity, OpLine, OpCol, FLexer.Filename]));
  end;
end;

function TParser.ParseMethodDecl(IsFunction: Boolean; ACanHaveNestedProcs: Boolean;
  AIsOperator: Boolean): TMethodDecl;
var
  TempParams:       TStringList;
  TempConstraints:  TStringList;
  Constraint:       string;
  IsForward:        Boolean;   { 'forward;' directive seen — no body follows }
  Mark:             Int;
begin
  TempParams      := nil;
  TempConstraints := nil;
  IsForward       := False;
  Mark := FScopeNames.Count;
  Result := TMethodDecl.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    { An operator declaration has no `function` keyword — the caller has
      already consumed `class operator` and the operator NAME is current.
      Everything after the name (type params, qualified name, params, `:`
      return type, directives, body) is identical to a function. }
    if AIsOperator then
    begin
      Result.IsOperator := True;
      Result.IsStatic   := True;   { operators receive no Self }
      IsFunction        := True;   { a return type is mandatory }
      { Operators sharing a name (Multiply for TVec * Integer and
        Integer * TVec) are told apart by signature, as the design
        specifies, so every operator is implicitly `overload`: no directive
        is needed, and each gets a signature-mangled symbol. }
      Result.IsOverload := True;
    end
    else if IsFunction then
      Expect(tkFunction)
    else if Check(tkProcedure) then
      Advance()
    else if Check(tkConstructor) or Check(tkDestructor) then
    begin
      Result.IsConstructor := Check(tkConstructor);
      Advance();
    end
    else
      Expect(tkProcedure);  { will produce a clear error message }
    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected method name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Result.Name := FCurrent.Value;
    Advance();
    { Type parameter list: applies to the method itself ('function Identity<T>')
      or the generic owner class ('procedure TList<T>.Add').  Parse tentatively;
      DOT after '>' decides which case it is. }
    if Check(tkLessThan) and (PeekKind() = tkIdent) and
       (PeekKind2() in [tkGreaterThan, tkComma, tkColon]) then
    begin
      TempParams      := TStringList.Create();
      TempConstraints := TStringList.Create();
      try
        Advance();  { consume '<' }
        if not Check(tkIdent) then
          raise EParseError.Create(Format('Expected type parameter name at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        TempParams.Add(FCurrent.Value);
        Advance();
        Constraint := '';
        if Check(tkColon) then
        begin
          Advance();
          if      Check(tkClass)  then begin Constraint := 'class';  Advance(); end
          else if Check(tkRecord) then begin Constraint := 'record'; Advance(); end
          else if Check(tkIdent)  then begin Constraint := FCurrent.Value; Advance(); end
          else
            raise EParseError.Create(Format(
              'Expected ''class'', ''record'', or a type name after '':'' at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        end;
        TempConstraints.Add(Constraint);
        while Check(tkComma) do
        begin
          Advance();
          if not Check(tkIdent) then
            raise EParseError.Create(Format('Expected type parameter name at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          TempParams.Add(FCurrent.Value);
          Advance();
          Constraint := '';
          if Check(tkColon) then
          begin
            Advance();
            if      Check(tkClass)  then begin Constraint := 'class';  Advance(); end
            else if Check(tkRecord) then begin Constraint := 'record'; Advance(); end
            else if Check(tkIdent)  then begin Constraint := FCurrent.Value; Advance(); end
            else
              raise EParseError.Create(Format(
                'Expected ''class'', ''record'', or a type name after '':'' at line %d col %d in %s',
                [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          end;
          TempConstraints.Add(Constraint);
        end;
        Expect(tkGreaterThan);
        if Check(tkDot) then
        begin
          { Generic owner: procedure TList<T>.Add(...) — constraints are
            carried on the type decl, not repeated on method impls. }
          Result.OwnerTypeParams := TempParams;
          TempParams := nil;
          TempConstraints.Free();
          TempConstraints := nil;
        end
        else
        begin
          { Method's own type params: function Identity<T>(...) }
          Result.TypeParams           := TempParams;
          Result.TypeParamConstraints := TempConstraints;
          TempParams      := nil;
          TempConstraints := nil;
        end;
      finally
        TempParams.Free();
        TempConstraints.Free();
      end;
    end;
    { Qualified name: TypeName.MethodName or TypeName<T>.MethodName }
    if Check(tkDot) then
    begin
      Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected method name after ''.'' at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Result.OwnerTypeName := Result.Name;
      Result.Name          := FCurrent.Value;
      Advance();
      { Out-of-line generic METHOD impl: function TUtil.Pick<T>(...).  The
        method's own type params follow the qualified name (the <T> BEFORE the
        dot is the owner's, handled above).  Parse them into TypeParams so the
        impl matches its in-class generic-method template. }
      if (Result.TypeParams = nil) and Check(tkLessThan) and
         (PeekKind() = tkIdent) and
         (PeekKind2() in [tkGreaterThan, tkComma, tkColon]) then
      begin
        Result.TypeParams           := TStringList.Create();
        Result.TypeParamConstraints := TStringList.Create();
        Advance();  { consume '<' }
        repeat
          if not Check(tkIdent) then
            raise EParseError.Create(Format(
              'Expected type parameter name at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          Result.TypeParams.Add(FCurrent.Value);
          Advance();
          Constraint := '';
          if Check(tkColon) then
          begin
            Advance();
            if      Check(tkClass)  then begin Constraint := 'class';  Advance(); end
            else if Check(tkRecord) then begin Constraint := 'record'; Advance(); end
            else if Check(tkIdent)  then begin Constraint := FCurrent.Value; Advance(); end
            else
              raise EParseError.Create(Format(
                'Expected ''class'', ''record'', or a type name after '':'' at line %d col %d in %s',
                [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          end;
          Result.TypeParamConstraints.Add(Constraint);
          if not Check(tkComma) then Break;
          Advance();
        until False;
        Expect(tkGreaterThan);
      end;
    end;
    if Check(tkLParen) then
    begin
      Advance();
      if not Check(tkRParen) then
        ParseParamList(Result.Params);
      Expect(tkRParen);
    end;
    if IsFunction then
    begin
      Expect(tkColon);
      Result.ReturnTypeName := ParseTypeName();
    end;
    Expect(tkSemicolon);
    { Consume method directives: virtual, override, and identifier-form directives
      such as inline, cdecl, abstract, reintroduce, static, assembler, etc.  The
      removed calling conventions (stdcall, ...) are rejected here. }
    while True do
    begin
      if Check(tkVirtual) then
      begin
        Result.IsVirtual := True;
        Advance();
        if Check(tkSemicolon) then Advance();
      end
      else if Check(tkOverride) then
      begin
        Result.IsOverride := True;
        Advance();
        if Check(tkSemicolon) then Advance();
      end
      else if Check(tkExternal) then
      begin
        Result.IsExternal := True;
        Advance();
        { optional: a library name string — external 'c' name 'malloc'.
          Records a unit-level link dependency (works for implementation
          imports too, so the private routine's library still propagates). }
        if Check(tkStringLit) then
        begin
          Result.ExternalLib := FCurrent.Value;
          AddLinkLib(FCurrent.Value, FCurrent.Line, FCurrent.Col);
          Advance();
        end;
        { optional: name 'c_symbol' }
        if Check(tkIdent) and SameText(FCurrent.Value, 'name') then
        begin
          Advance();
          Result.ExternalName := FCurrent.Value;
          Expect(tkStringLit);
        end;
        NoteBoundName(Result);
        if Check(tkSemicolon) then Advance();
      end
      else if Check(tkIdent) and SameText(FCurrent.Value, 'overload') then
      begin
        Result.IsOverload := True;
        Advance();
        if Check(tkSemicolon) then Advance();
      end
      else if Check(tkIdent) and SameText(FCurrent.Value, 'abstract') then
      begin
        Result.IsAbstract := True;
        Result.IsVirtual  := True;  { abstract implies virtual }
        Advance();
        if Check(tkSemicolon) then Advance();
      end
      else if Self.IsRemovedCallingConvention() then
        Self.RejectCallingConvention()
      else if Check(tkIdent) and
              (SameText(FCurrent.Value, 'inline')      or
               SameText(FCurrent.Value, 'cdecl')       or
               SameText(FCurrent.Value, 'reintroduce') or
               SameText(FCurrent.Value, 'final')       or
               SameText(FCurrent.Value, 'assembler')   or
               SameText(FCurrent.Value, 'nostackframe') or
               SameText(FCurrent.Value, 'varargs')     or
               SameText(FCurrent.Value, 'forward')     or
               SameText(FCurrent.Value, 'deprecated')  or
               SameText(FCurrent.Value, 'platform')    or
               SameText(FCurrent.Value, 'experimental')) then
      begin
        if SameText(FCurrent.Value, 'inline') then
          Result.IsInline := True
        else if SameText(FCurrent.Value, 'nostackframe') then
          Result.NoStackFrame := True
        else if SameText(FCurrent.Value, 'varargs') then
          Result.IsVarArgs := True
        else if SameText(FCurrent.Value, 'forward') then
          IsForward := True
        else if SameText(FCurrent.Value, 'cdecl') then
          Result.CallingConv := 'cdecl';
        Advance();
        if Check(tkSemicolon) then Advance();
      end
      else
        Break;
    end;
    { Body is optional — present for standalone impls and inline class methods,
      absent for class forward declarations, external declarations, etc.
      When ACanHaveNestedProcs is True (standalone proc context), a bare
      'procedure'/'function' keyword triggers body parsing so that a nested
      sub-procedure declaration is parsed as part of the enclosing routine.
      A 'forward;'-declared routine has NO body here — the following
      'procedure'/'function' is the SEPARATE implementation, not a nested
      proc.  Without this guard the forward decl swallowed the real
      implementation (and everything up to the program's 'end.') as its body
      (issue #130 bug2). }
    if (not Result.IsExternal) and (not IsForward) and Check(tkAsmBlock) then
    begin
      { Inline-assembler body: the lexer already captured the whole asm ... end
        block as one tkAsmBlock token whose Value is the verbatim text.  Wrap it
        in a TBlock holding a single TAsmStmt; semantic treats it as opaque and
        codegen emits the text verbatim. }
      Result.Body := Self.ParseAsmBody();
      Expect(tkSemicolon);
    end
    else if (not Result.IsExternal) and (not IsForward) and
       (Check(tkBegin) or
        ((Check(tkVar) or Check(tkType) or Check(tkConst)) and
         (ACanHaveNestedProcs or SectionOpensBody())) or
        (ACanHaveNestedProcs and (Check(tkProcedure) or Check(tkFunction)))) then
    begin
      { The body sees the parameters, and a method its type's members. }
      Self.DeclareMembersOf(Result.OwnerTypeName);
      Self.DeclareParams(Result.Params);
      Result.Body := ParseBlock();
      Expect(tkSemicolon);
    end;
    Self.PopScopeNames(Mark);
  except
    Result.Free();
    raise;
  end;
end;

{ Build a TBlock whose sole statement is the TAsmStmt for the current
  tkAsmBlock token, then consume that token. }
function TParser.ParseAsmBody: TBlock;
var
  Stmt: TAsmStmt;
begin
  Result := TBlock.Create();
  Stmt := TAsmStmt.Create();
  Stmt.Line := FCurrent.Line;
  Stmt.Col  := FCurrent.Col;
  Stmt.Code := FCurrent.Value;
  Result.Stmts.Add(Stmt);
  Advance();   { consume the tkAsmBlock token }
end;

procedure TParser.ParseParamList(AParams: TObjectList);
var
  Par:         TMethodParam;
  I:           Int;
  Names:       TStringList;
  TypeN:       string;
  IsVarGrp:    Boolean;
  IsOutGrp:    Boolean;
  IsConstGrp:  Boolean;
  IsOpenArr:   Boolean;
  Default:     TASTExpr;
  DefLine:     Int;
  DefCol:      Int;
begin
  repeat
    IsOutGrp   := Check(tkOut);
    IsVarGrp   := Check(tkVar) or IsOutGrp;
    IsConstGrp := Check(tkConst);
    if IsVarGrp then Advance()
    else if IsConstGrp then Advance();
    Names := TStringList.Create();
    try
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected parameter name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Names.Add(FCurrent.Value);
      Advance();
      while Check(tkComma) do
      begin
        Advance();
        if not Check(tkIdent) then
          raise EParseError.Create(Format('Expected parameter name at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        Names.Add(FCurrent.Value);
        Advance();
      end;
      { FPC and Delphi's untyped `var Buffer` / `const Data`: no type follows
        the names.  Omitted in Blaise (ADR-0106); say so, and what to write. }
      if (IsVarGrp or IsConstGrp) and (Check(tkSemicolon) or Check(tkRParen)) then
        raise EParseError.Create(Format(
          'An untyped parameter (''%s'' has no type) is not supported in ' +
          'Blaise: give it a type; for raw memory take a typed pointer ' +
          '(Data: PByte, or ^TRecord) and pass @Variable at line %d col %d in %s',
          [Names.Strings[0], FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Expect(tkColon);
      IsOpenArr := Check(tkArray);
      if IsOpenArr then
      begin
        Advance();        { consume 'array' }
        Expect(tkOf);
        { 'array of const' — a heterogeneous variadic list.  The element type
          is the intrinsic TVarRec; each call-site bracket element is boxed
          into a (VType, VValue) record.  Reuses the open-array ABI. }
        if Check(tkConst) then
        begin
          Advance();      { consume 'const' }
          TypeN := 'TVarRec';
        end
        else
          TypeN := ParseTypeName();   { element type }
      end
      else
        TypeN := ParseTypeName();
      Default := nil;
      if Check(tkEquals) then
      begin
        if Names.Count > 1 then
          raise EParseError.Create(Format(
            'Default value not allowed in a multi-name parameter group at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        if IsVarGrp then
          raise EParseError.Create(Format(
            'Default value not allowed on var/out parameter at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        if IsOpenArr then
          raise EParseError.Create(Format(
            'Default value not allowed on open-array parameter at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        DefLine := FCurrent.Line;
        DefCol  := FCurrent.Col;
        Advance();  { consume '=' }
        Default := ParseExpr();
        if Default = nil then
          raise EParseError.Create(Format(
            'Expected default value expression at line %d col %d in %s',
            [DefLine, DefCol, FLexer.Filename]));
      end;
      for I := 0 to Names.Count - 1 do
      begin
        Par              := TMethodParam.Create();
        Par.ParamName    := Names.Strings[I];
        Par.TypeName     := TypeN;
        Par.IsVarParam   := IsVarGrp;
        Par.IsConstParam := IsConstGrp;
        Par.IsOutParam   := IsOutGrp;
        Par.IsOpenArray  := IsOpenArr;
        if (I = Names.Count - 1) and (Default <> nil) then
        begin
          Par.DefaultValue := Default;
          Default := nil;  { ownership transferred to Par }
        end;
        AParams.Add(Par);
      end;
    finally
      Names.Free();
    end;
    if Check(tkSemicolon) then
      Advance()
    else
      Break;
  until False;
end;

procedure TParser.ParseStandaloneDecl(ABlock: TBlock);
var
  IsFunc:   Boolean;
  IsStat:   Boolean;
  MD:       TMethodDecl;
begin
  { Leading `static` on an out-of-line implementation: `static function T.M ...`.
    Consume it and record the static-ness on the parsed decl, where it is later
    reconciled against the in-class declaration. }
  { Out-of-line operator body: `class operator TFoo.Add(...): TFoo; begin ... end;`
    Parsed by the same path as an in-type declaration, so the impl carries
    IsOperator/OperatorKind/IsStatic and reconciles against the declaration
    exactly as an overloaded static method does. }
  if AtClassOperator() then
  begin
    ABlock.ProcDecls.Add(ParseClassOperatorDecl(True));
    Exit;
  end;
  IsStat := False;
  if Check(tkIdent) and SameText(FCurrent.Value, 'static') and
     (PeekKind() in [tkFunction, tkProcedure]) then
  begin
    IsStat := True;
    Advance();
  end;
  IsFunc := Check(tkFunction);
  MD     := ParseMethodDecl(IsFunc, True);  { True = may have nested proc/func decls }
  if IsStat then
    MD.IsStatic := True;
  ABlock.ProcDecls.Add(MD);
end;



function TParser.ParsePropertyDecl: TPropertyDecl;
begin
  Result := TPropertyDecl.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Advance();  { consume 'property' identifier }
    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected property name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Result.Name := FCurrent.Value;
    Advance();
    { Optional index parameter: 'property Name[ParamName: TypeName]: ...',
      the name optionally prefixed by `const` as in Delphi and FPC
      (Values[const Name: string]).  The accessors' own signatures decide how
      the index is passed, so the modifier needs no record here. }
    if Check(tkLBracket) then
    begin
      Advance();  { consume '[' }
      if Check(tkConst) then
        Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format(
          'Expected index parameter name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Result.IndexParamName := FCurrent.Value;
      Advance();
      Expect(tkColon);
      Result.IndexTypeName := ParseTypeName();
      Expect(tkRBracket);
    end;
    Expect(tkColon);
    Result.TypeName := ParseTypeName();
    { Optional: read Accessor }
    if Check(tkIdent) and SameText(FCurrent.Value, 'read') then
    begin
      Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected read accessor name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Result.ReadName := FCurrent.Value;
      Advance();
    end;
    { Optional: write Accessor }
    if Check(tkIdent) and SameText(FCurrent.Value, 'write') then
    begin
      Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected write accessor name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Result.WriteName := FCurrent.Value;
      Advance();
    end;
    Expect(tkSemicolon);
    { Optional `default` directive on an indexed property — marks it as the
      class's default array property, enabling Obj[I] sugar.  It appears as a
      separate directive after the property's own semicolon:
        property Items[I: Integer]: T read Get write Put; default; }
    if Check(tkIdent) and SameText(FCurrent.Value, 'default') then
    begin
      Result.IsDefault := True;
      Advance();
      Expect(tkSemicolon);
    end;
  except
    Result.Free();
    raise;
  end;
end;

procedure TParser.ParseAttributeList(AAttrs: TStringList; AUses: TObjectList);
{ Parse zero or more `[Ident]` or `[Ident(args)]` attributes.  Bare identifier
  names are appended to AAttrs — the name list drives compiler-recognised
  behaviour ([Weak], [Unretained]) and BIF export.  When AUses is non-nil a
  TAttributeUse carrying the parsed argument expressions is additionally
  appended for each attribute, so custom-attribute constructor calls can be
  reified into typeinfo (class-level and method-level attribute sites pass a
  list; var/field sites pass nil).  Arguments are constant expressions —
  uSemantic type-checks them against the attribute class's constructor when
  it synthesises the factory thunk.  Unknown attributes are accepted silently
  here for forward compatibility with user-defined attributes. }
var
  Use:  TAttributeUse;
  Arg:  TASTExpr;
begin
  while Check(tkLBracket) do
  begin
    Advance();  { consume [ }
    if not Check(tkIdent) then
      raise EParseError.Create(Format(
        'Expected attribute name after ''['' at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    AAttrs.Add(FCurrent.Value);
    Use := nil;
    if AUses <> nil then
    begin
      Use := TAttributeUse.Create();
      Use.Name := FCurrent.Value;
      Use.Line := FCurrent.Line;
      Use.Col  := FCurrent.Col;
      AUses.Add(Use);
    end;
    Advance();  { consume attribute name }
    { Optional argument list: (expr, ...). }
    if Check(tkLParen) then
    begin
      Advance();
      if not Check(tkRParen) then
      begin
        Arg := ParseExpr();
        if Use <> nil then Use.Args.Add(Arg) else Arg.Free();
        while Check(tkComma) do
        begin
          Advance();
          Arg := ParseExpr();
          if Use <> nil then Use.Args.Add(Arg) else Arg.Free();
        end;
      end;
      Expect(tkRParen);
    end;
    Expect(tkRBracket);
  end;
end;

procedure TParser.ParseFieldDecl(AFields: TObjectList);
var
  Fld: TFieldDecl;
begin
  Fld := TFieldDecl.Create();
  Fld.Line := FCurrent.Line;
  Fld.Col  := FCurrent.Col;
  try
    ParseAttributeList(Fld.Attributes);
    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected field name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Fld.Names.Add(FCurrent.Value);
    Advance();
    while Check(tkComma) do
    begin
      Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected field name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Fld.Names.Add(FCurrent.Value);
      Advance();
    end;
    Expect(tkColon);
    Fld.TypeName := ParseTypeName();
    Expect(tkSemicolon);
    AFields.Add(Fld);
  except
    Fld.Free();
    raise;
  end;
end;

{ ------------------------------------------------------------------ }
{ Var section                                                         }
{ ------------------------------------------------------------------ }

procedure TParser.ParseVarBlock(ABlock: TBlock);
var
  IsTV: Boolean;
begin
  IsTV := Check(tkThreadVar);
  if IsTV then
    Advance()
  else
    Expect(tkVar);
  while Check(tkIdent) or Check(tkLBracket) do
    Self.ParseVarDecl(ABlock, IsTV);
end;

procedure TParser.ParseVarDecl(ABlock: TBlock; AIsThreadVar: Boolean);
var
  Decl: TVarDecl;
begin
  Decl := TVarDecl.Create();
  Decl.Line := FCurrent.Line;
  Decl.Col  := FCurrent.Col;
  Decl.IsThreadVar := AIsThreadVar;
  try
    ParseAttributeList(Decl.Attributes);
    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected variable name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Self.RejectGlobalOperator();  { operator + (...) after a var section }
    Decl.Names.Add(FCurrent.Value);
    Advance();
    while Check(tkComma) do
    begin
      Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected variable name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Decl.Names.Add(FCurrent.Value);
      Advance();
    end;
    Expect(tkColon);
    Decl.TypeName := ParseTypeName();
    { Optional initialiser: var G: T = value.  Parsed via the shared const
      value scanner; semantic folds it and codegen emits it into the data
      section.  An aggregate (array/record) type takes a parenthesised value
      list, so mark the carrier IsArrayConst for the array branch. }
    if Check(tkEquals) then
    begin
      if Decl.Names.Count <> 1 then
        raise EParseError.Create(Format(
          'An initialised variable declaration may declare only one name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Advance();  { consume '=' }
      Decl.InitConst := TConstDecl.Create();
      Decl.InitConst.Line := Decl.Line;
      Decl.InitConst.Col  := Decl.Col;
      Decl.InitConst.Name := Decl.Names.Strings[0];
      Decl.InitConst.TypeName := Decl.TypeName;
      if (Copy(Decl.TypeName, 0, 6) = 'array[') and
         not Self.AtRecordList() then
        Decl.InitConst.IsArrayConst := True;
      { `= nil` is not a constant the const scanner knows; carry it as the
        value expression so the semantic pass can check the declared type
        is pointer-like (and then drop it -- the variable is zeroed). }
      if Check(tkNil) then
        Decl.InitConst.IntValueExpr := Self.ParseExpr()
      else if Self.AtRecordAggregate() or Self.AtRecordList() then
        Self.ParseAggregateValue(Decl.InitConst)
      else
        Self.ParseConstValue(Decl.InitConst);
    end;
    Expect(tkSemicolon);
    ABlock.Decls.Add(Decl);
    Self.DeclareNames(Decl.Names);
  except
    Decl.Free();
    raise;
  end;
end;

{ ------------------------------------------------------------------ }
{ Statements                                                          }
{ ------------------------------------------------------------------ }

procedure TParser.ParseStmtList(ABlock: TBlock);
var
  Stmt: TASTStmt;
begin
  while not (Check(tkEnd) or Check(tkEOF) or Check(tkElse)) do
  begin
    Stmt := ParseStmt();
    if Stmt <> nil then
      ABlock.Stmts.Add(Stmt);
    if Check(tkSemicolon) then
      Advance()
    else
      Break;
  end;
end;

function TParser.ParseBlockVarDeclStmt: TASTStmt;
{ 'var Name: TypeName [:= Expr]' in statement position.  v1 deliberately
  minimal: one name, a named type (no inline type constructions, no
  inference).  The optional ':=' initialiser is re-evaluated every time the
  statement executes. }
var
  VS:   TVarDeclStmt;
  Line: Int;
  Col:  Int;
begin
  Line := FCurrent.Line;
  Col  := FCurrent.Col;
  Expect(tkVar);
  VS := TVarDeclStmt.Create();
  VS.Line := Line;
  VS.Col  := Col;
  VS.Decl := TVarDecl.Create();
  VS.Decl.Line := Line;
  VS.Decl.Col  := Col;
  VS.Decl.IsBlockScoped := True;
  if not Check(tkIdent) then
  begin
    VS.Free();
    raise EParseError.Create(Format(
      'Expected variable name after ''var'' at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
  VS.Decl.Names.Add(FCurrent.Value);
  Self.DeclareName(FCurrent.Value);
  Advance();
  if not Check(tkColon) then
  begin
    VS.Free();
    raise EParseError.Create(Format(
      'Block-scoped ''var'' requires an explicit type: expected '':'' ' +
      'at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
  Advance();
  if not Check(tkIdent) then
  begin
    VS.Free();
    raise EParseError.Create(Format(
      'Expected type name at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
  VS.Decl.TypeName := FCurrent.Value;
  Advance();
  if Check(tkAssign) then
  begin
    Advance();
    VS.InitExpr := Self.ParseExpr();
  end;
  Result := VS;
end;

function TParser.ParseExprCallStmt(ACallee: TASTExpr; ALine, ACol: Int): TASTStmt;
{ ACallee( args ) as a statement: the callee is the expression holding a
  procedural value (A[I], P^); FCurrent is the '('.  Takes ownership of
  ACallee. }
var
  Ind:  TIndirectFuncCallExpr;
  Stmt: TExprCallStmt;
begin
  Ind := TIndirectFuncCallExpr.Create();
  Ind.Line := ALine;
  Ind.Col := ACol;
  Ind.CalleeExpr := ACallee;
  Stmt := TExprCallStmt.Create();
  Stmt.Line := ALine;
  Stmt.Col := ACol;
  Stmt.Call := Ind;
  Advance();  { consume '(' }
  if not Check(tkRParen) then
  begin
    Ind.Args.Add(ParseExpr());
    while Check(tkComma) do
    begin
      Advance();
      Ind.Args.Add(ParseExpr());
    end;
  end;
  Expect(tkRParen);
  Result := Stmt;
end;

function TParser.ChainTailStmt(ABase: TASTExpr; const ARootName: string;
  ALine, ACol: Int): TASTStmt;
{ The rest of a statement whose designator chain a hand-written arm of
  ParseStmt has built up to ABase but cannot continue (B.O.Arr[0].Y := V,
  B.O.Grid[0][1] := V, O.Handlers[1](X);): the remaining postfix links are
  parsed as in an expression, then the statement is an assignment to the
  chain or a call through it.  Takes ownership of ABase. }
var
  Chain:     TASTExpr;
  Sub:       TStringSubscriptExpr;
  Fld:       TFieldAccessExpr;
  FldAssign: TFieldAssignment;
  SubAssign: TStaticSubscriptAssign;
  PtrWrite:  TPointerWriteStmt;
begin
  Chain := Self.ParsePostfixChain(ABase, 1);
  if not Check(tkAssign) then
    Exit(Self.CallChainStmt(Chain, ALine, ACol));
  Advance();  { consume ':=' }
  if Chain is TFieldAccessExpr then
  begin
    { ...Field := V }
    Fld := TFieldAccessExpr(Chain);
    FldAssign := TFieldAssignment.Create();
    FldAssign.Line := ALine;
    FldAssign.Col := ACol;
    FldAssign.FieldName := Fld.FieldName;
    FldAssign.MemberLine := Fld.MemberLine;
    FldAssign.MemberCol := Fld.MemberCol;
    FldAssign.ObjExpr := Fld.Base;
    Fld.Base := nil;
    { ...Field[I] := V: the postfix chain folds a subscript straight after a
      field name into the field node, so carry the index over -- dropping
      it assigned V to the whole array field }
    FldAssign.PropIndexExpr := Fld.PropIndexExpr;
    Fld.PropIndexExpr := nil;
    Fld.Free();
    FldAssign.Expr := ParseExpr();
    Exit(FldAssign);
  end;
  if (Chain is TStringSubscriptExpr) and
     (TStringSubscriptExpr(Chain).StrExpr is TFieldAccessExpr) and
     (TFieldAccessExpr(TStringSubscriptExpr(Chain).StrExpr).PropIndexExpr =
        nil) then
  begin
    { ...Field[I] := V -- an element of an array-typed field (or an indexed
      property write; the semantic pass tells them apart).  A field that
      already holds an index (Grid[I][J] := V) is the element-of-element
      case below. }
    Sub := TStringSubscriptExpr(Chain);
    Fld := TFieldAccessExpr(Sub.StrExpr);
    FldAssign := TFieldAssignment.Create();
    FldAssign.Line := ALine;
    FldAssign.Col := ACol;
    FldAssign.FieldName := Fld.FieldName;
    FldAssign.MemberLine := Fld.MemberLine;
    FldAssign.MemberCol := Fld.MemberCol;
    FldAssign.ObjExpr := Fld.Base;
    Fld.Base := nil;
    FldAssign.PropIndexExpr := Sub.IndexExpr;
    Sub.IndexExpr := nil;
    Sub.Free();  { frees the detached field node too }
    FldAssign.Expr := ParseExpr();
    Exit(FldAssign);
  end;
  if Chain is TDerefExpr then
  begin
    { ...^ := V -- a store through the pointer the chain yields }
    PtrWrite := TPointerWriteStmt.Create();
    PtrWrite.Line := ALine;
    PtrWrite.Col := ACol;
    PtrWrite.PtrExpr := TDerefExpr(Chain).Expr;
    TDerefExpr(Chain).Expr := nil;
    Chain.Free();
    PtrWrite.ValExpr := ParseExpr();
    Exit(PtrWrite);
  end;
  if Chain is TStringSubscriptExpr then
  begin
    { ...[I][J] := V -- an element of the array the chain yields }
    Sub := TStringSubscriptExpr(Chain);
    SubAssign := TStaticSubscriptAssign.Create();
    SubAssign.Line := ALine;
    SubAssign.Col := ACol;
    SubAssign.ArrayName := ARootName;
    SubAssign.BaseExpr := Sub.StrExpr;
    SubAssign.IndexExpr := Sub.IndexExpr;
    Sub.StrExpr := nil;
    Sub.IndexExpr := nil;
    Sub.Free();
    try
      SubAssign.ValueExpr := ParseExpr();
    except
      SubAssign.Free();
      raise;
    end;
    Exit(SubAssign);
  end;
  Chain.Free();
  raise EParseError.Create(Format(
    'Invalid assignment target at line %d col %d in %s',
    [ALine, ACol, FLexer.Filename]));
end;

function TParser.FoldFieldSubscript(ASub: TStringSubscriptExpr): TASTExpr;
{ A statement chain that goes on past Field[I] (H.Items[0].Show();
  O.Arr[1].N := V) holds the subscript in the field node's PropIndexExpr,
  the shape the expression parser builds for the same designator: the
  semantic pass then reads it as an array element or an indexed property
  alike.  As a separate subscript node an indexed property was analysed
  without its index ("requires an index expression").  Returns ASub
  unchanged when its base is not a field still free to take the index;
  otherwise frees it and returns the field node. }
var
  Fld: TFieldAccessExpr;
begin
  Result := ASub;
  if not (ASub.StrExpr is TFieldAccessExpr) then
    Exit;
  Fld := TFieldAccessExpr(ASub.StrExpr);
  if Fld.PropIndexExpr <> nil then
    Exit;
  Fld.PropIndexExpr := ASub.IndexExpr;
  ASub.IndexExpr := nil;
  ASub.StrExpr := nil;
  ASub.Free();
  Result := Fld;
end;

function TParser.ParseIndexTail(ABase: TASTExpr): TASTExpr;
{ The rest of a bracket whose first index is already attached to ABase (a
  field's PropIndexExpr, or a subscript's IndexExpr): each further comma
  index opens a subscript on the previous result -- Rec.G[I, J] reads as
  Rec.G[I][J], as a bare variable's A[I, J] does -- and the closing ']' is
  consumed.  Takes ownership of ABase. }
var
  Sub: TStringSubscriptExpr;
  Depth: Int;
begin
  Result := ABase;
  { inside a factor, the subscripts so far are the deepest part of it;
    a statement's chain starts here }
  Depth := 1;
  if FExprNest > 0 then
    Depth := FDeepest + 1;
  while Check(tkComma) do
  begin
    { each further index nests the subscripts one level deeper }
    Depth := Depth + 1;
    Self.CheckExprDepth(Depth, FCurrent.Line, FCurrent.Col);
    if FExprNest > 0 then
      FDeepest := Depth;
    Advance();  { consume ',' }
    Sub := TStringSubscriptExpr.Create();
    Sub.Line := FCurrent.Line;
    Sub.Col := FCurrent.Col;
    Sub.StrExpr := Result;
    Result := Sub;
    Sub.IndexExpr := ParseExpr();
  end;
  Expect(tkRBracket);
end;

function TParser.FieldIndexChainStmt(AAssign: TFieldAssignment;
  const ARootName: string; ALine, ACol: Int): TASTStmt;
{ A field statement whose bracket goes on past its first index
  (R.G[I, J] := V, O.Rows[I, J].Run();, P^.F[I].G := V), the parser standing
  on the ',' or on a ']' that more of the chain follows.
  AAssign holds the field (RecordName or ObjExpr) and the first index; the
  field node is rebuilt with that index, the remaining indices desugar as in
  an expression and the rest of the statement is an ordinary chain.  Takes
  ownership of AAssign. }
var
  Fld: TFieldAccessExpr;
begin
  Fld := TFieldAccessExpr.Create();
  Fld.Line := ALine;
  Fld.Col := ACol;
  Fld.RecordName := AAssign.RecordName;
  Fld.Base := AAssign.ObjExpr;
  Fld.FieldName := AAssign.FieldName;
  Fld.MemberLine := AAssign.MemberLine;
  Fld.MemberCol := AAssign.MemberCol;
  Fld.PropIndexExpr := AAssign.PropIndexExpr;
  AAssign.ObjExpr := nil;
  AAssign.PropIndexExpr := nil;
  AAssign.Free();
  Result := Self.ChainTailStmt(Self.ParseIndexTail(Fld), ARootName, ALine,
    ACol);
end;

function TParser.MethodCallStmtAsExpr(AMCall: TMethodCallStmt): TMethodCallExpr;
{ The expression form of a method call a statement arm has parsed, for when
  the chain goes on past it (M(x).N(y);): the receiver and arguments move
  across and AMCall is freed. }
begin
  Result := TMethodCallExpr.Create();
  Result.Line := AMCall.Line;
  Result.Col := AMCall.Col;
  Result.ObjectName := AMCall.ObjectName;
  Result.Name := AMCall.Name;
  Result.MemberLine := AMCall.MemberLine;
  Result.MemberCol := AMCall.MemberCol;
  Result.ObjExpr := AMCall.ObjExpr;
  AMCall.ObjExpr := nil;
  while AMCall.Args.Count > 0 do
    Result.Args.Add(AMCall.Args.Extract(AMCall.Args.Items[0]));
  AMCall.Free();
end;

function TParser.CallChainStmt(AExpr: TASTExpr; ALine, ACol: Int): TASTStmt;
{ A statement made of a postfix chain (GetFn()(X); GetFn()(X).Run();): the
  last link must be a call -- a call through the value the chain yields, or
  a method call on it.  Takes ownership of AExpr. }
var
  Stmt:  TExprCallStmt;
  MCall: TMethodCallStmt;
  ME:    TMethodCallExpr;
begin
  if AExpr is TIndirectFuncCallExpr then
  begin
    Stmt := TExprCallStmt.Create();
    Stmt.Line := ALine;
    Stmt.Col := ACol;
    Stmt.Call := AExpr;
    Exit(Stmt);
  end;
  if AExpr is TMethodCallExpr then
  begin
    ME := TMethodCallExpr(AExpr);
    MCall := TMethodCallStmt.Create();
    MCall.Line := ALine;
    MCall.Col := ACol;
    MCall.ObjectName := ME.ObjectName;
    MCall.Name := ME.Name;
    MCall.MemberLine := ME.MemberLine;
    MCall.MemberCol := ME.MemberCol;
    MCall.ObjExpr := ME.ObjExpr;
    ME.ObjExpr := nil;
    while ME.Args.Count > 0 do
      MCall.Args.Add(ME.Args.Extract(ME.Args.Items[0]));
    ME.Free();
    Exit(MCall);
  end;
  AExpr.Free();
  raise EParseError.Create(Format(
    'Expected a call at line %d col %d in %s',
    [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
end;

{ The links from AExpr down a chain of fields, subscripts, calls on a
  receiver and dereferences, counted without recursion. }
function ChainLength(AExpr: TASTExpr): Int;
var
  E: TASTExpr;
begin
  Result := 0;
  E := AExpr;
  while E <> nil do
  begin
    Result := Result + 1;
    if E is TFieldAccessExpr then
      E := TFieldAccessExpr(E).Base
    else if E is TStringSubscriptExpr then
      E := TStringSubscriptExpr(E).StrExpr
    else if E is TMethodCallExpr then
      E := TMethodCallExpr(E).ObjExpr
    else if E is TDerefExpr then
      E := TDerefExpr(E).Expr
    else if E is TIndirectFuncCallExpr then
      E := TIndirectFuncCallExpr(E).CalleeExpr
    else
      E := nil;
  end;
end;

procedure TParser.CheckStmtChain(AStmt: TASTStmt);
var
  Target: TASTExpr;
begin
  Target := nil;
  if AStmt is TFieldAssignment then
    Target := TFieldAssignment(AStmt).ObjExpr
  else if AStmt is TStaticSubscriptAssign then
    Target := TStaticSubscriptAssign(AStmt).BaseExpr
  else if AStmt is TPointerWriteStmt then
    Target := TPointerWriteStmt(AStmt).PtrExpr
  else if AStmt is TExprCallStmt then
    Target := TExprCallStmt(AStmt).Call
  else if AStmt is TMethodCallStmt then
    Target := TMethodCallStmt(AStmt).ObjExpr;
  { the statement is one level above its target }
  Self.CheckExprDepth(ChainLength(Target) + 1, AStmt.Line, AStmt.Col);
end;

function TParser.ParseStmt: TASTStmt;
begin
  Inc(FStmtNest);
  try
    if FStmtNest > MaxStmtDepth then
      raise EParseError.Create(Format(
        'Statements too deep: more than %d nested statements at line %d col %d in %s',
        [MaxStmtDepth, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Result := Self.ParseStmtBody();
  finally
    Dec(FStmtNest);
  end;
  if Result <> nil then
    Self.CheckStmtChain(Result);
end;

function TParser.ParseStmtBody: TASTStmt;
var
  Name:        string;
  QualUnit:    string;  { matched unit from a 'Unit.Symbol' target; unused here }
  Line, Col:   Int;
  Call:        TProcCall;
  Assign:      TAssignment;
  FldAssign:   TFieldAssignment;
  MCall:       TMethodCallStmt;
  MCallExpr:   TMethodCallExpr;
  PtrWrite:    TPointerWriteStmt;
  PtrIdNode:   TIdentExpr;
  DerefNode:   TDerefExpr;
  SecondIdent: string;
  SecondLine, SecondCol: Int;
  FldNode:     TFieldAccessExpr;
  ParenExpr:   TASTExpr;
  InnerFld:    TFieldAccessExpr;
  CastRcv:     TASTExpr;
  FCallNode:   TFuncCallExpr;
  SubAssign:   TStaticSubscriptAssign;
  SubNode:     TStringSubscriptExpr;
  ChainBase:   TASTExpr;
  ExitS:       TExitStmt;
  CallParens:  Boolean;
begin
  Result := nil;
  CallParens := False;
  Self.RejectForeignConstruct();

  if Check(tkEnd) or Check(tkEOF) or Check(tkSemicolon) or Check(tkElse) then
    Exit;

  if Check(tkIf) then
  begin
    Exit(ParseIfStmt());
  end;

  if Check(tkWhile) then
  begin
    Exit(ParseWhileStmt());
  end;

  if Check(tkRepeat) then
  begin
    Exit(ParseRepeatStmt());
  end;

  if Check(tkFor) then
  begin
    Exit(ParseForStmt());
  end;

  if Check(tkTry) then
  begin
    Exit(ParseTryStmt());
  end;

  if Check(tkRaise) then
  begin
    Exit(ParseRaiseStmt());
  end;

  if Check(tkExit) then
  begin
    ExitS      := TExitStmt.Create();
    ExitS.Line := FCurrent.Line;
    ExitS.Col  := FCurrent.Col;
    Advance();
    { Exit(X) shorthand: assign X to Result before returning.  Semantic checks
      X is assignment-compatible with the return type and that the enclosing
      routine is a function (not a procedure). }
    if Check(tkLParen) then
    begin
      Advance();
      { Exit() is a deliberate parse error, not an omission: Exit is a
        STATEMENT the compiler must know about (it returns through enclosing
        finally blocks), not a procedure, so the mandatory-parentheses rule
        for calls does not apply to it — and the bare 'Expected expression'
        the general path produced sent users hunting for a missing argument
        (issue #203).  Name the rule instead. }
      if Check(tkRParen) then
        raise EParseError.Create(Format(
          '''Exit'' is a statement, not a procedure call — write ''Exit;'' ' +
          '(or ''Exit(Value);'' inside a function); parentheses are only ' +
          'for calls at line %d col %d in %s',
          [ExitS.Line, ExitS.Col, FLexer.Filename]));
      ExitS.Value := Self.ParseExpr();
      Expect(tkRParen);
    end;
    Exit(ExitS);
  end;

  if Check(tkBreak) then
  begin
    Result      := TBreakStmt.Create();
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Advance();
    if Check(tkLParen) then
      raise EParseError.Create(Format(
        '''Break'' is a statement, not a procedure call — write ''Break;'' ' +
        'without parentheses at line %d col %d in %s',
        [Result.Line, Result.Col, FLexer.Filename]));
    Exit;
  end;

  if Check(tkContinue) then
  begin
    Result      := TContinueStmt.Create();
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Advance();
    if Check(tkLParen) then
      raise EParseError.Create(Format(
        '''Continue'' is a statement, not a procedure call — write ' +
        '''Continue;'' without parentheses at line %d col %d in %s',
        [Result.Line, Result.Col, FLexer.Filename]));
    Exit;
  end;

  if Check(tkInherited) then
  begin
    Exit(ParseInheritedStmt());
  end;

  if Check(tkCase) then
  begin
    Exit(ParseCaseStmt());
  end;

  if Check(tkBegin) then
  begin
    Exit(ParseCompoundStmt());
  end;

  { Block-scoped variable declaration statement (Phase 4):
      var Name: TypeName [:= Expr]
    Single name, explicit type (no inference), optional initialiser.  The
    name is scoped to the enclosing block; the declaration re-runs per
    execution.  docs/anonymous-methods-design.adoc + language-rationale. }
  if Check(tkVar) then
  begin
    Exit(ParseBlockVarDeclStmt());
  end;

  { A statement that begins with '(' has a parenthesised receiver, as in
    FPC and Delphi: an assignment through it, (a as TB).FX := V, or a call
    on it, (O as TChild).Free().  The parenthesised expression is the base
    of a designator chain, which must continue with at least one link. }
  if Check(tkLParen) then
  begin
    Line := FCurrent.Line;
    Col  := FCurrent.Col;
    Advance();  { consume '(' }
    ParenExpr := Self.ParseExpr();
    try
      Expect(tkRParen);
      if not (Check(tkDot) or Check(tkLBracket) or Check(tkCaret)) then
        raise EParseError.Create(Format(
          'Expected ''.'' after parenthesised statement receiver at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    except
      ParenExpr.Free();
      raise;
    end;
    Exit(Self.ChainTailStmt(ParenExpr, '', Line, Col));
  end;

  if not Check(tkIdent) then
    raise EParseError.Create(Format(
      'Expected statement at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));

  Name := FCurrent.Value;
  Line := FCurrent.Line;
  Col  := FCurrent.Col;
  Advance();

  { Unit-qualified statement target 'Unit.Symbol' (Unit may be dotted to any
    depth).  Collapse to the bare symbol so the rest of the statement parser
    treats it as an unqualified procedure call or assignment target resolved
    through the uses chain.  No-op (consumes nothing) for a same-prefixed
    record/field chain — see TryCollapseUnitQualifier. }
  TryCollapseUnitQualifier(Name, Line, Col, QualUnit);

  { Name<Args> starting a statement: the type arguments join the name, as
    in an expression.  A '(' after them is a generic routine's call (the
    final arm below; GH #217); a '.' is a static method or a constructor of a
    generic class, TW<Int>.Go(1);, which the '.' arm takes (it failed with
    "Expected '(' after generic type arguments").  GenericArgsAhead only
    matches a complete argument list followed by '.' or '(', and no
    statement starts with a comparison. }
  Self.FoldGenericArgs(Name);

  { Unit.Symbol.F := V, Unit.Symbol.M(), Unit.Symbol[I] := V: an ordinary
    chain from an identifier that keeps its unit.  The arms below know only
    the symbol's name, which another unit may export too. }
  if (QualUnit <> '') and (StrPos('<', Name) < 0) and
     (Check(tkDot) or Check(tkLBracket) or Check(tkCaret)) then
  begin
    PtrIdNode := TIdentExpr.Create();
    PtrIdNode.Line := Line;
    PtrIdNode.Col := Col;
    PtrIdNode.Name := Name;
    PtrIdNode.QualifierUnit := QualUnit;
    Exit(Self.ChainTailStmt(PtrIdNode, Name, Line, Col));
  end;

  if Check(tkLBracket) then
  begin
    { Subscript on the statement LHS.  Three shapes:
        Name[I] := V                — element write (TStaticSubscriptAssign)
        Name[I]....F := V           — field assignment through the element
                                      (TFieldAssignment via ObjExpr)
        Name[I]....M / ....M(args)  — method call on the element
                                      (TMethodCallStmt via ObjExpr) }
    Advance();  { consume '[' }
    SubAssign := TStaticSubscriptAssign.Create();
    SubAssign.Line := Line;
    SubAssign.Col := Col;
    SubAssign.ArrayName := Name;
    try
      SubAssign.IndexExpr := ParseExpr();
      { Single-dimension simple write: Name[I] := V (no comma, no chain). }
      if Check(tkRBracket) then
      begin
        Advance();  { consume ']' }
        if Check(tkAssign) then
        begin
          Advance();  { consume ':=' }
          SubAssign.ValueExpr := ParseExpr();
          Exit(SubAssign);
        end;
      end;
    except
      SubAssign.Free();
      raise;
    end;
    { Either a comma-separated multi-dimensional write Name[I, J] := V, a
      chained write Name[I][J] := V, or a postfix chain on the element
      (field/method access).  Rebuild Name[Index] as an expression base, then
      consume the remaining comma indices / '[' / '.' suffixes until the
      terminating assignment or method call.  Multi-dim and chained element
      writes are lowered to a TStaticSubscriptAssign carrying BaseExpr. }
    PtrIdNode := TIdentExpr.Create();
    PtrIdNode.Line := Line;
    PtrIdNode.Col := Col;
    PtrIdNode.Name := Name;
    SubNode := TStringSubscriptExpr.Create();
    SubNode.Line := Line;
    SubNode.Col := Col;
    SubNode.StrExpr := PtrIdNode;
    SubNode.IndexExpr := SubAssign.IndexExpr;
    SubAssign.IndexExpr := nil;  { ownership transferred to SubNode }
    SubAssign.Free();
    SubAssign := nil;
    ChainBase := SubNode;
    { Remaining comma indices inside the first bracket: Name[I, J, ...].
      Each opens a further subscript whose base is the previous one; the
      closing ']' is consumed here so the chain loop below sees the suffixes
      that follow. }
    if Check(tkComma) then
    begin
      try
        while Check(tkComma) do
        begin
          Advance();  { consume ',' }
          SubNode := TStringSubscriptExpr.Create();
          SubNode.Line := FCurrent.Line;
          SubNode.Col := FCurrent.Col;
          SubNode.StrExpr := ChainBase;
          ChainBase := SubNode;
          SubNode.IndexExpr := ParseExpr();
        end;
        Expect(tkRBracket);
      except
        ChainBase.Free();
        raise;
      end;
      { After Name[I, J] the next token is ':=' for a plain element write, or
        a further suffix for a chained access.  An immediate ':=' lowers to a
        BaseExpr element write. }
      if Check(tkAssign) then
      begin
        Advance();  { consume ':=' }
        SubNode := TStringSubscriptExpr(ChainBase);
        SubAssign := TStaticSubscriptAssign.Create();
        SubAssign.Line := Line;
        SubAssign.Col := Col;
        SubAssign.ArrayName := Name;
        try
          SubAssign.BaseExpr := SubNode.StrExpr;
          SubAssign.IndexExpr := SubNode.IndexExpr;
          SubNode.StrExpr := nil;
          SubNode.IndexExpr := nil;
          ChainBase := nil;
          SubNode.Free();
          SubAssign.ValueExpr := ParseExpr();
          Exit(SubAssign);
        except
          SubAssign.Free();
          raise;
        end;
      end;
    end;
    try
      repeat
        if Check(tkLBracket) then
        begin
          { Further subscript: ChainBase[Index] }
          Advance();  { consume '[' }
          SubNode := TStringSubscriptExpr.Create();
          SubNode.Line := FCurrent.Line;
          SubNode.Col := FCurrent.Col;
          SubNode.StrExpr := ChainBase;
          ChainBase := SubNode;
          SubNode.IndexExpr := ParseExpr();
          if Check(tkComma) then
          begin
            { Name[I].Grid[J, K] ... -- the rest is an ordinary chain }
            ChainBase := Self.ParseIndexTail(Self.FoldFieldSubscript(SubNode));
            Exit(Self.ChainTailStmt(ChainBase, Name, Line, Col));
          end;
          Expect(tkRBracket);
          if Check(tkAssign) then
          begin
            if SubNode.StrExpr is TFieldAccessExpr then
            begin
              { …Field[idx] := value — element write into an array-typed
                field (or indexed property write).  Rebuild as a
                TFieldAssignment: receiver = the field's base, index =
                the subscript. }
              Advance();  { consume ':=' }
              FldNode := TFieldAccessExpr(SubNode.StrExpr);
              FldAssign := TFieldAssignment.Create();
              FldAssign.Line := Line;
              FldAssign.Col := Col;
              FldAssign.FieldName := FldNode.FieldName;
              FldAssign.MemberLine := FldNode.MemberLine;
              FldAssign.MemberCol := FldNode.MemberCol;
              FldAssign.ObjExpr := FldNode.Base;
              FldNode.Base := nil;
              FldAssign.PropIndexExpr := SubNode.IndexExpr;
              SubNode.IndexExpr := nil;
              ChainBase := nil;
              SubNode.Free();  { frees the now-detached field node too }
              FldAssign.Expr := ParseExpr();
              Exit(FldAssign);
            end;
            { Chained element write into a nested array: Base[J] := value where
              Base is itself a subscript chain (e.g. A[I][J] := V).  Lower to a
              TStaticSubscriptAssign carrying BaseExpr = the inner-array address
              expression and IndexExpr = the final index. }
            Advance();  { consume ':=' }
            SubAssign := TStaticSubscriptAssign.Create();
            SubAssign.Line := Line;
            SubAssign.Col := Col;
            SubAssign.ArrayName := Name;
            try
              SubAssign.BaseExpr := SubNode.StrExpr;
              SubAssign.IndexExpr := SubNode.IndexExpr;
              SubNode.StrExpr := nil;
              SubNode.IndexExpr := nil;
              ChainBase := nil;
              SubNode.Free();
              SubAssign.ValueExpr := ParseExpr();
              Exit(SubAssign);
            except
              SubAssign.Free();
              raise;
            end;
          end;
          Continue;
        end;
        if Check(tkLParen) then
        begin
          { Name[I](args); — a call through the procedural value the element
            holds (a bare 'Name[I];' stays an error: calls need parentheses) }
          Exit(ParseExprCallStmt(ChainBase, Line, Col));
        end;
        if Check(tkCaret) then
          { Name[I]^ ... -- a pointer element dereferenced: Buf[0]^[1] := V,
            Buf[0]^ := V, Buf[0]^.F := V (GH #224) -- an ordinary chain }
          Exit(Self.ChainTailStmt(ChainBase, Name, Line, Col));
        if not Check(tkDot) then
          raise EParseError.Create(Format(
            'Expected ''.'' or '':='' after subscript at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        Advance();  { consume '.' }
        if not Check(tkIdent) then
          raise EParseError.Create(Format(
            'Expected field or method name at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        SecondIdent := FCurrent.Value;
        SecondLine := FCurrent.Line;
        SecondCol := FCurrent.Col;
        Advance();  { consume ident }
        if Check(tkAssign) then
        begin
          { Name[I]....F := Expr — field assignment through the element }
          Advance();  { consume ':=' }
          FldAssign := TFieldAssignment.Create();
          FldAssign.Line := Line;
          FldAssign.Col := Col;
          FldAssign.FieldName := SecondIdent;
          FldAssign.MemberLine := SecondLine;
          FldAssign.MemberCol := SecondCol;
          FldAssign.ObjExpr := ChainBase;
          ChainBase := nil;
          FldAssign.Expr := ParseExpr();
          Exit(FldAssign);
        end;
        if Check(tkLParen) then
        begin
          { Name[I]....M(args) — method call on the element }
          MCall := TMethodCallStmt.Create();
          MCall.Line := Line;
          MCall.Col := Col;
          MCall.ObjectName := '';
          MCall.Name := SecondIdent;
          MCall.MemberLine := SecondLine;
          MCall.MemberCol := SecondCol;
          MCall.ObjExpr := ChainBase;
          ChainBase := nil;
          Advance();  { consume '(' }
          if not Check(tkRParen) then
            ParseMethodCallArgList(MCall);
          Expect(tkRParen);
          if Check(tkDot) or Check(tkLBracket) or Check(tkLParen) or
            Check(tkCaret) then
            Exit(Self.ChainTailStmt(Self.MethodCallStmtAsExpr(MCall), Name,
              Line, Col));
          Exit(MCall);
        end;
        if Check(tkDot) or Check(tkLBracket) or Check(tkCaret) then
        begin
          { Extend the chain: Name[I].F.…  or  Name[I].F[J]…  or  Name[I].F^… }
          FldNode := TFieldAccessExpr.Create();
          FldNode.Line := Line;
          FldNode.Col := Col;
          FldNode.Base := ChainBase;
          FldNode.FieldName := SecondIdent;
          FldNode.MemberLine := SecondLine;
          FldNode.MemberCol := SecondCol;
          ChainBase := FldNode;
          Continue;
        end;
        { Statement boundary: Name[I]....M with no () -- a call needs its
          parentheses, as on any other receiver }
        if not Check(tkLParen) then
        begin
          ChainBase.Free();
          ChainBase := nil;
          raise EParseError.Create(Format(
            'Bare reference to ''%s'' requires () for a call at line %d col %d in %s',
            [SecondIdent, SecondLine, SecondCol, FLexer.Filename]));
        end;
        MCall := TMethodCallStmt.Create();
        MCall.Line := Line;
        MCall.Col := Col;
        MCall.ObjectName := '';
        MCall.Name := SecondIdent;
        MCall.MemberLine := SecondLine;
        MCall.MemberCol := SecondCol;
        MCall.ObjExpr := ChainBase;
        ChainBase := nil;
        Exit(MCall);
      until False;
    except
      ChainBase.Free();
      raise;
    end;
  end;

  if Check(tkCaret) then
  begin
    Advance();  { consume '^' }
    if Check(tkLParen) then
    begin
      { Ident^(args); — a call through the procedural variable a pointer
        addresses }
      PtrIdNode        := TIdentExpr.Create();
      PtrIdNode.Line   := Line;
      PtrIdNode.Col    := Col;
      PtrIdNode.Name   := Name;
      DerefNode        := TDerefExpr.Create();
      DerefNode.Line   := Line;
      DerefNode.Col    := Col;
      DerefNode.Expr   := PtrIdNode;
      Exit(ParseExprCallStmt(DerefNode, Line, Col));
    end;
    if Check(tkLBracket) or Check(tkCaret) then
    begin
      { Ident^[I] := V, Ident^[I].F := V -- an element of the array a pointer
        addresses -- and Ident^^ := V: an ordinary chain, as for
        Buf[0]^[1] := V }
      PtrIdNode        := TIdentExpr.Create();
      PtrIdNode.Line   := Line;
      PtrIdNode.Col    := Col;
      PtrIdNode.Name   := Name;
      DerefNode        := TDerefExpr.Create();
      DerefNode.Line   := Line;
      DerefNode.Col    := Col;
      DerefNode.Expr   := PtrIdNode;
      Exit(Self.ChainTailStmt(DerefNode, Name, Line, Col));
    end;
    if Check(tkDot) then
    begin
      { Deref-then-field assignment: Ident^.Field := Expr
        Re-use the field-assignment path with a TDerefExpr as ObjExpr. }
      Advance();  { consume '.' }
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected field name after ''^.'' at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      SecondIdent := FCurrent.Value;
      SecondLine := FCurrent.Line;
      SecondCol := FCurrent.Col;
      Advance();  { consume field name }
      { Build chain: handle further A^.B.C.D chaining }
      PtrIdNode        := TIdentExpr.Create();
      PtrIdNode.Line   := Line;
      PtrIdNode.Col    := Col;
      PtrIdNode.Name   := Name;
      DerefNode        := TDerefExpr.Create();
      DerefNode.Line   := Line;
      DerefNode.Col    := Col;
      DerefNode.Expr   := PtrIdNode;
      FldNode          := TFieldAccessExpr.Create();
      FldNode.Line     := Line;
      FldNode.Col      := Col;
      FldNode.Base     := DerefNode;
      FldNode.FieldName := SecondIdent;
      FldNode.MemberLine := SecondLine;
      FldNode.MemberCol := SecondCol;
      while Check(tkDot) and (PeekKind() = tkIdent) do
      begin
        Advance();
        InnerFld           := TFieldAccessExpr.Create();
        InnerFld.Line      := FCurrent.Line;
        InnerFld.Col       := FCurrent.Col;
        InnerFld.FieldName := FCurrent.Value;
        InnerFld.MemberLine := FCurrent.Line;
        InnerFld.MemberCol := FCurrent.Col;
        InnerFld.Base      := FldNode;
        FldNode            := InnerFld;
        Advance();
      end;
      { Ident^.A^.B := V, Ident^.A^.M(): another dereference continues the
        chain, which the general postfix path ends in a write or a call }
      if Check(tkCaret) then
        Exit(Self.ChainTailStmt(FldNode, Name, Line, Col));
      if not Check(tkLBracket) and not Check(tkAssign) then
      begin
        { Ident^.Method(args) / Ident^.A.Method: a method call on the
          dereferenced value, not a field write }
        MCall := TMethodCallStmt.Create();
        MCall.Line := Line;
        MCall.Col := Col;
        MCall.ObjectName := '';
        MCall.Name := FldNode.FieldName;
        MCall.MemberLine := FldNode.MemberLine;
        MCall.MemberCol := FldNode.MemberCol;
        MCall.ObjExpr := FldNode.Base;
        FldNode.Base := nil;
        FldNode.Free();
        { Ident^.M; with no () -- a call needs its parentheses }
        if not Check(tkLParen) then
        begin
          SecondIdent := MCall.Name;
          MCall.Free();
          raise EParseError.Create(Format(
            'Bare reference to ''%s'' requires () for a call at line %d col %d in %s',
            [SecondIdent, Line, Col, FLexer.Filename]));
        end;
        Advance();  { consume '(' }
        if not Check(tkRParen) then
          ParseMethodCallArgList(MCall);
        Expect(tkRParen);
        { Ident^.M(args)^.F := V, Ident^.M(args).N(): on past the call }
        if Check(tkDot) or Check(tkLBracket) or Check(tkLParen) or
          Check(tkCaret) then
          Exit(Self.ChainTailStmt(Self.MethodCallStmtAsExpr(MCall), Name,
            Line, Col));
        Exit(MCall);
      end;
      FldAssign         := TFieldAssignment.Create();
      FldAssign.Line    := Line;
      FldAssign.Col     := Col;
      FldAssign.ObjExpr := FldNode.Base;
      FldAssign.FieldName := FldNode.FieldName;
      FldAssign.MemberLine := FldNode.MemberLine;
      FldAssign.MemberCol := FldNode.MemberCol;
      FldNode.Base      := nil;
      FldNode.Free();
      if Check(tkLBracket) then
      begin
        Advance();
        FldAssign.PropIndexExpr := ParseExpr();
        { Ident^.F[I, J] := V, Ident^.F[I].G := V, Ident^.F[I][J] := V: the
          chain goes on past the element, as an ordinary chain }
        if Check(tkComma) or (Check(tkRBracket) and
           (PeekKind() in [tkDot, tkLBracket, tkCaret, tkLParen])) then
          Exit(Self.FieldIndexChainStmt(FldAssign, Name, Line, Col));
        Expect(tkRBracket);
      end;
      Expect(tkAssign);
      FldAssign.Expr := ParseExpr();
      Result := FldAssign;
    end
    else
    begin
      { Plain pointer dereference assignment: Ident^ := Expr }
      Expect(tkAssign);
      PtrWrite         := TPointerWriteStmt.Create();
      PtrWrite.Line    := Line;
      PtrWrite.Col     := Col;
      PtrIdNode        := TIdentExpr.Create();
      PtrIdNode.Line   := Line;
      PtrIdNode.Col    := Col;
      PtrIdNode.Name   := Name;
      PtrWrite.PtrExpr := PtrIdNode;
      PtrWrite.ValExpr := ParseExpr();
      Result := PtrWrite;
    end;
  end
  else if Check(tkDot) then
  begin
    Advance();
    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected field or method name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    SecondIdent := FCurrent.Value;
    SecondLine := FCurrent.Line;
    SecondCol := FCurrent.Col;
    Advance();
    { Obj.Method<Args>(..) / TypeName.Method<Args>(..) as a statement: the
      type arguments join the method name, as in an expression }
    Self.FoldGenericArgs(SecondIdent);

    if Check(tkLBracket) then
    begin
      { Ident '.' Ident '[' ... — either an indexed property write
        (Ident.Field[Index] := Expr) or a subscripted chain with field
        access (Self.FStack[I].Count := Expr). }
      Advance();  { consume '[' }
      PtrIdNode      := TIdentExpr.Create();
      PtrIdNode.Line := Line;
      PtrIdNode.Col  := Col;
      PtrIdNode.Name := Name;
      FldNode          := TFieldAccessExpr.Create();
      FldNode.Line     := Line;
      FldNode.Col      := Col;
      FldNode.Base     := PtrIdNode;
      FldNode.FieldName := SecondIdent;
      FldNode.MemberLine := SecondLine;
      FldNode.MemberCol := SecondCol;
      SubNode            := TStringSubscriptExpr.Create();
      SubNode.Line       := Line;
      SubNode.Col        := Col;
      SubNode.StrExpr    := FldNode;
      SubNode.IndexExpr  := ParseExpr();
      if Check(tkComma) then
        { Ident.Field[I, J] ... -- the rest is an ordinary chain }
        Exit(Self.ChainTailStmt(
          Self.ParseIndexTail(Self.FoldFieldSubscript(SubNode)), Name, Line,
          Col));
      Expect(tkRBracket);
      if Check(tkAssign) then
      begin
        { Indexed property / array-element write: Ident.Field[Index] := Expr.
          Semantic sets IsElemWrite when the field is an array type. }
        FldAssign := TFieldAssignment.Create();
        FldAssign.Line := Line;
        FldAssign.Col := Col;
        FldAssign.RecordName := Name;
        FldAssign.FieldName := SecondIdent;
        FldAssign.MemberLine := SecondLine;
        FldAssign.MemberCol := SecondCol;
        FldAssign.PropIndexExpr := SubNode.IndexExpr;
        SubNode.IndexExpr := nil;
        SubNode.Free();
        SubNode := nil;
        FldNode.Base := nil;
        PtrIdNode.Free();
        PtrIdNode := nil;
        FldNode.Free();
        FldNode := nil;
        Advance();  { consume ':=' }
        FldAssign.Expr := ParseExpr();
        Result := FldAssign;
      end
      else
      begin
        { Chain after subscript: Self.FStack[I].Count := ... or
          Self.FStack[I].Method(args) }
        ChainBase := Self.FoldFieldSubscript(SubNode);
        SubNode := nil;
        try
          repeat
            if Check(tkDot) then
            begin
              Advance();  { consume '.' }
              if not Check(tkIdent) then
                raise EParseError.Create(Format(
                  'Expected field or method name at line %d col %d in %s',
                  [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
              SecondIdent := FCurrent.Value;
              SecondLine := FCurrent.Line;
              SecondCol := FCurrent.Col;
              Advance();
              if Check(tkAssign) then
              begin
                Advance();  { consume ':=' }
                FldAssign := TFieldAssignment.Create();
                FldAssign.Line := Line;
                FldAssign.Col := Col;
                FldAssign.FieldName := SecondIdent;
                FldAssign.MemberLine := SecondLine;
                FldAssign.MemberCol := SecondCol;
                FldAssign.ObjExpr := ChainBase;
                ChainBase := nil;
                FldAssign.Expr := ParseExpr();
                Exit(FldAssign);
              end;
              if Check(tkLParen) then
              begin
                MCall := TMethodCallStmt.Create();
                MCall.Line := Line;
                MCall.Col := Col;
                MCall.ObjectName := '';
                MCall.Name := SecondIdent;
                MCall.MemberLine := SecondLine;
                MCall.MemberCol := SecondCol;
                MCall.ObjExpr := ChainBase;
                ChainBase := nil;
                Advance();  { consume '(' }
                if not Check(tkRParen) then
                  ParseMethodCallArgList(MCall);
                Expect(tkRParen);
                if Check(tkDot) or Check(tkLBracket) or Check(tkLParen) or
                  Check(tkCaret) then
                  Exit(Self.ChainTailStmt(Self.MethodCallStmtAsExpr(MCall),
                    Name, Line, Col));
                Exit(MCall);
              end;
              InnerFld := TFieldAccessExpr.Create();
              InnerFld.Line := FCurrent.Line;
              InnerFld.Col := FCurrent.Col;
              InnerFld.Base := ChainBase;
              InnerFld.FieldName := SecondIdent;
              InnerFld.MemberLine := SecondLine;
              InnerFld.MemberCol := SecondCol;
              ChainBase := InnerFld;
            end
            else if Check(tkLBracket) then
            begin
              Advance();  { consume '[' }
              SubNode := TStringSubscriptExpr.Create();
              SubNode.Line := FCurrent.Line;
              SubNode.Col := FCurrent.Col;
              SubNode.StrExpr := ChainBase;
              ChainBase := SubNode;
              SubNode.IndexExpr := ParseExpr();
              if Check(tkComma) then
              begin
                { …Field[I, J] … -- the rest is an ordinary chain }
                ChainBase := Self.ParseIndexTail(
                  Self.FoldFieldSubscript(SubNode));
                Exit(Self.ChainTailStmt(ChainBase, Name, Line, Col));
              end;
              Expect(tkRBracket);
              { A subscript-terminated chain can itself be an assignment target
                (GH #187): Aouter.ora[x].innerOneArr[c] := V.  Mirror the
                bare-Name[...] loop above — without this the loop Breaks and the
                unconditional raise below rejects the '.:=' as "after chain". }
              if Check(tkAssign) then
              begin
                if (SubNode.StrExpr is TFieldAccessExpr) and
                   (TFieldAccessExpr(SubNode.StrExpr).PropIndexExpr = nil) then
                begin
                  { …Field[idx] := value — element write into an array-typed
                    field; rebuild as a TFieldAssignment with the subscript as
                    PropIndexExpr. }
                  Advance();  { consume ':=' }
                  FldNode := TFieldAccessExpr(SubNode.StrExpr);
                  FldAssign := TFieldAssignment.Create();
                  FldAssign.Line := Line;
                  FldAssign.Col := Col;
                  FldAssign.FieldName := FldNode.FieldName;
                  FldAssign.MemberLine := FldNode.MemberLine;
                  FldAssign.MemberCol := FldNode.MemberCol;
                  FldAssign.ObjExpr := FldNode.Base;
                  FldNode.Base := nil;
                  FldAssign.PropIndexExpr := SubNode.IndexExpr;
                  SubNode.IndexExpr := nil;
                  ChainBase := nil;
                  SubNode.Free();  { frees the now-detached field node too }
                  FldAssign.Expr := ParseExpr();
                  Exit(FldAssign);
                end;
                { Nested array element write: Base[J] := value where Base is
                  itself a subscript chain (e.g. A[I][J] := V). }
                Advance();  { consume ':=' }
                SubAssign := TStaticSubscriptAssign.Create();
                SubAssign.Line := Line;
                SubAssign.Col := Col;
                SubAssign.ArrayName := Name;
                try
                  SubAssign.BaseExpr := SubNode.StrExpr;
                  SubAssign.IndexExpr := SubNode.IndexExpr;
                  SubNode.StrExpr := nil;
                  SubNode.IndexExpr := nil;
                  ChainBase := nil;
                  SubNode.Free();
                  SubAssign.ValueExpr := ParseExpr();
                  Exit(SubAssign);
                except
                  SubAssign.Free();
                  raise;
                end;
              end;
              ChainBase := Self.FoldFieldSubscript(SubNode);
            end
            else
              Break;
          until False;
        except
          ChainBase.Free();
          raise;
        end;
        { any other link (a call through an element, O.Handlers[1](X);) }
        Exit(Self.ChainTailStmt(ChainBase, Name, Line, Col));
      end;
    end
    else if Check(tkAssign) then
    begin
      { Field assignment: Ident '.' Ident ':=' Expr }
      FldAssign := TFieldAssignment.Create();
      FldAssign.Line := Line;
      FldAssign.Col := Col;
      FldAssign.RecordName := Name;
      FldAssign.FieldName := SecondIdent;
      FldAssign.MemberLine := SecondLine;
      FldAssign.MemberCol := SecondCol;
      Expect(tkAssign);
      FldAssign.Expr := ParseExpr();
      Result := FldAssign;
    end
    else
    begin
      { Method call: Ident '.' Ident ['(' [args] ')'] — may chain to
        Ident.Ident.Ident... with further '.' before the final method call. }
      if Check(tkDot) then
      begin
        { Chained: AProg.UsedUnits.Add(...) — build a field-access chain as
          the receiver expression. }
        MCall            := TMethodCallStmt.Create();
        MCall.Line       := Line;
        MCall.Col        := Col;
        MCall.ObjectName := '';
        { Build chain: AProg -> AProg.UsedUnits }
        PtrIdNode        := TIdentExpr.Create();
        PtrIdNode.Line   := Line;
        PtrIdNode.Col    := Col;
        PtrIdNode.Name   := Name;
        FldNode          := TFieldAccessExpr.Create();
        FldNode.Line     := Line;
        FldNode.Col      := Col;
        FldNode.Base     := PtrIdNode;
        FldNode.FieldName:= SecondIdent;
        FldNode.MemberLine := SecondLine;
        FldNode.MemberCol := SecondCol;
        MCall.ObjExpr    := FldNode;
        while Check(tkDot) do
        begin
          Advance();
          if not Check(tkIdent) then
            raise EParseError.Create(Format('Expected field or method name at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          SecondIdent := FCurrent.Value;
          SecondLine := FCurrent.Line;
          SecondCol := FCurrent.Col;
          Advance();
          if Check(tkDot) or Check(tkCaret) then
          begin
            { Still more chain — extend field access path }
            FldNode          := TFieldAccessExpr.Create();
            FldNode.Line     := Line;
            FldNode.Col      := Col;
            FldNode.Base     := MCall.ObjExpr;
            FldNode.FieldName:= SecondIdent;
            FldNode.MemberLine := SecondLine;
            FldNode.MemberCol := SecondCol;
            if Check(tkCaret) then
            begin
              { A.B.P^.F := V, A.B.P^ := V, A.B.P^(X): an ordinary chain }
              MCall.ObjExpr := nil;
              MCall.Free();
              MCall := nil;
              Exit(Self.ChainTailStmt(FldNode, Name, Line, Col));
            end;
            MCall.ObjExpr    := FldNode;
          end
          else if Check(tkLBracket) then
          begin
            { Chained indexed L-value: A.B.C[idx] := value — element write
              into an array-typed field (or indexed property write) reached
              via a chain.  Semantic disambiguates field vs property. }
            Advance();  { consume '[' }
            FldAssign           := TFieldAssignment.Create();
            FldAssign.Line      := Line;
            FldAssign.Col       := Col;
            FldAssign.FieldName := SecondIdent;
            FldAssign.MemberLine := SecondLine;
            FldAssign.MemberCol := SecondCol;
            FldAssign.ObjExpr   := MCall.ObjExpr;
            MCall.ObjExpr       := nil;  { transfer ownership }
            MCall.Free();
            MCall := nil;
            FldAssign.PropIndexExpr := ParseExpr();
            if Check(tkComma) then
              Exit(Self.FieldIndexChainStmt(FldAssign, Name, Line, Col));
            Expect(tkRBracket);
            if not Check(tkAssign) then
            begin
              { the chain goes on past the element -- A.B.Arr[I].F := V,
                A.B.Grid[I][J] := V, A.B.Handlers[I](X), A.B.Items[I].M();
                the index stays on the field node (FoldFieldSubscript) }
              FldNode := TFieldAccessExpr.Create();
              FldNode.Line := Line;
              FldNode.Col := Col;
              FldNode.Base := FldAssign.ObjExpr;
              FldNode.FieldName := FldAssign.FieldName;
              FldNode.MemberLine := FldAssign.MemberLine;
              FldNode.MemberCol := FldAssign.MemberCol;
              FldAssign.ObjExpr := nil;
              FldNode.PropIndexExpr := FldAssign.PropIndexExpr;
              FldAssign.PropIndexExpr := nil;
              FldAssign.Free();
              Exit(Self.ChainTailStmt(FldNode, Name, Line, Col));
            end;
            Expect(tkAssign);
            FldAssign.Expr := ParseExpr();
            Exit(FldAssign);
          end
          else
          begin
            MCall.Name := SecondIdent;
            MCall.MemberLine := SecondLine;
            MCall.MemberCol := SecondCol;
            if Check(tkLParen) then
            begin
              CallParens := True;
              Advance();
              if not Check(tkRParen) then
                ParseMethodCallArgList(MCall);
              Expect(tkRParen);
              { A.B.M(args).F.N(...), A.B.M(args)[I] := V, A.B.M(args)(X):
                the chain goes on past the call -- carry on as in an
                expression (the two-level Name.M(args). arm's twin). }
              if Check(tkDot) or Check(tkLBracket) or Check(tkLParen) or
                Check(tkCaret) then
              begin
                MCallExpr        := TMethodCallExpr.Create();
                MCallExpr.Line   := Line;
                MCallExpr.Col    := Col;
                MCallExpr.Name   := MCall.Name;
                MCallExpr.MemberLine := MCall.MemberLine;
                MCallExpr.MemberCol := MCall.MemberCol;
                MCallExpr.ObjExpr := MCall.ObjExpr;
                MCall.ObjExpr    := nil;
                while MCall.Args.Count > 0 do
                  MCallExpr.Args.Add(MCall.Args.Extract(MCall.Args.Items[0]));
                MCall.Free();
                MCall := nil;
                Exit(Self.ChainTailStmt(MCallExpr, Name, Line, Col));
              end;
            end;
            Break;
          end;
        end;
        { Chained field assignment: A.B.C := value }
        if Check(tkAssign) then
        begin
          Advance();
          FldAssign           := TFieldAssignment.Create();
          FldAssign.Line      := Line;
          FldAssign.Col       := Col;
          FldAssign.FieldName := MCall.Name;
          FldAssign.MemberLine := MCall.MemberLine;
          FldAssign.MemberCol := MCall.MemberCol;
          FldAssign.ObjExpr   := MCall.ObjExpr;
          MCall.ObjExpr       := nil;  { transfer ownership — prevent double-free }
          MCall.Free();
          MCall := nil;
          FldAssign.Expr := ParseExpr();
          Exit(FldAssign);
        end;
        { A.B.M; with no () -- a call needs its parentheses here too }
        if not CallParens then
        begin
          SecondIdent := MCall.Name;
          MCall.Free();
          MCall := nil;
          raise EParseError.Create(Format(
            'Bare reference to ''%s'' requires () for a call at line %d col %d in %s',
            [SecondIdent, SecondLine, SecondCol, FLexer.Filename]));
        end;
        Result := MCall;
      end
      else
      begin
        MCall            := TMethodCallStmt.Create();
        MCall.Line       := Line;
        MCall.Col        := Col;
        MCall.ObjectName := Name;
        MCall.Name       := SecondIdent;
        MCall.MemberLine := SecondLine;
        MCall.MemberCol := SecondCol;
        if Check(tkCaret) then
        begin
          { Name.Field^.X := V, Name.Field^.M(): the field is a pointer and
            the dereference continues the chain, which the general postfix
            path ends in a write or a call }
          MCall.Free();
          MCall := nil;
          FldNode            := TFieldAccessExpr.Create();
          FldNode.Line       := Line;
          FldNode.Col        := Col;
          FldNode.RecordName := Name;
          FldNode.FieldName  := SecondIdent;
          FldNode.MemberLine := SecondLine;
          FldNode.MemberCol  := SecondCol;
          Exit(Self.ChainTailStmt(FldNode, Name, Line, Col));
        end;
        if Check(tkLParen) then
        begin
          Advance();
          if not Check(tkRParen) then
            ParseMethodCallArgList(MCall);
          Expect(tkRParen);
        end
        else if not Check(tkDot) then
        begin
          { Bare 'Obj.Method' with no '(' and no further '.' chain — a
            parameterless method call written without its mandatory parentheses.
            (A following '.' is a post-call/field chain handled just below; a
            terminating bare reference is the error case.)  Every call carries ()
            even with no arguments — see language-rationale.adoc, "Mandatory
            parentheses on zero-argument calls". }
          MCall.Free();
          MCall := nil;
          raise EParseError.Create(Format(
            'Bare reference to ''%s.%s'' requires () for a call at line %d col %d in %s',
            [Name, SecondIdent, Line, Col, FLexer.Filename]));
        end;
        { Name.GetFn(args)(more): a call through the procedural value the
          method returns -- the full postfix chain, which ends in a call or
          a write (the GetFn(args)(more) twin is in the plain-call arm) }
        if Check(tkLParen) then
        begin
          MCallExpr            := TMethodCallExpr.Create();
          MCallExpr.Line       := Line;
          MCallExpr.Col        := Col;
          MCallExpr.ObjectName := MCall.ObjectName;
          MCallExpr.Name       := MCall.Name;
          MCallExpr.MemberLine := MCall.MemberLine;
          MCallExpr.MemberCol := MCall.MemberCol;
          while MCall.Args.Count > 0 do
            MCallExpr.Args.Add(MCall.Args.Extract(MCall.Args.Items[0]));
          MCall.Free();
          MCall := nil;
          Exit(Self.ChainTailStmt(MCallExpr, Name, Line, Col));
        end;
        { Name.GetObj(args)[I] := V: an element of what the method returns }
        if Check(tkLBracket) then
        begin
          MCallExpr            := TMethodCallExpr.Create();
          MCallExpr.Line       := Line;
          MCallExpr.Col        := Col;
          MCallExpr.ObjectName := MCall.ObjectName;
          MCallExpr.Name       := MCall.Name;
          MCallExpr.MemberLine := MCall.MemberLine;
          MCallExpr.MemberCol := MCall.MemberCol;
          while MCall.Args.Count > 0 do
            MCallExpr.Args.Add(MCall.Args.Extract(MCall.Args.Items[0]));
          MCall.Free();
          MCall := nil;
          Exit(Self.ChainTailStmt(MCallExpr, Name, Line, Col));
        end;
        { Post-method chain: Name.Method(args).Field := value, or
          .Method2(args) -- any number of links (.M2(x).M3(y);), so the rest
          is the general postfix chain.  This arm used to fold one link and
          stop: a third call failed with "Expected 'end' but got '.'"
          (BUG-20261106-three-call-chain-stmt). }
        if Check(tkDot) or Check(tkCaret) then
        begin
          { ...or Name.Method(args)^.Field := value, a write through the
            pointer the method returns (BUG-20261215-deref-call-stmt) }
          MCallExpr := Self.MethodCallStmtAsExpr(MCall);
          MCall := nil;
          Exit(Self.ChainTailStmt(MCallExpr, Name, Line, Col));
        end;
        Result := MCall;
      end;
    end;
  end
  else if Check(tkAssign) then
  begin
    Advance();
    Assign      := TAssignment.Create();
    Assign.Line := Line;
    Assign.Col  := Col;
    Assign.Name := Name;
    Assign.QualifierUnit := QualUnit;
    Assign.Expr := ParseExpr();
    Result := Assign;
  end
  else
  begin
    { Typecast-then-method-call statement: TCast(expr).Method(args)
      or chained Ident(arg).Field.Method(args). Detect by peeking for
      '(' followed by a '.' after the paren closure — parse directly
      into a TFuncCallExpr receiver so the inner arg lives on. }
    if Check(tkLParen) then
    begin
      FCallNode      := TFuncCallExpr.Create();
      FCallNode.Line := Line;
      FCallNode.Col  := Col;
      FCallNode.Name := Name;
      FCallNode.QualifierUnit := QualUnit;
      Advance();  { '(' }
      if not Check(tkRParen) then
      begin
        FCallNode.Args.Add(ParseCallArg(Name));
        while Check(tkComma) do
        begin
          Advance();
          FCallNode.Args.Add(ParseCallArg(Name));
        end;
      end;
      Expect(tkRParen);
      CastRcv := FCallNode;
      if Check(tkLParen) then
        { F(args)(more): a call through the procedural value F returns, or
          a write to what that call leads to, F(args)(more)^.G := V }
        Exit(Self.ChainTailStmt(FCallNode, Name, Line, Col));
      if Check(tkLBracket) then
        { F(args)[I] := V or F(args)[I].M(): an element of what F returns --
          a default-property write when F returns a class or record }
        Exit(Self.ChainTailStmt(FCallNode, Name, Line, Col));
      if Check(tkCaret) then
      begin
        { F(args)^ ... : dereference the returned pointer }
        DerefNode      := TDerefExpr.Create();
        DerefNode.Line := FCurrent.Line;
        DerefNode.Col  := FCurrent.Col;
        DerefNode.Expr := FCallNode;
        CastRcv        := DerefNode;
        Advance();  { consume '^' }
        if Check(tkAssign) then
        begin
          { F(args)^ := Expr }
          Advance();
          DerefNode.Expr   := nil;
          DerefNode.Free();
          PtrWrite         := TPointerWriteStmt.Create();
          PtrWrite.Line    := Line;
          PtrWrite.Col     := Col;
          PtrWrite.PtrExpr := FCallNode;
          PtrWrite.ValExpr := ParseExpr();
          Exit(PtrWrite);
        end;
        { F(args)^[I] := V, F(args)^^ := V, F(args)^(X); }
        if Check(tkLBracket) or Check(tkCaret) or Check(tkLParen) then
          Exit(Self.ChainTailStmt(DerefNode, Name, Line, Col));
        if not Check(tkDot) then
          raise EParseError.Create(Format(
            'Expected ''.'' or '':='' after ''^'' at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      end;
      if Check(tkDot) then
      begin
        { Chain parse: each step reads '.Ident', then either '(' (call) or
          more '.'. The final method call terminates as TMethodCallStmt. }
        while Check(tkDot) do
        begin
          Advance();
          if not Check(tkIdent) then
            raise EParseError.Create(Format('Expected field or method name at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          SecondIdent := FCurrent.Value;
          SecondLine := FCurrent.Line;
          SecondCol := FCurrent.Col;
          Advance();
          if Check(tkLParen) then
          begin
            MCall            := TMethodCallStmt.Create();
            MCall.Line       := Line;
            MCall.Col        := Col;
            MCall.ObjectName := '';
            MCall.Name       := SecondIdent;
            MCall.MemberLine := SecondLine;
            MCall.MemberCol := SecondCol;
            MCall.ObjExpr    := CastRcv;
            Advance();  { consume '(' }
            if not Check(tkRParen) then
              ParseMethodCallArgList(MCall);
            Expect(tkRParen);
            { F(x).M(y).N(z); / F(x).M(y)[I] := V: the chain goes on past
              this call -- the rest is the general postfix chain
              (BUG-20261106-three-call-chain-stmt) }
            if Check(tkDot) or Check(tkLBracket) or Check(tkLParen) or
              Check(tkCaret) then
              Exit(Self.ChainTailStmt(Self.MethodCallStmtAsExpr(MCall), Name,
                Line, Col));
            Exit(MCall);
          end;
          FldNode            := TFieldAccessExpr.Create();
          FldNode.Line       := Line;
          FldNode.Col        := Col;
          FldNode.Base       := CastRcv;
          FldNode.FieldName  := SecondIdent;
          FldNode.MemberLine := SecondLine;
          FldNode.MemberCol := SecondCol;
          CastRcv            := FldNode;
          { F(...).P^ := V, F(...).P^.G := V }
          if Check(tkCaret) then
            Exit(Self.ChainTailStmt(CastRcv, Name, Line, Col));
          if Check(tkLBracket) then
          begin
            { F(...).Arr[I] := V: an element write into an array field (or
              an indexed property) of the call's result }
            Advance();  { consume '[' }
            FldAssign := TFieldAssignment.Create();
            FldAssign.Line := Line;
            FldAssign.Col := Col;
            FldAssign.FieldName := FldNode.FieldName;
            FldAssign.MemberLine := FldNode.MemberLine;
            FldAssign.MemberCol := FldNode.MemberCol;
            FldAssign.ObjExpr := FldNode.Base;
            FldNode.Base := nil;
            FldNode.Free();
            CastRcv := nil;
            FldAssign.PropIndexExpr := ParseExpr();
            { F(...).Arr[I].G := V, F(...).Arr[I].M(): the chain goes on past
              the element, as an ordinary chain }
            if Check(tkComma) or (Check(tkRBracket) and
               (PeekKind() in [tkDot, tkLBracket, tkCaret, tkLParen])) then
              Exit(Self.FieldIndexChainStmt(FldAssign, Name, Line, Col));
            Expect(tkRBracket);
            Expect(tkAssign);
            FldAssign.Expr := ParseExpr();
            Exit(FldAssign);
          end;
        end;
        { Field assignment through typecast/chain: TCast(expr).Field := value }
        if Check(tkAssign) and (CastRcv is TFieldAccessExpr) then
        begin
          Advance(); { consume ':=' }
          FldAssign          := TFieldAssignment.Create();
          FldAssign.Line     := Line;
          FldAssign.Col      := Col;
          FldAssign.FieldName := TFieldAccessExpr(CastRcv).FieldName;
          FldAssign.MemberLine := TFieldAccessExpr(CastRcv).MemberLine;
          FldAssign.MemberCol := TFieldAccessExpr(CastRcv).MemberCol;
          FldAssign.ObjExpr  := TFieldAccessExpr(CastRcv).Base;
          TFieldAccessExpr(CastRcv).Base := nil; { transfer ownership }
          CastRcv.Free();
          FldAssign.Expr := ParseExpr();
          Exit(FldAssign);
        end;
        { F(...).M; with no () -- a call needs its parentheses here too }
        if CastRcv is TFieldAccessExpr then
        begin
          CastRcv.Free();
          raise EParseError.Create(Format(
            'Bare reference to ''%s'' requires () for a call at line %d col %d in %s',
            [SecondIdent, SecondLine, SecondCol, FLexer.Filename]));
        end;
        raise EParseError.Create(Format(
          'Expected method call after typecast at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      end;
      { No '.': it was a plain procedure/function call. Move args to a
        fresh TProcCall using FPC-style Extract (removes without freeing). }
      Call      := TProcCall.Create();
      Call.Line := Line;
      Call.Col  := Col;
      Call.Name := Name;
      Call.QualifierUnit := FCallNode.QualifierUnit;
      while FCallNode.Args.Count > 0 do
        Call.Args.Add(FCallNode.Args.Extract(FCallNode.Args.Items[0]));
      FCallNode.Free();
      Exit(Call);
    end;
    { Bare identifier in statement position with no '(' — a parameterless
      procedure/function call written without its mandatory parentheses.
      Every call carries () even with no arguments (see language-rationale.adoc,
      "Mandatory parentheses on zero-argument calls"). }
    raise EParseError.Create(Format(
      'Bare reference to ''%s'' requires () for a call at line %d col %d in %s',
      [Name, Line, Col, FLexer.Filename]));
  end;
end;

function TParser.ParseWhileStmt: TWhileStmt;
begin
  Result := TWhileStmt.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkWhile);
    Result.Condition := ParseExpr();
    Expect(tkDo);
    Result.Body := ParseStmt();
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseRepeatStmt: TRepeatStmt;
var
  Stmt: TASTStmt;
begin
  Result := TRepeatStmt.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkRepeat);
    Result.Body := TCompoundStmt.Create();
    Result.Body.Line := FCurrent.Line;
    Result.Body.Col  := FCurrent.Col;
    while not (Check(tkUntil) or Check(tkEOF)) do
    begin
      Stmt := ParseStmt();
      if Stmt <> nil then
        Result.Body.Stmts.Add(Stmt);
      if Check(tkSemicolon) then
        Advance()
      else
        Break;
    end;
    Expect(tkUntil);
    Result.Condition := ParseExpr();
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseIfStmt: TIfStmt;
begin
  Result := TIfStmt.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkIf);
    Result.Condition := ParseExpr();
    Expect(tkThen);
    Result.ThenStmt := ParseStmt();
    // 'if cond then { comment } else' leaves ThenStmt nil when the comment is the only body.
    // Substitute an empty compound so EmitIfStmt can always call EmitStmt.
    if Result.ThenStmt = nil then
      Result.ThenStmt := TCompoundStmt.Create();
    if Check(tkElse) then
    begin
      Advance();
      { 'else if' continues the chain at the depth of this if }
      if Check(tkIf) then
      begin
        Dec(FStmtNest);
        try
          Result.ElseStmt := ParseStmt();
        finally
          Inc(FStmtNest);
        end;
      end
      else
        Result.ElseStmt := ParseStmt();
    end;
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseForStmt: TASTStmt;
var
  SLine:    Int;
  SCol:     Int;
  VarName:  string;
  ForS:     TForStmt;
  ForInS:   TForInStmt;
begin
  SLine := FCurrent.Line;
  SCol  := FCurrent.Col;
  Expect(tkFor);
  if not Check(tkIdent) then
    raise EParseError.Create(Format('Expected loop variable at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  VarName := FCurrent.Value;
  Advance();

  if Check(tkIn) then
  begin
    { for X in Collection do Body }
    ForInS := TForInStmt.Create();
    Result := ForInS;
    try
      ForInS.Line    := SLine;
      ForInS.Col     := SCol;
      ForInS.VarName := VarName;
      Advance();  { consume 'in' }
      ForInS.CollExpr := ParseExpr();
      Expect(tkDo);
      ForInS.Body := ParseStmt();
    except
      ForInS.Free();
      Result := nil;
      raise;
    end;
  end
  else
  begin
    { for X := Start to/downto End do Body }
    ForS := TForStmt.Create();
    Result := ForS;
    try
      ForS.Line    := SLine;
      ForS.Col     := SCol;
      ForS.VarName := VarName;
      Expect(tkAssign);
      ForS.StartExpr := ParseExpr();
      if Check(tkTo) then
      begin
        ForS.IsDownTo := False;
        Advance();
      end
      else if Check(tkDownto) then
      begin
        ForS.IsDownTo := True;
        Advance();
      end
      else
        raise EParseError.Create(Format(
          'Expected ''to'' or ''downto'' at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      ForS.EndExpr := ParseExpr();
      Expect(tkDo);
      ForS.Body := ParseStmt();
    except
      ForS.Free();
      Result := nil;
      raise;
    end;
  end;
end;

procedure TParser.ParseBodyInto(ATarget: TCompoundStmt;
  AStop1, AStop2: TTokenKind);
var
  S: TASTStmt;
begin
  while not (Check(AStop1) or Check(AStop2) or Check(tkEnd) or Check(tkEOF)) do
  begin
    S := ParseStmt();
    if S <> nil then
      ATarget.Stmts.Add(S);
    if Check(tkSemicolon) then
      Advance()
    else
      Break;
  end;
end;

function TParser.ParseTryStmt: TASTStmt;
var
  TryBody:     TCompoundStmt;
  FinallyBody: TCompoundStmt;
  ExceptBody:  TCompoundStmt;
  TFS:         TTryFinallyStmt;
  TES:         TTryExceptStmt;
  Line, Col:   Int;
begin
  Line := FCurrent.Line;
  Col  := FCurrent.Col;
  Expect(tkTry);

  TryBody := TCompoundStmt.Create();
  TryBody.Line := Line;
  TryBody.Col  := Col;
  try
    ParseBodyInto(TryBody, tkFinally, tkExcept);

    if Check(tkFinally) then
    begin
      Advance();
      FinallyBody := TCompoundStmt.Create();
      try
        ParseBodyInto(FinallyBody, tkEnd, tkEnd);
        Expect(tkEnd);
        TFS             := TTryFinallyStmt.Create();
        TFS.Line        := Line;
        TFS.Col         := Col;
        TFS.TryBody     := TryBody;
        TFS.FinallyBody := FinallyBody;
        TryBody     := nil;
        FinallyBody := nil;
        Result := TFS;
      except
        FinallyBody.Free();
        raise;
      end;
    end
    else if Check(tkExcept) then
    begin
      Advance();
      TES      := TTryExceptStmt.Create();
      TES.Line := Line;
      TES.Col  := Col;
      TES.TryBody := TryBody;
      TryBody  := nil;
      try
        { Typed handler form: 'on [Var :] TypeName do Stmt' }
        if Check(tkIdent) and SameText(FCurrent.Value, 'on') then
        begin
          while Check(tkIdent) and SameText(FCurrent.Value, 'on') do
          begin
            TES.Handlers.Add(ParseExceptHandlerClause());
            if Check(tkSemicolon) then
              Advance();
          end;
          { Optional catch-all else clause }
          if Check(tkElse) then
          begin
            Advance();
            TES.ElseBody := TCompoundStmt.Create();
            ParseBodyInto(TES.ElseBody, tkEnd, tkEnd);
          end;
        end
        else
        begin
          { Plain catch-all body }
          ExceptBody := TCompoundStmt.Create();
          try
            ParseBodyInto(ExceptBody, tkEnd, tkEnd);
            TES.ExceptBody := ExceptBody;
            ExceptBody := nil;
          except
            ExceptBody.Free();
            raise;
          end;
        end;
        Expect(tkEnd);
        Result := TES;
        TES := nil;
      except
        TES.Free();
        raise;
      end;
    end
    else
    begin
      raise EParseError.Create(Format(
        'Expected ''finally'' or ''except'' after try body at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    end;
  except
    TryBody.Free();
    raise;
  end;
end;

{ Parse one 'on [VarName :] TypeName do Stmt' clause.
  The leading 'on' keyword (as identifier) must be the current token. }
function TParser.ParseExceptHandlerClause: TExceptHandlerClause;
var
  Name1: string;
  H:     TExceptHandlerClause;
  Stmt:  TASTStmt;
  Mark:  Int;
begin
  { consume 'on' }
  Expect(tkIdent);  { value is 'on' — caller already checked }
  H := TExceptHandlerClause.Create();
  try
    if not Check(tkIdent) then
      raise EParseError.Create(Format(
        'Expected identifier after ''on'' at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Name1 := FCurrent.Value;
    Advance();
    if Check(tkColon) then
    begin
      { 'on VarName : TypeName do' form }
      Advance();
      if not Check(tkIdent) then
        raise EParseError.Create(Format(
          'Expected type name after '':'' at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      H.VarName  := Name1;
      H.TypeName := FCurrent.Value;
      Advance();
    end
    else
    begin
      { 'on TypeName do' form — no variable binding }
      H.VarName  := '';
      H.TypeName := Name1;
    end;
    Expect(tkDo);
    H.Body := TCompoundStmt.Create();
    { the handler variable is a local of the handler body }
    Mark := FScopeNames.Count;
    if H.VarName <> '' then
      Self.DeclareName(H.VarName);
    { Handler body is a single statement (Delphi/FPC standard) }
    if Check(tkBegin) then
    begin
      Advance();
      ParseBodyInto(H.Body, tkEnd, tkEnd);
      Expect(tkEnd);
    end
    else
    begin
      { Single statement — nil means empty (bare semicolon); skip it }
      Stmt := ParseStmt();
      if Stmt <> nil then
        H.Body.Stmts.Add(Stmt);
    end;
    Self.PopScopeNames(Mark);
    Result := H;
  except
    H.Free();
    raise;
  end;
end;

function TParser.ParseRaiseStmt: TRaiseStmt;
begin
  Result := TRaiseStmt.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkRaise);
    { Bare raise has no expression; detect by checking statement terminators }
    if not (Check(tkSemicolon) or Check(tkEnd) or Check(tkEOF) or
            Check(tkFinally) or Check(tkExcept) or Check(tkElse)) then
      Result.Expr := ParseExpr();
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseInheritedStmt: TInheritedCallStmt;
begin
  Result := TInheritedCallStmt.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkInherited);
    if not Check(tkIdent) then
      raise EParseError.Create(Format(
        'Expected method name after ''inherited'' at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Result.Name := FCurrent.Value;
    Advance();
    { Mandatory parentheses: 'inherited Method' is a call and must carry ()
      even with no arguments (see language-rationale.adoc, "Mandatory
      parentheses on zero-argument calls"). }
    if not Check(tkLParen) then
      raise EParseError.Create(Format(
        'Bare reference to ''%s'' requires () for a call at line %d col %d in %s',
        [Result.Name, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Advance();
    if not Check(tkRParen) then
    begin
      Result.Args.Add(ParseExpr());
      while Check(tkComma) do
      begin
        Advance();
        Result.Args.Add(ParseExpr());
      end;
    end;
    Expect(tkRParen);
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseCompoundStmt: TCompoundStmt;
var
  Stmt: TASTStmt;
begin
  Result := TCompoundStmt.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkBegin);
    while not (Check(tkEnd) or Check(tkEOF)) do
    begin
      Stmt := ParseStmt();
      if Stmt <> nil then
        Result.Stmts.Add(Stmt);
      if Check(tkSemicolon) then
        Advance()
      else
        Break;
    end;
    Expect(tkEnd);
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseCaseLabel: TASTExpr;
{ A case label is a single constant value or a range `lo..hi`.  A range is
  represented with a TSetRangeExpr (reused from set literals); the semantic and
  codegen passes treat a TSetRangeExpr label as an inclusive range test. }
var
  Lo, Hi: TASTExpr;
  Range:  TSetRangeExpr;
begin
  Lo := ParseExpr();
  if Check(tkDotDot) then
  begin
    Advance();  { consume '..' }
    Hi := ParseExpr();
    Range := TSetRangeExpr.Create();
    Range.Line     := Lo.Line;
    Range.Col      := Lo.Col;
    Range.LowExpr  := Lo;
    Range.HighExpr := Hi;
    Result := Range;
  end
  else
    Result := Lo;
end;

function TParser.ParseCaseStmt: TCaseStmt;
var
  Branch:   TCaseBranch;
  Stmt:     TASTStmt;
  CmpElse:  TCompoundStmt;
begin
  Result := TCaseStmt.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Expect(tkCase);
    Result.Selector := ParseExpr();
    Expect(tkOf);
    { Parse branches: value [, value]* : stmt }
    while not (Check(tkEnd) or Check(tkElse) or Check(tkEOF)) do
    begin
      Branch := TCaseBranch.Create();
      Branch.Values.Add(ParseCaseLabel());
      while Check(tkComma) do
      begin
        Advance();
        Branch.Values.Add(ParseCaseLabel());
      end;
      Expect(tkColon);
      Stmt := ParseStmt();
      { consume optional trailing semicolon between branches }
      if Check(tkSemicolon) then Advance();
      if Stmt <> nil then
        Branch.Stmt := Stmt
      else
        Branch.Stmt := TCompoundStmt.Create();  { empty branch }
      Result.Branches.Add(Branch);
    end;
    if Check(tkElse) then
    begin
      Advance();  { consume 'else' }
      if Check(tkBegin) then
        Result.ElseStmt := ParseCompoundStmt()
      else
      begin
        { Collect all statements until 'end' — FPC allows multi-stmt else without begin..end }
        CmpElse := TCompoundStmt.Create();
        CmpElse.Stmts.Add(ParseStmt());
        if Check(tkSemicolon) then Advance();
        while not (Check(tkEnd) or Check(tkEOF)) do
        begin
          CmpElse.Stmts.Add(ParseStmt());
          if Check(tkSemicolon) then Advance();
        end;
        if (CmpElse.Stmts.Count = 1) and (CmpElse.Stmts.Items[0] = nil) then
        begin
          { An empty else ('else end', or only a comment): keep it as an
            empty compound, like an empty branch, so the AST still records
            that the case has an else arm. }
          CmpElse.Stmts.Clear();
          Result.ElseStmt := CmpElse;
        end
        else if CmpElse.Stmts.Count = 1 then
        begin
          { Unwrap single-item compound for simplicity }
          Result.ElseStmt := TASTStmt(CmpElse.Stmts.Extract(CmpElse.Stmts.Items[0]));
          CmpElse.Free();
        end
        else
          Result.ElseStmt := CmpElse;
      end;
      if Check(tkSemicolon) then Advance();
    end;
    Expect(tkEnd);
  except
    Result.Free();
    raise;
  end;
end;

procedure TParser.ParseArgList(ACall: TProcCall);
begin
  ACall.Args.Add(ParseCallArg(ACall.Name));
  while Check(tkComma) do
  begin
    Advance();
    ACall.Args.Add(ParseCallArg(ACall.Name));
  end;
end;

function TParser.ParseCallArg(const ACallee: string): TASTExpr;
var
  Fmt: TFuncCallExpr;
begin
  Result := ParseExpr();
  if not Check(tkColon) or
     not (SameText(ACallee, 'Write') or SameText(ACallee, 'WriteLn')) then
    Exit;
  Fmt := TFuncCallExpr.Create();
  Fmt.Line := Result.Line;
  Fmt.Col := Result.Col;
  Fmt.Name := '__WriteFmt';
  Fmt.Args.Add(Result);
  Result := Fmt;
  Advance();                        { ':' }
  Fmt.Args.Add(ParseExpr());        { width }
  if Check(tkColon) then
  begin
    Advance();
    Fmt.Args.Add(ParseExpr());      { decimals }
  end;
end;

procedure TParser.ParseMethodCallArgList(ACall: TMethodCallStmt);
begin
  ACall.Args.Add(ParseExpr());
  while Check(tkComma) do
  begin
    Advance();
    ACall.Args.Add(ParseExpr());
  end;
end;

{ ------------------------------------------------------------------ }
{ Unit parsing                                                        }
{ ------------------------------------------------------------------ }

function TParser.ParseForwardDecl(IsFunction: Boolean): TMethodDecl;
var
  Constraint: string;
begin
  Result := TMethodDecl.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    if IsFunction then
      Expect(tkFunction)
    else if Check(tkProcedure) then
      Advance()
    else if Check(tkConstructor) or Check(tkDestructor) then
    begin
      Result.IsConstructor := Check(tkConstructor);
      Advance();
    end
    else
      Expect(tkProcedure);
    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Result.Name := FCurrent.Value;
    Advance();
    { Optional generic type-parameter list: function Identity<T>(...).
      Mirrors the subset of ParseMethodDecl's logic that applies to
      forward declarations (no '.MethodName' continuation here — those
      live in the implementation section). }
    if Check(tkLessThan) and (PeekKind() = tkIdent) and
       (PeekKind2() in [tkGreaterThan, tkComma, tkColon]) then
    begin
      Result.TypeParams           := TStringList.Create();
      Result.TypeParamConstraints := TStringList.Create();
      Advance();  { consume '<' }
      if not Check(tkIdent) then
        raise EParseError.Create(Format('Expected type parameter name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Result.TypeParams.Add(FCurrent.Value);
      Advance();
      Constraint := '';
      if Check(tkColon) then
      begin
        Advance();
        if      Check(tkClass)  then begin Constraint := 'class';  Advance(); end
        else if Check(tkRecord) then begin Constraint := 'record'; Advance(); end
        else if Check(tkIdent)  then begin Constraint := FCurrent.Value; Advance(); end
        else
          raise EParseError.Create(Format(
            'Expected ''class'', ''record'', or a type name after '':'' at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      end;
      Result.TypeParamConstraints.Add(Constraint);
      while Check(tkComma) do
      begin
        Advance();
        if not Check(tkIdent) then
          raise EParseError.Create(Format('Expected type parameter name at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        Result.TypeParams.Add(FCurrent.Value);
        Advance();
        Constraint := '';
        if Check(tkColon) then
        begin
          Advance();
          if      Check(tkClass)  then begin Constraint := 'class';  Advance(); end
          else if Check(tkRecord) then begin Constraint := 'record'; Advance(); end
          else if Check(tkIdent)  then begin Constraint := FCurrent.Value; Advance(); end
          else
            raise EParseError.Create(Format(
              'Expected ''class'', ''record'', or a type name after '':'' at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        end;
        Result.TypeParamConstraints.Add(Constraint);
      end;
      Expect(tkGreaterThan);
    end;
    if Check(tkLParen) then
    begin
      Advance();
      if not Check(tkRParen) then
        ParseParamList(Result.Params);
      Expect(tkRParen);
    end;
    if IsFunction then
    begin
      Expect(tkColon);
      Result.ReturnTypeName := ParseTypeName();
    end;
    Expect(tkSemicolon);
    { Directive loop — forward declarations may carry overload, external,
      and the same identifier-form directives accepted by ParseMethodDecl. }
    while True do
    begin
      if Check(tkExternal) then
      begin
        Result.IsExternal := True;
        Advance();
        { optional library name — external 'c' name 'malloc' (records a
          unit-level link dependency). }
        if Check(tkStringLit) then
        begin
          Result.ExternalLib := FCurrent.Value;
          AddLinkLib(FCurrent.Value, FCurrent.Line, FCurrent.Col);
          Advance();
        end;
        if Check(tkIdent) and SameText(FCurrent.Value, 'name') then
        begin
          Advance();
          Result.ExternalName := FCurrent.Value;
          Expect(tkStringLit);
        end;
        NoteBoundName(Result);
        if Check(tkSemicolon) then Advance();
      end
      else if Check(tkIdent) and SameText(FCurrent.Value, 'overload') then
      begin
        Result.IsOverload := True;
        Advance();
        if Check(tkSemicolon) then Advance();
      end
      else if Self.IsRemovedCallingConvention() then
        Self.RejectCallingConvention()
      else if Check(tkIdent) and
              (SameText(FCurrent.Value, 'inline')      or
               SameText(FCurrent.Value, 'cdecl')       or
               SameText(FCurrent.Value, 'varargs')     or
               SameText(FCurrent.Value, 'forward')     or
               SameText(FCurrent.Value, 'deprecated')  or
               SameText(FCurrent.Value, 'platform')    or
               SameText(FCurrent.Value, 'experimental')) then
      begin
        if SameText(FCurrent.Value, 'inline') then
          Result.IsInline := True
        else if SameText(FCurrent.Value, 'varargs') then
          Result.IsVarArgs := True
        else if SameText(FCurrent.Value, 'cdecl') then
          Result.CallingConv := 'cdecl';
        Advance();
        if Check(tkSemicolon) then Advance();
      end
      else
        Break;
    end;
    { Body remains nil — forward or external declaration }
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ParseUnit: TUnit;
var
  InitStmt: TASTStmt;
begin
  Result := TUnit.Create();
  FLinkLibs := Result.LinkLibs;   { collect external 'lib' deps into the unit }
  FBoundNames := Result.BoundNames;
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;

    Expect(tkUnit);
    if not Check(tkIdent) then
      raise EParseError.Create(Format('Expected unit name at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Result.Name := FCurrent.Value;
    Advance();
    while Check(tkDot) do
    begin
      Advance();
      if not CheckUnitNamePart() then
        raise EParseError.Create(Format('Expected identifier after ''.'' in unit name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Result.Name := Result.Name + '.' + FCurrent.Value;
      Advance();
    end;
    { The unit's own name qualifies its own declarations (u1.F, A.B.C.Twice):
      the only way for a method to reach a unit routine that one of its
      class's members shadows (ADR-0117). }
    FUsedUnits.Add(Result.Name);
    Expect(tkSemicolon);

    { Interface section }
    Expect(tkIntf);
    if Check(tkUses) then
      ParseUsesList(Result.UsedUnits);
    while Check(tkType) or Check(tkVar) or Check(tkThreadVar) or Check(tkConst) or
          Check(tkProcedure) or Check(tkFunction) or
          Check(tkConstructor) or Check(tkDestructor) do
    begin
      if Check(tkType) then
        ParseTypeSection(Result.IntfBlock)
      else if Check(tkVar) or Check(tkThreadVar) then
        ParseVarBlock(Result.IntfBlock)
      else if Check(tkConst) then
        ParseConstBlock(Result.IntfBlock.ConstDecls, Result.IntfBlock.Decls)
      else if Check(tkFunction) then
        Result.IntfBlock.ProcDecls.Add(ParseForwardDecl(True))
      else
        Result.IntfBlock.ProcDecls.Add(ParseForwardDecl(False));
    end;

    { Implementation section }
    Expect(tkImplementation);
    if Check(tkUses) then
      ParseUsesList(Result.ImplUsedUnits);  { implementation-only deps — loaded but not re-exported }
    while Check(tkProcedure) or Check(tkFunction) or
          Check(tkConstructor) or Check(tkDestructor) or
          Check(tkVar) or Check(tkThreadVar) or Check(tkConst) or Check(tkType) or
          AtClassOperator() or AtClassKeywordMember() or
          (Check(tkIdent) and SameText(FCurrent.Value, 'static') and
           (PeekKind() in [tkFunction, tkProcedure])) do
    begin
      if AtClassKeywordMember() then
        RejectClassKeywordMember();
      if AtClassOperator() then
        { Out-of-line operator body in the implementation section. }
        ParseStandaloneDecl(Result.ImplBlock)
      else if Check(tkIdent) and SameText(FCurrent.Value, 'static') and
         (PeekKind() in [tkFunction, tkProcedure]) then
        { Out-of-line static-method body in the implementation section:
          `static function T.M ...`.  Mirror the program-level standalone path
          (ParseStandaloneDecl) — consume `static`, parse the routine, mark it
          IsStatic so it reconciles against the in-class static declaration. }
        ParseStandaloneDecl(Result.ImplBlock)
      else if Check(tkFunction) then
        Result.ImplBlock.ProcDecls.Add(ParseMethodDecl(True, True))
      else if Check(tkVar) or Check(tkThreadVar) then
        ParseVarBlock(Result.ImplBlock)
      else if Check(tkConst) then
        ParseConstBlock(Result.ImplBlock.ConstDecls, Result.ImplBlock.Decls)
      else if Check(tkType) then
        ParseTypeSection(Result.ImplBlock)
      else
        { ACanHaveNestedProcs=True: an impl routine whose body opens with a
          nested procedure/function (before any var/const/type) must parse as
          one routine WITH a body, not split into two bodyless decls.  The
          IsForward guard inside ParseMethodDecl stops a forward decl from
          swallowing the following sibling.  (Andrew's fix 82e770ac.) }
        Result.ImplBlock.ProcDecls.Add(ParseMethodDecl(False, True));
    end;

    { Optional initialization / finalization sections }
    if Check(tkInitialization) then
    begin
      Advance();
      Result.InitStmts := TObjectList.Create(True);
      while not (Check(tkEnd) or Check(tkFinalization) or Check(tkEOF)) do
      begin
        InitStmt := ParseStmt();
        if InitStmt <> nil then Result.InitStmts.Add(InitStmt);
        if Check(tkSemicolon) then Advance() else Break;
      end;
    end;
    if Check(tkFinalization) then
    begin
      Advance();
      Result.FinalStmts := TObjectList.Create(True);
      while not (Check(tkEnd) or Check(tkEOF)) do
      begin
        InitStmt := ParseStmt();
        if InitStmt <> nil then Result.FinalStmts.Add(InitStmt);
        if Check(tkSemicolon) then Advance() else Break;
      end;
    end;

    { Issue #172: reject the legacy Turbo Pascal unit-initialization form
      (`implementation ... begin ... end.`).  Blaise deliberately drops this
      redundant, asymmetric spelling in favour of an explicit
      'initialization' section (see docs/language-rationale.adoc).  Give a
      clear, actionable error instead of the raw 'Expected end but got begin'. }
    if Check(tkBegin) then
      raise EParseError.Create(Format(
        'A unit body cannot use a bare ''begin'' block; use an ' +
        '''initialization'' section instead ' +
        '(the legacy Turbo Pascal unit-initialization form is not supported) ' +
        'at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));

    Expect(tkEnd);
    Expect(tkDot);

    if not Check(tkEOF) then
      raise EParseError.Create(Format(
        'Unexpected tokens after unit end at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  except
    Result.Free();
    raise;
  end;
end;

{ ------------------------------------------------------------------ }
{ Expression parsing — standard precedence climbing                   }
{ ------------------------------------------------------------------ }

{ Parse one element of a bracket literal [ ... ].  An ordinary element is a
  plain expression; a `lo..hi` form (set range, issue #105) becomes a
  TSetRangeExpr that uSemantic expands into individual set members.  The
  range form is only meaningful for set literals — uSemantic rejects it in
  array-literal context. }
function TParser.ParseSetOrArrayElement: TASTExpr;
var
  LowE:  TASTExpr;
  Range: TSetRangeExpr;
begin
  LowE := Self.ParseExpr();
  if not Check(tkDotDot) then
    Exit(LowE);
  Range          := TSetRangeExpr.Create();
  Range.Line     := LowE.Line;
  Range.Col      := LowE.Col;
  Range.LowExpr  := LowE;
  Advance();  { consume '..' }
  Range.HighExpr := Self.ParseExpr();
  Result := Range;
end;

{ The type operand of 'is' / 'as': a type name, optionally qualified by a
  (possibly dotted) unit or an enclosing type -- O is nsu.EMine.  The dotted
  form is carried through whole; FindType resolves the qualifier. }
function TParser.ParseQualifiedIdent: string;
begin
  Result := FCurrent.Value;
  Expect(tkIdent);
  while Check(tkDot) and (PeekKind() = tkIdent) do
  begin
    Advance();  { consume '.' }
    Result := Result + '.' + FCurrent.Value;
    Advance();
  end;
end;

function TParser.ParseExpr: TASTExpr;
var
  Right:    TASTExpr;
  CmpOp:    TBinaryOp;
  Node:     TBinaryExpr;
  IsNode:   TIsExpr;
  AsNode:   TAsExpr;
  OpLine:   Int;
  OpCol:    Int;
  Depth:    Int;
begin
  Result := ParseAddSub();
  Depth := FResultDepth;

  { Comparison — non-associative, one level only }
  if Check(tkEquals) or Check(tkNotEquals) or
     Check(tkLessThan) or Check(tkGreaterThan) or
     Check(tkLessEqual) or Check(tkGreaterEqual) then
  begin
    if      Check(tkEquals)      then CmpOp := boEQ
    else if Check(tkNotEquals)   then CmpOp := boNE
    else if Check(tkLessThan)    then CmpOp := boLT
    else if Check(tkGreaterThan) then CmpOp := boGT
    else if Check(tkLessEqual)   then CmpOp := boLE
    else                              CmpOp := boGE;
    OpLine  := FCurrent.Line;
    OpCol   := FCurrent.Col;
    Advance();
    Right       := ParseAddSub();
    Depth := Self.ChainDepth(Depth);
    Node        := TBinaryExpr.Create();
    Node.Line   := OpLine;
    Node.Col    := OpCol;
    Node.Op     := CmpOp;
    Node.Left   := Result;
    Node.Right  := Right;
    Result      := Node;
  end
  else if Check(tkIn) then
  begin
    OpLine  := FCurrent.Line;
    OpCol   := FCurrent.Col;
    Advance();
    Right       := ParseAddSub();
    Depth := Self.ChainDepth(Depth);
    Node        := TBinaryExpr.Create();
    Node.Line   := OpLine;
    Node.Col    := OpCol;
    Node.Op     := boIn;
    Node.Left   := Result;
    Node.Right  := Right;
    Result      := Node;
  end
  else if Check(tkIs) then
  begin
    IsNode          := TIsExpr.Create();
    IsNode.Line     := FCurrent.Line;
    IsNode.Col      := FCurrent.Col;
    Advance();
    IsNode.Obj      := Result;
    IsNode.TypeName := Self.ParseQualifiedIdent();
    Result := IsNode;
    Depth := Depth + 1;
    Self.CheckExprDepth(Depth, IsNode.Line, IsNode.Col);
  end
  else if Check(tkAs) then
  begin
    AsNode          := TAsExpr.Create();
    AsNode.Line     := FCurrent.Line;
    AsNode.Col      := FCurrent.Col;
    Advance();
    AsNode.Obj      := Result;
    AsNode.TypeName := Self.ParseQualifiedIdent();
    Result := AsNode;
    Depth := Depth + 1;
    Self.CheckExprDepth(Depth, AsNode.Line, AsNode.Col);
  end;
  Self.EndChain(Depth);
end;

function TParser.ParseAddSub: TASTExpr;
var
  Right:  TASTExpr;
  Op:     TBinaryOp;
  Node:   TBinaryExpr;
  OpLine: Int;
  OpCol:  Int;
  Depth:  Int;
begin
  Result := ParseTerm();
  Depth := FResultDepth;
  while Check(tkPlus) or Check(tkMinus) or Check(tkOr) do
  begin
    if      Check(tkPlus)  then Op := boAdd
    else if Check(tkMinus) then Op := boSub
    else                        Op := boOr;
    OpLine := FCurrent.Line;
    OpCol  := FCurrent.Col;
    Advance();
    Right      := ParseTerm();
    Depth := Self.ChainDepth(Depth);
    Node       := TBinaryExpr.Create();
    Node.Line  := OpLine;
    Node.Col   := OpCol;
    Node.Op    := Op;
    Node.Left  := Result;
    Node.Right := Right;
    Result     := Node;
  end;
  Self.EndChain(Depth);
end;

function TParser.ParseTerm: TASTExpr;
var
  Right:  TASTExpr;
  Op:     TBinaryOp;
  Node:   TBinaryExpr;
  OpLine: Int;
  OpCol:  Int;
  Depth:  Int;
begin
  Result := ParseFactor();
  Depth := FResultDepth;
  while Check(tkStar) or Check(tkSlash) or Check(tkDiv) or Check(tkMod)
        or Check(tkAnd) or Check(tkXor) or Check(tkShl) or Check(tkShr)
        or Check(tkSar) do
  begin
    if      Check(tkStar)  then Op := boMul
    else if Check(tkSlash) then Op := boSlash
    else if Check(tkMod)   then Op := boMod
    else if Check(tkAnd)   then Op := boAnd
    else if Check(tkXor)   then Op := boXor
    else if Check(tkShl)   then Op := boShl
    else if Check(tkShr)   then Op := boShr
    else if Check(tkSar)   then Op := boSar
    else                        Op := boDiv;
    OpLine     := FCurrent.Line;
    OpCol      := FCurrent.Col;
    Advance();
    Right      := ParseFactor();
    Depth := Self.ChainDepth(Depth);
    Node       := TBinaryExpr.Create();
    Node.Line  := OpLine;
    Node.Col   := OpCol;
    Node.Op    := Op;
    Node.Left  := Result;
    Node.Right := Right;
    Result     := Node;
  end;
  Self.EndChain(Depth);
end;

function TParser.ParseAnonMethodLiteral: TAnonMethodExpr;
{ Anonymous procedure/function literal in expression position
  (docs/anonymous-methods-design.adoc):

    procedure [Weak a, b] (params) begin ... end
    function (params): T begin ... end

  The body is a full routine block — its own var/const/type sections and
  nested decls are allowed (ParseBlock).  There is no name and no trailing
  semicolon: the literal ends at the body's 'end', and the surrounding
  expression context continues from there. }
var
  IsFunc: Boolean;
  MD:     TMethodDecl;
  Mark:   Int;
  Nest, Deepest: Int;
begin
  Result := TAnonMethodExpr.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    IsFunc := Check(tkFunction);
    Advance();  { consume 'procedure' / 'function' }
    { Optional [Weak name, name, ...] capture-modifier list (used from the
      [Weak]-capture phase; parsed and stored now).  NOTE: keep this comment
      free of inner brace characters — a nested open-brace closes the comment
      early and the lexer then mis-parses the rest of the line. }
    if Check(tkLBracket) then
    begin
      Advance();
      if not (Check(tkIdent) and SameText(FCurrent.Value, 'Weak')) then
        raise EParseError.Create(Format(
          'Expected ''Weak'' in anonymous-method capture-modifier list ' +
          'at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Advance();
      Result.WeakCaptures := TStringList.Create();
      if not Check(tkIdent) then
        raise EParseError.Create(Format(
          'Expected captured name after ''Weak'' at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      Result.WeakCaptures.Add(FCurrent.Value);
      Advance();
      while Check(tkComma) do
      begin
        Advance();
        if not Check(tkIdent) then
          raise EParseError.Create(Format(
            'Expected captured name after '','' at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        Result.WeakCaptures.Add(FCurrent.Value);
        Advance();
      end;
      Expect(tkRBracket);
    end;
    MD := TMethodDecl.Create();
    MD.Line := Result.Line;
    MD.Col  := Result.Col;
    Result.Decl := MD;
    if Check(tkLParen) then
    begin
      Advance();
      if not Check(tkRParen) then
        ParseParamList(MD.Params);
      Expect(tkRParen);
    end;
    if IsFunc then
    begin
      Expect(tkColon);
      MD.ReturnTypeName := ParseTypeName();
    end;
    if not (Check(tkBegin) or Check(tkVar) or Check(tkConst) or Check(tkType)) then
      raise EParseError.Create(Format(
        'Expected anonymous-method body (''begin'' or a local declaration ' +
        'section) at line %d col %d in %s',
        [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
    Mark := FScopeNames.Count;
    Self.DeclareParams(MD.Params);
    { the body's statements are not part of the expression around it }
    Nest := FExprNest;
    Deepest := FDeepest;
    FExprNest := 0;
    FDeepest := 0;
    try
      MD.Body := ParseBlock();
    finally
      FExprNest := Nest;
      FDeepest := Deepest;
    end;
    Self.PopScopeNames(Mark);
  except
    Result.Free();
    raise;
  end;
end;

function TParser.ArrowLambdaAhead: Boolean;
var
  N, Depth: Int;
  K: TTokenKind;
begin
  Result := False;
  if Check(tkIdent) and (PeekKind() = tkArrow) then
    Exit(True);
  if not Check(tkLParen) then Exit;
  { Scan to the matching ')' (param lists may nest parens in default-value
    expressions) and test for a following '->'. }
  N := 1;
  Depth := 1;
  while Depth > 0 do
  begin
    K := PeekKindAt(N);
    if K = tkEOF then Exit;
    if K = tkLParen then Depth := Depth + 1
    else if K = tkRParen then Depth := Depth - 1;
    N := N + 1;
    { Defensive bound: a genuine lambda parameter list is short. }
    if N > 64 then Exit;
  end;
  Result := PeekKindAt(N) = tkArrow;
end;

function TParser.ParseArrowLambda: TAnonMethodExpr;
var
  Mark:     Int;
  MD:       TMethodDecl;
  Par:      TMethodParam;
  TypedAhead: Boolean;
  N: Int;
  K: TTokenKind;
begin
  Result := TAnonMethodExpr.Create();
  try
    Result.Line := FCurrent.Line;
    Result.Col  := FCurrent.Col;
    Result.IsArrow := True;
    MD := TMethodDecl.Create();
    MD.Line := Result.Line;
    MD.Col  := Result.Col;
    Result.Decl := MD;

    if Check(tkIdent) then
    begin
      { Single inferred parameter: x -> ... }
      Par := TMethodParam.Create();
      Par.ParamName := FCurrent.Value;
      Par.TypeName  := '';
      MD.Params.Add(Par);
      Advance();
    end
    else
    begin
      Expect(tkLParen);
      if not Check(tkRParen) then
      begin
        { Distinguish the untyped ident list '(a, b)' from a fully typed
          '(a: T; const b: U)': scan for a ':' before the closing ')'. }
        TypedAhead := False;
        N := 0;
        while True do
        begin
          K := PeekKindAt(N);
          if (K = tkRParen) or (K = tkEOF) then Break;
          if K = tkColon then begin TypedAhead := True; Break; end;
          N := N + 1;
          if N > 64 then Break;
        end;
        if TypedAhead then
          ParseParamList(MD.Params)
        else
        begin
          if not Check(tkIdent) then
            raise EParseError.Create(Format(
              'Expected lambda parameter name at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          Par := TMethodParam.Create();
          Par.ParamName := FCurrent.Value;
          Par.TypeName  := '';
          MD.Params.Add(Par);
          Advance();
          while Check(tkComma) do
          begin
            Advance();
            if not Check(tkIdent) then
              raise EParseError.Create(Format(
                'Expected lambda parameter name after '','' at line %d col %d in %s',
                [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
            Par := TMethodParam.Create();
            Par.ParamName := FCurrent.Value;
            Par.TypeName  := '';
            MD.Params.Add(Par);
            Advance();
          end;
        end;
      end;
      Expect(tkRParen);
    end;

    Expect(tkArrow);

    Mark := FScopeNames.Count;
    Self.DeclareParams(MD.Params);
    if Check(tkBegin) or Check(tkVar) or Check(tkConst) or Check(tkType) then
      MD.Body := ParseBlock()
    else
      { Single-expression body — desugared by uSemantic once the target
        type is known ('Result := expr' for function targets, a call
        statement for procedure targets). }
      Result.ArrowExpr := ParseExpr();
    Self.PopScopeNames(Mark);
  except
    Result.Free();
    raise;
  end;
end;

procedure TParser.CheckExprDepth(ADepth, ALine, ACol: Int);
begin
  if ADepth > MaxExprDepth then
    raise EParseError.Create(Format(
      'Expression too deep: more than %d nested levels at line %d col %d in %s',
      [MaxExprDepth, ALine, ACol, FLexer.Filename]));
end;

function TParser.ChainDepth(ALeft: Int): Int;
begin
  { an operator of a chain is no nesting: the chain is as deep as its
    deepest operand }
  Result := ALeft;
  if FResultDepth > Result then
    Result := FResultDepth;
end;

procedure TParser.ChainLink(var ADepth: Int; ALine, ACol: Int);
begin
  ADepth := ADepth + 1;
  Self.CheckExprDepth(ADepth + 1, ALine, ACol);
end;

procedure TParser.EndChain(ADepth: Int);
begin
  FResultDepth := ADepth;
  if ADepth > FDeepest then
    FDeepest := ADepth;
end;

{ A factor is one level deeper than the deepest expression inside it: its
  operands, arguments, subscripts and the links of its postfix chain. }
function TParser.ParseFactor: TASTExpr;
var
  SavedDeepest: Int;
  Depth: Int;
  Line, Col: Int;
begin
  Inc(FExprNest);
  SavedDeepest := FDeepest;
  FDeepest := 0;
  Line := FCurrent.Line;
  Col := FCurrent.Col;
  try
    Self.CheckExprDepth(FExprNest, Line, Col);
    Result := Self.ParseFactorBody();
    Depth := FDeepest + 1;
    Self.CheckExprDepth(Depth, Line, Col);
  finally
    Dec(FExprNest);
    FDeepest := SavedDeepest;
  end;
  FResultDepth := Depth;
  if Depth > FDeepest then
    FDeepest := Depth;
end;

function TParser.ParseFactorBody: TASTExpr;
var
  IntNode:    TIntLiteral;
  FloatNode:  TFloatLiteral;
  StrNode:    TStringLiteral;
  NilNode:    TNilLiteral;
  IdNode:     TIdentExpr;
  FldNode:    TFieldAccessExpr;
  MCallNode:  TMethodCallExpr;
  FCallNode:  TFuncCallExpr;
  SuppNode:   TSupportsExpr;
  DerefNode:  TDerefExpr;
  AddrNode:   TAddrOfExpr;
  NotNode:    TNotExpr;
  Inner:      TASTExpr;
  Name:       string;
  SecondName: string;
  SecondLine, SecondCol: Int;
  QualUnit:   string;
  Line, Col:  Int;
  NegNode:    TNegExpr;
  ArrNode:       TArrayLiteralExpr;
  ParseIntV:    Int64;
  ParseIntFlag: Boolean;
  InhNode:      TInheritedCallExpr;
begin
  Self.RejectForeignConstruct();  { specialize TList<T>.Create() }
  { Terse lambda (Phase 9a): 'x -> ...' or '(params) -> ...' — must be
    detected before the plain ident / parenthesised-expression arms. }
  if ArrowLambdaAhead() then
    Exit(ParseArrowLambda());
  case FCurrent.Kind of
    tkProcedure, tkFunction:
      begin
        { Anonymous procedure/function literal — in expression position a
          'procedure'/'function' keyword can only start a closure literal
          (a type declaration is never an expression). }
        Result := ParseAnonMethodLiteral();
      end;
    tkInherited:
      begin
        { `inherited Method(args)` in expression position — the parent
          method's result value is needed.  Mirrors ParseInheritedStmt. }
        InhNode      := TInheritedCallExpr.Create();
        InhNode.Line := FCurrent.Line;
        InhNode.Col  := FCurrent.Col;
        Advance();  { consume 'inherited' }
        if not Check(tkIdent) then
          raise EParseError.Create(Format(
            'Expected method name after ''inherited'' at line %d col %d in %s',
            [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        InhNode.Name := FCurrent.Value;
        Advance();
        { Mandatory parentheses: 'inherited Method' is a call and must carry
          () even with no arguments (see language-rationale.adoc, "Mandatory
          parentheses on zero-argument calls"). }
        if not Check(tkLParen) then
          raise EParseError.Create(Format(
            'Bare reference to ''%s'' requires () for a call at line %d col %d in %s',
            [InhNode.Name, FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        Advance();
        if not Check(tkRParen) then
        begin
          InhNode.Args.Add(Self.ParseExpr());
          while Check(tkComma) do
          begin
            Advance();
            InhNode.Args.Add(Self.ParseExpr());
          end;
        end;
        Expect(tkRParen);
        Result := InhNode;
      end;
    tkAt:
      begin
        AddrNode      := TAddrOfExpr.Create();
        AddrNode.Line := FCurrent.Line;
        AddrNode.Col  := FCurrent.Col;
        Advance();  { consume '@' }
        AddrNode.Expr := Self.ParseFactor();  { Self. forces recursive call }
        Result := AddrNode;
      end;
    tkNot:
      begin
        NotNode      := TNotExpr.Create();
        NotNode.Line := FCurrent.Line;
        NotNode.Col  := FCurrent.Col;
        Advance();  { consume 'not' }
        NotNode.Expr := Self.ParseFactor();  { Self. forces recursive call }
        Result := NotNode;
      end;
    tkMinus:
      begin
        { -9223372036854775808 is the literal Low(Int64): its magnitude is a
          UInt64, so negating it as an expression would be a UInt64 }
        if (PeekKind() = tkIntLit) and IsInt64MinMagnitude(FLookahead.Value) then
        begin
          IntNode       := TIntLiteral.Create();
          IntNode.Line  := FCurrent.Line;
          IntNode.Col   := FCurrent.Col;
          Advance();  { consume '-' }
          IntNode.Value := Self.NegatedIntLiteral(FCurrent.Value);
          Advance();
          Exit(IntNode);
        end;
        { Unary minus: its own node, never 0 - Factor -- IEEE negation flips
          the sign bit, and 0.0 - 0.0 is +0.0 }
        NegNode      := TNegExpr.Create();
        NegNode.Line := FCurrent.Line;
        NegNode.Col  := FCurrent.Col;
        Advance();  { consume '-' }
        NegNode.Expr := Self.ParseFactor();  { Self. forces recursive call, not result-var read }
        Result       := NegNode;
      end;
    tkNil:
      begin
        NilNode      := TNilLiteral.Create();
        NilNode.Line := FCurrent.Line;
        NilNode.Col  := FCurrent.Col;
        Advance();
        Result := NilNode;
      end;
    tkIntLit:
      begin
        IntNode       := TIntLiteral.Create();
        IntNode.Line  := FCurrent.Line;
        IntNode.Col   := FCurrent.Col;
        ParseIntOrUInt64Literal(FCurrent.Value, ParseIntV, ParseIntFlag);
        IntNode.Value    := ParseIntV;
        IntNode.IsUInt64 := ParseIntFlag;
        Advance();
        Result := IntNode;
      end;
    tkFloatLit:
      begin
        FloatNode       := TFloatLiteral.Create();
        FloatNode.Line  := FCurrent.Line;
        FloatNode.Col   := FCurrent.Col;
        FloatNode.Value := StripUnderscores(FCurrent.Value);
        Advance();
        Result := FloatNode;
      end;
    tkStringLit:
      begin
        StrNode       := TStringLiteral.Create();
        StrNode.Line  := FCurrent.Line;
        StrNode.Col   := FCurrent.Col;
        StrNode.Value := FCurrent.Value;
        Advance();
        Result := StrNode;
      end;
    tkIdent:
      begin
        Name := FCurrent.Value;
        Line := FCurrent.Line;
        Col  := FCurrent.Col;
        Advance();
        { Unit-qualified reference 'Unit.Symbol' (Unit may be dotted to any
          depth).  Collapse to the bare Symbol and reposition the origin to it,
          so everything below resolves Symbol through the uses chain as an
          unqualified reference — a free call when '(' follows, otherwise a
          plain identifier / indexed / chained / generic access.  No-op for a
          same-prefixed record/field chain.  QualUnit captures the matched
          unit so a plain identifier can be resolved against that unit's own
          exports (see IdNode.QualifierUnit below). }
        TryCollapseUnitQualifier(Name, Line, Col, QualUnit);
        { Generic constructor: TypeName<Args>.Method  or diamond TypeName<>.Method
          '<' opens generic type args only when GenericArgsAhead finds a
          complete argument list followed by '.' or '('; otherwise it is a
          comparison ("if A < B then", "WriteLn(A < B, C)").  '<>' (empty)
          is the diamond operator — type args inferred by the semantic pass
          from the LHS type. }
        if Check(tkNotEquals) and (PeekKind() = tkDot) then
        begin
          { Diamond: TFoo<> — the lexer folds '<>' into a single tkNotEquals token }
          Advance();  { consume '<>' }
          Name := Name + '<>';
          { Must be followed by '.' (type access) }
          if not Check(tkDot) then
            raise EParseError.Create(Format(
              'Expected ''.'' after ''<>'' at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        end
        else if GenericArgsAhead(0) then
        begin
          { Generic type args.  PeekKind2 = '<' means the first arg is itself
            generic (TList<TList<Integer>>) — recurse via ParseTypeName so
            nested generics parse.  Plain idents also go through ParseTypeName
            (which simply returns the ident when no '<' follows). }
          Advance();  { consume '<' }
          Name := Name + '<' + Self.ParseTypeName();
          while Check(tkComma) do
          begin
            Advance();
            Name := Name + ',' + Self.ParseTypeName();
          end;
          Expect(tkGreaterThan);
          Name := Name + '>';
          { Generic type args must be followed by '.' (type access) or '(' (generic func call) }
          if not (Check(tkDot) or Check(tkLParen)) then
            raise EParseError.Create(Format(
              'Expected ''.'' or ''('' after generic type arguments at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
        end;
        { Supports(Obj, IFoo) or Supports(Obj, IFoo, OutVar) — compiler intrinsic }
        if SameText(Name, 'Supports') and Check(tkLParen) then
        begin
          SuppNode          := TSupportsExpr.Create();
          SuppNode.Line     := Line;
          SuppNode.Col      := Col;
          Advance();  { consume '(' }
          SuppNode.Obj      := ParseExpr();
          Expect(tkComma);
          SuppNode.IntfTypeName := FCurrent.Value;
          Expect(tkIdent);
          if Check(tkComma) then
          begin
            Advance();  { consume ',' }
            SuppNode.OutVarName := FCurrent.Value;
            Expect(tkIdent);
          end;
          Expect(tkRParen);
          Result := SuppNode;
        end
        else if Check(tkDot) then
        begin
          Advance();
          if not Check(tkIdent) then
            raise EParseError.Create(Format('Expected field or method name at line %d col %d in %s',
              [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
          SecondName := FCurrent.Value;
          SecondLine := FCurrent.Line;
          SecondCol := FCurrent.Col;
          Advance();
          { Generic-method call: IDENT '.' IDENT '<' TypeArgs '>' '(' ... ')'.
            Fold the explicit type arguments into the method name
            (Pick<Integer>), mirroring the generic free-function call site; the
            semantic pass instantiates on the '<' in the name. }
          Self.FoldGenericArgs(SecondName);
          if Check(tkLParen) then
          begin
            { IDENT '.' IDENT '(' ... ')' — method call expression }
            MCallNode            := TMethodCallExpr.Create();
            MCallNode.Line       := Line;
            MCallNode.Col        := Col;
            MCallNode.ObjectName := Name;
            MCallNode.Name       := SecondName;
            MCallNode.MemberLine := SecondLine;
            MCallNode.MemberCol := SecondCol;
            MCallNode.QualifierUnit := QualUnit;
            Advance();
            if not Check(tkRParen) then
            begin
              MCallNode.Args.Add(ParseExpr());
              while Check(tkComma) do
              begin
                Advance();
                MCallNode.Args.Add(ParseExpr());
              end;
            end;
            Expect(tkRParen);
            Result := MCallNode;
          end
          else
          begin
            { IDENT '.' IDENT — field access or constructor call }
            FldNode            := TFieldAccessExpr.Create();
            FldNode.Line       := Line;
            FldNode.Col        := Col;
            FldNode.RecordName := Name;
            FldNode.FieldName  := SecondName;
            FldNode.MemberLine := SecondLine;
            FldNode.MemberCol := SecondCol;
            FldNode.QualifierUnit := QualUnit;
            Result := FldNode;
            { Indexed property read: Ident.Prop[idx] }
            if Check(tkLBracket) then
            begin
              Advance();
              FldNode.PropIndexExpr := ParseExpr();
              Result := Self.ParseIndexTail(FldNode);
            end;
            { Chained access: A.B.C.D ... — wrap each subsequent '.IDENT' }
            while Check(tkDot) and (PeekKind() = tkIdent) do
            begin
              Self.ChainLink(FDeepest, FCurrent.Line, FCurrent.Col);
              Advance();  { consume '.' }
              SecondName := FCurrent.Value;
              SecondLine := FCurrent.Line;
              SecondCol := FCurrent.Col;
              Advance();  { consume field/method name }
              if Check(tkLParen) then
              begin
                { Chained method call on expression }
                MCallNode             := TMethodCallExpr.Create();
                MCallNode.Line        := FCurrent.Line;
                MCallNode.Col         := FCurrent.Col;
                MCallNode.ObjectName  := '';
                MCallNode.Name        := SecondName;
                MCallNode.MemberLine := SecondLine;
                MCallNode.MemberCol := SecondCol;
                MCallNode.ObjExpr     := Result;
                Advance();  { consume '(' }
                if not Check(tkRParen) then
                begin
                  MCallNode.Args.Add(ParseExpr());
                  while Check(tkComma) do
                  begin
                    Advance();
                    MCallNode.Args.Add(ParseExpr());
                  end;
                end;
                Expect(tkRParen);
                Result := MCallNode;
              end
              else
              begin
                FldNode            := TFieldAccessExpr.Create();
                FldNode.Line       := FCurrent.Line;
                FldNode.Col        := FCurrent.Col;
                FldNode.Base       := Result;
                FldNode.FieldName  := SecondName;
                FldNode.MemberLine := SecondLine;
                FldNode.MemberCol := SecondCol;
                Result := FldNode;
                { Indexed property on chained access: A.B.Prop[idx] }
                if Check(tkLBracket) then
                begin
                  Advance();
                  FldNode.PropIndexExpr := ParseExpr();
                  Result := Self.ParseIndexTail(FldNode);
                end;
              end;
            end;
          end;
        end
        else if Check(tkLParen) then
        begin
          { Standalone function call expression: Ident '(' [args] ')' }
          FCallNode      := TFuncCallExpr.Create();
          FCallNode.Line := Line;
          FCallNode.Col  := Col;
          FCallNode.Name := Name;
          FCallNode.QualifierUnit := QualUnit;
          Advance();  { consume '(' }
          if not Check(tkRParen) then
          begin
            FCallNode.Args.Add(ParseExpr());
            while Check(tkComma) do
            begin
              Advance();
              FCallNode.Args.Add(ParseExpr());
            end;
          end;
          Expect(tkRParen);
          Result := FCallNode;
          { Postfix chained field/method access: FuncOrCast(...).Member ... }
          while Check(tkDot) and (PeekKind() = tkIdent) do
          begin
            Self.ChainLink(FDeepest, FCurrent.Line, FCurrent.Col);
            Advance();  { consume '.' }
            SecondName := FCurrent.Value;
            SecondLine := FCurrent.Line;
            SecondCol := FCurrent.Col;
            Advance();  { consume field/method name }
            FldNode            := TFieldAccessExpr.Create();
            FldNode.Line       := FCurrent.Line;
            FldNode.Col        := FCurrent.Col;
            FldNode.Base       := Result;
            FldNode.FieldName  := SecondName;
            FldNode.MemberLine := SecondLine;
            FldNode.MemberCol := SecondCol;
            Result := FldNode;
            if Check(tkLParen) then
            begin
              { Method call with args on the chained expression — represent
                by marking the access as a method call and parsing an arg list
                into a synthesised TMethodCallExpr with Obj=Base. }
              { We convert the TFieldAccessExpr into an arg-bearing method call. }
              Advance();  { consume '(' }
              if not Check(tkRParen) then
              begin
                FldNode.ResolvedType := nil; { placeholder to note args }
              end;
              { Lift the FldNode to a method call by storing args via a
                temporary TMethodCallExpr and using Base for the receiver. }
              MCallNode             := TMethodCallExpr.Create();
              MCallNode.Line        := FldNode.Line;
              MCallNode.Col         := FldNode.Col;
              MCallNode.ObjectName  := '';  { empty — receiver is Base expr }
              MCallNode.Name        := SecondName;
              MCallNode.MemberLine := SecondLine;
              MCallNode.MemberCol := SecondCol;
              MCallNode.ObjExpr     := FldNode.Base;
              FldNode.Base          := nil;  { transfer ownership }
              FldNode.Free();
              if not Check(tkRParen) then
              begin
                MCallNode.Args.Add(ParseExpr());
                while Check(tkComma) do
                begin
                  Advance();
                  MCallNode.Args.Add(ParseExpr());
                end;
              end;
              Expect(tkRParen);
              Result := MCallNode;
            end
            else if Check(tkLBracket) then
            begin
              { Indexed property on chained access from a typecast/call:
                FuncOrCast(...).A.B.Items[idx].  Same shape as the
                A.B.Items[idx] branch above — store the index on the
                outer FieldAccess so the analyser can resolve the property
                with its index in one place. }
              Advance();
              FldNode.PropIndexExpr := ParseExpr();
              Result := Self.ParseIndexTail(FldNode);
            end;
          end;
        end
        else
        begin
          IdNode      := TIdentExpr.Create();
          IdNode.Line := Line;
          IdNode.Col  := Col;
          IdNode.Name := Name;
          IdNode.QualifierUnit := QualUnit;
          Result := IdNode;
        end;
        { Postfix dereference: Expr^ and optional Expr^.Field chaining }
        if Check(tkCaret) then
        begin
          Advance();
          DerefNode      := TDerefExpr.Create();
          DerefNode.Line := Line;
          DerefNode.Col  := Col;
          DerefNode.Expr := Result;
          Result         := DerefNode;
          { P^.Field / P^.Method(...) / P^.Arr[I] chain on through the
            postfix loop below, which is the one place that tells a
            '.Name(' call from a '.Name' field }
        end;
      end;
    tkLBracket:
      begin
        ArrNode      := TArrayLiteralExpr.Create();
        ArrNode.Line := FCurrent.Line;
        ArrNode.Col  := FCurrent.Col;
        try
          Advance();  { consume '[' }
          if not Check(tkRBracket) then
          begin
            ArrNode.Elements.Add(Self.ParseSetOrArrayElement());
            while Check(tkComma) do
            begin
              Advance();  { consume ',' }
              ArrNode.Elements.Add(Self.ParseSetOrArrayElement());
            end;
          end;
          Expect(tkRBracket);
        except
          ArrNode.Free();
          raise;
        end;
        Result := ArrNode;
        Exit;  { array literals are not subscriptable — skip postfix check }
      end;
    tkLParen:
      begin
        Advance();
        Inner := ParseExpr();
        Expect(tkRParen);
        { Postfix dereference: (Expr)^ and optional (Expr)^.Field chaining }
        if Check(tkCaret) then
        begin
          Advance();
          DerefNode      := TDerefExpr.Create();
          DerefNode.Line := FCurrent.Line;
          DerefNode.Col  := FCurrent.Col;
          DerefNode.Expr := Inner;
          Result         := DerefNode;
        end
        else
          Result := Inner;
      end;
  else
    raise EParseError.Create(Format(
      'Expected expression at line %d col %d in %s',
      [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
  end;
  Result := Self.ParsePostfixChain(Result, FDeepest + 1);
end;

function TParser.ParsePostfixChain(ABase: TASTExpr;
  ABaseDepth: Int): TASTExpr;
{ The postfix suffixes that may follow a primary expression -- shared by
  ParseFactor and by statements that begin with a call whose result is
  used further (GetFn()(X);).  Takes ownership of ABase. }
var
  FldNode:     TFieldAccessExpr;
  MCallNode:   TMethodCallExpr;
  DerefNode:   TDerefExpr;
  SecondName:  string;
  SecondLine, SecondCol: Int;
  SubNode:     TStringSubscriptExpr;
  IndCallNode: TIndirectFuncCallExpr;
  Depth:       Int;
  Links:       Int;
  Saved:       Int;
  LinkLine, LinkCol: Int;
begin
  Result := ABase;
  Depth := ABaseDepth;
  { Postfix chaining loop: Expr.Field, Expr.Method(...), Expr[i], Expr^, Expr(...)
    Each link is a level deeper than the chain before it and than its own
    arguments; a comma index list adds a level per index. }
  while Check(tkDot) or Check(tkLBracket) or Check(tkCaret) or Check(tkLParen) do
  begin
    LinkLine := FCurrent.Line;
    LinkCol := FCurrent.Col;
    Saved := FDeepest;
    FDeepest := 0;
    Links := 1;
    if Check(tkLParen) then
    begin
      { Indirect call through a non-identifier expression: Expr(args).
        Build TIndirectFuncCallExpr with Result as the callee. }
      IndCallNode            := TIndirectFuncCallExpr.Create();
      IndCallNode.Line       := FCurrent.Line;
      IndCallNode.Col        := FCurrent.Col;
      IndCallNode.CalleeExpr := Result;
      Result                 := nil;
      try
        Advance();  { consume '(' }
        if not Check(tkRParen) then
        begin
          IndCallNode.Args.Add(ParseExpr());
          while Check(tkComma) do
          begin
            Advance();
            IndCallNode.Args.Add(ParseExpr());
          end;
        end;
        Expect(tkRParen);
      except
        IndCallNode.Free();
        raise;
      end;
      Result := IndCallNode;
    end
    else if Check(tkDot) then
    begin
      Advance();  { consume '.' }
      if not Check(tkIdent) then
        raise EParseError.Create(Format(
          'Expected field or method name at line %d col %d in %s',
          [FCurrent.Line, FCurrent.Col, FLexer.Filename]));
      SecondName := FCurrent.Value;
      SecondLine := FCurrent.Line;
      SecondCol := FCurrent.Col;
      Advance();  { consume ident }
      if Check(tkLParen) then
      begin
        MCallNode            := TMethodCallExpr.Create();
        MCallNode.Line       := FCurrent.Line;
        MCallNode.Col        := FCurrent.Col;
        MCallNode.ObjectName := '';
        MCallNode.Name       := SecondName;
        MCallNode.MemberLine := SecondLine;
        MCallNode.MemberCol := SecondCol;
        MCallNode.ObjExpr    := Result;
        Advance();  { consume '(' }
        if not Check(tkRParen) then
        begin
          MCallNode.Args.Add(ParseExpr());
          while Check(tkComma) do
          begin
            Advance();
            MCallNode.Args.Add(ParseExpr());
          end;
        end;
        Expect(tkRParen);
        Result := MCallNode;
      end
      else
      begin
        FldNode           := TFieldAccessExpr.Create();
        FldNode.Line      := FCurrent.Line;
        FldNode.Col       := FCurrent.Col;
        FldNode.Base      := Result;
        FldNode.FieldName := SecondName;
        FldNode.MemberLine := SecondLine;
        FldNode.MemberCol := SecondCol;
        Result := FldNode;
        if Check(tkLBracket) then
        begin
          Advance();
          FldNode.PropIndexExpr := ParseExpr();
          Result := Self.ParseIndexTail(FldNode);
        end;
      end;
    end
    else if Check(tkLBracket) then
    begin
      { Subscript read.  A comma-separated index list A[i, j] is desugared
        into chained single-index subscripts A[i][j] — each comma opens a
        further TStringSubscriptExpr whose base is the previous one. }
      Advance();  { consume '[' }
      try
        repeat
          SubNode := TStringSubscriptExpr.Create();
          SubNode.Line := FCurrent.Line;
          SubNode.Col  := FCurrent.Col;
          SubNode.StrExpr := Result;
          Result := SubNode;
          SubNode.IndexExpr := ParseExpr();
          if not Check(tkComma) then
            Break;
          Advance();  { consume ',' — next dimension }
          Inc(Links);
        until False;
        Expect(tkRBracket);
      except
        Result.Free();
        Result := nil;
        raise;
      end;
    end
    else
    begin
      Advance();  { consume '^' }
      DerefNode      := TDerefExpr.Create();
      DerefNode.Line := FCurrent.Line;
      DerefNode.Col  := FCurrent.Col;
      DerefNode.Expr := Result;
      Result         := DerefNode;
    end;
    if FDeepest > Depth then
      Depth := FDeepest;
    Depth := Depth + Links;
    Self.CheckExprDepth(Depth, LinkLine, LinkCol);
    { the chain is the factor that ParseFactor counts one level above its
      deepest part }
    FDeepest := Saved;
    if Depth - 1 > FDeepest then
      FDeepest := Depth - 1;
  end;
end;

end.
