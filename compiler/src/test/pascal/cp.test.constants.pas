{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.constants;

interface

uses
  Classes, SysUtils, blaise.testing,
  Async.Fibers, uLexer, uParser, uAST, uSemantic, cp.test.harness,
  uSymbolTable;

type
  TConstTests = class(TTestCase)
  private
    function ParseUnit(const ASrc: string): TUnit;
    function IRContains(const AIR, AFragment: string): Boolean;
  published
    { a set or array constant declared twice, as a scalar one
      (BUG-20261225-same-named-set-array-consts) }
    procedure TestSetAndArrayConst_DeclaredTwice_Rejected;
    { an element out of range reports its own line, not the constant's }
    procedure TestArrayConst_ElementError_ReportsItsLine;
    { a constant of a NAMED array type whose first element is not a single
      token, (-1, 2), is a value list: only a one-token first element was
      seen as one, so it was "Expected ')' but got ','" (GH #274) }
    procedure TestSemantic_NamedArrayConst_NegativeFirstElement;
    { a constant of a named MULTI-dimensional array type holds the product
      of its dimensions' extents, as the inline form does; it reported
      "has 4 element(s) but type 'TGrid' expects 2" }
    procedure TestSemantic_NamedMultiDimArrayConst_CountsEveryDimension;
    { a constant of a named type whose value opens with a parenthesised
      operand, ((1 + 2) * 3), is an expression, not a value list; a lone
      row, ((1, 2)), is a value list }
    procedure TestSemantic_NamedConst_ParenOperandVersusRow;
    { const A = UInt64(-1) is a UInt64, Int8(200) an Int8, ...: the
      literal-only cast fast path folded the value and dropped the type, so
      X := A with X: UInt64 was a type mismatch, and a cast of a named
      constant or an expression did not parse
      (BUG-20261113-uint64-cast-const-type) }
    procedure TestConstCast_TakesTheCastType;
    procedure TestConstCast_OfNamedConstAndExpression_Folds;
    { a classic name (Word) is a type only with ClassicPascalTypes, in a
      constant cast as anywhere else: the hint names the unit }
    procedure TestConstCast_ClassicNameWithoutUnit_Hints;
    { an expression over a UInt64 constant is a UInt64 and folds unsigned:
      UInt64(-1) div 2 was 0 (a signed -1 div 2) and UInt64(-1) xor 1 an
      Int64 (BUG-20261127-uint64-const-expr-signed) }
    procedure TestConstExpr_UInt64Operand_TypedAndFoldedUnsigned;
    { A UInt64 constant above High(Int64) passes to a UInt64 parameter,
      untyped (High(UInt64), a cast) or typed, and still cannot pass to an
      Int64 or narrower one (BUG-20261215-uint64-const-arg). }
    procedure TestConstArg_UInt64AboveInt64_MatchesUInt64Param;
    { an element of an array constant is checked as a constant of the element
      type is: a real in an integer array was an internal assembler error
      (BUG-20261224-array-constant-expressions) }
    procedure TestArrayConst_ElementOfWrongKind_Rejected;
    { a literal in an array constant is held to its element's type as a single
      constant is, in every form of array: 2 was a Boolean, 5 a string, 'N'
      the constant N, and a string in a PChar array failed at link time
      (BUG-20261224-array-constant-literals) }
    procedure TestArrayConst_LiteralOfWrongKind_Rejected;
    { BUG-20261224-const-fold-exponential: each operator folded its operands
      twice and more, so 40 of them never finished }
    procedure TestConst_LongOperatorChains_FoldOnce;
    procedure TestConst_LongRealSums_InLinearTime;
    { a name in an array constant is checked as the same name in a single
      constant is, and an error names the element's own line }
    procedure TestArrayConst_NamedElement_CheckedAsScalar;
    { a constant's value and operands are checked as a variable's are: a
      string or real constant read as 0 in an integer, True as 1, and a
      value outside a subrange was taken
      (BUG-20261224-constant-value-kinds) }
    procedure TestConst_ValueOfWrongKind_Rejected;
    { minus before a UInt64 constant of 2^63 or more, in a constant and in
      an expression, through a name, a cast, High and brackets
      (BUG-20261224-unsigned-constant-operators); the literal
      -9223372036854775808 stays }
    procedure TestNegation_OfHugeConstant_Rejected;
    { -8 sar 1 is negative, so it does not mix with a UInt64: folded as shr
      it was taken for a large positive constant (BUG-20261224-sar-constant) }
    procedure TestCompare_NegativeSarWithUInt64_Rejected;
    { such a constant does not mix with an Int64, named as little as written
      out (BUG-20261224-named-uint64-const-operand) }
    procedure TestCompare_HugeNamedConstantWithInt64_Rejected;
    { an ident-led bit-op constant follows operator precedence, as a
      literal-led one does: A or 2 and 0 is A or (2 and 0) }
    procedure TestConstExpr_IdentLedBitOps_FollowPrecedence;
    { a logical expression over Boolean constants is a Boolean, and not is
      the logical not }
    procedure TestConstExpr_BooleanOps_TypedBoolean;
    { a const array's data directive follows the element type's real width
      for EVERY spelling of it -- builtin aliases (Int16, UInt16, QWord,
      PtrUInt) and user aliases alike; arm64 matched only the classic names
      and stored the rest as 4-byte .word }
    procedure TestCodegen_ConstArray_AliasElementWidths;
    { a routine-local array const is a private data item }
    procedure TestCodegen_LocalArrayConst_PrivateDataLabel;
    { an array const local to a NESTED routine -- in a procedure or in a
      method -- is defined too, not only referenced }
    procedure TestCodegen_NestedRoutineArrayConst_Defined;
    { Exported interface constant is visible in importing program }
    procedure TestExportedConstVisibleInProgram;
    { Integer constant in program scope }
    { Negative integer constant }
    { String constant in program scope }
    { Integer constant in unit interface section is parsed }
    procedure TestIntConstInUnitInterface;
    { Integer constant in unit implementation section is parsed }
    procedure TestIntConstInUnitImpl;
    { Implementation-section constant is usable in a method body in that unit }
    procedure TestImplConstUsableInMethodBody;
    { Constant used in assignment }
    { Constant used as WriteLn argument }
    { Multiple constants in one const block }
    { Two const blocks in same scope }
    { Local constant inside a standalone procedure }
    { Local constant inside a standalone function }
    { Local constant inside a class method }
    { Constant in a class declaration section (class-level constant) }

    { Typed constants — const Name: Type = Value }
    procedure TestTypedConst_TypeAnnotationPreserved;
    procedure TestTypedConst_InUnit;
    { BUG-20261124-sizeof-type-in-const: SizeOf(<type>) folds to the type's
      byte size, a record declared in the same block included. }
    procedure TestConstFold_SizeOfType;
    { BUG-20261124-high-type-array-bound: High/Low of every integer kind,
      Boolean, an enum and a subrange fold to the type's limits (High(UInt64)
      typed UInt64), and serve as array bounds, a low bound included. }
    procedure TestConstFold_HighLowOfTypes;
    procedure TestArrayBound_HighLowOfType;
    procedure TestArrayConstBound_HighLowOfType;
    { a classic name is reported with its replacement (D11), a variable with
      the fix, rather than "not a compile-time integer" }
    procedure TestConstFold_HighOfClassicName_Hints;
    procedure TestConstFold_SizeOfVariable_Rejected;

    { Array-of-enum typed constants }
    procedure TestArrayConst_StringElements_Parses;
    procedure TestArrayConst_IntElements_Parses;
    procedure TestArrayConst_WrongElementCount_Error;
    { A named string constant as an element of a string array constant
      was stored as its NAME ('B1' for B1): the parser keeps elements as
      raw text, and only numeric, Boolean and enum element types resolved
      identifiers.  A string literal spelled like a constant stays itself,
      and an identifier that is not a string constant is an error. }
    procedure TestArrayConst_StringElements_NamedConstResolved;
    procedure TestArrayConst_StringElements_NonStringConst_Error;

    { Range-indexed array constants: array[Low..High] of T = (...) }
    procedure TestArrayConst_RangeIndexed_Parses;
    procedure TestArrayConst_RangeIndexed_WrongCount_Error;

    { Multi-dimensional range-indexed const arrays }
    procedure TestArrayConst_MultiDim_CommaForm_Parses;
    procedure TestArrayConst_MultiDim_NestedForm_Parses;
    procedure TestArrayConst_MultiDim_WrongCount_Error;

    { Named type alias array constants (issue #113) }
    procedure TestArrayConst_NamedAlias_Parses;
    procedure TestArrayConst_NamedAlias_WrongCount_Error;
    { A const of a NAMED static-array type left ArrayElemType empty, so the
      data emitters on both ISAs wrote every element as a 4-byte integer:
      string / enum / Double elements failed to assemble ("K" is not a valid
      integer value) and Byte / Int64 ones silently had the wrong width
      (found via GH #233). }
    procedure TestArrayConst_NamedAlias_ElementTypeDrivesData;

    { Class-level array constants }

    { Function-local typed array constants — must emit a data item in the
      data section, not just reference $Name from the function body. }

    { Integer-type typecast in const initialiser — TypeName(Lit) and
      TypeName(-Lit) — applies bit-width truncation with sign-extension
      for signed targets.  Both scalar and array-element positions. }

    { Bit-op chains in const initialisers — or/and/xor/shl/shr applied
      to integer literals, named constants, or a mix.  Folded to a
      single integer at semantic time. }

    { Compile-time integer constant expressions (issue #96) — arithmetic
      operators, precedence, parentheses, and forward const references }

    { Compile-time floating-point constant expressions (issue #108) }
    { GH #195 — bit operators inside a FLOAT constant expression.  They fold
      as Int64 (not Double), which the 1 shl 53 case depends on. }

    { A value that starts with an identifier is an expression folded by type:
      an alias keeps its referent's type, an enum member gives its enum,
      True gives Boolean, and string / float / integer expressions fold as
      such.  The parser sent every one to the string-concat path: B = A
      with an integer A was an empty STRING. }
    procedure TestSemantic_ConstIdentValue_TypedByReferent;
  end;

implementation

function TConstTests.ParseUnit(const ASrc: string): TUnit;
var
  L: TLexer;
  P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.ParseUnit();
  finally
    P.Free();
    L.Free();
  end;
end;

function TConstTests.IRContains(const AIR, AFragment: string): Boolean;
begin
  Result := Pos(AFragment, AIR) > 0;
end;

procedure TConstTests.TestExportedConstVisibleInProgram;
const
  UnitSrc =
    '''
        unit MyConsts;
        interface
        const
          dupAccept = 0;
          dupIgnore = 1;
          dupError  = 2;
        implementation
        end.
        ''';
  ProgSrc =
    '''
        program TestP;
        uses MyConsts;
        var x: Int;
        begin
          x := dupIgnore
        end.
        ''';
var
  U:    TUnit;
  Prog: TProgram;
  SA:   TSemanticAnalyser;
  L:    TLexer;
  P:    TParser;
begin
  L := TLexer.Create(UnitSrc);
  P := TParser.Create(L);
  U := P.ParseUnit();
  P.Free(); L.Free();

  L := TLexer.Create(ProgSrc);
  P := TParser.Create(L);
  Prog := P.Parse();
  P.Free(); L.Free();

  SA := TSemanticAnalyser.Create();
  try
    SA.AnalyseUnitForExport(U);
    { If dupIgnore is not in global scope, Analyse will raise ESemanticError }
    SA.Analyse(Prog);
    AssertNotNull('Program should analyse without error', Prog.SymbolTable);
  finally
    SA.Free();
    Prog.Free();
    U.Free();
  end;
end;

procedure TConstTests.TestIntConstInUnitInterface;
var
  U: TUnit;
begin
  U := ParseUnit(
    '''
        unit MyConsts;
        interface
        const
          dupAccept = 0;
          dupIgnore = 1;
          dupError  = 2;
        implementation
        end.
        '''
  );
  try
    AssertEquals('Interface const block should have 3 entries',
      3, U.IntfBlock.ConstDecls.Count);
    AssertEquals('First const name', 'dupAccept',
      TConstDecl(U.IntfBlock.ConstDecls.Items[0]).Name);
    AssertEquals('First const value', 0,
      TConstDecl(U.IntfBlock.ConstDecls.Items[0]).IntVal);
    AssertEquals('Second const name', 'dupIgnore',
      TConstDecl(U.IntfBlock.ConstDecls.Items[1]).Name);
    AssertEquals('Third const name', 'dupError',
      TConstDecl(U.IntfBlock.ConstDecls.Items[2]).Name);
    AssertEquals('Third const value', 2,
      TConstDecl(U.IntfBlock.ConstDecls.Items[2]).IntVal);
  finally
    U.Free();
  end;
end;

procedure TConstTests.TestIntConstInUnitImpl;
var
  U: TUnit;
begin
  U := ParseUnit(
    '''
        unit MyConsts;
        interface
        implementation
        const
          InternalVal = 42;
        end.
        '''
  );
  try
    AssertEquals('Impl const block should have 1 entry',
      1, U.ImplBlock.ConstDecls.Count);
    AssertEquals('Impl const name', 'InternalVal',
      TConstDecl(U.ImplBlock.ConstDecls.Items[0]).Name);
    AssertEquals('Impl const value', 42,
      TConstDecl(U.ImplBlock.ConstDecls.Items[0]).IntVal);
  finally
    U.Free();
  end;
end;

procedure TConstTests.TestImplConstUsableInMethodBody;
const
  UnitSrc =
    '''
        unit Checker;
        interface
        function GetLimit: Int;
        implementation
        const
          Limit = 99;
        function GetLimit: Int;
        begin
          Result := Limit
        end;
        end.
        ''';
var
  U:  TUnit;
  SA: TSemanticAnalyser;
begin
  U  := ParseUnit(UnitSrc);
  SA := TSemanticAnalyser.Create();
  try
    { AnalyseUnitForExport raises ESemanticError if Limit is not resolved }
    SA.AnalyseUnitForExport(U);
    AssertNotNull('Unit should analyse without error', U);
  finally
    SA.Free();
    U.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Typed constants                                                      }
{ ------------------------------------------------------------------ }

procedure TConstTests.TestTypedConst_TypeAnnotationPreserved;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  SA: TSemanticAnalyser;
  Sym: TSymbol;
begin
  L  := TLexer.Create('program Test; const Pi: Float64 = 3.14; begin end.');
  P  := TParser.Create(L);
  Pr := P.Parse();
  SA := TSemanticAnalyser.Create();
  try
    SA.Analyse(Pr);
    Sym := Pr.SymbolTable.Lookup('Pi');
    AssertNotNil('Pi symbol exists', Sym);
    AssertEquals('Pi is Float64', 'Float64', Sym.TypeDesc.Name);
  finally
    SA.Free(); Pr.Free(); P.Free(); L.Free();
  end;
end;

procedure TConstTests.TestTypedConst_InUnit;
var
  U: TUnit;
begin
  U := ParseUnit(
    '''
    unit MyMath;
    interface
    const Pi: Float64 = 3.14159265358979;
    implementation
    end.
    ''');
  AssertNotNull('unit parsed', U);
  AssertEquals('one const decl', 1, U.IntfBlock.ConstDecls.Count);
  U.Free();
end;

{ ------------------------------------------------------------------ }
{ Array-of-enum typed constants                                        }
{ ------------------------------------------------------------------ }

procedure TConstTests.TestArrayConst_StringElements_Parses;
var U: TUnit;
begin
  U := ParseUnit(
    '''
    unit W;
    interface
    type TWeather = (wtSunny, wtCloudy, wtRainy);
    const WeatherNames: array[TWeather] of string = ('Sunny', 'Cloudy', 'Rainy');
    implementation
    end.
    ''');
  AssertNotNull('unit parsed', U);
  AssertEquals('one const decl', 1, U.IntfBlock.ConstDecls.Count);
  U.Free();
end;

function ArrayConstElements(AProg: TProgram; const AName: string): string;
var
  I, J: Int;
  CD: TConstDecl;
begin
  for I := 0 to AProg.Block.ConstDecls.Count - 1 do
  begin
    CD := TConstDecl(AProg.Block.ConstDecls.Items[I]);
    if SameText(CD.Name, AName) then
    begin
      Result := '';
      for J := 0 to CD.ArrayElements.Count - 1 do
        Result := Result + '[' + CD.ArrayElements[J] + ']';
      Exit;
    end;
  end;
  raise Exception.Create('no constant ' + AName);
end;

procedure TConstTests.TestArrayConst_StringElements_NamedConstResolved;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  SA: TSemanticAnalyser;
begin
  L  := TLexer.Create(
    '''
    program P;
    const
      B1 = 'ef';
      A1 = 'ab' + 'cd';
      Arr: array[0..3] of string = (B1, 'B1', A1, 'x');
    begin end.
    ''');
  P  := TParser.Create(L);
  Pr := P.Parse();
  SA := TSemanticAnalyser.Create();
  try
    SA.Analyse(Pr);
    AssertEquals('elements', '[ef][B1][abcd][x]', ArrayConstElements(Pr, 'Arr'));
  finally
    SA.Free(); Pr.Free(); P.Free(); L.Free();
  end;
end;

procedure TConstTests.TestArrayConst_StringElements_NonStringConst_Error;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  SA: TSemanticAnalyser;
  GotError: Boolean;
begin
  GotError := False;
  L  := TLexer.Create(
    '''
    program P;
    const
      N = 7;
      Arr: array[0..1] of string = (N, 'x');
    begin end.
    ''');
  P  := TParser.Create(L);
  Pr := P.Parse();
  SA := TSemanticAnalyser.Create();
  try
    try
      SA.Analyse(Pr);
    except
      on E: ESemanticError do GotError := True;
    end;
  finally
    SA.Free(); Pr.Free(); P.Free(); L.Free();
  end;
  AssertTrue('an integer constant in a string array is an error', GotError);
end;

procedure TConstTests.TestArrayConst_IntElements_Parses;
var U: TUnit;
begin
  U := ParseUnit(
    '''
    unit W;
    interface
    type TDir = (dNorth, dSouth, dEast, dWest);
    const DirCost: array[TDir] of Int32 = (1, 1, 2, 2);
    implementation
    end.
    ''');
  AssertNotNull('unit parsed', U);
  AssertEquals('one const decl', 1, U.IntfBlock.ConstDecls.Count);
  U.Free();
end;

procedure TConstTests.TestArrayConst_WrongElementCount_Error;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  SA: TSemanticAnalyser;
  GotError: Boolean;
begin
  GotError := False;
  L  := TLexer.Create(
    '''
    program P;
    type TWeather = (wtSunny, wtCloudy, wtRainy);
    const WeatherNames: array[TWeather] of string = ('Sunny', 'Cloudy');
    begin end.
    ''');
  P  := TParser.Create(L);
  Pr := P.Parse();
  SA := TSemanticAnalyser.Create();
  try
    try
      SA.Analyse(Pr);
    except
      on E: ESemanticError do GotError := True;
    end;
  finally
    SA.Free(); Pr.Free(); P.Free(); L.Free();
  end;
  AssertTrue('wrong count raises error', GotError);
end;

procedure TConstTests.TestArrayConst_RangeIndexed_Parses;
var U: TUnit;
begin
  U := ParseUnit(
    '''
    unit W;
    interface
    const Days: array[0..6] of string = ('Sun', 'Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat');
    implementation
    end.
    ''');
  AssertNotNull('unit parsed', U);
  AssertEquals('one const decl', 1, U.IntfBlock.ConstDecls.Count);
  U.Free();
end;

procedure TConstTests.TestArrayConst_RangeIndexed_WrongCount_Error;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  SA: TSemanticAnalyser;
  GotError: Boolean;
begin
  GotError := False;
  L  := TLexer.Create(
    '''
    program P;
    const Vals: array[0..3] of Int32 = (10, 20);
    begin end.
    ''');
  P  := TParser.Create(L);
  Pr := P.Parse();
  SA := TSemanticAnalyser.Create();
  try
    try
      SA.Analyse(Pr);
    except
      on E: ESemanticError do GotError := True;
    end;
  finally
    SA.Free(); Pr.Free(); P.Free(); L.Free();
  end;
  AssertTrue('wrong count raises error', GotError);
end;

procedure TConstTests.TestArrayConst_MultiDim_CommaForm_Parses;
var U: TUnit;
begin
  U := ParseUnit(
    '''
    unit W;
    interface
    const M: array[0..1, 0..2] of Int32 = ((1, 2, 3), (4, 5, 6));
    implementation
    end.
    ''');
  AssertNotNull('unit parsed', U);
  AssertEquals('one const decl', 1, U.IntfBlock.ConstDecls.Count);
  AssertEquals('six flat elements', 6,
    TConstDecl(U.IntfBlock.ConstDecls.Items[0]).ArrayElements.Count);
  AssertEquals('two dimensions', 2,
    TConstDecl(U.IntfBlock.ConstDecls.Items[0]).ArrayDimLows.Count);
  U.Free();
end;

procedure TConstTests.TestArrayConst_MultiDim_NestedForm_Parses;
var U: TUnit;
begin
  U := ParseUnit(
    '''
    unit W;
    interface
    const M: array[0..1] of array[0..1] of Int32 = ((10, 20), (30, 40));
    implementation
    end.
    ''');
  AssertNotNull('unit parsed', U);
  AssertEquals('four flat elements', 4,
    TConstDecl(U.IntfBlock.ConstDecls.Items[0]).ArrayElements.Count);
  AssertEquals('two dimensions', 2,
    TConstDecl(U.IntfBlock.ConstDecls.Items[0]).ArrayDimLows.Count);
  U.Free();
end;

procedure TConstTests.TestArrayConst_MultiDim_WrongCount_Error;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  SA: TSemanticAnalyser;
  GotError: Boolean;
begin
  GotError := False;
  L  := TLexer.Create(
    '''
    program P;
    const M: array[0..1, 0..1] of Int32 = ((1, 2, 3), (4, 5, 6));
    begin end.
    ''');
  P  := TParser.Create(L);
  Pr := P.Parse();
  SA := TSemanticAnalyser.Create();
  try
    try
      SA.Analyse(Pr);
    except
      on E: ESemanticError do GotError := True;
    end;
  finally
    SA.Free(); Pr.Free(); P.Free(); L.Free();
  end;
  AssertTrue('wrong element count raises error', GotError);
end;

procedure TConstTests.TestArrayConst_NamedAlias_Parses;
var U: TUnit;
begin
  U := ParseUnit(
    '''
    unit W;
    interface
    type TArr = array[0..2] of Int;
    const A: TArr = (10, 20, 30);
    implementation
    end.
    ''');
  AssertNotNull('unit parsed', U);
  AssertEquals('one const decl', 1, U.IntfBlock.ConstDecls.Count);
  U.Free();
end;

procedure TConstTests.TestArrayConst_NamedAlias_WrongCount_Error;
var
  L:  TLexer;
  P:  TParser;
  Pr: TProgram;
  SA: TSemanticAnalyser;
  GotError: Boolean;
begin
  GotError := False;
  L  := TLexer.Create(
    '''
    program P;
    type TArr = array[0..3] of Int;
    const Vals: TArr = (10, 20);
    begin end.
    ''');
  P  := TParser.Create(L);
  Pr := P.Parse();
  SA := TSemanticAnalyser.Create();
  try
    try
      SA.Analyse(Pr);
    except
      on E: ESemanticError do
        GotError := True;
    end;
  finally
    SA.Free(); Pr.Free(); P.Free(); L.Free();
  end;
  AssertTrue('wrong element count raises error', GotError);
end;

procedure TConstTests.TestCodegen_LocalArrayConst_PrivateDataLabel;
const
  Src = '''
    program P;
    function DayName(D: Int): string;
    const Days: array[1..2] of string = ('Sat', 'Sun');
    begin
      Result := Days[D]
    end;
    procedure Tbl;
    const Vals: array[0..2] of Int32 = (100, 200, 300);
    begin
      WriteLn(Vals[1])
    end;
    begin
      WriteLn(DayName(1));
      Tbl()
    end.
    ''';
var
  I: Int;
  T, AsmText: string;
begin
  { Each routine-local array const gets its own mangled __bac_<n>_<Name>
    data label -- two routines may declare the same name -- and the label
    is NOT exported: only one compile unit ever references it.  A run
    cannot tell an exported label from a private one. }
  for I := 0 to 1 do
  begin
    if I = 0 then T := TargetX86_64 else T := TargetArm64;
    AsmText := GenAsm(Src, T);
    AssertTrue(T + ': Days data item', Pos('_Days:', AsmText) >= 0);
    AssertTrue(T + ': Vals data item', Pos('_Vals:', AsmText) >= 0);
    AssertTrue(T + ': mangled local label', Pos('__bac_', AsmText) >= 0);
    AssertTrue(T + ': local array const not exported',
      Pos('.globl __bac_', AsmText) < 0);
  end;
end;

procedure TConstTests.TestCodegen_NestedRoutineArrayConst_Defined;
const
  Src = '''
    program P;
    type
      TC = class
        procedure M;
      end;
    procedure Outer;
      procedure Inner;
      const Names: array[0..1] of string = ('a', 'b');
        procedure Deeper;
        const Codes: array[0..1] of Int32 = (7, 9);
        begin
          WriteLn(Codes[1])
        end;
      begin
        WriteLn(Names[1]);
        Deeper()
      end;
    begin
      Inner()
    end;
    procedure TC.M;
      procedure Helper;
      const Words: array[0..1] of string = ('x', 'y');
      begin
        WriteLn(Words[0])
      end;
    begin
      Helper()
    end;
    begin
      Outer();
      TC.Create().M()
    end.
    ''';
var
  I: Int;
  T, AsmText: string;
begin
  { The labels were referenced and never defined, so the link failed with
    an undefined __bac_<n>_<Name>. }
  for I := 0 to 1 do
  begin
    if I = 0 then T := TargetX86_64 else T := TargetArm64;
    AsmText := GenAsm(Src, T);
    AssertTrue(T + ': Names defined', Pos('_Names:', AsmText) >= 0);
    AssertTrue(T + ': Codes defined', Pos('_Codes:', AsmText) >= 0);
    AssertTrue(T + ': Words defined', Pos('_Words:', AsmText) >= 0);
  end;
end;

procedure TConstTests.TestArrayConst_NamedAlias_ElementTypeDrivesData;
const
  StrSrc =
    '''
    program P;
    type TG = array[0..1] of string;
    const cG: TG = ('K', 'M');
    var I: Int;
    begin
      I := 1;
      WriteLn(cG[I])
    end.
    ''';
  ByteSrc =
    '''
    program P;
    type TB = array[0..1] of Byte;
    const cB: TB = (7, 250);
    var I: Int;
    begin
      I := 1;
      WriteLn(cB[I])
    end.
    ''';
  EnumSrc =
    '''
    program P;
    type
      TColor = (cRed, cGreen, cBlue);
      TC = array[0..1] of TColor;
    const cC: TC = (cBlue, cGreen);
    var I: Int;
    begin
      I := 1;
      WriteLn(Ord(cC[I]))
    end.
    ''';
begin
  AssertEquals('string elements are string-literal pointers', '',
    AsmMissing(StrSrc, #9'.quad __s', #9'.quad __bce_'));
  AssertEquals('Byte elements are one byte wide', '',
    AsmMissing(ByteSrc, #9'.byte 250', #9'.byte 250'));
  AssertEquals('enum elements fold to their ordinals', '',
    AsmMissing(EnumSrc, ' 2' + #10, ' 2' + #10));
  AssertTrue('x86-64: no bare enum member in the data',
    Pos(' cBlue', GenAsm(EnumSrc, TargetX86_64)) < 0);
  AssertTrue('arm64: no bare enum member in the data',
    Pos(' cBlue', GenAsm(EnumSrc, TargetArm64)) < 0);
end;

procedure TConstTests.TestSemantic_ConstIdentValue_TypedByReferent;
const
  Src = '''
    program P;
    type
      TE = (eA, eB, eC);
    const
      A = 5;
      B = A;
      C = A + 1;
      F = 2.5;
      G = F;
      S = 'x';
      T = S + 'y';
      KB = True;
      KE = eB;
      KT: TE = eC;
      KO = Ord(eC);
    var I: Int32; D: Float64; Str: string; Bo: Boolean; E: TE;
    begin
      I := B;
      I := C;
      D := G;
      Str := T;
      Bo := KB;
      E := KE;
      E := KT;
      I := KO;
    end.
    ''';
var
  L: TLexer;
  P: TParser;
  Prog: TProgram;
  SA: TSemanticAnalyser;

  function Rhs(AIdx: Int): TIdentExpr;
  begin
    Result := TIdentExpr(TAssignment(Prog.Block.Stmts.Items[AIdx]).Expr);
  end;

begin
  L := TLexer.Create(Src);
  P := TParser.Create(L);
  try
    Prog := P.Parse();
  finally
    P.Free();
    L.Free();
  end;
  SA := TSemanticAnalyser.Create();
  try
    SA.Analyse(Prog);
    AssertEquals('B type', 'Int32', Rhs(0).ResolvedType.Name);
    AssertEquals('B value', 5, Int32(Rhs(0).ConstValue));
    AssertEquals('C value', 6, Int32(Rhs(1).ConstValue));
    AssertEquals('G type', 'Float64', Rhs(2).ResolvedType.Name);
    AssertEquals('T text', 'xy', Rhs(3).ConstString);
    AssertEquals('KB type', 'Boolean', Rhs(4).ResolvedType.Name);
    AssertEquals('KE type', 'TE', Rhs(5).ResolvedType.Name);
    AssertEquals('KE value', 1, Int32(Rhs(5).ConstValue));
    AssertEquals('KT type', 'TE', Rhs(6).ResolvedType.Name);
    AssertEquals('KT value', 2, Int32(Rhs(6).ConstValue));
    AssertEquals('KO value', 2, Int32(Rhs(7).ConstValue));
  finally
    SA.Free();
    Prog.Free();
  end;
end;

procedure TConstTests.TestCodegen_ConstArray_AliasElementWidths;
const
  Src = '''
    program P;
    type
      TMyHalf = Int16;
    const
      A: array[0..1] of Int16 = (11, 12);
      B: array[0..1] of UInt16 = (21, 22);
      C: array[0..1] of UInt64 = (31, 32);
      D: array[0..1] of UInt = (41, 42);
      E: array[0..1] of TMyHalf = (51, 52);
    var I: Int;
    begin
      I := 1;
      WriteLn(A[I], B[I], C[I], D[I], E[I])
    end.
    ''';
begin
  AssertEquals('Int16', '', AsmMissing(Src, #9'.word 11', #9'.hword 11'));
  AssertEquals('UInt16', '', AsmMissing(Src, #9'.word 21', #9'.hword 21'));
  AssertEquals('UInt64', '', AsmMissing(Src, #9'.quad 31', #9'.quad 31'));
  AssertEquals('UInt64', '', AsmMissing(Src, #9'.quad 41', #9'.quad 41'));
  AssertEquals('user alias of Int16', '',
    AsmMissing(Src, #9'.word 51', #9'.hword 51'));
end;

function ConstIntVal(AProg: TProgram; const AName: string): Int64;
var
  I: Int;
begin
  for I := 0 to AProg.Block.ConstDecls.Count - 1 do
    if SameText(TConstDecl(AProg.Block.ConstDecls.Items[I]).Name, AName) then
      Exit(TConstDecl(AProg.Block.ConstDecls.Items[I]).IntVal);
  raise Exception.Create('no constant ' + AName);
end;

function TypeSize(AProg: TProgram; const AName: string): Int;
var
  I: Int;
  TD: TTypeDecl;
begin
  for I := 0 to AProg.Block.TypeDecls.Count - 1 do
  begin
    TD := TTypeDecl(AProg.Block.TypeDecls.Items[I]);
    if SameText(TD.Name, AName) and (TD.ResolvedDesc <> nil) then
      Exit(TTypeDesc(TD.ResolvedDesc).ByteSize());
  end;
  raise Exception.Create('no resolved type ' + AName);
end;

procedure TConstTests.TestConstFold_SizeOfType;
const
  Src = '''
    program P;
    type
      TR = record
        A: array[0..2] of Int32;
        B: Byte;
      end;
    const
      KR = SizeOf(TR);
      K64 = SizeOf(Int64);
      KB = SizeOf(Byte);
    type
      TK = array[0..K64 - 1] of Byte;
    begin
    end.
    ''';
var
  Prog: TProgram;
begin
  Prog := Analyse(Src);
  try
    AssertEquals('SizeOf(record)', 16, ConstIntVal(Prog, 'KR'));
    AssertEquals('SizeOf(Int64)', 8, ConstIntVal(Prog, 'K64'));
    AssertEquals('SizeOf(Byte)', 1, ConstIntVal(Prog, 'KB'));
    AssertEquals('array sized on a SizeOf const', 8, TypeSize(Prog, 'TK'));
  finally
    Prog.Free();
  end;
end;

procedure TConstTests.TestConstFold_HighLowOfTypes;
const
  Src = '''
    program P;
    type
      TE = (eA = -2, eB, eC = 5);
      TSub = 3..9;
    const
      HI8 = High(Int8);    LI8 = Low(Int8);
      HU8 = High(Byte);    LU8 = Low(Byte);
      HI16 = High(Int16);  LI16 = Low(Int16);
      HU16 = High(UInt16); LU16 = Low(UInt16);
      HI32 = High(Int32);  LI32 = Low(Int32);
      HU32 = High(UInt32); LU32 = Low(UInt32);
      HI64 = High(Int64);  LI64 = Low(Int64);
      HU64 = High(UInt64); LU64 = Low(UInt64);
      HB = High(Boolean);  LB = Low(Boolean);
      HE = High(TE);       LEn = Low(TE);
      HS = High(TSub);     LS = Low(TSub);
    begin
      if HU64 > 0 then WriteLn(HU64);
    end.
    ''';
var
  Prog: TProgram;
begin
  Prog := Analyse(Src);
  try
    AssertEquals('High(Int8)', 127, ConstIntVal(Prog, 'HI8'));
    AssertEquals('Low(Int8)', -128, ConstIntVal(Prog, 'LI8'));
    AssertEquals('High(Byte)', 255, ConstIntVal(Prog, 'HU8'));
    AssertEquals('Low(Byte)', 0, ConstIntVal(Prog, 'LU8'));
    AssertEquals('High(Int16)', 32767, ConstIntVal(Prog, 'HI16'));
    AssertEquals('Low(Int16)', -32768, ConstIntVal(Prog, 'LI16'));
    AssertEquals('High(UInt16)', 65535, ConstIntVal(Prog, 'HU16'));
    AssertEquals('Low(UInt16)', 0, ConstIntVal(Prog, 'LU16'));
    AssertEquals('High(Int32)', 2147483647, ConstIntVal(Prog, 'HI32'));
    AssertEquals('Low(Int32)', -2147483648, ConstIntVal(Prog, 'LI32'));
    AssertEquals('High(UInt32)', 4294967295, ConstIntVal(Prog, 'HU32'));
    AssertEquals('Low(UInt32)', 0, ConstIntVal(Prog, 'LU32'));
    AssertEquals('High(Int64)', 9223372036854775807, ConstIntVal(Prog, 'HI64'));
    AssertTrue('Low(Int64)', ConstIntVal(Prog, 'LI64') = -9223372036854775807 - 1);
    { the all-ones bit pattern, typed UInt64 (the comparison with 0 above
      would be False for an Int64 -1) }
    AssertEquals('High(UInt64) bit pattern', -1, ConstIntVal(Prog, 'HU64'));
    AssertEquals('Low(UInt64)', 0, ConstIntVal(Prog, 'LU64'));
    AssertEquals('High(Boolean)', 1, ConstIntVal(Prog, 'HB'));
    AssertEquals('Low(Boolean)', 0, ConstIntVal(Prog, 'LB'));
    AssertEquals('High(enum) = its max ordinal', 5, ConstIntVal(Prog, 'HE'));
    AssertEquals('Low(enum) = its min ordinal', -2, ConstIntVal(Prog, 'LEn'));
    AssertEquals('High(subrange)', 9, ConstIntVal(Prog, 'HS'));
    AssertEquals('Low(subrange)', 3, ConstIntVal(Prog, 'LS'));
  finally
    Prog.Free();
  end;
end;

procedure TConstTests.TestArrayBound_HighLowOfType;
const
  Src = '''
    program P;
    type
      TE = (eA = -2, eB, eC = 5);
      TA = array[0..High(Byte)] of Byte;
      TB = array[Low(Int8)..High(Int8)] of Byte;
      TC = array[Low(TE)..High(TE)] of Byte;
      TR = record
        F: array[1..High(Int8)] of Byte;
      end;
    begin
    end.
    ''';
var
  Prog: TProgram;
begin
  Prog := Analyse(Src);
  try
    AssertEquals('array[0..High(Byte)]', 256, TypeSize(Prog, 'TA'));
    AssertEquals('array[Low(Int8)..High(Int8)]', 256, TypeSize(Prog, 'TB'));
    AssertEquals('array[Low(TE)..High(TE)]', 8, TypeSize(Prog, 'TC'));
    AssertEquals('record field array[1..High(Int8)]', 127, TypeSize(Prog, 'TR'));
  finally
    Prog.Free();
  end;
end;

procedure TConstTests.TestArrayConstBound_HighLowOfType;
const
  Src = '''
    program P;
    type
      TE = (eA, eB, eC);
    const
      A: array[Low(TE)..High(TE)] of Int32 = (10, 20, 30);
      M: array[Low(Int8)..Low(Int8) + 1, TE] of Int32 = ((1, 2, 3), (4, 5, 6));
    begin
    end.
    ''';
begin
  { parsed as ranges, not as dimensions named Low; three and two elements }
  AssertEquals('Low(TE)..High(TE) and Low(Int8).. dimensions', '',
    SemanticError(Src));
end;

procedure TConstTests.TestConstFold_HighOfClassicName_Hints;
var
  Err: string;
begin
  Err := SemanticError('program P; const H = High(Word); begin end.');
  AssertTrue('names the type: ' + Err, Pos('Unknown type ''Word''', Err) >= 0);
  AssertTrue('suggests UInt16: ' + Err, Pos('use UInt16', Err) >= 0);
end;

procedure TConstTests.TestConstFold_SizeOfVariable_Rejected;
var
  Err: string;
begin
  Err := SemanticError('''
    program P;
    procedure Q;
    var
      V: Int64;
    begin
      V := 0;
      begin end;
    end;
    var
      G: Int64;
    procedure R;
    const
      K = SizeOf(G);
    begin
    end;
    begin
    end.
    ''');
  AssertTrue('asks for a type: ' + Err, Pos('takes a type, but ''G'' is a variable', Err) >= 0);
end;

function ConstSymType(AProg: TProgram; const AName: string): string;
var
  I: Int;
  CD: TConstDecl;
begin
  Result := '';
  for I := 0 to AProg.Block.ConstDecls.Count - 1 do
  begin
    CD := TConstDecl(AProg.Block.ConstDecls.Items[I]);
    if SameText(CD.Name, AName) then
      Exit(CD.TypeName);
  end;
end;

procedure TConstTests.TestConstCast_TakesTheCastType;
var
  Prog: TProgram;
begin
  Prog := Analyse('''
    program P;
    const
      A = UInt64(-1);
      B = UInt32(-10);
      C = Int8(200);
      D = Byte(300);
      E = Int16(-1);
    var
      X: UInt64; Y: UInt32; Z: Int8; W: Byte; V: Int16;
    begin
      X := A; Y := B; Z := C; W := D; V := E
    end.
    ''');
  try
    AssertEquals('UInt64(-1)', 'UInt64', ConstSymType(Prog, 'A'));
    AssertEquals('UInt32(-10)', 'UInt32', ConstSymType(Prog, 'B'));
    AssertEquals('Int8(200)', 'Int8', ConstSymType(Prog, 'C'));
    AssertEquals('Byte(300)', 'Byte', ConstSymType(Prog, 'D'));
    AssertEquals('Int16(-1)', 'Int16', ConstSymType(Prog, 'E'));
  finally
    Prog.Free();
  end;
end;

procedure TConstTests.TestConstCast_OfNamedConstAndExpression_Folds;
begin
  AssertEquals('accepted', '', SemanticError('''
    program P;
    const
      M = -1;
      A = UInt64(M);
      B = UInt64(-1 + 0);
      C = UInt32(M) shr 4;
    var
      X: UInt64;
    begin
      X := A; X := B; X := C
    end.
    '''));
end;

procedure TConstTests.TestConstCast_ClassicNameWithoutUnit_Hints;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    const A = Word(70000);
    begin
      WriteLn(A)
    end.
    ''');
  AssertTrue('unknown type with the ClassicPascalTypes hint, got: ' + Msg,
    (Pos('Unknown type ''Word''', Msg) >= 0) and
    (Pos('ClassicPascalTypes', Msg) >= 0));
end;

procedure TConstTests.TestConstExpr_UInt64Operand_TypedAndFoldedUnsigned;
var
  Prog: TProgram;
  I: Int;
  CD: TConstDecl;
  Want: string;
begin
  Prog := Analyse('''
    program P;
    const
      M = High(UInt64);
      A = UInt64(-1) div 2;
      B = UInt64(-1) mod 10;
      C = UInt64(-1) xor 1;
      D = M div 3;
      E = M shr 60;
    var X: UInt64;
    begin
      X := A; X := B; X := C; X := D; X := E
    end.
    ''');
  try
    for I := 0 to Prog.Block.ConstDecls.Count - 1 do
    begin
      CD := TConstDecl(Prog.Block.ConstDecls.Items[I]);
      AssertEquals(CD.Name + ' typed', 'UInt64', CD.TypeName);
      if CD.Name = 'A' then Want := '9223372036854775807'
      else if CD.Name = 'B' then Want := '5'
      else if CD.Name = 'C' then Want := '-2'
      else if CD.Name = 'D' then Want := '6148914691236517205'
      else if CD.Name = 'E' then Want := '15'
      else Want := '-1';
      AssertEquals(CD.Name + ' value bits', Want, IntToStr(CD.IntVal));
    end;
  finally
    Prog.Free();
  end;
end;

procedure TConstTests.TestConstArg_UInt64AboveInt64_MatchesUInt64Param;
var
  Prog: TProgram;
begin
  Prog := Analyse('''
    program P;
    const
      IDLE = High(UInt64);
      TOP = UInt64($8000000000000000);
      TYPED: UInt64 = High(UInt64);
    procedure Take(AValue: UInt64);
    begin
    end;
    begin
      Take(IDLE); Take(TOP); Take(TYPED)
    end.
    ''');
  Prog.Free();
  AssertTrue('still no match for an Int64 parameter', Pos('argument 1',
    SemanticError('''
    program P;
    const IDLE = High(UInt64);
    procedure Take(AValue: Int64);
    begin
    end;
    begin
      Take(IDLE)
    end.
    ''')) >= 0);
end;

procedure TConstTests.TestConstExpr_IdentLedBitOps_FollowPrecedence;
var
  Prog: TProgram;
begin
  Prog := Analyse('''
    program P;
    const
      A = 1;
      B = A or 2 and 0;
      C = 1 or 2 and 0;
    begin
    end.
    ''');
  try
    AssertEquals('ident-led', 1, TConstDecl(Prog.Block.ConstDecls.Items[1]).IntVal);
    AssertEquals('literal-led', 1, TConstDecl(Prog.Block.ConstDecls.Items[2]).IntVal);
  finally
    Prog.Free();
  end;
end;

procedure TConstTests.TestConstExpr_BooleanOps_TypedBoolean;
var
  Prog: TProgram;
begin
  Prog := Analyse('''
    program P;
    const
      T = True;
      F = False;
      X = T or F;
      Y = T and not F;
      Z = not T;
    var B: Boolean;
    begin
      B := X; B := Y; B := Z
    end.
    ''');
  try
    AssertEquals('X', 1, TConstDecl(Prog.Block.ConstDecls.Items[2]).IntVal);
    AssertEquals('Y', 1, TConstDecl(Prog.Block.ConstDecls.Items[3]).IntVal);
    AssertEquals('Z', 0, TConstDecl(Prog.Block.ConstDecls.Items[4]).IntVal);
  finally
    Prog.Free();
  end;
end;

procedure TConstTests.TestSemantic_NamedArrayConst_NegativeFirstElement;
begin
  AssertEquals('named type, negative first element', '', SemanticError('''
    program P;
    type
      TArr = array[0..1] of Int;
    const
      CNeg: TArr = (-1, 2);
      CBits: TArr = (1 shl 3, 2);
    var
      V: TArr = (-7, 8);
    begin
      WriteLn(CNeg[0] + CBits[0] + V[0])
    end.
    '''));
end;

procedure TConstTests.TestSemantic_NamedMultiDimArrayConst_CountsEveryDimension;
begin
  AssertEquals('array[0..1, 0..2]', '', SemanticError('''
    program P;
    type
      TGrid = array[0..1, 0..2] of Int;
      TNest = array[1..2] of array[0..1] of Byte;
    const
      G: TGrid = ((1, -2, 3), (-4, 5, 6));
      N: TNest = ((7, 8), (9, 10));
    begin
      WriteLn(G[1, 0] + N[2, 1])
    end.
    '''));
  AssertTrue('a short list is still rejected',
    Pos('has 4 element(s) but type ''TGrid'' expects 6', SemanticError('''
    program P;
    type
      TGrid = array[0..1, 0..2] of Int;
    const
      G: TGrid = ((1, 2), (3, 4));
    begin
      WriteLn(G[0, 0])
    end.
    ''')) >= 0);
end;

procedure TConstTests.TestSemantic_NamedConst_ParenOperandVersusRow;
begin
  AssertEquals('paren operand and one-row value', '', SemanticError('''
    program P;
    type
      TInt = Int;
      TRow = array[0..0, 0..1] of Int;
    const
      A: TInt = ((1 + 2) * 3);
      R: TRow = ((4, -5));
    begin
      WriteLn(A + R[0, 1])
    end.
    '''));
end;

procedure TConstTests.TestCompare_HugeNamedConstantWithInt64_Rejected;
var
  Err: string;
begin
  Err := SemanticError('''
    program P;
    const
      Big = 18446744073709551615;
    var
      I: Int64;
    begin
      I := -1;
      WriteLn(I = Big)
    end.
    ''');
  AssertTrue('Int64 beside UInt64 refused: ' + Err,
    Pos('Type mismatch in comparison', Err) >= 0);
  { its quotient is not that of -1 }
  Err := SemanticError('''
    program P;
    const
      Big = 18446744073709551615;
    var
      A: array[0..1] of Int;
    begin
      WriteLn(A[Big div 2])
    end.
    ''');
  AssertTrue('index out of bounds: ' + Err, Pos('is out of bounds', Err) >= 0);
end;

procedure TConstTests.TestCompare_NegativeSarWithUInt64_Rejected;
var
  Err: string;
begin
  Err := SemanticError('''
    program P;
    var
      U: UInt64;
    begin
      U := 5;
      WriteLn(U > (-8 sar 1))
    end.
    ''');
  AssertTrue('UInt64 beside -4 refused: ' + Err,
    Pos('Type mismatch in comparison', Err) >= 0);
end;

procedure TConstTests.TestNegation_OfHugeConstant_Rejected;
const
  Decls = 'program P; const Z = 9223372036854775808; ' +
    'T: UInt64 = 18446744073709551615; ';
  Operands: array[0..5] of string = ('Z', 'T', 'High(UInt64)',
    '(High(UInt64))', 'UInt64(9223372036854775809)',
    '(18446744073709551615 - 1)');
var
  I: Int;
  Err: string;
begin
  for I := 0 to High(Operands) do
  begin
    Err := SemanticError(Decls + 'A = -' + Operands[I] + '; begin end.');
    AssertTrue('constant -' + Operands[I] + ': ' + Err,
      Pos('Negated constant is below Low(Int64)', Err) >= 0);
    Err := SemanticError(Decls + 'begin WriteLn(-' + Operands[I] + ') end.');
    AssertTrue('expression -' + Operands[I] + ': ' + Err,
      Pos('Negated constant is below Low(Int64)', Err) >= 0);
  end;
  Err := SemanticError('program P; begin WriteLn(-9223372036854775809) end.');
  AssertTrue('a literal: ' + Err,
    Pos('Negated constant is below Low(Int64)', Err) >= 0);
  AssertEquals('the lowest literal', '', SemanticError(
    'program P; const A = -9223372036854775808; ' +
    'begin WriteLn(A, -9223372036854775808) end.'));
end;

procedure TConstTests.TestConst_ValueOfWrongKind_Rejected;
const
  Decls = 'program P; type TEn = (eA, eB); TSub = 1..10; ' +
    'TSmall = set of TEn; TLarge = set of Byte; ' +
    'const S = ''abc''; D = 2.5; Arr: array[0..1] of Int = (1, 2); ' +
    'Sm: TSmall = [eA]; La: TLarge = [1]; ';
  Kind = 'initialiser is incompatible with type';
  Value = 'has no integer value';
  Operand = 'must be numeric, got';
  Range = 'is out of range for';
  Cases: array[0..27, 0..1] of string = (
    ('X: Int = ''a'';', Kind), ('X: Int = S;', Kind),
    ('X: Int = 2.5;', Kind), ('X: Int = True;', Kind),
    ('X: Float64 = ''a'';', Kind), ('X: Float64 = True;', Kind),
    ('X: string = 5;', Kind), ('X: string = True;', Kind),
    ('X: Boolean = 1;', Kind), ('X: Boolean = eB;', Kind),
    ('X: PChar = ''abc'';', Kind), ('X: Int = Sm;', Kind),
    ('X = S * 2;', Value), ('X = -S;', Value), ('X = S or 2;', Value),
    ('X = D or 1;', Value), ('X = 1 shl D;', Value), ('X = Byte(D);', Value),
    ('X = Arr;', Value), ('X = Byte(La);', Value),
    ('X = 5 and True;', Operand), ('X = 4 + True;', Operand),
    ('X = -True;', Operand), ('X = 1.5 + True;', Operand),
    ('X = Sm or 1;', 'is not supported'),
    ('X: TSub = 11;', Range), ('X: TSub = 5 + 6;', Range),
    ('X: TEn = 7;', Range));
var
  I: Int;
  Err: string;
begin
  for I := 0 to High(Cases) do
  begin
    Err := SemanticError(Decls + Cases[I, 0] + ' begin end.');
    AssertTrue(Cases[I, 0] + ' ' + Err, Pos(Cases[I, 1], Err) >= 0);
  end;
  for I := 0 to 1 do
  begin
    Err := SemanticError(Decls + 'type TA = array[0..' + Copy('SD', I, 1) +
      '] of Int; begin end.');
    AssertTrue('bound: ' + Err, Pos(Value, Err) >= 0);
  end;
  Err := SemanticError('program P; var B: Boolean = 4; begin end.');
  AssertTrue('variable: ' + Err, Pos(Kind, Err) >= 0);
end;

procedure TConstTests.TestArrayConst_ElementOfWrongKind_Rejected;
const
  Decls = 'program P; type TSub = 1..10; const N = 5; S = ''x''; T = True; ';
  Kind = 'initialiser is incompatible with type';
  Range = 'Constant 15 is out of range for ''TSub''';
  Cases: array[0..7, 0..2] of string = (
    ('Int', '2.5', Kind), ('Int', 'True', Kind), ('Int', 'not T', Kind),
    ('string', '-N', Kind), ('Int', '-S', 'has no integer value'),
    ('Int', '-T', 'must be numeric'), ('TSub', '15', Range),
    ('TSub', 'N * 3', Range));
var
  I: Int;
  Err: string;
begin
  for I := 0 to High(Cases) do
  begin
    Err := SemanticError(Decls + 'A: array[0..0] of ' + Cases[I, 0] + ' = (' +
      Cases[I, 1] + '); begin end.');
    AssertTrue(Cases[I, 1] + ' in ' + Cases[I, 0] + ': ' + Err,
      Pos(Cases[I, 2], Err) >= 0);
  end;
end;

procedure TConstTests.TestArrayConst_LiteralOfWrongKind_Rejected;
const
  Head = 'program P; type TE = (eA, eB); TProc = procedure(); const N = 5; ' +
    'S = ''x''; procedure Go(); begin end; ';
  Num = 'Numeric initialiser is incompatible';
  Str = 'String initialiser is incompatible';
  Cases: array[0..14, 0..2] of string = (
    ('Boolean', '2', Num), ('Boolean', '-1', Num), ('Boolean', '$1', Num),
    ('string', '5', Num), ('string', '1.5', 'Real initialiser'),
    ('PChar', '''x''', Str), ('PChar', 'S', Str),
    ('Int', '''N''', Str), ('Int', '''5''', Str), ('Byte', '''a''', Str),
    ('Boolean', '''True''', Str), ('Float64', '''1.5''', Str),
    ('TE', '''eB''', Str), ('Pointer', '1.5', 'Real initialiser'),
    ('TProc', 'Go', 'is not a constant of type'));
  Forms: array[0..4] of string = (
    'const A: array[0..0] of %s = (%s); begin end.',
    'var A: array[0..0] of %s = (%s); begin end.',
    'const A: array[0..0, 0..0] of %s = ((%s)); begin end.',
    'type T = class const A: array[0..0] of %s = (%s); end; begin end.',
    'procedure Q(); const A: array[0..0] of %s = (%s); begin end; begin end.');
var
  I, J: Int;
  Err: string;
begin
  for I := 0 to High(Cases) do
    for J := 0 to High(Forms) do
    begin
      Err := SemanticError(Head + Format(Forms[J], [Cases[I, 0], Cases[I, 1]]));
      AssertTrue(Format(Forms[J], [Cases[I, 0], Cases[I, 1]]) + ': ' + Err,
        Pos(Cases[I, 2], Err) >= 0);
    end;
end;

procedure TConstTests.TestConst_LongOperatorChains_FoldOnce;
const
  Forms: array[0..2] of string = (
    'const X = %s; begin end.',
    'const X: Int = %s; begin end.',
    'const X: array[0..1] of Int = (%s, 1); begin end.');
  Ops: array[0..4] of string = ('or', 'and', 'xor', '+', 'shl');
var
  I, J: Int;
  Chain: string;

  procedure Accept(const AValue: string);
  var
    K: Int;
  begin
    for K := 0 to High(Forms) do
      AssertEquals('', SemanticError('program P; const N = 1; ' +
        Format(Forms[K], [AValue])));
  end;

begin
  for I := 0 to High(Ops) do
  begin
    Chain := 'N';
    for J := 1 to 40 do
      Chain := Chain + ' ' + Ops[I] + ' N';
    Accept(Chain);
  end;
  Chain := '';
  for J := 1 to 40 do
    Chain := Chain + 'not ';
  Accept(Chain + 'N');
end;

procedure TConstTests.TestConst_LongRealSums_InLinearTime;
const
  Operands = 12800;

  { The least time, of five, to analyse Operands additions divided over sums
    of ALength }
  function TimeOf(ALength: Int): Int64;
  var
    Sum, Src: string;
    I: Int;
    Start, Took: Int64;
  begin
    Sum := '1.5';
    for I := 2 to ALength do
      Sum := Sum + ' + 1';
    Src := 'program P; const ';
    for I := 1 to Operands div ALength do
      Src := Src + 'K' + IntToStr(I) + ' = ' + Sum + '; ';
    Src := Src + 'begin end.';
    Result := High(Int64);
    for I := 1 to 5 do
    begin
      Start := MonotonicNowNs();
      AssertEquals('', SemanticError(Src));
      Took := MonotonicNowNs() - Start;
      if Took < Result then
        Result := Took
    end
  end;

var
  Short, Long: Int64;
begin
  Short := TimeOf(200);
  Long := TimeOf(3200);
  AssertTrue(Format('sums of 3,200 took %d ns, as many operands in sums of ' +
    '200 took %d ns', [Long, Short]), Long < Short * 4)
end;

procedure TConstTests.TestArrayConst_NamedElement_CheckedAsScalar;
const
  Head = 'program P; type T = 1..5; TE = (eA, eB); const N = 11; D = True; ' +
    'F = 1.5; ';
  Cases: array[0..5, 0..2] of string = (
    ('T', 'N', 'Constant 11 is out of range'),
    ('TE', 'N', 'Constant 11 is out of range'),
    ('Int32', 'D', 'Boolean initialiser is incompatible'),
    ('Boolean', 'eA', 'initialiser is incompatible'),
    ('Boolean', 'N', 'initialiser is incompatible'),
    ('Int32', 'F', 'Real initialiser is incompatible'));
var
  I: Int;
  Err: string;
begin
  for I := 0 to High(Cases) do
  begin
    Err := SemanticError(Head + Format('A: %s = %s; begin end.',
      [Cases[I, 0], Cases[I, 1]]));
    AssertTrue('single: ' + Err, Pos(Cases[I, 2], Err) >= 0);
    Err := SemanticError(Head + Format('A: array[0..0] of %s = (%s); begin end.',
      [Cases[I, 0], Cases[I, 1]]));
    AssertTrue('element: ' + Err, Pos(Cases[I, 2], Err) >= 0);
  end;
  Err := SemanticError('program P;' + LineEnding +
    'const A: array[0..1] of Int = (1,' + LineEnding + '  Foo + 1);' +
    LineEnding + 'begin end.');
  AssertTrue(Err, Pos('line 3', Err) >= 0);
  Err := '';
  try
    SemanticError('program P; const N = 1; A: array[0..1] of Int = ' +
      '(1, (N + 1) * 2); begin end.');
  except
    on E: EParseError do
      Err := E.Message;
  end;
  AssertTrue(Err, Pos('cannot begin with a parenthesis', Err) >= 0);
end;

procedure TConstTests.TestArrayConst_ElementError_ReportsItsLine;
const
  Cases: array[0..3, 0..2] of string = (
    ('T', '300', 'out of range'), ('T', 'N', 'out of range'),
    ('T', #39 + 'ab' + #39, 'String initialiser'),
    ('string', 'N', 'is not a string constant'));
var
  I: Int;
  First, Err: string;
begin
  for I := 0 to High(Cases) do
  begin
    First := '1';
    if I = 3 then
      First := #39 + 'a' + #39;
    Err := SemanticError('program P; type T = 0..5;' + LineEnding +
      'const N = 300;' + LineEnding + '  A: array[0..1] of ' + Cases[I, 0] +
      ' = (' + First + ',' + LineEnding + '    ' + Cases[I, 1] + ');' +
      LineEnding + 'begin end.');
    AssertTrue(Err, Pos(Cases[I, 2], Err) >= 0);
    AssertTrue(Err, Pos('line 4 col 5', Err) >= 0);
  end;
end;

procedure TConstTests.TestSetAndArrayConst_DeclaredTwice_Rejected;
const
  Cases: array[0..3] of string = (
    'const X: TS = [1]; X: TS = [2];', 'const X: TS = [1]; X = 3;',
    'const X: array[0..0] of Int = (1); X: array[0..0] of Int = (2);',
    'type X = Int; const X: TS = [1];');
var
  I: Int;
  Err: string;
begin
  for I := 0 to High(Cases) do
  begin
    Err := SemanticError('program P; type TS = set of 0..7; ' + Cases[I] +
      ' begin end.');
    AssertTrue(Cases[I] + ': ' + Err, Pos('Duplicate identifier', Err) >= 0);
  end;
end;

initialization
  RegisterTest(TConstTests);

end.
