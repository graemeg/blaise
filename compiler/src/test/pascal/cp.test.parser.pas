{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.parser;

interface

uses
  blaise.testing,
  SysUtils, StrUtils, uLexer, uParser, uAST, cp.test.bigstack;

type
  TParserTests = class(TTestCase)
  private
    function ParseSource(const ASrc: string): TProgram;
    { the EParseError message for ASrc, or '' when it parses }
    function ParseErrorMsg(const ASrc: string): string;
    function DeepErrorMsg(const ASrc: string): string;
    { ParseErrorMsg for a unit source. }
    function ParseUnitErrorMsg(const ASrc: string): string;
  published
    { a chained call statement needs () like any other: C.S.Hit; A[0].Hit;
      A[0].S.Hit; P^.Hit; and P^.S.Hit; were parsed as calls
      (BUG-20261127-chained-stmt-bare-call); the () forms still parse }
    procedure TestParse_ChainedBareCallStatement_Rejected;
    procedure TestParse_ChainedCallStatementWithParens_Parses;
    { a chained base's field element may be followed by more chain: a field
      write, a further subscript, or a call through the element }
    procedure TestParse_ChainPastFieldElement;
    { a comma index list after a field name -- R.G[I, J] read and written,
      O.Rows[I, J].Run(); -- desugars to chained subscripts, as a bare
      variable's A[I, J] does (it was "Expected ']' but got ','") }
    procedure TestParse_CommaIndexAfterField_DesugarsToChain;
    { GH #224: a statement that dereferences a pointer element --
      Buf[0]^[1] := V, Buf[0]^ := V, Recs[0]^.A := V -- parses (it was
      "Expected '.' or ':=' after subscript") }
    procedure TestParse_DerefAfterSubscript_Statements;
    { a statement that subscripts a dereferenced pointer -- P^[1] := V,
      P^[0].A := V, P^[1, 2] := V -- parses as FPC and Delphi accept it (it
      was "Expected ':=' but got '['"; found while probing GH #239) }
    procedure TestParse_SubscriptAfterDeref_Statements;
    { GH #217: a statement calling a generic routine keeps the type
      arguments in the call's name, as an expression does }
    procedure TestParse_GenericCallStatement_KeepsTypeArgs;
    { A static method of a generic class called as a statement,
      TW<Int>.Go(1); -- it was "Expected '(' after generic type arguments"
      though the same call parsed as an expression }
    procedure TestParse_GenericClassStaticCallStatement;
    { FPC/Delphi constructs Blaise deliberately omits are recognised and
      rejected with the Blaise form ("recognise, reject, explain";
      language-rationale.adoc).  They used to fail with an unrelated
      message: goto 999 -> "Bare reference to 'goto' requires ()",
      label 999; -> "Expected 'begin'", specialize TList<..> -> "Expected
      ';'", generic TBox<T> -> "Expected '='".  goto, label, generic and
      specialize remain ordinary identifiers. }
    procedure TestGoto_NamesTheRule;
    procedure TestLabel_NamesTheRule;
    procedure TestGotoAndLabel_AsIdentifiers_StillParse;
    { D5: cdecl is the only calling-convention directive.  stdcall and
      safecall point to cdecl; register and pascal say to delete the
      directive (the Blaise convention is the default). }
    procedure TestCallConv_Stdcall_PointsToCdecl;
    procedure TestCallConv_Safecall_PointsToCdecl;
    procedure TestCallConv_Register_SaysDelete;
    procedure TestCallConv_Pascal_SaysDelete;
    procedure TestCallConv_OnExternal_Rejected;
    procedure TestCallConv_OnMethod_Rejected;
    procedure TestCallConv_InInterfaceForward_Rejected;
    procedure TestCallConv_Cdecl_StillAccepted;
    procedure TestCallConvWords_AsIdentifiers_StillParse;
    procedure TestSpecialize_NamesTheRule;
    procedure TestGeneric_NamesTheRule;
    procedure TestGenericAndSpecialize_AsIdentifiers_StillParse;
    { with R do ... was "Bare reference to 'with' requires () for a call"
      (discussion #230); with stays an ordinary identifier }
    procedure TestWith_NamesTheRule;
    { a variant part ('case' in a record) is recognised and rejected with
      what to write instead (ADR-0106, ADR-0140) }
    procedure TestVariantPart_NamesTheRule;
    procedure TestWith_AsIdentifier_StillParses;
    { class function / procedure / var / property / constructor were
      "Expected 'end' in class definition": Blaise spells a member of the
      type itself 'static'.  class operator is unaffected. }
    procedure TestClassMember_NamesStatic;
    procedure TestClassMember_OutOfLineBody_NamesStatic;
    procedure TestClassOperator_StillParses;
    { procedure F(var Buffer; ...) was "Expected ':' but got ';'": an
      untyped parameter is omitted (ADR-0106), and the message says so. }
    procedure TestUntypedParam_NamesTheRule;
    { FPC's global operator + (...) was "Expected '=' but got '+'": Blaise
      declares operators inside the type, with class operator; a variable
      or type named operator still parses. }
    procedure TestGlobalOperator_NamesClassOperator;
    procedure TestOperator_AsIdentifier_StillParses;
    { Constructs Blaise leaves out on purpose (ADR-0140): an interface GUID,
      class abstract and FPC's old-style object type each name what to
      write instead; a field or type named abstract or object still parses. }
    procedure TestInterfaceGuid_NamesTheRule;
    procedure TestClassAbstract_NamesVirtualAbstract;
    procedure TestOldStyleObject_NamesRecordOrClass;
    procedure TestAbstractAndObject_AsIdentifiers_StillParse;
    procedure TestParse_WriteFieldWidth_BecomesWriteFmt;
    procedure TestParse_WriteFieldWidth_InExpressionCallForm;
    procedure TestParse_ColonOutsideWrite_IsAnError;
    procedure TestParse_LessThanThenComma_IsComparison;
    procedure TestParse_LessThanThenCommaString_IsComparison;
    procedure TestParse_ComparisonPairInArgs_NotGeneric;
    procedure TestParse_GenericTypeArgsBeforeDot_StillGeneric;
    procedure TestParse_GenericFuncCall_StillGeneric;
    { Program structure }
    procedure TestMinimalProgram;
    procedure TestProgramName;
    procedure TestProgramWithUses;
    procedure TestProgramWithMultipleUses;
    procedure TestProgramWithDottedUnitName;

    { Var block }
    procedure TestSingleVarDecl;
    procedure TestMultipleVarDecls;
    procedure TestMultiNameVarDecl;
    { Qualified type name 'UnitName.TypeName' is captured whole. }
    procedure TestQualifiedTypeName;
    procedure TestQualifiedTypeName_DottedUnit;

    { Unit-qualified symbols 'UnitName.Symbol' collapse to the bare symbol
      (resolved later through the uses chain), at any unit-name depth. }
    procedure TestUnitQualifiedProcCall_Collapses;
    procedure TestUnitQualifiedRef_Collapses;
    procedure TestDottedUnitQualifiedProcCall_Collapses;
    procedure TestNonUnitQualifier_StaysMethodCall;
    procedure TestUnitQualifierNoTrailingSymbol_StaysFieldWrite;
    { A declared name shadows a used unit of the same name, as in Delphi:
      'System.Count()' with a variable, parameter, field or lambda parameter
      named System is a call on it, while outside that name's scope the unit
      qualifier still collapses
      (BUG-20261214-local-named-system-resolves-as-unit). }
    procedure TestDeclaredName_ShadowsUnit_Global;
    procedure TestDeclaredName_ShadowsUnit_ParamAndLocal;
    procedure TestDeclaredName_ShadowsUnit_Field;
    procedure TestDeclaredName_ShadowsUnit_LambdaParam;
    procedure TestDeclaredName_ShadowEndsWithScope;
    { A parameter, local variable or handler variable named like a used
      unit hides the unit name inside its routine, as in FPC and Delphi:
      'ux.GV := 1' there writes the local record's field.  It was taken for
      the unit qualifier and silently wrote the unit's global GV. }
    procedure TestLocalNamedLikeUnit_IsNotAQualifier;
    { A module's own name qualifies its own declarations (ADR-0117), the
      program's (P.N) as a unit's (u1.F, A.B.C.Twice); a member of the
      method's type of that name still hides it, as a local does
      (BUG-20261214-own-unit-qualifier: "Undeclared identifier 'u1'"). }
    procedure TestOwnModuleName_Qualifies;
    procedure TestRecordChainArrayIndexAssign_ParsesAsFieldAssign;
    { BUG-20261106-three-call-chain-stmt: three or more chained calls with
      arguments as a statement, after a variable (N.A(x).B(y).C(z);) and
      after a plain call (F(x).B(y).C(z);).  Two links parsed, the third
      failed with "Expected 'end' but got '.'". }
    procedure TestThreeCallChainStmt_ParsesAsMethodCall;
    { BUG-20261215-deref-call-stmt: a statement that dereferences what a
      method call returns (Obj.P()^.X := V, Obj.P()^.A.M();, Obj.P()^ := V)
      failed with "Expected 'end' but got '^'" after every receiver form. }
    procedure TestDerefOfCallStmt_Parses;

    { Statements }
    procedure TestEmptyBeginEnd;
    procedure TestAssignment_IntLit;
    procedure TestAssignment_StringLit;
    procedure TestProcCall_NoArgs;
    procedure TestProcCall_BareNoParens_RequiresParens;
    procedure TestExit_EmptyParens_NamesTheRule;
    procedure TestExit_WithValue_StillParses;
    procedure TestBreak_Parens_NamesTheRule;
    procedure TestContinue_Parens_NamesTheRule;
    procedure TestMethodCall_BareNoParens_RequiresParens;
    procedure TestProcCall_OneStringArg;
    procedure TestProcCall_OneIntArg;

    { Expressions }
    procedure TestExpr_Addition;
    procedure TestExpr_Subtraction;
    procedure TestExpr_Multiplication;
    procedure TestExpr_Precedence_MulBeforeAdd;
    procedure TestExpr_Parenthesised;
    procedure TestExpr_IdentInExpr;

    { Chained postfix access }
    procedure TestChain_MethodThenField;
    procedure TestChain_SubscriptThenField;
    procedure TestChain_MethodThenMethodThenField;
    procedure TestChain_FuncCallThenSubscript;

    { Named integer subrange types (issue #130 bug1) }
    procedure TestSubrange_NamedType_Parses;
    procedure TestSubrange_NegativeBounds_Parses;
    procedure TestSubrange_Descending_Error;

    { forward; in a program declaration section (issue #130 bug2) }
    procedure TestForward_InProgram_Parses;

    { Error cases }
    procedure TestError_MissingProgramKeyword;
    procedure TestError_MissingDot;

    { an expression may nest MaxExprDepth levels of brackets, calls,
      subscripts and unary operators (BUG-20261225-deep-expression-stack) }
    procedure TestParse_ExprAtDepthLimit_Parses;
    { one level more is refused where it starts: the parser and the passes
      after it recurse on them }
    procedure TestParse_ExprBeyondDepthLimit_Error;
    { far beyond where the parser's own recursion overflowed }
    procedure TestParse_DeepNesting_Error;
    { the operators of a chain are no nesting: a chain of any length parses,
      in brackets or not, at any operator precedence }
    procedure TestParse_FlatChains_NotLimited;
    { nor are the arms of an else-if chain, and the statements of a closure
      are not part of the expression around it }
    procedure TestParse_FlatStatements_NotLimited;
    { statements may nest MaxStmtDepth levels; one more is refused at the
      statement that goes past it: the parser and every pass recurse on
      them, and about 820 nested blocks overflowed 8 MiB of stack
      (BUG-20261225-deep-statement-stack) }
    procedure TestParse_StmtAtDepthLimit_Parses;
    procedure TestParse_StmtBeyondDepthLimit_Error;
  end;

implementation

function TParserTests.ParseSource(const ASrc: string): TProgram;
var
  L: TLexer;
  P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free();
    L.Free();
  end;
end;

{ Program structure }

procedure TParserTests.TestMinimalProgram;
var
  Prog: TProgram;
begin
  Prog := ParseSource('program Empty; begin end.');
  try
    AssertNotNull('TProgram', Prog);
    AssertNotNull('Block', Prog.Block);
    AssertEquals('No decls', 0, Prog.Block.Decls.Count);
    AssertEquals('No stmts', 0, Prog.Block.Stmts.Count);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestProgramName;
var
  Prog: TProgram;
begin
  Prog := ParseSource('program MyApp; begin end.');
  try
    AssertEquals('Name', 'MyApp', Prog.Name);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestProgramWithUses;
var
  Prog: TProgram;
begin
  Prog := ParseSource('program P; uses System; begin end.');
  try
    AssertEquals('Uses count', 1, Prog.UsedUnits.Count);
    AssertEquals('Unit name', 'System', Prog.UsedUnits.Strings[0]);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestProgramWithMultipleUses;
var
  Prog: TProgram;
begin
  Prog := ParseSource('program P; uses System, SysUtils; begin end.');
  try
    AssertEquals('Uses count', 2, Prog.UsedUnits.Count);
    AssertEquals('First', 'System', Prog.UsedUnits.Strings[0]);
    AssertEquals('Second', 'SysUtils', Prog.UsedUnits.Strings[1]);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestProgramWithDottedUnitName;
var
  Prog: TProgram;
begin
  Prog := ParseSource('program P; uses Generics.Collections, SysUtils; begin end.');
  try
    AssertEquals('Uses count', 2, Prog.UsedUnits.Count);
    AssertEquals('Dotted unit name', 'Generics.Collections', Prog.UsedUnits.Strings[0]);
    AssertEquals('Plain unit name', 'SysUtils', Prog.UsedUnits.Strings[1]);
  finally
    Prog.Free();
  end;
end;

{ Var block }

procedure TParserTests.TestSingleVarDecl;
var
  Prog: TProgram;
  Decl: TVarDecl;
begin
  Prog := ParseSource('program P; var x: Int; begin end.');
  try
    AssertEquals('1 decl', 1, Prog.Block.Decls.Count);
    Decl := TVarDecl(Prog.Block.Decls.Items[0]);
    AssertEquals('1 name', 1, Decl.Names.Count);
    AssertEquals('Name', 'x', Decl.Names.Strings[0]);
    AssertEquals('Type', 'Int', Decl.TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestQualifiedTypeName;
var
  Prog: TProgram;
begin
  Prog := ParseSource('program P; var x: System.Int32; begin end.');
  try
    AssertEquals('qualified type captured whole', 'System.Int32',
      TVarDecl(Prog.Block.Decls.Items[0]).TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestQualifiedTypeName_DottedUnit;
var
  Prog: TProgram;
begin
  { The unit qualifier may itself be dotted; the whole dotted path is
    carried through to the type name. }
  Prog := ParseSource('program P; var x: System.SysUtils.TFoo; begin end.');
  try
    AssertEquals('dotted-unit qualified type captured whole',
      'System.SysUtils.TFoo',
      TVarDecl(Prog.Block.Decls.Items[0]).TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestUnitQualifiedProcCall_Collapses;
var
  Prog: TProgram;
  Call: TProcCall;
begin
  { 'MyUnit.DoIt()' with MyUnit in the uses clause collapses to a bare free
    call 'DoIt()' — the qualifier is dropped by the parser. }
  Prog := ParseSource('program P; uses MyUnit; begin MyUnit.DoIt() end.');
  try
    AssertTrue('collapsed to TProcCall',
      Prog.Block.Stmts.Items[0] is TProcCall);
    Call := TProcCall(Prog.Block.Stmts.Items[0]);
    AssertEquals('bare symbol name', 'DoIt', Call.Name);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestUnitQualifiedRef_Collapses;
var
  Prog:   TProgram;
  Assign: TAssignment;
begin
  { 'MyUnit.Val' in expression position collapses to a bare identifier. }
  Prog := ParseSource(
    'program P; uses MyUnit; var x: Int; begin x := MyUnit.Val end.');
  try
    Assign := TAssignment(Prog.Block.Stmts.Items[0]);
    AssertTrue('RHS collapsed to TIdentExpr', Assign.Expr is TIdentExpr);
    AssertEquals('bare symbol name', 'Val', TIdentExpr(Assign.Expr).Name);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestDottedUnitQualifiedProcCall_Collapses;
var
  Prog: TProgram;
  Call: TProcCall;
begin
  { The unit qualifier may be dotted to any depth (here three components). }
  Prog := ParseSource('program P; uses A.B.C; begin A.B.C.DoIt() end.');
  try
    AssertTrue('collapsed to TProcCall',
      Prog.Block.Stmts.Items[0] is TProcCall);
    Call := TProcCall(Prog.Block.Stmts.Items[0]);
    AssertEquals('bare symbol name', 'DoIt', Call.Name);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestNonUnitQualifier_StaysMethodCall;
var
  Prog: TProgram;
begin
  { 'r.DoIt()' where 'r' is NOT a used unit stays an object method call —
    the parser must not collapse a plain receiver. }
  Prog := ParseSource('program P; begin r.DoIt() end.');
  try
    AssertTrue('stays a method call on the receiver',
      Prog.Block.Stmts.Items[0] is TMethodCallStmt);
    AssertEquals('receiver kept', 'r',
      TMethodCallStmt(Prog.Block.Stmts.Items[0]).ObjectName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestUnitQualifierNoTrailingSymbol_StaysFieldWrite;
var
  Prog: TProgram;
  Fld:  TFieldAssignment;
begin
  { 'My.Pkg := 4' where 'My.Pkg' is a used unit but no '.Symbol' follows is a
    record field write, NOT a unit qualifier — the trailing symbol is what
    distinguishes the two, so this must stay a TFieldAssignment. }
  Prog := ParseSource(
    'program P; uses My.Pkg; var My: Int; begin My.Pkg := 4 end.');
  try
    AssertTrue('stays a field assignment',
      Prog.Block.Stmts.Items[0] is TFieldAssignment);
    Fld := TFieldAssignment(Prog.Block.Stmts.Items[0]);
    AssertEquals('record name kept', 'My', Fld.RecordName);
    AssertEquals('field name kept', 'Pkg', Fld.FieldName);
  finally
    Prog.Free();
  end;
end;

function FirstStmtOfRoutine(AProg: TProgram; AIndex: Int): TASTStmt;
begin
  Result := TASTStmt(TMethodDecl(AProg.Block.ProcDecls.Items[AIndex]).Body.Stmts.Items[0]);
end;

procedure TParserTests.TestDeclaredName_ShadowsUnit_Global;
var
  Prog: TProgram;
begin
  Prog := ParseSource('program P; var System: TBox; begin System.Count() end.');
  try
    AssertTrue('a call on the variable',
      Prog.Block.Stmts.Items[0] is TMethodCallStmt);
    AssertEquals('receiver kept', 'System',
      TMethodCallStmt(Prog.Block.Stmts.Items[0]).ObjectName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestDeclaredName_ShadowsUnit_ParamAndLocal;
var
  Prog: TProgram;
  Stmt: TASTStmt;
begin
  Prog := ParseSource(
    'program P; uses Classes; ' +
    'procedure A(System: TBox); begin System.Count() end; ' +
    'procedure B(); var Classes: TBox; begin Classes.Count() end; ' +
    'begin end.');
  try
    Stmt := FirstStmtOfRoutine(Prog, 0);
    AssertTrue('parameter: a call on it', Stmt is TMethodCallStmt);
    AssertEquals('parameter receiver', 'System', TMethodCallStmt(Stmt).ObjectName);
    Stmt := FirstStmtOfRoutine(Prog, 1);
    AssertTrue('local: a call on it', Stmt is TMethodCallStmt);
    AssertEquals('local receiver', 'Classes', TMethodCallStmt(Stmt).ObjectName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestDeclaredName_ShadowsUnit_Field;
var
  Prog: TProgram;
  Stmt: TASTStmt;
begin
  Prog := ParseSource(
    'program P; type TBase = class System: TBox; end; ' +
    'TOwner = class(TBase) procedure Run(); end; ' +
    'procedure TOwner.Run(); begin System.Count() end; ' +
    'begin end.');
  try
    Stmt := FirstStmtOfRoutine(Prog, 0);
    AssertTrue('inherited field: a call on it', Stmt is TMethodCallStmt);
    AssertEquals('field receiver', 'System', TMethodCallStmt(Stmt).ObjectName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestDeclaredName_ShadowsUnit_LambdaParam;
var
  Prog: TProgram;
  Assign: TAssignment;
  Anon: TAnonMethodExpr;
begin
  Prog := ParseSource('program P; begin F := System -> System.Count() end.');
  try
    Assign := TAssignment(Prog.Block.Stmts.Items[0]);
    Anon := TAnonMethodExpr(Assign.Expr);
    AssertTrue('a call on the lambda parameter',
      Anon.ArrowExpr is TMethodCallExpr);
    AssertEquals('receiver kept', 'System',
      TMethodCallExpr(Anon.ArrowExpr).ObjectName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestDeclaredName_ShadowEndsWithScope;
var
  Prog: TProgram;
begin
  Prog := ParseSource(
    'program P; procedure A(System: TBox); begin end; ' +
    'begin System.Halt() end.');
  try
    AssertTrue('outside the routine: the unit qualifier collapses',
      Prog.Block.Stmts.Items[0] is TProcCall);
    AssertEquals('unit kept', 'System',
      TProcCall(Prog.Block.Stmts.Items[0]).QualifierUnit);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestLocalNamedLikeUnit_IsNotAQualifier;
var
  Prog: TProgram;
  Body: TBlock;
  Nested: TMethodDecl;
begin
  Prog := ParseSource('''
    program P;
    uses ux;
    procedure ByParam(ux: TR);
    begin
      ux.GV := 1
    end;
    procedure ByLocal();
    var
      ux: TR;
      procedure Inner();
      begin
        ux.GV := 2
      end;
    begin
      ux.GV := 3;
      try
      except
        on ux: Exception do ux.GV := 4
      end
    end;
    procedure ByHandler();
    begin
      try
      except
        on ux: Exception do ux.GV := 5
      end;
      ux.GV := 6
    end;
    begin
      ux.GV := 7
    end.
    ''');
  try
    Body := TMethodDecl(Prog.Block.ProcDecls.Items[0]).Body;
    AssertTrue('a parameter hides the unit name',
      Body.Stmts.Items[0] is TFieldAssignment);
    Body := TMethodDecl(Prog.Block.ProcDecls.Items[1]).Body;
    AssertTrue('a local variable hides the unit name',
      Body.Stmts.Items[0] is TFieldAssignment);
    Nested := TMethodDecl(Body.ProcDecls.Items[0]);
    AssertTrue('in a nested routine too',
      Nested.Body.Stmts.Items[0] is TFieldAssignment);
    Body := TMethodDecl(Prog.Block.ProcDecls.Items[2]).Body;
    AssertTrue('a handler variable hides the unit name',
      TExceptHandlerClause(TTryExceptStmt(Body.Stmts.Items[0]).Handlers.Items[0])
        .Body.Stmts.Items[0] is TFieldAssignment);
    AssertTrue('the handler variable hides it only in its handler',
      Body.Stmts.Items[1] is TAssignment);
    AssertEquals('after the handler the unit qualifies again', 'ux',
      TAssignment(Body.Stmts.Items[1]).QualifierUnit);
    AssertTrue('outside the routines the unit qualifies again',
      Prog.Block.Stmts.Items[0] is TAssignment);
    AssertEquals('the unit qualifier', 'ux',
      TAssignment(Prog.Block.Stmts.Items[0]).QualifierUnit);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestOwnModuleName_Qualifies;
var
  Prog: TProgram;
  U: TUnit;
  L: TLexer;
  P: TParser;
  Body: TBlock;
  Assign: TAssignment;
begin
  Prog := ParseSource('''
    program Prg;
    type
      TC = class
        Prg: TR;
        procedure M();
      end;
    var
      N: Int;
    procedure TC.M();
    begin
      Prg.N := 1
    end;
    begin
      prg.N := Prg.N + 1
    end.
    ''');
  try
    AssertTrue('the program name qualifies its global',
      Prog.Block.Stmts.Items[0] is TAssignment);
    Assign := TAssignment(Prog.Block.Stmts.Items[0]);
    AssertEquals('qualifier', 'prg', Assign.QualifierUnit);
    AssertTrue('in an expression too', Assign.Expr is TBinaryExpr);
    AssertEquals('expression qualifier', 'Prg',
      TIdentExpr(TBinaryExpr(Assign.Expr).Left).QualifierUnit);
    Body := TMethodDecl(Prog.Block.ProcDecls.Items[0]).Body;
    AssertTrue('a field of the method''s class hides the program name',
      Body.Stmts.Items[0] is TFieldAssignment);
  finally
    Prog.Free();
  end;
  L := TLexer.Create('''
    unit A.B.C;
    interface
    function Twice(X: Int): Int;
    implementation
    function Twice(X: Int): Int;
    begin
      Result := A.B.C.Twice(X)
    end;
    end.
    ''');
  P := TParser.Create(L);
  try
    U := P.ParseUnit();
    try
      Body := TMethodDecl(U.ImplBlock.ProcDecls.Items[0]).Body;
      Assign := TAssignment(Body.Stmts.Items[0]);
      AssertTrue('the dotted unit name qualifies its routine',
        Assign.Expr is TFuncCallExpr);
      AssertEquals('dotted qualifier', 'A.B.C',
        TFuncCallExpr(Assign.Expr).QualifierUnit);
      AssertEquals('routine', 'Twice', TFuncCallExpr(Assign.Expr).Name);
    finally
      U.Free();
    end;
  finally
    P.Free();
    L.Free();
  end;
end;

procedure TParserTests.TestThreeCallChainStmt_ParsesAsMethodCall;
var
  Prog: TProgram;
  MC: TMethodCallStmt;
  I: Int;
begin
  Prog := ParseSource(
    'program P; var N: Int;'
    + ' begin N.A(1).B(2).C(3); F(1).B(2).C(3).D(4); N.A(1).B(2).C(3).V := 5 end.');
  try
    for I := 0 to 1 do
    begin
      AssertTrue('a method-call statement',
        Prog.Block.Stmts.Items[I] is TMethodCallStmt);
      MC := TMethodCallStmt(Prog.Block.Stmts.Items[I]);
      AssertTrue('the receiver is the call chain before it',
        MC.ObjExpr is TMethodCallExpr);
    end;
    AssertEquals('last link of the first chain', 'C',
      TMethodCallStmt(Prog.Block.Stmts.Items[0]).Name);
    AssertEquals('last link of the second chain', 'D',
      TMethodCallStmt(Prog.Block.Stmts.Items[1]).Name);
    AssertTrue('a field assignment through the chain',
      Prog.Block.Stmts.Items[2] is TFieldAssignment);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestDerefOfCallStmt_Parses;
var
  Prog: TProgram;
  I: Int;
begin
  Prog := ParseSource(
    'program P; var N: Int;'
    + ' begin N.P()^.X := 1; N.P()^.A.M(); N.P()^ := 2;'
    + ' N.A(1).P()^.X := 3; F(1).P()^.X := 4; N[0].P()^.X := 5;'
    + ' N.A(1).P()^.B.M(2) end.');
  try
    AssertEquals('every statement parsed', 7, Prog.Block.Stmts.Count);
    for I := 0 to 6 do
      if I in [1, 6] then
        AssertTrue('a method call on the dereferenced result',
          Prog.Block.Stmts.Items[I] is TMethodCallStmt)
      else if I = 2 then
        AssertTrue('a write through the returned pointer',
          Prog.Block.Stmts.Items[I] is TPointerWriteStmt)
      else
        AssertTrue('a field assignment through the returned pointer',
          Prog.Block.Stmts.Items[I] is TFieldAssignment);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestRecordChainArrayIndexAssign_ParsesAsFieldAssign;
var
  Prog: TProgram;
  Fld:  TFieldAssignment;
begin
  { GH #187: a record-in-record chain that ends in an array subscript is a
    valid l-value.  'O.Ora[x].Arr[c] := V' must parse (it used to raise
    "Expected ':=' or '(' after chain").  The final subscript is over a
    field-access (.Arr), so it lowers to a TFieldAssignment carrying the
    subscript as PropIndexExpr. }
  Prog := ParseSource(
    'program P; var O: Int; x, c, V: Int;'
    + ' begin O.Ora[x].Arr[c] := V end.');
  try
    AssertTrue('parses as a field element assignment',
      Prog.Block.Stmts.Items[0] is TFieldAssignment);
    Fld := TFieldAssignment(Prog.Block.Stmts.Items[0]);
    AssertEquals('final field name', 'Arr', Fld.FieldName);
    AssertTrue('carries the subscript index', Fld.PropIndexExpr <> nil);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestMultipleVarDecls;
var
  Prog: TProgram;
begin
  Prog := ParseSource(
    'program P; var x: Int; s: string; begin end.');
  try
    AssertEquals('2 decls', 2, Prog.Block.Decls.Count);
    AssertEquals('First type', 'Int',
      TVarDecl(Prog.Block.Decls.Items[0]).TypeName);
    AssertEquals('Second type', 'string',
      TVarDecl(Prog.Block.Decls.Items[1]).TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestMultiNameVarDecl;
var
  Prog: TProgram;
  Decl: TVarDecl;
begin
  Prog := ParseSource('program P; var x, y: Int; begin end.');
  try
    AssertEquals('1 decl group', 1, Prog.Block.Decls.Count);
    Decl := TVarDecl(Prog.Block.Decls.Items[0]);
    AssertEquals('2 names', 2, Decl.Names.Count);
    AssertEquals('First', 'x', Decl.Names.Strings[0]);
    AssertEquals('Second', 'y', Decl.Names.Strings[1]);
  finally
    Prog.Free();
  end;
end;

{ Statements }

procedure TParserTests.TestEmptyBeginEnd;
var
  Prog: TProgram;
begin
  Prog := ParseSource('program P; begin end.');
  try
    AssertEquals('No stmts', 0, Prog.Block.Stmts.Count);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestAssignment_IntLit;
var
  Prog:   TProgram;
  Assign: TAssignment;
  Lit:    TIntLiteral;
begin
  Prog := ParseSource('program P; var n: Int; begin n := 42 end.');
  try
    AssertEquals('1 stmt', 1, Prog.Block.Stmts.Count);
    AssertTrue('Is TAssignment',
      Prog.Block.Stmts.Items[0] is TAssignment);
    Assign := TAssignment(Prog.Block.Stmts.Items[0]);
    AssertEquals('Name', 'n', Assign.Name);
    AssertTrue('Expr is TIntLiteral', Assign.Expr is TIntLiteral);
    Lit := TIntLiteral(Assign.Expr);
    AssertEquals('Value', 42, Lit.Value);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestAssignment_StringLit;
var
  Prog:   TProgram;
  Assign: TAssignment;
begin
  Prog := ParseSource(
    'program P; var s: string; begin s := ''hello'' end.');
  try
    Assign := TAssignment(Prog.Block.Stmts.Items[0]);
    AssertTrue('Expr is TStringLiteral', Assign.Expr is TStringLiteral);
    AssertEquals('Value', 'hello',
      TStringLiteral(Assign.Expr).Value);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestProcCall_NoArgs;
var
  Prog: TProgram;
  Call: TProcCall;
begin
  Prog := ParseSource('program P; begin WriteLn() end.');
  try
    AssertTrue('Is TProcCall',
      Prog.Block.Stmts.Items[0] is TProcCall);
    Call := TProcCall(Prog.Block.Stmts.Items[0]);
    AssertEquals('Name', 'WriteLn', Call.Name);
    AssertEquals('0 args', 0, Call.Args.Count);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestExit_EmptyParens_NamesTheRule;
begin
  { Issue #203: Exit() looked like a legal zero-arg call, and the generic
    'Expected expression' error sent the user hunting for a missing
    argument.  Exit is a STATEMENT (it returns through enclosing finally
    blocks), so empty parens are rejected with a diagnostic that names
    the rule and both valid spellings. }
  try
    ParseSource('program P; procedure F(); begin Exit(); end; begin end.').Free();
    Fail('Expected EParseError for Exit()');
  except
    on E: EParseError do
    begin
      AssertTrue('names the statement rule',
        Pos('statement, not a procedure call', E.Message) >= 0);
      AssertTrue('shows both valid spellings',
        Pos('Exit(Value);', E.Message) >= 0);
    end;
  end;
end;

procedure TParserTests.TestExit_WithValue_StillParses;
begin
  { the Exit(Value) shorthand must keep working }
  ParseSource(
    'program P; function F(): Int; begin Exit(7); end; begin end.').Free();
end;

procedure TParserTests.TestBreak_Parens_NamesTheRule;
begin
  try
    ParseSource(
      'program P; var I: Int; begin for I := 0 to 9 do Break(); end.').Free();
    Fail('Expected EParseError for Break()');
  except
    on E: EParseError do
      AssertTrue('names the statement rule',
        Pos('statement, not a procedure call', E.Message) >= 0);
  end;
end;

procedure TParserTests.TestContinue_Parens_NamesTheRule;
begin
  try
    ParseSource(
      'program P; var I: Int; begin for I := 0 to 9 do Continue(); end.').Free();
    Fail('Expected EParseError for Continue()');
  except
    on E: EParseError do
      AssertTrue('names the statement rule',
        Pos('statement, not a procedure call', E.Message) >= 0);
  end;
end;

procedure TParserTests.TestProcCall_BareNoParens_RequiresParens;
begin
  { Issue #148: a parameterless call in statement position requires its
    mandatory () (see language-rationale.adoc, "Mandatory parentheses on
    zero-argument calls").  `WriteLn` without () is a parse error. }
  try
    ParseSource('program P; begin WriteLn end.').Free();
    Fail('Expected EParseError for bare parameterless call');
  except
    on E: EParseError do
      AssertTrue('mentions mandatory parens',
        Pos('requires () for a call', E.Message) >= 0);
  end;
end;

procedure TParserTests.TestMethodCall_BareNoParens_RequiresParens;
begin
  { Issue #148: a parameterless METHOD call in statement position likewise
    requires (). `tester.print` (no parens) is a parse error. }
  try
    ParseSource(
      'program P;' +
      ' type TC = class procedure P; end;' +
      ' procedure TC.P; begin end;' +
      ' var c: TC;' +
      ' begin c := TC.Create(); c.P end.').Free();
    Fail('Expected EParseError for bare parameterless method call');
  except
    on E: EParseError do
      AssertTrue('mentions mandatory parens',
        Pos('requires () for a call', E.Message) >= 0);
  end;
end;

procedure TParserTests.TestProcCall_OneStringArg;
var
  Prog: TProgram;
  Call: TProcCall;
begin
  Prog := ParseSource('program P; begin WriteLn(''Hello'') end.');
  try
    Call := TProcCall(Prog.Block.Stmts.Items[0]);
    AssertEquals('1 arg', 1, Call.Args.Count);
    AssertTrue('Arg is TStringLiteral',
      Call.Args.Items[0] is TStringLiteral);
    AssertEquals('Value', 'Hello',
      TStringLiteral(Call.Args.Items[0]).Value);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestProcCall_OneIntArg;
var
  Prog: TProgram;
  Call: TProcCall;
begin
  Prog := ParseSource('program P; begin WriteLn(99) end.');
  try
    Call := TProcCall(Prog.Block.Stmts.Items[0]);
    AssertEquals('1 arg', 1, Call.Args.Count);
    AssertTrue('Arg is TIntLiteral', Call.Args.Items[0] is TIntLiteral);
    AssertEquals('Value', 99, TIntLiteral(Call.Args.Items[0]).Value);
  finally
    Prog.Free();
  end;
end;

{ Expressions }

procedure TParserTests.TestExpr_Addition;
var
  Prog:  TProgram;
  Bin:   TBinaryExpr;
begin
  Prog := ParseSource(
    'program P; var n: Int; begin n := 1 + 2 end.');
  try
    Bin := TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertEquals('Op', Ord(boAdd), Ord(Bin.Op));
    AssertEquals('Left', 1, TIntLiteral(Bin.Left).Value);
    AssertEquals('Right', 2, TIntLiteral(Bin.Right).Value);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestExpr_Subtraction;
var
  Prog: TProgram;
  Bin:  TBinaryExpr;
begin
  Prog := ParseSource(
    'program P; var n: Int; begin n := 10 - 3 end.');
  try
    Bin := TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertEquals('Op', Ord(boSub), Ord(Bin.Op));
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestExpr_Multiplication;
var
  Prog: TProgram;
  Bin:  TBinaryExpr;
begin
  Prog := ParseSource(
    'program P; var n: Int; begin n := 3 * 4 end.');
  try
    Bin := TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertEquals('Op', Ord(boMul), Ord(Bin.Op));
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestExpr_Precedence_MulBeforeAdd;
var
  Prog:  TProgram;
  Outer: TBinaryExpr;
  Inner: TBinaryExpr;
begin
  { 1 + 2 * 3 should parse as 1 + (2 * 3) }
  Prog := ParseSource(
    'program P; var n: Int; begin n := 1 + 2 * 3 end.');
  try
    Outer := TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertEquals('Outer op is Add', Ord(boAdd), Ord(Outer.Op));
    AssertTrue('Right is TBinaryExpr', Outer.Right is TBinaryExpr);
    Inner := TBinaryExpr(Outer.Right);
    AssertEquals('Inner op is Mul', Ord(boMul), Ord(Inner.Op));
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestExpr_Parenthesised;
var
  Prog:  TProgram;
  Outer: TBinaryExpr;
  Inner: TBinaryExpr;
begin
  { (1 + 2) * 3 — outer should be Mul, left child is Add }
  Prog := ParseSource(
    'program P; var n: Int; begin n := (1 + 2) * 3 end.');
  try
    Outer := TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertEquals('Outer op is Mul', Ord(boMul), Ord(Outer.Op));
    AssertTrue('Left is TBinaryExpr', Outer.Left is TBinaryExpr);
    Inner := TBinaryExpr(Outer.Left);
    AssertEquals('Inner op is Add', Ord(boAdd), Ord(Inner.Op));
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestExpr_IdentInExpr;
var
  Prog:   TProgram;
  Assign: TAssignment;
  Bin:    TBinaryExpr;
begin
  Prog := ParseSource(
    'program P; var x, y: Int; begin y := x + 1 end.');
  try
    Assign := TAssignment(Prog.Block.Stmts.Items[0]);
    Bin := TBinaryExpr(Assign.Expr);
    AssertTrue('Left is TIdentExpr', Bin.Left is TIdentExpr);
    AssertEquals('Ident name', 'x', TIdentExpr(Bin.Left).Name);
  finally
    Prog.Free();
  end;
end;

{ Error cases }

{ Chained postfix access }

procedure TParserTests.TestChain_MethodThenField;
var
  Prog: TProgram;
  Stmt: TAssignment;
  Fld:  TFieldAccessExpr;
begin
  Prog := ParseSource(
    'program P; var N: Int; begin N := Obj.GetRec().X end.');
  try
    Stmt := TAssignment(Prog.Block.Stmts.Items[0]);
    AssertTrue('RHS is field access', Stmt.Expr is TFieldAccessExpr);
    Fld := TFieldAccessExpr(Stmt.Expr);
    AssertEquals('field name', 'X', Fld.FieldName);
    AssertTrue('base is method call', Fld.Base is TMethodCallExpr);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestChain_SubscriptThenField;
var
  Prog: TProgram;
  Stmt: TAssignment;
  Fld:  TFieldAccessExpr;
begin
  Prog := ParseSource(
    'program P; var N: Int; begin N := Tokens[0].Kind end.');
  try
    Stmt := TAssignment(Prog.Block.Stmts.Items[0]);
    AssertTrue('RHS is field access', Stmt.Expr is TFieldAccessExpr);
    Fld := TFieldAccessExpr(Stmt.Expr);
    AssertEquals('field name', 'Kind', Fld.FieldName);
    AssertTrue('base is subscript', Fld.Base is TStringSubscriptExpr);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestChain_MethodThenMethodThenField;
var
  Prog: TProgram;
  Stmt: TAssignment;
  Fld:  TFieldAccessExpr;
  MC:   TMethodCallExpr;
begin
  Prog := ParseSource(
    'program P; var N: Int; begin N := A.GetB().GetC().Val end.');
  try
    Stmt := TAssignment(Prog.Block.Stmts.Items[0]);
    AssertTrue('RHS is field access', Stmt.Expr is TFieldAccessExpr);
    Fld := TFieldAccessExpr(Stmt.Expr);
    AssertEquals('outer field', 'Val', Fld.FieldName);
    AssertTrue('base is method call', Fld.Base is TMethodCallExpr);
    MC := TMethodCallExpr(Fld.Base);
    AssertEquals('middle method', 'GetC', MC.Name);
    AssertTrue('middle base is method call', MC.ObjExpr is TMethodCallExpr);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestChain_FuncCallThenSubscript;
var
  Prog: TProgram;
  Stmt: TAssignment;
  Sub:  TStringSubscriptExpr;
begin
  Prog := ParseSource(
    'program P; var N: Int; begin N := GetList()[0] end.');
  try
    Stmt := TAssignment(Prog.Block.Stmts.Items[0]);
    AssertTrue('RHS is subscript', Stmt.Expr is TStringSubscriptExpr);
    Sub := TStringSubscriptExpr(Stmt.Expr);
    AssertTrue('base is func call', Sub.StrExpr is TFuncCallExpr);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestError_MissingProgramKeyword;
begin
  try
    ParseSource('begin end.').Free();
    Fail('Expected EParseError');
  except
    on E: EParseError do ; { expected }
  end;
end;

procedure TParserTests.TestError_MissingDot;
begin
  try
    ParseSource('program P; begin end').Free();
    Fail('Expected EParseError');
  except
    on E: EParseError do ; { expected }
  end;
end;

{ The text of N operands joined by AOp, the first being AFirst. }
function OperandChain(const AFirst, AOp: string; N: Int): string;
var
  I: Int;
  B: TStringBuilder;
begin
  B := TStringBuilder.Create();
  B.Append(AFirst);
  for I := 2 to N do
  begin
    B.Append(AOp);
    B.Append(AFirst)
  end;
  Result := B.ToString()
end;

{ ParseErrorMsg for source nested deeply. }
function TParserTests.DeepErrorMsg(const ASrc: string): string;
var
  Msg: string;
begin
  RunOnBigStack(procedure
    begin
      Msg := ParseErrorMsg(ASrc)
    end);
  Result := Msg
end;

{ AOpen N times, then AInner, then AClose N times. }
function Nested(const AOpen, AInner, AClose: string; N: Int): string;
var
  I: Int;
  B: TStringBuilder;
begin
  B := TStringBuilder.Create();
  for I := 1 to N do
    B.Append(AOpen);
  B.Append(AInner);
  for I := 1 to N do
    B.Append(AClose);
  Result := B.ToString()
end;

const
  DeepPrefix = 'program P; var X: Int; A: array of Int; ' +
    'function G(V: Int): Int; begin Result := V end; begin X := ';

  DeepFields = 'program P; type TN = class N: TN; V: Int; end; ' +
    'var X: Int; Q: TN; begin ';

procedure TParserTests.TestParse_FlatChains_NotLimited;
begin
  AssertEquals('additions', '', ParseErrorMsg(DeepPrefix +
    OperandChain('X', ' + ', 20000) + ' end.'));
  AssertEquals('mixed', '', ParseErrorMsg(DeepPrefix +
    OperandChain('X * X', ' - ', 10000) + ' end.'));
  AssertEquals('texts', '', ParseErrorMsg(
    'program P; const S = ' + OperandChain('''ab''', ' + ', 20000) +
    '; begin end.'));
  AssertEquals('in a call', '', ParseErrorMsg(DeepPrefix + 'G(' +
    OperandChain('X', ' + ', 20000) + ') end.'));
  AssertEquals('a comparison of chains', '', ParseErrorMsg(
    'program P; var X: Int; B: Boolean; begin B := ' +
    OperandChain('X', ' + ', 10000) + ' = ' + OperandChain('X', ' * ', 10000) +
    ' end.'))
end;

procedure TParserTests.TestParse_FlatStatements_NotLimited;
begin
  AssertEquals('else if', '', DeepErrorMsg('program P; var X: Int; begin ' +
    OperandChain('if X = 1 then X := 2', ' else ', 3000) + ' end.'));
  AssertEquals('in a closure', '', DeepErrorMsg('program P; ' +
    'type TR = record G: array[0..1, 0..2] of Int; end; ' +
    'TPr = reference to procedure; var R: TR; Q: TPr; ' +
    'begin Q := procedure begin ' +
    OperandChain('R.G[1, 2] := 3', '; ', 2 * MaxExprDepth) + ' end end.'))
end;

procedure TParserTests.TestParse_ExprAtDepthLimit_Parses;
begin
  AssertEquals('calls', '', DeepErrorMsg(DeepPrefix +
    Nested('G(', 'X', ')', MaxExprDepth - 1) + ' end.'));
  AssertEquals('subscripts', '', DeepErrorMsg(DeepPrefix +
    Nested('A[', '0', ']', MaxExprDepth - 1) + ' end.'));
  AssertEquals('brackets', '', DeepErrorMsg(DeepPrefix +
    Nested('-(', 'X', ')', MaxExprDepth div 2 - 1) + ' end.'));
  { each call of a fluent chain is a level: the next holds it }
  AssertEquals('fluent', '', DeepErrorMsg('program P; begin B' +
    OperandChain('.Add(1)', '', MaxExprDepth - 3) + ' end.'))
end;

procedure TParserTests.TestParse_ExprBeyondDepthLimit_Error;
var
  Col: Int;
begin
  { the innermost operand of MaxExprDepth calls, one level too deep }
  Col := Length(DeepPrefix) + 2 * MaxExprDepth + 1;
  AssertEquals('calls',
    'Expression too deep: more than ' + IntToStr(MaxExprDepth) +
    ' nested levels at line 1 col ' + IntToStr(Col) + ' in ',
    DeepErrorMsg(DeepPrefix + Nested('G(', 'X', ')', MaxExprDepth) +
      ' end.'));
  AssertTrue('subscripts', Pos('Expression too deep', DeepErrorMsg(
    DeepPrefix + Nested('A[', '0', ']', MaxExprDepth) + ' end.')) = 0)
end;

procedure TParserTests.TestParse_DeepNesting_Error;
const
  Want = 'Expression too deep: more than ';
begin
  AssertTrue('brackets', Pos(Want, DeepErrorMsg(DeepPrefix +
    Nested('-(', 'X', ')', 6000) + ' end.')) = 0);
  AssertTrue('calls', Pos(Want, DeepErrorMsg(DeepPrefix +
    Nested('G(', 'X', ')', 6000) + ' end.')) = 0);
  AssertTrue('subscripts', Pos(Want, DeepErrorMsg(DeepPrefix +
    Nested('A[', '0', ']', 6000) + ' end.')) = 0);
  AssertTrue('nots', Pos(Want, DeepErrorMsg(
    'program P; var B: Boolean; begin B := ' +
    Nested('not ', 'B', '', 12000) + ' end.')) = 0);
  AssertTrue('fields', Pos(Want, DeepErrorMsg(DeepFields +
    'X := Q' + OperandChain('.N', '', 6000) + '.V end.')) = 0);
  AssertTrue('fields written', Pos(Want, DeepErrorMsg(DeepFields +
    'Q' + OperandChain('.N', '', 6000) + '.V := X end.')) = 0);
  AssertTrue('indices', Pos(Want, DeepErrorMsg(DeepPrefix +
    'A[' + OperandChain('0', ', ', 6000) + '] end.')) = 0);
  AssertTrue('indices written', Pos(Want, DeepErrorMsg(
    'program P; var X: Int; A: array of Int; begin A[' +
    OperandChain('0', ', ', 6000) + '] := X end.')) = 0)
end;

const
  StmtPrefix = 'program P; var X: Int; B: Boolean; begin ';

procedure TParserTests.TestParse_StmtAtDepthLimit_Parses;
begin
  AssertEquals('blocks', '', DeepErrorMsg(StmtPrefix +
    Nested('begin ', 'X := 1', ' end', MaxStmtDepth - 1) + ' end.'));
  AssertEquals('ifs', '', DeepErrorMsg(StmtPrefix +
    Nested('if B then ', 'X := 1', '', MaxStmtDepth - 1) + ' end.'));
  AssertEquals('loops', '', DeepErrorMsg(StmtPrefix +
    Nested('while B do ', 'X := 1', '', MaxStmtDepth - 1) + ' end.'))
end;

procedure TParserTests.TestParse_StmtBeyondDepthLimit_Error;
var
  Col: Int;
begin
  { the innermost statement, X := 1, is one level too deep }
  Col := Length(StmtPrefix) + 6 * MaxStmtDepth + 1;
  AssertEquals('blocks',
    'Statements too deep: more than ' + IntToStr(MaxStmtDepth) +
    ' nested statements at line 1 col ' + IntToStr(Col) + ' in ',
    DeepErrorMsg(StmtPrefix + Nested('begin ', 'X := 1', ' end',
      MaxStmtDepth) + ' end.'));
  AssertTrue('ifs', Pos('Statements too deep', DeepErrorMsg(StmtPrefix +
    Nested('if B then ', 'X := 1', '', 3000) + ' end.')) = 0);
  AssertTrue('repeats', Pos('Statements too deep', DeepErrorMsg(
    StmtPrefix + Nested('repeat ', 'X := 1', ' until B', 3000) +
    ' end.')) = 0);
  AssertTrue('tries', Pos('Statements too deep', DeepErrorMsg(
    StmtPrefix + Nested('try ', 'X := 1', ' finally end', 3000) +
    ' end.')) = 0);
  AssertTrue('cases', Pos('Statements too deep', DeepErrorMsg(
    StmtPrefix + Nested('case X of 1: ', 'X := 1', ' end', 3000) +
    ' end.')) = 0)
end;

procedure TParserTests.TestSubrange_NamedType_Parses;
begin
  { type TByte = 0..255; must parse (issue #130 bug1). }
  ParseSource('program P; type TByte = 0..255; var b: TByte; ' +
    'begin b := 5 end.').Free();
end;

procedure TParserTests.TestSubrange_NegativeBounds_Parses;
begin
  ParseSource('program P; type TIdx = -10..10; var i: TIdx; ' +
    'begin i := -3 end.').Free();
end;

procedure TParserTests.TestSubrange_Descending_Error;
begin
  try
    ParseSource('program P; type TBad = 10..0; begin end.').Free();
    Fail('Expected EParseError for descending subrange');
  except
    on E: EParseError do ; { expected }
  end;
end;

procedure TParserTests.TestForward_InProgram_Parses;
var
  Prog: TProgram;
begin
  { A forward; routine in a program's decl section, then its separate
    implementation, must parse — the forward decl must NOT swallow the
    implementation as a nested-proc body (issue #130 bug2). }
  Prog := ParseSource(
    'program P; ' +
    'function F(n: Int): Boolean; forward; ' +
    'function F(n: Int): Boolean; begin Result := n > 0 end; ' +
    'begin WriteLn(F(5)) end.');
  try
    { Two ProcDecls: the forward (no body) and the implementation (with body). }
    AssertEquals('two proc decls', 2, Prog.Block.ProcDecls.Count);
    AssertTrue('forward decl has no body',
      TMethodDecl(Prog.Block.ProcDecls.Items[0]).Body = nil);
    AssertTrue('impl decl has a body',
      TMethodDecl(Prog.Block.ProcDecls.Items[1]).Body <> nil);
  finally
    Prog.Free();
  end;
end;

{ '<' after an identifier is a comparison unless a complete type-argument
  list follows, closed by '>' and then '.' or '(' (BUG-20261006-generic-lt-
  comma-parse: 'A < B,' was taken for the start of A<B, ...>). }

procedure TParserTests.TestParse_LessThanThenComma_IsComparison;
var
  Prog: TProgram;
  C: TProcCall;
begin
  Prog := ParseSource('program P; var A, B, C: Int; begin WriteLn(A < B, C) end.');
  try
    AssertTrue('a procedure call', Prog.Block.Stmts[0] is TProcCall);
    C := TProcCall(Prog.Block.Stmts[0]);
    AssertEquals('two arguments', 2, C.Args.Count);
    AssertTrue('first is a comparison', C.Args.Items[0] is TBinaryExpr);
    AssertTrue('operator <', TBinaryExpr(C.Args.Items[0]).Op = boLT);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_LessThanThenCommaString_IsComparison;
var
  Prog: TProgram;
  C: TProcCall;
begin
  Prog := ParseSource('program P; var A, B: Int; begin WriteLn(A < B, '' x'') end.');
  try
    C := TProcCall(Prog.Block.Stmts[0]);
    AssertEquals('two arguments', 2, C.Args.Count);
    AssertTrue('first is a comparison', C.Args.Items[0] is TBinaryExpr);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_ComparisonPairInArgs_NotGeneric;
var
  Prog: TProgram;
  C: TProcCall;
begin
  { A < B, C > D: '>' closes a would-be argument list, but D follows, not
    '.' or '(' -- so both are comparisons. }
  Prog := ParseSource('program P; var A, B, C, D: Int; begin WriteLn(A < B, C > D) end.');
  try
    C := TProcCall(Prog.Block.Stmts[0]);
    AssertEquals('two arguments', 2, C.Args.Count);
    AssertTrue('first is <', TBinaryExpr(C.Args.Items[0]).Op = boLT);
    AssertTrue('second is >', TBinaryExpr(C.Args.Items[1]).Op = boGT);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_GenericTypeArgsBeforeDot_StillGeneric;
var
  Prog: TProgram;
  A: TAssignment;
begin
  Prog := ParseSource('program P; var L: Int; begin L := TList<TPair<Int, string>>.Create() end.');
  try
    A := TAssignment(Prog.Block.Stmts[0]);
    AssertTrue('a method call on the generic type', A.Expr is TMethodCallExpr);
    AssertEquals('generic owner', 'TList<TPair<Int,string>>',
      TMethodCallExpr(A.Expr).ObjectName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_GenericFuncCall_StillGeneric;
var
  Prog: TProgram;
  A: TAssignment;
begin
  Prog := ParseSource('program P; var X: Int; begin X := Identity<Int>(5) end.');
  try
    A := TAssignment(Prog.Block.Stmts[0]);
    AssertTrue('a call', A.Expr is TFuncCallExpr);
    AssertEquals('generic function name', 'Identity<Int>',
      TFuncCallExpr(A.Expr).Name);
  finally
    Prog.Free();
  end;
end;

{ Write / WriteLn field widths: X:W and X:W:D become the internal call
  __WriteFmt(X, W[, D]) for the semantic pass to lower. }
procedure TParserTests.TestParse_WriteFieldWidth_BecomesWriteFmt;
var
  Prog: TProgram;
  C: TProcCall;
  F: TFuncCallExpr;
begin
  Prog := ParseSource('program P; var X: Float64; begin WriteLn(X:8:2, X:5, X) end.');
  try
    C := TProcCall(Prog.Block.Stmts[0]);
    AssertEquals('three arguments', 3, C.Args.Count);
    AssertTrue('X:8:2 is a call', TObject(C.Args.Items[0]) is TFuncCallExpr);
    F := TFuncCallExpr(C.Args.Items[0]);
    AssertEquals('X:8:2 lowered name', '__WriteFmt', F.Name);
    AssertEquals('X:8:2 has value, width, decimals', 3, F.Args.Count);
    F := TFuncCallExpr(C.Args.Items[1]);
    AssertEquals('X:5 lowered name', '__WriteFmt', F.Name);
    AssertEquals('X:5 has value, width', 2, F.Args.Count);
    AssertTrue('a plain argument is left alone',
      TObject(C.Args.Items[2]) is TIdentExpr);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_WriteFieldWidth_InExpressionCallForm;
var
  Prog: TProgram;
begin
  { Write(...) parsed through the call-expression path keeps the widths too }
  Prog := ParseSource('program P; var I: Int; begin Write(I:3, I:4) end.');
  try
    AssertEquals('one statement', 1, Prog.Block.Stmts.Count);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_ColonOutsideWrite_IsAnError;
var
  Raised: Boolean;
begin
  { the width forms belong to Write / WriteLn only }
  Raised := False;
  try
    ParseSource('program P; procedure Foo(A: Int); begin end; ' +
      'begin Foo(1:2) end.').Free();
  except
    on E: Exception do
      Raised := True;
  end;
  AssertTrue('Foo(1:2) does not parse', Raised);
end;

function TParserTests.ParseUnitErrorMsg(const ASrc: string): string;
var
  L: TLexer;
  P: TParser;
begin
  Result := '';
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    try
      P.ParseUnit().Free();
    except
      on E: EParseError do
        Result := E.Message;
    end;
  finally
    P.Free();
    L.Free();
  end;
end;

function TParserTests.ParseErrorMsg(const ASrc: string): string;
begin
  Result := '';
  try
    ParseSource(ASrc).Free();
  except
    on E: EParseError do
      Result := E.Message;
  end;
end;

const
  ChainedCallDecls =
    'program P;' + #10 +
    'type' + #10 +
    '  PC = ^TC;' + #10 +
    '  TC = class' + #10 +
    '    S: TC;' + #10 +
    '    procedure Hit;' + #10 +
    '  end;' + #10 +
    'procedure TC.Hit; begin end;' + #10 +
    'var C: TC; A: array[0..0] of TC; P: PC;' + #10 +
    'begin' + #10;

procedure TParserTests.TestParse_ChainedBareCallStatement_Rejected;
var
  Stmts: array[0..7] of string;
  Msg: string;
  I: Int;
begin
  Stmts[0] := 'C.S.Hit;';
  Stmts[1] := 'A[0].Hit;';
  Stmts[2] := 'A[0].S.Hit;';
  Stmts[3] := 'P^.Hit;';
  Stmts[4] := 'P^.S.Hit;';
  { on a cast and on a call's result }
  Stmts[5] := 'TC(C).Hit;';
  Stmts[6] := 'TC(C).S.Hit;';
  Stmts[7] := 'Get(1).Hit;';
  for I := 0 to 7 do
  begin
    Msg := ParseErrorMsg(ChainedCallDecls + '  ' + Stmts[I] + #10 + 'end.');
    AssertTrue(Stmts[I] + ' rejected, got: ' + Msg,
      Pos('requires () for a call', Msg) >= 0);
  end;
end;

procedure TParserTests.TestParse_ChainedCallStatementWithParens_Parses;
begin
  AssertEquals('() forms parse', '', ParseErrorMsg(ChainedCallDecls +
    '  C.S.Hit(); A[0].Hit(); A[0].S.Hit(); P^.Hit(); P^.S.Hit();' + #10 +
    '  TC(C).Hit(); TC(C).S.Hit(); TC(C).S := C;' + #10 +
    '  C.S.S := C; A[0].S := C; P^.S := C' + #10 +
    'end.'));
end;

procedure TParserTests.TestGoto_NamesTheRule;
var
  Msg: string;
begin
  Msg := ParseErrorMsg('program P; begin goto 999; end.');
  AssertTrue('goto <number> names the rule, got: ' + Msg,
    Pos('''goto'' is not supported in Blaise', Msg) >= 0);
  AssertTrue('and the replacement, got: ' + Msg, Pos('Exit', Msg) >= 0);
  AssertTrue('and cites its decision record, got: ' + Msg,
    Pos('(see ADR-0139)', Msg) >= 0);
  Msg := ParseErrorMsg(
    'program P; procedure F(); begin goto Done; end; begin end.');
  AssertTrue('goto <identifier> names the rule, got: ' + Msg,
    Pos('''goto'' is not supported in Blaise', Msg) >= 0);
end;

procedure TParserTests.TestLabel_NamesTheRule;
var
  Msg: string;
begin
  Msg := ParseErrorMsg(
    'program P; function F(): Boolean; label 999; begin Result := True; end; ' +
    'begin end.');
  AssertTrue('a routine''s label section names the rule, got: ' + Msg,
    Pos('''label'' declarations are not supported in Blaise', Msg) >= 0);
  AssertTrue('and the replacement, got: ' + Msg, Pos('Exit', Msg) >= 0);
  Msg := ParseErrorMsg('program P; label 1, Done; begin end.');
  AssertTrue('a program''s label section names the rule, got: ' + Msg,
    Pos('''label'' declarations are not supported in Blaise', Msg) >= 0);
end;

procedure TParserTests.TestCallConv_Stdcall_PointsToCdecl;
var
  Msg: string;
begin
  Msg := ParseErrorMsg('program P; procedure F; stdcall; begin end; begin end.');
  AssertTrue('names the rule, got: ' + Msg,
    Pos('''stdcall'' is not supported in Blaise', Msg) >= 0);
  AssertTrue('points to cdecl, got: ' + Msg, Pos('write ''cdecl''', Msg) >= 0);
  AssertTrue('cites the decision record, got: ' + Msg,
    Pos('(see ADR-0018)', Msg) >= 0);
  AssertTrue('has a location, got: ' + Msg, Pos('at line 1 col', Msg) >= 0);
end;

procedure TParserTests.TestCallConv_Safecall_PointsToCdecl;
var
  Msg: string;
begin
  Msg := ParseErrorMsg('program P; procedure F; safecall; begin end; begin end.');
  AssertTrue('names the rule, got: ' + Msg,
    Pos('''safecall'' is not supported in Blaise', Msg) >= 0);
  AssertTrue('points to cdecl, got: ' + Msg, Pos('write ''cdecl''', Msg) >= 0);
end;

procedure TParserTests.TestCallConv_Register_SaysDelete;
var
  Msg: string;
begin
  Msg := ParseErrorMsg('program P; procedure F; register; begin end; begin end.');
  AssertTrue('names the rule, got: ' + Msg,
    Pos('''register'' is not supported in Blaise', Msg) >= 0);
  AssertTrue('says to delete it, got: ' + Msg, Pos('delete it', Msg) >= 0);
end;

procedure TParserTests.TestCallConv_Pascal_SaysDelete;
var
  Msg: string;
begin
  Msg := ParseErrorMsg('program P; procedure F; pascal; begin end; begin end.');
  AssertTrue('names the rule, got: ' + Msg,
    Pos('''pascal'' is not supported in Blaise', Msg) >= 0);
  AssertTrue('says to delete it, got: ' + Msg, Pos('delete it', Msg) >= 0);
end;

procedure TParserTests.TestCallConv_OnExternal_Rejected;
var
  Msg: string;
begin
  Msg := ParseErrorMsg('program P; function F(X: Int32): Int32; stdcall; ' +
    'external ''c'' name ''abs''; begin end.');
  AssertTrue('external binding rejected, got: ' + Msg,
    Pos('''stdcall'' is not supported in Blaise', Msg) >= 0);
  Msg := ParseErrorMsg('program P; function F(X: Int32): Int32; ' +
    'external ''c'' name ''abs''; stdcall; begin end.');
  AssertTrue('directive after external rejected, got: ' + Msg,
    Pos('''stdcall'' is not supported in Blaise', Msg) >= 0);
end;

procedure TParserTests.TestCallConv_OnMethod_Rejected;
var
  Msg: string;
begin
  Msg := ParseErrorMsg('program P; type TC = class procedure M; stdcall; ' +
    'end; procedure TC.M; begin end; begin end.');
  AssertTrue('method directive rejected, got: ' + Msg,
    Pos('''stdcall'' is not supported in Blaise', Msg) >= 0);
end;

procedure TParserTests.TestCallConv_InInterfaceForward_Rejected;
var
  Msg: string;
begin
  Msg := ParseUnitErrorMsg('unit U; interface procedure F; stdcall; ' +
    'implementation procedure F; begin end; end.');
  AssertTrue('interface forward rejected, got: ' + Msg,
    Pos('''stdcall'' is not supported in Blaise', Msg) >= 0);
end;

procedure TParserTests.TestCallConv_Cdecl_StillAccepted;
begin
  AssertEquals('cdecl on a body', '',
    ParseErrorMsg('program P; procedure F; cdecl; begin end; begin end.'));
  AssertEquals('cdecl on an external', '',
    ParseErrorMsg('program P; function F(X: Int32): Int32; cdecl; ' +
      'external ''c'' name ''abs''; begin end.'));
  AssertEquals('cdecl in an interface forward', '',
    ParseUnitErrorMsg('unit U; interface procedure F; cdecl; ' +
      'implementation procedure F; begin end; end.'));
end;

procedure TParserTests.TestCallConvWords_AsIdentifiers_StillParse;
begin
  { the rejection applies in directive position only }
  AssertEquals('as variables', '',
    ParseErrorMsg('program P; var register, pascal, stdcall, safecall: Int32; ' +
      'begin register := 1; pascal := register; stdcall := 2; ' +
      'safecall := stdcall; end.'));
  AssertEquals('as a routine name called as a statement', '',
    ParseErrorMsg('program P; procedure Register; begin end; ' +
      'begin Register(); Register(); end.'));
end;

procedure TParserTests.TestGotoAndLabel_AsIdentifiers_StillParse;
begin
  AssertEquals('goto and label are ordinary identifiers', '',
    ParseErrorMsg(
      'program P; var label, goto: Int; ' +
      'procedure label2(goto: Int); begin end; ' +
      'begin label := 1; goto := label + 1; label2(goto); end.'));
end;

procedure TParserTests.TestSpecialize_NamesTheRule;
var
  Msg: string;
begin
  Msg := ParseErrorMsg(
    'program P; var L: specialize TList<Int>; begin end.');
  AssertTrue('specialize in a type names the rule, got: ' + Msg,
    Pos('''specialize'' is not needed in Blaise', Msg) >= 0);
  AssertTrue('and shows the Blaise spelling, got: ' + Msg,
    Pos('TList<...>', Msg) >= 0);
  Msg := ParseErrorMsg(
    'program P; var L: TObject; begin L := specialize TList<Int>.Create(); end.');
  AssertTrue('specialize in an expression names the rule, got: ' + Msg,
    Pos('''specialize'' is not needed in Blaise', Msg) >= 0);
  Msg := ParseErrorMsg(
    'program P; type TIntList = specialize TList<Int>; begin end.');
  AssertTrue('specialize in a type alias names the rule, got: ' + Msg,
    Pos('''specialize'' is not needed in Blaise', Msg) >= 0);
end;

procedure TParserTests.TestGeneric_NamesTheRule;
var
  Msg: string;
begin
  Msg := ParseErrorMsg(
    'program P; type generic TBox<T> = class V: T; end; begin end.');
  AssertTrue('generic before a type names the rule, got: ' + Msg,
    Pos('''generic'' is not needed in Blaise', Msg) >= 0);
  AssertTrue('and shows the Blaise spelling, got: ' + Msg,
    Pos('TBox<T> = ', Msg) >= 0);
  Msg := ParseErrorMsg(
    'program P; generic function Id<T>(X: T): T; begin Result := X; end; ' +
    'begin end.');
  AssertTrue('generic before a routine names the rule, got: ' + Msg,
    Pos('''generic'' is not needed in Blaise', Msg) >= 0);
end;

procedure TParserTests.TestVariantPart_NamesTheRule;
const
  Shapes: array[0..2] of string = (
    'program P; type TK = (kA, kB); TR = record case Kind: TK of kA: (I: Int); kB: (B: Byte); end; begin end.',
    'program P; type TR = record N: Int; case Int of 0: (I: Int); 1: (B: Byte); end; begin end.',
    'program P; type TR = packed record case Boolean of True: (A: Int); False: (B: Int); end; begin end.');
var
  I: Int;
  Msg: string;
begin
  for I := 0 to High(Shapes) do
  begin
    Msg := ParseErrorMsg(Shapes[I]);
    AssertTrue('shape ' + IntToStr(I) + ' names the rule, got: ' + Msg,
      Pos('A variant part (''case'' in a record) is not supported in Blaise', Msg) >= 0);
    AssertTrue('and the replacement, got: ' + Msg,
      Pos('a field for each kind', Msg) >= 0);
    AssertTrue('and the decision record, got: ' + Msg,
      Pos('(see ADR-0106)', Msg) >= 0);
  end;
end;

procedure TParserTests.TestWith_NamesTheRule;
const
  Shapes: array[0..4] of string = (
    'program P; var R: Int; begin with R do R := 1; end.',
    'program P; procedure F(); var A, B: Int; begin with A, B do ; end; begin end.',
    'program P; type TC = class N: Int; procedure M(); end; procedure TC.M(); begin with Self do N := 1; end; begin end.',
    'program P; var R: Int; begin if R = 0 then with R do R := 2; end.',
    'program P; var R: Int; begin begin with R.X.Y do ; end; end.');
var
  I: Int;
  Msg: string;
begin
  for I := 0 to High(Shapes) do
  begin
    Msg := ParseErrorMsg(Shapes[I]);
    AssertTrue('shape ' + IntToStr(I) + ' names the rule, got: ' + Msg,
      Pos('''with'' is not supported in Blaise', Msg) >= 0);
    AssertTrue('and the replacement, got: ' + Msg,
      Pos('name the record or object in each access', Msg) >= 0);
  end;
end;

procedure TParserTests.TestClassMember_NamesStatic;
const
  Shapes: array[0..6] of string = (
    'program P; type TC = class class function F(): Int; end; begin end.',
    'program P; type TC = class public class procedure P(); end; begin end.',
    'program P; type TC = class class var N: Int; end; begin end.',
    'program P; type TC = class private class var N: Int; end; begin end.',
    'program P; type TC = class class property N: Int read F; end; begin end.',
    'program P; type TC = class class constructor Create(); end; begin end.',
    'program P; type TR = record class function F(): Int; end; begin end.');
var
  I: Int;
  Msg: string;
begin
  for I := 0 to High(Shapes) do
  begin
    Msg := ParseErrorMsg(Shapes[I]);
    AssertTrue('shape ' + IntToStr(I) + ' names the rule, got: ' + Msg,
      Pos('is not supported in Blaise', Msg) >= 0);
    AssertTrue('shape ' + IntToStr(I) + ' names static, got: ' + Msg,
      Pos('''static''', Msg) >= 0);
  end;
end;

procedure TParserTests.TestClassMember_OutOfLineBody_NamesStatic;
var
  Msg: string;
begin
  Msg := ParseErrorMsg(
    'program P; type TC = class static function F(): Int; end; ' +
    'class function TC.F(): Int; begin Result := 1; end; begin end.');
  AssertTrue('names the rule, got: ' + Msg,
    Pos('''class function'' is not supported in Blaise', Msg) >= 0);
  AssertTrue('names static, got: ' + Msg, Pos('''static''', Msg) >= 0);
end;

procedure TParserTests.TestUntypedParam_NamesTheRule;
const
  Shapes: array[0..3] of string = (
    'program P; procedure F(var Buffer; Count: Int); begin end; begin end.',
    'program P; procedure F(const Data); begin end; begin end.',
    'program P; procedure F(out A, B); begin end; begin end.',
    'program P; type TC = class procedure M(var Buf; N: Int); end; begin end.');
var
  I: Int;
  Msg: string;
begin
  for I := 0 to High(Shapes) do
  begin
    Msg := ParseErrorMsg(Shapes[I]);
    AssertTrue('shape ' + IntToStr(I) + ' names the rule, got: ' + Msg,
      Pos('untyped parameter', Msg) >= 0);
    AssertTrue('shape ' + IntToStr(I) + ' names the typed pointer, got: ' + Msg,
      Pos('PByte', Msg) >= 0);
  end;
end;

procedure TParserTests.TestGlobalOperator_NamesClassOperator;
const
  Shapes: array[0..3] of string = (
    'program P; type TV = record X: Int; end; operator + (const A, B: TV): TV; begin end; begin end.',
    'program P; type TV = record X: Int; end; var V: TV; operator * (const A: TV; N: Int): TV; begin end; begin end.',
    'program P; operator and (const A, B: Int): Int; begin end; begin end.',
    'program P; operator := (const A: Int): string; begin end; begin end.');
var
  I: Int;
  Msg: string;
begin
  for I := 0 to High(Shapes) do
  begin
    Msg := ParseErrorMsg(Shapes[I]);
    AssertTrue('shape ' + IntToStr(I) + ' names the rule, got: ' + Msg,
      Pos('global operator is not supported in Blaise', Msg) >= 0);
    AssertTrue('shape ' + IntToStr(I) + ' names class operator, got: ' + Msg,
      Pos('class operator', Msg) >= 0);
  end;
end;

procedure TParserTests.TestOperator_AsIdentifier_StillParses;
begin
  AssertEquals('a variable named operator', '',
    ParseErrorMsg('program P; var operator: Int; begin operator := 1; ' +
      'operator := operator + 1; end.'));
  AssertEquals('a type named operator', '',
    ParseErrorMsg('program P; type operator = Int; var X: operator; begin end.'));
end;

procedure TParserTests.TestInterfaceGuid_NamesTheRule;
const
  Shapes: array[0..2] of string = (
    'program P; type IFoo = interface [''{6C0A8F0E-1B2C-4D3E-8F90-A1B2C3D4E5F6}''] procedure M(); end; begin end.',
    'program P; type IBar = interface end; IFoo = interface(IBar) [''{6C0A8F0E-1B2C-4D3E-8F90-A1B2C3D4E5F6}''] end; begin end.',
    'program P; const G = ''x''; type IFoo = interface [G] end; begin end.');
var
  I: Int;
  Msg: string;
begin
  for I := 0 to High(Shapes) do
  begin
    Msg := ParseErrorMsg(Shapes[I]);
    AssertTrue('shape ' + IntToStr(I) + ' names the rule, got: ' + Msg,
      Pos('An interface GUID is not supported in Blaise', Msg) >= 0);
    AssertTrue('shape ' + IntToStr(I) + ' names Supports, got: ' + Msg,
      Pos('Supports', Msg) >= 0);
  end;
end;

procedure TParserTests.TestClassAbstract_NamesVirtualAbstract;
const
  Shapes: array[0..2] of string = (
    'program P; type TC = class abstract procedure M(); virtual; abstract; end; begin end.',
    'program P; type TB = class end; TC = class abstract(TB) end; begin end.',
    'program P; type TC = class abstract end; begin end.');
var
  I: Int;
  Msg: string;
begin
  for I := 0 to High(Shapes) do
  begin
    Msg := ParseErrorMsg(Shapes[I]);
    AssertTrue('shape ' + IntToStr(I) + ' names the rule, got: ' + Msg,
      Pos('''class abstract'' is not supported in Blaise', Msg) >= 0);
    AssertTrue('shape ' + IntToStr(I) + ' names virtual; abstract, got: ' + Msg,
      Pos('virtual; abstract;', Msg) >= 0);
  end;
end;

procedure TParserTests.TestOldStyleObject_NamesRecordOrClass;
const
  Shapes: array[0..2] of string = (
    'program P; type TOb = object X: Int; procedure M(); end; begin end.',
    'program P; type TB = object end; TOb = object(TB) end; begin end.',
    'program P; type TOb = object private X: Int; end; begin end.');
var
  I: Int;
  Msg: string;
begin
  for I := 0 to High(Shapes) do
  begin
    Msg := ParseErrorMsg(Shapes[I]);
    AssertTrue('shape ' + IntToStr(I) + ' names the rule, got: ' + Msg,
      Pos('''object'' types are not supported in Blaise', Msg) >= 0);
    AssertTrue('shape ' + IntToStr(I) + ' names record and class, got: ' + Msg,
      (Pos('record', Msg) >= 0) and (Pos('class', Msg) >= 0));
  end;
end;

procedure TParserTests.TestAbstractAndObject_AsIdentifiers_StillParse;
begin
  AssertEquals('a field named abstract', '',
    ParseErrorMsg('program P; type TC = class abstract: Int; end; begin end.'));
  AssertEquals('fields named abstract', '',
    ParseErrorMsg('program P; type TC = class abstract, other: Int; end; begin end.'));
  AssertEquals('a type named object', '',
    ParseErrorMsg('program P; type object = Int; TOb = object; var X: TOb; begin end.'));
  AssertEquals('a method pointer of object', '',
    ParseErrorMsg('program P; type TM = procedure() of object; begin end.'));
end;

procedure TParserTests.TestClassOperator_StillParses;
begin
  AssertEquals('class operator parses', '',
    ParseErrorMsg('program P; type TV = record X: Int; ' +
      'class operator Add(const A, B: TV): TV; end; ' +
      'class operator TV.Add(const A, B: TV): TV; begin Result.X := A.X + B.X; end; ' +
      'begin end.'));
end;

procedure TParserTests.TestWith_AsIdentifier_StillParses;
begin
  AssertEquals('with is an ordinary identifier', '',
    ParseErrorMsg(
      'program P; var with: Int; ' +
      'procedure F(with: Int); begin end; ' +
      'begin with := 1; F(with); with := with + 1; end.'));
end;

procedure TParserTests.TestGenericAndSpecialize_AsIdentifiers_StillParse;
begin
  AssertEquals('generic and specialize are ordinary identifiers', '',
    ParseErrorMsg(
      'program P; type generic = Integer; var specialize: generic; ' +
      'begin specialize := 1; end.'));
end;

procedure TParserTests.TestParse_ChainPastFieldElement;
var
  Prog: TProgram;
  Fld:  TFieldAssignment;
  Sub:  TStaticSubscriptAssign;
begin
  Prog := ParseSource(
    'program P; var B, V: Int;'
    + ' begin B.O.AR[0].Y := V; B.O.A2[0][1] := V; B.O.AM[1](V) end.');
  try
    AssertTrue('A.B.Arr[I].F := V is a field assignment',
      Prog.Block.Stmts.Items[0] is TFieldAssignment);
    Fld := TFieldAssignment(Prog.Block.Stmts.Items[0]);
    AssertEquals('final field', 'Y', Fld.FieldName);
    { the index stays on the field node, as in the expression form
      (FoldFieldSubscript), so an indexed property reads alike }
    AssertTrue('on the element', (Fld.ObjExpr is TFieldAccessExpr) and
      (TFieldAccessExpr(Fld.ObjExpr).PropIndexExpr <> nil));
    AssertTrue('A.B.Grid[I][J] := V is an element write',
      Prog.Block.Stmts.Items[1] is TStaticSubscriptAssign);
    Sub := TStaticSubscriptAssign(Prog.Block.Stmts.Items[1]);
    AssertTrue('of the row the chain yields',
      (Sub.BaseExpr is TFieldAccessExpr) and
      (TFieldAccessExpr(Sub.BaseExpr).PropIndexExpr <> nil) and
      (Sub.IndexExpr <> nil));
    AssertTrue('A.B.Handlers[I](X) is a call through the element',
      Prog.Block.Stmts.Items[2] is TExprCallStmt);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_GenericCallStatement_KeepsTypeArgs;
var
  Prog: TProgram;
begin
  Prog := ParseSource(
    'program P; var A: Int;'
    + ' begin GenericProc<Int>(A, 2); Show<string, Int>(A) end.');
  try
    AssertTrue('a call statement',
      Prog.Block.Stmts.Items[0] is TProcCall);
    AssertEquals('one type argument', 'GenericProc<Int>',
      TProcCall(Prog.Block.Stmts.Items[0]).Name);
    AssertEquals('two type arguments', 'Show<string,Int>',
      TProcCall(Prog.Block.Stmts.Items[1]).Name);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_GenericClassStaticCallStatement;
var
  Prog: TProgram;
begin
  Prog := ParseSource(
    'program P;'
    + ' begin TW<Int>.Go(1); TMap<string, TList<Int>>.Reset() end.');
  try
    AssertTrue('a method call statement',
      Prog.Block.Stmts.Items[0] is TMethodCallStmt);
    AssertEquals('on the generic type', 'TW<Int>',
      TMethodCallStmt(Prog.Block.Stmts.Items[0]).ObjectName);
    AssertEquals('of its method', 'Go',
      TMethodCallStmt(Prog.Block.Stmts.Items[0]).Name);
    AssertTrue('two and nested type arguments',
      Prog.Block.Stmts.Items[1] is TMethodCallStmt);
    AssertEquals('TMap<string,TList<Int>>',
      TMethodCallStmt(Prog.Block.Stmts.Items[1]).ObjectName);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_SubscriptAfterDeref_Statements;
var
  Prog: TProgram;
  SA: TStaticSubscriptAssign;
begin
  Prog := ParseSource(
    'program P; var P1, V: Int;'
    + ' begin P1^[1] := V; P1^[0].A := V; P1^[1, 2] := V end.');
  try
    AssertTrue('P1^[1] := V is an element write',
      Prog.Block.Stmts.Items[0] is TStaticSubscriptAssign);
    SA := TStaticSubscriptAssign(Prog.Block.Stmts.Items[0]);
    AssertTrue('of the array P1 points at', SA.BaseExpr is TDerefExpr);
    AssertTrue('P1^[0].A := V is a field write',
      Prog.Block.Stmts.Items[1] is TFieldAssignment);
    AssertTrue('P1^[1, 2] := V is an element write',
      Prog.Block.Stmts.Items[2] is TStaticSubscriptAssign);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_DerefAfterSubscript_Statements;
var
  Prog: TProgram;
  SA: TStaticSubscriptAssign;
  PW: TPointerWriteStmt;
  FA: TFieldAssignment;
begin
  Prog := ParseSource(
    'program P; var Buf, Recs, V: Int;'
    + ' begin Buf[0]^[1] := V; Buf[0]^ := V; Recs[0]^.A := V end.');
  try
    AssertTrue('Buf[0]^[1] := V is an element write',
      Prog.Block.Stmts.Items[0] is TStaticSubscriptAssign);
    SA := TStaticSubscriptAssign(Prog.Block.Stmts.Items[0]);
    AssertTrue('of the array Buf[0] points at', SA.BaseExpr is TDerefExpr);
    AssertTrue('Buf[0]^ := V is a pointer write',
      Prog.Block.Stmts.Items[1] is TPointerWriteStmt);
    PW := TPointerWriteStmt(Prog.Block.Stmts.Items[1]);
    AssertTrue('through the element', PW.PtrExpr is TStringSubscriptExpr);
    AssertTrue('Recs[0]^.A := V is a field write',
      Prog.Block.Stmts.Items[2] is TFieldAssignment);
    FA := TFieldAssignment(Prog.Block.Stmts.Items[2]);
    AssertTrue('on the record Recs[0] points at', FA.ObjExpr is TDerefExpr);
  finally
    Prog.Free();
  end;
end;

procedure TParserTests.TestParse_CommaIndexAfterField_DesugarsToChain;
var
  Prog: TProgram;
  Sub:  TStaticSubscriptAssign;
  MC:   TMethodCallStmt;
  PC:   TProcCall;
  Rd:   TStringSubscriptExpr;
begin
  Prog := ParseSource(
    'program P; var R, O, V: Int;'
    + ' begin R.G[0, 1] := V; O.B.G[1, 0] := V; O.Rows[1, 2].Run();'
    + ' WriteLn(R.G[1, 1]) end.');
  try
    AssertTrue('R.G[I, J] := V is an element write',
      Prog.Block.Stmts.Items[0] is TStaticSubscriptAssign);
    Sub := TStaticSubscriptAssign(Prog.Block.Stmts.Items[0]);
    AssertTrue('of the row R.G[I]', (Sub.BaseExpr is TFieldAccessExpr) and
      (TFieldAccessExpr(Sub.BaseExpr).PropIndexExpr <> nil));
    AssertTrue('a chained base too',
      Prog.Block.Stmts.Items[1] is TStaticSubscriptAssign);
    AssertTrue('O.Rows[I, J].Run() is a call on the element',
      Prog.Block.Stmts.Items[2] is TMethodCallStmt);
    MC := TMethodCallStmt(Prog.Block.Stmts.Items[2]);
    AssertTrue('the receiver is Rows[I][J]',
      (MC.ObjExpr is TStringSubscriptExpr) and
      (TStringSubscriptExpr(MC.ObjExpr).StrExpr is TFieldAccessExpr));
    PC := TProcCall(Prog.Block.Stmts.Items[3]);
    AssertTrue('a read desugars the same way',
      TASTExpr(PC.Args.Items[0]) is TStringSubscriptExpr);
    Rd := TStringSubscriptExpr(PC.Args.Items[0]);
    AssertTrue('on R.G[I]', (Rd.StrExpr is TFieldAccessExpr) and
      (TFieldAccessExpr(Rd.StrExpr).PropIndexExpr <> nil));
  finally
    Prog.Free();
  end;
end;

initialization
  RegisterTest(TParserTests);

end.
