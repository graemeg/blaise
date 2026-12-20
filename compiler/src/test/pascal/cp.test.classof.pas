{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.classof;

{ Tests for 'class of TFoo' metaclass type support — Step 11a. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TClassOfTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
    procedure AnalyseExpectErrorMsg(const ASrc, AExpectedSubstr: string);
  published
    { M[I] := TB stores the class's typeinfo word into a metaclass array
      element (arm64 stopped with 'array element of this type') }
    procedure TestCodegen_MetaclassArrayElementStore;
    { Parser }
    procedure TestParse_ClassOf_AsAlias;
    procedure TestParse_ClassOf_VarDecl;
    procedure TestParse_ClassOf_FieldType;

    { Semantic }
    procedure TestSemantic_ClassOf_TypeIsMetaClass;
    procedure TestSemantic_ClassOf_BaseClass;
    procedure TestSemantic_AssignClassIdent_ToMetaClass;
    procedure TestSemantic_AssignDescendant_ToBaseMetaClass;
    { nil is a class reference: assignment, argument and a parameter's
      default (it was "Type mismatch in assignment: expected 'class of
      TBase' but got 'nil'") }
    procedure TestSemantic_AssignNil_ToMetaClass;
    procedure TestSemantic_RejectUnrelatedClass_ToMetaClass;
    procedure TestSemantic_RejectClassOf_Nonclass;
    procedure TestSemantic_MetaClass_AcceptedAsPointerArg;
    procedure TestSemantic_CompareTwoMetaClassValues;

    { Codegen }

    { ClassCreate builtin (Step 11e): runtime construction via a
      metaclass value.  Lowers to '_ClassCreate(Cls)' followed by a
      static call to the resolved constructor. }
    procedure TestSemantic_ClassCreate_RejectsNonMetaclassFirstArg;
    { the arguments after the class reference are checked against the
      constructor as in C.Create(...): a wrong type, a missing argument
      and an extra one are errors, and a defaulted parameter is filled in }
    procedure TestSemantic_ClassCreate_RejectsWrongArgType;
    procedure TestSemantic_ClassCreate_RejectsMissingArg;
    procedure TestSemantic_ClassCreate_RejectsExtraArg;
    procedure TestSemantic_ClassCreate_RejectsArgsForImplicitCtor;
    procedure TestSemantic_ClassCreate_AcceptsMatchingArgsAndDefaults;
    { C.Create(args) on a class reference whose class declares no
      constructor drops its arguments: an error, as for TFoo.Create(args) }
    procedure TestSemantic_MetaclassCreate_RejectsArgsForImplicitCtor;
    procedure TestSemantic_MetaclassCreateStmt_RejectsArgsForImplicitCtor;

    { Metaclass-var dispatch: C.Create() emits _ClassCreate + indirect
      ctor call via vtable, not a static call to the base Create. }
    procedure TestSemantic_MetaclassVar_Create_Accepted;

    { Bare 'C.Create' (no parens) on a metaclass variable must give the
      mandatory-parentheses diagnostic, not the misleading
      'is not a record or class' error. }
    procedure TestSemantic_MetaclassVar_BareCreate_RequiresParens;

    { Create through a class reference that is not a plain variable -- a
      field of Self, a field, an element, a call result -- in statement and
      expression position: metaclass dispatch on the receiver expression
      (all of these were rejected) }
    procedure TestSemantic_MetaclassExprReceiver_Create_Accepted;

    { TFoo.Create(args); with the result discarded: construction through
      the class-reference value TFoo (it was "not a static method") }
    procedure TestSemantic_DiscardedTypeNameCreate_IsMetaclassCtor;
    procedure TestSemantic_DiscardedTypeNameCreate_AbstractRejected;

    { a static method through a class reference -- a variable, a field, an
      element, a call result -- in statement and expression position: a
      static call on the reference's declared class }
    procedure TestSemantic_StaticMethodViaClassRef_IsStaticCall;
    procedure TestSemantic_InstanceMethodViaClassRef_Rejected;

    { a constructor called as a method on an instance re-ran it on a live
      object; only a constructor calling another one on Self is kept }
    procedure TestSemantic_CtorOnInstance_Rejected;
    procedure TestSemantic_CtorOnSelfOutsideCtor_Rejected;
    procedure TestSemantic_BareCtorOutsideCtor_Rejected;
    procedure TestSemantic_CtorChainingInCtor_Accepted;

    { ClassName and ClassType on a class reference: a type name (TB.ClassName,
      the static class) and a metaclass value -- a variable, a field, an
      element, a call result -- (C.ClassName, the dynamic class), as Delphi
      and FPC accept them (BUG-20261214-metaclass-classname: both were
      rejected, only an instance had them) }
    procedure TestSemantic_ClassNameOnClassRef_IsString;
    procedure TestSemantic_ClassTypeOnClassRef_Accepted;
    procedure TestCodegen_ClassNameOnMetaclass_ReadsTypeinfoName;
    procedure TestCodegen_ClassNameOnTypeName_ReadsTypeinfoName;
  end;

implementation

function TClassOfTests.ParseSrc(const ASrc: string): TProgram;
var L: TLexer; P: TParser;
begin
  L := TLexer.Create(ASrc);
  P := TParser.Create(L);
  try
    Result := P.Parse();
  finally
    P.Free(); L.Free();
  end;
end;

function TClassOfTests.AnalyseSrc(const ASrc: string): TProgram;
var A: TSemanticAnalyser;
begin
  Result := ParseSrc(ASrc);
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Result);
  finally
    A.Free();
  end;
end;

procedure TClassOfTests.AnalyseExpectError(const ASrc: string);
var Prog: TProgram;
begin
  try
    Prog := AnalyseSrc(ASrc);
    Prog.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do ;
  end;
end;

procedure TClassOfTests.AnalyseExpectErrorMsg(const ASrc, AExpectedSubstr: string);
var Prog: TProgram;
begin
  try
    Prog := AnalyseSrc(ASrc);
    Prog.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do
      AssertTrue('error message contains "' + AExpectedSubstr + '" (got: ' +
        E.Message + ')', Pos(AExpectedSubstr, E.Message) >= 0);
  end;
end;

{ ------------------------------------------------------------------ }
{  Parser                                                             }
{ ------------------------------------------------------------------ }

procedure TClassOfTests.TestParse_ClassOf_AsAlias;
const
  Src =
    '''
        program P;
        type
          TBase = class(TObject) end;
          TBaseClass = class of TBase;
        begin end.
        ''';
var Prog: TProgram;
begin
  Prog := ParseSrc(Src);
  try
    AssertEquals('two type decls', 2, Prog.Block.TypeDecls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestParse_ClassOf_VarDecl;
const
  Src =
    '''
        program P;
        type
          TBase = class(TObject) end;
        var C: class of TBase;
        begin end.
        ''';
var Prog: TProgram;
begin
  Prog := ParseSrc(Src);
  try
    AssertEquals('one var decl', 1, Prog.Block.Decls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestParse_ClassOf_FieldType;
const
  Src =
    '''
        program P;
        type
          TBase = class(TObject) end;
          TWrap = class(TObject)
            Cls: class of TBase;
          end;
        begin end.
        ''';
var Prog: TProgram;
begin
  Prog := ParseSrc(Src);
  try
    AssertEquals('two type decls', 2, Prog.Block.TypeDecls.Count);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{  Semantic                                                            }
{ ------------------------------------------------------------------ }

procedure TClassOfTests.TestSemantic_ClassOf_TypeIsMetaClass;
const
  Src =
    '''
        program P;
        type
          TBase = class(TObject) end;
        var C: class of TBase;
        begin end.
        ''';
var
  Prog: TProgram;
  VD:   TVarDecl;
begin
  Prog := AnalyseSrc(Src);
  try
    VD := TVarDecl(Prog.Block.Decls.Items[0]);
    AssertEquals('var type kind is tyMetaClass',
      Ord(tyMetaClass), Ord(VD.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_ClassOf_BaseClass;
const
  Src =
    '''
        program P;
        type
          TBase = class(TObject) end;
        var C: class of TBase;
        begin end.
        ''';
var
  Prog: TProgram;
  VD:   TVarDecl;
  MC:   TMetaClassTypeDesc;
begin
  Prog := AnalyseSrc(Src);
  try
    VD := TVarDecl(Prog.Block.Decls.Items[0]);
    MC := TMetaClassTypeDesc(VD.ResolvedType);
    AssertNotNull('metaclass has BaseClass', MC.BaseClass);
    AssertEquals('BaseClass is TBase', 'TBase', MC.BaseClass.Name);
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_AssignClassIdent_ToMetaClass;
const
  Src =
    '''
        program P;
        type
          TBase = class(TObject) end;
        var C: class of TBase;
        begin
          C := TBase
        end.
        ''';
var Prog: TProgram;
begin
  { Should analyse without error. }
  Prog := AnalyseSrc(Src);
  try
    AssertEquals('one stmt', 1, Prog.Block.Stmts.Count);
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_AssignDescendant_ToBaseMetaClass;
const
  Src =
    '''
        program P;
        type
          TBase    = class(TObject) end;
          TDerived = class(TBase) end;
        var C: class of TBase;
        begin
          C := TDerived
        end.
        ''';
var Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);
  try
    AssertEquals('one stmt', 1, Prog.Block.Stmts.Count);
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_AssignNil_ToMetaClass;
const
  Src =
    '''
        program P;
        type
          TBase = class(TObject) end;
          TBaseClass = class of TBase;
        var C: TBaseClass;
        procedure Take(AC: TBaseClass = nil);
        begin
        end;
        begin
          C := nil;
          Take(nil);
          Take()
        end.
        ''';
var Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);
  try
    AssertEquals('three stmts', 3, Prog.Block.Stmts.Count);
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_RejectUnrelatedClass_ToMetaClass;
const
  Src =
    '''
        program P;
        type
          TBase  = class(TObject) end;
          TOther = class(TObject) end;
        var C: class of TBase;
        begin
          C := TOther
        end.
        ''';
begin
  AnalyseExpectError(Src);
end;

procedure TClassOfTests.TestSemantic_RejectClassOf_Nonclass;
const
  Src =
    '''
        program P;
        type
          TInt = class of Int;
        begin end.
        ''';
begin
  AnalyseExpectError(Src);
end;

procedure TClassOfTests.TestSemantic_MetaClass_AcceptedAsPointerArg;
const
  Src =
    '''
        program P;
        type
          TBase = class(TObject) end;
        procedure Take(const P: Pointer);
        begin end;
        begin
          Take(TBase)
        end.
        ''';
var Prog: TProgram;
begin
  { A metaclass-typed value passes through an untyped Pointer arg. }
  Prog := AnalyseSrc(Src);
  try
    AssertEquals('one stmt', 1, Prog.Block.Stmts.Count);
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_CompareTwoMetaClassValues;
const
  Src =
    '''
        program P;
        type
          TBase    = class(TObject) end;
          TDerived = class(TBase) end;
        var B: Boolean;
        begin
          B := TBase = TDerived
        end.
        ''';
var Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);
  try
    AssertEquals('one stmt', 1, Prog.Block.Stmts.Count);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ ClassCreate builtin                                                  }
{ ------------------------------------------------------------------ }

procedure TClassOfTests.TestSemantic_ClassCreate_RejectsNonMetaclassFirstArg;
begin
  AnalyseExpectError(
    '''
        program P;
        type TFoo = class(TObject) end;
        var F: TFoo;
        begin
          F := ClassCreate(F)
        end.
        '''
  );
end;

procedure TClassOfTests.TestSemantic_ClassCreate_RejectsWrongArgType;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class(TObject)
            constructor Create(N: Int);
          end;
          TFooClass = class of TFoo;
        constructor TFoo.Create(N: Int); begin end;
        var C: TFooClass; F: TFoo;
        begin
          C := TFoo;
          F := ClassCreate(C, 'text')
        end.
        '''
  );
end;

procedure TClassOfTests.TestSemantic_ClassCreate_RejectsMissingArg;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class(TObject)
            constructor Create(N: Int);
          end;
          TFooClass = class of TFoo;
        constructor TFoo.Create(N: Int); begin end;
        var C: TFooClass; F: TFoo;
        begin
          C := TFoo;
          F := ClassCreate(C)
        end.
        '''
  );
end;

procedure TClassOfTests.TestSemantic_ClassCreate_RejectsExtraArg;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class(TObject)
            constructor Create(N: Int);
          end;
          TFooClass = class of TFoo;
        constructor TFoo.Create(N: Int); begin end;
        var C: TFooClass; F: TFoo;
        begin
          C := TFoo;
          F := ClassCreate(C, 1, 2)
        end.
        '''
  );
end;

procedure TClassOfTests.TestSemantic_ClassCreate_RejectsArgsForImplicitCtor;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class(TObject) end;
          TFooClass = class of TFoo;
        var C: TFooClass; F: TFoo;
        begin
          C := TFoo;
          F := ClassCreate(C, 1)
        end.
        '''
  );
end;

procedure TClassOfTests.TestSemantic_ClassCreate_AcceptsMatchingArgsAndDefaults;
var Prog: TProgram;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TFoo = class(TObject)
            constructor Create(N: Int; const S: string = 'd');
          end;
          TFooClass = class of TFoo;
        constructor TFoo.Create(N: Int; const S: string); begin end;
        var C: TFooClass; F: TFoo;
        begin
          C := TFoo;
          F := ClassCreate(C, 1);
          F := ClassCreate(C, 1, 'x')
        end.
        ''');
  Prog.Free();
end;

procedure TClassOfTests.TestSemantic_MetaclassCreate_RejectsArgsForImplicitCtor;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class(TObject) end;
          TFooClass = class of TFoo;
        var C: TFooClass; F: TFoo;
        begin
          C := TFoo;
          F := C.Create(1)
        end.
        '''
  );
end;

procedure TClassOfTests.TestSemantic_MetaclassCreateStmt_RejectsArgsForImplicitCtor;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class(TObject) end;
          TFooClass = class of TFoo;
        var C: TFooClass;
        begin
          C := TFoo;
          C.Create(1)
        end.
        '''
  );
end;

{ ---------- Metaclass-var C.Create() dispatch tests ---------- }

procedure TClassOfTests.TestSemantic_MetaclassVar_Create_Accepted;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        constructor Create;
      end;
    constructor TFoo.Create; begin end;
    var C: class of TFoo; F: TFoo;
    begin
      C := TFoo;
      F := C.Create()
    end.
    ''';
begin
  AnalyseSrc(Src);
end;

procedure TClassOfTests.TestSemantic_MetaclassExprReceiver_Create_Accepted;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        constructor Create(N: Int);
      end;
      TFooClass = class of TFoo;
      THolder = class
        FCls: TFooClass;
        procedure Run();
      end;
    constructor TFoo.Create(N: Int); begin end;
    function GetCls(): TFooClass; begin Result := TFoo end;
    procedure THolder.Run();
    var F: TFoo;
    begin
      FCls.Create(1);
      F := FCls.Create(2)
    end;
    var H: THolder; A: array of TFooClass; F: TFoo;
    begin
      H.FCls.Create(3);
      A[0].Create(4);
      GetCls().Create(5);
      F := H.FCls.Create(6);
      F := A[0].Create(7);
      F := GetCls().Create(8)
    end.
    ''';
var
  Prog: TProgram;
  I: Int;
  S: TMethodCallStmt;
  E: TMethodCallExpr;
begin
  Prog := AnalyseSrc(Src);
  try
    for I := 0 to 2 do
    begin
      S := TMethodCallStmt(Prog.Block.Stmts.Items[I]);
      AssertTrue('statement ' + IntToStr(I) + ' dispatches on the receiver',
        S.IsConstructorCall and S.IsMetaclassDispatch and (S.ObjExpr <> nil));
    end;
    for I := 3 to 5 do
    begin
      E := TMethodCallExpr(TAssignment(Prog.Block.Stmts.Items[I]).Expr);
      AssertTrue('expression ' + IntToStr(I) + ' dispatches on the receiver',
        E.IsConstructorCall and E.IsMetaclassDispatch and (E.ObjExpr <> nil));
    end;
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_DiscardedTypeNameCreate_IsMetaclassCtor;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        constructor Create(N: Int);
      end;
      TBar = class(TObject) end;
    constructor TFoo.Create(N: Int); begin end;
    begin
      TFoo.Create(1);
      TBar.Create()
    end.
    ''';
var
  Prog: TProgram;
  I: Int;
  S: TMethodCallStmt;
begin
  Prog := AnalyseSrc(Src);
  try
    for I := 0 to 1 do
    begin
      S := TMethodCallStmt(Prog.Block.Stmts.Items[I]);
      AssertTrue('statement ' + IntToStr(I) + ' constructs through the class',
        S.IsConstructorCall and S.IsMetaclassDispatch and (S.ObjExpr <> nil));
    end;
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_DiscardedTypeNameCreate_AbstractRejected;
const Src = '''
    program P;
    type
      TShape = class(TObject)
        function Area(): Int; virtual; abstract;
      end;
    begin
      TShape.Create()
    end.
    ''';
begin
  AnalyseExpectErrorMsg(Src, 'Cannot instantiate abstract class');
end;

procedure TClassOfTests.TestSemantic_StaticMethodViaClassRef_IsStaticCall;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        static function Make(N: Int): Int;
        static procedure Note();
      end;
      TFooClass = class of TFoo;
      THolder = class
        FCls: TFooClass;
        procedure Run();
      end;
    static function TFoo.Make(N: Int): Int; begin Result := N end;
    static procedure TFoo.Note(); begin end;
    function GetCls(): TFooClass; begin Result := TFoo end;
    procedure THolder.Run();
    var N: Int;
    begin
      FCls.Note();
      N := FCls.Make(1)
    end;
    var C: TFooClass; A: array of TFooClass; H: THolder; N: Int;
    begin
      C.Note();
      A[0].Note();
      GetCls().Note();
      H.FCls.Note();
      N := C.Make(1);
      N := A[0].Make(2);
      N := GetCls().Make(3);
      N := H.FCls.Make(4)
    end.
    ''';
var
  Prog: TProgram;
  I: Int;
  S: TMethodCallStmt;
  E: TMethodCallExpr;
begin
  Prog := AnalyseSrc(Src);
  try
    for I := 0 to 3 do
    begin
      S := TMethodCallStmt(Prog.Block.Stmts.Items[I]);
      AssertTrue('statement ' + IntToStr(I) + ' is a static call',
        S.IsStaticCall and not S.IsMetaclassDispatch);
    end;
    for I := 4 to 7 do
    begin
      E := TMethodCallExpr(TAssignment(Prog.Block.Stmts.Items[I]).Expr);
      AssertTrue('expression ' + IntToStr(I) + ' is a static call',
        E.IsStaticCall and not E.IsMetaclassDispatch);
    end;
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_InstanceMethodViaClassRef_Rejected;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        procedure Show();
      end;
      TFooClass = class of TFoo;
    procedure TFoo.Show(); begin end;
    var C: TFooClass;
    begin
      C := TFoo;
      C.Show()
    end.
    ''';
begin
  AnalyseExpectErrorMsg(Src, 'only constructors and static methods');
end;

procedure TClassOfTests.TestSemantic_CtorOnInstance_Rejected;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        constructor Create(N: Int);
      end;
    constructor TFoo.Create(N: Int); begin end;
    var F: TFoo;
    begin
      F := TFoo.Create(1);
      F.Create(2)
    end.
    ''';
begin
  AnalyseExpectErrorMsg(Src, 'called on an instance');
end;

procedure TClassOfTests.TestSemantic_CtorOnSelfOutsideCtor_Rejected;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        constructor Create(N: Int);
        procedure Reset();
      end;
    constructor TFoo.Create(N: Int); begin end;
    procedure TFoo.Reset(); begin Self.Create(0) end;
    begin
    end.
    ''';
begin
  AnalyseExpectErrorMsg(Src, 'called on an instance');
end;

procedure TClassOfTests.TestSemantic_BareCtorOutsideCtor_Rejected;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        constructor Create(N: Int);
        procedure Reset();
      end;
    constructor TFoo.Create(N: Int); begin end;
    procedure TFoo.Reset(); begin Create(0) end;
    begin
    end.
    ''';
begin
  AnalyseExpectErrorMsg(Src, 'called on an instance');
end;

procedure TClassOfTests.TestSemantic_CtorChainingInCtor_Accepted;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        X: Int;
        constructor Create(N: Int); overload;
        constructor Create(); overload;
        constructor CreateTwo();
      end;
    constructor TFoo.Create(N: Int); begin X := N end;
    constructor TFoo.Create(); begin Self.Create(5) end;
    constructor TFoo.CreateTwo(); begin Create(7) end;
    begin
    end.
    ''';
begin
  AnalyseSrc(Src).Free();
end;

procedure TClassOfTests.TestSemantic_MetaclassVar_BareCreate_RequiresParens;
const Src = '''
    program P;
    type
      TFoo = class(TObject)
        constructor Create;
      end;
    constructor TFoo.Create; begin end;
    var C: class of TFoo; F: TFoo;
    begin
      C := TFoo;
      F := C.Create
    end.
    ''';
begin
  AnalyseExpectErrorMsg(Src, 'requires () for a call');
end;

procedure TClassOfTests.TestCodegen_MetaclassArrayElementStore;
const
  Src = '''
      program P;
      type
        TA = class end;
        TB = class(TA) end;
        TAC = class of TA;
      var M: array[0..1] of TAC;
      begin
        M[1] := TB
      end.
      ''';
begin
  AssertEquals('the typeinfo word is stored', '',
    AsmMissing(Src, 'leaq typeinfo_TB(%rip)', 'adrp x0, _typeinfo_TB@PAGE'));
end;

procedure TClassOfTests.TestSemantic_ClassNameOnClassRef_IsString;
const Src = '''
    program P;
    type
      TA = class end;
      TB = class(TA) end;
      TAClass = class of TA;
      THolder = class
        Cls: TAClass;
      end;
    var
      C: TAClass;
      H: THolder;
      M: array[0..1] of TAClass;
      S: string;
    function Pick(): TAClass;
    begin
      Result := TB
    end;
    procedure Show(AC: TAClass; var AV: TAClass; const AK: TAClass);
    begin
      S := AC.ClassName + AV.ClassName + AK.ClassName
    end;
    begin
      C := TB;
      S := TB.ClassName;
      S := C.ClassName;
      H := THolder.Create();
      H.Cls := TB;
      S := H.Cls.ClassName;
      M[0] := TA;
      S := M[0].ClassName;
      S := Pick().ClassName;
      Show(C, C, C)
    end.
    ''';
var
  Prog: TProgram;
  Asg: TAssignment;
begin
  Prog := Analyse(Src);
  try
    Asg := TAssignment(Prog.Block.Stmts[1]);
    AssertTrue('TB.ClassName is a string',
      Asg.Expr.ResolvedType.Kind = tyString);
    Asg := TAssignment(Prog.Block.Stmts[2]);
    AssertTrue('C.ClassName is a string',
      Asg.Expr.ResolvedType.Kind = tyString);
  finally
    Prog.Free();
  end;
end;

procedure TClassOfTests.TestSemantic_ClassTypeOnClassRef_Accepted;
const Src = '''
    program P;
    type
      TA = class end;
      TB = class(TA) end;
      TAClass = class of TA;
    var
      C: TAClass;
      B: Boolean;
    begin
      C := TB;
      B := C.ClassType = TB;
      B := TB.ClassType = C
    end.
    ''';
begin
  AssertEquals('accepted', '', SemanticError(Src));
end;

procedure TClassOfTests.TestCodegen_ClassNameOnMetaclass_ReadsTypeinfoName;
const
  Src = '''
      program P;
      type
        TA = class end;
        TB = class(TA) end;
        TAC = class of TA;
      var
        C: TAC;
        S: string;
      begin
        C := TB;
        S := C.ClassName
      end.
      ''';
begin
  { the class reference IS the typeinfo pointer: the name is read at +16
    straight from it, with no instance -> vtable -> typeinfo walk }
  AssertEquals('name read from the reference', '',
    AsmMissing(Src,
      'movq C(%rip), %rax' + #10#9 + 'movq 16(%rax), %rax',
      'ldr x0, [x9, _g_C@PAGEOFF]' + #10#9 + 'ldr x0, [x0, #16]'));
end;

procedure TClassOfTests.TestCodegen_ClassNameOnTypeName_ReadsTypeinfoName;
const
  Src = '''
      program P;
      type
        TA = class end;
        TB = class(TA) end;
      var
        S: string;
      begin
        S := TB.ClassName
      end.
      ''';
begin
  AssertEquals('name read from the class typeinfo', '',
    AsmMissing(Src,
      'leaq typeinfo_TB(%rip), %rax' + #10#9 + 'movq 16(%rax), %rax',
      'add x0, x0, _typeinfo_TB@PAGEOFF' + #10#9 + 'ldr x0, [x0, #16]'));
end;

initialization
  RegisterTest(TClassOfTests);
end.
