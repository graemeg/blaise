{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.classes;

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TClassTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
  published
    { ------------------------------------------------------------------ }
    { Lexer                                                                }
    { ------------------------------------------------------------------ }
    procedure TestLexer_Class_Keyword;

    { ------------------------------------------------------------------ }
    { Parser                                                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_ClassSection_Exists;
    procedure TestParse_ClassType_Name;
    procedure TestParse_ClassType_SingleField;
    procedure TestParse_ClassType_MultipleFields;
    procedure TestParse_ClassType_WithParent;
    procedure TestParse_ClassVar;
    procedure TestParse_ClassConstructorCall;
    procedure TestParse_ClassFieldAssignment;
    { Nested type declarations (GH #175 Stage 1) — a `type` section inside a
      class body.  The member loop had no tkType arm, so the whole form was a
      parse error ("Expected 'end' in class definition"). }
    procedure TestParse_ClassNestedType_Record;
    procedure TestParse_ClassNestedType_KeepsOuterMembers;
    procedure TestParse_ClassNestedType_Multiple;
    procedure TestParse_ClassNestedType_Enum;
    procedure TestParse_ClassNestedType_Subrange;
    procedure TestParse_ClassNestedType_TakesSectionVisibility;
    procedure TestParse_ClassNestedType_DefaultVisibilityIsPublic;

    { ------------------------------------------------------------------ }
    { Semantic                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_ClassType_Registered;
    procedure TestSemantic_ClassType_IsClass;
    procedure TestSemantic_ClassVar_HasClassType;
    procedure TestSemantic_Constructor_TypeIsClass;
    procedure TestSemantic_ClassFieldAssign_OK;
    procedure TestSemantic_ClassFieldAssign_TypeMismatch_RaisesError;
    procedure TestSemantic_ClassFieldAccess_TypeIsFieldType;
    procedure TestSemantic_ClassFieldAccess_UnknownField_RaisesError;
    { A type-qualified name must be checked against its QUALIFIER, not merely
      resolved by its tail.  BUG-20260921-qualified-type-binds-unrelated-tail:
      `TOuter.TInner` where TOuter declares no TInner silently bound an
      unrelated top-level TInner — across unit boundaries — and ran with it. }
    procedure TestSemantic_QualifiedType_UnknownMember_DoesNotBindTail;
    { Nested type declarations (GH #175 Stage 3) — semantic.  A nested type is
      registered under its QUALIFIED name only (TOuter.TInner), so the
      enclosing type acts as a namespace and the bare name does not leak. }
    procedure TestSemantic_ClassNestedType_QualifiedVarDecl_OK;
    procedure TestSemantic_ClassNestedType_AsOwnFieldType_OK;
    procedure TestSemantic_ClassNestedType_ReferencesEnclosingClass_OK;
    procedure TestSemantic_ClassNestedType_UnknownFieldType_Rejected;
    procedure TestSemantic_ClassNestedType_MutualReference_OK;
    procedure TestSemantic_NestedAlias_ToLaterSibling_OK;
    procedure TestSemantic_ClassNestedType_SameNameInTwoClasses_OK;
    procedure TestSemantic_ClassNestedType_BareFromOwnMethod_OK;
    procedure TestSemantic_ClassNestedType_BareFromDescendantMethod_OK;
    procedure TestSemantic_ClassNestedType_BareFromProgramBody_Rejected;
    procedure TestSemantic_ClassNestedSubrange_AsCtorParam_OK;
    procedure TestSemantic_NestedInsideNested_Rejected;
    procedure TestSemantic_NestedTypeInGenericClass_Rejected;

    { ------------------------------------------------------------------ }
    { Code generation                                                      }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Separate method implementations                                      }
    { ------------------------------------------------------------------ }
    procedure TestParse_SeparateImpl_ForwardDeclNoBody;
    procedure TestParse_SeparateImpl_QualifiedName;
    procedure TestSemantic_SeparateImpl_OK;
    procedure TestSemantic_MethodBody_AccessesProgramGlobal;
    procedure TestSemantic_MethodDeclaredNotImplemented_RaisesError;
    procedure TestSemantic_AbstractMethod_NoImpl_OK;
    procedure TestSemantic_ExternalMethod_NoImpl_OK;

    { ------------------------------------------------------------------ }
    { Forward class declarations  (TFoo = class;)                          }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_ForwardClass_CompletedByFullDecl;
    procedure TestSemantic_ForwardClass_MutualReference;
    procedure TestSemantic_ForwardClass_Unresolved_RaisesError;
    procedure TestSemantic_ForwardClass_DoubleForward_RaisesError;

    { ------------------------------------------------------------------ }
    { Free built-in                                                        }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Free_OK;
    { TC(X).Free() frees X itself: the cast is stripped so the release also
      nils X's slot (a variable, a field or an element), as X.Free() does }
    procedure TestSemantic_FreeThroughCast_TargetsTheOperand;
    { a statement may start with a parenthesised receiver: a call on it, an
      element write through an array field of it, and (X as T).Free(),
      which frees X itself as TC(X).Free() does }
    procedure TestParse_ParenReceiverStmt_CallAndElemWrite;
    { a statement chain that goes on past an indexed property -- a call on
      H.Items[0], a field write through it, the same one link further
      down -- keeps the index on the property, as the expression form does
      (it was rejected: "requires an index expression"); a Grid[I][J] write
      keeps both indices }
    procedure TestParse_IndexedPropertyChainStmt_KeepsIndex;
    { GH #215: an implementation must repeat its declaration's parameter
      types and modes and its result -- for a class or record method, a
      constructor, a forward routine, a generic class method and a generic
      method (the Delphi form omitting the list is rejected too); parameter
      names may differ and a result alias is the same type.  Overloaded
      methods in a generic type get a clear "not supported yet". }
    procedure TestSemantic_ImplMustMatchDeclaration;
    procedure TestSemantic_ImplMustRepeatParameterNames;
    { an except handler, an attribute use and a getter call carry the class
      descriptor they resolved to, so codegen never re-resolves the name
      (a program type would capture a used unit's namesake) }
    procedure TestSemantic_TypeRefs_CarryDescriptors;

    { ------------------------------------------------------------------ }
    { ARC on class variables and fields                                    }
    { ------------------------------------------------------------------ }
    { Regression — a class with an overloaded Destroy emits the
      destructor as '<Class>_Destroy$...' (mangled).  The field-cleanup
      helper must call that mangled name; the bare '<Class>_Destroy'
      label is never emitted in that case, so a hard-coded call would
      leave the binary with an undefined-symbol link error. }

    { ------------------------------------------------------------------ }
    { vtable initialisation                                                }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { ARC on method string parameters                                      }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { 0-based string semantic analysis                                     }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_ConstructorPrefix_CreateFmt;
    procedure TestSemantic_PointerTypeAlias;
    procedure TestSemantic_MetaclassAlias;
    { A scalar member const is typed and folded exactly like a unit-level
      one: float, Single, Boolean, folded expression, Int64 by magnitude.
      Every kind but integer and string used to type as Integer with the
      value 0 (a float read 0.0, KSum read 0). }
    procedure TestSemantic_ClassConst_TypedLikeGlobalConst;
    { `const` on a property's index parameter, as in Delphi and FPC
      (Values[const Name: string]), was a parse error. }
    procedure TestParse_Property_ConstIndexParam;
    { A constructor is what is DECLARED `constructor`, whatever its name:
      a static factory named Create* is a plain static call, and
      `constructor Init` is constructed through its type
      (BUG-20261015-ctor-identified-by-name). }
    procedure TestSemantic_CtorIdentity_ByKeyword;
    { a class, or a record with methods, declared inside a routine: a clean
      error -- their method bodies were never emitted, so the program
      failed to link }
    procedure TestSemantic_LocalTypeWithMethods_Rejected;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TClassTests.ParseSrc(const ASrc: string): TProgram;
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

function TClassTests.AnalyseSrc(const ASrc: string): TProgram;
var
  A: TSemanticAnalyser;
begin
  Result := ParseSrc(ASrc);
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Result);
  finally
    A.Free();
  end;
end;

procedure TClassTests.AnalyseExpectError(const ASrc: string);
var
  Prog: TProgram;
begin
  try
    Prog := AnalyseSrc(ASrc);
    Prog.Free();
    Fail('Expected ESemanticError');
  except
    on E: ESemanticError do ; { expected }
  end;
end;

{ ------------------------------------------------------------------ }
{ Lexer                                                               }
{ ------------------------------------------------------------------ }

procedure TClassTests.TestLexer_Class_Keyword;
var
  L: TLexer;
  T: TToken;
begin
  L := TLexer.Create('class');
  try
    T := L.Next();
    AssertEquals('class token', Ord(tkClass), Ord(T.Kind));
  finally
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Parser                                                              }
{ ------------------------------------------------------------------ }

const
  SrcSimpleClass =
    '''
        program P;
        type
          TFoo = class
            X: Int32;
          end;
        begin end.
        ''';

procedure TClassTests.TestParse_ClassSection_Exists;
var
  Prog: TProgram;
begin
  Prog := ParseSrc(SrcSimpleClass);
  try
    AssertEquals('1 type decl', 1, Prog.Block.TypeDecls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassType_Name;
var
  Prog: TProgram;
  TD:   TTypeDecl;
begin
  Prog := ParseSrc(SrcSimpleClass);
  try
    TD := TTypeDecl(Prog.Block.TypeDecls[0]);
    AssertEquals('Type name', 'TFoo', TD.Name);
    AssertTrue('Is TClassTypeDef', TD.Def is TClassTypeDef);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassType_SingleField;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  Fld:  TFieldDecl;
begin
  Prog := ParseSrc(SrcSimpleClass);
  try
    CD  := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('1 field', 1, CD.Fields.Count);
    Fld := TFieldDecl(CD.Fields[0]);
    AssertEquals('Field name', 'X', Fld.Names[0]);
    AssertEquals('Field type', 'Int32', Fld.TypeName);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{  Nested type declarations — GH #175 Stage 1 (parser)                 }
{ ------------------------------------------------------------------ }

procedure TClassTests.TestParse_ClassNestedType_Record;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  NTD:  TTypeDecl;
begin
  Prog := ParseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TInner = record
            F: Int;
          end;
      end;
    begin end.
    ''');
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('1 nested type', 1, CD.NestedTypeDecls.Count);
    NTD := TTypeDecl(CD.NestedTypeDecls[0]);
    AssertEquals('nested type name', 'TInner', NTD.Name);
    AssertTrue('nested def is a record', NTD.Def is TRecordTypeDef);
    AssertEquals('nested record has 1 field', 1,
      TRecordTypeDef(NTD.Def).Fields.Count);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassNestedType_KeepsOuterMembers;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  { The nested section must not swallow the members that follow it — the
    member loop has to resume normally after the nested type's `end;`. }
  Prog := ParseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TInner = record
            F: Int;
          end;
        FCount: Int;
        procedure Go;
      end;
    begin end.
    ''');
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('1 nested type', 1, CD.NestedTypeDecls.Count);
    AssertEquals('outer field survived', 1, CD.Fields.Count);
    AssertEquals('outer field name', 'FCount',
      TFieldDecl(CD.Fields[0]).Names[0]);
    AssertEquals('outer method survived', 1, CD.Methods.Count);
    AssertEquals('outer method name', 'Go',
      TMethodDecl(CD.Methods[0]).Name);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassNestedType_Multiple;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  { One `type` section may declare several types, and a class body may carry
    more than one such section. }
  Prog := ParseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TA = record
            X: Int;
          end;
          TB = record
            Y: Int;
          end;
        FMid: Int;
        type
          TC = record
            Z: Int;
          end;
      end;
    begin end.
    ''');
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('3 nested types', 3, CD.NestedTypeDecls.Count);
    AssertEquals('first', 'TA', TTypeDecl(CD.NestedTypeDecls[0]).Name);
    AssertEquals('second', 'TB', TTypeDecl(CD.NestedTypeDecls[1]).Name);
    AssertEquals('third', 'TC', TTypeDecl(CD.NestedTypeDecls[2]).Name);
    AssertEquals('field between sections survived', 1, CD.Fields.Count);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassNestedType_Enum;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  NTD:  TTypeDecl;
begin
  { A nested type is any type form, not only a record. }
  Prog := ParseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TMode = (mIdle, mBusy);
      end;
    begin end.
    ''');
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('1 nested type', 1, CD.NestedTypeDecls.Count);
    NTD := TTypeDecl(CD.NestedTypeDecls[0]);
    AssertEquals('nested type name', 'TMode', NTD.Name);
    AssertTrue('nested def is an enum', NTD.Def is TEnumTypeDef);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassNestedType_Subrange;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  NTD:  TTypeDecl;
begin
  { The shape GH #175's reporter actually wanted: a nested subrange used to
    constrain a constructor parameter.  A subrange parses as a TTypeAliasDef
    with IsSubrange set, not a type form of its own. }
  Prog := ParseSrc(
    '''
    program P;
    type
      TCl = class
        type
          TParm = 1..5;
        constructor Create(AParam: TParm);
      end;
    constructor TCl.Create(AParam: TParm);
    begin end;
    begin end.
    ''');
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('1 nested type', 1, CD.NestedTypeDecls.Count);
    NTD := TTypeDecl(CD.NestedTypeDecls[0]);
    AssertEquals('nested type name', 'TParm', NTD.Name);
    AssertTrue('nested def is an alias', NTD.Def is TTypeAliasDef);
    AssertTrue('alias is a subrange', TTypeAliasDef(NTD.Def).IsSubrange);
    AssertEquals('subrange low', 1, TTypeAliasDef(NTD.Def).SubrangeLow);
    AssertEquals('subrange high', 5, TTypeAliasDef(NTD.Def).SubrangeHigh);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassNestedType_TakesSectionVisibility;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  { A nested type obeys the visibility section it sits in, exactly as a field
    or a const does.  The parser must stamp it, or semantic cannot enforce it
    (the same gap that left const visibility unenforced until Stage 0). }
  Prog := ParseSrc(
    '''
    program P;
    type
      TOuter = class
      strict private
        type
          THidden = record
            F: Int;
          end;
      public
        type
          TShown = record
            G: Int;
          end;
      end;
    begin end.
    ''');
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('2 nested types', 2, CD.NestedTypeDecls.Count);
    AssertTrue('THidden is strict private',
      TTypeDecl(CD.NestedTypeDecls[0]).Visibility = mvStrictPrivate);
    AssertTrue('TShown is public',
      TTypeDecl(CD.NestedTypeDecls[1]).Visibility = mvPublic);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassNestedType_DefaultVisibilityIsPublic;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  Prog := ParseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TInner = record
            F: Int;
          end;
      end;
    begin end.
    ''');
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertTrue('default section is public',
      TTypeDecl(CD.NestedTypeDecls[0]).Visibility = mvPublic);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassType_MultipleFields;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TPerson = class
            Name: string;
            Age: Int;
          end;
        begin end.
        ''');
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('2 fields', 2, CD.Fields.Count);
    AssertEquals('First field', 'Name', TFieldDecl(CD.Fields[0]).Names[0]);
    AssertEquals('Second field', 'Age',  TFieldDecl(CD.Fields[1]).Names[0]);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassType_WithParent;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TAnimal = class
            Name: string;
          end;
          TDog = class(TAnimal)
            Breed: string;
          end;
        begin end.
        ''');
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[1]).Def);
    AssertEquals('Parent class', 'TAnimal', CD.ParentName);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassVar;
var
  Prog: TProgram;
  Decl: TVarDecl;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo;
        begin end.
        ''');
  try
    Decl := TVarDecl(Prog.Block.Decls[0]);
    AssertEquals('Var name', 'F', Decl.Names[0]);
    AssertEquals('Var type', 'TFoo', Decl.TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassConstructorCall;
var
  Prog:   TProgram;
  Assign: TAssignment;
  Expr:   TFieldAccessExpr;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo;
        begin
          F := TFoo.Create()
        end.
        ''');
  try
    Assign := TAssignment(Prog.Block.Stmts[0]);
    AssertEquals('Assigns to F', 'F', Assign.Name);
    AssertTrue('Expr is TMethodCallExpr', Assign.Expr is TMethodCallExpr);
    AssertEquals('Type name', 'TFoo',   TMethodCallExpr(Assign.Expr).ObjectName);
    AssertEquals('Method',    'Create', TMethodCallExpr(Assign.Expr).Name);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ClassFieldAssignment;
var
  Prog: TProgram;
  Stmt: TFieldAssignment;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo;
        begin
          F.X := 99
        end.
        ''');
  try
    Stmt := TFieldAssignment(Prog.Block.Stmts[0]);
    AssertEquals('Record var',  'F',  Stmt.RecordName);
    AssertEquals('Field name',  'X',  Stmt.FieldName);
    AssertTrue('Expr is TIntLiteral', Stmt.Expr is TIntLiteral);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic                                                            }
{ ------------------------------------------------------------------ }

procedure TClassTests.TestSemantic_ClassType_Registered;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(SrcSimpleClass);
  try
    AssertNotNull('TFoo in symbol table',
      Prog.SymbolTable.FindType('TFoo'));
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_ClassType_IsClass;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(SrcSimpleClass);
  try
    AssertEquals('TFoo is tyClass',
      Ord(tyClass),
      Ord(Prog.SymbolTable.FindType('TFoo').Kind));
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_ClassVar_HasClassType;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo;
        begin end.
        ''');
  try
    AssertEquals('F is tyClass',
      Ord(tyClass),
      Ord(TVarDecl(Prog.Block.Decls[0]).ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_Constructor_TypeIsClass;
var
  Prog:   TProgram;
  Assign: TAssignment;
  MC:     TMethodCallExpr;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo;
        begin
          F := TFoo.Create()
        end.
        ''');
  try
    Assign := TAssignment(Prog.Block.Stmts[0]);
    MC     := TMethodCallExpr(Assign.Expr);
    AssertTrue('IsConstructorCall', MC.IsConstructorCall);
    AssertEquals('ResolvedType is tyClass',
      Ord(tyClass), Ord(MC.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_ClassFieldAssign_OK;
begin
  AnalyseSrc(
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo;
        begin
          F.X := 42
        end.
        '''
  ).Free();
end;

procedure TClassTests.TestSemantic_ClassFieldAssign_TypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo;
        begin
          F.X := 'hello'
        end.
        ''');
end;

procedure TClassTests.TestSemantic_ClassFieldAccess_TypeIsFieldType;
var
  Prog:   TProgram;
  Access: TFieldAccessExpr;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TFoo = class
            X: Int32;
          end;
        var F: TFoo; N: Int32;
        begin
          N := F.X
        end.
        ''');
  try
    Access := TFieldAccessExpr(TAssignment(Prog.Block.Stmts[0]).Expr);
    AssertTrue('IsClassAccess', Access.IsClassAccess);
    AssertEquals('Field access type',
      Ord(tyInteger), Ord(Access.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_QualifiedType_UnknownMember_DoesNotBindTail;
begin
  { TOuter declares no TInner, so TOuter.TInner names nothing and must be
    rejected.  Before the fix this compiled AND RAN, bound to the unrelated
    top-level TInner, because every tail-stripper on the resolution path
    (ResolveQualified's flat fallback, TSymbolTable.FindType, and
    FindTypeOrInstantiate's trailing dotted retry) resolved by the final
    component alone.  A unit qualifier is informational by design; a TYPE
    qualifier is authoritative. }
  AnalyseExpectError(
    '''
    program P;
    type
      TInner = record
        Global: Int;
      end;
      TOuter = class
        F: Int;
      end;
    var v: TOuter.TInner;
    begin end.
    ''');
end;

{ ------------------------------------------------------------------ }
{  Nested type declarations — GH #175 Stage 3 (semantic)               }
{ ------------------------------------------------------------------ }

procedure TClassTests.TestSemantic_ClassNestedType_QualifiedVarDecl_OK;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TInner = record
            F: Int;
          end;
      end;
    var v: TOuter.TInner;
    begin
      v.F := 1
    end.
    ''');
  Prog.Free();
end;

procedure TClassTests.TestSemantic_ClassNestedType_AsOwnFieldType_OK;
var
  Prog: TProgram;
begin
  { Ordering proof: the nested type must be registered BEFORE the enclosing
    type's own fields are resolved. }
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TInner = record
            F: Int;
          end;
        Data: TInner;
      end;
    begin end.
    ''');
  Prog.Free();
end;

procedure TClassTests.TestSemantic_ClassNestedType_ReferencesEnclosingClass_OK;
var
  Prog: TProgram;
begin
  { The enclosing class's (empty) descriptor exists from pass 1, so a nested
    type may hold a reference back to it.

    The back-reference is USED from the program body, not merely declared.
    Before the nested body was analysed at all, a field naming a type that
    exists nowhere (Owner: TNoSuchClass) also compiled clean — so a
    declaration on its own proves nothing. }
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TInner = record
            Owner: TOuter;
          end;
      end;
    var v: TOuter.TInner;
    begin
      v.Owner := nil
    end.
    ''');
  Prog.Free();
end;

procedure TClassTests.TestSemantic_ClassNestedType_UnknownFieldType_Rejected;
begin
  { The negative half of ReferencesEnclosingClass_OK: a nested record's own
    fields must actually be resolved.  While NestedTypeDecls was write-only
    this compiled clean, which is what made the positive test vacuous. }
  AnalyseExpectError(
    '''
    program P;
    type
      TOuter = class
        type
          TInner = record
            Owner: TNoSuchClass;
          end;
      end;
    begin end.
    ''');
end;

{ BUG-20260921-nested-forward-pointer-alias: a nested alias may name a
  sibling declared after it, as at top level -- a pointer to a later record,
  and an alias of a later alias.  An unknown target is still rejected. }
procedure TClassTests.TestSemantic_NestedAlias_ToLaterSibling_OK;
var
  Msg: string;
begin
  AssertEquals('later siblings', '', SemanticError('''
      program P;
      type
        TOuter = class
          type
            PP = PNode;
            PNode = ^TNode;
            TNode = record
              Val: Int;
              Next: PP;
            end;
          var
            Head: PNode;
        end;
        TRec = record
          type
            PItem = ^TItem;
            TItem = record Val: Int; end;
          var
            First: PItem;
        end;
      var
        O: TOuter;
        N: TOuter.TNode;
        R: TRec;
      begin
        O := TOuter.Create();
        O.Head := @N;
        N.Next := O.Head;
        WriteLn(O.Head^.Next^.Val, R.First^.Val)
      end.
      '''));
  Msg := SemanticError('''
      program P;
      type
        TOuter = class
          type
            PBad = ^TMissing;
        end;
      begin
      end.
      ''');
  AssertTrue('unknown target still rejected: ' + Msg,
    Pos('Unknown type ''^TMissing'' in nested type alias', Msg) >= 0);
end;

procedure TClassTests.TestSemantic_ClassNestedType_MutualReference_OK;
var
  Prog: TProgram;
begin
  { A nested type naming a SIBLING declared after it — the nested set needs
    its own two-phase (declare-all-then-resolve) treatment.

    Deliberately a DIRECT field, not `Link: ^TB`.  A pointer field takes the
    caret branch of FindTypeOrInstantiate, which returns nil with NO error on
    an unresolvable base — so the pointer form passes even when sibling
    resolution is entirely broken, and cannot serve as a guard.  A direct
    field resolves through the checked path and reports
    "Unknown type ... for field". }
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TA = record
            Link: TB;
          end;
          TB = record
            Back: Int;
          end;
      end;
    var v: TOuter.TA;
    begin
      v.Link.Back := 7
    end.
    ''');
  Prog.Free();
end;

procedure TClassTests.TestSemantic_ClassNestedType_SameNameInTwoClasses_OK;
var
  Prog: TProgram;
begin
  { THE headline test: the enclosing type is a NAMESPACE.  Two classes in one
    unit may each declare a nested type of the same name; they are distinct
    types keyed TA.TInner and TB.TInner. }
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TA = class
        type
          TInner = record
            X: Int;
          end;
      end;
      TB = class
        type
          TInner = record
            Y: Int;
          end;
      end;
    var a: TA.TInner; b: TB.TInner;
    begin
      a.X := 1;
      b.Y := 2
    end.
    ''');
  Prog.Free();
end;

procedure TClassTests.TestSemantic_ClassNestedType_BareFromOwnMethod_OK;
var
  Prog: TProgram;
begin
  { Unqualified inside the declaring type's own method — resolved through the
    owner-scope walk, not a bare global registration. }
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TOuter = class
        type
          TInner = record
            F: Int;
          end;
        procedure Go;
      end;
    procedure TOuter.Go;
    var v: TInner;
    begin
      v.F := 1
    end;
    begin end.
    ''');
  Prog.Free();
end;

procedure TClassTests.TestSemantic_ClassNestedType_BareFromDescendantMethod_OK;
var
  Prog: TProgram;
begin
  { A descendant's methods see an inherited nested type unqualified — the same
    reachability rule inherited fields follow (ancestor walk). }
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TBase = class
        type
          TInner = record
            F: Int;
          end;
      end;
      TKid = class(TBase)
        procedure Go;
      end;
    procedure TKid.Go;
    var v: TInner;
    begin
      v.F := 1
    end;
    begin end.
    ''');
  Prog.Free();
end;

procedure TClassTests.TestSemantic_ClassNestedType_BareFromProgramBody_Rejected;
begin
  { The bare member name must NOT leak into global scope.

    The qualified declaration sits alongside the bare one deliberately: on
    its own, this test cannot tell "the bare name is correctly hidden" from
    "nothing was registered at all" — which is exactly why it passed before
    any of Stage 3 existed.  Requiring TOuter.TInner to resolve in the same
    program makes it a real namespace assertion. }
  AnalyseExpectError(
    '''
    program P;
    type
      TOuter = class
        type
          TInner = record
            F: Int;
          end;
      end;
    var ok: TOuter.TInner;
    var bad: TInner;
    begin end.
    ''');
end;

procedure TClassTests.TestSemantic_ClassNestedSubrange_AsCtorParam_OK;
var
  Prog: TProgram;
begin
  { GH #175's reporter's own program.  The nested type names the constructor's
    parameter type — so the bare name must resolve while the class's own
    method signatures are being analysed, not only inside method bodies. }
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TCl = class
        type
          TParm = 1..5;
      public
        constructor Create(AParam: TParm);
      end;
    constructor TCl.Create(AParam: TParm);
    begin end;
    var C: TCl;
    begin
      C := TCl.Create(3)
    end.
    ''');
  Prog.Free();
end;

procedure TClassTests.TestSemantic_NestedInsideNested_Rejected;
begin
  { Deferred in v1: the dotted-name splitter takes the LAST dot, so a
    three-part name cannot resolve.  Reject explicitly rather than silently
    dropping the innermost type. }
  AnalyseExpectError(
    '''
    program P;
    type
      TOuter = class
        type
          TMid = record
            type
              TInner = record
                F: Int;
              end;
          end;
      end;
    begin end.
    ''');
end;

procedure TClassTests.TestSemantic_NestedTypeInGenericClass_Rejected;
begin
  { Deferred in v1: the three InstantiateGeneric* paths hand-roll field
    cloning and know nothing of NestedTypeDecls, so a nested type inside a
    generic template would be silently dropped at instantiation. }
  AnalyseExpectError(
    '''
    program P;
    type
      TBox<T> = class
        type
          TInner = record
            F: Int;
          end;
        Value: T;
      end;
    begin end.
    ''');
end;

procedure TClassTests.TestSemantic_ClassFieldAccess_UnknownField_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo; N: Int;
        begin
          N := F.Z
        end.
        ''');
end;

{ ------------------------------------------------------------------ }
{ Separate method implementations                                      }
{ ------------------------------------------------------------------ }

const
  SrcSeparateImpl =
    '''
        program P;
        type
          TFoo = class
            X: Int;
            procedure SetX(AVal: Int);
          end;
        procedure TFoo.SetX(AVal: Int);
        begin
          Self.X := AVal
        end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          F.SetX(42)
        end.
        ''';

procedure TClassTests.TestParse_SeparateImpl_ForwardDeclNoBody;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcSeparateImpl);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    MD := TMethodDecl(CD.Methods[0]);
    AssertNull('class method forward decl has no body', MD.Body);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_SeparateImpl_QualifiedName;
var
  Prog: TProgram;
  MD:   TMethodDecl;
begin
  Prog := ParseSrc(SrcSeparateImpl);
  try
    { First ProcDecl in block is the standalone impl }
    MD := TMethodDecl(Prog.Block.ProcDecls[0]);
    AssertEquals('owner type name', 'TFoo', MD.OwnerTypeName);
    AssertEquals('method name', 'SetX', MD.Name);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_SeparateImpl_OK;
begin
  AnalyseSrc(SrcSeparateImpl).Free();
end;

procedure TClassTests.TestSemantic_MethodBody_AccessesProgramGlobal;
begin
  { Regression for issue #43: a class method body must be able to resolve
    program-level globals declared above the class type. }
  AnalyseSrc(
    '''
        program P;
        var gValue: Int;
        type
          TFoo = class
            function GetValue: Int;
          end;
        function TFoo.GetValue: Int;
        begin
          Result := gValue
        end;
        begin end.
        ''').Free();
end;

procedure TClassTests.TestSemantic_MethodDeclaredNotImplemented_RaisesError;
begin
  { Regression for issue #161: a concrete class method that is declared but
    never implemented must be rejected at compile time.  Previously the
    program compiled and only failed at load time with
    `undefined symbol: TForward_work`. }
  AnalyseExpectError(
    '''
        program P;
        type
          TForward = class
            procedure Work;
          end;
        var F: TForward;
        begin
          F := TForward.Create();
          F.Work()
        end.
        ''');
end;

procedure TClassTests.TestSemantic_AbstractMethod_NoImpl_OK;
begin
  { An abstract method legitimately has no implementation — the missing-body
    diagnostic (issue #161) must not fire for it. }
  AnalyseSrc(
    '''
        program P;
        type
          TBase = class
            procedure Work; virtual; abstract;
          end;
        begin
        end.
        ''').Free();
end;

procedure TClassTests.TestSemantic_ExternalMethod_NoImpl_OK;
begin
  { An external method is satisfied by a foreign symbol and carries no Blaise
    body — the missing-body diagnostic (issue #161) must not fire for it. }
  AnalyseSrc(
    '''
        program P;
        type
          TWrap = class
            function Peek: Int32; external 'peek';
          end;
        begin
        end.
        ''').Free();
end;

const
{ ------------------------------------------------------------------ }
{ Free built-in                                                        }
{ ------------------------------------------------------------------ }

const
  SrcFree =
    '''
        program P;
        type
          TFoo = class
            X: Int;
          end;
        var F: TFoo;
        begin
          F := TFoo.Create();
          F.Free()
        end.
        ''';

procedure TClassTests.TestSemantic_Free_OK;
begin
  AnalyseSrc(SrcFree).Free();
end;

procedure TClassTests.TestSemantic_FreeThroughCast_TargetsTheOperand;
var
  Prog: TProgram;
  S: TMethodCallStmt;
begin
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TC = class Tag: Int; end;
      THolder = class F: TObject; end;
    var
      O: TObject;
      H: THolder;
      A: array of TObject;
      Ptr: Pointer;
    begin
      TC(O).Free();
      TC(H.F).Free();
      TC(A[0]).Free();
      TC(Ptr).Free()
    end.
    ''');
  try
    S := TMethodCallStmt(Prog.Block.Stmts.Items[0]);
    AssertTrue('a variable operand becomes the named receiver',
      (S.ObjExpr = nil) and SameText(S.ObjectName, 'O'));
    S := TMethodCallStmt(Prog.Block.Stmts.Items[1]);
    AssertTrue('a field operand becomes the receiver expression',
      S.ObjExpr is TFieldAccessExpr);
    S := TMethodCallStmt(Prog.Block.Stmts.Items[2]);
    AssertTrue('an element operand becomes the receiver expression',
      S.ObjExpr is TStringSubscriptExpr);
    S := TMethodCallStmt(Prog.Block.Stmts.Items[3]);
    AssertTrue('a cast of a non-class operand is kept',
      S.ObjExpr is TFuncCallExpr);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_ParenReceiverStmt_CallAndElemWrite;
var
  Prog: TProgram;
  S: TMethodCallStmt;
  FA: TFieldAssignment;
begin
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TBase = class end;
      TChild = class(TBase)
        Items: array[0..2] of Int;
        procedure Bump();
      end;
    procedure TChild.Bump(); begin end;
    var
      O: TBase;
      C: TChild;
    begin
      (O as TChild).Bump();
      (O as TChild).Items[1] := 5;
      (C as TChild).Free()
    end.
    ''');
  try
    S := TMethodCallStmt(Prog.Block.Stmts.Items[0]);
    AssertTrue('a call on the parenthesised receiver',
      (S.ObjExpr is TAsExpr) and SameText(S.Name, 'Bump'));
    FA := TFieldAssignment(Prog.Block.Stmts.Items[1]);
    AssertTrue('an element write keeps its index',
      (FA.ObjExpr is TAsExpr) and (FA.PropIndexExpr <> nil));
    S := TMethodCallStmt(Prog.Block.Stmts.Items[2]);
    AssertTrue('Free through as targets the operand',
      (S.ObjExpr = nil) and SameText(S.ObjectName, 'C'));
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_IndexedPropertyChainStmt_KeepsIndex;
var
  Prog: TProgram;
  S: TMethodCallStmt;
  FA: TFieldAssignment;
  SA: TStaticSubscriptAssign;
begin
  Prog := AnalyseSrc(
    '''
    program P;
    type
      TA = class N: Int; procedure Show(); end;
      THolder = class
        FA: TA;
        Sub: THolder;
        Grid: array[0..1] of array[0..1] of Int;
        function GetItem(I: Int): TA;
        property Items[I: Int]: TA read GetItem;
      end;
    procedure TA.Show(); begin end;
    function THolder.GetItem(I: Int): TA; begin Result := FA end;
    var
      H: THolder;
    begin
      H.Items[0].Show();
      H.Items[1].N := 5;
      H.Sub.Items[2].Show();
      H.Grid[1][0] := 7
    end.
    ''');
  try
    S := TMethodCallStmt(Prog.Block.Stmts.Items[0]);
    AssertTrue('a call through the property keeps its index',
      (S.ObjExpr is TFieldAccessExpr) and
      (TFieldAccessExpr(S.ObjExpr).PropIndexExpr <> nil));
    FA := TFieldAssignment(Prog.Block.Stmts.Items[1]);
    AssertTrue('a field write through it keeps the index',
      (FA.ObjExpr is TFieldAccessExpr) and
      (TFieldAccessExpr(FA.ObjExpr).PropIndexExpr <> nil) and
      SameText(FA.FieldName, 'N'));
    S := TMethodCallStmt(Prog.Block.Stmts.Items[2]);
    AssertTrue('one link further down',
      (S.ObjExpr is TFieldAccessExpr) and
      (TFieldAccessExpr(S.ObjExpr).PropIndexExpr <> nil));
    SA := TStaticSubscriptAssign(Prog.Block.Stmts.Items[3]);
    AssertTrue('Grid[1][0] := V keeps the first index on the field',
      (SA.BaseExpr is TFieldAccessExpr) and
      (TFieldAccessExpr(SA.BaseExpr).PropIndexExpr <> nil) and
      (SA.IndexExpr <> nil));
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_TypeRefs_CarryDescriptors;
var
  Prog: TProgram;
  I: Int;
  TES: TTryExceptStmt;
  H: TExceptHandlerClause;
  AU: TAttributeUse;
  TD: TTypeDecl;
  WL: TProcCall;
  FA: TFieldAccessExpr;
begin
  Prog := AnalyseSrc(
    '''
    program P;
    type
      EMine = class(TObject) end;
      TagAttribute = class(TCustomAttribute) end;
      TBase = class
        function GetV(): Int;
        property V: Int read GetV;
      end;
      [Tag]
      TChild = class(TBase) end;
    function TBase.GetV(): Int; begin Result := 1 end;
    var C: TChild;
    begin
      try
        C := TChild.Create();
      except
        on E: EMine do ;
      end;
      WriteLn(C.V)
    end.
    ''');
  try
    TES := TTryExceptStmt(Prog.Block.Stmts.Items[0]);
    H := TExceptHandlerClause(TES.Handlers.Items[0]);
    AssertTrue('handler type resolved',
      (H.ResolvedType <> nil) and SameText(H.ResolvedType.Name, 'EMine'));
    AU := nil;
    for I := 0 to Prog.Block.TypeDecls.Count - 1 do
    begin
      TD := TTypeDecl(Prog.Block.TypeDecls.Items[I]);
      if SameText(TD.Name, 'TChild') then
        AU := TAttributeUse(TClassTypeDef(TD.Def).AttrUses.Items[0]);
    end;
    AssertTrue('attribute class resolved', (AU <> nil) and
      (AU.ResolvedClassType <> nil) and
      SameText(AU.ResolvedClassType.Name, 'TagAttribute'));
    WL := TProcCall(Prog.Block.Stmts.Items[1]);
    FA := TFieldAccessExpr(WL.Args.Items[0]);
    AssertTrue('getter owner is the declaring class',
      (FA.PropOwnerDesc <> nil) and SameText(FA.PropOwnerDesc.Name, 'TBase'));
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ ARC on class variables and fields                                    }
{ ------------------------------------------------------------------ }

const
{ ------------------------------------------------------------------ }
{ 0-based string semantic analysis                                     }
{ ------------------------------------------------------------------ }

procedure TClassTests.TestSemantic_ConstructorPrefix_CreateFmt;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(
    'program P;'                                      + LineEnding +
    'type'                                            + LineEnding +
    '  TFoo = class'                                  + LineEnding +
    '    constructor CreateFmt(S: string; N: Int);' + LineEnding +
    '  end;'                                          + LineEnding +
    'constructor TFoo.CreateFmt(S: string; N: Int);' + LineEnding +
    'begin end;'                                      + LineEnding +
    'var F: TFoo;'                                    + LineEnding +
    'begin'                                           + LineEnding +
    '  F := TFoo.CreateFmt(''hello'', 42)'            + LineEnding +
    'end.');
  try
    AssertTrue('program parsed and analysed without error', Prog <> nil);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_PointerTypeAlias;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(
    'program P;'                                  + LineEnding +
    'type'                                        + LineEnding +
    '  TFoo = class'                              + LineEnding +
    '    X: Int;'                             + LineEnding +
    '  end;'                                      + LineEnding +
    '  PFoo = ^TFoo;'                             + LineEnding +
    'begin'                                       + LineEnding +
    'end.');
  try
    AssertTrue('pointer type alias parsed OK', Prog <> nil);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_MetaclassAlias;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(
    'program P;'                                  + LineEnding +
    'type'                                        + LineEnding +
    '  TFoo = class'                              + LineEnding +
    '  end;'                                      + LineEnding +
    '  TFooClass = class of TFoo;'                + LineEnding +
    'begin'                                       + LineEnding +
    'end.');
  try
    AssertTrue('metaclass alias parsed OK', Prog <> nil);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Forward class declarations                                          }
{ ------------------------------------------------------------------ }

procedure TClassTests.TestSemantic_ForwardClass_CompletedByFullDecl;
var
  Prog: TProgram;
begin
  { A bare `TFoo = class;` forward stub, completed by the full declaration
    later in the same type section, must not be a duplicate-type error. }
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TFoo = class;
          TFoo = class
            X: Int;
          end;
        begin
        end.
        ''');
  try
    AssertTrue('forward class completed by full decl analyses OK', Prog <> nil);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_ForwardClass_MutualReference;
var
  Prog: TProgram;
begin
  { The point of a forward decl: a class declared between the forward and the
    full declaration can name the forward-declared type. }
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TFoo = class;
          TBar = class
            Foo: TFoo;
          end;
          TFoo = class
            Bar: TBar;
          end;
        begin
        end.
        ''');
  try
    AssertTrue('mutual class reference via forward decl analyses OK',
      Prog <> nil);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_ForwardClass_Unresolved_RaisesError;
begin
  { A forward never completed in the scope is an error. }
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class;
        begin
        end.
        ''');
end;

procedure TClassTests.TestSemantic_ForwardClass_DoubleForward_RaisesError;
begin
  { The same type may be forward-declared only once. }
  AnalyseExpectError(
    '''
        program P;
        type
          TFoo = class;
          TFoo = class;
          TFoo = class
            X: Int;
          end;
        begin
        end.
        ''');
end;

procedure TClassTests.TestSemantic_ClassConst_TypedLikeGlobalConst;
const
  Src = '''
    program P;
    type
      TC = class
        const KF = 2.5;
        const KS: Float32 = 1.25;
        const KSum = 2 + 3 * 4;
        const KB: Boolean = True;
        const KBig = 40000000000;
        const KStr = 'ab' + 'cd';
      end;
    var D: Float64; S: Float32; I: Int32; B: Boolean; L: Int64; T: string;
    begin
      D := TC.KF;
      S := TC.KS;
      I := TC.KSum;
      B := TC.KB;
      L := TC.KBig;
      T := TC.KStr;
    end.
    ''';
var
  Prog: TProgram;
  A: TSemanticAnalyser;

  function RhsOf(AIdx: Int): TFieldAccessExpr;
  begin
    Result := TFieldAccessExpr(TAssignment(Prog.Block.Stmts.Items[AIdx]).Expr);
  end;

begin
  Prog := ParseSrc(Src);
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Prog);
    AssertEquals('KF type', 'Float64', RhsOf(0).ResolvedType.Name);
    AssertEquals('KF text', '2.5', RhsOf(0).ConstString);
    AssertEquals('KS type', 'Float32', RhsOf(1).ResolvedType.Name);
    AssertEquals('KSum type (untyped, so Int)', 'Int64', RhsOf(2).ResolvedType.Name);
    AssertEquals('KSum value', 14, Int32(RhsOf(2).ConstValue));
    AssertEquals('KB type', 'Boolean', RhsOf(3).ResolvedType.Name);
    AssertEquals('KBig type', 'Int64', RhsOf(4).ResolvedType.Name);
    AssertEquals('KStr text', 'abcd', RhsOf(5).ConstString);
  finally
    A.Free();
    Prog.Free();
  end;
end;

procedure TClassTests.TestParse_Property_ConstIndexParam;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc('''
    program P;
    type
      TC = class
        function GetV(const K: string): string;
        property Values[const K: string]: string read GetV;
      end;
    function TC.GetV(const K: string): string; begin Result := K; end;
    begin
    end.
    ''');
  try
    AssertTrue('const index parameter accepted', Prog <> nil);
  finally
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_CtorIdentity_ByKeyword;
const
  Src = '''
    program P;
    type
      TFoo = class
        V: Int32;
        constructor Init(A: Int32);
        static function CreateDefault(): TFoo;
        static function CreateCount(): Int32;
      end;
    constructor TFoo.Init(A: Int32); begin V := A; end;
    function TFoo.CreateDefault(): TFoo; begin Result := TFoo.Init(42); end;
    function TFoo.CreateCount(): Int32; begin Result := 7; end;
    var F: TFoo; N: Int32;
    begin
      F := TFoo.Init(1);
      F := TFoo.CreateDefault();
      N := TFoo.CreateCount();
    end.
    ''';
var
  Prog: TProgram;
  A: TSemanticAnalyser;

  function RhsOf(AIdx: Int): TMethodCallExpr;
  begin
    Result := TMethodCallExpr(TAssignment(Prog.Block.Stmts.Items[AIdx]).Expr);
  end;

begin
  Prog := ParseSrc(Src);
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Prog);
    AssertTrue('Init is a constructor call', RhsOf(0).IsConstructorCall);
    AssertFalse('CreateDefault is not a constructor call',
      RhsOf(1).IsConstructorCall);
    AssertTrue('CreateDefault is a static call', RhsOf(1).IsStaticCall);
    AssertEquals('CreateCount type', 'Int32', RhsOf(2).ResolvedType.Name);
  finally
    A.Free();
    Prog.Free();
  end;
end;

procedure TClassTests.TestSemantic_LocalTypeWithMethods_Rejected;
begin
  AssertTrue('a local class',
    Pos('A class declared inside a routine is not supported', SemanticError('''
      program P;
      procedure Outer;
      type
        TLocal = class procedure Run; end;
      procedure TLocal.Run; begin end;
      begin
      end;
      begin
      end.
      ''')) >= 0);
  AssertTrue('a local record with methods',
    Pos('A record with methods declared inside a routine is not supported',
      SemanticError('''
      program P;
      procedure Outer;
      type
        TRecM = record A: Int; function Twice: Int; end;
      function TRecM.Twice: Int; begin Result := A * 2 end;
      begin
      end;
      begin
      end.
      ''')) >= 0);
end;

procedure TClassTests.TestSemantic_ImplMustMatchDeclaration;
const
  Mismatch = 'does not match its declaration';

  procedure Rejected(const ASrc, AWant: string);
  var
    Err: string;
  begin
    Err := SemanticError(ASrc);
    AssertTrue(ASrc + ' -> ' + Err, Pos(Mismatch, Err) >= 0);
    AssertTrue('names both lists: ' + Err, Pos(AWant, Err) >= 0);
  end;

  procedure Accepted(const ASrc: string);
  begin
    AssertEquals(ASrc, '', SemanticError(ASrc));
  end;

begin
  Rejected('program P; type T = class procedure M(A: Int32; B: Byte); end; ' +
    'procedure T.M(A: Byte; B: Int32); begin end; begin end.',
    'declared (Int32; Byte), implemented (Byte; Int32)');
  Rejected('program P; type T = class procedure M(var A: Int32); end; ' +
    'procedure T.M(A: Int32); begin end; begin end.',
    'declared (var Int32), implemented (Int32)');
  Rejected('program P; type T = class procedure M(const S: string); end; ' +
    'procedure T.M(S: string); begin end; begin end.',
    'declared (const string), implemented (string)');
  Rejected('program P; type T = class procedure M(A: Int32); end; ' +
    'procedure T.M; begin end; begin end.',
    'declared (Int32), implemented ()');
  Rejected('program P; type T = class function M: Int32; end; ' +
    'function T.M: string; begin end; begin end.',
    'declared (): Int32, implemented (): string');
  Rejected('program P; type T = class function M: Int32; end; ' +
    'procedure T.M; begin end; begin end.', 'implemented ()');
  Rejected('program P; type T = class constructor Create(A: Int32); end; ' +
    'constructor T.Create(A: Byte); begin end; begin end.',
    'declared (Int32), implemented (Byte)');
  Rejected('program P; type R = record procedure M(A: Int32); end; ' +
    'procedure R.M(A: Byte); begin end; begin end.',
    'declared (Int32), implemented (Byte)');
  Rejected('program P; procedure Foo(X: Int32); forward; ' +
    'procedure Foo(X: Byte); begin end; begin Foo(1) end.',
    'declared (Int32), implemented (Byte)');
  Rejected('program P; type T<X> = class procedure M(A: X; B: Int32); end; ' +
    'procedure T<X>.M(A: X; B: Byte); begin end; begin end.',
    'declared (X; Int32), implemented (X; Byte)');
  Rejected('program P; type T = class function Pick<X>(A: X; B: Int32): X; ' +
    'end; function T.Pick<X>(A: X; B: Byte): X; begin Result := A end; ' +
    'begin end.', 'declared <X>(X; Int32): X, implemented <X>(X; Byte): X');
  Accepted('program P; type TI = Int32; T = class ' +
    'procedure M(A: Int32; const S: string); function F: Int32; end; ' +
    'procedure T.M(a: Int32; const s: string); begin end; ' +
    'function T.F: TI; begin Result := 1 end; ' +
    'procedure Foo(X: Int32); forward; ' +
    'procedure Foo(x: Int32); begin end; begin Foo(1) end.');
  { each overload's body links to its own declaration
    (BUG-20261022-generic-type-method-overloads) }
  Accepted('program P; type T<X> = class ' +
    'procedure M(A: X; B: Int32); overload; procedure M(A: X); ' +
    'overload; end; procedure T<X>.M(A: X; B: Int32); begin end; ' +
    'procedure T<X>.M(A: X); begin end; var V: T<Byte>; begin end.');
end;

procedure TClassTests.TestSemantic_ImplMustRepeatParameterNames;

  procedure Rejected(const ASrc, AWant: string);
  var
    Err: string;
  begin
    Err := SemanticError(ASrc);
    AssertTrue(ASrc + ' -> ' + Err,
      Pos('does not match its declaration at line 1: ' + AWant, Err) >= 0);
  end;

const
  Swapped = 'parameter 1 is declared as ''A'', implemented as ''B''';
begin
  { GH #289: the misspelled constructor parameter }
  Rejected('program P; type T = class constructor Create(AMisp: Byte); end; ' +
    'constructor T.Create(AMis: Byte); begin end; begin end.',
    'parameter 1 is declared as ''AMisp'', implemented as ''AMis''');
  { two same-typed parameters swapped, in every kind of routine }
  Rejected('program P; type T = class procedure M(A, B: Int32); end; ' +
    'procedure T.M(B, A: Int32); begin end; begin end.', Swapped);
  Rejected('program P; type T = class procedure M(A, B: Int32); overload; ' +
    'procedure M(S: string); overload; end; ' +
    'procedure T.M(B, A: Int32); begin end; ' +
    'procedure T.M(S: string); begin end; begin end.', Swapped);
  Rejected('program P; type R = record X: Int32; procedure M(A, B: Int32); ' +
    'end; procedure R.M(B, A: Int32); begin end; begin end.', Swapped);
  Rejected('program P; type R = record X: Int32; ' +
    'class operator Add(A, B: R): R; end; ' +
    'class operator R.Add(B, A: R): R; begin end; begin end.', Swapped);
  Rejected('program P; type T<X> = class procedure M(A, B: X); end; ' +
    'procedure T<X>.M(B, A: X); begin end; begin end.', Swapped);
  Rejected('program P; type T = class procedure M<X>(A, B: X); end; ' +
    'procedure T.M<X>(B, A: X); begin end; begin end.', Swapped);
  Rejected('program P; procedure F(A, B: Int32); forward; ' +
    'procedure F(B, A: Int32); begin end; begin F(1, 2) end.', Swapped);
  Rejected('program P; procedure F(A, B: Int32); overload; forward; ' +
    'procedure F(S: string); overload; begin end; ' +
    'procedure F(B, A: Int32); begin end; begin F(1, 2) end.', Swapped);
  Rejected('program P; procedure F<X>(A, B: X); forward; ' +
    'procedure F<X>(B, A: X); begin end; begin F<Int32>(1, 2) end.', Swapped);
  Rejected('program P; procedure Outer(); ' +
    'procedure F(A, B: Int32); forward; ' +
    'procedure F(B, A: Int32); begin end; ' +
    'begin F(1, 2) end; begin Outer() end.', Swapped);
end;

initialization
  RegisterTest(TClassTests);

end.
