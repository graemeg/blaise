{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.interfaces;

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TInterfaceTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
  published
    { no overload of an interface's method that takes the arguments }
    procedure TestSemantic_InterfaceOverload_NoneFits_RaisesError;
    { an interface or metaclass field read off a call result (MkObj().FI,
      MkObj().FC): arm64 stopped with 'read of a field of this type' }
    procedure TestCodegen_IntfAndMetaclassFieldOfCallResult;
    { A parameterless interface method needs () like any other call: a bare
      S.Area through an interface was accepted, while the same bare call on
      a class receiver or a constrained T was rejected
      (BUG-20261120-generic-T-bare-method-call).  A property reads bare. }
    procedure TestSemantic_BareIntfMethod_Variable_Rejected;
    procedure TestSemantic_BareIntfMethod_ChainedBase_Rejected;
    procedure TestSemantic_BareIntfMethod_GenericT_Rejected;
    procedure TestSemantic_IntfMethodCallAndPropertyRead_Accepted;
    { a property hides a same-named inherited method: the bare read is the
      property (the interface read was the method, the class read an error) }
    procedure TestSemantic_PropertyHidesInheritedMethod_ReadsGetter;
    { an interface field of Self: the property reads bare, the method
      needs () }
    procedure TestSemantic_ImplicitSelfIntfField_PropertyAndBareMethod;
    { a var/out interface parameter is ONE pointer register: the frame
      layout counted it as a two-register fat value, so the parameters after
      it were mapped one slot late and the last register parameter was
      spilled over the caller's frame at 16(%rbp) }
    procedure TestCodegen_VarIntfParam_TakesOneRegister;
    procedure TestCodegen_ProcFieldCall_AggregateResult;
    procedure TestCodegen_AsCast_IntoFieldAndVarParam;
    procedure TestCodegen_StackSpilledIntfArg_ClassValueUsesClassItab;
    { an untyped Pointer carries no method table, so it cannot become an
      interface (assignment or argument); the other direction stays legal }
    procedure TestSemantic_PointerToInterface_Rejected;
    { IFoo(X) is a checked conversion: accepted where X could be assigned
      to IFoo anyway, a compile error (pointing at as) otherwise }
    procedure TestSemantic_InterfaceCast_CheckedConversion;
    procedure TestCodegen_InterfaceCast_LowersAsItsOperand;
    procedure TestCodegen_ExternalIntfReturningCall_UsesResultBuffer;
    procedure TestCodegen_WeakInterfaceField_RegistersInWeakTable;
    { ------------------------------------------------------------------ }
    { Parser                                                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_Interface_Empty;
    procedure TestParse_Interface_WithMethods;
    procedure TestParse_Interface_WithParent;
    procedure TestParse_Class_ImplementsInterface;
    procedure TestParse_Class_ImplementsMultiple;

    { ------------------------------------------------------------------ }
    { Semantic                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Interface_Registered;
    procedure TestSemantic_Interface_IsInterfaceKind;
    procedure TestSemantic_Interface_MethodsRegistered;
    procedure TestSemantic_ClassImplements_OK;
    procedure TestSemantic_ClassImplements_MissingMethod_RaisesError;
    { interface-call arguments are checked against the declared parameters
      (BUG-20261004-intf-call-args-unchecked) }
    procedure TestSemantic_IntfCall_ArgTypeMismatch_RaisesError;
    procedure TestSemantic_IntfCall_TooManyArgs_RaisesError;
    procedure TestSemantic_IntfCall_IntArgToDoubleParam_OK;
    { a non-negative constant adapts to a UInt64 parameter, as in a direct
      call; a negative one is still rejected }
    procedure TestSemantic_IntfCall_NonNegativeConstToUInt64_OK;
    procedure TestSemantic_IntfCall_NegativeConstToUInt64_RaisesError;
    { ...and the backends classify them by the declared parameter }
    procedure TestCodegen_IntfCall_IntArgToDoubleParam_Converted;
    procedure TestSemantic_ClassWithInterfaceAsFirstParent_OK;
    procedure TestSemantic_ClassWithInterfaceAsFirstParent_InheritsFromTObject;

    { ------------------------------------------------------------------ }
    { Semantic — is/as with interface types                                }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_IsExpr_Interface_OK;
    procedure TestSemantic_IsExpr_Interface_ResultIsBoolean;
    procedure TestSemantic_AsExpr_Interface_OK;
    procedure TestSemantic_AsExpr_Interface_ResultType;
    procedure TestSemantic_CyclicIntfInheritance_Rejected;
    { Parents and members declared after the interface }
    procedure TestSemantic_ClassBeforeItsInterface_ChecksMethods;
    procedure TestSemantic_GenericClass_LacksInterfaceMethod;
    procedure TestSemantic_InterfaceMethod_OtherSignature_Rejected;
    procedure TestSemantic_Override_OtherSignature_Rejected;
    procedure TestSemantic_CyclicGenericIntf_Rejected;
    procedure TestSemantic_CyclicGenericIntfInheritance_Rejected;

    { ------------------------------------------------------------------ }
    { Semantic — IInterface built-in                                       }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_IInterface_Registered;
    procedure TestSemantic_IInterface_IsInterfaceKind;

    { ------------------------------------------------------------------ }
    { Code generation                                                      }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { ARC on interface references                                          }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Supports() intrinsic — 2-arg and 3-arg forms                        }
    { ------------------------------------------------------------------ }
    procedure TestParse_Supports_TwoArg_ProducesSupportsExpr;
    procedure TestParse_Supports_ThreeArg_ProducesSupportsExpr;
    procedure TestSemantic_Supports_TwoArg_ResultIsBoolean;
    procedure TestSemantic_Supports_ThreeArg_ResultIsBoolean;
    procedure TestSemantic_Supports_NonInterface_RaisesError;

    { ------------------------------------------------------------------ }
    { Interface argument passing — non-identifier expressions              }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Regression — interface field shadowing a same-named global          }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_InterfaceField_ShadowsGlobal_OK;

    { ------------------------------------------------------------------ }
    { Interface properties                                                 }
    { ------------------------------------------------------------------ }
    procedure TestParse_Interface_WithProperty;
    procedure TestSemantic_InterfaceProperty_Registered;
    procedure TestSemantic_InterfaceProperty_UnknownAccessor_RaisesError;
    procedure TestSemantic_InterfaceProperty_WriteToReadOnly_RaisesError;
    procedure TestSemantic_InterfaceProperty_InheritedFromParent_OK;
    { An interface property read and write lower to the accessor CALL, the
      index as its first argument: the hand-written itab arms dispatched
      the getter / setter with the index dropped. }
    procedure TestSemantic_InterfaceIndexedProperty_LowersToAccessorCalls;

    { ------------------------------------------------------------------ }
    { Regression — interface idents as values; interface-returning        }
    { interface-method calls                                              }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Regression — itab-dispatch argument ABI; discarded sret returns     }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Forward interface declarations  (IFoo = interface;)                 }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_ForwardInterface_CompletedByFullDecl;
    procedure TestSemantic_ForwardInterface_Unresolved_RaisesError;
    { a program-level interface global is DEFINED even when its only use is
      a var argument (x86-64 left <Name>_obj undefined) }
    procedure TestCodegen_ProgramIntfGlobal_DefinedWithoutAssignment;
    { BUG-013: a class argument to an INTERFACE parameter of an interface
      call is narrowed through the class's static itab, on both ISAs --
      x86-64 pushed the bare object, and the callee read it as the pair }
    procedure TestCodegen_IntfCall_ClassArgNarrowedToParamIntf;
    { BUG-20261215-intf-virtual-dispatch: an itab entry for a VIRTUAL method
      is a thunk that jumps through Self's vtable, so an override in a
      descendant is reached whichever class's itab the conversion picked;
      a non-virtual method keeps its direct address.  On x86-64 the thunk
      finds Self in %rsi when the result comes back through the hidden
      buffer (%rdi), else in %rdi; on arm64 Self is always x0. }
    procedure TestCodegen_ItabVirtualEntry_IsVTableThunk;
  end;

implementation

const
  SrcInterfaceEmpty =
    '''
        program P;
        type
          IFoo = interface
          end;
        begin
        end.
        ''';

  SrcInterfaceWithMethods =
    '''
        program P;
        type
          IFoo = interface
            procedure DoIt;
            function GetVal: Int;
          end;
        begin
        end.
        ''';

  SrcInterfaceWithParent =
    '''
        program P;
        type
          IBase = interface
            procedure Base;
          end;
          IChild = interface(IBase)
            procedure Child;
          end;
        begin
        end.
        ''';

  SrcClassImplements =
    '''
        program P;
        type
          IFoo = interface
            procedure DoIt;
            function GetVal: Int;
          end;
          TFoo = class(TObject, IFoo)
            procedure DoIt;
            function GetVal: Int;
          end;
        procedure TFoo.DoIt;
        begin
        end;
        function TFoo.GetVal: Int;
        begin
          Result := 42
        end;
        begin
        end.
        ''';

  SrcClassImplementsMultiple =
    '''
        program P;
        type
          IFoo = interface
            procedure DoIt;
          end;
          IBar = interface
            procedure DoBar;
          end;
          TFoo = class(TObject, IFoo, IBar)
            procedure DoIt;
            procedure DoBar;
          end;
        procedure TFoo.DoIt;
        begin
        end;
        procedure TFoo.DoBar;
        begin
        end;
        begin
        end.
        ''';

  SrcClassMissingMethod =
    '''
        program P;
        type
          IFoo = interface
            procedure DoIt;
          end;
          TFoo = class(TObject, IFoo)
          end;
        begin
        end.
        ''';

  { TFoo = class(IFoo) — interface as sole parent; TObject must be implied }
  SrcClassInterfaceOnlyParent =
    'program P;'                               + LineEnding +
    'type'                                     + LineEnding +
    '  IFoo = interface'                       + LineEnding +
    '    procedure DoIt;'                      + LineEnding +
    '  end;'                                   + LineEnding +
    '  TFoo = class(IFoo)'                     + LineEnding +
    '    procedure DoIt;'                      + LineEnding +
    '  end;'                                   + LineEnding +
    'procedure TFoo.DoIt();'                     + LineEnding +
    'begin'                                    + LineEnding +
    'end;'                                     + LineEnding +
    'begin'                                    + LineEnding +
    'end.';

  SrcIsExprInterface =
    '''
        program P;
        type
          IFoo = interface
            procedure DoIt;
          end;
          TFoo = class(TObject, IFoo)
            procedure DoIt;
          end;
        procedure TFoo.DoIt;
        begin
        end;
        var
          T: TFoo;
          R: Boolean;
        begin
          T := TFoo.Create();
          R := T is IFoo
        end.
        ''';

  SrcAsExprInterface =
    '''
        program P;
        type
          IFoo = interface
            procedure DoIt;
          end;
          TFoo = class(TObject, IFoo)
            procedure DoIt;
          end;
        procedure TFoo.DoIt;
        begin
        end;
        var
          T: TFoo;
          F: IFoo;
        begin
          T := TFoo.Create();
          F := T as IFoo
        end.
        ''';

  { Regression (issue #64): a class has an interface-typed field 'im' AND the
    program has a same-named global variable 'im' of a different type (the
    class itself).  Inside a method body the field must shadow the global —
    `im := am` where am is Iprinter must resolve as a field assignment, not
    as an assignment to the global 'im: Tmi'. }
  SrcInterfaceFieldShadowsGlobal =
    '''
        program P;
        type
          Iprinter = interface
            procedure print;
          end;
          Toutput = class(TObject, Iprinter)
            fField: Int;
            procedure print;
          end;
          Tmi = class
            im: Iprinter;
            constructor create(am: Iprinter);
            procedure use;
          end;
        procedure Toutput.print;
        begin
        end;
        constructor Tmi.Create(am: Iprinter);
        begin
          im := am;
        end;
        procedure Tmi.use;
        begin
          im.print();
        end;
        var
          im: Tmi;
        begin
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TInterfaceTests.ParseSrc(const ASrc: string): TProgram;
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

function TInterfaceTests.AnalyseSrc(const ASrc: string): TProgram;
var
  SA: TSemanticAnalyser;
begin
  Result := ParseSrc(ASrc);
  SA     := TSemanticAnalyser.Create();
  try
    SA.Analyse(Result);
  finally
    SA.Free();
  end;
end;

procedure TInterfaceTests.AnalyseExpectError(const ASrc: string);
var
  Prog: TProgram;
  SA:   TSemanticAnalyser;
begin
  Prog := ParseSrc(ASrc);
  SA   := TSemanticAnalyser.Create();
  try
    try
      SA.Analyse(Prog);
      Fail('Expected ESemanticError but none was raised');
    except
      on E: ESemanticError do
        { expected };
    end;
  finally
    SA.Free();
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Parser tests                                                         }
{ ------------------------------------------------------------------ }

procedure TInterfaceTests.TestParse_Interface_Empty;
var
  Prog: TProgram;
  TD:   TTypeDecl;
begin
  Prog := ParseSrc(SrcInterfaceEmpty);
  try
    AssertEquals('one type decl', 1, Prog.Block.TypeDecls.Count);
    TD := TTypeDecl(Prog.Block.TypeDecls[0]);
    AssertEquals('name is IFoo', 'IFoo', TD.Name);
    AssertTrue('def is TInterfaceTypeDef', TD.Def is TInterfaceTypeDef);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestParse_Interface_WithMethods;
var
  Prog: TProgram;
  ITD:  TInterfaceTypeDef;
begin
  Prog := ParseSrc(SrcInterfaceWithMethods);
  try
    ITD := TInterfaceTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('two methods', 2, ITD.Methods.Count);
    AssertEquals('first method DoIt',   'DoIt',   TMethodDecl(ITD.Methods[0]).Name);
    AssertEquals('second method GetVal','GetVal',  TMethodDecl(ITD.Methods[1]).Name);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestParse_Interface_WithParent;
var
  Prog:  TProgram;
  Child: TInterfaceTypeDef;
begin
  Prog := ParseSrc(SrcInterfaceWithParent);
  try
    Child := TInterfaceTypeDef(TTypeDecl(Prog.Block.TypeDecls[1]).Def);
    AssertEquals('parent is IBase', 'IBase', Child.ParentName);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestParse_Class_ImplementsInterface;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  Prog := ParseSrc(SrcClassImplements);
  try
    { type decl index 0 = IFoo, index 1 = TFoo }
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[1]).Def);
    AssertEquals('one implements name', 1, CD.ImplementsNames.Count);
    AssertEquals('implements IFoo', 'IFoo', CD.ImplementsNames[0]);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestParse_Class_ImplementsMultiple;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  Prog := ParseSrc(SrcClassImplementsMultiple);
  try
    { type decl indices 0=IFoo, 1=IBar, 2=TFoo }
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[2]).Def);
    AssertEquals('two implements names', 2, CD.ImplementsNames.Count);
    AssertEquals('first is IFoo', 'IFoo', CD.ImplementsNames[0]);
    AssertEquals('second is IBar', 'IBar', CD.ImplementsNames[1]);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic tests                                                       }
{ ------------------------------------------------------------------ }

procedure TInterfaceTests.TestSemantic_InterfaceOverload_NoneFits_RaisesError;
begin
  AnalyseExpectError(
    '''
    program P;
    type
      IX = interface
        procedure P(A: Integer); overload;
        procedure P(const S: string; B: Boolean); overload;
      end;
    var X: IX;
    begin
      X.P(1, True, 3);
    end.
    ''');
  AnalyseExpectError(
    '''
    program P;
    type
      IX = interface
        procedure P(A: Integer); overload;
        procedure P(const S: string; B: Boolean); overload;
      end;
    var X: IX;
    begin
      X.P('a');
    end.
    ''');
  AnalyseExpectError(
    '''
    program P;
    type
      IX = interface
        procedure P(A: Integer); overload;
        procedure P(const S: string; B: Boolean); overload;
      end;
    var X: IX;
    begin
      X.P(True, True);
    end.
    ''');
end;

procedure TInterfaceTests.TestSemantic_Interface_Registered;
var
  Prog: TProgram;
  Sym:  TSymbol;
begin
  Prog := AnalyseSrc(SrcInterfaceWithMethods);
  try
    Sym := Prog.SymbolTable.Lookup('IFoo');
    AssertNotNull('IFoo symbol exists', Sym);
    AssertEquals('IFoo is skType', Ord(skType), Ord(Sym.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_Interface_IsInterfaceKind;
var
  Prog: TProgram;
  TD:   TTypeDesc;
begin
  Prog := AnalyseSrc(SrcInterfaceWithMethods);
  try
    TD := Prog.SymbolTable.FindType('IFoo');
    AssertNotNull('IFoo type exists', TD);
    AssertEquals('kind is tyInterface', Ord(tyInterface), Ord(TD.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_Interface_MethodsRegistered;
var
  Prog: TProgram;
  ITD:  TInterfaceTypeDesc;
begin
  Prog := AnalyseSrc(SrcInterfaceWithMethods);
  try
    ITD := TInterfaceTypeDesc(Prog.SymbolTable.FindType('IFoo'));
    AssertTrue('has DoIt',   ITD.HasMethod('DoIt'));
    AssertTrue('has GetVal', ITD.HasMethod('GetVal'));
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_ClassImplements_OK;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(SrcClassImplements);
  try
    { No exception = success }
    AssertNotNull('prog not nil', Prog);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_ClassImplements_MissingMethod_RaisesError;
begin
  AnalyseExpectError(SrcClassMissingMethod);
end;

procedure TInterfaceTests.TestSemantic_IntfCall_ArgTypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
    program P;
    type
      IG = interface
        function Scale(D: Float64; N: Int): Float64;
      end;
    var G: IG;
    begin
      if G <> nil then WriteLn(G.Scale('x', 4))
    end.
    ''');
end;

procedure TInterfaceTests.TestSemantic_IntfCall_TooManyArgs_RaisesError;
begin
  AnalyseExpectError(
    '''
    program P;
    type
      IG = interface
        procedure Run(N: Int);
      end;
    var G: IG;
    begin
      if G <> nil then G.Run(1, 2)
    end.
    ''');
end;

procedure TInterfaceTests.TestSemantic_IntfCall_IntArgToDoubleParam_OK;
begin
  AnalyseSrc(
    '''
    program P;
    type
      IG = interface
        function Scale(D: Float64; N: Int): Float64;
      end;
    var G: IG; K: Int;
    begin
      K := 2;
      if G <> nil then WriteLn(G.Scale(K, 4))
    end.
    ''').Free();
end;

procedure TInterfaceTests.TestSemantic_IntfCall_NonNegativeConstToUInt64_OK;
begin
  AnalyseSrc(
    '''
    program P;
    type
      IG = interface
        function Pick(A, B: UInt64; C: Boolean; out D: UInt64): Boolean;
      end;
    const
      Big = 4000000000;
    var G: IG; X: UInt64;
    begin
      X := 5;
      if G <> nil then WriteLn(G.Pick(X + 1, 100, False, X));
      if G <> nil then WriteLn(G.Pick(Big, 2 * 3, True, X))
    end.
    ''').Free();
end;

procedure TInterfaceTests.TestSemantic_IntfCall_NegativeConstToUInt64_RaisesError;
begin
  AnalyseExpectError(
    '''
    program P;
    type
      IG = interface
        procedure Put(A: UInt64);
      end;
    var G: IG;
    begin
      if G <> nil then G.Put(-1)
    end.
    ''');
end;

procedure TInterfaceTests.TestCodegen_IntfCall_IntArgToDoubleParam_Converted;
begin
  { the Integer K travels as a double in a float register: both backends
    classified it by the argument and passed the raw integer }
  AssertEquals('K is converted for the Float64 parameter', '',
    AsmMissing(
      '''
    program P;
    type
      IG = interface
        function Scale(D: Float64; N: Int32): Float64;
      end;
    var G: IG; K: Int32;
    begin
      K := 2;
      if G <> nil then WriteLn(G.Scale(K, 4))
    end.
    ''',
      #9'movslq K(%rip), %rax'#10#9'cvtsi2sdq %rax, %xmm0',
      #9'scvtf d0, x0'#10#9'fmov x0, d0'));
end;

procedure TInterfaceTests.TestSemantic_ClassWithInterfaceAsFirstParent_OK;
begin
  { TFoo = class(IFoo) should succeed: IFoo is moved to ImplementsNames and
    TObject is implicitly added as the class parent. }
  AnalyseSrc(SrcClassInterfaceOnlyParent).Free();
end;

procedure TInterfaceTests.TestSemantic_ClassWithInterfaceAsFirstParent_InheritsFromTObject;
var
  Prog: TProgram;
  RT:   TRecordTypeDesc;
begin
  Prog := AnalyseSrc(SrcClassInterfaceOnlyParent);
  try
    RT := TRecordTypeDesc(Prog.SymbolTable.FindType('TFoo'));
    AssertNotNull('TFoo type exists', RT);
    { When interface-only parent is specified, TObject vtable must be copied
      so the vptr slot is present and field offsets start at offset 8. }
    AssertTrue('TFoo has a vtable (vptr from TObject)', RT.HasVTable());
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic — is/as with interface types                                }
{ ------------------------------------------------------------------ }

procedure TInterfaceTests.TestSemantic_IsExpr_Interface_OK;
begin
  AnalyseSrc(SrcIsExprInterface).Free();
end;

procedure TInterfaceTests.TestSemantic_IsExpr_Interface_ResultIsBoolean;
var
  Prog: TProgram;
  IE:   TIsExpr;
begin
  Prog := AnalyseSrc(SrcIsExprInterface);
  try
    { Stmts[0] = T := TFoo.Create; Stmts[1] = R := T is IFoo }
    IE := TIsExpr(TAssignment(Prog.Block.Stmts[1]).Expr);
    AssertNotNull('resolved type', IE.ResolvedType);
    AssertEquals('result is Boolean', Ord(tyBoolean), Ord(IE.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_AsExpr_Interface_OK;
begin
  AnalyseSrc(SrcAsExprInterface).Free();
end;

procedure TInterfaceTests.TestSemantic_AsExpr_Interface_ResultType;
var
  Prog: TProgram;
  AE:   TAsExpr;
begin
  Prog := AnalyseSrc(SrcAsExprInterface);
  try
    { Stmts[0] = T := TFoo.Create; Stmts[1] = F := T as IFoo }
    AE := TAsExpr(TAssignment(Prog.Block.Stmts[1]).Expr);
    AssertNotNull('resolved type', AE.ResolvedType);
    AssertEquals('result kind is tyInterface', Ord(tyInterface), Ord(AE.ResolvedType.Kind));
    AssertEquals('result type name is IFoo', 'IFoo', AE.ResolvedType.Name);
  finally
    Prog.Free();
  end;
end;

{ BUG-20260920-cyclic-intf-inheritance-hangs: a cycle in the parent chain
  hung the compiler; it is a semantic error naming the chain. }
procedure TInterfaceTests.TestSemantic_ClassBeforeItsInterface_ChecksMethods;
var
  Msg: string;
begin
  Msg := SemanticError('''
      program P;
      type
        TC = class(TObject, IA) function A(): Int; end;
        IA = interface function A(): Int; function Lacks(): Int; end;
      function TC.A(): Int; begin Result := 1 end;
      begin
      end.
      ''');
  AssertTrue('its own: ' + Msg, Pos('Class ''TC'' does not implement ' +
    'method ''Lacks'' from interface ''IA''', Msg) >= 0);
  Msg := SemanticError('''
      program P;
      type
        IA = interface(IB) function A(): Int; end;
        TC = class(TObject, IA) function A(): Int; end;
        IB = interface function Lacks(): Int; end;
      function TC.A(): Int; begin Result := 1 end;
      begin
      end.
      ''');
  AssertTrue('its parent''s: ' + Msg, Pos('Class ''TC'' does not implement ' +
    'method ''Lacks'' from interface ''IA''', Msg) >= 0);
end;

procedure TInterfaceTests.TestSemantic_GenericClass_LacksInterfaceMethod;
var
  Msg: string;
begin
  { it ended in an internal error of the code generator }
  Msg := SemanticError('''
      program P;
      type
        IVal = interface function Get(): Int; end;
        TG<T> = class(TObject, IVal) X: T; end;
      var V: TG<Int>;
      begin
        V := TG<Int>.Create()
      end.
      ''');
  AssertTrue(Msg, Pos('does not implement method ''Get'' from interface ' +
    '''IVal''', Msg) >= 0);
end;

procedure TInterfaceTests.TestSemantic_InterfaceMethod_OtherSignature_Rejected;
var
  Msg: string;
begin
  { it was called with what the interface declares }
  Msg := SemanticError('''
      program m1;
      type
        TS = record X, Y, Z: Int64; end;
        IA = interface procedure P(A: TS); end;
        TK = class(TObject, IA)
          type TS = record X: Int64; end;
          procedure P(A: TS);
        end;
      procedure TK.P(A: TS); begin WriteLn('p ', A.X) end;
      var X: IA; U: TS;
      begin
        X := TK.Create(); U.X := 42; X.P(U);
      end.
      ''');
  AssertTrue('m1: ' + Msg, Pos(
    'from interface ''IA'': its ''P'' is declared (TK.TS)',
    Msg) >= 0);
  Msg := SemanticError('''
      program m2;
      type
        TS = record X, Y, Z: Int64; end;
        TT = record X: Int64; end;
        IA = interface procedure P(A: TS); end;
        TK = class(TObject, IA)
          procedure P(A: TT);
        end;
      procedure TK.P(A: TT); begin WriteLn('p ', A.X) end;
      var X: IA; U: TS;
      begin
        X := TK.Create(); U.X := 42; X.P(U);
      end.
      ''');
  AssertTrue('m2: ' + Msg, Pos(
    'from interface ''IA'': its ''P'' is declared (TT)',
    Msg) >= 0);
  Msg := SemanticError('''
      program B6;
      type
        TS = record X, Y, Z: Int64; end;
        IA = interface function P: TS; end;
        TK = class(TObject, IA)
          type TS = record X: Int64; end;
          function P: TS;
        end;
      function TK.P: TS; begin Result.X := 4 end;
      var X: IA;
      begin X := TK.Create(); WriteLn(X.P().Z) end.
      ''');
  AssertTrue('B6: ' + Msg, Pos(
    'from interface ''IA'': its ''P'' is declared (): TS',
    Msg) >= 0);
  Msg := SemanticError('''
      program q9;
      type
        IA = interface function F(): Int; end;
        TK = class(TObject, IA) function F(): string; end;
      function TK.F(): string; begin Result := 'a' end;
      begin end.
      ''');
  AssertTrue('q9: ' + Msg, Pos(
    'from interface ''IA'': its ''F'' is declared (): string',
    Msg) >= 0);
end;

procedure TInterfaceTests.TestSemantic_Override_OtherSignature_Rejected;
var
  Msg: string;
begin
  { it was called with what the ancestor declares }
  Msg := SemanticError('''
      program m3;
      type
        TS = record X, Y, Z: Int64; end;
        TB = class procedure P(A: TS); virtual; end;
        TK = class(TB)
          type TS = record X: Int64; end;
          procedure P(A: TS); override;
        end;
      procedure TB.P(A: TS); begin end;
      procedure TK.P(A: TS); begin WriteLn('p ', A.X) end;
      var X: TB; U: TS;
      begin
        X := TK.Create(); U.X := 42; X.P(U);
      end.
      ''');
  AssertTrue('m3: ' + Msg, Pos(
    '''TK.P'' does not match the method of ''TB'' it overrides',
    Msg) >= 0);
  Msg := SemanticError('''
      program q6;
      type
        TB = class function P(A: Int): Int; virtual; end;
        TK = class(TB) function P(A, B: Int): string; override; end;
      function TB.P(A: Int): Int; begin Result := A end;
      function TK.P(A, B: Int): string; begin Result := 'k' end;
      var X: TB;
      begin X := TK.Create(); WriteLn(X.P(4)) end.
      ''');
  AssertTrue('q6: ' + Msg, Pos(
    '''TK.P'' does not match the method of ''TB'' it overrides',
    Msg) >= 0);
  Msg := SemanticError('''
      program E2;
      type
        TB = class constructor Create(A: Int); virtual; end;
        TK = class(TB) constructor Create(A: string); override; end;
        TC = class of TB;
      constructor TB.Create(A: Int); begin WriteLn('b', A) end;
      constructor TK.Create(A: string); begin WriteLn('k') ; WriteLn(Length(A)) end;
      var C: TC;
      begin C := TK; C.Create(5) end.
      ''');
  AssertTrue('E2: ' + Msg, Pos(
    '''TK.Create'' does not match the method of ''TB'' it overrides',
    Msg) >= 0);
  Msg := SemanticError('''
      program q10;
      type
        TB = class procedure P(A: string); virtual; end;
        TK<T> = class(TB) procedure P(A: T); override; end;
      procedure TB.P(A: string); begin end;
      procedure TK<T>.P(A: T); begin end;
      var X: TK<string>; Y: TK<Int>;
      begin X := TK<string>.Create(); Y := TK<Int>.Create() end.
      ''');
  AssertTrue('q10: ' + Msg, Pos(
    '''TK<Int64>.P'' does not match the method of ''TB'' it overrides',
    Msg) >= 0);
end;

procedure TInterfaceTests.TestSemantic_CyclicGenericIntf_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
      program P;
      type
        IB = interface(IG<Int>) end;
        IG<T> = interface(IB) function A(): T; end;
      begin
      end.
      ''');
  AssertTrue(Msg, Pos('Cyclic interface inheritance: IB -> IG<', Msg) >= 0);
end;

procedure TInterfaceTests.TestSemantic_CyclicIntfInheritance_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
      program P;
      type
        IA = interface(IB)
          function GetA: Int;
        end;
        IB = interface(IA)
          function GetB: Int;
        end;
        TImpl = class(IA)
          function GetA: Int;
          begin Result := 1 end;
          function GetB: Int;
          begin Result := 2 end;
        end;
      var
        X: IA;
      begin
        X := TImpl.Create();
        WriteLn(X.GetA())
      end.
      ''');
  AssertTrue('two-link cycle: ' + Msg,
    Pos('Cyclic interface inheritance: IA -> IB -> IA', Msg) >= 0);
  Msg := SemanticError('''
      program P;
      type
        IA = interface(IA)
          function GetA: Int;
        end;
      begin
      end.
      ''');
  AssertTrue('self-parent: ' + Msg,
    Pos('Cyclic interface inheritance: IA -> IA', Msg) >= 0);
  Msg := SemanticError('''
      program P;
      type
        IA = interface(IC) end;
        IB = interface(IA) end;
        IC = interface(IB) end;
      begin
      end.
      ''');
  AssertTrue('three-link cycle: ' + Msg,
    Pos('Cyclic interface inheritance: IA -> IC -> IB -> IA', Msg) >= 0);
  AssertEquals('an acyclic chain is still accepted', '', SemanticError('''
      program P;
      type
        IA = interface function GetA: Int; end;
        IB = interface(IA) function GetB: Int; end;
        IC = interface(IB) end;
      begin
      end.
      '''));
end;

procedure TInterfaceTests.TestSemantic_CyclicGenericIntfInheritance_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
      program P;
      type
        IA<T> = interface(IB<T>)
          function GetA: T;
        end;
        IB<T> = interface(IA<T>)
          function GetB: T;
        end;
      var
        X: IA<Int32>;
      begin
        X := nil
      end.
      ''');
  AssertTrue('generic cycle: ' + Msg, Pos(
    'Cyclic interface inheritance: IA<Int32> -> IB<Int32> -> IA<Int32>',
    Msg) >= 0);
end;

{ ------------------------------------------------------------------ }
{ Semantic — IInterface built-in                                       }
{ ------------------------------------------------------------------ }

procedure TInterfaceTests.TestSemantic_IInterface_Registered;
var
  Prog: TProgram;
  Sym:  TSymbol;
begin
  Prog := AnalyseSrc('program P; begin end.');
  try
    Sym := Prog.SymbolTable.Lookup('IInterface');
    AssertNotNull('IInterface symbol exists', Sym);
    AssertEquals('IInterface is skType', Ord(skType), Ord(Sym.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_IInterface_IsInterfaceKind;
var
  Prog: TProgram;
  TD:   TTypeDesc;
begin
  Prog := AnalyseSrc('program P; begin end.');
  try
    TD := Prog.SymbolTable.FindType('IInterface');
    AssertNotNull('IInterface type exists', TD);
    AssertEquals('kind is tyInterface', Ord(tyInterface), Ord(TD.Kind));
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ ARC on interface references                                          }
{ ------------------------------------------------------------------ }

const
{ ------------------------------------------------------------------ }
{ Supports() intrinsic tests                                         }
{ ------------------------------------------------------------------ }

const
  SrcSupportsTwoArg =
    'program P;'                                              + #10 +
    'type'                                                    + #10 +
    '  IFoo = interface'                                      + #10 +
    '    procedure DoIt;'                                     + #10 +
    '  end;'                                                  + #10 +
    '  TFoo = class(TObject, IFoo)'                           + #10 +
    '    procedure DoIt;'                                     + #10 +
    '  end;'                                                  + #10 +
    'procedure TFoo.DoIt(); begin end;'                         + #10 +
    'var Obj: TObject;'                                       + #10 +
    '    B: Boolean;'                                         + #10 +
    'begin'                                                   + #10 +
    '  Obj := TFoo.Create();'                                   + #10 +
    '  B := Supports(Obj, IFoo);'                             + #10 +
    '  Obj.Free()'                                              + #10 +
    'end.';

  SrcSupportsThreeArg =
    'program P;'                                              + #10 +
    'type'                                                    + #10 +
    '  IFoo = interface'                                      + #10 +
    '    procedure DoIt;'                                     + #10 +
    '  end;'                                                  + #10 +
    '  TFoo = class(TObject, IFoo)'                           + #10 +
    '    procedure DoIt;'                                     + #10 +
    '  end;'                                                  + #10 +
    'procedure TFoo.DoIt(); begin end;'                         + #10 +
    'var Obj: TObject;'                                       + #10 +
    '    F: IFoo;'                                            + #10 +
    '    B: Boolean;'                                         + #10 +
    'begin'                                                   + #10 +
    '  Obj := TFoo.Create();'                                   + #10 +
    '  B := Supports(Obj, IFoo, F);'                          + #10 +
    '  Obj.Free()'                                              + #10 +
    'end.';

  SrcSupportsNonIntf =
    'program P;'                                              + #10 +
    'type'                                                    + #10 +
    '  TFoo = class(TObject)'                                 + #10 +
    '  end;'                                                  + #10 +
    'var Obj: TObject;'                                       + #10 +
    '    B: Boolean;'                                         + #10 +
    'begin'                                                   + #10 +
    '  Obj := TFoo.Create();'                                   + #10 +
    '  B := Supports(Obj, TFoo);'                             + #10 +
    '  Obj.Free()'                                              + #10 +
    'end.';

procedure TInterfaceTests.TestParse_Supports_TwoArg_ProducesSupportsExpr;
var Prog: TProgram;
    Assign: TAssignment;
    SE: TSupportsExpr;
begin
  Prog := ParseSrc(SrcSupportsTwoArg);
  try
    { assignment: B := Supports(Obj, IFoo) — index 1 (after Obj := TFoo.Create) }
    Assign := TAssignment(Prog.Block.Stmts[1]);
    AssertTrue('rhs is TSupportsExpr', Assign.Expr is TSupportsExpr);
    SE := TSupportsExpr(Assign.Expr);
    AssertEquals('interface name', 'IFoo', SE.IntfTypeName);
    AssertEquals('no out-var', '', SE.OutVarName);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestParse_Supports_ThreeArg_ProducesSupportsExpr;
var Prog: TProgram;
    Assign: TAssignment;
    SE: TSupportsExpr;
begin
  Prog := ParseSrc(SrcSupportsThreeArg);
  try
    Assign := TAssignment(Prog.Block.Stmts[1]);
    AssertTrue('rhs is TSupportsExpr', Assign.Expr is TSupportsExpr);
    SE := TSupportsExpr(Assign.Expr);
    AssertEquals('interface name', 'IFoo', SE.IntfTypeName);
    AssertEquals('out-var name', 'F', SE.OutVarName);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_Supports_TwoArg_ResultIsBoolean;
var Prog: TProgram;
    Assign: TAssignment;
    SE: TSupportsExpr;
begin
  Prog := AnalyseSrc(SrcSupportsTwoArg);
  try
    Assign := TAssignment(Prog.Block.Stmts[1]);
    SE := TSupportsExpr(Assign.Expr);
    AssertTrue('ResolvedType set', SE.ResolvedType <> nil);
    AssertEquals('result is Boolean', 'Boolean', SE.ResolvedType.Name);
    AssertTrue('ResolvedIntfType set', SE.ResolvedIntfType <> nil);
    AssertEquals('intf type is IFoo', 'IFoo', SE.ResolvedIntfType.Name);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_Supports_ThreeArg_ResultIsBoolean;
var Prog: TProgram;
    Assign: TAssignment;
    SE: TSupportsExpr;
begin
  Prog := AnalyseSrc(SrcSupportsThreeArg);
  try
    Assign := TAssignment(Prog.Block.Stmts[1]);
    SE := TSupportsExpr(Assign.Expr);
    AssertTrue('ResolvedType set', SE.ResolvedType <> nil);
    AssertEquals('result is Boolean', 'Boolean', SE.ResolvedType.Name);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_Supports_NonInterface_RaisesError;
begin
  AnalyseExpectError(SrcSupportsNonIntf);
end;

{ ------------------------------------------------------------------ }
{ Interface argument passing — non-identifier expressions              }
{ ------------------------------------------------------------------ }

{ Regression (issue #64): inside a method body, an interface-typed field
  must shadow a same-named global variable.  The semantic analyser previously
  found the global 'im: Tmi' and reported a type-mismatch instead of
  recognising 'im' as the field 'im: Iprinter' of the enclosing class. }
procedure TInterfaceTests.TestSemantic_InterfaceField_ShadowsGlobal_OK;
begin
  { Must not raise ESemanticError }
  AnalyseSrc(SrcInterfaceFieldShadowsGlobal).Free();
end;

const
  SrcIntfProperty =
    '''
        program P;
        type
          IInter = interface
            function GetValue(): Int;
            procedure SetValue(AValue: Int);
            property Value: Int read GetValue write SetValue;
          end;
          TFace = class(TObject, IInter)
            FVal: Int;
            function GetValue(): Int;
            procedure SetValue(AValue: Int);
          end;
        function TFace.GetValue(): Int;
        begin
          Result := FVal;
        end;
        procedure TFace.SetValue(AValue: Int);
        begin
          FVal := AValue;
        end;
        var
          I: IInter;
        begin
          I := TFace.Create();
          I.Value := 13;
          WriteLn(I.Value);
        end.
        ''';

procedure TInterfaceTests.TestParse_Interface_WithProperty;
var Prog: TProgram;
begin
  Prog := ParseSrc(SrcIntfProperty);
  AssertNotNil('interface with property parses', Prog);
  Prog.Free();
end;

procedure TInterfaceTests.TestSemantic_InterfaceProperty_Registered;
var
  Prog: TProgram;
  Sym:  TSymbol;
  Intf: TInterfaceTypeDesc;
begin
  Prog := AnalyseSrc(SrcIntfProperty);
  try
    Sym := Prog.SymbolTable.Lookup('IInter');
    AssertNotNil('IInter registered', Sym);
    Intf := TInterfaceTypeDesc(Sym.TypeDesc);
    AssertNotNil('property Value found', Intf.FindProperty('Value'));
    AssertEquals('read accessor', 'GetValue', Intf.FindProperty('Value').ReadMethod);
    AssertEquals('write accessor', 'SetValue', Intf.FindProperty('Value').WriteMethod);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_InterfaceProperty_UnknownAccessor_RaisesError;
var
  Prog: TProgram;
  A:    TSemanticAnalyser;
  Got:  Boolean;
begin
  Prog := ParseSrc('''
      program P;
      type
        IInter = interface
          function GetValue(): Int;
          property Value: Int read NoSuchMethod;
        end;
      begin
      end.
      ''');
  A := TSemanticAnalyser.Create();
  Got := False;
  try
    try
      A.Analyse(Prog);
    except
      on E: ESemanticError do Got := True;
    end;
  finally
    A.Free();
    Prog.Free();
  end;
  AssertTrue('unknown accessor rejected', Got);
end;

procedure TInterfaceTests.TestSemantic_InterfaceProperty_WriteToReadOnly_RaisesError;
var
  Prog: TProgram;
  A:    TSemanticAnalyser;
  Got:  Boolean;
begin
  Prog := ParseSrc('''
      program P;
      type
        IInter = interface
          function GetValue(): Int;
          property Value: Int read GetValue;
        end;
        TFace = class(TObject, IInter)
          function GetValue(): Int;
        end;
      function TFace.GetValue(): Int;
      begin
        Result := 1;
      end;
      var I: IInter;
      begin
        I := TFace.Create();
        I.Value := 5;
      end.
      ''');
  A := TSemanticAnalyser.Create();
  Got := False;
  try
    try
      A.Analyse(Prog);
    except
      on E: ESemanticError do Got := True;
    end;
  finally
    A.Free();
    Prog.Free();
  end;
  AssertTrue('write to read-only interface property rejected', Got);
end;

procedure TInterfaceTests.TestSemantic_InterfaceProperty_InheritedFromParent_OK;
var
  Prog: TProgram;
  Sym:  TSymbol;
  Intf: TInterfaceTypeDesc;
begin
  Prog := AnalyseSrc('''
      program P;
      type
        IBase = interface
          function GetValue(): Int;
          property Value: Int read GetValue;
        end;
        IChild = interface(IBase)
          procedure Extra();
        end;
      begin
      end.
      ''');
  try
    Sym := Prog.SymbolTable.Lookup('IChild');
    Intf := TInterfaceTypeDesc(Sym.TypeDesc);
    AssertNotNil('child sees parent property', Intf.FindProperty('Value'));
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Regression — interface idents as values; interface-returning        }
{ interface-method calls                                              }
{ ------------------------------------------------------------------ }

const
{ ------------------------------------------------------------------ }
{ Regression — itab-dispatch argument ABI; discarded sret returns     }
{ ------------------------------------------------------------------ }

const
{ ------------------------------------------------------------------ }
{ Forward interface declarations                                      }
{ ------------------------------------------------------------------ }

procedure TInterfaceTests.TestSemantic_ForwardInterface_CompletedByFullDecl;
var
  Prog: TProgram;
begin
  { `IFoo = interface;` forward stub completed later in the same scope. }
  Prog := AnalyseSrc(
    '''
        program P;
        type
          IFoo = interface;
          IBar = interface
            function GetFoo: IFoo;
          end;
          IFoo = interface
            function GetBar: IBar;
          end;
        begin
        end.
        ''');
  try
    AssertTrue('forward interface completed by full decl analyses OK',
      Prog <> nil);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_ForwardInterface_Unresolved_RaisesError;
begin
  { A forward interface never completed in the scope is an error. }
  AnalyseExpectError(
    '''
        program P;
        type
          IFoo = interface;
        begin
        end.
        ''');
end;

procedure TInterfaceTests.TestCodegen_ProgramIntfGlobal_DefinedWithoutAssignment;
const
  Src = '''
    program P;
    type
      IGreet = interface
        function Hi(): string;
      end;
    var
      G: IGreet;
    procedure Fill(var X: IGreet); begin X := nil end;
    begin
      Fill(G)
    end.
    ''';
begin
  AssertEquals('the global''s storage is defined', '',
    AsmMissing(Src, 'G.0obj:', '_g.G:'));
end;

procedure TInterfaceTests.TestSemantic_InterfaceIndexedProperty_LowersToAccessorCalls;
const
  Src = '''
    program P;
    type
      IV = interface
        function GetV(I: Int32): Float64;
        procedure SetV(I: Int32; V: Float64);
        property Vals[I: Int32]: Float64 read GetV write SetV;
      end;
    var X: IV; D: Float64;
    begin
      X.Vals[2] := 1.5;
      D := X.Vals[3];
    end.
    ''';
var
  Prog: TProgram;
  SA: TSemanticAnalyser;
  FA: TFieldAssignment;
  Rhs: TASTExpr;
begin
  Prog := ParseSrc(Src);
  SA := TSemanticAnalyser.Create();
  try
    SA.Analyse(Prog);
    FA := TFieldAssignment(Prog.Block.Stmts.Items[0]);
    AssertTrue('write lowered to a setter call',
      FA.SetterCall is TMethodCallStmt);
    AssertEquals('setter', 'SetV', TMethodCallStmt(FA.SetterCall).Name);
    AssertEquals('setter args (index, value)', 2,
      TMethodCallStmt(FA.SetterCall).Args.Count);
    Rhs := TAssignment(Prog.Block.Stmts.Items[1]).Expr;
    AssertTrue('read lowered to a getter call', Rhs is TMethodCallExpr);
    AssertEquals('getter', 'GetV', TMethodCallExpr(Rhs).Name);
    AssertEquals('getter args (index)', 1, TMethodCallExpr(Rhs).Args.Count);
    AssertEquals('read type', 'Float64', Rhs.ResolvedType.Name);
  finally
    SA.Free();
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestCodegen_IntfAndMetaclassFieldOfCallResult;
const
  Src = '''
      program P;
      type
        IThing = interface
          function Name(): string;
        end;
        TA = class end;
        TAC = class of TA;
        TObj = class
          FI: IThing;
          FC: TAC;
        end;
      function MkObj(): TObj;
      begin
        Result := TObj.Create()
      end;
      var B: Boolean;
      begin
        B := (MkObj().FI <> nil) and (MkObj().FC = TA)
      end.
      ''';
begin
  AssertEquals('both reads compile', '',
    AsmMissing(Src, 'callq MkObj', 'bl _MkObj'));
end;

procedure TInterfaceTests.TestCodegen_IntfCall_ClassArgNarrowedToParamIntf;
const
  Src = '''
      program P;
      type
        IName = interface
          function Name(): string;
        end;
        TNamed = class(TObject, IName)
          function Name(): string;
        end;
        ISvc = interface
          procedure Greet(N: IName);
        end;
      function TNamed.Name(): string; begin Result := 'n' end;
      var S: ISvc; N: TNamed;
      begin
        S.Greet(N)
      end.
      ''';
begin
  AssertEquals('the only narrowing is the argument', '',
    AsmMissing(Src, 'leaq itab.TNamed.IName(%rip)',
      '_itab.TNamed.IName@PAGEOFF'));
end;

procedure TInterfaceTests.TestCodegen_ProcFieldCall_AggregateResult;
const
  Src = '''
      program P;
      type
        IThing = interface
          function N(): Int;
        end;
        TBig = record A, B, C: Int64; end;
        TIFac = function(): IThing of object;
        TRFac = function(): TBig of object;
        THold = class
          FI: TIFac;
          FR: TRFac;
          procedure Run();
        end;
      procedure THold.Run();
      var I: IThing; R: TBig;
      begin
        I := FI();
        R := FR()
      end;
      var H: THold; I: IThing; R: TBig;
      begin
        H := THold.Create();
        I := H.FI();
        R := H.FR()
      end.
      ''';
begin
  { a procedural-field call whose result comes back through the hidden
    result buffer (an interface, a record over 16 bytes): both receiver
    forms compile on both ISAs }
  AssertEquals('proc-field aggregate results compile', '',
    AsmMissing(Src, 'callq', 'blr'));
end;

procedure TInterfaceTests.TestCodegen_AsCast_IntoFieldAndVarParam;
const
  Src = '''
      program P;
      type
        IThing = interface
          function N(): Int;
        end;
        THold = class
          FS: IThing;
          procedure SetFrom(O: TObject);
        end;
      procedure THold.SetFrom(O: TObject);
      begin
        FS := O as IThing
      end;
      procedure ByVar(O: TObject; var X: IThing);
      begin
        X := O as IThing
      end;
      begin
      end.
      ''';
begin
  { an as-cast stored into a field of Self or a var parameter: arm64
    stopped with 'as-cast into this interface target', x86-64 with an
    unsupported-RHS error }
  AssertEquals('as-cast targets compile', '',
    AsmMissing(Src, 'callq _GetItab', 'bl __GetItab'));
end;

procedure TInterfaceTests.TestCodegen_StackSpilledIntfArg_ClassValueUsesClassItab;
const
  Src = '''
      program P;
      type
        IThing = interface
          function N(): Int;
        end;
        TThing = class(TObject, IThing)
          function N(): Int;
        end;
      function TThing.N(): Int;
      begin
        Result := 1
      end;
      procedure Many(A, B, C, D, E: Int; X, Y, Z: IThing);
      begin
      end;
      var T: TThing;
      begin
        T := TThing.Create();
        Many(1, 2, 3, 4, 5, T, T, T)
      end.
      ''';
var
  AsmText: string;
begin
  { Z spills to the stack: its itab is the class's static one, not a slot
    named after the variable (T.0itab never existed; the link went dynamic
    to find it and the program crashed) }
  AsmText := GenAsm(Src, TargetX86_64);
  AssertTrue('no T.0itab', Pos('T.0itab', AsmText) < 0);
  AssertEquals('class itab on both ISAs', '',
    AsmMissing(Src, 'itab.TThing.', 'itab.TThing.'));
end;

procedure TInterfaceTests.TestSemantic_PointerToInterface_Rejected;
const
  Head = '''
      program P;
      type
        IThing = interface
          function N(): Int;
        end;
      procedure Take(const X: IThing);
      begin
      end;
      var Ptr: Pointer; I: IThing;
      begin
      ''';
var
  Msg: string;
begin
  Msg := SemanticError(Head + 'I := Ptr end.');
  AssertTrue('assignment rejected: ' + Msg,
    Pos('Pointer', Msg) >= 0);
  Msg := SemanticError(Head + 'Take(Ptr) end.');
  AssertTrue('argument rejected: ' + Msg, Pos('Pointer', Msg) >= 0);
  AssertEquals('interface to Pointer is fine', '',
    SemanticError(Head + 'Ptr := I end.'));
  AssertEquals('nil is fine', '', SemanticError(Head + 'I := nil end.'));
end;

procedure TInterfaceTests.TestSemantic_InterfaceCast_CheckedConversion;
const
  Head = '''
      program P;
      type
        IBase = interface
          function A(): Int;
        end;
        IDer = interface(IBase)
          function B(): Int;
        end;
        IOther = interface
          function C(): Int;
        end;
        TImp = class(TObject, IDer)
          function A(): Int;
          function B(): Int;
        end;
        TNo = class end;
      function TImp.A(): Int;
      begin
        Result := 1
      end;
      function TImp.B(): Int;
      begin
        Result := 2
      end;
      var O: TImp; N: TNo; D: IDer; B: IBase; X: IOther; Ptr: Pointer;
      begin
      ''';
var
  Msg: string;
begin
  AssertEquals('class implementing it', '', SemanticError(Head + 'B := IBase(O) end.'));
  AssertEquals('same interface', '', SemanticError(Head + 'B := IBase(B) end.'));
  AssertEquals('descendant interface', '', SemanticError(Head + 'B := IBase(D) end.'));
  AssertEquals('nil', '', SemanticError(Head + 'B := IBase(nil) end.'));
  Msg := SemanticError(Head + 'X := IOther(D) end.');
  AssertTrue('unrelated interface rejected: ' + Msg, Pos('as IOther', Msg) >= 0);
  Msg := SemanticError(Head + 'D := IDer(B) end.');
  AssertTrue('ancestor to descendant rejected: ' + Msg, Pos('as IDer', Msg) >= 0);
  Msg := SemanticError(Head + 'X := IOther(N) end.');
  AssertTrue('class not implementing it rejected: ' + Msg,
    Pos('as IOther', Msg) >= 0);
  Msg := SemanticError(Head + 'B := IBase(Ptr) end.');
  AssertTrue('Pointer rejected: ' + Msg, Pos('IBase', Msg) >= 0);
end;

procedure TInterfaceTests.TestCodegen_InterfaceCast_LowersAsItsOperand;
const
  Src = '''
      program P;
      type
        IBase = interface
          function A(): Int;
        end;
        IDer = interface(IBase)
          function B(): Int;
        end;
        IOther = interface
          function C(): Int;
        end;
        TImp = class(TObject, IDer)
          function A(): Int;
          function B(): Int;
        end;
        TNo = class end;
      function TImp.A(): Int;
      begin
        Result := 1
      end;
      function TImp.B(): Int;
      begin
        Result := 2
      end;
      var O: TImp; N: TNo; D: IDer; B: IBase; X: IOther; Ptr: Pointer;
      begin
        O := TImp.Create();
        B := IBase(O);
        D := O;
        B := IBase(D);
        WriteLn(IBase(D).A(), IBase(O).A())
      end.
      ''';
begin
  { the cast is replaced by its operand, which every consumer already
    lowers into an interface target: a class value takes its static itab }
  AssertEquals('casts compile on both ISAs', '',
    AsmMissing(Src, 'itab.TImp.', 'itab.TImp.'));
end;

procedure TInterfaceTests.TestCodegen_ExternalIntfReturningCall_UsesResultBuffer;
const
  Src = '''
      program P;
      type
        IThing = interface
          function N(): Int;
        end;
      function ExtMake(): IThing; external name 'RealMake';
      var I: IThing;
      begin
        I := ExtMake()
      end.
      ''';
begin
  { the result buffer goes in the hidden-pointer register (x8 / %rdi):
    on x86-64 its address is saved below it and loaded as EmitCall's
    hidden argument }
  AssertEquals('external interface call', '',
    AsmMissing(Src, #9'movq %rsp, %rax'#10#9'pushq %rax',
      #9'bl _RealMake'#10#9'sub x9, x29, #'));
  AssertEquals('external interface call loads %rdi', '',
    AsmMissing(Src, #9'movq 0(%rsp), %rdi'#10#9'addq $16, %rsp'#10#9 +
      'subq $8, %rsp'#10#9'callq RealMake',
      #9'bl _RealMake'#10#9'sub x9, x29, #'));
  AssertTrue('arm64 sets x8', Pos(#9'sub x8, x29, #',
    GenAsm(Src, TargetArm64)) >= 0);
end;

procedure TInterfaceTests.TestCodegen_WeakInterfaceField_RegistersInWeakTable;
const
  Src = '''
      program P;
      type
        IThing = interface
          function N(): Int;
        end;
        THold = class
          [Weak] FW: IThing;
          procedure SetW(const X: IThing);
        end;
      procedure THold.SetW(const X: IThing);
      begin
        FW := X
      end;
      var H: THold; I: IThing;
      begin
        H := THold.Create();
        H.FW := I
      end.
      ''';
begin
  AssertEquals('weak interface field stores register the slot', '',
    AsmMissing(Src, 'callq _WeakAssign', 'bl __WeakAssign'));
end;

procedure TInterfaceTests.TestCodegen_VarIntfParam_TakesOneRegister;
var
  AsmT: string;
begin
  AsmT := GenAsm('''
    program P;
    type
      IGr = interface function Hi(): Int; end;
    procedure Q(A: IGr; B: IGr; var C: IGr; out D: IGr); begin end;
    begin
    end.
    ''', TargetX86_64);
  AssertTrue('D is spilled from %r9 into its own frame slot',
    Pos(#9'movq %r9, -', AsmT) >= 0);
  AssertTrue('nothing is spilled over the caller''s frame',
    Pos(#9'movq %r9, 16(%rbp)', AsmT) < 0);
end;

const
  BareIntfDecls = '''
    program P;
    type
      IShape = interface
        function Area: Int;
        function GetSides: Int;
        property Sides: Int read GetSides;
      end;
      TSquare = class(TObject, IShape)
        function Area: Int;
        function GetSides: Int;
      end;
      THolder = record
        F: IShape;
      end;
    function TSquare.Area: Int; begin Result := 4 end;
    function TSquare.GetSides: Int; begin Result := 4 end;

    ''';

procedure TInterfaceTests.TestSemantic_BareIntfMethod_Variable_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError(BareIntfDecls + '''
    function ViaIntf(const S: IShape): Int; begin Result := S.Area end;
    begin
    end.
    ''');
  AssertTrue('bare interface method rejected, got: ' + Msg,
    Pos('Bare reference to ''Area'' requires () for a call', Msg) >= 0);
end;

procedure TInterfaceTests.TestSemantic_BareIntfMethod_ChainedBase_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError(BareIntfDecls + '''
    function ViaRec(const R: THolder): Int; begin Result := R.F.Area end;
    begin
    end.
    ''');
  AssertTrue('bare interface method on a chained base rejected, got: ' + Msg,
    Pos('Bare reference to ''Area'' requires () for a call', Msg) >= 0);
end;

procedure TInterfaceTests.TestSemantic_BareIntfMethod_GenericT_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError(BareIntfDecls + '''
    function ViaT<T: IShape>(const S: T): Int; begin Result := S.Area end;
    var Q: TSquare;
    begin
      Q := TSquare.Create();
      WriteLn(ViaT<TSquare>(Q))
    end.
    ''');
  AssertTrue('bare method on a constrained T rejected, got: ' + Msg,
    Pos('Bare reference to ''Area'' requires () for a call', Msg) >= 0);
end;

procedure TInterfaceTests.TestSemantic_IntfMethodCallAndPropertyRead_Accepted;
begin
  AssertEquals('() call and bare property read accepted', '',
    SemanticError(BareIntfDecls + '''
    function ViaIntf(const S: IShape): Int;
    begin
      Result := S.Area() + S.Sides + S.GetSides()
    end;
    function ViaRec(const R: THolder): Int;
    begin
      Result := R.F.Area() + R.F.Sides
    end;
    function ViaT<T: IShape>(const S: T): Int; begin Result := S.Area() end;
    var Q: TSquare; H: THolder;
    begin
      Q := TSquare.Create();
      H.F := Q;
      WriteLn(ViaIntf(Q), ViaRec(H), ViaT<TSquare>(Q))
    end.
    '''));
end;

procedure TInterfaceTests.TestSemantic_PropertyHidesInheritedMethod_ReadsGetter;
var
  Prog: TProgram;
  Call: TProcCall;
  FA: TFieldAccessExpr;
begin
  Prog := Analyse('''
    program P;
    type
      IBase = interface
        function Size: Int;
      end;
      IShape = interface(IBase)
        function GetN: Int;
        property Size: Int read GetN;
      end;
      TBase = class
        function Size: Int;
      end;
      TShape = class(TBase)
        function GetN: Int;
        property Size: Int read GetN;
      end;
    function TBase.Size: Int; begin Result := 3 end;
    function TShape.GetN: Int; begin Result := 4 end;
    var X: IShape; C: TShape;
    begin
      WriteLn(X.Size);
      WriteLn(C.Size)
    end.
    ''');
  try
    Call := TProcCall(Prog.Block.Stmts.Items[0]);
    FA := TFieldAccessExpr(Call.Args.Items[0]);
    AssertEquals('interface read goes to the getter', 'GetN', FA.FieldName);
  finally
    Prog.Free();
  end;
end;

procedure TInterfaceTests.TestSemantic_ImplicitSelfIntfField_PropertyAndBareMethod;
const
  Decls = '''
    program P;
    type
      IShape = interface
        function Area: Int;
        function GetSides: Int;
        property Sides: Int read GetSides;
      end;
      THost = class
        FI: IShape;
        function Total: Int;
      end;

    ''';
var
  Msg: string;
begin
  AssertEquals('property read accepted', '', SemanticError(Decls + '''
    function THost.Total: Int; begin Result := FI.Sides end;
    begin
    end.
    '''));
  Msg := SemanticError(Decls + '''
    function THost.Total: Int; begin Result := FI.Area end;
    begin
    end.
    ''');
  AssertTrue('bare method rejected, got: ' + Msg,
    Pos('Bare reference to ''Area'' requires () for a call', Msg) >= 0);
end;


procedure TInterfaceTests.TestCodegen_ItabVirtualEntry_IsVTableThunk;
const
  Src = '''
      program P;
      type
        TBig = record
          A, B, C: Int64;
        end;
        IThing = interface
          function Name(): string;
          function Plain(): string;
          function Big(): TBig;
        end;
        TBase = class(TObject, IThing)
          function Name(): string; virtual;
          function Plain(): string;
          function Big(): TBig; virtual;
        end;
      function TBase.Name(): string; begin Result := 'B' end;
      function TBase.Plain(): string; begin Result := 'P' end;
      function TBase.Big(): TBig; begin Result.A := 1 end;
      var I: IThing;
      begin
        I := TBase.Create();
        WriteLn(I.Name())
      end.
      ''';
begin
  AssertEquals('itab entries: thunk, direct, thunk', '',
    AsmMissing(Src,
      'itab.TBase.IThing:'#10#9'.quad itab.TBase.IThing.ivt0'#10#9 +
        '.quad TBase..Plain'#10#9'.quad itab.TBase.IThing.ivt2',
      '_itab.TBase.IThing:'#10#9'.quad _itab.TBase.IThing.ivt0'#10#9 +
        '.quad _TBase..Plain'#10#9'.quad _itab.TBase.IThing.ivt2'));
  AssertEquals('the thunk loads Self''s vtable', '',
    AsmMissing(Src,
      'itab.TBase.IThing.ivt0:'#10#9'movq (%rdi), %r11',
      '_itab.TBase.IThing.ivt0:'#10#9'ldr x16, [x0]'));
  AssertEquals('an sret thunk finds Self after the buffer', '',
    AsmMissing(Src,
      'itab.TBase.IThing.ivt2:'#10#9'movq (%rsi), %r11',
      '_itab.TBase.IThing.ivt2:'#10#9'ldr x16, [x0]'));
end;

initialization
  RegisterTest(TInterfaceTests);

end.
