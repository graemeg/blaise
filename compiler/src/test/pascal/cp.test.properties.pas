{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.properties;

{ Tests for Pascal property declarations — field-backed and method-backed.
  Properties are transparent syntactic sugar: reads and writes redirect to
  a backing field or method accessor. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TPropertyTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
  published
    { a property read through a getter has no storage: it cannot be resized
      by SetLength or passed to a var parameter (both reached the backends and
      failed there); a field-backed property and a field still can }
    procedure TestSem_GetterPropertyIsNotAVariable;
    { BUG-20261219-property-index-type-unchecked }
    procedure TestSem_IndexOfAnotherType_Rejected;
    procedure TestSem_IndexOfTheType_Accepted;
    { BUG-20261219-property-accessor-unchecked: an accessor is a field or a
      method that reads, writes and is indexed by the property's types }
    procedure TestSem_AccessorMismatch_Rejected;
    procedure TestSem_AccessorMatch_Accepted;
    procedure TestSem_AccessorOfGeneric_Checked;
    { an indexed read whose index is a float or a record is the getter CALL
      (Obj.GetP(I)), so the index travels by its ABI class: the backends'
      getter paths carried it in one integer register (arm64 refused it,
      x86-64 crashed on a float literal) }
    procedure TestSem_FloatAndRecordIndexRead_IsGetterCall;
    { properties in records (Delphi/FPC advanced records): parsed into the
      record's property list; a method-backed read and write are the record
      method calls, which take the receiver by address }
    procedure TestParse_RecordProperty;
    procedure TestSem_RecordProperty_AccessIsRecordMethodCall;
    { F()[I] := V writes through the default property of the class or record
      F returns (as FPC and Delphi accept it): the setter call on the result.
      On a record result the setter changes a discarded temporary, so it is
      legal with a warning; storage (an array element) gets none }
    procedure TestSem_DefaultPropWriteOnCallResult_IsSetterCall;
    procedure TestSem_DefaultPropWriteOnRecordTemp_Warns;
    { a FIELD write into a record call result (F().X, F().Inner.X, F().SA[I])
      is lost with the temporary: an error, as in FPC (it compiled silently).
      A dynamic-array element or an object field reached through it is shared
      storage and stays legal; a setter-backed property warns }
    procedure TestSem_FieldWriteOnRecordTemp_IsError;
    { ------------------------------------------------------------------ }
    { Parser                                                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_Property_FieldBackedReadOnly;
    procedure TestParse_Property_FieldBackedReadWrite;
    procedure TestParse_Property_MethodBackedRead;
    procedure TestParse_Property_MethodBackedReadWrite;
    procedure TestParse_Property_CountInClassDef;

    { ------------------------------------------------------------------ }
    { Semantic — field-backed                                              }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Property_FieldBacked_OK;
    procedure TestSemantic_Property_FieldBacked_TypeResolved;
    procedure TestSemantic_Property_ReadOnly_WriteRaisesError;
    procedure TestSemantic_Property_ReadWrite_OK;

    { ------------------------------------------------------------------ }
    { Semantic — method-backed                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Property_MethodBacked_OK;
    procedure TestSemantic_Property_MethodBacked_TypeResolved;

    { ------------------------------------------------------------------ }
    { Codegen — field-backed                                               }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Codegen — method-backed                                              }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Indexed properties                                                   }
    { ------------------------------------------------------------------ }
    procedure TestParse_IndexedProperty_ParamNameAndType;
    procedure TestSemantic_IndexedProperty_Read_OK;
    procedure TestSemantic_IndexedProperty_Write_OK;
    procedure TestSemantic_IndexedProperty_MissingIndex_RaisesError;

    { Default array property: Obj[I] lowers to the getter/setter call. }

    { Regression: 'Outer.Inner.Indexed[Variable]' — chained base + indexed
      property read with a variable index.  Previously crashed the codegen
      because the analyser skipped AnalyseExpr on PropIndexExpr in the
      Base<>nil branch, leaving its ResolvedType nil. }

    { ------------------------------------------------------------------ }
    { Inherited property access — issue #45                                }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_InheritedProperty_ViaSubclassVar_OK;
    procedure TestSemantic_InheritedProperty_ViaSelf_OK;
    procedure TestSemantic_InheritedProperty_BareIdent_InSubclassMethod_OK;

    { ------------------------------------------------------------------ }
    { Subscript of a property value -- BUG-20261011-prop-value-subscript- }
    { dropped, BUG-20261011-implicit-self-prop-ident                      }
    { ------------------------------------------------------------------ }
    { Obj.Prop[I] on a NON-indexed property subscripts the value: the index
      used to be dropped and the whole string / array came back. }
    procedure TestSemantic_PropertyValueSubscript_ElementType;
    { a field (or field-backed property) of a non-subscriptable type is an
      error, not a silently dropped index }
    procedure TestSemantic_FieldSubscript_NonSubscriptable_RaisesError;
    { P.Y inside a method, P a property of the class: Self.P.Y }
    procedure TestSemantic_ImplicitSelfPropertyBase_FieldRead_OK;
    { a bare property read inside a method dispatches a VIRTUAL getter
      through the vtable on both ISAs (x86-64 called it statically) }
    procedure TestCodegen_ImplicitSelfVirtualGetter_NotStatic;
    { a static-array getter read gets a result buffer: x86-64 passes the
      receiver in %rsi after the sret pointer, arm64 points x8 at a frame
      scratch (both called the getter with no buffer at all) }
    procedure TestCodegen_StaticArrayGetter_SubscriptBase;

    { ------------------------------------------------------------------ }
    { Setter writes -- BUG-20261011-intf-prop-setter,                     }
    { BUG-20261011-implicit-self-prop-write                               }
    { ------------------------------------------------------------------ }
    { a bare property write inside a method: field- and method-backed, and
      a member of a class-typed property (Inner.N := V) }
    procedure TestSemantic_ImplicitSelfPropertyWrite_OK;
    procedure TestSemantic_ImplicitSelfPropertyWrite_ReadOnly_RaisesError;
    { an interface-typed setter receives the (obj, itab) pair: the itab half
      was never loaded, so the setter stored a garbage itab }
    procedure TestCodegen_InterfacePropertySetter_PassesPair;

    { ------------------------------------------------------------------ }
    { Indexed-property forms -- P4-7                                      }
    { ------------------------------------------------------------------ }
    { an interface-typed indexed read lowers to the getter CALL, so the
      (obj, itab) result pair takes the method-call path: arm64 rejected
      the read, x86-64 crashed the compiler }
    procedure TestSemantic_InterfaceIndexedPropRead_LowersToGetterCall;
    { P[I] in a method, P an indexed property: Self.P[I].  The bare read
      dropped the index; the bare write did not analyse }
    procedure TestSemantic_ImplicitSelfIndexedProp_ReadAndWrite;
    { R.O[I], O a class field with a default property: the getter runs on
      the FIELD'S value, not on R }
    procedure TestSemantic_FieldDefaultProperty_ReceiverIsField;
    { a Double indexed read calls the getter (x86-64 crashed the compiler) }
    procedure TestCodegen_FloatIndexedPropRead_CallsGetter;
    { TC.A[I], A a static indexed property: the static getter call with the
      index as its argument (the index was dropped -- a garbage read) }
    procedure TestSemantic_StaticIndexedPropRead_PassesIndex;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Source constants                                                     }
{ ------------------------------------------------------------------ }

const
  SrcFieldBackedReadOnly =
    '''
        program P;
        type
          TBox = class
            FCount: Int32;
            property Count: Int32 read FCount;
          end;
        begin
        end.
        ''';

  SrcFieldBackedReadWrite =
    '''
        program P;
        type
          TBox = class
            FValue: Int32;
            property Value: Int32 read FValue write FValue;
          end;
        begin
        end.
        ''';

  SrcMethodBackedRead =
    '''
        program P;
        type
          TBox = class
            FCount: Int32;
            function GetCount: Int32;
            begin
              Result := Self.FCount
            end;
            property Count: Int32 read GetCount;
          end;
        begin
        end.
        ''';

  SrcMethodBackedReadWrite =
    '''
        program P;
        type
          TBox = class
            FValue: Int;
            function GetValue: Int;
            begin
              Result := Self.FValue
            end;
            procedure SetValue(AVal: Int);
            begin
              Self.FValue := AVal
            end;
            property Value: Int read GetValue write SetValue;
          end;
        begin
        end.
        ''';

  SrcFieldBackedUsage =
    '''
        program P;
        type
          TBox = class
            FValue: Int;
            property Value: Int read FValue write FValue;
          end;
        var B: TBox;
        begin
          B := TBox.Create();
          B.Value := 42;
          WriteLn(B.Value)
        end.
        ''';

  SrcMethodBackedReadUsage =
    '''
        program P;
        type
          TBox = class
            FCount: Int;
            function GetCount: Int;
            begin
              Result := Self.FCount
            end;
            property Count: Int read GetCount;
          end;
        var B: TBox;
        begin
          B := TBox.Create();
          WriteLn(B.Count)
        end.
        ''';

  SrcIndexedPropDecl =
    '''
        program P;
        type
          TList = class
            function Get(AIndex: Int32): Int32;
            begin
              Result := AIndex
            end;
            procedure Put(AIndex: Int32; AValue: Int32);
            begin
            end;
            property Items[Index: Int32]: Int32 read Get write Put;
          end;
        begin
        end.
        ''';

  SrcIndexedPropReadUsage =
    '''
        program P;
        type
          TList = class
            function Get(AIndex: Int): Int;
            begin
              Result := AIndex
            end;
            property Items[Index: Int]: Int read Get;
          end;
        var L: TList; V: Int;
        begin
          L := TList.Create();
          V := L.Items[3];
          WriteLn(V)
        end.
        ''';

  SrcIndexedPropWriteUsage =
    '''
        program P;
        type
          TList = class
            FValue: Int;
            function Get(AIndex: Int): Int;
            begin
              Result := AIndex
            end;
            procedure Put(AIndex: Int; AValue: Int);
            begin
              Self.FValue := AValue
            end;
            property Items[Index: Int]: Int read Get write Put;
          end;
        var L: TList;
        begin
          L := TList.Create();
          L.Items[2] := 42
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TPropertyTests.ParseSrc(const ASrc: string): TProgram;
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

function TPropertyTests.AnalyseSrc(const ASrc: string): TProgram;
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

procedure TPropertyTests.AnalyseExpectError(const ASrc: string);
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
      on E: ESemanticError do { expected };
    end;
  finally
    SA.Free();
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Parser tests                                                         }
{ ------------------------------------------------------------------ }

procedure TPropertyTests.TestParse_Property_FieldBackedReadOnly;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  PD:   TPropertyDecl;
begin
  Prog := ParseSrc(SrcFieldBackedReadOnly);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('one property', 1, CD.Properties.Count);
    PD := TPropertyDecl(CD.Properties[0]);
    AssertEquals('property name', 'Count', PD.Name);
    AssertEquals('type name', 'Int32', PD.TypeName);
    AssertEquals('read name', 'FCount', PD.ReadName);
    AssertEquals('write name empty', '', PD.WriteName);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestParse_Property_FieldBackedReadWrite;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  PD:   TPropertyDecl;
begin
  Prog := ParseSrc(SrcFieldBackedReadWrite);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    PD := TPropertyDecl(CD.Properties[0]);
    AssertEquals('property name', 'Value', PD.Name);
    AssertEquals('read name', 'FValue', PD.ReadName);
    AssertEquals('write name', 'FValue', PD.WriteName);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestParse_Property_MethodBackedRead;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  PD:   TPropertyDecl;
begin
  Prog := ParseSrc(SrcMethodBackedRead);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('one property', 1, CD.Properties.Count);
    PD := TPropertyDecl(CD.Properties[0]);
    AssertEquals('property name', 'Count', PD.Name);
    AssertEquals('read name', 'GetCount', PD.ReadName);
    AssertEquals('write name empty', '', PD.WriteName);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestParse_Property_MethodBackedReadWrite;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  PD:   TPropertyDecl;
begin
  Prog := ParseSrc(SrcMethodBackedReadWrite);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    PD := TPropertyDecl(CD.Properties[0]);
    AssertEquals('read name', 'GetValue', PD.ReadName);
    AssertEquals('write name', 'SetValue', PD.WriteName);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestParse_Property_CountInClassDef;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
begin
  Prog := ParseSrc(SrcMethodBackedReadWrite);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('one field', 1, CD.Fields.Count);
    AssertEquals('two methods', 2, CD.Methods.Count);
    AssertEquals('one property', 1, CD.Properties.Count);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic — field-backed                                              }
{ ------------------------------------------------------------------ }

procedure TPropertyTests.TestSemantic_Property_FieldBacked_OK;
begin
  AnalyseSrc(SrcFieldBackedReadWrite).Free();
end;

procedure TPropertyTests.TestSemantic_Property_FieldBacked_TypeResolved;
var
  Prog: TProgram;
  RT:   TRecordTypeDesc;
  PI:   TPropertyInfo;
begin
  Prog := AnalyseSrc(SrcFieldBackedReadWrite);
  try
    RT := TRecordTypeDesc(Prog.SymbolTable.FindType('TBox'));
    AssertNotNull('TBox found', RT);
    PI := RT.FindProperty('Value');
    AssertNotNull('Value property found', PI);
    AssertEquals('type is tyInteger', Ord(tyInteger), Ord(PI.TypeDesc.Kind));
    AssertEquals('read field is FValue', 'FValue', PI.ReadField);
    AssertEquals('write field is FValue', 'FValue', PI.WriteField);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestSemantic_Property_ReadOnly_WriteRaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type TBox = class
          FCount: Int;
          property Count: Int read FCount;
        end;
        var B: TBox;
        begin B := TBox.Create(); B.Count := 5 end.
        '''
  );
end;

procedure TPropertyTests.TestSemantic_Property_ReadWrite_OK;
begin
  AnalyseSrc(SrcFieldBackedUsage).Free();
end;

{ ------------------------------------------------------------------ }
{ Semantic — method-backed                                             }
{ ------------------------------------------------------------------ }

procedure TPropertyTests.TestSemantic_Property_MethodBacked_OK;
begin
  AnalyseSrc(SrcMethodBackedReadUsage).Free();
end;

procedure TPropertyTests.TestSemantic_Property_MethodBacked_TypeResolved;
var
  Prog: TProgram;
  RT:   TRecordTypeDesc;
  PI:   TPropertyInfo;
begin
  Prog := AnalyseSrc(SrcMethodBackedRead);
  try
    RT := TRecordTypeDesc(Prog.SymbolTable.FindType('TBox'));
    PI := RT.FindProperty('Count');
    AssertNotNull('Count property found', PI);
    AssertEquals('type is tyInteger', Ord(tyInteger), Ord(PI.TypeDesc.Kind));
    AssertEquals('read field empty', '', PI.ReadField);
    AssertEquals('read method is GetCount', 'GetCount', PI.ReadMethod);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Indexed properties                                                   }
{ ------------------------------------------------------------------ }

procedure TPropertyTests.TestParse_IndexedProperty_ParamNameAndType;
var
  Prog: TProgram;
  CD:   TClassTypeDef;
  PD:   TPropertyDecl;
begin
  Prog := ParseSrc(SrcIndexedPropDecl);
  try
    CD := TClassTypeDef(TTypeDecl(Prog.Block.TypeDecls[0]).Def);
    AssertEquals('one property', 1, CD.Properties.Count);
    PD := TPropertyDecl(CD.Properties[0]);
    AssertEquals('property name', 'Items', PD.Name);
    AssertEquals('index param name', 'Index', PD.IndexParamName);
    AssertEquals('index type name', 'Int32', PD.IndexTypeName);
    AssertEquals('read name', 'Get', PD.ReadName);
    AssertEquals('write name', 'Put', PD.WriteName);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestSemantic_IndexedProperty_Read_OK;
begin
  AnalyseSrc(SrcIndexedPropReadUsage).Free();
end;

procedure TPropertyTests.TestSemantic_IndexedProperty_Write_OK;
begin
  AnalyseSrc(SrcIndexedPropWriteUsage).Free();
end;

procedure TPropertyTests.TestSemantic_IndexedProperty_MissingIndex_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type TList = class
          function Get(AIndex: Int): Int;
          begin Result := AIndex end;
          property Items[Index: Int]: Int read Get;
        end;
        var L: TList; V: Int;
        begin L := TList.Create(); V := L.Items; WriteLn(V) end.
        '''
  );
end;

{ ------------------------------------------------------------------ }
{ Inherited property access — issue #45                                }
{ ------------------------------------------------------------------ }

procedure TPropertyTests.TestSemantic_InheritedProperty_ViaSubclassVar_OK;
begin
  AnalyseSrc(
    '''
        program P;
        type
          TBase = class
            FCount: Int;
            property Count: Int read FCount;
          end;
          TDerived = class(TBase)
          end;
        var
          D: TDerived;
          N: Int;
        begin
          D := TDerived.Create();
          N := D.Count;
          WriteLn(N)
        end.
        '''
  ).Free();
end;

procedure TPropertyTests.TestSemantic_InheritedProperty_ViaSelf_OK;
begin
  AnalyseSrc(
    '''
        program P;
        type
          TBase = class
            FCount: Int;
            property Count: Int read FCount;
          end;
          TDerived = class(TBase)
            function Size: Int;
          end;
        function TDerived.Size: Int;
        begin
          Result := Self.Count
        end;
        begin
        end.
        '''
  ).Free();
end;

procedure TPropertyTests.TestSemantic_InheritedProperty_BareIdent_InSubclassMethod_OK;
begin
  AnalyseSrc(
    '''
        program P;
        type
          TBase = class
            FCount: Int;
            property Count: Int read FCount;
          end;
          TDerived = class(TBase)
            function Size: Int;
          end;
        function TDerived.Size: Int;
        begin
          Result := Count
        end;
        begin
        end.
        '''
  ).Free();
end;

const
  SrcPropValueHolder = '''
    program P;
    type
      TIntArr = array of Int32;
      TStrArr = array of string;
      TSA = array[0..2] of Int32;
      THolder = class
        FS: string;
        FArr: TIntArr;
        FSA: TStrArr;
        FFix: TSA;
        FN: Int32;
        function GetS: string;
        function GetArr: TIntArr;
        function GetSA: TStrArr;
        function GetFix: TSA;
        property S: string read GetS;
        property SF: string read FS;
        property Arr: TIntArr read GetArr;
        property SA: TStrArr read GetSA;
        property Fix: TSA read GetFix;
        property NF: Int32 read FN;
      end;
    function THolder.GetS: string; begin Result := FS end;
    function THolder.GetArr: TIntArr; begin Result := FArr end;
    function THolder.GetSA: TStrArr; begin Result := FSA end;
    function THolder.GetFix: TSA; begin Result := FFix end;
    var H: THolder; I: Int32; X: string;
    begin
      H := THolder.Create();
      %s
    end.
    ''';

procedure TPropertyTests.TestSemantic_PropertyValueSubscript_ElementType;
begin
  AssertEquals('element types of property-value subscripts', '',
    SemanticError(Format(SrcPropValueHolder,
      ['I := H.S[1]; I := H.SF[1]; I := H.Arr[1]; X := H.SA[0]; ' +
       'I := H.Fix[2]; I := (H.S)[0]'])));
end;

procedure TPropertyTests.TestSemantic_FieldSubscript_NonSubscriptable_RaisesError;
begin
  AssertTrue('Int32 field subscript is rejected',
    Pos('cannot be subscripted',
      SemanticError(Format(SrcPropValueHolder, ['I := H.FN[1]']))) >= 0);
  AssertTrue('Integer field-backed property subscript is rejected',
    SemanticError(Format(SrcPropValueHolder, ['I := H.NF[1]'])) <> '');
end;

const
  SrcImplicitSelfProps = '''
    program P;
    type
      TPt = record X, Y: Int; end;
      TBase = class
        FP: TPt;
        function GetP: TPt;
        function GetN: Int; virtual;
        property P: TPt read GetP;
        property N: Int read GetN;
        procedure Show;
      end;
      TKid = class(TBase)
        function GetN: Int; override;
      end;
    function TBase.GetP: TPt; begin Result := FP end;
    function TBase.GetN: Int; begin Result := 1 end;
    function TKid.GetN: Int; begin Result := 2 end;
    procedure TBase.Show;
    begin
      WriteLn(P.Y, N)
    end;
    begin
      TKid.Create().Show()
    end.
    ''';

procedure TPropertyTests.TestSemantic_ImplicitSelfPropertyBase_FieldRead_OK;
begin
  AssertEquals('P.Y with P an implicit-Self property', '',
    SemanticError(SrcImplicitSelfProps));
end;

procedure TPropertyTests.TestCodegen_ImplicitSelfVirtualGetter_NotStatic;
begin
  AssertTrue('x86-64: GetN is not called statically',
    Pos(#9'callq TBase..GetN', GenAsm(SrcImplicitSelfProps, TargetX86_64)) < 0);
  AssertTrue('arm64: GetN is not called statically',
    Pos(#9'bl _TBase..GetN', GenAsm(SrcImplicitSelfProps, TargetArm64)) < 0);
end;

procedure TPropertyTests.TestCodegen_StaticArrayGetter_SubscriptBase;
const
  Src = '''
    program P;
    type
      TSA = array[0..2] of Int;
      TC = class
        FSA: TSA;
        function GetSA: TSA;
        property SA: TSA read GetSA;
      end;
    function TC.GetSA: TSA; begin Result := FSA end;
    var O: TC;
    begin
      O := TC.Create();
      WriteLn(O.SA[1])
    end.
    ''';
begin
  AssertEquals('static-array getter as a subscript base', '',
    AsmMissing(Src, 'movq O(%rip), %rax' + #10#9 + 'pushq %rax',
      'ldr x0, [x9, _g.O@PAGEOFF]' + #10#9 + 'str x0, [sp, #-16]!'));
  { the receiver, held for the getter call, is still its Self }
  AssertEquals('static-array getter: receiver and result buffer', '',
    AsmMissing(Src, 'movq %rax, %rsi' + #10#9 + 'movq 0(%rsp), %rdi',
      'sub x8, x29, #'));
end;

const
  SrcBareWrites = '''
    program P;
    type
      TInner = class
        FN: Int;
        procedure SetN(V: Int);
        property N: Int read FN write SetN;
      end;
      TC = class
        FM: Int;
        FIn: TInner;
        procedure SetK(V: Int);
        property K: Int read FM write SetK;
        property M: Int read FM write FM;
        property Inner: TInner read FIn;
        property RO: Int read FM;
        procedure Go;
      end;
    procedure TInner.SetN(V: Int); begin FN := V end;
    procedure TC.SetK(V: Int); begin FM := V end;
    procedure TC.Go;
    begin
      %s
    end;
    begin
    end.
    ''';

procedure TPropertyTests.TestSemantic_ImplicitSelfPropertyWrite_OK;
begin
  AssertEquals('bare property writes inside a method', '',
    SemanticError(Format(SrcBareWrites, ['K := 1; M := 2; Inner.N := 3'])));
end;

procedure TPropertyTests.TestSemantic_ImplicitSelfPropertyWrite_ReadOnly_RaisesError;
begin
  AssertTrue('a read-only property is rejected',
    Pos('read-only', SemanticError(Format(SrcBareWrites, ['RO := 1']))) >= 0);
end;

procedure TPropertyTests.TestCodegen_InterfacePropertySetter_PassesPair;
const
  Src = '''
    program P;
    type
      IThing = interface
        function Val: Int;
      end;
      TThing = class(TObject, IThing)
        function Val: Int;
      end;
      THolder = class
        FThing: IThing;
        procedure SetThing(V: IThing);
        property Thing: IThing read FThing write SetThing;
      end;
    function TThing.Val: Int; begin Result := 1 end;
    procedure THolder.SetThing(V: IThing); begin FThing := V end;
    var H: THolder; T: IThing;
    begin
      H := THolder.Create();
      T := TThing.Create();
      H.Thing := T
    end.
    ''';
begin
  AssertEquals('setter(Self, obj, itab)', '',
    AsmMissing(Src,
      'movq T.0itab(%rip), %rcx',
      'ldr x2, [sp], #16' + #10#9 + 'ldr x1, [sp], #16' + #10#9 +
      'ldr x0, [sp], #16' + #10#9 + 'bl _THolder..SetThing'));
end;

const
  SrcIndexedForms = '''
    program P;
    type
      IFoo = interface function Get: Int; end;
      THold = class(TObject, IFoo) function Get: Int; end;
      TObj = class
        FV: IFoo;
        FN: Int;
        function GetP(I: Int): IFoo;
        function GetN(I: Int): Int;
        procedure SetN(I: Int; V: Int);
        property P[I: Int]: IFoo read GetP;
        property N[I: Int]: Int read GetN write SetN; default;
        procedure Run;
      end;
      TRec = record O: TObj; end;
    function THold.Get: Int; begin Result := 1 end;
    function TObj.GetP(I: Int): IFoo; begin Result := FV end;
    function TObj.GetN(I: Int): Int; begin Result := FN end;
    procedure TObj.SetN(I: Int; V: Int); begin FN := V end;
    procedure TObj.Run;
    var L: IFoo; K: Int;
    begin
      L := P[1];
      K := N[2];
      N[3] := 4
    end;
    var O: TObj; L: IFoo; R: TRec; K: Int;
    begin
      L := O.P[1];
      K := R.O[2]
    end.
    ''';

{ the analysed body of method AName: the implementation in ProcDecls, or
  the class-body declaration it was attached to }
function FindMethodBody(AProg: TProgram; const AName: string): TBlock;
var
  I, J: Int;
  MD: TMethodDecl;
  TD: TTypeDecl;
begin
  Result := nil;
  for I := 0 to AProg.Block.ProcDecls.Count - 1 do
  begin
    MD := TMethodDecl(AProg.Block.ProcDecls[I]);
    if SameText(MD.Name, AName) and (MD.Body <> nil) then
      Exit(MD.Body);
  end;
  for I := 0 to AProg.Block.TypeDecls.Count - 1 do
  begin
    TD := TTypeDecl(AProg.Block.TypeDecls[I]);
    if TD.Def is TClassTypeDef then
      for J := 0 to TClassTypeDef(TD.Def).Methods.Count - 1 do
      begin
        MD := TMethodDecl(TClassTypeDef(TD.Def).Methods[J]);
        if SameText(MD.Name, AName) and (MD.Body <> nil) then
          Exit(MD.Body);
      end;
  end;
end;

procedure TPropertyTests.TestSemantic_InterfaceIndexedPropRead_LowersToGetterCall;
var
  Prog: TProgram;
  Body: TBlock;
  E: TASTExpr;
begin
  Prog := AnalyseSrc(SrcIndexedForms);
  try
    E := TAssignment(Prog.Block.Stmts[0]).Expr;
    AssertTrue('O.P[1] is a method call', E is TMethodCallExpr);
    AssertEquals('getter', 'GetP', TMethodCallExpr(E).Name);
    AssertEquals('index argument', 1, TMethodCallExpr(E).Args.Count);
    Body := FindMethodBody(Prog, 'Run');
    AssertNotNull('TObj.Run body', Body);
    E := TAssignment(Body.Stmts[0]).Expr;
    AssertTrue('P[1] in a method is a method call', E is TMethodCallExpr);
    AssertEquals('getter in a method', 'GetP', TMethodCallExpr(E).Name);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestSemantic_ImplicitSelfIndexedProp_ReadAndWrite;
var
  Prog: TProgram;
  Body: TBlock;
  E: TASTExpr;
begin
  Prog := AnalyseSrc(SrcIndexedForms);
  try
    Body := FindMethodBody(Prog, 'Run');
    AssertNotNull('TObj.Run body', Body);
    E := TAssignment(Body.Stmts[1]).Expr;
    AssertTrue('N[2] is the property read', E is TFieldAccessExpr);
    AssertTrue('with its index', TFieldAccessExpr(E).PropIndexExpr <> nil);
    AssertTrue('N[3] := 4 lowers to the setter',
      TStaticSubscriptAssign(Body.Stmts[2]).SetterCall <> nil);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestSemantic_FieldDefaultProperty_ReceiverIsField;
var
  Prog: TProgram;
  FA: TFieldAccessExpr;
begin
  Prog := AnalyseSrc(SrcIndexedForms);
  try
    FA := TFieldAccessExpr(TAssignment(Prog.Block.Stmts[1]).Expr);
    AssertEquals('the default property', 'N', FA.FieldName);
    AssertTrue('read via its getter', FA.PropRead <> nil);
    AssertTrue('on the field read R.O', FA.Base is TFieldAccessExpr);
    AssertEquals('receiver field', 'O', TFieldAccessExpr(FA.Base).FieldName);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestCodegen_FloatIndexedPropRead_CallsGetter;
const
  Src = '''
    program P;
    type
      TObj = class
        FD: Float64;
        function GetD(I: Int32): Float64;
        property D[I: Int32]: Float64 read GetD;
      end;
    function TObj.GetD(I: Int32): Float64; begin Result := FD end;
    var O: TObj; X: Float64;
    begin
      O := TObj.Create();
      X := O.D[1]
    end.
    ''';
begin
  AssertEquals('Float64 getter called', '',
    AsmMissing(Src, 'callq TObj..GetD', 'bl _TObj..GetD'));
end;

procedure TPropertyTests.TestSemantic_StaticIndexedPropRead_PassesIndex;
const
  Src = '''
    program P;
    type
      TC = class
        static function GetA(I: Int): Int;
        static property A[I: Int]: Int read GetA;
      end;
    static function TC.GetA(I: Int): Int; begin Result := I end;
    var X: Int;
    begin
      X := TC.A[2]
    end.
    ''';
var
  Prog: TProgram;
  E: TASTExpr;
begin
  Prog := AnalyseSrc(Src);
  try
    E := TAssignment(Prog.Block.Stmts[0]).Expr;
    AssertTrue('TC.A[2] is a method call', E is TMethodCallExpr);
    AssertTrue('a static call', TMethodCallExpr(E).IsStaticCall);
    AssertEquals('getter', 'GetA', TMethodCallExpr(E).Name);
    AssertEquals('index argument', 1, TMethodCallExpr(E).Args.Count);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestSem_FloatAndRecordIndexRead_IsGetterCall;
const
  Src = '''
    program P;
    type
      TPair = record A, B: Int64; end;
      TBag = class
        function GetD(D: Float64): Int;
        function GetP(const R: TPair): Int;
        property ByD[D: Float64]: Int read GetD; default;
        property ByP[const R: TPair]: Int read GetP;
      end;
    function TBag.GetD(D: Float64): Int; begin Result := Trunc(D) end;
    function TBag.GetP(const R: TPair): Int; begin Result := R.A end;
    var B: TBag; R: TPair; X: Int;
    begin
      X := B.ByD[1.5];
      X := B.ByP[R];
      X := B[2.5];
    end.
    ''';
var
  Prog: TProgram;
  E: TASTExpr;
  I: Int;
begin
  Prog := AnalyseSrc(Src);
  try
    for I := 0 to 2 do
    begin
      E := TAssignment(Prog.Block.Stmts[I]).Expr;
      AssertTrue('statement ' + IntToStr(I) + ' reads through a method call',
        E is TMethodCallExpr);
      AssertEquals('statement ' + IntToStr(I) + ' passes the index', 1,
        TMethodCallExpr(E).Args.Count);
    end;
    AssertEquals('getter', 'GetP',
      TMethodCallExpr(TAssignment(Prog.Block.Stmts[1]).Expr).Name);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestParse_RecordProperty;
var
  Prog: TProgram;
  RD: TRecordTypeDef;
  P: TPropertyDecl;
begin
  Prog := ParseSrc('''
    program P;
    type
      TVec = record
      private
        FX: Int;
        function GetAt(I: Int): Int;
      public
        property X: Int read FX write FX;
        property At[I: Int]: Int read GetAt; default;
        static property Count: Int read FX;
        Plain: Int;
      end;
    begin end.
    ''');
  try
    RD := TRecordTypeDef(TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def);
    AssertEquals('three properties', 3, RD.Properties.Count);
    AssertEquals('the field after them is still a field', 2, RD.Fields.Count);
    P := TPropertyDecl(RD.Properties.Items[1]);
    AssertEquals('indexed', 'I', P.IndexParamName);
    AssertTrue('default', P.IsDefault);
    AssertTrue('static', TPropertyDecl(RD.Properties.Items[2]).IsStatic);
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestSem_RecordProperty_AccessIsRecordMethodCall;
const
  Src = '''
    program P;
    type
      TVec = record
      private
        FX: Int;
        function GetLen: Int;
        procedure SetX(AV: Int);
      public
        property X: Int read FX write SetX;
        property Len: Int read GetLen;
      end;
    function TVec.GetLen: Int; begin Result := FX end;
    procedure TVec.SetX(AV: Int); begin FX := AV end;
    var V: TVec; N: Int;
    begin
      V.X := 3;
      N := V.Len;
      N := V.X;
    end.
    ''';
var
  Prog: TProgram;
  FA: TFieldAssignment;
  E: TASTExpr;
begin
  Prog := AnalyseSrc(Src);
  try
    FA := TFieldAssignment(Prog.Block.Stmts[0]);
    AssertTrue('V.X := 3 is the setter call', FA.SetterCall is TMethodCallStmt);
    AssertTrue('a record method',
      TMethodDecl(TMethodCallStmt(FA.SetterCall).ResolvedMethod).IsRecordMethod);
    E := TAssignment(Prog.Block.Stmts[1]).Expr;
    AssertTrue('V.Len is the getter call', E is TMethodCallExpr);
    E := TAssignment(Prog.Block.Stmts[2]).Expr;
    AssertTrue('V.X reads the field', (E is TFieldAccessExpr) and
      (TFieldAccessExpr(E).FieldInfo <> nil));
  finally
    Prog.Free();
  end;
end;

const
  DefPropCallResultHead = '''
    program P;
    type
      THolder = class
      private
        FA: array[0..3] of Int;
        function GetI(I: Int): Int;
        procedure SetI(I: Int; V: Int);
      public
        property Items[I: Int]: Int read GetI write SetI; default;
      end;
      TRec = record
        FA: array[0..3] of Int;
        function GetI(I: Int): Int;
        procedure SetI(I: Int; V: Int);
        property Items[I: Int]: Int read GetI write SetI; default;
      end;
      TFac = class
        function Get(): THolder;
      end;
    var G: THolder; F: TFac; RA: array[0..1] of TRec;
    function THolder.GetI(I: Int): Int; begin Result := FA[I] end;
    procedure THolder.SetI(I: Int; V: Int); begin FA[I] := V end;
    function TRec.GetI(I: Int): Int; begin Result := FA[I] end;
    procedure TRec.SetI(I: Int; V: Int); begin FA[I] := V end;
    function TFac.Get(): THolder; begin Result := G end;
    function MkH(): THolder; begin Result := G end;
    function MkR(): TRec; begin Result.FA[0] := 0 end;
    ''';

procedure TPropertyTests.TestSem_DefaultPropWriteOnCallResult_IsSetterCall;
var
  Prog: TProgram;
  I: Int;
  SA: TStaticSubscriptAssign;
begin
  Prog := Analyse(DefPropCallResultHead + '''
    begin
      MkH()[0] := 1;
      F.Get()[1] := 2;
      RA[1][2] := 3;
    end.
    ''');
  try
    for I := 0 to 2 do
    begin
      SA := TStaticSubscriptAssign(Prog.Block.Stmts[I]);
      AssertTrue(Format('statement %d is the setter call', [I]),
        SA.SetterCall is TMethodCallStmt);
      AssertEquals(Format('statement %d calls SetI', [I]), 'SetI',
        TMethodCallStmt(SA.SetterCall).Name);
    end;
  finally
    Prog.Free();
  end;
end;

procedure TPropertyTests.TestSem_DefaultPropWriteOnRecordTemp_Warns;
var
  W: string;
begin
  W := SemanticWarnings(DefPropCallResultHead +
    'begin MkR()[0] := 1; end.');
  AssertTrue('a record temporary warns: ' + W,
    Pos('temporary ''TRec'' record is discarded', W) >= 0);
  AssertEquals('a class result and a record element do not warn', '',
    Trim(SemanticWarnings(DefPropCallResultHead +
      'begin MkH()[0] := 1; RA[0][1] := 2; end.')));
end;

procedure TPropertyTests.TestSem_FieldWriteOnRecordTemp_IsError;
const
  Head = '''
    program P;
    type
      TC = class V: Int; end;
      TIn = record X: Int; end;
      TRec = record
        DA: array of Int; SA: array[0..1] of Int; C: TC; Inner: TIn;
        FP: Int;
        procedure SetP(A: Int);
        property P: Int read FP write SetP;
      end;
    var G: TRec;
    procedure TRec.SetP(A: Int); begin FP := A end;
    function MkR(): TRec; begin Result := G end;
    ''';
var
  W: string;
begin
  AssertTrue('F().FP := V', Pos('temporary ''TRec'' record',
    SemanticError(Head + 'begin MkR().FP := 1; end.')) >= 0);
  AssertTrue('F().Inner.X := V', Pos('temporary ''TIn'' record',
    SemanticError(Head + 'begin MkR().Inner.X := 1; end.')) >= 0);
  AssertTrue('F().SA[0] := V', Pos('temporary ''TRec'' record',
    SemanticError(Head + 'begin MkR().SA[0] := 1; end.')) >= 0);
  AssertEquals('shared storage through the temporary is legal', '',
    SemanticError(Head + 'begin MkR().DA[0] := 1; MkR().C.V := 2; G.FP := 3; end.'));
  W := SemanticWarnings(Head + 'begin MkR().P := 1; end.');
  AssertTrue('a setter on the temporary warns: ' + W,
    Pos('property ''P'' of a temporary ''TRec'' record is discarded', W) >= 0);
end;

procedure TPropertyTests.TestSem_GetterPropertyIsNotAVariable;
const
  Head = '''
      program P;
      type
        TIA = array of Int;
        TRows = array of TIA;
        TObj = class
          FRows: TRows;
          FN: Int;
          function GetRow(I: Int): TIA;
          function GetN(): Int;
          property Row[I: Int]: TIA read GetRow;
          property N: Int read GetN;
          property NF: Int read FN write FN;
        end;
      function TObj.GetRow(I: Int): TIA;
      begin
        Result := FRows[I]
      end;
      function TObj.GetN(): Int;
      begin
        Result := FN
      end;
      procedure Bump(var X: Int);
      begin
        X := X + 1
      end;
      var O: TObj;
      begin
      ''';
begin
  AssertTrue('SetLength on an indexed getter property',
    Pos('must be an assignable variable',
      SemanticError(Head + 'SetLength(O.Row[1], 5) end.')) >= 0);
  AssertTrue('a getter property for a var parameter',
    Pos('must be a variable', SemanticError(Head + 'Bump(O.N) end.')) >= 0);
  AssertEquals('a field-backed property and a field are variables', '',
    SemanticError(Head + 'Bump(O.NF); Bump(O.FN); SetLength(O.FRows[1], 2) end.'));
end;

const
  PropDecls =
    '''
    program P;
    type
      TEn = (eA, eB, dup);
      TOther = (dup, xB);
      TSub = eA..eB;
      II = interface
        function G(I: TEn): Int32;
        procedure S(I: TEn; V: Int32);
        property IP[I: TEn]: Int32 read G write S; default;
      end;
      TC = class(II)
        function G(I: TEn): Int32;
        procedure S(I: TEn; V: Int32);
        procedure M(O: TOther);
        static function SG(I: TEn): Int32;
        static procedure SS(I: TEn; V: Int32);
        property P[I: TEn]: Int32 read G write S; default;
        static property SP[I: TEn]: Int32 read SG write SS;
      end;
      TR = record
        function G(I: TEn): Int32;
        procedure S(I: TEn; V: Int32);
        property P[I: TEn]: Int32 read G write S; default;
      end;
      TH = class C: TC; R: TR; end;
    function TC.G(I: TEn): Int32; begin Result := 0 end;
    procedure TC.S(I: TEn; V: Int32); begin end;
    static function TC.SG(I: TEn): Int32; begin Result := 0 end;
    static procedure TC.SS(I: TEn; V: Int32); begin end;
    function TR.G(I: TEn): Int32; begin Result := 0 end;
    procedure TR.S(I: TEn; V: Int32); begin end;
    var
      I: Int32; E: TEn; O: TOther; S: TSub;
      C: TC; N: II; R: TR; H: TH; A: array[0..1] of TC;
    procedure TC.M(O: TOther);
    begin

    ''';

function PropError(const AMethodBody, ABody: string): string;
begin
  Result := SemanticError(PropDecls + AMethodBody + #10 + 'end;' + #10 +
    'begin' + #10 + ABody + #10 + 'end.');
end;

procedure TPropertyTests.TestSem_IndexOfAnotherType_Rejected;

  procedure Check(const AMethodBody, ABody: string);
  var
    Msg: string;
  begin
    Msg := PropError(AMethodBody, ABody);
    AssertTrue(AMethodBody + ABody + ': ' + Msg,
      Pos('Type mismatch in property index: expected ''TEn''', Msg) >= 0);
  end;

  procedure CheckBoth(const AAccess: string);
  begin
    Check('', 'I := ' + AAccess + ';');
    Check('', AAccess + ' := I;');
  end;

begin
  CheckBoth('C.P[O]');
  CheckBoth('C[O]');
  CheckBoth('C.P[''ab'']');
  CheckBoth('N.IP[O]');
  CheckBoth('N[O]');
  CheckBoth('R.P[O]');
  CheckBoth('R[O]');
  CheckBoth('H.C.P[O]');
  CheckBoth('H.C[O]');
  CheckBoth('H.R[O]');
  CheckBoth('A[0].P[O]');
  CheckBoth('A[0][O]');
  CheckBoth('TC.SP[O]');
  Check('I := P[O];', '');
  Check('P[O] := 1;', '');
  Check('I := Self.P[O];', '');
  Check('SP[O] := 1;', '');
end;

procedure TPropertyTests.TestSem_IndexOfTheType_Accepted;
begin
  AssertEquals('member, subrange, shared name, integer', '',
    PropError('I := P[dup]; P[dup] := 1; SP[dup] := 1;',
      'I := C.P[eB] + C[S] + N[dup] + R[dup] + TC.SP[dup] + C.P[1]; ' +
      'C.P[dup] := 1; C[dup] := 1; N[dup] := 1; R[dup] := 1; ' +
      'A[0][dup] := 1; H.R[dup] := 1; TC.SP[dup] := 1; C.P[I] := 1;'));
end;

const
  AccessorDecls =
    '''
    program P;
    type
      TEn = (eA, eB);
      TFn = function(I: Int32): Int32 of object;
      TB = class
        function Inherited1: Int32;
      end;
      TC = class(TB)
        FI: Int32; FS: string; FF: TFn; FA: array of Int32;
        FG: array[0..1] of Int32;
        static var SI: Int32;
        function GI: Int32;
        function GS: string;
        function GL: Int64;
        function GE(I: TEn): Int32;
        function GC: TC;
        function Ov(I: Int32): Int32; overload;
        function Ov(const S: string): Int32; overload;
        procedure SetI(V: Int32);
        procedure SetS(const V: string);
        procedure SetE(I: TEn; V: Int32);
        procedure SetVar(var V: Int32);

    ''';
  AccessorBodies =
    '''

      end;
    function TB.Inherited1: Int32; begin Result := 0 end;
    function TC.GI: Int32; begin Result := 0 end;
    function TC.GS: string; begin Result := '' end;
    function TC.GL: Int64; begin Result := 0 end;
    function TC.GE(I: TEn): Int32; begin Result := 0 end;
    function TC.GC: TC; begin Result := Self end;
    function TC.Ov(I: Int32): Int32; begin Result := 0 end;
    function TC.Ov(const S: string): Int32; begin Result := 0 end;
    procedure TC.SetI(V: Int32); begin end;
    procedure TC.SetS(const V: string); begin end;
    procedure TC.SetE(I: TEn; V: Int32); begin end;
    procedure TC.SetVar(var V: Int32); begin end;
    begin
    end.
    ''';

procedure TPropertyTests.TestSem_AccessorMismatch_Rejected;

  procedure Check(const AProperty, AMessage: string);
  var
    Msg: string;
  begin
    Msg := SemanticError(AccessorDecls + 'property ' + AProperty + ';' +
      AccessorBodies);
    AssertTrue(AProperty + ': ' + Msg, Pos(AMessage, Msg) >= 0);
  end;

begin
  Check('P: Int32 read Nope', 'read accessor ''Nope'' is not a field or method');
  Check('P: Int32 write Nope', 'write accessor ''Nope'' is not a field or method');
  Check('P: string read GI', 'expected ''function(): string''');
  Check('P: Int32 read GS', 'expected ''function(): Int32''');
  Check('P: Int32 read GL', 'expected ''function(): Int32''');
  Check('P: Float64 read GI', 'expected ''function(): Float64''');
  Check('P: TB read GC', 'expected ''function(): TB''');
  Check('P: Int32 read SetI', 'expected ''function(): Int32''');
  Check('P: Int32 read GE', 'expected ''function(): Int32''');
  Check('P[I: TEn]: Int32 read GI', 'expected ''function(TEn): Int32''');
  Check('P[I: string]: Int32 read GE', 'expected ''function(string): Int32''');
  Check('P: string write SetI', 'expected ''procedure(string)''');
  Check('P: Int32 write SetVar', 'expected ''procedure(Int32)''');
  Check('P[I: TEn]: Int32 write SetI', 'expected ''procedure(TEn, Int32)''');
  Check('P: Int32 read FS', 'is ''Int32'' but its field ''FS'' is ''string''');
  Check('P: string write FI', 'is ''string'' but its field ''FI'' is ''Int32''');
  Check('P[I: Int32]: Int32 read Ov', 'is overloaded');
end;

procedure TPropertyTests.TestSem_AccessorMatch_Accepted;
begin
  AssertEquals('', SemanticError(AccessorDecls +
    'property P1: Int32 read GI write SetI;' +
    'property P2: string read GS write SetS;' +
    'property P3[I: TEn]: Int32 read GE write SetE;' +
    'property P4: Int32 read FI write FI;' +
    'property P5: Int32 read Inherited1;' +
    'property P6: TFn read FF write FF;' +
    'property P7: array of Int32 read FA write FA;' +
    'property P8: TC read GC;' +
    'static property P9: Int32 read SI write SI;' +
    AccessorBodies));
end;

procedure TPropertyTests.TestSem_AccessorOfGeneric_Checked;

  function ErrorFor(const AProperty: string): string;
  begin
    Result := SemanticError(
      'program P; type TBox<T> = class FV: T; function G: T; ' +
      'procedure S(const V: T); property P: ' + AProperty + '; end; ' +
      'function TBox<T>.G: T; begin Result := FV end; ' +
      'procedure TBox<T>.S(const V: T); begin FV := V end; ' +
      'var B: TBox<string>; begin B := nil end.');
  end;

begin
  AssertEquals('', ErrorFor('T read G write S'));
  AssertTrue('mismatch', Pos('expected ''function(): Int32''',
    ErrorFor('Int32 read G')) >= 0);
end;

initialization
  RegisterTest(TPropertyTests);

end.
