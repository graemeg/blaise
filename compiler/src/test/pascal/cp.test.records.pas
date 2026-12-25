{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.records;

interface

uses
  blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TRecordTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
  published
    { A.B.R := X with a managed record field R: the copy retains the source's
      managed fields (arm64 had no chained-base arm for a managed record) }
    procedure TestCodegen_ChainedManagedRecordFieldStore_RetainsSource;
    { ------------------------------------------------------------------ }
    { Lexer — new keywords                                                }
    { ------------------------------------------------------------------ }
    procedure TestLexer_Type_Keyword;
    procedure TestLexer_Record_Keyword;

    { ------------------------------------------------------------------ }
    { Parser — type section and record body                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_TypeSection_Exists;
    procedure TestParse_RecordType_Name;
    procedure TestParse_RecordType_SingleField;
    procedure TestParse_RecordType_MultipleFields;
    procedure TestParse_RecordType_MultiNameField;
    { Nested type declarations (GH #175 Stage 1) — a `type` section inside a
      record body, mirroring the class form. }
    procedure TestParse_RecordNestedType_Record;
    procedure TestParse_RecordNestedType_KeepsOuterMembers;
    procedure TestParse_RecordNestedType_TakesSectionVisibility;
    { SizeOf, High and Low of a bare nested type name inside the enclosing
      type's method, at run time and in a constant: each looked the name
      up flat and reported it undeclared or unknown }
    procedure TestSemantic_NestedTypeIntrinsics_InMethod_OK;
    procedure TestParse_VarOfRecordType;
    procedure TestParse_FieldAssignment;
    procedure TestParse_FieldAccessInExpr;

    { ------------------------------------------------------------------ }
    { Semantic — record type resolution                                   }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_RecordType_Registered;
    procedure TestSemantic_RecordType_FieldsResolved;
    procedure TestSemantic_RecordVar_HasRecordType;
    procedure TestSemantic_FieldAssign_OK;
    procedure TestSemantic_FieldAssign_TypeMismatch_RaisesError;
    procedure TestSemantic_FieldAccess_TypeIsFieldType;
    procedure TestSemantic_FieldAccess_UnknownField_RaisesError;
    procedure TestSemantic_FieldAccess_OnNonRecord_RaisesError;

    { ------------------------------------------------------------------ }
    { Code generation                                                     }
    { ------------------------------------------------------------------ }
    procedure TestCodegen_ConstRecordParam_NoAddRef;

    { ------------------------------------------------------------------ }
    { Byte sizing and record packing                                      }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_FourByteRecord_TotalSizeIs4;
    procedure TestSemantic_ByteThenInteger_AlignsInteger;
    procedure TestSemantic_ByteFieldOffsets_Are0123;
    { Single is a 4-byte IEEE-754 float — alignment 4, not 8.  A record
      of three back-to-back Single fields totals 12 bytes, not 24. }
    procedure TestSemantic_ThreeSingleRecord_TotalSizeIs12;
    procedure TestCodegen_StmtRecordMethodOnClassRecordField_PassesAddress;
    procedure TestCodegen_ManagedRecordCallReceiver_FieldsReleased;
    procedure TestCodegen_FloatFieldOfRecordCall_FreesBuffer;
    procedure TestCodegen_DiscardedRecordMethodResult_FieldsReleased;
    procedure TestCodegen_InheritedAndIntfRecordReturn_Lowered;
    procedure TestCodegen_RecordCallOnOwnedReceiver_ReleasesIt;
    procedure TestSemantic_BareRecordFieldReceiver_InMethod_OK;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TRecordTests.ParseSrc(const ASrc: string): TProgram;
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

function TRecordTests.AnalyseSrc(const ASrc: string): TProgram;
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

procedure TRecordTests.AnalyseExpectError(const ASrc: string);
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

procedure TRecordTests.TestLexer_Type_Keyword;
var
  L: TLexer;
  T: TToken;
begin
  L := TLexer.Create('type');
  try
    T := L.Next();
    AssertEquals('type token', Ord(tkType), Ord(T.Kind));
  finally
    L.Free();
  end;
end;

procedure TRecordTests.TestLexer_Record_Keyword;
var
  L: TLexer;
  T: TToken;
begin
  L := TLexer.Create('record');
  try
    T := L.Next();
    AssertEquals('record token', Ord(tkRecord), Ord(T.Kind));
  finally
    L.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Parser                                                              }
{ ------------------------------------------------------------------ }

procedure TRecordTests.TestParse_TypeSection_Exists;
var
  Prog: TProgram;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        begin end.
        ''');
  try
    AssertEquals('1 type decl', 1, Prog.Block.TypeDecls.Count);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestParse_RecordType_Name;
var
  Prog: TProgram;
  TD:   TTypeDecl;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        begin end.
        ''');
  try
    TD := TTypeDecl(Prog.Block.TypeDecls.Items[0]);
    AssertEquals('Type name', 'TPoint', TD.Name);
    AssertTrue('Is TRecordTypeDef', TD.Def is TRecordTypeDef);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestParse_RecordType_SingleField;
var
  Prog: TProgram;
  Rec:  TRecordTypeDef;
  Fld:  TFieldDecl;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int32;
          end;
        begin end.
        ''');
  try
    Rec := TRecordTypeDef(TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def);
    AssertEquals('1 field', 1, Rec.Fields.Count);
    Fld := TFieldDecl(Rec.Fields.Items[0]);
    AssertEquals('Field name', 'X', Fld.Names.Strings[0]);
    AssertEquals('Field type', 'Int32', Fld.TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestParse_RecordType_MultipleFields;
var
  Prog: TProgram;
  Rec:  TRecordTypeDef;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int;
            Y: Int;
          end;
        begin end.
        ''');
  try
    Rec := TRecordTypeDef(TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def);
    AssertEquals('2 fields', 2, Rec.Fields.Count);
    AssertEquals('First field', 'X', TFieldDecl(Rec.Fields.Items[0]).Names.Strings[0]);
    AssertEquals('Second field', 'Y', TFieldDecl(Rec.Fields.Items[1]).Names.Strings[0]);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{  Nested type declarations — GH #175 Stage 1 (parser)                 }
{ ------------------------------------------------------------------ }

procedure TRecordTests.TestParse_RecordNestedType_Record;
var
  Prog: TProgram;
  Rec:  TRecordTypeDef;
  NTD:  TTypeDecl;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TOuter = record
            type
              TInner = record
                F: Int;
              end;
          end;
        begin end.
        ''');
  try
    Rec := TRecordTypeDef(TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def);
    AssertEquals('1 nested type', 1, Rec.NestedTypeDecls.Count);
    NTD := TTypeDecl(Rec.NestedTypeDecls.Items[0]);
    AssertEquals('nested type name', 'TInner', NTD.Name);
    AssertTrue('nested def is a record', NTD.Def is TRecordTypeDef);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestParse_RecordNestedType_KeepsOuterMembers;
var
  Prog: TProgram;
  Rec:  TRecordTypeDef;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TOuter = record
            type
              TInner = record
                F: Int;
              end;
            X: Int;
          end;
        begin end.
        ''');
  try
    Rec := TRecordTypeDef(TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def);
    AssertEquals('1 nested type', 1, Rec.NestedTypeDecls.Count);
    AssertEquals('outer field survived', 1, Rec.Fields.Count);
    AssertEquals('outer field name', 'X',
      TFieldDecl(Rec.Fields.Items[0]).Names[0]);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestParse_RecordNestedType_TakesSectionVisibility;
var
  Prog: TProgram;
  Rec:  TRecordTypeDef;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TOuter = record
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
    Rec := TRecordTypeDef(TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def);
    AssertEquals('2 nested types', 2, Rec.NestedTypeDecls.Count);
    AssertTrue('THidden is strict private',
      TTypeDecl(Rec.NestedTypeDecls.Items[0]).Visibility = mvStrictPrivate);
    AssertTrue('TShown is public',
      TTypeDecl(Rec.NestedTypeDecls.Items[1]).Visibility = mvPublic);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestParse_RecordType_MultiNameField;
var
  Prog: TProgram;
  Rec:  TRecordTypeDef;
  Fld:  TFieldDecl;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TPoint = record
            X, Y: Int;
          end;
        begin end.
        ''');
  try
    Rec := TRecordTypeDef(TTypeDecl(Prog.Block.TypeDecls.Items[0]).Def);
    AssertEquals('1 field group', 1, Rec.Fields.Count);
    Fld := TFieldDecl(Rec.Fields.Items[0]);
    AssertEquals('2 names', 2, Fld.Names.Count);
    AssertEquals('First',  'X', Fld.Names.Strings[0]);
    AssertEquals('Second', 'Y', Fld.Names.Strings[1]);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestParse_VarOfRecordType;
var
  Prog: TProgram;
  Decl: TVarDecl;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        var P: TPoint;
        begin end.
        ''');
  try
    AssertEquals('1 var', 1, Prog.Block.Decls.Count);
    Decl := TVarDecl(Prog.Block.Decls.Items[0]);
    AssertEquals('Var name', 'P', Decl.Names.Strings[0]);
    AssertEquals('Var type', 'TPoint', Decl.TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestParse_FieldAssignment;
var
  Prog: TProgram;
  Stmt: TFieldAssignment;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        var Pt: TPoint;
        begin
          Pt.X := 10
        end.
        ''');
  try
    AssertEquals('1 stmt', 1, Prog.Block.Stmts.Count);
    AssertTrue('Is TFieldAssignment',
      Prog.Block.Stmts.Items[0] is TFieldAssignment);
    Stmt := TFieldAssignment(Prog.Block.Stmts.Items[0]);
    AssertEquals('Record var', 'Pt',  Stmt.RecordName);
    AssertEquals('Field name', 'X',   Stmt.FieldName);
    AssertTrue('Expr is TIntLiteral', Stmt.Expr is TIntLiteral);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestParse_FieldAccessInExpr;
var
  Prog: TProgram;
  Bin:  TBinaryExpr;
begin
  Prog := ParseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        var Pt: TPoint; N: Int;
        begin
          N := Pt.X + 1
        end.
        ''');
  try
    Bin := TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertTrue('Left is TFieldAccessExpr', Bin.Left is TFieldAccessExpr);
    AssertEquals('Record', 'Pt', TFieldAccessExpr(Bin.Left).RecordName);
    AssertEquals('Field',  'X',  TFieldAccessExpr(Bin.Left).FieldName);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic                                                            }
{ ------------------------------------------------------------------ }

procedure TRecordTests.TestSemantic_RecordType_Registered;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        begin end.
        ''');
  try
    AssertNotNull('TPoint in symbol table',
      Prog.SymbolTable.FindType('TPoint'));
    AssertEquals('TPoint is tyRecord',
      Ord(tyRecord),
      Ord(Prog.SymbolTable.FindType('TPoint').Kind));
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestSemantic_RecordType_FieldsResolved;
var
  Prog: TProgram;
  RT:   TRecordTypeDesc;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int32;
            Y: Int32;
          end;
        begin end.
        ''');
  try
    RT := TRecordTypeDesc(Prog.SymbolTable.FindType('TPoint'));
    AssertEquals('2 fields', 2, RT.Fields.Count);
    AssertEquals('X type',
      Ord(tyInteger), Ord(TFieldInfo(RT.Fields.Items[0]).TypeDesc.Kind));
    AssertEquals('Y type',
      Ord(tyInteger), Ord(TFieldInfo(RT.Fields.Items[1]).TypeDesc.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestSemantic_RecordVar_HasRecordType;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        var Pt: TPoint;
        begin end.
        ''');
  try
    AssertEquals('Var is tyRecord',
      Ord(tyRecord),
      Ord(TVarDecl(Prog.Block.Decls.Items[0]).ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestSemantic_FieldAssign_OK;
begin
  AnalyseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        var Pt: TPoint;
        begin
          Pt.X := 42
        end.
        '''
  ).Free();
end;

procedure TRecordTests.TestSemantic_FieldAssign_TypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        var Pt: TPoint;
        begin
          Pt.X := 'hello'
        end.
        ''');
end;

procedure TRecordTests.TestSemantic_FieldAccess_TypeIsFieldType;
var
  Prog:   TProgram;
  Access: TFieldAccessExpr;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          TPoint = record
            X: Int32;
          end;
        var Pt: TPoint; N: Int32;
        begin
          N := Pt.X
        end.
        ''');
  try
    Access := TFieldAccessExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertEquals('Field access type',
      Ord(tyInteger), Ord(Access.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestSemantic_FieldAccess_UnknownField_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TPoint = record
            X: Int;
          end;
        var Pt: TPoint; N: Int;
        begin
          N := Pt.Z
        end.
        ''');
end;

procedure TRecordTests.TestSemantic_FieldAccess_OnNonRecord_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var N: Int;
        begin
          N := N.X
        end.
        ''');
end;

{ ------------------------------------------------------------------ }
{ Code generation                                                     }
{ ------------------------------------------------------------------ }

procedure TRecordTests.TestSemantic_FourByteRecord_TotalSizeIs4;
const
  Src =
    '''
        program P;
        type
          TFourBytes = record
            A: Byte;
            B: Byte;
            C: Byte;
            D: Byte;
          end;
        var R: TFourBytes;
        begin end.
        ''';
var
  Prog: TProgram;
  RT:   TRecordTypeDesc;
begin
  Prog := AnalyseSrc(Src);
  try
    RT := TRecordTypeDesc(TVarDecl(Prog.Block.Decls.Items[0]).ResolvedType);
    AssertEquals('record of four Byte fields totals 4 bytes',
      4, RT.TotalSize());
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestSemantic_ByteThenInteger_AlignsInteger;
const
  Src =
    '''
        program P;
        type
          TMixed = record
            A: Byte;
            B: Int32;
          end;
        var R: TMixed;
        begin end.
        ''';
var
  Prog: TProgram;
  RT:   TRecordTypeDesc;
  F:    TFieldInfo;
begin
  Prog := AnalyseSrc(Src);
  try
    RT := TRecordTypeDesc(TVarDecl(Prog.Block.Decls.Items[0]).ResolvedType);
    F  := RT.FindField('B');
    AssertEquals('Int32 after Byte aligns to offset 4', 4, F.Offset);
    AssertEquals('record total size is 8 (1 byte + 3 pad + 4)', 8, RT.TotalSize());
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestSemantic_ByteFieldOffsets_Are0123;
const
  Src =
    '''
        program P;
        type
          TFourBytes = record
            A: Byte;
            B: Byte;
            C: Byte;
            D: Byte;
          end;
        var R: TFourBytes;
        begin end.
        ''';
var
  Prog: TProgram;
  RT:   TRecordTypeDesc;
begin
  Prog := AnalyseSrc(Src);
  try
    RT := TRecordTypeDesc(TVarDecl(Prog.Block.Decls.Items[0]).ResolvedType);
    AssertEquals('A at 0', 0, RT.FindField('A').Offset);
    AssertEquals('B at 1', 1, RT.FindField('B').Offset);
    AssertEquals('C at 2', 2, RT.FindField('C').Offset);
    AssertEquals('D at 3', 3, RT.FindField('D').Offset);
  finally
    Prog.Free();
  end;
end;

procedure TRecordTests.TestSemantic_ThreeSingleRecord_TotalSizeIs12;
const
  Src =
    '''
        program P;
        type
          TVec3 = record
            X: Float32;
            Y: Float32;
            Z: Float32;
          end;
        var V: TVec3;
        begin end.
        ''';
var
  Prog: TProgram;
  RT:   TRecordTypeDesc;
begin
  Prog := AnalyseSrc(Src);
  try
    RT := TRecordTypeDesc(TVarDecl(Prog.Block.Decls.Items[0]).ResolvedType);
    AssertEquals('record of three Single fields totals 12 bytes (4-byte align)',
      12, RT.TotalSize());
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Code generation                                                     }
{ ------------------------------------------------------------------ }

procedure TRecordTests.TestCodegen_ConstRecordParam_NoAddRef;
const
  Src = '''
    program P;
    type TR = record S: string; end;
    procedure ReadOnly(const R: TR);
    var L: Int;
    begin
      L := Length(R.S);
      WriteLn(L)
    end;
    begin end.
    ''';
var
  I: Int;
  Target: string;
begin
  { A const record parameter is borrowed: the callee neither retains nor
    releases its managed fields.  An extra retain/release pair would be
    balanced, so a running program cannot see it -- only the code can. }
  for I := 0 to 1 do
  begin
    if I = 0 then
      Target := TargetX86_64
    else
      Target := TargetArm64;
    AssertTrue(Target + ': no AddRef for a const record param',
      Pos('_StringAddRef', GenAsm(Src, Target)) < 0);
    AssertTrue(Target + ': no Release for a const record param',
      Pos('_StringRelease', GenAsm(Src, Target)) < 0);
  end;
end;

procedure TRecordTests.TestCodegen_StmtRecordMethodOnClassRecordField_PassesAddress;
const
  Src = '''
    program P;
    type
      TInner = record
        A, B: Int32;
        procedure Bump;
      end;
      TBox = class
        N: Int32;
        R: TInner;
      end;
    procedure TInner.Bump; begin A := A + 100 end;
    var Bx: TBox;
    begin
      Bx := TBox.Create();
      Bx.R.Bump()
    end.
    ''';
begin
  { Bx.R.Bump(); as a STATEMENT: the receiver is an expression (ObjectName is
    empty), and a record method's Self is the field's ADDRESS, instance + 12.
    x86-64 took the named-record arm and emitted EmitVarAddr of the empty
    name -- `leaq (%rip)` -- so Bump wrote through a garbage Self
    (BUG-20261009-x86-class-record-field-method-stmt, segfault on Linux). }
  AssertEquals('Self = Bx + field offset', '',
    AsmMissing(Src, 'leaq 12(%rcx), %rcx', 'add x0, x0, #12'));
  AssertTrue('x86-64: no address of an empty-named symbol',
    Pos('leaq (%rip)', GenAsm(Src, TargetX86_64)) < 0);
end;

procedure TRecordTests.TestCodegen_ManagedRecordCallReceiver_FieldsReleased;
const
  { one statement-form and one expression-form use, in separate programs so
    each assertion sees exactly one call site }
  SrcStmt = '''
    program P;
    type
      TTag = class end;
      TM = record
        T: TTag;
        function Show: Int;
      end;
    function TM.Show: Int; begin Result := 1 end;
    function Make: TM; begin Result.T := TTag.Create() end;
    begin
      Make().Show()
    end.
    ''';
  SrcExpr = '''
    program P;
    type
      TTag = class end;
      TM = record
        T: TTag;
        function Show: Int;
      end;
    function TM.Show: Int; begin Result := 1 end;
    function Make: TM; begin Result.T := TTag.Create() end;
    var K: Int;
    begin
      K := Make().Show()
    end.
    ''';
var
  I, J, P: Int;
  Target, Src, AsmT, Call, Rel, Tail: string;
begin
  { Make().Show(): the record Make returns is a transient receiver that owns
    its managed fields; once Show returns, the T field must be released.
    x86-64 never released it, in either position (and the statement form
    also left the receiver buffer on the stack), so every such call leaked
    (BUG-20261009-x86-managed-callresult-receiver-leak). }
  for I := 0 to 1 do
    for J := 0 to 1 do
    begin
      if I = 0 then
      begin
        Target := TargetX86_64;
        Call := #9'callq TM..Show';
        Rel := #9'callq _ClassRelease';
      end
      else
      begin
        Target := TargetArm64;
        Call := #9'bl _TM..Show';
        Rel := #9'bl __ClassRelease';
      end;
      if J = 0 then Src := SrcStmt else Src := SrcExpr;
      AsmT := GenAsm(Src, Target);
      P := Pos(Call, AsmT);
      AssertTrue(Target + ': Show called', P >= 0);
      Tail := Copy(AsmT, P, Length(AsmT) - P);
      AssertTrue(Target + ': receiver field released after the call (' +
        IntToStr(J) + ')', Pos(Rel, Tail) > 0);
    end;
end;

procedure TRecordTests.TestCodegen_FloatFieldOfRecordCall_FreesBuffer;
const
  Src = '''
    program P;
    type TF2 = record A, B: Float32; end;
    function M2(A, B: Float32): TF2;
    begin
      Result.A := A;
      Result.B := B
    end;
    begin
      WriteLn(M2(7, 8).B:0:2)
    end.
    ''';
begin
  { M2(..).B in float context: x86-64 materialises the call into a stack
    buffer and must free it right after loading the field.  The float arm
    went through EmitFieldAddrToRcx, which never freed it, so %rsp drifted
    under WriteLn's already-pushed format string and the program crashed. }
  AssertTrue('x86-64: buffer freed right after the field load',
    Pos(#9'movss (%rcx), %xmm0' + #10 + #9'addq $16, %rsp',
      GenAsm(Src, TargetX86_64)) >= 0);
end;

procedure TRecordTests.TestCodegen_DiscardedRecordMethodResult_FieldsReleased;
const
  Src = '''
    program P;
    type
      TTok = record Kind: Int; Value: string; end;
      TLexer = class
        function Next(): TTok;
        procedure Again();
      end;
      TOwner = class
        FLex: TLexer;
        procedure Run();
      end;
    function TLexer.Next(): TTok;
    begin
      Result.Kind := 1;
      Result.Value := 'v'
    end;
    procedure TLexer.Again();
    begin
      Next()
    end;
    procedure TOwner.Run();
    begin
      FLex.Next()
    end;
    var L: TLexer;
    begin
      L := TLexer.Create();
      L.Next();
      L.Free()
    end.
    ''';
var
  I, P, Q, Sites: Int;
  Target, AsmT, Call, CallOp, Rel, Tail: string;
begin
  { A method call statement whose managed record result is discarded --
    on a named receiver (L.Next();), a field of Self (FLex.Next();) or
    implicit Self (Next();) -- must hand the callee a real sret buffer and
    release the fields it handed over: the next call after each Next is the
    Value field's release.  arm64 rejected all three as not yet lowered;
    x86-64 lowered the implicit-Self one as a bare call with Self in %rdi,
    where the sret pointer belongs, so the callee wrote its record over the
    object. }
  for I := 0 to 1 do
  begin
    if I = 0 then
    begin
      Target := TargetX86_64;
      Call := #9'callq TLexer..Next';
      CallOp := #9'callq ';
      Rel := #9'callq _StringRelease';
    end
    else
    begin
      Target := TargetArm64;
      Call := #9'bl _TLexer..Next';
      CallOp := #9'bl ';
      Rel := #9'bl __StringRelease';
    end;
    AsmT := GenAsm(Src, Target);
    Sites := 0;
    P := Pos(Call, AsmT);
    while P >= 0 do
    begin
      Sites := Sites + 1;
      Tail := Copy(AsmT, P + Length(Call), Length(AsmT));
      Q := Pos(CallOp, Tail);
      AssertTrue(Target + ': a call follows Next', Q >= 0);
      AssertEquals(Target + ': the discarded result''s field is released next',
        Rel, Copy(Tail, Q, Length(Rel)));
      AsmT := Tail;
      P := Pos(Call, AsmT);
    end;
    AssertEquals(Target + ': three discarding call sites', 3, Sites);
  end;
end;

procedure TRecordTests.TestCodegen_InheritedAndIntfRecordReturn_Lowered;
const
  Src = '''
    program P;
    type
      TRect = record Name: string; N: Int; end;
      IShape = interface
        function MakeRect(AN: Int): TRect;
      end;
      TShape = class(IShape)
        function MakeRect(AN: Int): TRect;
      end;
      TDeriv = class(TShape)
        function MakeRect(AN: Int): TRect;
      end;
    function TShape.MakeRect(AN: Int): TRect;
    begin
      Result.N := AN
    end;
    function TDeriv.MakeRect(AN: Int): TRect;
    begin
      inherited MakeRect(AN)
    end;
    var M: IShape; R: TRect;
    begin
      M := TShape.Create();
      R := M.MakeRect(5)
    end.
    ''';
var
  Arm: string;
  At: Int;
begin
  { `inherited MakeRect(AN);` (statement form, sets Result) is a STATIC call
    to the parent body with an sret buffer; `R := M.MakeRect(5)` is an itab
    dispatch handing the callee a buffer (x8 on arm64).  arm64 rejected both
    as not yet lowered. }
  AssertEquals('inherited record call is a static parent call', '',
    AsmMissing(Src, #9'callq TShape..MakeRect', #9'bl _TShape..MakeRect'));
  { the buffer is the call's own frame scratch, wherever the frame puts it }
  Arm := GenAsm(Src, TargetArm64);
  At := Pos(#9'bl _TShape..MakeRect', Arm);
  AssertTrue('the inherited call gets a result buffer in x8',
    Pos(#9'sub x8, x29, #', Copy(Arm, At - 24, 24)) >= 0);
  AssertEquals('interface record call passes a result buffer', '',
    AsmMissing(Src, #9'callq *%r11', #9'sub x8, x29'));
end;

procedure TRecordTests.TestCodegen_RecordCallOnOwnedReceiver_ReleasesIt;
const
  Src = '''
    program P;
    type
      TT = record K: Int; V: string; end;
      TL = class function Next(): TT; end;
    function TL.Next(): TT; begin Result.K := 1; Result.V := 'v' end;
    function MakeL(): TL; begin Result := TL.Create() end;
    var T: TT;
    begin
      T := MakeL().Next()
    end.
    ''';
begin
  { MakeL().Next() returning a record: the owned +1 receiver is released --
    deferred to the statement end on x86-64, parked and released right after
    the call on arm64 (which rejected the form as not yet lowered; x86-64
    leaked the object). }
  AssertEquals('the owned receiver is released', '',
    AsmMissing(Src, #9'movq %rax, _pendrel.n0(%rip)',
      #9'stp d2, d3, [sp, #-16]!' + #10 + #9'ldur x0, [x29, #-168]' + #10 +
        #9'bl __ClassRelease'));
end;

procedure TRecordTests.TestCodegen_ChainedManagedRecordFieldStore_RetainsSource;
const
  Src = '''
      program P;
      type
        TMR = record S: string; N: Int; end;
        TObj = class
          MR: TMR;
        end;
        TBox = class
          O: TObj;
        end;
      procedure Put(B: TBox; const X: TMR);
      begin
        B.O.MR := X
      end;
      begin
      end.
      ''';
begin
  AssertEquals('the source string is retained', '',
    AsmMissing(Src, 'callq _StringAddRef', 'bl __StringAddRef'));
end;

{ A record-typed FIELD named bare as a method receiver inside a class or
  record method (R.Get(), X.Bump(1)) resolves through implicit Self.  Once
  rejected as "Undeclared identifier 'R'"
  (BUG-20261009-implicit-record-field-method-call). }
procedure TRecordTests.TestSemantic_BareRecordFieldReceiver_InMethod_OK;
begin
  AssertEquals('accepted', '', SemanticError('''
      program RF;
      type
        TInner = record
          A: Int;
          function Get: Int;
          procedure Bump(N: Int);
        end;
        TBox = class
          R: TInner;
          function Peek: Int;
          procedure Poke;
        end;
        TPair = record
          X: TInner;
          function Sum: Int;
        end;
      function TInner.Get: Int; begin Result := A end;
      procedure TInner.Bump(N: Int); begin A := A + N end;
      function TBox.Peek: Int; begin Result := R.Get() end;
      procedure TBox.Poke; begin R.Bump(5) end;
      function TPair.Sum: Int; begin X.Bump(1); Result := X.Get() + 100 end;
      var B: TBox; P: TPair;
      begin
        B := TBox.Create();
        B.R.A := High(Int) - 5;
        B.Poke();
        WriteLn(B.Peek());
        P.X.A := -1;
        WriteLn(P.Sum(), ' ', P.X.A)
      end.
      '''));
end;

procedure TRecordTests.TestSemantic_NestedTypeIntrinsics_InMethod_OK;
begin
  AssertEquals('accepted', '', SemanticError('''
      program NI;
      type
        TMap = class
        private
          type
            TSmall = UInt16;
            TSlot = record Key: UInt32; Occupied: Boolean; end;
        public
          procedure Run();
        end;
      procedure TMap.Run();
      const
        N = SizeOf(TSlot) + High(TSmall) + Low(TSmall);
      begin
        WriteLn(SizeOf(TSlot), High(TSmall), Low(TSmall), N);
      end;
      begin
      end.
      '''));
end;

initialization
  RegisterTest(TRecordTests);

end.
