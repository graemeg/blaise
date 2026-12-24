{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.pointers;

{ Tests for pointer type infrastructure: ^T types, P^ dereference,
  P^ := V store, GetMem/FreeMem/ReallocMem built-ins, and pointer arithmetic. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic,
  blaise.codegen.native, blaise.codegen.native.backend, blaise.codegen.target,
  cp.test.harness;

type
  TPointerTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AssertScaledOffset(const AMsg: string; AExpr: TASTExpr;
      AScale: Int);
    procedure AnalyseExpectError(const ASrc: string);
  published
    { P^.Inner^.V := X and R.Inner^.V := X are writes through the second
      pointer: the last statement of each is a pointer or field write }
    procedure TestParse_WriteThroughChainedDeref;
    { P^.Arr[I].F := X and P^.Arr[I][J] := X parse as writes }
    procedure TestParse_WriteThroughDerefFieldElement;
    { TRec(P^), TRec(L[0]^), TRec(A[1]): a same-type record cast of a
      dereference or an element generates on both ISAs (arm64 stopped with
      "record address of an expression that is not a variable ...") }
    procedure TestAsm_RecordCastOfDerefAndElement;
    { An Int32 variable is read at its own 4-byte width with sign extension
      (x86-64 movslq, arm64 ldrsw), never as its whole 8-byte slot: a write
      through a pointer or by Move leaves the slot's upper half stale. }
    procedure TestCodegen_Int32Var_LoadedSignExtended;
    { P^ := Row through a pointer to a static array copies the row; a managed
      row retains the source's elements (x86-64 stored the row's ADDRESS,
      arm64 stopped with 'pointer write of a managed static array') }
    procedure TestCodegen_PointerWriteOfStaticArray_CopiesAndRetains;
    { ------------------------------------------------------------------ }
    { Parser — pointer type names and expressions                          }
    { ------------------------------------------------------------------ }
    procedure TestParse_PointerTypeName_Caret;
    procedure TestParse_DerefExpr_NodeType;
    procedure TestParse_PointerWriteStmt_NodeType;

    { ------------------------------------------------------------------ }
    { Semantic — tyPointer kind and typed pointer base type                }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_UntypedPointer_Kind;
    procedure TestSemantic_TypedPointer_Kind;
    procedure TestSemantic_TypedPointer_BaseType;
    procedure TestSemantic_GetMem_ReturnsPointer;
    procedure TestSemantic_FreeMem_IsCallable;
    procedure TestSemantic_Deref_ResolvedType;
    procedure TestSemantic_PointerWrite_AcceptsMatchingType;
    { System's pointer aliases (PInteger, PByte, PInt64, ...) need no uses
      entry, and each is the very type its ^Base spelling names. }
    procedure TestSemantic_SystemPointerAliases_BaseTypes;
    procedure TestSemantic_SystemPointerAlias_IsCaretType;
    { A program or unit may still declare its own same-named alias. }
    procedure TestSemantic_SystemPointerAlias_Redeclarable;
    { the base of a pointer type must exist
      (BUG-20261220-pointer-alias-unknown-base) }
    procedure TestSemantic_PointerAlias_UnknownBaseRejected;
    procedure TestSemantic_PointerAlias_UnknownBaseNamesItsUnit;
    procedure TestSemantic_PointerAlias_ForwardAndGenericBases;

    { ------------------------------------------------------------------ }
    { BUG-035 — unsupported memory-builtin forms must be rejected cleanly }
    { (the native backend used to segfault on the nil ResolvedDecl)       }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_GetMem_StatementForm_Rejected;
    procedure TestSemantic_ReallocMem_StatementForm_Rejected;
    procedure TestSemantic_FreeMem_TwoArgs_Rejected;
    procedure TestSemantic_GetMem_WrongArity_Rejected;
    procedure TestSemantic_ReallocMem_WrongArity_Rejected;
    { A builtin FUNCTION in statement position that semantic still lets
      through must raise the backend's clean 'Unknown procedure' error on
      BOTH backends — never dereference the nil decl. }
    procedure TestNative_BuiltinFuncStatement_Compiles;

    { ------------------------------------------------------------------ }
    { Codegen — emit malloc / free / load / store / pointer arithmetic     }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Pointer(intExpr) and PtrUInt(ptrExpr) cast pairs                    }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Pointer_FromInt_ReturnsPointerType;
    procedure TestSemantic_PtrUInt_FromPointer_ReturnsUInt64Type;

    { ------------------------------------------------------------------ }
    { Typed-pointer arithmetic is scaled by SizeOf(T), as in FPC and C     }
    { (GH #262): ^T + N moves N elements, ^T - ^T counts elements          }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_PointerDifference_IsInt64;
    procedure TestSemantic_PointerDifference_ScaledByElementSize;
    procedure TestSemantic_PointerPlusInt_ScaledByElementSize;
    procedure TestSemantic_IntPlusPointer_ScaledByElementSize;
    procedure TestSemantic_IncTypedPointer_ScaledByElementSize;
    procedure TestSemantic_BytePointerPlusInt_NotScaled;
    procedure TestSemantic_PointerDifference_DifferentBase_Rejected;
    procedure TestSemantic_PointerDifference_TypedAndUntyped_Rejected;
    procedure TestSemantic_PointerPlusPointer_Rejected;
    procedure TestSemantic_PointerPlusFloat_Rejected;

    { ------------------------------------------------------------------ }
    { p^.field[index] := value (issue #118)                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_DerefFieldSubscript_Parses;

    { ------------------------------------------------------------------ }
    { P^.Method() / GetP()^ statements: the deref-then-field loops took   }
    { '.Name' eagerly, so P^.Get() was a field read followed by a call    }
    { ('Expression is not callable') and the statement forms did not      }
    { parse at all                                                         }
    { ------------------------------------------------------------------ }
    procedure TestParse_DerefMethodCallExpr_IsMethodCall;
    procedure TestParse_DerefMethodCallStmt_IsMethodCall;
    procedure TestParse_CallResultDerefWrite_IsPointerWrite;
    procedure TestParse_CallResultDerefFieldWrite_IsFieldAssignment;
    { P^.Greet() with P: ^IG dispatches through the pair at the pointer
      (x86-64 dispatched through undefined `_obj` / `_itab` symbols) }
    procedure TestNative_DerefInterfaceReceiver_PairAtPointer;

    { ------------------------------------------------------------------ }
    { Move(Source, Dest, Count) — overlap-safe byte copy intrinsic         }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_Move_Variables_Accepted;
    procedure TestSemantic_Move_DerefOperands_Accepted;
    procedure TestSemantic_Move_UnmanagedRecord_Accepted;
    procedure TestSemantic_Move_WrongArity_Rejected;
    procedure TestSemantic_Move_NonVariable_Rejected;
    procedure TestSemantic_Move_NonIntegerCount_Rejected;
    procedure TestSemantic_Move_String_Rejected;
    procedure TestSemantic_Move_ClassRef_Rejected;
    procedure TestSemantic_Move_DynArray_Rejected;
    procedure TestSemantic_Move_RecordWithString_Rejected;
    procedure TestSemantic_Move_StaticArrayOfInterface_Rejected;
    procedure TestSemantic_Move_GenericManagedInstance_Rejected;
    procedure TestNative_Move_CallsBlaiseMoveSourceFirst;

    { ------------------------------------------------------------------ }
    { FillByte(Dest, Count, Value) — byte fill intrinsic; FillChar is      }
    { recognised and pointed at FillByte (Blaise has no Char type)         }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_FillByte_Accepted;
    procedure TestSemantic_FillByte_WrongArity_Rejected;
    procedure TestSemantic_FillByte_NonVariable_Rejected;
    procedure TestSemantic_FillByte_NonIntegerCount_Rejected;
    procedure TestSemantic_FillByte_NonIntegerValue_Rejected;
    procedure TestSemantic_FillByte_ValueOutOfRange_Rejected;
    procedure TestSemantic_FillByte_Managed_Rejected;
    procedure TestSemantic_FillChar_NamesFillByte;
    procedure TestNative_FillByte_CallsBlaiseFillByte;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Source constants                                                     }
{ ------------------------------------------------------------------ }

const
  { Untyped pointer variable declaration }
  SrcUntypedPtr =
    '''
        program Prg;
        var P: Pointer;
        begin
        end.
        ''';

  { Typed pointer variable declaration }
  SrcTypedPtrDecl =
    '''
        program Prg;
        var P: ^Int32;
        begin
        end.
        ''';

  { GetMem allocation }
  SrcGetMem =
    '''
        program Prg;
        var P: Pointer;
        begin
          P := GetMem(8)
        end.
        ''';

  { FreeMem call }
  SrcFreeMem =
    '''
        program Prg;
        var P: Pointer;
        begin
          P := GetMem(8);
          FreeMem(P)
        end.
        ''';

  { Typed pointer: write and read through a typed pointer variable.
    No allocation needed — we test AST/IR shapes, not runtime correctness. }
  SrcTypedPtrRW =
    '''
        program Prg;
        var
          Ptr: ^Int32;
          V: Int32;
        begin
          Ptr^ := 42;
          V := Ptr^
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TPointerTests.ParseSrc(const ASrc: string): TProgram;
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

function TPointerTests.AnalyseSrc(const ASrc: string): TProgram;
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

procedure TPointerTests.AnalyseExpectError(const ASrc: string);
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

procedure TPointerTests.TestParse_PointerTypeName_Caret;
var
  Prog: TProgram;
  Decl: TVarDecl;
begin
  Prog := ParseSrc(SrcTypedPtrDecl);
  try
    Decl := TVarDecl(Prog.Block.Decls[0]);
    AssertEquals('^Int32', Decl.TypeName);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestParse_DerefExpr_NodeType;
var
  Prog:   TProgram;
  Assign: TAssignment;
begin
  { V := Ptr^ — RHS should be TDerefExpr }
  Prog := ParseSrc(SrcTypedPtrRW);
  try
    { Second stmt: V := Ptr^ }
    Assign := TAssignment(Prog.Block.Stmts[1]);
    AssertTrue('Deref should be TDerefExpr', Assign.Expr is TDerefExpr);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestParse_PointerWriteStmt_NodeType;
var
  Prog: TProgram;
begin
  { Ptr^ := 42 — should be TPointerWriteStmt }
  Prog := ParseSrc(SrcTypedPtrRW);
  try
    { First stmt: Ptr^ := 42 }
    AssertTrue('Ptr write should be TPointerWriteStmt',
      Prog.Block.Stmts[0] is TPointerWriteStmt);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic tests                                                       }
{ ------------------------------------------------------------------ }

procedure TPointerTests.TestSemantic_UntypedPointer_Kind;
var
  Prog: TProgram;
  Decl: TVarDecl;
begin
  Prog := AnalyseSrc(SrcUntypedPtr);
  try
    Decl := TVarDecl(Prog.Block.Decls[0]);
    AssertEquals('Untyped pointer kind', Ord(tyPointer),
      Ord(Decl.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_TypedPointer_Kind;
var
  Prog: TProgram;
  Decl: TVarDecl;
begin
  Prog := AnalyseSrc(SrcTypedPtrDecl);
  try
    Decl := TVarDecl(Prog.Block.Decls[0]);
    AssertEquals('Typed pointer kind', Ord(tyPointer),
      Ord(Decl.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_TypedPointer_BaseType;
var
  Prog:    TProgram;
  Decl:    TVarDecl;
  PtrDesc: TPointerTypeDesc;
begin
  Prog := AnalyseSrc(SrcTypedPtrDecl);
  try
    Decl    := TVarDecl(Prog.Block.Decls[0]);
    PtrDesc := TPointerTypeDesc(Decl.ResolvedType);
    AssertNotNull('Typed pointer should have BaseType', PtrDesc.BaseType);
    AssertEquals('BaseType should be Int32', 'Int32', PtrDesc.BaseType.Name);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_SystemPointerAliases_BaseTypes;
const
  Src =
    '''
    program P;
    var
      A: PInt32; B: PUInt32; C: PByte; D: PUInt16; E: PInt16;
      F: PInt64; G: PUInt64; H: PUInt64; I: PBoolean; J: PFloat64;
      K: PFloat32; L: PPointer; M: PInt8; N: PInt16; O: PInt32;
      Q: PUInt8; R: PUInt16; S: PUInt32; T: PPChar; U: PUInt;
      V: PInt; W: PUInt; X: PFloat; Y: PFloat32; Z: PFloat64;
    begin
    end.
    ''';
  Bases: array[0..24] of string = ('Int32', 'UInt32', 'Byte', 'UInt16',
    'Int16', 'Int64', 'UInt64', 'UInt64', 'Boolean', 'Float64', 'Float32',
    'Pointer', 'Int8', 'Int16', 'Int32', 'Byte', 'UInt16', 'UInt32',
    'PChar', 'UInt64', 'Int64', 'UInt64', 'Float64', 'Float32', 'Float64');
var
  Prog: TProgram;
  Decl: TVarDecl;
  I:    Int;
begin
  Prog := AnalyseSrc(Src);
  try
    for I := 0 to High(Bases) do
    begin
      Decl := TVarDecl(Prog.Block.Decls[I]);
      AssertTrue(Decl.TypeName + ' is a typed pointer',
        Decl.ResolvedType is TPointerTypeDesc);
      AssertEquals(Decl.TypeName + ' base type', Bases[I],
        TPointerTypeDesc(Decl.ResolvedType).BaseType.Name);
    end;
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_SystemPointerAlias_IsCaretType;
const
  Src =
    '''
    program P;
    var
      A: PInt32;
      B: ^Int32;
      C: PUInt32;
      D: PUInt32;
    begin
      A := B;
      B := A;
      C := D
    end.
    ''';
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);
  try
    AssertTrue('PInt32 and ^Int are one type',
      TVarDecl(Prog.Block.Decls[0]).ResolvedType =
      TVarDecl(Prog.Block.Decls[1]).ResolvedType);
    AssertTrue('PUInt32 and PUInt32 are one type',
      TVarDecl(Prog.Block.Decls[2]).ResolvedType =
      TVarDecl(Prog.Block.Decls[3]).ResolvedType);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_PointerAlias_UnknownBaseRejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    type
      T = ^Nope;
    begin
    end.
    ''');
  AssertTrue(Msg, Pos('Unknown type ''Nope''', Msg) >= 0);
  Msg := SemanticError('''
    program P;
    procedure R;
    type
      T = ^Nope;
    begin
    end;
    begin
    end.
    ''');
  AssertTrue('local: ' + Msg, Pos('Unknown type ''Nope''', Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_PointerAlias_UnknownBaseNamesItsUnit;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    type
      T = ^PtrInt;
    begin
    end.
    ''');
  AssertTrue(Msg, Pos('PtrInt', Msg) >= 0);
  AssertTrue(Msg, Pos('ClassicPascalTypes', Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_PointerAlias_ForwardAndGenericBases;
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc('''
    program P;
    type
      PNode = ^TNode;
      PPNode = ^PNode;
      PObj = ^TObj;
      PList = ^TBox<Int>;
      PEnum = ^TEnum;
      TNode = record
        Next: PNode;
        V: Int;
      end;
      TObj = class
        F: PObj;
      end;
      TBox<T> = class
        P: ^T;
      end;
      TEnum = (eA, eB);
    var
      N: TNode;
      P1: PNode;
      P2: PPNode;
      E: PEnum;
      O: PObj;
      L: PList;
    begin
      P1 := @N;
      P2 := @P1;
      P1 := P2^;
      P1^.Next := nil;
    end.
    ''');
  AssertTrue(Prog <> nil);
  Prog.Free();
end;

procedure TPointerTests.TestSemantic_SystemPointerAlias_Redeclarable;
const
  Src =
    '''
    program P;
    type
      PInteger = ^Int32;
      PByte = ^Int32;
    var
      A: PInteger;
      B: PByte;
    begin
    end.
    ''';
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);
  try
    AssertEquals('own PByte wins', 'Int32',
      TPointerTypeDesc(TVarDecl(Prog.Block.Decls[1]).ResolvedType).BaseType.Name);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_GetMem_ReturnsPointer;
var
  Prog:   TProgram;
  Assign: TAssignment;
begin
  Prog := AnalyseSrc(SrcGetMem);
  try
    Assign := TAssignment(Prog.Block.Stmts[0]);
    AssertEquals('GetMem result type', Ord(tyPointer),
      Ord(Assign.Expr.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_FreeMem_IsCallable;
var
  Prog: TProgram;
begin
  { Should not raise }
  Prog := AnalyseSrc(SrcFreeMem);
  Prog.Free();
end;

procedure TPointerTests.TestSemantic_Deref_ResolvedType;
var
  Prog:        TProgram;
  Assign:      TAssignment;
  DerefExpr:   TDerefExpr;
begin
  Prog := AnalyseSrc(SrcTypedPtrRW);
  try
    Assign    := TAssignment(Prog.Block.Stmts[1]);
    DerefExpr := TDerefExpr(Assign.Expr);
    AssertEquals('Deref result type', Ord(tyInteger),
      Ord(DerefExpr.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_PointerWrite_AcceptsMatchingType;
var
  Prog:     TProgram;
  PtrWrite: TPointerWriteStmt;
begin
  Prog := AnalyseSrc(SrcTypedPtrRW);
  try
    PtrWrite := TPointerWriteStmt(Prog.Block.Stmts[0]);
    AssertNotNull('PointerWrite BaseTy should be set', PtrWrite.BaseTy);
    AssertEquals('BaseTy should be Int32', 'Int32', PtrWrite.BaseTy.Name);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ BUG-035 — unsupported memory-builtin forms                           }
{ ------------------------------------------------------------------ }

procedure TPointerTests.TestSemantic_GetMem_StatementForm_Rejected;
begin
  { The classic Delphi/FPC two-arg procedure form is deliberately not
    supported — GetMem is a function in Blaise (P := GetMem(N)). }
  AnalyseExpectError(
    '''
        program Prg;
        var P: Pointer;
        begin
          GetMem(P, 8)
        end.
        ''');
end;

procedure TPointerTests.TestSemantic_ReallocMem_StatementForm_Rejected;
begin
  AnalyseExpectError(
    '''
        program Prg;
        var P: Pointer;
        begin
          P := GetMem(8);
          ReallocMem(P, 16)
        end.
        ''');
end;

procedure TPointerTests.TestSemantic_FreeMem_TwoArgs_Rejected;
begin
  { The Delphi FreeMem(P, Size) form is not supported either. }
  AnalyseExpectError(
    '''
        program Prg;
        var P: Pointer;
        begin
          P := GetMem(8);
          FreeMem(P, 8)
        end.
        ''');
end;

procedure TPointerTests.TestSemantic_GetMem_WrongArity_Rejected;
begin
  AnalyseExpectError(
    '''
        program Prg;
        var P: Pointer;
        begin
          P := GetMem(1, 2)
        end.
        ''');
end;

procedure TPointerTests.TestSemantic_ReallocMem_WrongArity_Rejected;
begin
  AnalyseExpectError(
    '''
        program Prg;
        var P: Pointer;
        begin
          P := ReallocMem(P)
        end.
        ''');
end;

procedure TPointerTests.TestNative_BuiltinFuncStatement_Compiles;
const
  Src =
    '''
        program Prg;
        var S: String;
        begin
          S := 'x';
          Length(S)
        end.
        ''';
begin
  { Length is a builtin FUNCTION.  As a statement it reached the backend as a
    procedure call with no lowering: first a compiler segfault (BUG-035),
    then a clean 'Unknown procedure' error.  The semantic pass now lowers it
    to its expression form, so it compiles on both ISAs. }
  AssertTrue('x86-64', GenAsm(Src, TargetX86_64) <> '');
  AssertTrue('arm64', GenAsm(Src, TargetArm64) <> '');
end;

{ ------------------------------------------------------------------ }
{ Codegen tests                                                        }
{ ------------------------------------------------------------------ }

const
  SrcPointerFromInt =
    'program Prg;' +
    'var N: Int; P: Pointer;' +
    'begin N := 42; P := Pointer(N) end.';

  SrcPtrUIntFromPtr =
    'program Prg;' +
    'var P: Pointer; U: UInt64;' +
    'begin P := nil; U := UInt(P) end.';

procedure TPointerTests.TestSemantic_Pointer_FromInt_ReturnsPointerType;
var
  Prog: TProgram;
  Assign: TAssignment;
  Cast: TFuncCallExpr;
begin
  Prog := AnalyseSrc(SrcPointerFromInt);
  try
    Assign := TAssignment(Prog.Block.Stmts.Items[1]);
    Cast   := TFuncCallExpr(Assign.Expr);
    AssertEquals('cast resolves to tyPointer',
      Ord(tyPointer), Ord(Cast.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_PtrUInt_FromPointer_ReturnsUInt64Type;
var
  Prog: TProgram;
  Assign: TAssignment;
  Cast: TFuncCallExpr;
begin
  Prog := AnalyseSrc(SrcPtrUIntFromPtr);
  try
    Assign := TAssignment(Prog.Block.Stmts.Items[1]);
    Cast   := TFuncCallExpr(Assign.Expr);
    AssertEquals('cast resolves to tyUInt64',
      Ord(tyUInt64), Ord(Cast.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

const
  SrcPtrDiff =
    '''
    program PT;
    var s, e: ^Int16; a: array[0..254] of Int16; x: Int64;
    begin
      e := @a[254];
      s := @a[0];
      x := e - s;
    end.
    ''';

procedure TPointerTests.TestSemantic_PointerDifference_IsInt64;
var
  Prog: TProgram;
  Assign: TAssignment;
begin
  Prog := AnalyseSrc(SrcPtrDiff);
  try
    Assign := TAssignment(Prog.Block.Stmts.Items[2]);
    AssertEquals('^T - ^T is Int64', Ord(tyInt64),
      Ord(Assign.Expr.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

{ e - s lowers to (e - s) div SizeOf(Int16): the byte difference divided by
  the element size }
procedure TPointerTests.TestSemantic_PointerDifference_ScaledByElementSize;
var
  Prog: TProgram;
  Assign: TAssignment;
  Bin, Inner: TBinaryExpr;
begin
  Prog := AnalyseSrc(SrcPtrDiff);
  try
    Assign := TAssignment(Prog.Block.Stmts.Items[2]);
    AssertTrue('a binary expression', Assign.Expr is TBinaryExpr);
    Bin := TBinaryExpr(Assign.Expr);
    AssertEquals('outer op is div', Ord(boDiv), Ord(Bin.Op));
    AssertTrue('divisor is a literal', Bin.Right is TIntLiteral);
    AssertEquals('divisor is SizeOf(Int16)', 2, TIntLiteral(Bin.Right).Value);
    AssertTrue('dividend is the byte difference', Bin.Left is TBinaryExpr);
    Inner := TBinaryExpr(Bin.Left);
    AssertEquals('inner op is -', Ord(boSub), Ord(Inner.Op));
    AssertEquals('byte difference is Int64', Ord(tyInt64),
      Ord(Inner.ResolvedType.Kind));
  finally
    Prog.Free();
  end;
end;

{ Asserts AExpr is AOffset * AScale, the scaled offset of a pointer step }
procedure TPointerTests.AssertScaledOffset(const AMsg: string; AExpr: TASTExpr;
  AScale: Int);
var
  Scale: TBinaryExpr;
begin
  AssertTrue(AMsg + ': offset is scaled', AExpr is TBinaryExpr);
  Scale := TBinaryExpr(AExpr);
  AssertEquals(AMsg + ': scale op is *', Ord(boMul), Ord(Scale.Op));
  AssertTrue(AMsg + ': scale factor is a literal', Scale.Right is TIntLiteral);
  AssertEquals(AMsg + ': scale factor', AScale, TIntLiteral(Scale.Right).Value);
end;

{ P + N lowers to P + N * SizeOf(T) }
procedure TPointerTests.TestSemantic_PointerPlusInt_ScaledByElementSize;
var
  Prog: TProgram;
  Bin: TBinaryExpr;
begin
  Prog := AnalyseSrc('''
    program PT;
    var p, q: ^Int64; n: Int;
    begin
      q := p + n;
      q := p - n;
    end.
    ''');
  try
    Bin := TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertEquals('op stays +', Ord(boAdd), Ord(Bin.Op));
    AssertEquals('result is the pointer type', Ord(tyPointer),
      Ord(Bin.ResolvedType.Kind));
    AssertScaledOffset('p + n', Bin.Right, 8);
    Bin := TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[1]).Expr);
    AssertEquals('op stays -', Ord(boSub), Ord(Bin.Op));
    AssertScaledOffset('p - n', Bin.Right, 8);
  finally
    Prog.Free();
  end;
end;

{ N + P lowers to N * SizeOf(T) + P }
procedure TPointerTests.TestSemantic_IntPlusPointer_ScaledByElementSize;
var
  Prog: TProgram;
  Bin: TBinaryExpr;
begin
  Prog := AnalyseSrc('''
    program PT;
    var p, q: ^Int32; n: Int;
    begin
      q := n + p;
    end.
    ''');
  try
    Bin := TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[0]).Expr);
    AssertEquals('result is the pointer type', Ord(tyPointer),
      Ord(Bin.ResolvedType.Kind));
    AssertScaledOffset('n + p', Bin.Left, 4);
  finally
    Prog.Free();
  end;
end;

{ Inc(P) / Inc(P, N) / Dec on a typed pointer step SizeOf(T) bytes }
procedure TPointerTests.TestSemantic_IncTypedPointer_ScaledByElementSize;
var
  Prog: TProgram;
  Call: TProcCall;
begin
  Prog := AnalyseSrc('''
    program PT;
    var p: ^Int32; n: Int;
    begin
      Inc(p);
      Dec(p, n);
    end.
    ''');
  try
    Call := TProcCall(Prog.Block.Stmts.Items[0]);
    AssertEquals('Inc(p) gains its step', 2, Call.Args.Count);
    AssertTrue('Inc(p) steps SizeOf(Int32)',
      TASTExpr(Call.Args.Items[1]) is TIntLiteral);
    AssertEquals('Inc(p) step', 4,
      TIntLiteral(Call.Args.Items[1]).Value);
    Call := TProcCall(Prog.Block.Stmts.Items[1]);
    AssertScaledOffset('Dec(p, n)', TASTExpr(Call.Args.Items[1]), 4);
  finally
    Prog.Free();
  end;
end;

{ ^Byte, PChar and untyped Pointer step one byte: no scaling node }
procedure TPointerTests.TestSemantic_BytePointerPlusInt_NotScaled;
var
  Prog: TProgram;
  I: Int;
begin
  Prog := AnalyseSrc('''
    program PT;
    var b: ^Byte; r: Pointer; c: PChar; n: Int;
    begin
      b := b + n;
      r := r + n;
      c := c + n;
    end.
    ''');
  try
    for I := 0 to 2 do
      AssertTrue('offset not scaled in statement ' + IntToStr(I),
        TBinaryExpr(TAssignment(Prog.Block.Stmts.Items[I]).Expr).Right
          is TIdentExpr);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestSemantic_PointerDifference_DifferentBase_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program PT;
    var a: ^Int16; b: ^Int32; x: Int;
    begin
      x := a - b;
    end.
    ''');
  AssertTrue('different element types: ' + Msg, Pos(
    'Pointer subtraction needs two pointers of the same type, got ''^Int16'' and ''^Int32''',
    Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_PointerDifference_TypedAndUntyped_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program PT;
    var a: ^Int16; r: Pointer; x: Int;
    begin
      x := a - r;
    end.
    ''');
  AssertTrue('typed minus untyped: ' + Msg, Pos(
    'Pointer subtraction needs two pointers of the same type',
    Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_PointerPlusFloat_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program PT;
    var a: ^Int16; f: Float64;
    begin
      a := a + f;
    end.
    ''');
  AssertTrue('pointer + float: ' + Msg, Pos(
    'A pointer offset must be an integer, not ''Float64''', Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_PointerPlusPointer_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program PT;
    var a, b, c: ^Int16;
    begin
      c := a + b;
    end.
    ''');
  AssertTrue('pointer + pointer is rejected', Msg <> '');
end;

const
  SrcDerefFieldSubscript =
    '''
    program P;
    type
      PRec = ^TRec;
      TRec = record
        DA: array of Int;
      end;
    var
      Ptr: PRec;
      R: TRec;
    begin
      Ptr := @R;
      SetLength(R.DA, 3);
      Ptr^.DA[0] := 100
    end.
    ''';

procedure TPointerTests.TestParse_DerefFieldSubscript_Parses;
var Prog: TProgram;
begin
  Prog := ParseSrc(SrcDerefFieldSubscript);
  AssertNotNull('program parsed', Prog);
  Prog.Free();
end;

const
  SrcDerefCalls =
    '''
        program Prg;
        begin
          N := P^.Get();
          P^.Bump();
          GetP()^ := 7;
          GetP()^.X := 8;
          N := (P)^.Get()
        end.
        ''';

procedure TPointerTests.TestParse_DerefMethodCallExpr_IsMethodCall;
var
  Prog: TProgram;
  E: TASTExpr;
begin
  Prog := ParseSrc(SrcDerefCalls);
  try
    E := TAssignment(Prog.Block.Stmts[0]).Expr;
    AssertTrue('P^.Get() is a method call', E is TMethodCallExpr);
    AssertTrue('its receiver is the deref',
      TMethodCallExpr(E).ObjExpr is TDerefExpr);
    E := TAssignment(Prog.Block.Stmts[4]).Expr;
    AssertTrue('(P)^.Get() is a method call', E is TMethodCallExpr);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestParse_DerefMethodCallStmt_IsMethodCall;
var
  Prog: TProgram;
begin
  Prog := ParseSrc(SrcDerefCalls);
  try
    AssertTrue('P^.Bump() is a method-call statement',
      Prog.Block.Stmts[1] is TMethodCallStmt);
    AssertTrue('its receiver is the deref',
      TMethodCallStmt(Prog.Block.Stmts[1]).ObjExpr is TDerefExpr);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestParse_CallResultDerefWrite_IsPointerWrite;
var
  Prog: TProgram;
begin
  Prog := ParseSrc(SrcDerefCalls);
  try
    AssertTrue('GetP()^ := 7 is a pointer write',
      Prog.Block.Stmts[2] is TPointerWriteStmt);
    AssertTrue('through the call result',
      TPointerWriteStmt(Prog.Block.Stmts[2]).PtrExpr is TFuncCallExpr);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestParse_CallResultDerefFieldWrite_IsFieldAssignment;
var
  Prog: TProgram;
begin
  Prog := ParseSrc(SrcDerefCalls);
  try
    AssertTrue('GetP()^.X := 8 is a field assignment',
      Prog.Block.Stmts[3] is TFieldAssignment);
    AssertTrue('on the dereferenced call result',
      TFieldAssignment(Prog.Block.Stmts[3]).ObjExpr is TDerefExpr);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestNative_DerefInterfaceReceiver_PairAtPointer;
const
  Src = '''
    program P;
    type
      IG = interface
        function Greet: Int64;
      end;
      PIG = ^IG;
    var
      G: IG;
      PG: PIG;
    begin
      PG := @G;
      PG^.Greet();
    end.
    ''';
begin
  AssertEquals('obj and itab load through the pointer', '',
    AsmMissing(Src,
      #9'movq PG(%rip), %rax' + #10 + #9'movq %rax, %r10' + #10 +
        #9'movq 8(%r10), %rax' + #10 + #9'movq (%r10), %r10',
      #9'ldr x0, [x9, _g.PG@PAGEOFF]' + #10 + #9'ldp x0, x1, [x0]'));
  AssertTrue('no nameless receiver slot',
    Pos(#9'movq _obj(%rip)', GenAsm(Src, TargetX86_64)) < 0);
end;

const
  SrcMoveOk = '''
    program P;
    var
      A, B: array[0..3] of Int;
    begin
      Move(A, B, SizeOf(A));
    end.
    ''';

procedure TPointerTests.TestSemantic_Move_Variables_Accepted;
begin
  AssertEquals('Move between two static arrays', '', SemanticError(SrcMoveOk));
end;

procedure TPointerTests.TestSemantic_Move_DerefOperands_Accepted;
begin
  AssertEquals('Move through typed pointers and elements', '', SemanticError('''
    program P;
    type
      PByte = ^Byte;
    var
      Src, Dst: PByte;
      A: array[0..7] of Byte;
      N: Int64;
    begin
      N := 4;
      Move(Src^, Dst^, N);
      Move(A[0], A[2], 6);
    end.
    '''));
end;

procedure TPointerTests.TestSemantic_Move_UnmanagedRecord_Accepted;
begin
  AssertEquals('record of plain fields', '', SemanticError('''
    program P;
    type
      TPoint = record
        X, Y: Int;
        Z: Float64;
      end;
    var
      A, B: TPoint;
    begin
      Move(A, B, SizeOf(TPoint));
    end.
    '''));
end;

procedure TPointerTests.TestSemantic_Move_WrongArity_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    var A, B: Int;
    begin
      Move(A, B);
    end.
    ''');
  AssertTrue('two arguments: ' + Msg, Pos(
    '''Move'' requires exactly 3 arguments: Move(Source, Dest, Count)', Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_Move_NonVariable_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    var B: Int;
    begin
      Move(1, B, 4);
    end.
    ''');
  AssertTrue('names the argument: ' + Msg,
    Pos('First argument of ''Move'' must be a variable', Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_Move_NonIntegerCount_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    var A, B: Int;
    begin
      Move(A, B, 1.5);
    end.
    ''');
  AssertTrue('names the count: ' + Msg,
    Pos('Count argument of ''Move'' must be an integer', Msg) >= 0);
end;

procedure MoveRejectsManaged(ATest: TPointerTests; const ADecls, AArgs, AType: string);
var
  Msg: string;
begin
  Msg := SemanticError(
    'program P;' + #10 + ADecls + #10 +
    'begin' + #10 + '  Move(' + AArgs + ');' + #10 + 'end.');
  ATest.AssertTrue(AType + ': names the type and the rule: ' + Msg,
    (Pos('''Move'' cannot copy ''' + AType + '''', Msg) >= 0) and
    (Pos('reference-counted', Msg) >= 0) and
    (Pos('assignment', Msg) >= 0));
end;

procedure TPointerTests.TestSemantic_Move_String_Rejected;
begin
  MoveRejectsManaged(Self, 'var S, T: string;', 'S, T, 8', 'string');
end;

procedure TPointerTests.TestSemantic_Move_ClassRef_Rejected;
begin
  MoveRejectsManaged(Self, 'var A, B: TObject;', 'A, B, 8', 'TObject');
end;

procedure TPointerTests.TestSemantic_Move_DynArray_Rejected;
begin
  MoveRejectsManaged(Self,
    'type TInts = array of Int32;' + #10 + 'var A, B: TInts;',
    'A, B, 8', 'array of Int32');
end;

procedure TPointerTests.TestSemantic_Move_RecordWithString_Rejected;
begin
  { the managed field is nested, and only on the DESTINATION side }
  MoveRejectsManaged(Self,
    'type' + #10 +
    '  TInner = record Name: string; end;' + #10 +
    '  TOuter = record Id: Int; Inner: TInner; end;' + #10 +
    'var A: array[0..31] of Byte; B: TOuter;',
    'A, B, SizeOf(TOuter)', 'TOuter');
end;

procedure TPointerTests.TestSemantic_Move_StaticArrayOfInterface_Rejected;
begin
  MoveRejectsManaged(Self,
    'type' + #10 +
    '  IFoo = interface end;' + #10 +
    '  TFoos = array[0..1] of IFoo;' + #10 +
    'var A, B: TFoos;',
    'A, B, SizeOf(TFoos)', 'array[0..1] of IFoo');
end;

{ The check runs per instantiation: TBox<Integer> is fine, TBox<string>
  is refused at the Move inside the generic body. }
procedure TPointerTests.TestSemantic_Move_GenericManagedInstance_Rejected;
const
  Generic = '''
    program P;
    type
      TBox<T> = class
        A, B: T;
        procedure CopyAB;
      end;
    procedure TBox<T>.CopyAB;
    begin
      Move(A, B, SizeOf(T));
    end;

    ''';
var
  Msg: string;
begin
  AssertEquals('Int32 instance is fine', '', SemanticError(Generic + '''
    var I: TBox<Int32>;
    begin
      I := TBox<Int32>.Create();
    end.
    '''));
  Msg := SemanticError(Generic + '''
    var S: TBox<string>;
    begin
      S := TBox<string>.Create();
    end.
    ''');
  AssertTrue('string instance refused: ' + Msg,
    Pos('''Move'' cannot copy ''string''', Msg) >= 0);
end;

procedure TPointerTests.TestNative_Move_CallsBlaiseMoveSourceFirst;
begin
  { Move(Source, Dest, Count) keeps the Pascal argument order in the RTL
    call, so _BlaiseMove receives Source first. }
  AssertEquals('lowers to _BlaiseMove', '',
    AsmMissing(SrcMoveOk, 'callq _BlaiseMove', 'bl __BlaiseMove'));
end;

const
  SrcFillOk = '''
    program P;
    var
      A: array[0..7] of Byte;
    begin
      FillByte(A, SizeOf(A), 255);
    end.
    ''';

procedure TPointerTests.TestSemantic_FillByte_Accepted;
begin
  AssertEquals('static array', '', SemanticError(SrcFillOk));
  AssertEquals('deref, element and variable value', '', SemanticError('''
    program P;
    type
      PByte = ^Byte;
      TRec = record
        X, Y: Int;
      end;
    var
      Q: PByte;
      A: array[0..7] of Int;
      R: TRec;
      V: Byte;
      N: Int64;
    begin
      V := 7;
      N := 4;
      FillByte(Q^, N, V);
      FillByte(A[2], 8, 0);
      FillByte(R, SizeOf(TRec), 0);
    end.
    '''));
end;

procedure TPointerTests.TestSemantic_FillByte_WrongArity_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    var A: Int;
    begin
      FillByte(A, 4);
    end.
    ''');
  AssertTrue('two arguments: ' + Msg, Pos(
    '''FillByte'' requires exactly 3 arguments: FillByte(Dest, Count, Value)',
    Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_FillByte_NonVariable_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    begin
      FillByte(1, 4, 0);
    end.
    ''');
  AssertTrue('names the argument: ' + Msg,
    Pos('First argument of ''FillByte'' must be a variable', Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_FillByte_NonIntegerCount_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    var A: Int;
    begin
      FillByte(A, 1.5, 0);
    end.
    ''');
  AssertTrue('names the count: ' + Msg,
    Pos('Count argument of ''FillByte'' must be an integer', Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_FillByte_NonIntegerValue_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    var A: Int;
    begin
      FillByte(A, 4, ' ');
    end.
    ''');
  AssertTrue('names the value and Ord: ' + Msg,
    (Pos('Value argument of ''FillByte'' must be an integer', Msg) >= 0) and
    (Pos('Ord(', Msg) >= 0));
end;

procedure TPointerTests.TestSemantic_FillByte_ValueOutOfRange_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    var A: Int;
    begin
      FillByte(A, 4, 256);
    end.
    ''');
  AssertTrue('names the range: ' + Msg,
    Pos('Value argument of ''FillByte'' must be in 0..255, got 256', Msg) >= 0);
end;

procedure TPointerTests.TestSemantic_FillByte_Managed_Rejected;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    type
      TRec = record
        Id: Int;
        Name: string;
      end;
    var R: TRec;
    begin
      FillByte(R, SizeOf(TRec), 0);
    end.
    ''');
  AssertTrue('names the type and the rule: ' + Msg,
    (Pos('''FillByte'' cannot fill ''TRec''', Msg) >= 0) and
    (Pos('reference-counted', Msg) >= 0));
end;

procedure TPointerTests.TestSemantic_FillChar_NamesFillByte;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    var A: array[0..7] of Byte;
    begin
      FillChar(A, SizeOf(A), 0);
    end.
    ''');
  AssertTrue('points to FillByte: ' + Msg,
    (Pos('''FillChar'' is not available in Blaise', Msg) >= 0) and
    (Pos('no Char type', Msg) >= 0) and
    (Pos('FillByte(Dest, Count, Value)', Msg) >= 0));
end;

procedure TPointerTests.TestNative_FillByte_CallsBlaiseFillByte;
begin
  AssertEquals('lowers to _BlaiseFillByte', '',
    AsmMissing(SrcFillOk, 'callq _BlaiseFillByte', 'bl __BlaiseFillByte'));
end;

procedure TPointerTests.TestCodegen_PointerWriteOfStaticArray_CopiesAndRetains;
const
  SrcPlain = '''
      program P;
      type
        TRow = array[0..2] of Int;
        PRow = ^TRow;
      procedure Put(P: PRow; const R: TRow);
      begin
        P^ := R
      end;
      begin
      end.
      ''';
  SrcManaged = '''
      program P;
      type
        TSRow = array[0..1] of string;
        PSRow = ^TSRow;
      procedure Put(P: PSRow; const R: TSRow);
      begin
        P^ := R
      end;
      begin
      end.
      ''';
begin
  AssertEquals('the row is copied', '',
    AsmMissing(SrcPlain, 'callq memcpy', 'bl _memcpy'));
  AssertEquals('the managed row retains its elements', '',
    AsmMissing(SrcManaged, 'callq _StringAddRef', 'bl __StringAddRef'));
end;

procedure TPointerTests.TestCodegen_Int32Var_LoadedSignExtended;
const
  SrcGlobal = '''
    program P;
    var G: Int32; W: Int64;
    begin
      G := 2;
      W := G;
      WriteLn(W)
    end.
    ''';
  SrcLocal = '''
    program P;
    procedure L();
    var X: Int32; Y: Int64;
    begin
      X := 3;
      Y := X;
      WriteLn(Y)
    end;
    begin
      L()
    end.
    ''';
begin
  AssertEquals('global', '', AsmMissing(SrcGlobal,
    #9'movslq G(%rip), %rax',
    #9'add x0, x0, _g.G@PAGEOFF' + #10 + #9'ldrsw x0, [x0]'));
  AssertEquals('local', '', AsmMissing(SrcLocal,
    #9'movslq', #9'sub x0, x29, #8' + #10 + #9'ldrsw x0, [x0]'));
end;

procedure TPointerTests.TestParse_WriteThroughChainedDeref;
const
  Src =
    '''
    program X;
    type
      PInner = ^TInner;
      TInner = record V: Int32; end;
      POuter = ^TOuter;
      TOuter = record Inner: PInner; end;
    var
      O: TOuter;
      P: POuter;
    begin
      P^.Inner^.V := 1;
      O.Inner^.V := 2;
    end.
    ''';
var
  Prog: TProgram;
  I: Int;
begin
  Prog := AnalyseSrc(Src);
  try
    AssertEquals('two statements', 2, Prog.Block.Stmts.Count);
    for I := 0 to 1 do
      AssertTrue('statement ' + IntToStr(I) + ' is a write',
        (TObject(Prog.Block.Stmts.Items[I]) is TFieldAssignment) or
        (TObject(Prog.Block.Stmts.Items[I]) is TPointerWriteStmt));
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestParse_WriteThroughDerefFieldElement;
const
  Src =
    '''
    program X;
    type
      TItem = record Value: Int32; end;
      PTable = ^TTable;
      TTable = record
        Items: array[0..2] of TItem;
        Grid: array[0..1] of array[0..1] of Int32;
      end;
    var
      P: PTable;
    begin
      P^.Items[1].Value := 1;
      P^.Grid[1][0] := 2;
    end.
    ''';
var
  Prog: TProgram;
begin
  Prog := AnalyseSrc(Src);
  try
    AssertEquals('two statements', 2, Prog.Block.Stmts.Count);
  finally
    Prog.Free();
  end;
end;

procedure TPointerTests.TestAsm_RecordCastOfDerefAndElement;
const
  Src =
    '''
    program RecCast;
    type
      TRec = record S: string; N: Int32; end;
      PRec = ^TRec;
    var
      A: array[0..1] of TRec;
      P: PRec;
      V: TRec;
    function Get(): PRec;
    begin
      Result := P;
    end;
    begin
      New(P);
      V := TRec(P^);
      V := TRec(Get()^);
      V := TRec(A[1]);
      WriteLn(V.N, TRec(P^).N);
    end.
    ''';
begin
  AssertTrue('x86-64', GenAsm(Src, TargetX86_64) <> '');
  AssertTrue('arm64', GenAsm(Src, TargetArm64) <> '');
end;

initialization
  RegisterTest(TPointerTests);

end.
