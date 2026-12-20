{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.forin;

{ Tests for for..in loop: class-based enumerators, static array, dynamic array, string, and set iteration. }

interface

uses
  Classes, SysUtils, blaise.testing,
  uLexer, uParser, uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TForInTests = class(TTestCase)
  private
    function ParseSrc(const ASrc: string): TProgram;
    function AnalyseSrc(const ASrc: string): TProgram;
    procedure AnalyseExpectError(const ASrc: string);
    { Analyse ASrc and return the concatenated semantic warnings (one per line).
      Used to assert the BUG-001 for-in write diagnostics fire (or don't). }
    function AnalyseWarnings(const ASrc: string): string;
  published
    { a field or element reached THROUGH a call (F(3).A, GetK().D) is evaluated
      once for the whole loop, a borrowed dyn array held with a reference of its
      own -- both ISAs re-derived it, and so re-ran the call, every pass }
    procedure TestNative_ForIn_CollectionThroughCall_CalledOnce;
    { for-in over a field array and over a dyn-array CALL (evaluated once,
      released after the loop -- x86-64 called it twice a pass and never
      released it; arm64 took only a plain identifier) }
    procedure TestNative_ForIn_FieldAndCallCollections;
    { for-in over an empty string: its nil data pointer reads as length 0
      (x86-64 read -8(nil)); over a jumbo set: _SetIn per member (arm64
      NotYet) }
    procedure TestNative_ForIn_EmptyStringAndJumboSet;
    { ------------------------------------------------------------------ }
    { Parser                                                               }
    { ------------------------------------------------------------------ }
    procedure TestParse_ForIn_IsTForInStmt;
    procedure TestParse_ForIn_VarName;
    procedure TestParse_ForIn_CollExprIsIdent;

    { ------------------------------------------------------------------ }
    { Semantic                                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_ForIn_Valid_OK;
    procedure TestSemantic_ForIn_NoGetEnumerator_RaisesError;
    procedure TestSemantic_ForIn_MoveNextNotBoolean_RaisesError;
    procedure TestSemantic_ForIn_NoCurrent_RaisesError;
    procedure TestSemantic_ForIn_VarTypeMismatch_RaisesError;
    procedure TestSemantic_ForIn_CollNotClass_RaisesError;

    { ------------------------------------------------------------------ }
    { BUG-001 — writing a for-in loop variable is diagnosed              }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_ForIn_AssignLoopVar_Warns;
    procedure TestSemantic_ForIn_RecordFieldWrite_Warns;
    procedure TestSemantic_ForIn_ClassFieldWrite_NoWarn;
    procedure TestSemantic_ForIn_ReadOnly_NoWarn;
    procedure TestSemantic_IndexedFor_ElementWrite_NoWarn;
    procedure TestSemantic_ForIn_VarParamArg_Warns;
    procedure TestSemantic_ForIn_IncLoopVar_Warns;
    procedure TestSemantic_ForIn_ValueParamArg_NoWarn;
    procedure TestSemantic_ForIn_NestedRecordFieldWrite_Warns;
    procedure TestSemantic_ForIn_ClassNestedRecordWrite_NoWarn;
    { BUG-029: a PART of the copy written by ref, or an element of a
      static-array or string loop variable written, is discarded too }
    procedure TestSemantic_ForIn_PartOfCopyByRef_Warns;
    procedure TestSemantic_ForIn_ElementOfCopyWrite_Warns;
    { a write through a dynamic-array or class link reaches the collection:
      r.D[0].X := 5 with D a dynamic array used to warn falsely }
    procedure TestSemantic_ForIn_SharedStorageWrite_NoWarn;

    { ------------------------------------------------------------------ }
    { Codegen — class enumerator                                           }
    { ------------------------------------------------------------------ }
    { A record-typed Current must sret straight into the loop variable
      (regression for the record-property-read heap corruption). }

    { ------------------------------------------------------------------ }
    { Semantic — static array                                              }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_ArrayForIn_Valid_OK;
    procedure TestSemantic_ArrayForIn_VarTypeMismatch_RaisesError;
    procedure TestSemantic_ArrayForIn_NonZeroBased_OK;

    { ------------------------------------------------------------------ }
    { Codegen — static array                                               }
    { ------------------------------------------------------------------ }
    { Issue #169: a record loop variable is copied by value (managed field ARC),
      not truncated to a scalar load. }

    { ------------------------------------------------------------------ }
    { Semantic — set                                                       }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_SetForIn_Valid_OK;
    procedure TestSemantic_SetForIn_VarTypeMismatch_RaisesError;
    procedure TestSemantic_SetForIn_NonSetCollNotAllowed;
    { for-in over a bracketed list was "must name the parameter", as if it
      were an open-array parameter: the message names the list and the
      variable or constant to loop over instead }
    procedure TestSemantic_ForIn_BracketList_NamesTheRule;

    { ------------------------------------------------------------------ }
    { Codegen — set                                                        }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Semantic — dynamic array                                             }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_DynArrayForIn_Valid_OK;
    procedure TestSemantic_DynArrayForIn_VarTypeMismatch_RaisesError;

    { ------------------------------------------------------------------ }
    { Open-array parameter (GH #233)                                       }
    { ------------------------------------------------------------------ }
    { for-in over an open-array parameter was rejected outright ("for-in
      collection must be a class instance, ...").  FPC and Delphi accept it. }
    procedure TestSemantic_OpenArrayForIn_Valid_OK;
    procedure TestSemantic_OpenArrayForIn_VarTypeMismatch_RaisesError;
    { The bound is the parameter's companion high slot (inclusive), not a
      dyn-array header read: an open array may be a static array or a
      stack literal, neither of which has a length header. }
    procedure TestCodegen_OpenArrayForIn_BoundIsHighSlot;

    { ------------------------------------------------------------------ }
    { Codegen — dynamic array                                              }
    { ------------------------------------------------------------------ }

    { ------------------------------------------------------------------ }
    { Semantic — string                                                    }
    { ------------------------------------------------------------------ }
    procedure TestSemantic_StringForIn_ByteVar_OK;
    procedure TestSemantic_StringForIn_IntVar_IsCodePointIter;
    procedure TestSemantic_StringForIn_NonOrdinalVar_RaisesError;
    procedure TestSemantic_StringForIn_WordVar_RaisesError;
    procedure TestSemantic_StringForIn_SmallIntVar_RaisesError;

    { ------------------------------------------------------------------ }
    { Record and interface enumerators                                     }
    { ------------------------------------------------------------------ }
    { a record collection with a record enumerator, and a class whose
      GetEnumerator returns an interface, are lowered to a while loop over
      a synthetic enumerator (TForInStmt.Lowered); a record without
      GetEnumerator is reported; a write to the loop variable in a lowered
      loop is still diagnosed }
    procedure TestSemantic_RecordEnumerator_Lowered;
    procedure TestSemantic_InterfaceEnumerator_Lowered;
    procedure TestSemantic_RecordWithoutGetEnumerator_RaisesError;
    procedure TestSemantic_LoweredLoopVarWrite_Warns;
    procedure TestCodegen_StaticArrayElem_CopyRetains;
  end;

implementation

{ ------------------------------------------------------------------ }
{ Helpers                                                             }
{ ------------------------------------------------------------------ }

function TForInTests.ParseSrc(const ASrc: string): TProgram;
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

function TForInTests.AnalyseSrc(const ASrc: string): TProgram;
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

function TForInTests.AnalyseWarnings(const ASrc: string): string;
var
  Prog: TProgram;
  A:    TSemanticAnalyser;
begin
  Prog := ParseSrc(ASrc);
  A := TSemanticAnalyser.Create();
  try
    A.Analyse(Prog);
    Result := A.GetWarnings().Text;
  finally
    A.Free();
    Prog.Free();
  end;
end;

procedure TForInTests.AnalyseExpectError(const ASrc: string);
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

{ ------------------------------------------------------------------ }
{ Shared source — minimal enumerator+collection pair                  }
{ ------------------------------------------------------------------ }

const
  SrcEnumTypes =
    '''
        type
          TMyEnum = class
            FCurrent: Int;
            function MoveNext: Boolean;
            function GetCurrent: Int;
            property Current: Int read GetCurrent;
          end;
          TMyCol = class
            function GetEnumerator: TMyEnum;
          end;
        function TMyEnum.MoveNext: Boolean;
        begin
          Result := False;
        end;
        function TMyEnum.GetCurrent: Int;
        begin
          Result := FCurrent;
        end;
        function TMyCol.GetEnumerator: TMyEnum;
        begin
          Result := nil;
        end;
        ''';

  SrcForIn =
    'program P;' + #10 +
    SrcEnumTypes + #10 +
    '''
        var
          Col: TMyCol;
          X:   Int;
        begin
          for X in Col do
            X := X + 1
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Parser tests                                                         }
{ ------------------------------------------------------------------ }

procedure TForInTests.TestParse_ForIn_IsTForInStmt;
var Prog: TProgram;
begin
  Prog := ParseSrc(SrcForIn);
  try
    AssertTrue('stmt is TForInStmt',
      Prog.Block.Stmts[0] is TForInStmt);
  finally
    Prog.Free();
  end;
end;

procedure TForInTests.TestParse_ForIn_VarName;
var Prog: TProgram; FS: TForInStmt;
begin
  Prog := ParseSrc(SrcForIn);
  try
    FS := TForInStmt(Prog.Block.Stmts[0]);
    AssertEquals('loop var is X', 'X', FS.VarName);
  finally
    Prog.Free();
  end;
end;

procedure TForInTests.TestParse_ForIn_CollExprIsIdent;
var Prog: TProgram; FS: TForInStmt;
begin
  Prog := ParseSrc(SrcForIn);
  try
    FS := TForInStmt(Prog.Block.Stmts[0]);
    AssertTrue('collection is TIdentExpr', FS.CollExpr is TIdentExpr);
    AssertEquals('collection name is Col', 'Col',
      TIdentExpr(FS.CollExpr).Name);
  finally
    Prog.Free();
  end;
end;

{ ------------------------------------------------------------------ }
{ Semantic tests                                                       }
{ ------------------------------------------------------------------ }

procedure TForInTests.TestSemantic_ForIn_Valid_OK;
begin
  AnalyseSrc(SrcForIn).Free();
end;

procedure TForInTests.TestSemantic_ForIn_NoGetEnumerator_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TBadCol = class
            FCount: Int;
          end;
        var
          Col: TBadCol;
          X:   Int;
        begin
          for X in Col do
            X := X + 1
        end.
        ''');
end;

procedure TForInTests.TestSemantic_ForIn_MoveNextNotBoolean_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TBadEnum = class
            function MoveNext: Int;
            function GetCurrent: Int;
            property Current: Int read GetCurrent;
          end;
          TBadCol = class
            function GetEnumerator: TBadEnum;
          end;
        var
          Col: TBadCol;
          X:   Int;
        begin
          for X in Col do
            X := X + 1
        end.
        ''');
end;

procedure TForInTests.TestSemantic_ForIn_NoCurrent_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type
          TBadEnum = class
            function MoveNext: Boolean;
          end;
          TBadCol = class
            function GetEnumerator: TBadEnum;
          end;
        var
          Col: TBadCol;
          X:   Int;
        begin
          for X in Col do
            X := X + 1
        end.
        ''');
end;

procedure TForInTests.TestSemantic_ForIn_VarTypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    'program P;' + #10 +
    SrcEnumTypes + #10 +
    '''
        var
          Col: TMyCol;
          X:   string;
        begin
          for X in Col do
            X := X
        end.
        ''');
end;

procedure TForInTests.TestSemantic_ForIn_CollNotClass_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var
          X: Int;
        begin
          for X in X do
            X := X + 1
        end.
        ''');
end;

{ ------------------------------------------------------------------ }
{ BUG-001 — writing a for-in loop variable is diagnosed              }
{ ------------------------------------------------------------------ }

procedure TForInTests.TestSemantic_ForIn_AssignLoopVar_Warns;
var W: string;
begin
  W := AnalyseWarnings(
    '''
        program P;
        var
          A: array[0..2] of Int;
          R: Int;
        begin
          A[0] := 1;
          for R in A do
            R := 99
        end.
        ''');
  AssertTrue('assigning a for-in loop variable must warn',
    Pos('for-in loop variable', W) > 0);
end;

procedure TForInTests.TestSemantic_ForIn_RecordFieldWrite_Warns;
var W: string;
begin
  W := AnalyseWarnings(
    '''
        program P;
        type
          TRec = record N: Int; end;
        var
          A: array[0..2] of TRec;
          R: TRec;
        begin
          for R in A do
            R.N := 7
        end.
        ''');
  AssertTrue('writing a field of a record for-in loop variable must warn',
    Pos('is discarded', W) > 0);
end;

procedure TForInTests.TestSemantic_ForIn_ClassFieldWrite_NoWarn;
var W: string;
begin
  { A for-in over class references binds the loop variable to the live object,
    so 'T.Field := x' legitimately mutates it — must NOT warn. }
  W := AnalyseWarnings(
    '''
        program P;
        type
          TThing = class
            Value: Int;
          end;
        var
          A: array[0..1] of TThing;
          T: TThing;
        begin
          A[0] := TThing.Create();
          A[1] := TThing.Create();
          for T in A do
            T.Value := 42
        end.
        ''');
  AssertEquals('class for-in field write must not warn', '', Trim(W));
end;

procedure TForInTests.TestSemantic_ForIn_ReadOnly_NoWarn;
var W: string;
begin
  W := AnalyseWarnings(
    '''
        program P;
        var
          A: array[0..2] of Int;
          R: Int;
          S: Int;
        begin
          S := 0;
          for R in A do
            S := S + R
        end.
        ''');
  AssertEquals('read-only for-in use must not warn', '', Trim(W));
end;

procedure TForInTests.TestSemantic_IndexedFor_ElementWrite_NoWarn;
var W: string;
begin
  { An indexed for loop writing A[I] is the correct way to mutate — no warning. }
  W := AnalyseWarnings(
    '''
        program P;
        type
          TRec = record N: Int; end;
        var
          A: array[0..1] of TRec;
          I: Int;
        begin
          for I := 0 to 1 do
            A[I].N := I
        end.
        ''');
  AssertEquals('indexed-for element write must not warn', '', Trim(W));
end;

procedure TForInTests.TestSemantic_ForIn_VarParamArg_Warns;
var W: string;
begin
  { BUG-001, by-ref arm: the callee mutates the per-iteration copy through
    the var reference — the change never reaches the collection element. }
  W := AnalyseWarnings(
    '''
        program P;
        var
          A: array[0..2] of Int;
          R: Int;

        procedure Bump(var X: Int);
        begin
          X := X + 1
        end;

        begin
          for R in A do
            Bump(R)
        end.
        ''');
  AssertTrue('passing a for-in loop variable to a var parameter must warn',
    Pos('for-in loop variable', W) > 0);
end;

procedure TForInTests.TestSemantic_ForIn_IncLoopVar_Warns;
var W: string;
begin
  W := AnalyseWarnings(
    '''
        program P;
        var
          A: array[0..2] of Int;
          R: Int;
        begin
          for R in A do
            Inc(R)
        end.
        ''');
  AssertTrue('Inc on a for-in loop variable must warn',
    Pos('for-in loop variable', W) > 0);
end;

procedure TForInTests.TestSemantic_ForIn_ValueParamArg_NoWarn;
var W: string;
begin
  { Passing the loop variable by VALUE is a read — must NOT warn. }
  W := AnalyseWarnings(
    '''
        program P;
        var
          A: array[0..2] of Int;
          R: Int;

        procedure Show(X: Int);
        begin
          WriteLn(X)
        end;

        begin
          for R in A do
            Show(R)
        end.
        ''');
  AssertEquals('value-param use of a for-in loop variable must not warn',
    '', Trim(W));
end;

procedure TForInTests.TestSemantic_ForIn_NestedRecordFieldWrite_Warns;
var W: string;
begin
  { Deep path: every link from the loop variable to the receiver is a value
    record, so the write lands in the per-iteration copy — must warn. }
  W := AnalyseWarnings(
    '''
        program P;
        type
          TInner = record N: Int; end;
          TOuter = record Inner: TInner; end;
        var
          A: array[0..1] of TOuter;
          R: TOuter;
        begin
          for R in A do
            R.Inner.N := 7
        end.
        ''');
  AssertTrue('nested record field write through a for-in loop variable must warn',
    Pos('is discarded', W) > 0);
end;

procedure TForInTests.TestSemantic_ForIn_ClassNestedRecordWrite_NoWarn;
var W: string;
begin
  { The loop variable is a class reference: the embedded record lives in the
    live heap object, so the write DOES mutate it — must NOT warn. }
  W := AnalyseWarnings(
    '''
        program P;
        type
          TInner = record N: Int; end;
          TThing = class
            Inner: TInner;
          end;
        var
          A: array[0..0] of TThing;
          T: TThing;
        begin
          A[0] := TThing.Create();
          for T in A do
            T.Inner.N := 7
        end.
        ''');
  AssertEquals('record field write through a class for-in loop variable must not warn',
    '', Trim(W));
end;

const
  ForInPartsDecls = '''
    program P;
    type
      TIn = record X: Int; end;
      TC = class F: Int; end;
      TSA = array[0..1] of Int;
      TR = record F: Int; S: string; Arr: array[0..1] of TIn;
        D: array of TIn; C: TC; end;
    procedure Mut(var V: Int); begin V := 1 end;
    var A: array of TR; r: TR; S: array of string; t: string;
      SA: array of TSA; sa1: TSA;
    begin
    ''';

procedure TForInTests.TestSemantic_ForIn_PartOfCopyByRef_Warns;

  procedure Check(const AStmt, AWhat: string);
  var W: string;
  begin
    W := AnalyseWarnings(ForInPartsDecls + AStmt + LineEnding + 'end.');
    AssertTrue(AWhat + ': ' + W,
      Pos('by-ref mutation of part of for-in loop variable', W) >= 0);
  end;

begin
  Check('for r in A do Mut(r.F);', 'record field');
  Check('for r in A do Mut(r.Arr[0].X);', 'field of a static-array element');
  Check('for sa1 in SA do Mut(sa1[1]);', 'static-array element');
  Check('for sa1 in SA do Inc(sa1[0]);', 'built-in on an element');
end;

procedure TForInTests.TestSemantic_ForIn_ElementOfCopyWrite_Warns;

  procedure Check(const AStmt, AWhat: string);
  var W: string;
  begin
    W := AnalyseWarnings(ForInPartsDecls + AStmt + LineEnding + 'end.');
    AssertTrue(AWhat + ': ' + W,
      Pos('write to an element of for-in loop variable', W) >= 0);
  end;

begin
  Check('for t in S do t[0] := 120;', 'string byte');
  Check('for sa1 in SA do sa1[0] := 2;', 'static-array element');
  { already diagnosed, as a write to field S, before BUG-029 }
  AssertTrue('byte of a string field',
    Pos('is discarded', AnalyseWarnings(ForInPartsDecls +
      'for r in A do r.S[0] := 120;' + LineEnding + 'end.')) >= 0);
end;

procedure TForInTests.TestSemantic_ForIn_SharedStorageWrite_NoWarn;

  procedure Check(const AStmt, AWhat: string);
  var W: string;
  begin
    W := AnalyseWarnings(ForInPartsDecls + AStmt + LineEnding + 'end.');
    AssertTrue(AWhat + ' must not warn: ' + W,
      Pos('for-in loop variable', W) < 0);
  end;

begin
  Check('for r in A do r.D[0].X := 5;', 'dynamic-array field element');
  Check('for r in A do Mut(r.D[0].X);', 'dynamic-array element by ref');
  Check('for r in A do r.C.F := 5;', 'class field');
  Check('for r in A do Mut(r.C.F);', 'class field by ref');
end;

{ ------------------------------------------------------------------ }
{ Shared sources — static array                                        }
{ ------------------------------------------------------------------ }

const
  SrcArrayForIn =
    '''
        program P;
        var
          Arr: array[0..4] of Int;
          X:   Int;
        begin
          for X in Arr do
            X := X + 1
        end.
        ''';

  SrcArrayForInNonZero =
    '''
        program P;
        var
          Arr: array[3..7] of Int;
          X:   Int;
        begin
          for X in Arr do
            X := X + 1
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Semantic tests — static array                                        }
{ ------------------------------------------------------------------ }

procedure TForInTests.TestSemantic_ArrayForIn_Valid_OK;
begin
  AnalyseSrc(SrcArrayForIn).Free();
end;

procedure TForInTests.TestSemantic_ArrayForIn_VarTypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var
          Arr: array[0..4] of Int;
          X:   string;
        begin
          for X in Arr do
            X := X
        end.
        ''');
end;

procedure TForInTests.TestSemantic_ArrayForIn_NonZeroBased_OK;
begin
  AnalyseSrc(SrcArrayForInNonZero).Free();
end;

{ ------------------------------------------------------------------ }
{ Shared sources — dynamic array                                       }
{ ------------------------------------------------------------------ }

const
  SrcDynArrayForIn =
    '''
        program P;
        var
          DA: array of Int;
          X:  Int;
        begin
          for X in DA do
            X := X + 1
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Semantic tests — dynamic array                                       }
{ ------------------------------------------------------------------ }

procedure TForInTests.TestSemantic_DynArrayForIn_Valid_OK;
begin
  AnalyseSrc(SrcDynArrayForIn).Free();
end;

procedure TForInTests.TestSemantic_DynArrayForIn_VarTypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var
          DA: array of Int;
          X:  string;
        begin
          for X in DA do
            X := X
        end.
        ''');
end;

{ ------------------------------------------------------------------ }
{ Open-array parameter (GH #233)                                       }
{ ------------------------------------------------------------------ }

const
  SrcOpenArrayForIn =
    '''
        program P;
        procedure Show(const A: array of Int);
        var
          X: Int;
        begin
          for X in A do
            WriteLn(X)
        end;
        begin
          Show([1, 2, 3])
        end.
        ''';

procedure TForInTests.TestSemantic_OpenArrayForIn_Valid_OK;
begin
  AnalyseSrc(SrcOpenArrayForIn).Free();
end;

procedure TForInTests.TestSemantic_OpenArrayForIn_VarTypeMismatch_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        procedure Show(const A: array of Int);
        var
          X: string;
        begin
          for X in A do
            WriteLn(X)
        end;
        begin
          Show([1])
        end.
        ''');
end;

procedure TForInTests.TestCodegen_OpenArrayForIn_BoundIsHighSlot;
begin
  AssertEquals('open-array for-in compares the index against High', '',
    AsmMissing(SrcOpenArrayForIn,
      #9'cmpq %rcx, %rax' + #10 + #9'jle ',
      #9'cmp x0, x1' + #10 + #9'b.gt '));
  AssertTrue('x86-64: no dyn-array length read',
    Pos('_DynArrayLength', GenAsm(SrcOpenArrayForIn, TargetX86_64)) < 0);
  AssertTrue('arm64: no dyn-array length read',
    Pos('_DynArrayLength', GenAsm(SrcOpenArrayForIn, TargetArm64)) < 0);
end;

{ ------------------------------------------------------------------ }
{ Shared sources — string                                              }
{ ------------------------------------------------------------------ }

const
  SrcStringForIn =
    '''
        program P;
        var
          S: string;
          B: Byte;
        begin
          for B in S do
            B := 0
        end.
        ''';

  SrcStringForInIntVar =
    '''
        program P;
        var
          S: string;
          I: Int32;
        begin
          for I in S do
            I := 0
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Semantic tests — string                                              }
{ ------------------------------------------------------------------ }

procedure TForInTests.TestSemantic_StringForIn_ByteVar_OK;
begin
  AnalyseSrc(SrcStringForIn).Free();
end;

procedure TForInTests.TestSemantic_StringForIn_IntVar_IsCodePointIter;
begin
  AnalyseSrc(SrcStringForInIntVar).Free();
end;

procedure TForInTests.TestSemantic_StringForIn_NonOrdinalVar_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var
          S: string;
          P: string;
        begin
          for P in S do
            P := P
        end.
        ''');
end;

procedure TForInTests.TestSemantic_StringForIn_WordVar_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var
          S: string;
          W: UInt16;
        begin
          for W in S do
            W := 0
        end.
        ''');
end;

procedure TForInTests.TestSemantic_StringForIn_SmallIntVar_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        var
          S: string;
          N: Int16;
        begin
          for N in S do
            N := 0
        end.
        ''');
end;

const
  SrcRecordEnumHead =
    '''
        program P;
        type
          TRangeEnum = record
            Cur, Last: Int32;
            function MoveNext(): Boolean;
            function GetCurrent(): Int32;
            property Current: Int32 read GetCurrent;
          end;
          TRange = record
            Lo, Hi: Int32;
            function GetEnumerator(): TRangeEnum;
          end;
        function TRangeEnum.MoveNext(): Boolean; begin Cur := Cur + 1; Result := Cur <= Last end;
        function TRangeEnum.GetCurrent(): Int32; begin Result := Cur end;
        function TRange.GetEnumerator(): TRangeEnum; begin Result.Cur := Lo - 1; Result.Last := Hi end;
        var R: TRange; X: Int32;
        begin
          for X in R do
    ''';
  SrcRecordEnumTail = LineEnding + 'end.';

procedure TForInTests.TestSemantic_RecordEnumerator_Lowered;
var
  Prog: TProgram;
  FI: TForInStmt;
begin
  Prog := AnalyseSrc(SrcRecordEnumHead + 'WriteLn(X)' + SrcRecordEnumTail);
  try
    FI := TForInStmt(Prog.Block.Stmts.Items[0]);
    AssertNotNil('record enumerator loop is lowered', FI.Lowered);
    AssertEquals('loop variable type', 'Int32', FI.ResolvedVarType.Name);
  finally
    Prog.Free();
  end;
end;

procedure TForInTests.TestSemantic_InterfaceEnumerator_Lowered;
var
  Prog: TProgram;
  FI: TForInStmt;
begin
  Prog := AnalyseSrc(
    '''
        program P;
        type
          IIntEnum = interface
            function MoveNext(): Boolean;
            function GetCurrent(): Int;
            property Current: Int read GetCurrent;
          end;
          TIntColl = class
            function GetEnumerator(): IIntEnum;
          end;
        function TIntColl.GetEnumerator(): IIntEnum; begin Result := nil end;
        var C: TIntColl; X: Int;
        begin
          for X in C do
            WriteLn(X)
        end.
        ''');
  try
    FI := TForInStmt(Prog.Block.Stmts.Items[0]);
    AssertNotNil('interface enumerator loop is lowered', FI.Lowered);
  finally
    Prog.Free();
  end;
end;

procedure TForInTests.TestSemantic_RecordWithoutGetEnumerator_RaisesError;
begin
  AnalyseExpectError(
    '''
        program P;
        type TR = record A: Int; end;
        var R: TR; X: Int;
        begin
          for X in R do
            WriteLn(X)
        end.
        ''');
end;

procedure TForInTests.TestSemantic_LoweredLoopVarWrite_Warns;
begin
  AssertTrue('write to the loop variable is diagnosed',
    Pos('loop variable', AnalyseWarnings(
      SrcRecordEnumHead + 'X := 0' + SrcRecordEnumTail)) >= 0);
end;

{ ------------------------------------------------------------------ }
{ Shared sources — set iteration                                       }
{ ------------------------------------------------------------------ }

const
  SrcSetForIn =
    '''
        program P;
        type
          TColor = (Red, Green, Blue);
          TColorSet = set of TColor;
        var
          S: TColorSet;
          C: TColor;
        begin
          S := [Red, Blue];
          for C in S do
            WriteLn(Ord(C))
        end.
        ''';

{ ------------------------------------------------------------------ }
{ Semantic tests — set                                                 }
{ ------------------------------------------------------------------ }

procedure TForInTests.TestSemantic_SetForIn_Valid_OK;
begin
  AnalyseSrc(SrcSetForIn).Free();
end;

procedure TForInTests.TestSemantic_SetForIn_VarTypeMismatch_RaisesError;
begin
  { Loop variable must be ordinal — string is not ordinal }
  AnalyseExpectError(
    '''
        program P;
        type
          TColor = (Red, Green, Blue);
          TColorSet = set of TColor;
        var
          S: TColorSet;
          X: string;
        begin
          for X in S do
            X := X
        end.
        ''');
end;

procedure TForInTests.TestSemantic_ForIn_BracketList_NamesTheRule;
const
  Shapes: array[0..1] of string = (
    'program P; type TC = (Red, Green, Blue); var C: TC; begin for C in [Red, Blue] do ; end.',
    'program P; var S: string; begin for S in [''a'', ''b''] do ; end.');
var
  I: Int;
  Msg: string;
  Prog: TProgram;
begin
  for I := 0 to High(Shapes) do
  begin
    Msg := '';
    try
      Prog := AnalyseSrc(Shapes[I]);
      Prog.Free();
    except
      on E: ESemanticError do
        Msg := E.Message;
    end;
    AssertTrue('shape ' + IntToStr(I) + ' names the bracketed list, got: ' + Msg,
      Pos('for-in over a bracketed list', Msg) >= 0);
    AssertTrue('shape ' + IntToStr(I) + ' names the replacement, got: ' + Msg,
      Pos('typed constant', Msg) >= 0);
  end;
end;

procedure TForInTests.TestSemantic_SetForIn_NonSetCollNotAllowed;
begin
  { A plain Integer variable is not a valid for-in collection }
  AnalyseExpectError(
    '''
        program P;
        var
          N: Int;
          X: Int;
        begin
          for X in N do
            X := X
        end.
        ''');
end;

procedure TForInTests.TestNative_ForIn_FieldAndCallCollections;
const
  Src = '''
    program P;
    type
      TDA = array of Int;
      TObj = class D: TDA; end;
    function MkD: TDA; begin SetLength(Result, 1) end;
    var O: TObj; I: Int;
    begin
      for I in O.D do Write(I);
      for I in MkD() do Write(I);
    end.
    ''';
begin
  AssertEquals('the field array is iterated', '',
    AsmMissing(Src, #9'movq O(%rip), %rcx', #9'ldr x0, [x9, _g_O@PAGEOFF]'));
  AssertEquals('the call result is released after the loop', '',
    AsmMissing(Src, #9'callq _DynArrayRelease', #9'bl __DynArrayRelease'));
end;

procedure TForInTests.TestNative_ForIn_EmptyStringAndJumboSet;
const
  Src = '''
    program P;
    type TBig = set of 0..127;
    var S: String; C, I: Int32; B: TBig;
    begin
      for C in S do Write(C);
      for I in B do Write(I);
    end.
    ''';
begin
  AssertEquals('nil-safe length, member test per bit', '',
    AsmMissing(Src, #9'testq %rax, %rax' + #10 + #9'je .Lficond',
      #9'bl __SetIn'));
  AssertTrue('x86-64 tests jumbo members too',
    Pos(#9'callq _SetIn', GenAsm(Src, TargetX86_64)) >= 0);
end;

procedure TForInTests.TestNative_ForIn_CollectionThroughCall_CalledOnce;
const
  Src = '''
    program P;
    type
      TArr = array[0..3] of Int;
      TRec = record A: TArr; end;
      TObj = class D: array of Int; end;
    var K: TObj; I: Int;
    function F(N: Int): TRec; begin Result.A[1] := N; end;
    function GetK: TObj; begin Result := K; end;
    begin
      for I in F(3).A do Write(I);
      for I in GetK().D do Write(I);
    end.
    ''';
var
  A: string;
  P: Int;
begin
  A := GenAsm(Src, TargetX86_64);
  P := Pos(#9'callq F'#10, A);
  AssertTrue('x86-64 calls F', P >= 0);
  AssertTrue('x86-64 calls F once', PosEx(#9'callq F'#10, A, P + 1) < 0);
  A := GenAsm(Src, TargetArm64);
  P := Pos(#9'bl _F'#10, A);
  AssertTrue('arm64 calls F', P >= 0);
  AssertTrue('arm64 calls F once', PosEx(#9'bl _F'#10, A, P + 1) < 0);
  AssertEquals('a borrowed array is held for the loop', '',
    AsmMissing(Src, #9'callq _DynArrayAddRef', #9'bl __DynArrayAddRef'));
end;


procedure TForInTests.TestCodegen_StaticArrayElem_CopyRetains;
const
  Src = '''
    program P;
    type TPair = array[0..1] of String;
    var DA: array of TPair;
    procedure Run;
    var E: TPair; Acc: String;
    begin
      for E in DA do Acc := Acc + E[0]
    end;
    begin Run() end.
    ''';
begin
  { BUG-023: the loop variable is a value copy of a static array of
    strings.  Both strings of the element are retained, the variable's old
    value is parked, the 16-byte copy made, and the parked strings released
    AFTER it (BUG-20261217-arc-store-releases-before-store); x86-64 copied
    without ARC and arm64 rejected the element as a 16-byte scalar load. }
  AssertEquals('the element strings are retained', '',
    AsmMissing(Src,
      #9'callq _StringAddRef' + #10 + #9'popq %r14' + #10 + #9'popq %r15' +
        #10 + #9'pushq %r12',
      #9'bl __StringAddRef' + #10 + #9'ldp x21, x20, [sp], #16' + #10 +
        #9'sub sp, sp, #16'));
  AssertEquals('the old value is released after the copy', '',
    AsmMissing(Src,
      #9'movq %r15, %rdi' + #10 + #9'movq %rbx, %rsi' + #10 +
        #9'movq $16, %rdx' + #10 + #9'callq memcpy' + #10 +
        #9'pushq %r15' + #10 + #9'pushq %r14' + #10 + #9'movq %r12, %r15',
      #9'mov x0, x22' + #10 + #9'mov x1, x19' + #10 + #9'movz x2, #16' +
        #10 + #9'bl _memcpy' + #10 + #9'mov x22, sp'));
end;

initialization
  RegisterTest(TForInTests);

end.
