{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.localtypes;

{ Types declared inside a routine: what they name, where they are visible, and
  the types built from them. }

interface

uses
  SysUtils, Classes, blaise.testing,
  uAST, uSymbolTable, uSemantic, cp.test.harness;

type
  TLocalTypeTests = class(TTestCase)
  published
    { BUG-20261218-local-type-derived-names: the type built from a second
      routine's TRec was the one built from the first's }
    procedure TestSemantic_SameNamedLocalTypes_EveryDerivedType;
    procedure TestSemantic_SameNamedLocalTypes_GenericInstances;
    procedure TestSemantic_LocalTypeShadowsGlobal_DerivedTypes;
    { a routine's array of its own TRec is not the program's array of TRec }
    procedure TestSemantic_LocalAndGlobalDerivedTypes_StayDistinct;
    { two nested overloads whose parameter types are two TRecs have distinct
      symbols (the assembler reported a duplicate label) }
    procedure TestCodegen_NestedOverloads_SameNamedParamTypes;
    { 'PRec = ^TRec; TRec = ...' means the TRec declared beside it, not one
      an outer scope or a used unit already declares }
    procedure TestSemantic_ForwardPointer_BindsTheBlocksOwnType;
    { with no TRec of its own the block still names the outer one }
    procedure TestSemantic_PointerToOuterType_StillBindsIt;
    { the members of a routine's enum are its own: elsewhere the name is
      unknown, or means the other enum that has it }
    procedure TestSemantic_LocalEnumMember_UnknownOutsideItsRoutine;
    procedure TestSemantic_LocalEnumMember_DoesNotMakeOthersAmbiguous;
  end;

implementation

procedure TLocalTypeTests.TestSemantic_SameNamedLocalTypes_EveryDerivedType;
begin
  AssertEquals('records', '', SemanticError('''
    program P;
    procedure A();
    type TRec = record X: Int32; end;
    var S: array[0..1] of TRec; D: array of TRec; Q: ^TRec; R: TRec;
    begin S[0].X := 1; SetLength(D, 1); D[0].X := 1; Q := @R; Q^.X := 1 end;
    procedure B();
    type TRec = record Z: Int64; end;
    var S: array[0..1] of TRec; D: array of TRec; Q: ^TRec; R: TRec;
    begin S[0].Z := 1; D := [R, S[0]]; D[0].Z := 1; Q := @R; Q^.Z := 1 end;
    begin A(); B() end.
    '''));
  AssertEquals('enums', '', SemanticError('''
    program P;
    procedure A();
    type TEn = (a1, a2);
    const C = [a2];
    var S: set of TEn;
    begin S := [a1] + C end;
    procedure B();
    type TEn = (b1, b2, b3);
    const C = [b3];
    var S: set of TEn; T: array[TEn] of set of TEn;
    begin S := [b1] + C; T[b3] := S end;
    begin A(); B() end.
    '''));
  AssertEquals('procedural types', '', SemanticError('''
    program P;
    function FA(X: Int): Int;
    begin Result := X end;
    function FB(const X: string): string;
    begin Result := X end;
    procedure A();
    type TFn = function(X: Int): Int;
    var T: array[0..1] of TFn;
    begin T[0] := @FA end;
    procedure B();
    type TFn = function(const X: string): string;
    var T: array[0..1] of TFn;
    begin T[0] := @FB end;
    begin A(); B() end.
    '''));
end;

procedure TLocalTypeTests.TestSemantic_SameNamedLocalTypes_GenericInstances;
var
  Prog: TProgram;
begin
  Prog := Analyse('''
    program P;
    type TPair<T> = record A, B: T; end;
    function Pick<T>(const V: T): T;
    begin Result := V end;
    procedure A();
    type TRec = record X: Int32; end;
    var Q: TPair<TRec>;
    begin Q.A.X := 1; Q.B := Pick<TRec>(Q.A); Q.B := Pick(Q.A) end;
    procedure B();
    type TRec = record Z: Int64; end;
    var Q: TPair<TRec>;
    begin Q.A.Z := 1; Q.B := Pick<TRec>(Q.A); Q.B := Pick(Q.A) end;
    begin A(); B() end.
    ''');
  try
    AssertEquals('one instance of Pick for each TRec', 2,
      Prog.GenericFuncInstances.Count);
  finally
    Prog.Free();
  end;
end;

procedure TLocalTypeTests.TestSemantic_LocalTypeShadowsGlobal_DerivedTypes;
begin
  AssertEquals('', SemanticError('''
    program P;
    type TRec = record X: Int32; end;
    var GS: array[0..1] of TRec; GD: array of TRec; GP: ^TRec;
    procedure B();
    type TRec = record Z: Int64; end; TArr = array of TRec;
    var S: array[0..1] of TRec; D: TArr; Q: ^TRec;
    begin S[0].Z := 1; D := [S[0]]; Q := @D[0]; Q^.Z := 2 end;
    begin GS[0].X := 1; GD := [GS[0]]; GP := @GD[0]; GP^.X := 2 end.
    '''));
end;

procedure TLocalTypeTests.TestSemantic_LocalAndGlobalDerivedTypes_StayDistinct;
begin
  { the message names the types as written, without the local one's key }
  AssertTrue('dynamic array', Pos(
    'expected ''array of TRec'' but got ''array of TRec''', SemanticError('''
    program P;
    type TRec = record X: Int; end;
    var G: array of TRec;
    procedure B();
    type TRec = record X: Int; end;
    var D: array of TRec;
    begin D := G end;
    begin end.
    ''')) >= 0);
  AssertEquals('another name for the global type is that type', '',
    SemanticError('''
    program P;
    type TRec = record X: Int; end;
    var G: array of TRec;
    procedure B();
    type TOther = TRec;
    var D: array of TOther;
    begin D := G end;
    begin end.
    '''));
end;

procedure TLocalTypeTests.TestCodegen_NestedOverloads_SameNamedParamTypes;
const
  Src = '''
    program P;
    type TRec = record X: Int; end;
         TGlobal = TRec;
    procedure A();
    type TRec = record S: string; end;
    var G: TGlobal; L: TRec;
      procedure N(const R: TGlobal); overload;
      begin WriteLn('global') end;
      procedure N(const R: TRec); overload;
      begin WriteLn('local') end;
    begin N(G); N(L) end;
    begin A() end.
    ''';
begin
  AssertEquals('the program''s TRec', '',
    AsmMissing(Src, 'A..N_D_RTRec:', 'A..N_D_RTRec:'));
  AssertEquals('the routine''s TRec', '',
    AsmMissing(Src, 'A..N_D_RTRec_D_P_D_1:', 'A..N_D_RTRec_D_P_D_1:'));
end;

procedure TLocalTypeTests.TestSemantic_ForwardPointer_BindsTheBlocksOwnType;
begin
  AssertEquals('', SemanticError('''
    program P;
    type TRec = record X: Int32; end;
    procedure A();
    type
      PRec = ^TRec;
      TRec = record Z: Int64; Next: PRec; end;
    var R, S: TRec;
    begin S.Z := 1; R.Next := @S; R.Next^.Z := 2 end;
    begin A() end.
    '''));
end;

procedure TLocalTypeTests.TestSemantic_PointerToOuterType_StillBindsIt;
begin
  AssertEquals('', SemanticError('''
    program P;
    type TRec = record X: Int32; end;
    var G: TRec;
    procedure A();
    type
      PRec = ^TRec;
      TOther = record Z: Int64; end;
    var Q: PRec;
    begin Q := @G; Q^.X := 2 end;
    begin A() end.
    '''));
end;

procedure TLocalTypeTests.TestSemantic_LocalEnumMember_UnknownOutsideItsRoutine;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program P;
    procedure A();
    type TEn = (e1, e2);
    begin WriteLn(Ord(e2)) end;
    begin A(); WriteLn(Ord(e2)) end.
    ''');
  AssertTrue('undeclared, got: ' + Msg, Pos('Undeclared', Msg) >= 0);
end;

procedure TLocalTypeTests.TestSemantic_LocalEnumMember_DoesNotMakeOthersAmbiguous;
begin
  AssertEquals('', SemanticError('''
    program P;
    type
      TProc = reference to procedure;
      TGlob = (e1, e2);
      TBox<T> = class
        procedure Show();
      end;
    procedure TBox<T>.Show();
    type TOwn = (f1, f2);
    begin WriteLn(Ord(f2)) end;
    procedure A();
    type TEn = (e2, e3);
    var Q: TProc;
      procedure N();
      begin WriteLn(Ord(e3)) end;
    begin N(); Q := procedure begin WriteLn(Ord(e3)) end; Q() end;
    var B: TBox<Int>; C: TBox<string>;
    begin A(); WriteLn(Ord(e2)); B := nil; C := nil end.
    '''));
end;

initialization
  RegisterTest(TLocalTypeTests);

end.
