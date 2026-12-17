{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.constparam;

{ Front-end tests for the read-only rule of a 'const' parameter
  (docs/adr/0150-const-parameters-are-read-only.adoc,
  BUG-20261217-const-param-assignable).

  A const parameter's slot borrows the caller's value, so nothing may write
  it: assigning it, a field of a const record, an element of a const static
  or open array, a byte of a const string, passing any of those as a var or
  out argument, or handing them to a built-in that modifies its argument
  (Inc, Include, SetLength, Delete, Insert, Move, FillByte).  The reference
  of a class, interface, pointer or dynamic array is const, but what it
  refers to is not, as in Delphi and FPC.  Run-time behaviour lives in
  cp.test.e2e.constparam.pas. }

interface

uses
  blaise.testing, SysUtils, cp.test.harness;

type
  TConstParamTests = class(TTestCase)
  private
    procedure AssertAccepted(const AWhat, ABody: string);
    procedure AssertRejected(const AWhat, ABody, AFragment: string);
  published
    { assignment to the parameter, or to a part of its own storage }
    procedure TestAssign_Whole_Rejected;
    procedure TestAssign_StringByte_Rejected;
    procedure TestAssign_RecordField_Rejected;
    procedure TestAssign_NestedRecordField_Rejected;
    procedure TestAssign_RecordArrayFieldElement_Rejected;
    procedure TestAssign_RecordStringFieldByte_Rejected;
    procedure TestAssign_StaticArrayElement_Rejected;
    procedure TestAssign_OpenArrayElement_Rejected;
    procedure TestAssign_ReferenceTypes_Rejected;
    { passing it where it is written }
    procedure TestVarArg_Rejected;
    procedure TestOutArg_Rejected;
    procedure TestVarArg_PartOfStorage_Rejected;
    procedure TestVarArg_MethodCall_Rejected;
    procedure TestBuiltinModifiers_Rejected;
    procedure TestRawMemoryWrite_Rejected;
    procedure TestForLoopCounter_Rejected;
    { an enclosing routine's const parameter }
    procedure TestNestedRoutine_Rejected;
    procedure TestAnonymousMethod_Rejected;
    procedure TestMethodParam_Rejected;
    { what stays allowed }
    procedure TestRead_Accepted;
    procedure TestPassAsConstOrValue_Accepted;
    procedure TestReferencedContent_Accepted;
    procedure TestDynArrayElement_Accepted;
    procedure TestAddressAndRawRead_Accepted;
    procedure TestLocalCopy_Accepted;
    procedure TestValueAndVarParams_Accepted;
    procedure TestShadowingLocal_Accepted;
    { the message names the parameter and the position }
    procedure TestMessage_NamesParameterAndPosition;
  end;

implementation

const
  Decls =
    '''
    type
      TPt = record X, Y: Int32; end;
      TC = class F: Int32; end;
      TR = record
        X: Int32;
        P: TPt;
        S: string;
        A: array[0..2] of Int32;
        D: array of Int32;
        C: TC;
      end;
      TDA = array of Int32;
      TSA = array[0..2] of Int32;
      TBits = set of Byte;
      PInt = ^Int32;
      TProcRef = reference to procedure;
      IThing = interface procedure Poke; end;
    procedure TakeVar(var N: Int32); begin end;
    procedure TakeOut(out N: Int32); begin N := 0; end;
    procedure TakeVarStr(var S: string); begin end;
    procedure TakeVarArr(var A: TDA); begin end;
    procedure TakeVarRec(var R: TR); begin end;
    procedure TakeConst(const N: Int32); begin end;
    procedure TakeValue(N: Int32); begin end;
    procedure TakeConstRec(const R: TR); begin end;
    ''';

function ErrorOf(const ABody: string): string;
begin
  Result := SemanticError('program X;' + LineEnding + Decls + ABody);
end;

procedure TConstParamTests.AssertAccepted(const AWhat, ABody: string);
begin
  AssertEquals(AWhat, '', ErrorOf(ABody));
end;

procedure TConstParamTests.AssertRejected(const AWhat, ABody, AFragment: string);
var
  Msg: string;
begin
  Msg := ErrorOf(ABody);
  AssertTrue(AWhat + ': expected an error containing "' + AFragment +
    '", got "' + Msg + '"', Pos(AFragment, Msg) >= 0);
end;

procedure TConstParamTests.TestAssign_Whole_Rejected;
begin
  AssertRejected('string',
    'procedure P(const S: string); begin S := ''x''; end; begin end.',
    'Cannot assign to const parameter ''S''');
  AssertRejected('integer',
    'procedure P(const N: Int32); begin N := 1; end; begin end.',
    'Cannot assign to const parameter ''N''');
  AssertRejected('record',
    'procedure P(const R: TR); var V: TR; begin R := V; end; begin end.',
    'Cannot assign to const parameter ''R''');
  AssertRejected('set',
    'procedure P(const B: TBits); begin B := B + [1]; end; begin end.',
    'Cannot assign to const parameter ''B''');
  AssertRejected('function result read, then the parameter written',
    'function F(const N: Int32): Int32; begin N := 2; Result := N; end; ' +
    'begin end.',
    'Cannot assign to const parameter ''N''');
end;

procedure TConstParamTests.TestAssign_StringByte_Rejected;
begin
  AssertRejected('S[I]',
    'procedure P(const S: string); begin S[0] := 65; end; begin end.',
    'Cannot assign to const parameter ''S''');
end;

procedure TConstParamTests.TestAssign_RecordField_Rejected;
begin
  AssertRejected('R.X',
    'procedure P(const R: TR); begin R.X := 1; end; begin end.',
    'Cannot assign to const parameter ''R''');
  AssertRejected('R.S',
    'procedure P(const R: TR); begin R.S := ''x''; end; begin end.',
    'Cannot assign to const parameter ''R''');
  AssertRejected('R.C (the class field itself)',
    'procedure P(const R: TR); begin R.C := nil; end; begin end.',
    'Cannot assign to const parameter ''R''');
  AssertRejected('R.D (the dynamic-array field itself)',
    'procedure P(const R: TR); begin R.D := nil; end; begin end.',
    'Cannot assign to const parameter ''R''');
  AssertRejected('field-backed property of a record',
    'type TM = record private FX: Int32; public ' +
    '  property X: Int32 read FX write FX; end; ' +
    'procedure P(const R: TM); begin R.X := 1; end; begin end.',
    'Cannot assign to const parameter ''R''');
end;

procedure TConstParamTests.TestAssign_NestedRecordField_Rejected;
begin
  AssertRejected('R.P.X',
    'procedure P(const R: TR); begin R.P.X := 1; end; begin end.',
    'Cannot assign to const parameter ''R''');
end;

procedure TConstParamTests.TestAssign_RecordArrayFieldElement_Rejected;
begin
  AssertRejected('R.A[I]',
    'procedure P(const R: TR); begin R.A[1] := 1; end; begin end.',
    'Cannot assign to const parameter ''R''');
end;

procedure TConstParamTests.TestAssign_RecordStringFieldByte_Rejected;
begin
  AssertRejected('R.S[I]',
    'procedure P(const R: TR); begin R.S[0] := 65; end; begin end.',
    'Cannot assign to const parameter ''R''');
end;

procedure TConstParamTests.TestAssign_StaticArrayElement_Rejected;
begin
  AssertRejected('A[I]',
    'procedure P(const A: TSA); begin A[1] := 1; end; begin end.',
    'Cannot assign to const parameter ''A''');
  AssertRejected('A := ...',
    'procedure P(const A: TSA); var L: TSA; begin A := L; end; begin end.',
    'Cannot assign to const parameter ''A''');
end;

procedure TConstParamTests.TestAssign_OpenArrayElement_Rejected;
begin
  AssertRejected('open array A[I]',
    'procedure P(const A: array of Int32); begin A[1] := 1; end; begin end.',
    'read-only');
end;

procedure TConstParamTests.TestAssign_ReferenceTypes_Rejected;
begin
  AssertRejected('class reference',
    'procedure P(const C: TC); begin C := nil; end; begin end.',
    'Cannot assign to const parameter ''C''');
  AssertRejected('dynamic-array reference',
    'procedure P(const A: TDA); begin A := nil; end; begin end.',
    'Cannot assign to const parameter ''A''');
  AssertRejected('pointer',
    'procedure P(const Q: PInt); begin Q := nil; end; begin end.',
    'Cannot assign to const parameter ''Q''');
  AssertRejected('interface reference',
    'procedure P(const I: IThing); begin I := nil; end; begin end.',
    'Cannot assign to const parameter ''I''');
end;

procedure TConstParamTests.TestVarArg_Rejected;
begin
  AssertRejected('var Int32',
    'procedure P(const N: Int32); begin TakeVar(N); end; begin end.',
    'const parameter ''N''');
  AssertRejected('var parameter of a procedural value',
    'type TVarProc = procedure(var N: Int32); ' +
    'procedure P(const N: Int32; F: TVarProc); begin F(N); end; begin end.',
    'const parameter ''N''');
  AssertRejected('var string',
    'procedure P(const S: string); begin TakeVarStr(S); end; begin end.',
    'const parameter ''S''');
  AssertRejected('var dynamic array',
    'procedure P(const A: TDA); begin TakeVarArr(A); end; begin end.',
    'const parameter ''A''');
  AssertRejected('var record',
    'procedure P(const R: TR); begin TakeVarRec(R); end; begin end.',
    'const parameter ''R''');
end;

procedure TConstParamTests.TestOutArg_Rejected;
begin
  AssertRejected('out Int32',
    'procedure P(const N: Int32); begin TakeOut(N); end; begin end.',
    'const parameter ''N''');
end;

procedure TConstParamTests.TestVarArg_PartOfStorage_Rejected;
begin
  AssertRejected('record field',
    'procedure P(const R: TR); begin TakeVar(R.X); end; begin end.',
    'const parameter ''R''');
  AssertRejected('nested record field',
    'procedure P(const R: TR); begin TakeVar(R.P.Y); end; begin end.',
    'const parameter ''R''');
  AssertRejected('static-array element',
    'procedure P(const A: TSA); begin TakeVar(A[0]); end; begin end.',
    'const parameter ''A''');
  AssertRejected('open-array element',
    'procedure P(const A: array of Int32); begin TakeVar(A[0]); end; ' +
    'begin end.',
    'const parameter ''A''');
end;

procedure TConstParamTests.TestVarArg_MethodCall_Rejected;
begin
  AssertRejected('method var param',
    'type TK = class procedure M(var N: Int32); end; ' +
    'procedure TK.M(var N: Int32); begin end; ' +
    'procedure P(const K: TK; const N: Int32); begin K.M(N); end; ' +
    'begin end.',
    'const parameter ''N''');
end;

procedure TConstParamTests.TestBuiltinModifiers_Rejected;
begin
  AssertRejected('Inc',
    'procedure P(const N: Int32); begin Inc(N); end; begin end.',
    'const parameter ''N''');
  AssertRejected('Dec of a record field',
    'procedure P(const R: TR); begin Dec(R.X, 2); end; begin end.',
    'const parameter ''R''');
  AssertRejected('Include',
    'procedure P(const B: TBits); begin Include(B, 3); end; begin end.',
    'const parameter ''B''');
  AssertRejected('Exclude',
    'procedure P(const B: TBits); begin Exclude(B, 3); end; begin end.',
    'const parameter ''B''');
  AssertRejected('SetLength of a string',
    'procedure P(const S: string); begin SetLength(S, 3); end; begin end.',
    'const parameter ''S''');
  AssertRejected('SetLength of a dynamic array',
    'procedure P(const A: TDA); begin SetLength(A, 3); end; begin end.',
    'const parameter ''A''');
  AssertRejected('Delete of a string',
    'procedure P(const S: string); begin Delete(S, 0, 1); end; begin end.',
    'const parameter ''S''');
  AssertRejected('Delete of a dynamic array',
    'procedure P(const A: TDA); begin Delete(A, 0, 1); end; begin end.',
    'const parameter ''A''');
  AssertRejected('Insert into a dynamic array',
    'procedure P(const A: TDA); begin Insert(5, A, 0); end; begin end.',
    'const parameter ''A''');
  AssertRejected('New',
    'procedure P(const Q: PInt); begin New(Q); end; begin end.',
    'const parameter ''Q''');
end;

procedure TConstParamTests.TestRawMemoryWrite_Rejected;
begin
  AssertRejected('Move destination',
    'procedure P(const N: Int32); var M: Int32; begin Move(M, N, 4); end; ' +
    'begin end.',
    'const parameter ''N''');
  AssertRejected('FillByte',
    'procedure P(const N: Int32); begin FillByte(N, 4, 0); end; begin end.',
    'const parameter ''N''');
end;

procedure TConstParamTests.TestForLoopCounter_Rejected;
begin
  AssertRejected('for counter',
    'procedure P(const N: Int32); begin for N := 0 to 3 do ; end; begin end.',
    '''N''');
end;

procedure TConstParamTests.TestNestedRoutine_Rejected;
begin
  AssertRejected('nested assignment',
    'procedure P(const N: Int32); ' +
    '  procedure Q; begin N := 1; end; ' +
    'begin Q(); end; begin end.',
    'Cannot assign to const parameter ''N''');
  AssertRejected('nested record field',
    'procedure P(const R: TR); ' +
    '  procedure Q; begin R.X := 1; end; ' +
    'begin Q(); end; begin end.',
    'Cannot assign to const parameter ''R''');
  AssertRejected('nested var argument',
    'procedure P(const N: Int32); ' +
    '  procedure Q; begin Inc(N); end; ' +
    'begin Q(); end; begin end.',
    'const parameter ''N''');
end;

procedure TConstParamTests.TestAnonymousMethod_Rejected;
begin
  AssertRejected('captured assignment',
    'procedure P(const N: Int32); var F: TProcRef; ' +
    'begin F := procedure begin N := 1; end; F(); end; begin end.',
    'Cannot assign to const parameter ''N''');
  AssertRejected('captured record field',
    'procedure P(const R: TR); var F: TProcRef; ' +
    'begin F := procedure begin R.X := 1; end; F(); end; begin end.',
    'Cannot assign to const parameter ''R''');
  AssertRejected('captured var argument',
    'procedure P(const S: string); var F: TProcRef; ' +
    'begin F := procedure begin SetLength(S, 1); end; F(); end; begin end.',
    'const parameter ''S''');
end;

procedure TConstParamTests.TestMethodParam_Rejected;
begin
  AssertRejected('method',
    'type TK = class procedure M(const S: string); end; ' +
    'procedure TK.M(const S: string); begin S := ''''; end; begin end.',
    'Cannot assign to const parameter ''S''');
  AssertRejected('record method',
    'type TM = record X: Int32; procedure Put(const V: TPt); end; ' +
    'procedure TM.Put(const V: TPt); begin V.X := X; end; begin end.',
    'Cannot assign to const parameter ''V''');
end;

procedure TConstParamTests.TestRead_Accepted;
begin
  AssertAccepted('reads',
    'function P(const S: string; const A: TDA; const R: TR; ' +
    'const SA: TSA; const OA: array of Int32): Int32; ' +
    'begin Result := Length(S) + A[0] + R.X + R.P.Y + R.A[1] + SA[2] + ' +
    'OA[0] + Length(R.S); end; begin end.');
end;

procedure TConstParamTests.TestPassAsConstOrValue_Accepted;
begin
  AssertAccepted('const and value actuals',
    'procedure P(const N: Int32; const R: TR); ' +
    'begin TakeConst(N); TakeValue(N); TakeConstRec(R); TakeConst(R.X); ' +
    'TakeValue(R.P.X); end; begin end.');
end;

procedure TConstParamTests.TestReferencedContent_Accepted;
begin
  AssertAccepted('object, pointee and interface',
    'type TK = class private FX: Int32; public ' +
    '  property X: Int32 read FX write FX; procedure Bump; end; ' +
    'procedure TK.Bump; begin FX := FX + 1; end; ' +
    'procedure P(const C: TC; const K: TK; const Q: PInt; const R: TR; ' +
    '  const I: IThing); ' +
    'begin C.F := 1; Inc(C.F); TakeVar(C.F); K.X := 2; K.Bump(); ' +
    'Q^ := 3; R.C.F := 4; I.Poke(); end; begin end.');
  AssertAccepted('record method call and setter-method property',
    'type TM = record private FX: Int32; procedure SetY(V: Int32); public ' +
    '  property Y: Int32 read FX write SetY; procedure Bump; end; ' +
    'procedure TM.SetY(V: Int32); begin FX := V; end; ' +
    'procedure TM.Bump; begin FX := FX + 1; end; ' +
    'procedure P(const R: TM); begin R.Bump(); R.Y := 2; end; begin end.');
end;

procedure TConstParamTests.TestDynArrayElement_Accepted;
begin
  AssertAccepted('dynamic-array elements',
    'procedure P(const A: TDA; const R: TR); ' +
    'begin A[0] := 1; R.D[0] := 2; TakeVar(A[1]); Inc(R.D[1]); end; ' +
    'begin end.');
end;

procedure TConstParamTests.TestAddressAndRawRead_Accepted;
begin
  AssertAccepted('@ and Move source',
    'procedure P(const N: Int32; const S: string); var Q: PInt; M: Int32; ' +
    'B: PByte; begin Q := @N; Move(N, M, 4); B := @S[0]; end; begin end.');
end;

procedure TConstParamTests.TestLocalCopy_Accepted;
begin
  AssertAccepted('copy, then modify',
    'procedure P(const S: string; const R: TR); var L: string; V: TR; ' +
    'begin L := S; L := L + ''x''; SetLength(L, 1); V := R; V.X := 9; ' +
    'TakeVarRec(V); end; begin end.');
end;

procedure TConstParamTests.TestValueAndVarParams_Accepted;
begin
  AssertAccepted('value and var parameters stay writable',
    'procedure P(N: Int32; var M: Int32; S: string; R: TR; out O: Int32); ' +
    'begin N := 1; M := 2; S := ''x''; S[0] := 65; R.X := 3; Inc(N); ' +
    'TakeVar(M); O := 4; end; begin end.');
end;

procedure TConstParamTests.TestShadowingLocal_Accepted;
begin
  AssertAccepted('a nested routine''s own local of the same name',
    'procedure P(const N: Int32); ' +
    '  procedure Q; var N: Int32; begin N := 1; Inc(N); end; ' +
    'begin Q(); end; begin end.');
  AssertAccepted('a nested routine''s own value parameter',
    'procedure P(const N: Int32); ' +
    '  procedure Q(N: Int32); begin N := 1; end; ' +
    'begin Q(N); end; begin end.');
end;

procedure TConstParamTests.TestMessage_NamesParameterAndPosition;
var
  Msg: string;
begin
  Msg := SemanticError('''
    program X;
    procedure P(const S: string);
    begin
      S := 'x';
    end;
    begin
    end.
    ''');
  AssertTrue('names the parameter: ' + Msg,
    Pos('Cannot assign to const parameter ''S''', Msg) >= 0);
  AssertTrue('gives the line and column: ' + Msg,
    Pos('line 4 col 3', Msg) >= 0);
end;

initialization
  RegisterTest(TConstParamTests);

end.
