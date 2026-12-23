{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.recordconst;

{ Front-end and data-layout tests for record constants and record variable
  initialisers:

    const C: TRec = (A: 1; B: 'x'; Inner: (X: 2; Y: 3));
    var   V: TRec = (A: 1);

  Fields are named in declaration order; a field left out is zero.  A record
  constant is read-only storage: writing a field, passing it as a var
  argument or assigning the whole constant is rejected.  Run-time behaviour
  lives in cp.test.e2e.recordconst.pas. }

interface

uses
  blaise.testing, SysUtils, uAST, uParser, cp.test.harness;

type
  TRecordConstTests = class(TTestCase)
  private
    procedure AssertAccepted(const AWhat, ABody: string);
    procedure AssertRejected(const AWhat, ABody, AFragment: string);
  published
    procedure TestSemantic_RecordConst_Accepted;
    procedure TestSemantic_NestedRecordAndArrayFields_Accepted;
    procedure TestSemantic_OmittedFields_Accepted;
    procedure TestSemantic_TrailingSemicolon_Accepted;
    procedure TestSemantic_RecordVarInit_Accepted;
    procedure TestSemantic_LocalRecordConst_Accepted;
    procedure TestSemantic_FieldOutOfOrder_Rejected;
    procedure TestSemantic_UnknownField_Rejected;
    procedure TestSemantic_DuplicateField_Rejected;
    procedure TestSemantic_FieldTypeMismatch_Rejected;
    procedure TestSemantic_ArrayFieldWrongCount_Rejected;
    procedure TestSemantic_AggregateForNonRecord_Rejected;
    procedure TestSemantic_ManagedFieldNonNil_Rejected;
    { a record constant is read-only storage }
    procedure TestSemantic_AssignField_Rejected;
    procedure TestSemantic_AssignWhole_Rejected;
    procedure TestSemantic_PassAsVarArg_Rejected;
    procedure TestSemantic_AssignNestedArrayElement_Rejected;
    { an element of an array constant is read-only too: the assignment
      reached the backends, which reported an internal error }
    procedure TestSemantic_AssignArrayConstElement_Rejected;
    procedure TestSemantic_ArrayConstElementAsVarArg_Rejected;
    { nor may a built-in that modifies its argument take a constant: Inc of
      a record constant's field wrote it, and of an array constant's element
      crashed }
    procedure TestSemantic_ConstToModifyingBuiltin_Rejected;
    { Move and FillByte write to no constant, and a constant without storage
      is no source either }
    procedure TestSemantic_ConstAsRawMemory_Rejected;
    { An element of a class's array constant is a constant, too }
    procedure TestSemantic_MemberArrayConstElement_NotWritten;
    procedure TestSemantic_CopyOfConstToModifyingBuiltin_Accepted;
    { arrays of records: ((F: v), (F: v)) }
    procedure TestSemantic_ArrayOfRecords_EveryIndexForm_Accepted;
    procedure TestSemantic_ArrayOfRecords_NamedTypes_Accepted;
    procedure TestSemantic_ArrayOfRecords_VarInit_Accepted;
    procedure TestSemantic_ArrayOfRecords_OneElement_Accepted;
    procedure TestSemantic_ArrayOfRecords_WrongCount_Rejected;
    procedure TestSemantic_ArrayOfRecords_UnknownField_Rejected;
    procedure TestSemantic_ArrayOfRecords_ScalarElement_Rejected;
    procedure TestSemantic_ArrayOfRecords_ForNonRecord_Rejected;
    procedure TestSemantic_ArrayOfRecords_Writes_Rejected;
    procedure TestSemantic_ArrayOfRecords_InClassOrRecord_Rejected;
    { High, Low and SizeOf of one in a later constant or an array bound }
    procedure TestSemantic_ArrayOfRecords_InConstExpr_Accepted;
    procedure TestSemantic_ArrayOfRecords_UsedBeforeDeclared_Rejected;
    { only a constant indexed from 0 converts to a dynamic array }
    procedure TestSemantic_ArrayOfRecords_ToDynArray;
    procedure TestSemantic_ArrayOfRecords_UnknownIndexType_Position;
    { data layout: each field at its offset, padding zeroed, both ISAs }
    procedure TestAsm_FieldsAtTheirOffsets;
    procedure TestAsm_ArrayOfRecords_Layout;
  end;

implementation

const
  Decls =
    '''
    type
      TEn = (eA, eB, eC);
      TPt = record X, Y: Int32; end;
      TRec = record
        A: Byte;
        B: Int32;
        S: string;
        P: TPt;
        Arr: array[0..2] of Int16;
        E: TEn;
        D: Float64;
      end;
    ''';

{ The message of the parser or the semantic pass, or '' when both accept }
function ErrorOf(const ABody: string): string;
begin
  try
    Result := SemanticError('program X;' + LineEnding + Decls + ABody);
  except
    on E: EParseError do
      Result := E.Message;
  end;
end;

procedure TRecordConstTests.AssertAccepted(const AWhat, ABody: string);
var
  Msg: string;
begin
  Msg := ErrorOf(ABody);
  AssertEquals(AWhat, '', Msg);
end;

procedure TRecordConstTests.AssertRejected(const AWhat, ABody, AFragment: string);
var
  Msg: string;
begin
  Msg := ErrorOf(ABody);
  AssertTrue(AWhat + ': expected an error containing "' + AFragment +
    '", got "' + Msg + '"', Pos(AFragment, Msg) >= 0);
end;

procedure TRecordConstTests.TestSemantic_RecordConst_Accepted;
begin
  AssertAccepted('record const',
    'const C: TRec = (A: 1; B: -2; S: ''hi''; E: eC; D: 2.5); ' +
    'begin WriteLn(C.A, C.B, C.S, C.D); end.');
end;

procedure TRecordConstTests.TestSemantic_NestedRecordAndArrayFields_Accepted;
begin
  AssertAccepted('nested',
    'const C: TRec = (A: 1; P: (X: 3; Y: 4); Arr: (7, 8, 9)); ' +
    'begin WriteLn(C.P.Y, C.Arr[2]); end.');
end;

procedure TRecordConstTests.TestSemantic_OmittedFields_Accepted;
begin
  AssertAccepted('omitted', 'const C: TRec = (B: 5; D: 1.0); begin end.');
end;

procedure TRecordConstTests.TestSemantic_TrailingSemicolon_Accepted;
begin
  AssertAccepted('trailing ;', 'const C: TPt = (X: 1; Y: 2;); begin end.');
end;

procedure TRecordConstTests.TestSemantic_RecordVarInit_Accepted;
begin
  AssertAccepted('var init',
    'var V: TRec = (A: 1; P: (X: 2)); begin V.A := 3; end.');
end;

procedure TRecordConstTests.TestSemantic_LocalRecordConst_Accepted;
begin
  AssertAccepted('local const',
    'procedure Q; const L: TPt = (X: 1; Y: 2); begin WriteLn(L.X); end; ' +
    'begin Q(); end.');
end;

procedure TRecordConstTests.TestSemantic_FieldOutOfOrder_Rejected;
begin
  AssertRejected('order', 'const C: TPt = (Y: 1; X: 2); begin end.',
    'declaration order');
end;

procedure TRecordConstTests.TestSemantic_UnknownField_Rejected;
begin
  AssertRejected('unknown', 'const C: TPt = (X: 1; Z: 2); begin end.',
    'no field ''Z''');
end;

procedure TRecordConstTests.TestSemantic_DuplicateField_Rejected;
begin
  AssertRejected('duplicate', 'const C: TPt = (X: 1; X: 2); begin end.',
    'more than once');
end;

procedure TRecordConstTests.TestSemantic_FieldTypeMismatch_Rejected;
begin
  AssertRejected('mismatch', 'const C: TPt = (X: ''text''); begin end.',
    'incompatible');
end;

procedure TRecordConstTests.TestSemantic_ArrayFieldWrongCount_Rejected;
begin
  AssertRejected('count', 'const C: TRec = (Arr: (1, 2)); begin end.',
    'needs 3');
end;

procedure TRecordConstTests.TestSemantic_AggregateForNonRecord_Rejected;
begin
  AssertRejected('not a record', 'const C: Int32 = (X: 1); begin end.',
    'not a record');
end;

procedure TRecordConstTests.TestSemantic_ManagedFieldNonNil_Rejected;
begin
  AssertRejected('managed',
    'type TD = record L: array of Int32; end; ' +
    'const C: TD = (L: 5); begin end.', 'nil');
end;

procedure TRecordConstTests.TestSemantic_AssignField_Rejected;
begin
  AssertRejected('field write',
    'const C: TPt = (X: 1); begin C.X := 2; end.', 'constant');
end;

procedure TRecordConstTests.TestSemantic_AssignWhole_Rejected;
begin
  AssertRejected('whole write',
    'const C: TPt = (X: 1); var V: TPt; begin C := V; end.', 'constant');
end;

procedure TRecordConstTests.TestSemantic_PassAsVarArg_Rejected;
begin
  AssertRejected('var arg',
    'const C: TPt = (X: 1); procedure Bump(var N: Int32); begin end; ' +
    'begin Bump(C.X); end.', 'must be a variable');
end;

procedure TRecordConstTests.TestSemantic_AssignNestedArrayElement_Rejected;
begin
  AssertRejected('element write',
    'const C: TRec = (A: 1); begin C.Arr[1] := 4; end.', 'constant');
end;

procedure TRecordConstTests.TestSemantic_AssignArrayConstElement_Rejected;
begin
  AssertRejected('array const element',
    'const K: array[0..2] of Int32 = (1, 2, 3); begin K[1] := 9; end.',
    'constant');
end;

procedure TRecordConstTests.TestSemantic_ArrayConstElementAsVarArg_Rejected;
begin
  AssertRejected('array const var arg',
    'const K: array[0..2] of Int32 = (1, 2, 3); ' +
    'procedure Bump(var N: Int32); begin end; begin Bump(K[2]); end.',
    'must be a variable');
end;

procedure TRecordConstTests.TestSemantic_ConstToModifyingBuiltin_Rejected;
const
  C = 'type TEs = set of TEn; TQ = record N: Int32; S: string; E: TEs; end; ' +
    'const C: TQ = (N: 1; S: ''abc''); A: array[0..1] of TQ = ((N: 1), (N: 2)); ' +
    'K: array[0..1] of Int32 = (1, 2); Z: Int32 = 5; M = 6; ' +
    'type TC = class const Max = 7; end; begin ';
begin
  AssertRejected('Inc field', C + 'Inc(C.N); end.',
    '''C'' is a constant: ''Inc'' cannot modify it');
  AssertRejected('Dec element field', C + 'Dec(A[1].N, 2); end.',
    '''A'' is a constant');
  AssertRejected('Inc element', C + 'Inc(K[1]); end.', '''K'' is a constant');
  AssertRejected('Inc typed constant', C + 'Inc(Z); end.', '''Z'' is a constant');
  AssertRejected('Inc constant', C + 'Inc(M); end.', '''M'' is a constant');
  AssertRejected('Inc member constant', C + 'Inc(TC.Max); end.',
    '''Max'' is a constant');
  AssertRejected('Include', C + 'Include(C.E, eA); end.', '''C'' is a constant');
  AssertRejected('Exclude', C + 'Exclude(A[0].E, eA); end.',
    '''A'' is a constant');
  AssertRejected('Delete', C + 'Delete(C.S, 0, 1); end.', '''C'' is a constant');
  AssertRejected('SetLength', C + 'SetLength(C.S, 1); end.',
    'must be an assignable variable');
end;

procedure TRecordConstTests.TestSemantic_ConstAsRawMemory_Rejected;
const
  C = 'type TQ = record N: Int32; end; ' +
    'const C: TQ = (N: 1); A: array[0..1] of TQ = ((N: 1), (N: 2)); ' +
    'K: array[0..1] of Int32 = (1, 2); Z: Int32 = 5; M = 6; ' +
    'var V: Int32; begin ';
begin
  AssertRejected('Move to a record', C + 'Move(V, C, 4); end.',
    'must be a variable');
  AssertRejected('Move to an element', C + 'Move(V, A[1].N, 4); end.',
    'must be a variable');
  AssertRejected('Move to an array', C + 'Move(V, K, 4); end.',
    'must be a variable');
  AssertRejected('FillByte', C + 'FillByte(K, 4, 0); end.',
    'must be a variable');
  AssertRejected('Move to a typed scalar', C + 'Move(V, Z, 4); end.',
    'must be a variable');
  AssertRejected('Move from a typed scalar', C + 'Move(Z, V, 4); end.',
    'must be a variable');
  AssertRejected('Move from a constant', C + 'Move(M, V, 4); end.',
    'must be a variable');
end;

procedure TRecordConstTests.TestSemantic_MemberArrayConstElement_NotWritten;
const
  C = 'type TC = class const L: array[0..1] of Int32 = (1, 2); ' +
    'M: array[0..1, 0..1] of Int32 = ((1, 2), (3, 4)); procedure P; end; ' +
    'var V: Int32; procedure Bump(var N: Int32); begin end; ' +
    'procedure TC.P; begin ';
begin
  AssertRejected('var argument', C + 'end; begin Bump(TC.M[1][0]); end.',
    'must be a variable');
  AssertRejected('Move', C + 'end; begin Move(V, TC.M[1][0], 4); end.',
    'must be a variable');
  AssertRejected('Inc', C + 'end; begin Inc(TC.M[1][0]); end.',
    '''M'' is a constant');
  AssertRejected('var argument in a method', C + 'Bump(L[1]) end; begin end.',
    'must be a variable');
  AssertRejected('Inc in a method', C + 'Inc(M[1][0]) end; begin end.',
    '''M'' is a constant');
end;

procedure TRecordConstTests.TestSemantic_CopyOfConstToModifyingBuiltin_Accepted;
begin
  AssertAccepted('copy, and a field of the constant''s name',
    'type TB = class N: Int32; procedure Up; end; ' +
    'const N: array[0..1] of TPt = ((X: 1), (X: 2)); ' +
    'procedure TB.Up; begin Inc(N); end; ' +
    'var V: TPt; begin V := N[1]; Inc(V.X, N[0].X); end.');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_EveryIndexForm_Accepted;
begin
  AssertAccepted('range',
    'const C: array[1..2] of TPt = ((X: 1; Y: 2), (X: 3)); ' +
    'begin WriteLn(C[2].X); end.');
  AssertAccepted('expression bounds',
    'const LAST = 1; C: array[LAST - 1..Ord(eB)] of TPt = ((X: 1), (X: 3)); ' +
    'begin WriteLn(C[LAST].X); end.');
  AssertAccepted('enum',
    'const C: array[TEn] of TPt = ((X: 1), (X: 2), (X: 3)); ' +
    'begin WriteLn(C[eB].X); end.');
  AssertAccepted('Boolean',
    'const C: array[Boolean] of TPt = ((X: 1), (X: 2)); ' +
    'begin WriteLn(C[True].X); end.');
  AssertAccepted('no bounds',
    'const C: array of TPt = ((X: 1), (X: 2), (X: 3)); ' +
    'begin WriteLn(Length(C), C[2].X); end.');
  AssertAccepted('comma form',
    'const C: array[0..1, 1..2] of TPt = (((X: 1), (X: 2)), ((X: 3), (X: 4))); ' +
    'begin WriteLn(C[1, 2].X); end.');
  AssertAccepted('nested form',
    'const C: array[TEn, 0..0] of TPt = (((X: 1)), ((X: 2)), ((X: 3))); ' +
    'D: array[0..1] of array[0..1] of TPt = (((X: 1), (X: 2)), ((X: 3), (X: 4))); ' +
    'begin WriteLn(C[eC, 0].X, D[1][0].X); end.');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_NamedTypes_Accepted;
begin
  AssertAccepted('named array',
    'type TA = array[1..2] of TPt; TG = array[0..1] of TA; ' +
    'const C: TA = ((X: 1), (X: 2)); ' +
    'G: TG = (((X: 1), (X: 2)), ((X: 3), (X: 4))); ' +
    'R: array[0..1] of TA = (((X: 1), (X: 2)), ((X: 3), (X: 4))); ' +
    'begin WriteLn(C[2].X, G[1, 1].X, R[1, 2].X); end.');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_VarInit_Accepted;
begin
  AssertAccepted('var init',
    'type TA = array[TEn] of TPt; ' +
    'var V: array[0..1] of TPt = ((X: 1; Y: 2), (X: 3)); ' +
    'W: TA = ((X: 1), (X: 2), (X: 3)); ' +
    'begin V[1].Y := 3; W[eA] := V[0]; end.');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_OneElement_Accepted;
begin
  AssertAccepted('one element',
    'type TS = record P: array[0..0] of TPt; end; TA = array[1..1] of TPt; ' +
    'const C: array[0..0] of TPt = ((X: 1)); ' +
    'D: TA = ((X: 1)); E: array of TPt = ((X: 1)); F: TS = (P: ((X: 1))); ' +
    'begin WriteLn(C[0].X, D[1].X, E[0].X, F.P[0].X); end.');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_WrongCount_Rejected;
begin
  AssertRejected('too few',
    'const C: array[0..2] of TPt = ((X: 1), (X: 2)); begin end.',
    'has 2 element(s) but the array needs 3');
  AssertRejected('too many',
    'type TA = array[0..0] of TPt; ' +
    'const C: TA = ((X: 1), (X: 2)); begin end.',
    'has 2 element(s) but the array needs 1');
  AssertRejected('short row',
    'const C: array[0..1, 0..1] of TPt = (((X: 1), (X: 2)), ((X: 3))); ' +
    'begin end.', 'has 1 element(s) but the array needs 2');
  AssertRejected('var',
    'var V: array[TEn] of TPt = ((X: 1), (X: 2)); begin end.',
    'has 2 element(s) but the array needs 3');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_UnknownField_Rejected;
begin
  AssertRejected('unknown field',
    'const C: array[0..1] of TPt = ((X: 1), (Z: 2)); begin end.',
    'Record ''TPt'' has no field ''Z''');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_ScalarElement_Rejected;
const
  Msg = 'A value of record type ''TPt'' is written (Field: value; ...)';
begin
  AssertRejected('after a record',
    'const C: array[0..1] of TPt = ((X: 1), 5); begin end.', Msg);
  { a list of scalars takes the path of a scalar array, which stored them
    as 32-bit integers without a message }
  AssertRejected('all scalars, const',
    'const C: array[0..1] of TPt = (1, 2); begin end.', Msg);
  AssertRejected('all scalars, named type',
    'type TA = array[0..1] of TPt; const C: TA = (1, 2); begin end.', Msg);
  AssertRejected('all scalars, var',
    'var V: array[0..1] of TPt = (1, 2); begin end.', Msg);
  AssertRejected('before a record',
    'const C: array[0..1] of TPt = (5, (X: 1)); begin end.',
    'follows an element that is not a record');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_ForNonRecord_Rejected;
begin
  AssertRejected('scalar elements',
    'const C: array[0..1] of Int32 = ((X: 1), (X: 2)); begin end.',
    '''Int32'' is not a record');
  AssertRejected('not an array',
    'const C: TPt = ((X: 1), (X: 2)); begin end.', 'static array type');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_Writes_Rejected;
const
  C = 'const C: array[0..1] of TPt = ((X: 1), (X: 2)); ';
begin
  AssertRejected('element field', C + 'begin C[0].X := 2; end.', 'constant');
  AssertRejected('element', C + 'var V: TPt; begin C[1] := V; end.', 'constant');
  AssertRejected('whole',
    'type TA = array[0..1] of TPt; const C: TA = ((X: 1), (X: 2)); ' +
    'var V: TA; begin C := V; end.', 'constant');
  AssertRejected('field as var argument',
    C + 'procedure Bump(var N: Int32); begin end; begin Bump(C[1].X); end.',
    'must be a variable');
  AssertRejected('element as var argument',
    C + 'procedure Bump(var N: TPt); begin end; begin Bump(C[1]); end.',
    'must be a variable');
  AssertRejected('in a routine',
    'procedure Q; ' + C + 'begin C[0].X := 2; end; begin Q(); end.',
    'constant');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_InClassOrRecord_Rejected;
const
  Msg = 'A record constant cannot be declared in a class or record body';
begin
  AssertRejected('class',
    'type TC = class const C: array[0..0] of TPt = ((X: 1)); end; begin end.',
    Msg);
  AssertRejected('record',
    'type TQ = record A: Int32; const C: array of TPt = ((X: 1), (X: 2)); end; ' +
    'begin end.', Msg);
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_InConstExpr_Accepted;
begin
  AssertAccepted('constants and bounds',
    'const C: array[0..1] of TPt = ((X: 1), (X: 2)); R: TPt = (X: 1); ' +
    'N = High(C) + SizeOf(R); K: array[Low(C)..High(C)] of Int32 = (1, 2); ' +
    'var V: array[0..High(C)] of Int32; ' +
    'procedure Q; const M = High(C); L: array of TPt = ((X: 1)); T = High(L); ' +
    'begin WriteLn(M, T); end; ' +
    'begin WriteLn(N, K[1], V[1]); end.');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_UsedBeforeDeclared_Rejected;
begin
  AssertRejected('later constant',
    'const N = High(C); C: array[0..1] of TPt = ((X: 1), (X: 2)); begin end.',
    'Unknown type ''C''');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_ToDynArray;
begin
  AssertAccepted('constant from 0',
    'const C: array[0..1] of TPt = ((X: 1), (X: 2)); ' +
    'var V: array of TPt; begin V := C; end.');
  AssertRejected('constant from 1',
    'const C: array[1..2] of TPt = ((X: 1), (X: 2)); ' +
    'var V: array of TPt; begin V := C; end.', 'index starts at 0');
  AssertRejected('variable',
    'var W: array[0..1] of TPt = ((X: 1), (X: 2)); ' +
    'V: array of TPt; begin V := W; end.', 'index starts at 0');
end;

procedure TRecordConstTests.TestSemantic_ArrayOfRecords_UnknownIndexType_Position;
begin
  { the declarations end with line 13, and the body follows on line 14 }
  AssertRejected('const',
    'const C: array[TNope] of TPt = ((X: 1), (X: 2)); begin end.',
    'Unknown index type ''TNope'' at line 14 col 7');
  AssertRejected('bound of a var',
    'var V: array[0..NOPE] of TPt; begin end.', 'at line 14 col 5');
end;

procedure TRecordConstTests.TestAsm_ArrayOfRecords_Layout;
const
  Src =
    '''
    program X;
    type
      TL = record A: Byte; B: Int32; C: Int16; end;
    const
      C: array[1..3] of TL = ((A: 7; B: -3), (C: 9), (A: 1));
    begin
      WriteLn(C[1].A);
    end.
    ''';
  X86Layout = #9'.byte 7' + #10 + #9'.skip 3' + #10 + #9'.long -3' + #10 +
    #9'.skip 12' + #10 + #9'.word 9' + #10 + #9'.skip 2' + #10 +
    #9'.byte 1' + #10 + #9'.skip 11';
  Arm64Layout = #9'.byte 7' + #10 + #9'.zero 3' + #10 + #9'.word -3' + #10 +
    #9'.zero 12' + #10 + #9'.hword 9' + #10 + #9'.zero 2' + #10 +
    #9'.byte 1' + #10 + #9'.zero 11';
var
  Code: string;
begin
  { 12 bytes an element: A at 0, B at 4, C at 8, two bytes of padding }
  Code := GenAsm(Src, TargetX86_64);
  AssertTrue('x86-64 layout in ' + Code, Pos(X86Layout, Code) >= 0);
  Code := GenAsm(Src, TargetArm64);
  AssertTrue('arm64 layout in ' + Code, Pos(Arm64Layout, Code) >= 0);
end;

procedure TRecordConstTests.TestAsm_FieldsAtTheirOffsets;
const
  Src =
    '''
    program X;
    type
      TL = record A: Byte; B: Int32; C: Int16; D: Int64; end;
    const
      C: TL = (A: 7; B: -3; D: 99);
    begin
      WriteLn(C.A);
    end.
    ''';
  X86Layout = #9'.byte 7' + #10 + #9'.skip 3' + #10 + #9'.long -3' + #10 +
    #9'.skip 8' + #10 + #9'.quad 99';
  Arm64Layout = #9'.byte 7' + #10 + #9'.zero 3' + #10 + #9'.word -3' + #10 +
    #9'.zero 8' + #10 + #9'.quad 99';
var
  Code: string;
begin
  { A at 0, three padding bytes, B at 4, C (omitted) at 8, padding, D at 16 }
  Code := GenAsm(Src, TargetX86_64);
  AssertTrue('x86-64 layout in ' + Code, Pos(X86Layout, Code) >= 0);
  Code := GenAsm(Src, TargetArm64);
  AssertTrue('arm64 layout in ' + Code, Pos(Arm64Layout, Code) >= 0);
end;

initialization
  RegisterTest(TRecordConstTests);

end.
