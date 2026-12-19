{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.enumcompat;

{ Front-end tests for the compatibility of enumerations
  (docs/adr/0152-unrelated-enumerations-are-incompatible.adoc,
  BUG-20261218-unrelated-enums-assignable).

  A value of one enumeration is not accepted where another is expected:
  stored, passed, compared, used as a case label or a loop bound, or written
  in a constant.  A subrange shares its enumeration's values, and an
  enumeration and an integer still convert to each other. }

interface

uses
  blaise.testing, SysUtils, cp.test.harness;

type
  TEnumCompatTests = class(TTestCase)
  private
    function ErrorOf(const ADecls, ABody: string): string;
    procedure AssertAccepted(const AWhat, ADecls, ABody: string);
    procedure AssertRejected(const AWhat, ADecls, ABody: string);
  published
    procedure TestAssign_Rejected;
    procedure TestAssign_PartOfVariable_Rejected;
    procedure TestResult_Rejected;
    procedure TestArgument_Rejected;
    procedure TestArgument_Method_Rejected;
    procedure TestOverload_OtherEnumIsNoCandidate;
    procedure TestOverload_FallsBackToInteger;
    procedure TestComparison_Rejected;
    procedure TestCaseLabel_Rejected;
    procedure TestForLoop_Rejected;
    procedure TestForIn_Rejected;
    procedure TestConstant_Rejected;
    procedure TestConstantElement_Rejected;
    procedure TestInitialiser_Rejected;
    procedure TestSetConstant_NamedConstantMember_Rejected;
    { BUG-20261219-static-array-index-type-unchecked }
    procedure TestArrayIndex_Rejected;
    procedure TestArrayIndex_Accepted;
    procedure TestArrayIndex_ArraysStayInterchangeable;
    procedure TestArrayBounds_OfTwoEnums_Rejected;
    procedure TestMessage_NamesBothTypes;
    procedure TestSubrangeAndAlias_Accepted;
    procedure TestInteger_Accepted;
    procedure TestCast_Accepted;
    procedure TestArithmetic_Accepted;
    procedure TestConstants_Accepted;
    procedure TestSharedMemberName_Accepted;
  end;

implementation

const
  Decls =
    '''
    type
      TEn = (eA, eB, eC);
      TOther = (xA, xB);
      TSub = eA..eB;
      TAlias = TEn;
      TRec = record F: TEn; end;
      TEnSet = set of TEn;
      TSubSet = set of TSub;
      TShareA = (zz, dup);
      TShareB = (dup, yy);

    ''';
  Vars =
    '''

    var
      E: TEn; O: TOther; S: TSub; L: TAlias; R: TRec; I: Int32; B: Boolean;
      A: array[0..1] of TEn; D: array of TEn; DX: array of TOther;
      P: ^TEn; SX: set of TOther; SE: TEnSet;
      SA: TShareA; SB: TShareB;
    begin

    ''';

function TEnumCompatTests.ErrorOf(const ADecls, ABody: string): string;
begin
  Result := SemanticError('program T;' + #10 + Decls + ADecls + Vars + ABody +
    #10 + 'end.');
end;

procedure TEnumCompatTests.AssertAccepted(const AWhat, ADecls, ABody: string);
begin
  AssertEquals(AWhat, '', Self.ErrorOf(ADecls, ABody));
end;

procedure TEnumCompatTests.AssertRejected(const AWhat, ADecls, ABody: string);
var
  Msg: string;
begin
  Msg := Self.ErrorOf(ADecls, ABody);
  AssertTrue(AWhat + ': ' + Msg, Pos('''TOther''', Msg) >= 0);
end;

procedure TEnumCompatTests.TestAssign_Rejected;
begin
  Self.AssertRejected('member', '', 'E := xB;');
  Self.AssertRejected('variable', '', 'E := O;');
  Self.AssertRejected('to a subrange', '', 'S := O;');
end;

procedure TEnumCompatTests.TestAssign_PartOfVariable_Rejected;
begin
  Self.AssertRejected('record field', '', 'R.F := O;');
  Self.AssertRejected('static array element', '', 'A[0] := O;');
  Self.AssertRejected('dynamic array element', '', 'D[0] := O;');
  Self.AssertRejected('array literal', '', 'D := [xA];');
  Self.AssertRejected('through a pointer', '', 'P^ := O;');
end;

procedure TEnumCompatTests.TestResult_Rejected;
begin
  Self.AssertRejected('Result', 'function F: TEn; begin Result := xB; end;',
    'E := F();');
  Self.AssertRejected('Exit', 'function F: TEn; begin Exit(xB); end;',
    'E := F();');
end;

procedure TEnumCompatTests.TestArgument_Rejected;
begin
  Self.AssertRejected('value', 'procedure F(X: TEn); begin end;', 'F(O);');
  Self.AssertRejected('member', 'procedure F(X: TEn); begin end;', 'F(xB);');
  Self.AssertRejected('const', 'procedure F(const X: TEn); begin end;',
    'F(O);');
  Self.AssertRejected('var', 'procedure F(var X: TEn); begin end;', 'F(O);');
  Self.AssertRejected('out', 'procedure F(out X: TEn); begin end;', 'F(O);');
  Self.AssertRejected('default', 'procedure F(X: TEn = xB); begin end;',
    'F();');
end;

procedure TEnumCompatTests.TestArgument_Method_Rejected;
const
  C =
    '''
    type TC = class
      constructor Create(X: TEn);
      procedure M(X: TEn);
    end;
    constructor TC.Create(X: TEn); begin end;
    procedure TC.M(X: TEn); begin end;
    var Obj: TC;

    ''';
begin
  Self.AssertRejected('constructor', C, 'Obj := TC.Create(O);');
  Self.AssertRejected('method', C, 'Obj.M(O);');
end;

procedure TEnumCompatTests.TestOverload_OtherEnumIsNoCandidate;
var
  Msg: string;
begin
  Msg := Self.ErrorOf('procedure F(X: TEn); overload; begin end;' + #10 +
    'procedure F(X: string); overload; begin end;', 'F(O);');
  AssertTrue(Msg, Pos('No matching overload', Msg) >= 0);
end;

procedure TEnumCompatTests.TestOverload_FallsBackToInteger;
begin
  Self.AssertAccepted('the integer overload is the only match',
    'procedure F(X: TEn); overload; begin end;' + #10 +
    'procedure F(X: Int32); overload; begin end;', 'F(O);');
end;

procedure TEnumCompatTests.TestComparison_Rejected;
begin
  Self.AssertRejected('=', '', 'B := E = O;');
  Self.AssertRejected('<>', '', 'B := E <> xA;');
  Self.AssertRejected('<', '', 'B := E < O;');
  Self.AssertRejected('subrange', '', 'B := S = O;');
end;

procedure TEnumCompatTests.TestCaseLabel_Rejected;
begin
  Self.AssertRejected('label', '', 'case E of xA: I := 1; end;');
  Self.AssertRejected('range', '', 'case E of xA..xB: I := 1; end;');
end;

procedure TEnumCompatTests.TestForLoop_Rejected;
begin
  Self.AssertRejected('both bounds', '', 'for E := xA to xB do I := 1;');
  Self.AssertRejected('one bound', '', 'for E := eA to xB do I := 1;');
end;

procedure TEnumCompatTests.TestForIn_Rejected;
begin
  Self.AssertRejected('set', '', 'for E in SX do I := 1;');
  Self.AssertRejected('dynamic array', '', 'for E in DX do I := 1;');
end;

procedure TEnumCompatTests.TestConstant_Rejected;
begin
  Self.AssertRejected('member', 'const C: TEn = xB;', 'E := C;');
  Self.AssertRejected('named constant', 'const K = xA; C: TEn = K;',
    'E := C;');
  Self.AssertRejected('High', 'const C: TEn = High(TOther);', 'E := C;');
  Self.AssertRejected('member const',
    'type TC = class const C: TEn = xB; end;', 'E := TC.C;');
end;

procedure TEnumCompatTests.TestConstantElement_Rejected;
begin
  Self.AssertRejected('array', 'const C: array[0..1] of TEn = (eA, xB);',
    'E := C[0];');
  Self.AssertRejected('array, named constant',
    'const K = xA; C: array[0..1] of TEn = (eA, K);', 'E := C[0];');
  Self.AssertRejected('record', 'const C: TRec = (F: xB);', 'E := C.F;');
end;

procedure TEnumCompatTests.TestInitialiser_Rejected;
begin
  Self.AssertRejected('variable', 'var G: TEn = xB;', 'E := G;');
end;

procedure TEnumCompatTests.TestSetConstant_NamedConstantMember_Rejected;
begin
  Self.AssertRejected('written type', 'const K = xA; C: TEnSet = [K];',
    'B := eA in C;');
  Self.AssertRejected('inferred type', 'const K = xA; C = [eA, K];',
    'B := eA in C;');
end;

const
  ArrayDecls =
    '''
    type
      TIx = array[TEn] of Int32;
      TIxO = array[TOther] of Int32;
      TIxD = array[TShareA] of Int32;
      TPlain = array[0..2] of Int32;
      TGrid = array[TEn, TOther] of Int32;
      THold = record F: array[TSub] of Int32; G: TGrid; end;
      TCls = class
      const
        CA: array[TEn] of Int32 = (1, 2, 3);
      public
        F: TIx;
        static var SV: array[eA..eC] of Int32;
        function GetP: TIx;
        procedure Go;
        property P: TIx read GetP;
        property PF: TIx read F write F;
      end;
    const
      KA: array[TEn] of Int32 = (1, 2, 3);
      KM: array[TEn, 0..1] of Int32 = ((1, 2), (3, 4), (5, 6));
      KR: array[TEn.eA..TEn.eB] of Int32 = (1, 2);
    var
      X: TIx; XO: TIxO; XD: TIxD; XP: TPlain; H: THold; C: TCls; Q: ^TIx;
      XD2: array of TIx; XN: array[0..1] of TIx;
    function TCls.GetP: TIx; begin Result := F end;
    function Ret: TIx; begin Result := X end;

    ''';
  MethodStart = 'procedure TCls.Go; begin ';
  MethodEnd = ' end;';

procedure TEnumCompatTests.TestArrayIndex_Rejected;

  procedure Check(const AAccess: string; AWritable: Boolean);
  var
    Msg: string;
  begin
    Msg := Self.ErrorOf(ArrayDecls + MethodStart + MethodEnd,
      'I := ' + AAccess + ';');
    AssertTrue(AAccess + ': ' + Msg,
      Pos('Type mismatch in array index: expected ''TEn''', Msg) >= 0);
    if not AWritable then Exit;
    Msg := Self.ErrorOf(ArrayDecls + MethodStart + MethodEnd,
      AAccess + ' := I;');
    AssertTrue(AAccess + ' := : ' + Msg,
      Pos('Type mismatch in array index: expected ''TEn''', Msg) >= 0);
  end;

  procedure CheckMethod(const AStatement: string);
  var
    Msg: string;
  begin
    Msg := Self.ErrorOf(ArrayDecls + MethodStart + AStatement + MethodEnd, '');
    AssertTrue(AStatement + ': ' + Msg,
      Pos('Type mismatch in array index: expected ''TEn''', Msg) >= 0);
  end;

begin
  Check('X[O]', True);
  Check('X[xA]', True);
  Check('H.F[O]', True);
  Check('H.G[O, O]', True);
  Check('H.G[O][O]', True);
  Check('C.F[O]', True);
  Check('C.PF[O]', True);
  Check('C.P[O]', False);
  Check('TCls.SV[O]', True);
  Check('Q^[O]', True);
  Check('XD2[0][O]', True);
  Check('XN[1][O]', True);
  Check('C.CA[O]', False);
  Check('TCls.CA[O]', False);
  Check('KA[O]', False);
  Check('KM[O, 1]', False);
  Check('KR[O]', False);
  Check('Ret()[O]', False);
  Check('X[B]', False);
  CheckMethod('F[xA] := 1;');
  CheckMethod('SV[xA] := F[eA];');
  CheckMethod('SV[eA] := CA[xA];');
end;

procedure TEnumCompatTests.TestArrayIndex_Accepted;
begin
  Self.AssertAccepted('value, subrange, integer, member',
    ArrayDecls + MethodStart + 'F[eB] := CA[eA] + SV[eC];' + MethodEnd,
    'X[E] := X[S] + X[I] + X[eA] + X[TEn.eB] + X[0] + X[L] + H.G[E, O];');
  Self.AssertAccepted('shared member name',
    ArrayDecls + MethodStart + MethodEnd, 'XD[dup] := XD[zz] + XD[dup];');
  Self.AssertAccepted('an integer range takes any enumeration',
    ArrayDecls + MethodStart + MethodEnd, 'XP[E] := XP[O] + KM[E, I];');
end;

procedure TEnumCompatTests.TestArrayIndex_ArraysStayInterchangeable;
begin
  Self.AssertAccepted('assignment and argument',
    ArrayDecls + MethodStart + MethodEnd +
    'procedure V(var A: TPlain); begin end;' +
    'procedure K(const A: array of TPlain); begin end;',
    'X := XP; XP := X; XN[0] := XP; XD2 := nil; V(X); K(XN); K(XD2); ' +
    'Q := @X; C.PF := XP;');
end;

procedure TEnumCompatTests.TestArrayBounds_OfTwoEnums_Rejected;
begin
  Self.AssertRejected('variable', 'type TX = array[eA..xB] of Int32;', '');
  Self.AssertRejected('constant',
    'const CX: array[eA..TOther.xB] of Int32 = (1, 2);', '');
end;

procedure TEnumCompatTests.TestMessage_NamesBothTypes;
var
  Msg: string;
begin
  Msg := Self.ErrorOf('', 'E := O;');
  AssertTrue(Msg, Pos('Type mismatch in assignment: expected ''TEn'' but ' +
    'got ''TOther''', Msg) >= 0);
end;

procedure TEnumCompatTests.TestSubrangeAndAlias_Accepted;
begin
  Self.AssertAccepted('assignment', '', 'S := E; E := S; L := E; E := L;');
  Self.AssertAccepted('comparison', '', 'B := S = E; B := L = S;');
  Self.AssertAccepted('argument',
    'procedure F(X: TEn); begin end; procedure G(X: TSub); begin end;',
    'F(S); F(L); G(E); G(eA);');
  Self.AssertAccepted('for-in', '', 'for S in SE do I := 1;');
end;

procedure TEnumCompatTests.TestInteger_Accepted;
begin
  Self.AssertAccepted('both ways', '',
    'E := 1; I := E; B := E = 1; B := I = E; for I in SE do B := True;');
end;

procedure TEnumCompatTests.TestCast_Accepted;
begin
  Self.AssertAccepted('casts and Ord', '',
    'E := TEn(O); E := TEn(Ord(O)); B := Ord(E) = Ord(O);');
end;

procedure TEnumCompatTests.TestArithmetic_Accepted;
begin
  Self.AssertAccepted('ordinals', '', 'I := E + O; I := E or O;');
end;

procedure TEnumCompatTests.TestConstants_Accepted;
begin
  Self.AssertAccepted('scalar',
    'const K = eB; C1: TEn = K; C2: TSub = K; C3: TEn = High(TSub); ' +
    'C4: TEn = TEn(1); C5: TEn = 1; C6: Int32 = eB;', 'E := C1;');
  Self.AssertAccepted('array',
    'const K = eB; C: array[0..1] of TEn = (K, eA);', 'E := C[0];');
  Self.AssertAccepted('set', 'const K = eA; KI = 1; C1: TEnSet = [K, eB]; ' +
    'C2: TSubSet = [K..eB]; C3 = [K, eC]; C4: TEnSet = [KI];',
    'B := eA in C3;');
end;

procedure TEnumCompatTests.TestSharedMemberName_Accepted;
begin
  Self.AssertAccepted('the expected type chooses',
    'procedure F(X: TShareA); begin end; ' +
    'procedure G(X: TShareB); begin end;',
    'SA := dup; SB := dup; F(dup); G(dup); ' +
    'case SA of dup: I := 1; end; case SB of dup: I := 1; end; ' +
    'for SA := zz to dup do I := 1; for SB := dup to yy do I := 1;');
end;

initialization
  RegisterTest(TEnumCompatTests);

end.
