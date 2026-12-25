{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.constnames;

{ Front-end tests for the names a constant may be written with
  (BUG-20261219-const-qualified-enum-member,
  BUG-20261219-var-array-init-named-elements): a qualified constant or enum
  member (TEnum.Member, TFoo.Max) wherever a constant is expected, a member
  name that two enumerations share where the declared type settles it, and a
  name as an element of an array constant or initialiser. }

interface

uses
  blaise.testing, SysUtils, cp.test.harness;

type
  TConstNameTests = class(TTestCase)
  private
    function ErrorOf(const ADecls: string): string;
    procedure AssertAccepted(const AWhat, ADecls: string);
    procedure AssertRejected(const AWhat, ADecls, AMessage: string);
  published
    procedure TestQualified_Scalar;
    procedure TestQualified_ArrayElement;
    procedure TestQualified_SetMember;
    procedure TestQualified_Bounds;
    procedure TestSubrange_BoundsRejected;
    procedure TestQualified_DefaultValue;
    procedure TestQualified_Rejected;
    procedure TestSharedName_FollowsDeclaredType;
    procedure TestSharedName_NoType_Rejected;
    procedure TestNamedElement_Initialiser;
    procedure TestNamedElement_MemberConstant;
    procedure TestNamedElement_WrongType_Rejected;
    procedure TestNamedElement_Values;
  end;

implementation

const
  Decls =
    '''
    type
      TEn = (eA, eB, dup);
      TOther = (xA, dup, xC);
      TEnSet = set of TEn;
      TFoo = class
      const
        Max = 7;
        Name = 'foo';
        Half = 0.5;
      end;

    ''';

function TConstNameTests.ErrorOf(const ADecls: string): string;
begin
  Result := SemanticError('program T;' + #10 + Decls + ADecls + #10 +
    'begin end.');
end;

procedure TConstNameTests.AssertAccepted(const AWhat, ADecls: string);
begin
  AssertEquals(AWhat, '', Self.ErrorOf(ADecls));
end;

procedure TConstNameTests.AssertRejected(const AWhat, ADecls, AMessage: string);
var
  Msg: string;
begin
  Msg := Self.ErrorOf(ADecls);
  AssertTrue(AWhat + ': ' + Msg, Pos(AMessage, Msg) >= 0);
end;

procedure TConstNameTests.TestQualified_Scalar;
begin
  Self.AssertAccepted('typed', 'const C: TEn = TEn.eB;');
  Self.AssertAccepted('untyped', 'const C = TEn.dup; var E: TEn = C;');
  Self.AssertAccepted('ordinal', 'const C: Int32 = Ord(TEn.eB) + TFoo.Max;');
  Self.AssertAccepted('string', 'const C = TFoo.Name + ''!'';');
  Self.AssertAccepted('float', 'const C: Float64 = TFoo.Half * 2;');
  Self.AssertAccepted('initialiser', 'var E: TEn = TEn.dup;');
end;

procedure TConstNameTests.TestQualified_ArrayElement;
begin
  Self.AssertAccepted('enum',
    'const A: array[0..1] of TEn = (TEn.dup, eA);');
  Self.AssertAccepted('integer',
    'const A: array[0..1] of Int32 = (TFoo.Max, TFoo.Max or 8);');
  Self.AssertAccepted('string',
    'const A: array[0..1] of string = (TFoo.Name, ''x'');');
end;

procedure TConstNameTests.TestQualified_SetMember;
begin
  Self.AssertAccepted('member', 'const S: TEnSet = [TEn.eA, TEn.dup];');
  Self.AssertAccepted('range', 'const S = [TEn.eA..TEn.dup];');
end;

procedure TConstNameTests.TestQualified_Bounds;
begin
  Self.AssertAccepted('array', 'var A: array[TEn.eA..TEn.dup] of Int32;');
  Self.AssertAccepted('array constant',
    'const A: array[TEn.eA..TEn.eB] of Int32 = (1, 2);');
  Self.AssertAccepted('subrange', 'type TS = TEn.eB..TEn.dup; var S: TS = dup;');
  Self.AssertAccepted('shared low bound', 'type TS = dup..xC; var S: TS = xC;');
end;

procedure TConstNameTests.TestSubrange_BoundsRejected;
begin
  Self.AssertAccepted('constants', 'const N = 5; type TS = 0..N; var S: TS = 5;');
  Self.AssertRejected('value outside',
    'const N = 5; type TS = 0..N; var S: TS = 6;', 'valid range is 0..5');
  Self.AssertRejected('descending', 'const N = 5; type TS = N..2; var S: TS;',
    'Subrange ''N..2'' is descending');
  Self.AssertRejected('no constant', 'type TS = 0..Missing; var S: TS;',
    '''Missing'', which is not a constant');
  Self.AssertRejected('Boolean', 'type TS = False..True; var S: TS;',
    'must be integers, or members of one enumeration');
  Self.AssertRejected('member and integer', 'type TS = TEn.eB..9; var S: TS;',
    'must be integers, or members of one enumeration');
  Self.AssertRejected('two enumerations',
    'type TS = TEn.eA..TOther.xA; var S: TS;', 'from different enum types');
end;

procedure TConstNameTests.TestQualified_DefaultValue;
begin
  Self.AssertAccepted('enum',
    'procedure P(E: TEn = TEn.dup); begin end; procedure Q; begin P() end;');
  Self.AssertAccepted('set',
    'procedure P(S: TEnSet = [TEn.dup]); begin end; procedure Q; begin P() end;');
  Self.AssertAccepted('integer',
    'procedure P(I: Int32 = TFoo.Max); begin end; procedure Q; begin P() end;');
  Self.AssertAccepted('negated',
    'procedure P(I: Int32 = -TFoo.Max); begin end; procedure Q; begin P() end;');
end;

procedure TConstNameTests.TestQualified_Rejected;
begin
  Self.AssertRejected('other enumeration', 'const C: TEn = TOther.xA;',
    'expected ''TEn'' but got ''TOther''');
  Self.AssertRejected('element',
    'const A: array[0..0] of TEn = (TOther.xA);',
    'expected ''TEn'' but got ''TOther''');
  Self.AssertRejected('no such member', 'const C: TEn = TEn.xA;',
    'has no member ''xA''');
  Self.AssertRejected('set of another', 'const S: TEnSet = [TOther.xA];',
    '''TOther''');
  Self.AssertRejected('a variable as a default',
    'type TV = class static var V: Int32; end; ' +
    'procedure P(I: Int32 = TV.V); begin end; procedure Q; begin P() end;',
    'Default value');
  Self.AssertRejected('set member of a string',
    'const S = [TFoo.Name];', 'not an ordinal constant');
end;

procedure TConstNameTests.TestSharedName_FollowsDeclaredType;
begin
  Self.AssertAccepted('constant', 'const A: TEn = dup; B: TOther = dup;');
  Self.AssertAccepted('initialiser', 'var A: TEn = dup; B: TOther = dup;');
  Self.AssertAccepted('element',
    'const A: array[0..0] of TEn = (dup); B: array[0..0] of TOther = (dup);');
  Self.AssertAccepted('default value',
    'procedure P(A: TEn = dup; B: TOther = dup); begin end; ' +
    'procedure Q; begin P() end;');
end;

procedure TConstNameTests.TestSharedName_NoType_Rejected;
begin
  Self.AssertRejected('untyped constant', 'const C = dup;', 'ualify');
  Self.AssertRejected('bound', 'var A: array[dup..dup] of Int32;', 'ualify');
end;

procedure TConstNameTests.TestNamedElement_Initialiser;
begin
  Self.AssertAccepted('enum', 'var A: array[0..1] of TEn = (eB, dup);');
  Self.AssertAccepted('Boolean', 'var A: array[0..1] of Boolean = (True, False);');
  Self.AssertAccepted('constant',
    'const K = 3; var A: array[0..1] of Int32 = (K, $10);');
end;

procedure TConstNameTests.TestNamedElement_MemberConstant;
begin
  Self.AssertAccepted('class',
    'type TC = class const M = 3; ' +
    'A: array[0..1] of TEn = (eB, dup); ' +
    'B: array[0..1] of Boolean = (True, False); ' +
    'I: array[0..1] of Int32 = (M, TFoo.Max); end;');
end;

procedure TConstNameTests.TestNamedElement_WrongType_Rejected;
begin
  Self.AssertRejected('initialiser', 'var A: array[0..0] of TEn = (xA);',
    'expected ''TEn'' but got ''TOther''');
  Self.AssertRejected('string for an integer',
    'const K = ''s''; var A: array[0..0] of Int32 = (K);', 'initialiser is incompatible');
  Self.AssertRejected('float for an integer',
    'const K = 1.5; var A: array[0..0] of Int32 = (K);', 'initialiser is incompatible');
  Self.AssertRejected('unknown name', 'var A: array[0..0] of Int32 = (Nix);',
    '''Nix'', which is not a constant');
end;

procedure TConstNameTests.TestNamedElement_Values;
const
  Src =
    '''
    program T;
    type
      TEn = (eA, eB, eC);
    const
      K = 11;
      N = TEn.eC;
    var
      A: array[0..1] of Int32 = (K, $2A);
      E: TEn = N;
    begin
    end.
    ''';
begin
  AssertEquals('elements', '',
    AsmMissing(Src, #9'.long 11'#10#9'.long 42', #9'.word 11'#10#9'.word 42'));
end;

initialization
  RegisterTest(TConstNameTests);

end.
