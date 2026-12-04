{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.newdispose;

{ Front-end tests for New(P) and Dispose(P) on a typed pointer.  Run-time
  behaviour -- zeroed allocation, managed fields released -- lives in
  cp.test.e2e.newdispose.pas. }

interface

uses
  blaise.testing, SysUtils, cp.test.harness;

type
  TNewDisposeTests = class(TTestCase)
  private
    procedure AssertAccepted(const AWhat, ABody: string);
    procedure AssertRejected(const AWhat, ABody, AFragment: string);
  published
    procedure TestSemantic_VariableFieldAndVarParam_Accepted;
    procedure TestSemantic_PointerToScalarAndClass_Accepted;
    procedure TestSemantic_UntypedPointer_Rejected;
    procedure TestSemantic_NotAPointer_Rejected;
    procedure TestSemantic_ArgumentCount_Rejected;
    procedure TestSemantic_NewOfNonVariable_Rejected;
    { Dispose of any pointer expression inside a routine; in the main
      program a managed pointee needs a variable }
    procedure TestSemantic_DisposeOfExpression_InRoutine_Accepted;
    procedure TestSemantic_DisposeOfExpression_InMain_Rejected;
    { FPC's function form P := New(PRec) is not supported }
    procedure TestSemantic_FunctionForm_Rejected;
  end;

implementation

const
  Decls =
    '''
    type
      TRec = record S: string; N: Int32; L: array of Int32; end;
      PRec = ^TRec;
      PInt = ^Int32;
      TBox = class F: PRec; end;
      PBox = ^TBox;
    function GetP(): PRec;
    begin
      Result := nil;
    end;
    ''';

function ErrorOf(const ABody: string): string;
begin
  Result := SemanticError('program X;' + LineEnding + Decls + ABody);
end;

procedure TNewDisposeTests.AssertAccepted(const AWhat, ABody: string);
begin
  AssertEquals(AWhat, '', ErrorOf(ABody));
end;

procedure TNewDisposeTests.AssertRejected(const AWhat, ABody, AFragment: string);
var
  Msg: string;
begin
  Msg := ErrorOf(ABody);
  AssertTrue(AWhat + ': expected an error containing "' + AFragment +
    '", got "' + Msg + '"', Pos(AFragment, Msg) >= 0);
end;

procedure TNewDisposeTests.TestSemantic_VariableFieldAndVarParam_Accepted;
begin
  AssertAccepted('forms',
    'procedure Make(var Q: PRec); begin New(Q); Dispose(Q); end; ' +
    'var P: PRec; B: TBox; ' +
    'begin New(P); P^.S := ''a''; Dispose(P); ' +
    'B := TBox.Create(); New(B.F); Dispose(B.F); Make(P); end.');
end;

procedure TNewDisposeTests.TestSemantic_PointerToScalarAndClass_Accepted;
begin
  AssertAccepted('scalar and class',
    'var I: PInt; C: PBox; begin New(I); I^ := 3; Dispose(I); ' +
    'New(C); C^ := TBox.Create(); Dispose(C); end.');
end;

procedure TNewDisposeTests.TestSemantic_UntypedPointer_Rejected;
begin
  AssertRejected('untyped', 'var P: Pointer; begin New(P); end.',
    'typed pointer');
  AssertRejected('untyped dispose', 'var P: Pointer; begin Dispose(P); end.',
    'typed pointer');
end;

procedure TNewDisposeTests.TestSemantic_NotAPointer_Rejected;
begin
  AssertRejected('not a pointer', 'var R: TRec; begin New(R); end.',
    'typed pointer');
end;

procedure TNewDisposeTests.TestSemantic_ArgumentCount_Rejected;
begin
  AssertRejected('two args', 'var P: PRec; begin New(P, 1); end.',
    'exactly 1 argument');
  AssertRejected('no args', 'begin Dispose(); end.', 'exactly 1 argument');
end;

procedure TNewDisposeTests.TestSemantic_NewOfNonVariable_Rejected;
begin
  AssertRejected('call result', 'begin New(GetP()); end.', 'variable');
end;

procedure TNewDisposeTests.TestSemantic_FunctionForm_Rejected;
begin
  AssertRejected('function form', 'var P: PRec; begin P := New(PRec); end.',
    'New');
end;

procedure TNewDisposeTests.TestSemantic_DisposeOfExpression_InRoutine_Accepted;
begin
  AssertAccepted('expression',
    'procedure Q(); var A: array of PRec; begin SetLength(A, 1); ' +
    'New(A[0]); Dispose(PRec(Pointer(A[0]))); Dispose(GetP()); end; ' +
    'begin Q(); end.');
end;

procedure TNewDisposeTests.TestSemantic_DisposeOfExpression_InMain_Rejected;
begin
  AssertRejected('main', 'begin Dispose(GetP()); end.', 'variable');
end;

initialization
  RegisterTest(TNewDisposeTests);

end.
