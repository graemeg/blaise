{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.constparam;

{ E2E tests for the read-only rule of a 'const' parameter
  (docs/adr/0150-const-parameters-are-read-only.adoc,
  BUG-20261217-const-param-assignable): the compiler binary rejects a write
  to a const parameter with the parameter's name and position, and the
  forms that stay legal compile, run and leave the caller's values intact.
  The front-end tests live in cp.test.constparam.pas. }

interface

uses
  classes, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EConstParamTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { the BUG-20261217-const-param-assignable repro no longer compiles }
    procedure TestCompile_AssignToConstString_Rejected;
    { a var argument, Inc and a captured write are rejected too }
    procedure TestCompile_ByRefAndCapturedWrites_Rejected;
    { reads, writes through a const reference, dynamic-array elements and
      a local copy run, and the caller's string survives repeated calls }
    procedure TestRun_AllowedForms_KeepCallerValues;
  end;

implementation

uses
  SysUtils;

procedure TE2EConstParamTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-constparam')
end;

procedure TE2EConstParamTests.TestCompile_AssignToConstString_Rejected;
const
  Src =
    '''
    program P;
    procedure Put(const S: string);
    begin
      S := 'x';
      WriteLn(S);
    end;
    var A: string;
    begin
      A := Copy('abc', 0, 2);
      Put(A); Put(A);
      WriteLn(A);
    end.
    ''';
var
  BinFile, ToolOut: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('assignment to a const parameter is rejected',
    CompileNativeCLI(Src, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('names the parameter: ' + ToolOut,
    Pos('Cannot assign to const parameter ''S''', ToolOut) >= 0);
  AssertTrue('gives the position: ' + ToolOut,
    Pos('line 4 col 3', ToolOut) >= 0);
end;

procedure TE2EConstParamTests.TestCompile_ByRefAndCapturedWrites_Rejected;
const
  SrcVarArg =
    '''
    program P;
    procedure Bump(var N: Int32); begin N := N + 1; end;
    procedure Use(const N: Int32);
    begin
      Bump(N);
    end;
    begin
      Use(1);
    end.
    ''';
  SrcInc =
    '''
    program P;
    type TPt = record X, Y: Int32; end;
    procedure Use(const R: TPt);
    begin
      Inc(R.X);
    end;
    var V: TPt;
    begin
      Use(V);
    end.
    ''';
  SrcCaptured =
    '''
    program P;
    type TProcRef = reference to procedure;
    procedure Use(const S: string);
    var F: TProcRef;
    begin
      F := procedure begin S := 'y'; end;
      F();
    end;
    begin
      Use('x');
    end.
    ''';
var
  BinFile, ToolOut: string;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('var argument rejected',
    CompileNativeCLI(SrcVarArg, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('var argument message: ' + ToolOut,
    Pos('Cannot pass const parameter ''N''', ToolOut) >= 0);
  AssertTrue('Inc of a const record field rejected',
    CompileNativeCLI(SrcInc, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('Inc message: ' + ToolOut,
    Pos('Cannot pass const parameter ''R''', ToolOut) >= 0);
  AssertTrue('captured write rejected',
    CompileNativeCLI(SrcCaptured, False, '', BinFile, ToolOut) <> 0);
  AssertTrue('captured message: ' + ToolOut,
    Pos('Cannot assign to const parameter ''S''', ToolOut) >= 0);
end;

procedure TE2EConstParamTests.TestRun_AllowedForms_KeepCallerValues;
const
  Src =
    '''
    program P;
    type
      TBox = class
        N: Int32;
      end;
      TInts = array of Int32;
      TRec = record
        Tag: string;
        Box: TBox;
        Data: TInts;
      end;
      TProcRef = reference to procedure;

    procedure Bump(var N: Int32);
    begin
      N := N + 1;
    end;

    function Shout(const S: string): string;
    var
      L: string;
    begin
      L := S;
      L := L + '!';
      SetLength(L, Length(L));
      Result := L;
    end;

    procedure Touch(const B: TBox; const A: TInts; const R: TRec);
    var
      F: TProcRef;
    begin
      B.N := B.N + 10;
      Bump(B.N);
      A[0] := A[0] * 2;
      Bump(A[1]);
      R.Box.N := R.Box.N + 100;
      R.Data[0] := 7;
      { a captured const dynamic array and record: the record's fields are
        then read in Touch itself too }
      F := procedure begin WriteLn('len ', Length(A), ' ', A[0], ' ', R.Tag); end;
      F();
      WriteLn('tag ', R.Tag);
    end;

    var
      S: string;
      B: TBox;
      A: TInts;
      R: TRec;
    begin
      S := Copy('abcdef', 0, 3);
      WriteLn(Shout(S));
      WriteLn(Shout(S));
      WriteLn(S);
      B := TBox.Create();
      SetLength(A, 2);
      A[0] := 4;
      A[1] := 5;
      R.Tag := Copy('xyz', 1, 2);
      R.Box := B;
      SetLength(R.Data, 1);
      Touch(B, A, R);
      Touch(B, A, R);
      WriteLn(B.N, ' ', A[0], ' ', A[1], ' ', R.Data[0], ' ', R.Tag);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'abc!' + LineEnding +
    'abc!' + LineEnding +
    'abc' + LineEnding +
    'len 2 8 yz' + LineEnding + 'tag yz' + LineEnding +
    'len 2 16 yz' + LineEnding + 'tag yz' + LineEnding +
    '222 16 7 7 yz' + LineEnding, 0);
end;

initialization
  RegisterTest(TE2EConstParamTests);

end.
