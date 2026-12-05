{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.arm64promo;

{ arm64 register promotion (docs/arm64-register-promotion-design.adoc):
  which names of a routine the backend chooses for the pool registers, read
  from GArm64PromoTrace while the program's assembly is generated. }

interface

uses
  Classes, SysUtils, blaise.testing, uStrCompat, cp.test.harness,
  blaise.codegen.native.arm64.promo;

type
  TArm64PromoTests = class(TTestCase)
  private
    { The trace line of routine ARoutine when ASrc is compiled for arm64
      (with OPDF debug facts when ADebug), or '' when there is none. }
    function Decision(const ASrc, ARoutine: string; ADebug: Boolean = False): string;
    procedure AssertChosen(const ALine, AName: string);
    procedure AssertNotChosen(const ALine, AName: string);
  published
    { The loop's two sums, its pointer and its counter are the four
      heaviest names: each is chosen. }
    procedure TestLoopScalarsAreChosen;
    { A routine with an exception frame promotes nothing. }
    procedure TestTryRoutineIsExcluded;
    { Debug builds keep every variable in its slot, for pdr. }
    procedure TestDebugBuildIsExcluded;
    { A name whose address is taken stays in its slot; the others are
      still chosen. }
    procedure TestAddressTakenNameIsNotChosen;
    { var and out parameters hold an address, not the value. }
    procedure TestVarParamIsNotChosen;
    { Floating-point and managed locals are not candidates. }
    procedure TestFloatAndStringAreNotChosen;
    { A name used once, outside any loop, gains nothing from a register. }
    procedure TestNameUsedOnceIsNotChosen;
    { A name a nested routine reads lives in its slot. }
    procedure TestNameCapturedByNestedRoutineIsNotChosen;
    { At most four names are chosen, the heaviest. }
    procedure TestAtMostFourHeaviest;
  end;

implementation

const
  SumSrc = '''
    program P;
    function SumBytes(P: ^UInt8; N: Int): UInt32;
    var
      A, B: UInt32;
      I: Int;
    begin
      A := 1;
      B := 0;
      for I := 1 to N do
      begin
        A := A + P^;
        B := B + A;
        P := P + 1;
      end;
      Result := A xor B;
    end;
    var
      D: array of UInt8;
    begin
      SetLength(D, 4);
      WriteLn(SumBytes(@D[0], 4));
    end.
    ''';

function TArm64PromoTests.Decision(const ASrc, ARoutine: string;
  ADebug: Boolean = False): string;
var
  I: Int;
begin
  Result := '';
  GArm64PromoTrace := TStringList.Create();
  try
    if ADebug then
      GenAsmDebug(ASrc, TargetArm64)
    else
      GenAsm(ASrc, TargetArm64);
    for I := 0 to GArm64PromoTrace.Count - 1 do
      if Pos(ARoutine + ':', GArm64PromoTrace.Strings[I]) >= 0 then
        Result := GArm64PromoTrace.Strings[I];
  finally
    GArm64PromoTrace.Free();
    GArm64PromoTrace := nil;
  end;
end;

procedure TArm64PromoTests.AssertChosen(const ALine, AName: string);
begin
  AssertTrue('expected ' + AName + ' to be chosen in [' + ALine + ']',
    Pos(' ' + AName + '=x', ALine) >= 0);
end;

procedure TArm64PromoTests.AssertNotChosen(const ALine, AName: string);
begin
  AssertTrue('expected ' + AName + ' not to be chosen in [' + ALine + ']',
    Pos(' ' + AName + '=x', ALine) < 0);
end;

procedure TArm64PromoTests.TestLoopScalarsAreChosen;
var
  L: string;
begin
  L := Decision(SumSrc, 'SumBytes');
  AssertChosen(L, 'A');
  AssertChosen(L, 'B');
  AssertChosen(L, 'P');
  AssertChosen(L, 'I');
end;

procedure TArm64PromoTests.TestTryRoutineIsExcluded;
const
  Src = '''
    program P;
    function F(N: Int): Int;
    var
      I, S: Int;
    begin
      S := 0;
      try
        for I := 1 to N do
          S := S + I;
      finally
        WriteLn('done');
      end;
      Result := S;
    end;
    begin
      WriteLn(F(10));
    end.
    ''';
begin
  AssertEquals('try routine', 'none (try)', Copy(Decision(Src, 'F'),
    Pos(': ', Decision(Src, 'F')) + 2, 100));
end;

procedure TArm64PromoTests.TestDebugBuildIsExcluded;
var
  L: string;
begin
  L := Decision(SumSrc, 'SumBytes', True);
  AssertTrue('debug build: [' + L + ']', Pos('none (debug)', L) >= 0);
end;

procedure TArm64PromoTests.TestAddressTakenNameIsNotChosen;
const
  Src = '''
    program P;
    procedure Bump(var X: Int);
    begin
      X := X + 1;
    end;
    function F(N: Int): Int;
    var
      I, S, T: Int;
    begin
      S := 0;
      T := 0;
      for I := 1 to N do
      begin
        S := S + I;
        Bump(T);
      end;
      Result := S + T;
    end;
    begin
      WriteLn(F(10));
    end.
    ''';
var
  L: string;
begin
  L := Decision(Src, 'F');
  AssertNotChosen(L, 'T');
  AssertChosen(L, 'S');
  AssertChosen(L, 'I');
end;

procedure TArm64PromoTests.TestVarParamIsNotChosen;
const
  Src = '''
    program P;
    procedure Add(var X: Int; N: Int);
    var
      I: Int;
    begin
      for I := 1 to N do
        X := X + I;
    end;
    var
      V: Int;
    begin
      V := 0;
      Add(V, 10);
      WriteLn(V);
    end.
    ''';
var
  L: string;
begin
  L := Decision(Src, 'Add');
  AssertNotChosen(L, 'X');
  AssertChosen(L, 'I');
end;

procedure TArm64PromoTests.TestFloatAndStringAreNotChosen;
const
  Src = '''
    program P;
    function F(N: Int): Int;
    var
      I: Int;
      D: Float64;
      S: string;
    begin
      D := 0;
      S := '';
      for I := 1 to N do
      begin
        D := D + 1.5;
        S := S + 'x';
      end;
      Result := Length(S) + Trunc(D);
    end;
    begin
      WriteLn(F(10));
    end.
    ''';
var
  L: string;
begin
  L := Decision(Src, 'F');
  AssertNotChosen(L, 'D');
  AssertNotChosen(L, 'S');
  AssertChosen(L, 'I');
end;

procedure TArm64PromoTests.TestNameUsedOnceIsNotChosen;
const
  Src = '''
    program P;
    function F(N: Int): Int;
    var
      I, S, K: Int;
    begin
      K := 7;
      S := 0;
      for I := 1 to N do
        S := S + I;
      Result := S;
    end;
    begin
      WriteLn(F(10));
    end.
    ''';
var
  L: string;
begin
  L := Decision(Src, 'F');
  AssertNotChosen(L, 'K');
  AssertChosen(L, 'S');
end;

procedure TArm64PromoTests.TestNameCapturedByNestedRoutineIsNotChosen;
const
  Src = '''
    program P;
    function F(N: Int): Int;
    var
      I, S, Step: Int;
      procedure Advance();
      begin
        S := S + Step;
      end;
    begin
      S := 0;
      Step := 2;
      for I := 1 to N do
        Advance();
      Result := S;
    end;
    begin
      WriteLn(F(10));
    end.
    ''';
var
  L: string;
begin
  L := Decision(Src, 'F');
  AssertNotChosen(L, 'S');
  AssertNotChosen(L, 'Step');
end;

procedure TArm64PromoTests.TestAtMostFourHeaviest;
const
  Src = '''
    program P;
    function F(N: Int): Int;
    var
      I, A, B, C, D, E: Int;
    begin
      A := 0; B := 0; C := 0; D := 0; E := 0;
      for I := 1 to N do
      begin
        A := A + B + C + D + 1;
        B := B + A + C + D;
        C := C + A + B + D;
        D := D + A + B + C;
        E := E + 1;
      end;
      Result := A + B + C + D + E;
    end;
    begin
      WriteLn(F(10));
    end.
    ''';
var
  L: string;
begin
  L := Decision(Src, 'F');
  { A, B, C and D are each used five times a pass, E twice, I (the
    counter) at most three times: A, B, C and D win. }
  AssertChosen(L, 'A');
  AssertChosen(L, 'B');
  AssertChosen(L, 'C');
  AssertChosen(L, 'D');
  AssertNotChosen(L, 'E');
end;

initialization
  RegisterTest(TArm64PromoTests);

end.
