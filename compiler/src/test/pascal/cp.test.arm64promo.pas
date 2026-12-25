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
    { The arm64 assembly of routine ASym (its label line to its ret). }
    function RoutineAsm(const ASrc, ASym: string): string;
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
    { A name stored once and read once outside a loop saves two memory
      accesses, which the pool register's save and restore cost again. }
    procedure TestNameOfWeightTwoIsNotChosen;
    { A promoted narrow parameter is extended to its width and sign before
      it moves into its pool register, as before its slot store: Int32 from
      x0, Byte from x0, Int8 from the stack. }
    procedure TestPromotedInt32ParamSignExtended;
    procedure TestPromotedByteParamZeroExtended;
    procedure TestPromotedInt8StackParamSignExtended;
    { A name a nested routine reads lives in its slot. }
    procedure TestNameCapturedByNestedRoutineIsNotChosen;
    { A nested routine chooses for itself and leaves the enclosing routine its
      choice, also where both name a variable alike. }
    procedure TestNestedAndEnclosingRoutineChooseApart;
    { A routine emitted again for its registers does not emit those nested in
      it again: each is chosen for once, however deep
      (BUG-20261224-arm64-nested-reemission). }
    procedure TestNestedRoutineEmittedOnce;
    { At most five names are chosen, the heaviest. }
    procedure TestAtMostFiveHeaviest;
    { A counted loop's bound is a candidate like a local. }
    procedure TestForBoundIsChosen;
    { Promoted, SumBytes's loop keeps its sums, pointer, counter and bound
      in pool registers: it touches no frame slot. }
    procedure TestPromotedLoopHasNoSlotAccess;
    { Each pool register a routine uses is saved before its body and
      restored before it returns. }
    procedure TestPoolRegistersSavedAndRestored;
    { An unpromoted routine (it has a try) names no pool register. }
    procedure TestUnpromotedRoutineUsesNoPoolRegister;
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

function TArm64PromoTests.RoutineAsm(const ASrc, ASym: string): string;
var
  Lines: TStringList;
  I: Int;
  Inside: Boolean;
begin
  Result := '';
  Lines := TStringList.Create();
  try
    Lines.Text := GenAsm(ASrc, TargetArm64);
    Inside := False;
    for I := 0 to Lines.Count - 1 do
    begin
      if Lines.Strings[I] = ASym + ':' then
        Inside := True;
      if Inside then
      begin
        Result := Result + Lines.Strings[I] + #10;
        if Trim(Lines.Strings[I]) = 'ret' then
          Exit;
      end;
    end;
  finally
    Lines.Free();
  end;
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

procedure TArm64PromoTests.TestNameOfWeightTwoIsNotChosen;
const
  Src = '''
    program P;
    function Add2(A, B: Int): Int;
    var
      T: Int;
    begin
      T := A + B;
      Result := T;
    end;
    begin
      WriteLn(Add2(1, 2));
    end.
    ''';
begin
  AssertEquals('weight two', 'none (no candidates)', Copy(Decision(Src, 'Add2'),
    Pos(': ', Decision(Src, 'Add2')) + 2, 100));
end;

procedure TArm64PromoTests.TestPromotedInt32ParamSignExtended;
const
  Src = 'program P; procedure Q(X: Int32); begin WriteLn(X + X) end; ' +
    'begin Q(1) end.';
begin
  AssertTrue('Int32 extended before the move',
    Pos(#9'sxtw x0, w0'#10#9'mov x24, x0', RoutineAsm(Src, '_Q')) >= 0);
end;

procedure TArm64PromoTests.TestPromotedByteParamZeroExtended;
const
  Src = 'program P; procedure Q(X: Byte); begin WriteLn(X + X) end; ' +
    'begin Q(1) end.';
begin
  AssertTrue('Byte extended before the move',
    Pos(#9'lsl x0, x0, #56'#10#9'lsr x0, x0, #56'#10#9'mov x24, x0',
      RoutineAsm(Src, '_Q')) >= 0);
end;

procedure TArm64PromoTests.TestPromotedInt8StackParamSignExtended;
const
  Src = 'program P; ' +
    'procedure Q(A, B, C, D, E, F, G, H: Int64; X: Int8); ' +
    'begin WriteLn(X + X) end; ' +
    'begin Q(0, 0, 0, 0, 0, 0, 0, 0, -1) end.';
begin
  AssertTrue('Int8 from the stack extended before the move',
    Pos(#9'lsl x9, x9, #56'#10#9'asr x9, x9, #56'#10#9'mov x24, x9',
      RoutineAsm(Src, '_Q')) >= 0);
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

procedure TArm64PromoTests.TestAtMostFiveHeaviest;
const
  Src = '''
    program P;
    function F(N: Int): Int;
    var
      A, B, C, D, E, G: Int;
    begin
      A := 0; B := 0; C := 0; D := 0; E := 0; G := 0;
      while N > 0 do
      begin
        A := A + B + C + D + E + 1;
        B := B + A + C + D + E;
        C := C + A + B + D + E;
        D := D + A + B + C + E;
        E := E + A + B + C + D;
        G := G + 1;
        N := N - 1;
      end;
      Result := A + B + C + D + E + G;
    end;
    begin
      WriteLn(F(10));
    end.
    ''';
var
  L: string;
begin
  L := Decision(Src, 'F');
  { A, B, C, D and E are each used six times a pass, G twice, N three
    times: the five win. }
  AssertChosen(L, 'A');
  AssertChosen(L, 'B');
  AssertChosen(L, 'C');
  AssertChosen(L, 'D');
  AssertChosen(L, 'E');
  AssertNotChosen(L, 'G');
  AssertNotChosen(L, 'N');
end;

procedure TArm64PromoTests.TestForBoundIsChosen;
begin
  AssertChosen(Decision(SumSrc, 'SumBytes'), '__for_end.n0');
end;

procedure TArm64PromoTests.TestPromotedLoopHasNoSlotAccess;
var
  Code, Loop: string;
  A, B: Int;
begin
  Code := RoutineAsm(SumSrc, '_SumBytes');
  AssertTrue('SumBytes found', Code <> '');
  A := Pos('Lfor', Code);
  AssertTrue('loop label', A >= 0);
  B := Pos('b Lfor', Code);
  AssertTrue('loop branch', B > A);
  Loop := Copy(Code, A, B - A);
  AssertTrue('the loop uses a pool register: ' + Loop, Pos('x24', Loop) >= 0);
  AssertTrue('the loop touches no frame slot: ' + Loop, Pos('x29', Loop) < 0);
end;

procedure TArm64PromoTests.TestPoolRegistersSavedAndRestored;
var
  Code: string;
  R: Int;
begin
  Code := RoutineAsm(SumSrc, '_SumBytes');
  for R := 24 to 28 do
  begin
    { stur near x29, or str through x9 in a frame larger than 256 bytes }
    AssertTrue(Format('x%d saved: %s', [R, Code]),
      (Pos(Format('stur x%d, [x29, #-', [R]), Code) >= 0) or
      (Pos(Format('str x%d, [x9]', [R]), Code) >= 0));
    AssertTrue(Format('x%d restored: %s', [R, Code]),
      (Pos(Format('ldur x%d, [x29, #-', [R]), Code) >= 0) or
      (Pos(Format('ldr x%d, [x9]', [R]), Code) >= 0));
  end;
end;

procedure TArm64PromoTests.TestUnpromotedRoutineUsesNoPoolRegister;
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
var
  Code: string;
  R: Int;
begin
  Code := RoutineAsm(Src, '_F');
  AssertTrue('F found', Code <> '');
  for R := 24 to 28 do
    AssertTrue(Format('x%d unused: %s', [R, Code]), Pos(Format('x%d', [R]), Code) < 0);
end;

procedure TArm64PromoTests.TestNestedAndEnclosingRoutineChooseApart;
const
  Src = '''
    program P;
    function Outer(N: Int): Int;
    var
      I, Sum, Kept: Int;
      function Inner(M: Int): Int;
      var
        I, Kept, Sum: Int;
        A: ^Int;
      begin
        Sum := 0;
        Kept := 0;
        A := @Sum;
        for I := 1 to M do
        begin
          A^ := A^ + I;
          Kept := Kept + I;
        end;
        Result := Kept + Sum;
      end;
    var
      B: ^Int;
    begin
      Sum := 0;
      Kept := 0;
      B := @Kept;
      for I := 1 to N do
      begin
        Sum := Sum + Inner(I);
        B^ := B^ + Sum;
      end;
      Result := Sum + Kept;
    end;
    begin
      WriteLn(Outer(10));
    end.
    ''';
var
  L: string;
begin
  L := Decision(Src, 'Outer');
  AssertChosen(L, 'I');
  AssertChosen(L, 'Sum');
  AssertNotChosen(L, 'Kept');
  L := Decision(Src, 'Inner');
  AssertChosen(L, 'I');
  AssertChosen(L, 'Kept');
  AssertNotChosen(L, 'Sum');
  { the nested routine is emitted again with each pass over the enclosing
    one: the last must keep its registers too }
  L := RoutineAsm(Src, '_Outer..Inner');
  AssertTrue('Inner uses pool registers: ' + L,
    (Pos('x27', L) >= 0) and (Pos('x28', L) >= 0));
end;

procedure TArm64PromoTests.TestNestedRoutineEmittedOnce;
const
  Depth = 6;
var
  Src, Code: string;
  I, Lines, P: Int;
begin
  { L0 holds L1 holds L2 ...; every one has a loop worth registers }
  Src := '';
  for I := Depth - 1 downto 0 do
    Src := Format('function L%d(N: Int): Int; var I, S: Int; %s begin ' +
      'S := 0; for I := 1 to N do S := S + I; Result := S; end; ', [I, Src]);
  Src := 'program P; ' + Src + ' begin WriteLn(L0(3)); end.';
  GArm64PromoTrace := TStringList.Create();
  try
    Code := GenAsm(Src, TargetArm64);
    Lines := 0;
    for I := 0 to GArm64PromoTrace.Count - 1 do
      if Pos('L0', GArm64PromoTrace.Strings[I]) >= 0 then
        Lines := Lines + 1;
  finally
    GArm64PromoTrace.Free();
    GArm64PromoTrace := nil;
  end;
  AssertEquals('choices made', Depth, Lines);
  P := Pos('_L0..L1..L2..L3..L4..L5:', Code);
  AssertTrue('the innermost is defined', P >= 0);
  AssertTrue('and once', PosEx('_L0..L1..L2..L3..L4..L5:', Code, P + 1) < 0);
end;

initialization
  RegisterTest(TArm64PromoTests);

end.
