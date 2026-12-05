{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.promo;

{ Programs whose routines arm64 register promotion keeps in x24-x27
  (docs/arm64-register-promotion-design.adoc), run on every ISA the host
  executes.  The expected output was taken from the compiler before
  promotion existed, so a promoted routine must compute exactly what the
  unpromoted one did. }

interface

uses
  blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EPromoTests = class(TE2ETestCase)
  public
    procedure SetUp; override;
  published
    { Every integer width, signed and unsigned, wrapping at its bounds, with
      Boolean and an enumeration, in loop locals; and a downto loop with a
      narrow local and Inc/Dec. }
    procedure TestRun_PromotedLocals_EveryWidthWraps;
    { Promoted routines calling each other: recursion, mutual recursion, ten
      parameters (two on the stack), Exit from nested loops, and an
      exception raised two frames below a handler, with the handler's and
      the caller's locals intact afterwards. }
    procedure TestRun_PromotedRoutines_CallsRecursionAndExceptions;
    { A promoted comparison called back from the stdlib's sort. }
    procedure TestRun_PromotedComparison_CalledBackBySort;
    { A binary operator's left operand is read before its right one runs,
      even when that is a call writing the left variable through a pointer;
      and leaf operands of every width give the same results as before. }
    procedure TestRun_LeafOperands_KeepOrderAndValues;
  end;

implementation

const
  LE = #10;

procedure TE2EPromoTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-promo');
end;

procedure TE2EPromoTests.TestRun_PromotedLocals_EveryWidthWraps;
const
  Src = '''
    program P;
    type
      TColour = (cRed, cGreen, cBlue);
    function Widths(N: Int): Int64;
    var
      I: Int;
      A8: Int8;
      B8: Byte;
      A16: Int16;
      B16: UInt16;
      A32: Int32;
      B32: UInt32;
      A64: Int64;
      B64: UInt64;
      F: Boolean;
      C: TColour;
    begin
      A8 := 120; B8 := 250; A16 := 32760; B16 := 65530;
      A32 := 2147483640; B32 := 4294967290; A64 := 9223372036854775800; B64 := 18446744073709551610;
      F := False; C := cRed;
      for I := 1 to N do
      begin
        A8 := Int8(A8 + 3); B8 := Byte(B8 + 3); A16 := Int16(A16 + 3); B16 := UInt16(B16 + 3);
        A32 := Int32(A32 + 3); B32 := UInt32(B32 + 3); A64 := A64 + 3; B64 := B64 + 3;
        F := not F;
        if C = cBlue then C := cRed else C := Succ(C);
      end;
      WriteLn(A8, ' ', B8, ' ', A16, ' ', B16);
      WriteLn(A32, ' ', B32);
      WriteLn(A64, ' ', B64);
      WriteLn(F, ' ', Ord(C));
      Result := Int64(A8) + B8 + A16 + B16 + A32 + B32;
    end;
    function Down(N: Int): Int;
    var
      I, S: Int;
      K: Int8;
    begin
      S := 0;
      K := -128;
      for I := N downto 1 do
      begin
        S := S - I;
        K := Int8(K - 1);
        Inc(S, K);
        Dec(S);
      end;
      Result := S;
    end;
    begin
      WriteLn(Widths(5));
      WriteLn(Down(300));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '-121 9 -32761 9' + LE + '-2147483641 9' + LE + '-9223372036854775801 9' + LE + 'True 2' + LE + '-2147516496' + LE + '-40936' + LE, 0);
end;

procedure TE2EPromoTests.TestRun_PromotedRoutines_CallsRecursionAndExceptions;
const
  Src = '''
    program P;
    uses SysUtils;
    function Fib(N: Int): Int;
    var
      A, B: Int;
    begin
      if N < 2 then Exit(N);
      A := Fib(N - 1);
      B := Fib(N - 2);
      Result := A + B;
    end;
    function IsOdd(N: Int): Boolean; forward;
    function IsEven(N: Int): Boolean;
    var
      K, J: Int;
    begin
      K := N;
      J := 0;
      while J < 2 do J := J + 1;
      if K = 0 then Exit(True);
      Result := IsOdd(K - 1);
    end;
    function IsOdd(N: Int): Boolean;
    var
      K, J: Int;
    begin
      K := N;
      J := 0;
      while J < 3 do J := J + 1;
      if K = 0 then Exit(False);
      Result := IsEven(K - 1);
    end;
    function Many(A, B, C, D, E, F, G, H, I, J: Int): Int;
    var
      K, S: Int;
    begin
      S := 0;
      for K := 1 to 3 do
        S := S + A + B + C + D + E + F + G + H + I * K + J * K;
      Result := S;
    end;
    function Find(N, Target: Int): Int;
    var
      I, J: Int;
    begin
      Result := -1;
      for I := 0 to N do
        for J := 0 to N do
          if I * J = Target then
          begin
            Result := I * 1000 + J;
            Exit;
          end;
    end;
    procedure Thrower(N: Int);
    var
      I, S: Int;
    begin
      S := 0;
      for I := 1 to N do
      begin
        S := S + I;
        if S > 20 then
          raise Exception.Create('at ' + IntToStr(S));
      end;
    end;
    procedure Middle(N: Int);
    var
      I, T: Int;
    begin
      T := 0;
      for I := 1 to N do
        T := T + I;
      Thrower(T);
    end;
    procedure Catcher();
    var
      Before, After: Int;
    begin
      Before := 7;
      try
        Middle(4);
      except
        on E: Exception do WriteLn('caught ', E.Message);
      end;
      After := Before * 6;
      WriteLn('locals ', Before, ' ', After);
    end;
    function Outer(N: Int): Int;
    var
      I, S, T: Int;
    begin
      S := 0;
      T := 3;
      for I := 1 to N do
      begin
        Catcher();
        S := S + I * T;
      end;
      Result := S;
    end;
    begin
      WriteLn(Fib(20));
      WriteLn(IsEven(11), ' ', IsOdd(11));
      WriteLn(Many(1, 2, 3, 4, 5, 6, 7, 8, 9, 10));
      WriteLn(Find(50, 391));
      WriteLn(Outer(2));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '6765' + LE + 'False True' + LE + '222' + LE + '17023' + LE + 'caught at 21' + LE + 'locals 7 42' + LE + 'caught at 21' + LE + 'locals 7 42' + LE + '9' + LE, 0);
end;

procedure TE2EPromoTests.TestRun_PromotedComparison_CalledBackBySort;
const
  Src = '''
    program P;
    uses Generics.Collections;
    function Cmp(const A, B: Int): Int;
    var
      D, S: Int;
    begin
      D := (A mod 10) - (B mod 10);
      S := 0;
      while S < 1 do S := S + 1;
      if D = 0 then D := A - B;
      Result := D * S;
    end;
    var
      L: TList<Int>;
      I: Int;
    begin
      L := TList<Int>.Create();
      for I := 1 to 25 do
        L.Add((I * 37) mod 101);
      L.Sort((A, B) -> Int32(Cmp(A, B)));
      for I := 0 to L.Count - 1 do
        Write(L[I], ' ');
      WriteLn();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '10 20 30 40 50 60 70 80 3 13 23 33 43 74 84 94 6 16 37 47 57 67 77 87 97 ' + LE, 0);
end;

procedure TE2EPromoTests.TestRun_LeafOperands_KeepOrderAndValues;
const
  Src = '''
    program P;
    var
      Q: ^Int;
    function G(): Int;
    begin
      Q^ := 100;
      Result := 1;
    end;
    function F(): Int;
    var
      A: Int;
    begin
      A := 5;
      Q := @A;
      Result := A + G();
    end;
    function Mix(N: Int): Int64;
    var
      I: Int;
      S8: Int8;
      U8: UInt8;
      S32: Int32;
      U32: UInt32;
      S: Int64;
    begin
      S8 := -100; U8 := 200; S32 := -2000000000; U32 := 4000000000; S := 0;
      for I := 1 to N do
      begin
        S := S + S8 - U8 + S32 - U32 + I * 4096 - 4095 + (I shl 3) - (S8 * I);
        if S8 < U8 then S := S + 1;
        if S32 > I then S := S - 1;
        if U32 >= S32 then S := S + 2;
        S8 := Int8(S8 - 7);
        U8 := UInt8(U8 + 9);
      end;
      Result := S;
    end;
    begin
      WriteLn(F());
      WriteLn(Mix(40));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '6' + LE + '-239996779061' + LE, 0);
end;

initialization
  RegisterTest(TE2EPromoTests);

end.
