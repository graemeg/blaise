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
    { A counted loop's counter after it ends, its counter and bound in
      registers: End + 1 after a completed loop (wrapped to the counter's
      type), the value it broke at, Start for an empty range, End - 1 after
      downto; and arithmetic written straight into promoted variables of
      every integer width. }
    procedure TestRun_CounterAfterLoop_AndArithmeticIntoRegisters;
    { Promoted typed pointers stepped by an add into their own register
      advance by their element size (8 for ^Int64, 2 for ^UInt16) and load
      through it. }
    procedure TestRun_PromotedTypedPointers_StepByElementSize;
    { GH #280: a scalar whose address is taken stays in memory however the
      address is taken -- @Result and @Param in an inlined routine, @X in the
      arguments of an inherited call and of a call through a returned routine
      pointer, @X below a field store.  x86-64 chose a register for it and
      stopped: "register promotion: address taken of promoted register". }
    procedure TestRun_AddressTakenEveryWay_StaysInMemory;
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

procedure TE2EPromoTests.TestRun_CounterAfterLoop_AndArithmeticIntoRegisters;
const
  Src = '''
    program P;
    function Completed(N: Int): Int;
    var
      I, S: Int;
    begin
      S := 0;
      for I := 1 to N do
        S := S + I;
      Result := I * 1000 + S;
    end;
    function ByteToTop(): Int;
    var
      B: Byte;
      C: Int;
    begin
      C := 0;
      for B := 250 to 255 do
        C := C + B;
      Result := B * 10000 + C;
    end;
    function Broken(N: Int): Int;
    var
      I, S: Int;
    begin
      S := 0;
      for I := 1 to N do
      begin
        S := S + I;
        if S > 20 then
          Break;
      end;
      Result := I * 1000 + S;
    end;
    function Empty(N: Int): Int;
    var
      I, S: Int;
    begin
      S := 7;
      I := 99;
      for I := 5 to N do
        S := S + I;
      Result := I * 1000 + S;
    end;
    function Down(N: Int): Int;
    var
      I, S: Int;
    begin
      S := 0;
      for I := N downto 3 do
        S := S + I * 2;
      Result := I * 1000 + S;
    end;
    function Int8Down(): Int;
    var
      K: Int8;
      S: Int;
    begin
      S := 0;
      for K := -126 downto -128 do
        S := S + K;
      Result := K * 1000 + S;
    end;
    function Arith(N: Int): Int64;
    var
      I: Int;
      S8: Int8;
      U8: UInt8;
      S16: Int16;
      U16: UInt16;
      S32: Int32;
      U32: UInt32;
      S64: Int64;
      U64: UInt64;
    begin
      S8 := 1; U8 := 1; S16 := 1; U16 := 1; S32 := 1; U32 := 1; S64 := 1; U64 := 1;
      for I := 1 to N do
      begin
        S8 := S8 * 3 + I; U8 := U8 * 5 - I; S16 := (S16 xor I) * 7;
        U16 := (U16 or I) * 9 - 3; S32 := S32 * 31 + (I and 5); U32 := U32 * 33 - I;
        S64 := S64 * 3 - I; U64 := U64 * 5 + (U64 and 255);
        S8 := S8 - U8; S32 := S32 xor S16;
      end;
      WriteLn(S8, ' ', U8, ' ', S16, ' ', U16);
      WriteLn(S32, ' ', U32, ' ', S64, ' ', U64);
      Result := S8 + U8 + S16 + U16 + S32 + U32;
    end;
    begin
      WriteLn(Completed(6));
      WriteLn(ByteToTop());
      WriteLn(Broken(10));
      WriteLn(Empty(3));
      WriteLn(Down(6));
      WriteLn(Int8Down());
      WriteLn(Arith(37));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '7021' + LE + '1515' + LE + '6021' + LE + '5007' + LE + '2036' + LE + '126619' + LE + '-22 54 -7196 18146' + LE + '-199518204 160886626 112570976472749360 2868254668721675008' + LE + '-38620596' + LE, 0);
end;

procedure TE2EPromoTests.TestRun_PromotedTypedPointers_StepByElementSize;
const
  Src = '''
    program P;
    function Walk64(Q: ^Int64; N: Int): Int64;
    var
      I: Int;
      S: Int64;
    begin
      S := 0;
      for I := 1 to N do
      begin
        S := S * 3 + Q^;
        Q := Q + 1;
      end;
      Result := S;
    end;
    function Walk16(W: ^UInt16; N: Int): Int;
    var
      I, S: Int;
    begin
      S := 0;
      for I := 1 to N do
      begin
        S := S * 7 + W^;
        W := W + 2;
        W := W - 1;
      end;
      Result := S;
    end;
    var
      A: array[0..7] of Int64;
      H: array[0..7] of UInt16;
      I: Int;
    begin
      for I := 0 to 7 do begin A[I] := I * 100 - 250; H[I] := UInt16(I * 9000 + 11); end;
      WriteLn(Walk64(@A[0], 8));
      WriteLn(Walk16(@H[0], 8));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '-656400' + LE + '1451756800' + LE, 0);
end;

procedure TE2EPromoTests.TestRun_AddressTakenEveryWay_StaysInMemory;
const
  Src = '''
    program promo;
    type
      TP = function(P: Pointer; V: Int): Int;
      TB = class
        function G(P: Pointer; V: Int): Int; virtual;
        function N: TP;
      end;
      TD = class(TB)
        function G(P: Pointer; V: Int): Int; override;
      end;
      TR = record A: Int; end;
      PR = ^TR;
      PInt = ^Int;
    procedure Nop; begin end;
    function Put(P: Pointer; V: Int): Int;
    begin PInt(P)^ := V; Nop(); Result := V; end;
    function RP(P: PR; V: Int): PR;
    begin P^.A := V; Nop(); Result := P; end;
    function TB.G(P: Pointer; V: Int): Int; begin Result := Put(P, V + 1); end;
    function TB.N: TP; begin Result := @Put; end;
    function TD.G(P: Pointer; V: Int): Int;
    var x: Int;
    begin
      x := 1; x := x + 1; x := x + V;
      Result := inherited G(@x, 41);
      Result := Result + x; x := x + Result; Result := Result + x;
    end;
    function Ind(B: TB): Int;
    var x: Int;
    begin
      x := 1; x := x + 1;
      Result := B.N()(@X, 5) + x; x := x + Result; Result := Result + x;
    end;
    function Cs(Q: Int): Int;
    var X: Int;
    begin
      X := 1; X := X + Q;
      Result := Put(@x, 5) + X; X := X + Result; Result := Result + X;
    end;
    function Fa(Q: Int): Int;
    var X: Int;
    begin
      X := 1; X := X + Q;
      RP(PR(@X), 4)^.A := 9; Result := X; X := X + Result; Result := Result + X;
    end;
    function StInd(B: TB): Int;
    var X: Int; F: TP;
    begin
      F := B.N();
      X := 1; X := X + 1;
      F(@X, 5); Result := X; X := X + Result; Result := Result + X;
    end;
    function Par(X: Int): Int;
    begin
      X := X + 1;
      Put(@X, 7); Result := X; X := X + Result; Result := Result + X;
    end;
    procedure Vp(var V: Int); begin V := V + 1; end;
    function InlVar(X: Int): Int;
    begin
      Vp(X); Vp(X); Result := X; X := X + Result; Result := Result + X;
    end;
    function InlAddr(X: Int): Int; begin Put(@X, 3); Result := X; end;
    function InlRes(X: Int): Int; begin Result := 0; Put(@Result, X); end;
    function Use(N: Int): Int;
    var I: Int;
    begin
      Result := 0;
      for I := 0 to N do Result := Result + InlAddr(I) + InlRes(I);
    end;
    var D: TD; B: TB;
    begin
      D := TD.Create(); B := TB.Create();
      WriteLn(D.G(nil, 3), ' ', Ind(B), ' ', Cs(1), ' ', Fa(1), ' ', StInd(B), ' ', Par(1), ' ', InlVar(1), ' ', Use(5));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, '210 25 25 27 15 21 9 33' + LE, 0);
end;

initialization
  RegisterTest(TE2EPromoTests);

end.
