{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.staticbounds;

{ Static-array and open-array indices are bounds-checked at run time, in
  every build (ADR-0144), as dynamic-array indices are (ADR-0134,
  cp.test.e2e.dynbounds).  A static array's index is checked against its
  declared bounds, an open array's against 0..High.  An index outside them
  raises ERangeError when SysUtils is linked, and is a fatal runtime error
  with exit code 201 when it is not.  These tests pin that the check fires
  on every access path and every index kind, and that in-range accesses at
  both bounds still work. }

interface

uses
  SysUtils, blaise.testing, cp.test.e2e.base;

type
  TE2EStaticBoundsTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { read and write of a global, a local, a 1-based and a negative-based
      array, an enum-indexed array, a typed constant, a record field, a
      class field (and through Self), both levels of a two-dimensional
      array, a static array inside a dynamic one, a var and a value
      parameter, a var argument, Inc, the address of an element, and an
      array captured by a nested routine -- each caught as ERangeError }
    procedure TestRun_StaticEveryAccessPath_RaisesERangeError;
    { Low and High pass and one beyond each fails, for every integer kind
      of index: a negative Int8, a UInt64 above High(Int64), an Int64 that
      would truncate to an in-range 32-bit value, and an enumeration cast }
    procedure TestRun_StaticIndexKinds_Boundaries;
    { a const and a var open array: read, write, var argument, Inc, a field
      of a record element, an empty open array, an array captured by a
      nested routine; High passes, High + 1 and -1 fail }
    procedure TestRun_OpenEveryAccessPath_RaisesERangeError;
    { a value whose evaluation is owned (a string, an object) is released
      when the check of the element it was for raises }
    procedure TestDebug_StaticOwnedValue_NoLeak;
    { without SysUtils: the diagnostic and exit code 201 after the last
      good access, for a static and an open array }
    procedure TestRun_StaticNoSysUtils_ExitCode201;
    procedure TestRun_OpenNoSysUtils_ExitCode201;
  end;

implementation

const
  LE = #10;

procedure TE2EStaticBoundsTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-staticbounds');
end;

procedure TE2EStaticBoundsTests.TestRun_StaticEveryAccessPath_RaisesERangeError;
const
  Src = '''
    program StaticBoundsCatch;
    uses SysUtils;
    type
      TProc = reference to procedure;
      TSuit = (Clubs, Diamonds, Hearts, Spades);
      TTriple = array[0..2] of Int;
      TRec = record
        F: Int;
        Arr: array[1..3] of Int;
      end;
      TBox = class
        FArr: array[0..1] of string;
        procedure Probe(I: Int);
      end;
      TTriples = array of TTriple;
    const
      Primes: array[0..3] of Int = (2, 3, 5, 7);
    var
      G: array[0..3] of Int;
      One: array[1..3] of Int;
      Neg: array[-2..2] of Int;
      Dealt: array[TSuit] of Int;
      R: TRec;
      RA: array[0..1] of TRec;
      M: array[0..1, 0..2] of Int;
      DT: TTriples;
      Box: TBox;
      I, X: Int;
      P: ^Int;

    procedure Probe(const L: string; AP: TProc);
    begin
      try
        AP();
        WriteLn('miss ', L)
      except
        on E: ERangeError do WriteLn(L)
      end
    end;

    procedure Bump(var V: Int);
    begin
      V := V + 1
    end;

    procedure TBox.Probe(I: Int);
    begin
      try
        FArr[I] := 'x';
        WriteLn('miss self-write')
      except
        on E: ERangeError do WriteLn('self-write')
      end;
      try
        WriteLn(FArr[I]);
        WriteLn('miss self-read')
      except
        on E: ERangeError do WriteLn('self-read')
      end
    end;

    procedure Local(I: Int);
    var
      L: array[0..1] of Int;
    begin
      try
        L[I] := 1;
        WriteLn('miss local-write')
      except
        on E: ERangeError do WriteLn('local-write')
      end;
      try
        X := L[I];
        WriteLn('miss local-read')
      except
        on E: ERangeError do WriteLn('local-read')
      end
    end;

    procedure ByVar(var T: TTriple; I: Int);
    begin
      try
        T[I] := 1;
        WriteLn('miss var-param-write')
      except
        on E: ERangeError do WriteLn('var-param-write')
      end;
      try
        X := T[I];
        WriteLn('miss var-param-read')
      except
        on E: ERangeError do WriteLn('var-param-read')
      end
    end;

    procedure ByValue(T: TTriple; I: Int);
    begin
      try
        X := T[I];
        WriteLn('miss value-param-read')
      except
        on E: ERangeError do WriteLn('value-param-read')
      end
    end;

    procedure Captured(I: Int);
    var
      L: array[0..1] of Int;
      procedure Inner();
      begin
        try
          L[I] := 1;
          WriteLn('miss cap-write')
        except
          on E: ERangeError do WriteLn('cap-write')
        end;
        try
          X := L[I];
          WriteLn('miss cap-read')
        except
          on E: ERangeError do WriteLn('cap-read')
        end;
        L[I - 1] := 7;
        WriteLn('cap-ok ', L[I - 1])
      end;
    begin
      Inner()
    end;

    begin
      I := 4;
      Probe('global-read', procedure begin X := G[I] end);
      Probe('global-write', procedure begin G[I] := 1 end);
      I := -1;
      Probe('global-neg', procedure begin X := G[I] end);
      I := 0;
      Probe('one-low', procedure begin One[I] := 1 end);
      I := 4;
      Probe('one-high', procedure begin X := One[I] end);
      I := -3;
      Probe('neg-low', procedure begin Neg[I] := 1 end);
      I := 3;
      Probe('neg-high', procedure begin X := Neg[I] end);
      I := 4;
      Probe('enum', procedure begin Dealt[TSuit(I)] := 1 end);
      Probe('typed-const', procedure begin X := Primes[I] end);
      Probe('rec-write', procedure begin R.Arr[I] := 1 end);
      Probe('rec-read', procedure begin X := R.Arr[I] end);
      I := 2;
      Probe('rec-elem', procedure begin RA[I].F := 1 end);
      Probe('2d-outer', procedure begin M[I, 0] := 1 end);
      I := 3;
      Probe('2d-inner', procedure begin X := M[1][I] end);
      SetLength(DT, 1);
      Probe('in-dyn-write', procedure begin DT[0][I] := 1 end);
      Probe('in-dyn-read', procedure begin X := DT[0][I] end);
      I := 4;
      Probe('var-arg', procedure begin Bump(G[I]) end);
      Probe('inc', procedure begin Inc(G[I]) end);
      Probe('address', procedure begin P := @G[I] end);
      Box := TBox.Create();
      Box.Probe(2);
      Probe('obj-field', procedure begin Box.FArr[I] := 'y' end);
      Local(2);
      ByVar(DT[0], 3);
      ByValue(DT[0], 3);
      Captured(2);
      I := 3;
      G[I] := 9;
      One[I] := 8;
      Neg[2] := 7;
      I := -2;
      Neg[I] := 6;
      WriteLn('ok ', G[3], One[3], Neg[2], Neg[-2])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'global-read' + LE + 'global-write' + LE + 'global-neg' + LE +
    'one-low' + LE + 'one-high' + LE + 'neg-low' + LE + 'neg-high' + LE +
    'enum' + LE + 'typed-const' + LE + 'rec-write' + LE + 'rec-read' + LE +
    'rec-elem' + LE + '2d-outer' + LE + '2d-inner' + LE +
    'in-dyn-write' + LE + 'in-dyn-read' + LE +
    'var-arg' + LE + 'inc' + LE + 'address' + LE +
    'self-write' + LE + 'self-read' + LE + 'obj-field' + LE +
    'local-write' + LE + 'local-read' + LE +
    'var-param-write' + LE + 'var-param-read' + LE + 'value-param-read' + LE +
    'cap-write' + LE + 'cap-read' + LE + 'cap-ok 7' + LE +
    'ok 9876' + LE, 0);
end;

procedure TE2EStaticBoundsTests.TestRun_StaticIndexKinds_Boundaries;
const
  Src = '''
    program StaticBoundsKinds;
    uses SysUtils;
    type
      TProc = reference to procedure;
      TSuit = (Clubs, Diamonds, Hearts, Spades);
    var
      A: array[0..3] of Int;
      B: array[1..4] of Byte;
      S: array[TSuit] of string;
      I8: Int8;
      U64: UInt64;
      I64: Int64;
      I32: Int32;
      W: UInt16;
      Suit: TSuit;
      X: Int;

    procedure Probe(const L: string; AP: TProc);
    begin
      try
        AP();
        WriteLn('miss ', L)
      except
        on E: ERangeError do WriteLn(L)
      end
    end;

    begin
      I8 := 3;
      A[I8] := 1;
      I8 := 0;
      A[I8] := 2;
      I8 := -1;
      Probe('int8-neg', procedure begin A[I8] := 1 end);
      I8 := 4;
      Probe('int8-high', procedure begin X := A[I8] end);
      U64 := High(UInt64);
      Probe('uint64', procedure begin X := A[U64] end);
      I64 := $100000001;
      Probe('int64-trunc', procedure begin X := A[I64] end);
      I32 := 5;
      Probe('int32', procedure begin B[I32] := 1 end);
      W := 0;
      Probe('word-low', procedure begin B[W] := 1 end);
      W := 4;
      B[W] := 4;
      W := 1;
      B[W] := 1;
      Suit := Spades;
      S[Suit] := 's';
      Suit := TSuit(4);
      Probe('enum-cast', procedure begin S[Suit] := 'x' end);
      Suit := TSuit(-1);
      Probe('enum-neg', procedure begin X := Length(S[Suit]) end);
      WriteLn('ok ', A[0], A[3], B[1], B[4], S[Spades])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'int8-neg' + LE + 'int8-high' + LE + 'uint64' + LE + 'int64-trunc' + LE +
    'int32' + LE + 'word-low' + LE + 'enum-cast' + LE + 'enum-neg' + LE +
    'ok 2114s' + LE, 0);
end;

procedure TE2EStaticBoundsTests.TestRun_OpenEveryAccessPath_RaisesERangeError;
const
  Src = '''
    program OpenBoundsCatch;
    uses SysUtils;
    type
      TRec = record
        F: Int;
      end;
    var
      G: array[1..3] of Int;
      D: array of Int;
      RA: array of TRec;
      X: Int;

    procedure Bump(var V: Int);
    begin
      V := V + 1
    end;

    procedure Reader(const V: array of Int; I: Int);
    begin
      try
        X := V[I];
        WriteLn('miss const-read ', I)
      except
        on E: ERangeError do WriteLn('const-read ', I)
      end
    end;

    procedure Plain(V: array of Int; I: Int);
    begin
      try
        X := V[I];
        WriteLn('miss plain-read')
      except
        on E: ERangeError do WriteLn('plain-read')
      end
    end;

    procedure Writer(var V: array of Int; I: Int);
    begin
      try
        V[I] := 1;
        WriteLn('miss var-write')
      except
        on E: ERangeError do WriteLn('var-write')
      end;
      try
        Bump(V[I]);
        WriteLn('miss var-arg')
      except
        on E: ERangeError do WriteLn('var-arg')
      end;
      try
        Inc(V[I]);
        WriteLn('miss inc')
      except
        on E: ERangeError do WriteLn('inc')
      end;
      V[High(V)] := 5;
      V[0] := 4
    end;

    procedure Records(var V: array of TRec; I: Int);
    begin
      try
        V[I].F := 1;
        WriteLn('miss rec-field')
      except
        on E: ERangeError do WriteLn('rec-field')
      end
    end;

    procedure Captured(const V: array of Int; I: Int);
      procedure Inner();
      begin
        try
          X := V[I];
          WriteLn('miss cap-read')
        except
          on E: ERangeError do WriteLn('cap-read')
        end
      end;
    begin
      Inner()
    end;

    begin
      Reader(G, 3);
      Reader(G, -1);
      Reader([1, 2], 2);
      Reader([], 0);
      Reader(D, 0);
      Plain(G, 3);
      Writer(G, 3);
      SetLength(RA, 2);
      Records(RA, 2);
      Captured(G, 3);
      SetLength(D, 2);
      Writer(D, 2);
      WriteLn('ok ', G[1], G[3], D[0], D[1])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'const-read 3' + LE + 'const-read -1' + LE + 'const-read 2' + LE +
    'const-read 0' + LE + 'const-read 0' + LE + 'plain-read' + LE +
    'var-write' + LE + 'var-arg' + LE + 'inc' + LE + 'rec-field' + LE +
    'cap-read' + LE + 'var-write' + LE + 'var-arg' + LE + 'inc' + LE +
    'ok 4545' + LE, 0);
end;

procedure TE2EStaticBoundsTests.TestDebug_StaticOwnedValue_NoLeak;
begin
  AssertLeakFreeOnAll('''
    program StaticOwnedNoLeak;
    uses SysUtils;
    type
      TProc = reference to procedure;
      TBox = class N: Int32; end;
      TRec = record N: Int32; S: String; end;
      THold = record SA: array[0..1] of String; end;
    var
      SA: array[0..1] of String;
      BA: array[0..1] of TBox;
      RA: array[0..1] of TRec;
      H: THold;
      I: Int;
      Caught: Int32;
    function VS(): String; begin Result := IntToStr(7) + 's' end;
    function VB(): TBox; begin Result := TBox.Create() end;
    function VR(): TRec; begin Result.S := IntToStr(8) + 'r' end;
    procedure Probe(AP: TProc);
    begin
      try AP() except on E: ERangeError do Caught := Caught + 1 end
    end;
    procedure OpenStore(var V: array of String; J: Int);
    begin
      try V[J] := VS() except on E: ERangeError do Caught := Caught + 1 end
    end;
    begin
      I := 2;
      Probe(procedure begin SA[I] := VS() end);
      Probe(procedure begin BA[I] := VB() end);
      Probe(procedure begin RA[I] := VR() end);
      Probe(procedure begin H.SA[I] := VS() end);
      OpenStore(SA, 2);
      WriteLn('caught ', Caught)
    end.
    ''', 'caught 5');
end;

procedure TE2EStaticBoundsTests.TestRun_StaticNoSysUtils_ExitCode201;
const
  Src = '''
    program StaticBoundsNoSysUtils;
    var
      A: array[1..3] of Boolean;
      I: Int;
    begin
      I := 3;
      WriteLn(A[I]);
      I := 4;
      WriteLn(A[I]);
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'False' + LE + 'Runtime error 201: range check error' + LE, 201);
end;

procedure TE2EStaticBoundsTests.TestRun_OpenNoSysUtils_ExitCode201;
const
  Src = '''
    program OpenBoundsNoSysUtils;
    procedure Show(const V: array of Int; I: Int);
    begin
      WriteLn(V[I])
    end;
    begin
      Show([1, 2], 1);
      Show([1, 2], 2);
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '2' + LE + 'Runtime error 201: range check error' + LE, 201);
end;

initialization
  RegisterTest(TE2EStaticBoundsTests);

end.
