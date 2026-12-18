{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.localtypes;

{ E2E tests for types declared inside a routine, and the types built from
  them. }

interface

uses
  blaise.testing, classes, cp.test.e2e.base, SysUtils;

type
  [Threaded]
  TE2ELocalTypeTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { BUG-20261218-local-type-derived-names: two routines, or one routine and
      the program, declare different types of one name; the arrays, pointers,
      sets and generic instances over each have that type's layout }
    procedure TestRun_SameNamedLocalTypes_RecordsAndPointers;
    procedure TestRun_SameNamedLocalTypes_SetsAndEnumIndexes;
    procedure TestRun_SameNamedLocalTypes_Generics;
    { each instance of a generic has its own copy of a method's local type }
    procedure TestRun_LocalTypeInGenericMethod;
    procedure TestRun_LocalTypeShadowsGlobal_NestedRoutines;
    { the same in two units linked into one program: the generic instances
      over the two TRecs are weak symbols and must not be merged }
    procedure TestRun_SameNamedLocalTypes_InTwoUnits;
    { an anonymous method's body names the types of the routines around it,
      at any depth ("Unknown type 'TRec'") }
    procedure TestRun_AnonymousMethod_UsesLocalTypes;
    { a program's 'PNode = ^TNode' declared before its TNode, with a TNode
      of another layout in a used unit }
    procedure TestRun_ForwardPointer_SameNameInUsedUnit;
  end;

implementation

procedure TE2ELocalTypeTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-localtypes');
end;

procedure TE2ELocalTypeTests.TestRun_SameNamedLocalTypes_RecordsAndPointers;
const
  Src = '''
    program P;

    procedure A();
    type
      PRec = ^TRec;
      TRec = record X: Int32; Next: PRec; end;
    var
      S: array[0..2] of TRec;
      D: array of TRec;
      Q: ^TRec;
    begin
      S[2].X := 1;
      SetLength(D, 3);
      D[2].X := 2;
      D[2].Next := @S[2];
      Q := @D[2];
      WriteLn(S[2].X, ' ', Q^.X, ' ', Q^.Next^.X);
    end;

    procedure B();
    type
      PRec = ^TRec;
      TRec = record X, Y, Z: Int64; S: string; Next: PRec; end;
    var
      S: array[0..2] of TRec;
      D: array of TRec;
      Q: ^TRec;
      I: Int;
    begin
      for I := 0 to 2 do
      begin
        S[I].Z := I + 10;
        S[I].S := 'rec ' + IntToStr(I);
      end;
      D := [S[2], S[1], S[0]];
      D[2].Next := @D[1];
      S[1].S := 'changed';
      Q := @D[2];
      WriteLn(Q^.Z, ' ', Q^.S, ' ', Q^.Next^.Z, ' ', Q^.Next^.S);
    end;

    begin
      A();
      B();
      A();
    end.
    ''';
begin
  AssertRunsOnAll(Src, '1 2 1' + LineEnding + '10 rec 0 11 rec 1' +
    LineEnding + '1 2 1' + LineEnding, 0);
end;

procedure TE2ELocalTypeTests.TestRun_SameNamedLocalTypes_SetsAndEnumIndexes;
const
  Src = '''
    program P;

    procedure A();
    type
      TEn = (a1, a2);
    var
      S: set of TEn;
      T: array[TEn] of array of TEn;
    begin
      S := [a2];
      SetLength(T[a2], 3);
      T[a2][2] := a2;
      WriteLn(a2 in S, ' ', Length(T[a2]), ' ', Ord(T[a2][2]));
    end;

    procedure B();
    type
      TEn = (b1 = 0, b2 = 1, b3 = 200);
    const
      C = [b1, b3];
    var
      S, U: set of TEn;
    begin
      S := C;
      U := S - [b1];
      WriteLn(SizeOf(S), ' ', b3 in U, ' ', b1 in U, ' ', b2 in U);
    end;

    begin
      A();
      B();
    end.
    ''';
begin
  AssertRunsOnAll(Src, 'True 3 1' + LineEnding + '32 True False False' +
    LineEnding, 0);
end;

procedure TE2ELocalTypeTests.TestRun_SameNamedLocalTypes_Generics;
const
  Src = '''
    program P;
    uses generics.collections;

    type
      TPair<T> = record A, B: T; end;

    function Pick<T>(const V: T): T;
    begin
      Result := V;
    end;

    procedure A();
    type
      TRec = record X: Int32; end;
    var
      L: TList<TRec>;
      Q: TPair<TRec>;
    begin
      Q.B.X := 1;
      L := TList<TRec>.Create();
      L.Add(Q.A);
      L.Add(Pick<TRec>(Q.B));
      WriteLn(L[0].X, ' ', L[1].X);
    end;

    procedure B();
    type
      TRec = record X, Y: Int64; S: string; end;
      TArr = array of TRec;
      TKey = (k1, k2, k3);
    var
      L: TList<TRec>;
      M: TDictionary<TKey, TArr>;
      Q: TPair<TPair<TRec>>;
      V: TArr;
    begin
      Q.B.A.Y := 5;
      Q.B.A.S := 'five' + IntToStr(5);
      L := TList<TRec>.Create();
      L.Add(Q.A.B);
      L.Add(Pick(Q.B.A));
      M := TDictionary<TKey, TArr>.Create();
      M.Add(k3, [L[1], L[0]]);
      V := M[k3];
      WriteLn(L[1].Y, ' ', L[1].S, ' ', V[0].S, ' ', V[1].Y);
    end;

    begin
      A();
      B();
    end.
    ''';
begin
  AssertRunsOnAll(Src, '0 1' + LineEnding + '5 five5 five5 0' + LineEnding, 0);
end;

procedure TE2ELocalTypeTests.TestRun_LocalTypeInGenericMethod;
const
  Src = '''
    program P;
    type
      TBox<T> = class
        procedure Show(const A: T);
      end;

    procedure TBox<T>.Show(const A: T);
    type
      TRec = record N: Int; V: T; end;
    var
      L: array of TRec;
    begin
      SetLength(L, 2);
      L[1].V := A;
      WriteLn(L[1].V, ' ', SizeOf(TRec));
    end;

    var
      B: TBox<Boolean>;
      S: TBox<string>;
    begin
      B := TBox<Boolean>.Create();
      B.Show(True);
      S := TBox<string>.Create();
      S.Show('x' + IntToStr(1));
    end.
    ''';
begin
  AssertRunsOnAll(Src, 'True 16' + LineEnding + 'x1 16' + LineEnding, 0);
end;

procedure TE2ELocalTypeTests.TestRun_LocalTypeShadowsGlobal_NestedRoutines;
const
  Src = '''
    program P;
    type
      TRec = record X: Int32; end;
    var
      G: array of TRec;

    procedure Outer();
    type
      TRec = record A, B: Int64; end;
    var
      V: array of TRec;

      procedure SameType();
      var
        W: array of TRec;
      begin
        W := V;
        W[0].B := 8;
      end;

      procedure OwnType();
      type
        TRec = record S: string; N: Int; end;
      var
        W: array of TRec;
      begin
        SetLength(W, 2);
        W[1].N := 9;
        W[1].S := 'own';
        WriteLn(W[1].S, ' ', W[1].N);
      end;

    begin
      SetLength(V, 2);
      V[1].B := 7;
      SameType();
      OwnType();
      WriteLn(V[0].B, ' ', V[1].B);
    end;

    begin
      SetLength(G, 3);
      G[2].X := 3;
      Outer();
      WriteLn(G[1].X, ' ', G[2].X);
    end.
    ''';
begin
  AssertRunsOnAll(Src, 'own 9' + LineEnding + '8 7' + LineEnding + '0 3' +
    LineEnding, 0);
end;

procedure TE2ELocalTypeTests.TestRun_SameNamedLocalTypes_InTwoUnits;
const
  UnitA = '''
    unit localtypesa;
    interface
    procedure RunA();
    implementation
    uses generics.collections;
    procedure RunA();
    type
      TRec = record X: Int32; end;
    var
      L: TList<TRec>;
      R: TRec;
    begin
      L := TList<TRec>.Create();
      R.X := 1;
      L.Add(R);
      R.X := 2;
      L.Add(R);
      WriteLn(L[0].X, ' ', L[1].X);
    end;
    end.
    ''';
  UnitB = '''
    unit localtypesb;
    interface
    procedure RunB();
    implementation
    uses generics.collections;
    procedure RunB();
    type
      TRec = record X, Y, Z: Int64; S: string; end;
    var
      L: TList<TRec>;
      R: TRec;
    begin
      L := TList<TRec>.Create();
      R.Z := 5;
      R.S := 'b';
      L.Add(R);
      R.Z := 6;
      L.Add(R);
      WriteLn(L[0].Z, ' ', L[1].Z, ' ', L[1].S);
    end;
    end.
    ''';
  Src = '''
    program P;
    uses localtypesa, localtypesb;
    begin
      RunA();
      RunB();
    end.
    ''';
var
  Outp: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('no toolchain');
    Exit;
  end;
  AssertTrue('compile', CompileAndRunWithUnits(UnitA, UnitB, Src, Outp, Code));
  AssertEquals('exit code', 0, Code);
  AssertEquals('output', '1 2' + LineEnding + '5 6 b' + LineEnding, Outp);
end;

procedure TE2ELocalTypeTests.TestRun_AnonymousMethod_UsesLocalTypes;
const
  Src = '''
    program P;
    type
      TProc = reference to procedure;

    procedure A();
    type
      TRec = record X: Int; S: string; end;
      TEn = (e1, e2, e3);

      procedure N();
      type
        TWrap = record R: TRec; end;
        TFn = reference to function(const V: TWrap): TRec;
      var
        Q: TProc;
        F: TFn;
        W: TWrap;
      begin
        F := function(const V: TWrap): TRec
          begin
            Result := V.R;
            Result.X := Result.X + 1;
          end;
        W.R.X := 5;
        W.R.S := 'six';
        W.R := F(W);
        WriteLn(W.R.X, ' ', W.R.S);
        Q := procedure
          var
            D: array of TWrap;
            S: set of TEn;
            I: TProc;
          begin
            SetLength(D, 2);
            D[1].R.X := 7;
            S := [e3];
            WriteLn(D[1].R.X, ' ', TEn(2) in S);
            I := procedure
              var
                T: array[TEn] of TWrap;
              begin
                T[e3].R.S := 'inner';
                WriteLn(T[e3].R.S, ' ', SizeOf(TRec));
              end;
            I();
          end;
        Q();
      end;

    begin
      N();
    end;

    procedure B();
    type
      TRec = record Z: Boolean; end;
    var
      Q: TProc;
    begin
      Q := procedure
        var
          R: array of TRec;
        begin
          SetLength(R, 1);
          R[0].Z := True;
          WriteLn(R[0].Z, ' ', SizeOf(TRec));
        end;
      Q();
    end;

    begin
      A();
      B();
    end.
    ''';
begin
  AssertRunsOnAll(Src, '6 six' + LineEnding + '7 True' + LineEnding +
    'inner 16' + LineEnding + 'True 1' + LineEnding, 0);
end;

procedure TE2ELocalTypeTests.TestRun_ForwardPointer_SameNameInUsedUnit;
const
  UnitSrc = '''
    unit forwardptru;
    interface
    type
      TNode = record X: Int32; end;
    implementation
    end.
    ''';
  Src = '''
    program P;
    uses forwardptru;
    type
      PNode = ^TNode;
      TNode = record A, B: Int64; Next: PNode; end;
    var
      N, M: TNode;
      U: forwardptru.TNode;
    begin
      M.B := 5;
      N.Next := @M;
      U.X := 1;
      WriteLn(N.Next^.B, ' ', U.X);
    end.
    ''';
var
  Outp: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('no toolchain');
    Exit;
  end;
  AssertTrue('compile', CompileAndRunWithUnit('forwardptru', UnitSrc, Src,
    Outp, Code));
  AssertEquals('exit code', 0, Code);
  AssertEquals('output', '5 1' + LineEnding, Outp);
end;

initialization
  RegisterTest(TE2ELocalTypeTests);

end.
