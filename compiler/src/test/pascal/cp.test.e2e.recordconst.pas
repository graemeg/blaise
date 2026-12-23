{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.recordconst;

{ E2E tests for record constants and record variable initialisers: compile,
  link, run and assert stdout.  The front-end and data-layout tests live in
  cp.test.recordconst.pas. }

interface

uses
  classes, SysUtils, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2ERecordConstTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { every integer kind at Low and High, Boolean, an enum, both floats }
    procedure TestRun_ScalarFields_AtBoundaries;
    { string, set, pointer, nested record, static-array field, an array of
      records, and fields left out reading zero }
    procedure TestRun_AggregateFields_AndOmitted;
    { a packed record keeps its fields unpadded }
    procedure TestRun_PackedRecord;
    { a const inside a routine and a method; @C, const and value parameters,
      and a copy that is changed while the constant is not }
    procedure TestRun_LocalConst_AddressAndCopies;
    { a const in a unit interface and implementation, read from the program }
    procedure TestRun_UnitConsts;
    { a record variable initialiser, in a program and a unit, is writable }
    procedure TestRun_RecordVarInit_ProgramAndUnit;
    { arrays of records: every index form, with string, enum, set (small and
      over 64 members), float, nested record and nested array fields }
    procedure TestRun_ArrayOfRecords_EveryIndexForm;
    { a constant in a routine and a method, indexed by a variable, iterated,
      passed as an open array and copied }
    procedure TestRun_ArrayOfRecords_LocalAndPassed;
    { in a unit's interface and implementation, the unit compiled on the
      first run and read back from its cached interface on the second }
    procedure TestRun_ArrayOfRecords_UnitCachedInterface;
    procedure TestRun_ArrayOfRecords_VarInit;
    { assigned to a dynamic array it gives a copy, as any array constant does
      (ADR-0151): from a program, a routine, a captured and a unit's one }
    procedure TestRun_ArrayOfRecords_CopiedIntoDynArray;
    { a table of 500 elements with strings }
    procedure TestRun_ArrayOfRecords_LargeTable;
    { Move reads from the storage of a constant }
    procedure TestRun_MoveFromConstants;
    { @ of an array constant: of a program, a routine and a class, whole and
      in part }
    procedure TestRun_AddressOfArrayConstants;
  end;

implementation

procedure TE2ERecordConstTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-recordconst')
end;

procedure TE2ERecordConstTests.TestRun_ScalarFields_AtBoundaries;
const
  Src =
    '''
    program P;
    type
      TEn = (eA, eB, eC);
      TS = record
        I8: Int8; U8: Byte; I16: Int16; U16: UInt16;
        I32: Int32; U32: UInt32; I64: Int64; U64: UInt64;
        B: Boolean; E: TEn; F32: Float32; F64: Float64;
      end;
    const
      Lo: TS = (I8: -128; U8: 0; I16: -32768; U16: 0;
        I32: -2147483648; U32: 0; I64: -9223372036854775808; U64: 0;
        B: False; E: eA; F32: -1.5; F64: -0.25);
      Hi: TS = (I8: 127; U8: 255; I16: 32767; U16: 65535;
        I32: 2147483647; U32: 4294967295; I64: 9223372036854775807;
        U64: 18446744073709551615; B: True; E: eC; F32: 3.5; F64: 1.0e10);
    begin
      WriteLn(Lo.I8, ' ', Lo.U8, ' ', Lo.I16, ' ', Lo.U16, ' ', Lo.I32, ' ',
        Lo.U32, ' ', Lo.I64, ' ', Lo.U64, ' ', Lo.B, ' ', Ord(Lo.E), ' ',
        Lo.F32:0:2, ' ', Lo.F64:0:2);
      WriteLn(Hi.I8, ' ', Hi.U8, ' ', Hi.I16, ' ', Hi.U16, ' ', Hi.I32, ' ',
        Hi.U32, ' ', Hi.I64, ' ', Hi.U64, ' ', Hi.B, ' ', Ord(Hi.E), ' ',
        Hi.F32:0:2, ' ', Hi.F64:0:0);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '-128 0 -32768 0 -2147483648 0 -9223372036854775808 0 False 0 -1.50 -0.25' +
    LineEnding +
    '127 255 32767 65535 2147483647 4294967295 9223372036854775807 ' +
    '18446744073709551615 True 2 3.50 10000000000' + LineEnding, 0);
end;

procedure TE2ERecordConstTests.TestRun_AggregateFields_AndOmitted;
const
  Src =
    '''
    program P;
    type
      TEn = (eA, eB, eC, eD);
      TSet = set of TEn;
      TPt = record X, Y: Int32; end;
      TR = record
        Name: string;
        Tags: TSet;
        Ptr: Pointer;
        Origin: TPt;
        Steps: array[1..3] of Int16;
        Path: array[0..1] of TPt;
        Tail: Int64;
      end;
    const
      Full: TR = (Name: 'route'; Tags: [eB, eD]; Ptr: nil;
        Origin: (X: -4; Y: 9); Steps: (10, -20, 30);
        Path: ((X: 1; Y: 2), (X: 3; Y: 4)); Tail: 77);
      Sparse: TR = (Origin: (Y: 5); Tail: -1);
    begin
      WriteLn(Full.Name, ' ', eB in Full.Tags, ' ', eC in Full.Tags, ' ',
        Full.Ptr = nil, ' ', Full.Origin.X, ',', Full.Origin.Y, ' ',
        Full.Steps[1], ' ', Full.Steps[2], ' ', Full.Steps[3], ' ',
        Full.Path[1].X, ',', Full.Path[1].Y, ' ', Full.Tail);
      WriteLn('[', Sparse.Name, '] ', Sparse.Tags = [], ' ', Sparse.Origin.X,
        ',', Sparse.Origin.Y, ' ', Sparse.Steps[2], ' ', Sparse.Path[0].Y,
        ' ', Sparse.Tail);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'route True False True -4,9 10 -20 30 3,4 77' + LineEnding +
    '[] True 0,5 0 0 -1' + LineEnding, 0);
end;

procedure TE2ERecordConstTests.TestRun_PackedRecord;
const
  Src =
    '''
    program P;
    type
      TPk = packed record A: Byte; B: Int32; C: UInt16; end;
    const
      K: TPk = (A: 200; B: -70000; C: 65000);
    begin
      WriteLn(SizeOf(TPk), ' ', K.A, ' ', K.B, ' ', K.C);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src, '7 200 -70000 65000' + LineEnding, 0);
end;

procedure TE2ERecordConstTests.TestRun_LocalConst_AddressAndCopies;
const
  Src =
    '''
    program P;
    type
      TPt = record X, Y: Int64; end;
      PPt = ^TPt;
      TBox = class
        function Area(): Int64;
      end;

    function SumVia(AP: PPt): Int64;
    begin
      Result := AP^.X + AP^.Y;
    end;

    function SumConst(const AP: TPt): Int64;
    begin
      Result := AP.X + AP.Y;
    end;

    function SumValue(AP: TPt): Int64;
    begin
      AP.X := AP.X * 10;
      Result := AP.X + AP.Y;
    end;

    function TBox.Area(): Int64;
    const
      Side: TPt = (X: 6; Y: 7);
    begin
      Result := Side.X * Side.Y;
    end;

    procedure Run;
    const
      L: TPt = (X: 3; Y: 4);
    var
      V: TPt;
    begin
      V := L;
      V.X := 100;
      WriteLn(SumVia(@L), ' ', SumConst(L), ' ', SumValue(L), ' ', L.X, ' ', V.X);
    end;

    var
      B: TBox;
    begin
      Run();
      Run();
      B := TBox.Create();
      WriteLn(B.Area());
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '7 7 34 3 100' + LineEnding + '7 7 34 3 100' + LineEnding +
    '42' + LineEnding, 0);
end;

procedure TE2ERecordConstTests.TestRun_UnitConsts;
const
  UnitSrc =
    '''
    unit RecConstU;
    interface
    type
      TVer = record Major, Minor: Int32; Tag: string; end;
    const
      Current: TVer = (Major: 2; Minor: 7; Tag: 'beta');
    function Describe(): string;
    implementation
    uses SysUtils;
    const
      Oldest: TVer = (Major: 1);
    function Describe(): string;
    begin
      Result := Format('%d.%d-%s from %d.%d', [Current.Major, Current.Minor,
        Current.Tag, Oldest.Major, Oldest.Minor]);
    end;
    end.
    ''';
  Src =
    '''
    program P;
    uses RecConstU;
    begin
      WriteLn(Current.Major, '.', Current.Minor, ' ', Current.Tag);
      WriteLn(Describe());
    end.
    ''';
var
  Outp: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compiles and runs',
    CompileAndRunWithUnit('RecConstU', UnitSrc, Src, Outp, Rc));
  AssertEquals('exit code', 0, Rc);
  AssertEquals('stdout', '2.7 beta' + LineEnding + '2.7-beta from 1.0' +
    LineEnding, Outp);
end;

procedure TE2ERecordConstTests.TestRun_RecordVarInit_ProgramAndUnit;
const
  UnitSrc =
    '''
    unit RecVarU;
    interface
    type
      TCfg = record Port: UInt16; Host: string; Retries: Byte; end;
    var
      Cfg: TCfg = (Port: 8080; Host: 'localhost');
    implementation
    end.
    ''';
  Src =
    '''
    program P;
    uses RecVarU;
    type
      TPt = record X, Y: Int32; end;
    var
      G: TPt = (X: 5; Y: -6);
    begin
      WriteLn(G.X, ' ', G.Y, ' ', Cfg.Port, ' ', Cfg.Host, ' ', Cfg.Retries);
      G.X := 50;
      Cfg.Retries := 3;
      Cfg.Host := Cfg.Host + ':' + 'x';
      WriteLn(G.X, ' ', Cfg.Retries, ' ', Cfg.Host);
    end.
    ''';
var
  Outp: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compiles and runs',
    CompileAndRunWithUnit('RecVarU', UnitSrc, Src, Outp, Rc));
  AssertEquals('exit code', 0, Rc);
  AssertEquals('stdout', '5 -6 8080 localhost 0' + LineEnding +
    '50 3 localhost:x' + LineEnding, Outp);
end;

procedure TE2ERecordConstTests.TestRun_ArrayOfRecords_EveryIndexForm;
const
  Src =
    '''
    program P;
    type
      TEn = (eA, eB, eC);
      TSet = set of TEn;
      TBig = set of 0..99;
      TPt = record X, Y: Int32; end;
      TR = record
        B: Byte;
        S: string;
        E: TEn;
        Q: TSet;
        J: TBig;
        F: Float64;
        G: Float32;
        P: TPt;
        A: array[0..1] of TPt;
        N: array[0..2] of Int16;
        Z: Boolean;
      end;
      TRow = array[1..2] of TPt;
      TGrid = array[0..1] of TRow;
    const
      LAST = eC;
      Ranged: array[1..Ord(LAST)] of TR = (
        (B: 1; S: 'one'; E: eB; Q: [eA, eC]; J: [3, 70]; F: 1.5; G: -0.25;
         P: (X: 1; Y: 2); A: ((X: 3; Y: 4), (X: 5; Y: 6)); N: (7, -8, 9);
         Z: True),
        (S: 'two'; F: 2; Z: True));
      ByEnum: array[TEn] of TPt = ((X: 10), (X: 20), (Y: 30));
      ByBool: array[Boolean] of TPt = ((X: 1), (X: 2));
      Free: array of TPt = ((X: 1), (X: 2), (X: 3), (Y: 4));
      Multi: array[0..1, 5..6] of TPt = (((X: 1), (X: 2)), ((X: 3), (X: 4)));
      Nested: array[0..1] of array[0..0] of TPt = (((X: 8)), ((X: 9)));
      Named: TRow = ((X: 11), (X: 12));
      Grid: TGrid = (((X: 1), (X: 2)), ((X: 3), (Y: 4)));
      Rows: array[TEn] of TRow = (((X: 1), (X: 2)), ((X: 3), (X: 4)),
        ((X: 5), (X: 6)));
    var
      I: Int32;
      E: TEn;
    begin
      for I := Low(Ranged) to High(Ranged) do
        WriteLn(Ranged[I].B, ' ', Ranged[I].S, ' ', Ord(Ranged[I].E), ' ',
          eC in Ranged[I].Q, ' ', 70 in Ranged[I].J, ' ', 71 in Ranged[I].J,
          ' ', Ranged[I].F:0:2, ' ', Ranged[I].G:0:2, ' ', Ranged[I].P.Y, ' ',
          Ranged[I].A[1].X, ' ', Ranged[I].N[1], ' ', Ranged[I].Z);
      for E := eA to eC do
        Write(ByEnum[E].X, ',', ByEnum[E].Y, ' ');
      WriteLn(ByBool[False].X, ' ', ByBool[True].X);
      WriteLn(Length(Free), ' ', High(Free), ' ', Free[2].X, ' ', Free[3].Y);
      WriteLn(Multi[0, 6].X, ' ', Multi[1, 5].X, ' ', Nested[1][0].X, ' ',
        Named[2].X, ' ', Grid[1, 1].X, ' ', Grid[1, 2].Y, ' ', Rows[eC, 2].X);
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    '1 one 1 True True False 1.50 -0.25 2 5 -8 True' + LineEnding +
    '0 two 0 False False False 2.00 0.00 0 0 0 True' + LineEnding +
    '10,0 20,0 0,30 1 2' + LineEnding +
    '4 3 3 4' + LineEnding +
    '2 3 9 12 3 4 6' + LineEnding, 0);
end;

procedure TE2ERecordConstTests.TestRun_ArrayOfRecords_LocalAndPassed;
const
  Src =
    '''
    program P;
    type
      TR = record A: string; B: Int32; end;
      TC = class
        function Name(AIdx: Int32): string;
      end;
    const
      G: array[0..1] of TR = ((A: 'g0'; B: 100), (A: 'g1'; B: 200));

    function Sum(const A: array of TR): Int32;
    var
      I: Int32;
    begin
      Result := 0;
      for I := 0 to High(A) do
        Result := Result + A[I].B;
    end;

    function TC.Name(AIdx: Int32): string;
    const
      Names: array[1..3] of TR = ((A: 'a'), (A: 'b'; B: 1), (A: 'c'));
    begin
      Result := Names[AIdx].A;
    end;

    procedure Run(ADepth: Int32);
    const
      L: array[0..2] of TR = ((A: 'x'; B: 1), (A: 'y'; B: 2), (A: 'z'; B: 4));
    var
      R: TR;
    begin
      for R in L do
        Write(R.A);
      R := L[1];
      R.A := R.A + '!';
      R.B := 50;
      WriteLn(' ', R.A, ' ', L[1].A, ' ', L[ADepth].B, ' ', Sum(L), ' ', Sum(G));
      if ADepth > 0 then
        Run(ADepth - 1);
    end;

    var
      C: TC;
    begin
      Run(2);
      C := TC.Create();
      WriteLn(C.Name(1), C.Name(3), C.Name(2));
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'xyz y! y 4 7 300' + LineEnding +
    'xyz y! y 2 7 300' + LineEnding +
    'xyz y! y 1 7 300' + LineEnding +
    'acb' + LineEnding, 0);
end;

procedure TE2ERecordConstTests.TestRun_ArrayOfRecords_UnitCachedInterface;
const
  UnitSrc =
    '''
    unit RecArrU;
    interface
    const
      LAST = 2;
    type
      TKind = (kNone, kSome, kAll);
      TR = record A: string; B: Int32; end;
      TRow = array[1..2] of TR;
    const
      Ranged: array[1..LAST] of TR = ((A: 'x'; B: 2), (A: 'y'; B: 3));
      ByKind: array[TKind] of TR = ((A: 'none'), (A: 'some'), (A: 'all'));
      Free: array of TR = ((B: 1), (B: 2), (B: 3));
      Multi: array[TKind, 0..1] of TR = (((B: 1), (B: 2)), ((B: 3), (B: 4)),
        ((B: 5), (B: 6)));
      Named: TRow = ((A: 'n1'), (A: 'n2'));
    function Hidden(AIdx: Int32): string;
    implementation
    const
      Inner: array[0..1] of TR = ((A: 'i0'), (A: 'i1'));
    function Hidden(AIdx: Int32): string;
    begin
      Result := Inner[AIdx].A + Ranged[AIdx + 1].A;
    end;
    end.
    ''';
  Src =
    '''
    program P;
    uses RecArrU;
    var
      I: Int32;
    begin
      I := 2;
      WriteLn(Ranged[I].A, Ranged[1].B, ' ', ByKind[kAll].A, ' ', Length(Free),
        Free[I].B, ' ', Multi[kAll, 0].B, ' ', Named[I].A, ' ', Hidden(1));
    end.
    ''';
  WriteHead = 'program P; uses RecArrU; ' +
    'procedure Bump(var N: Int32); begin end; begin ';
var
  Outp: string;
  Rc, Pass: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  WriteScratchUnit(UnitSrc);
  for Pass := 1 to 2 do
  begin
    AssertTrue('pass ' + IntToStr(Pass) + ' compiles and runs: ' + Outp,
      CompileAndRunInScratch(Src, Outp, Rc));
    AssertEquals('exit code', 0, Rc);
    AssertEquals('stdout', 'y2 all 33 5 n2 i1y' + LineEnding, Outp);
  end;
  AssertFalse('a store from another unit is refused',
    CompileAndRunInScratch(WriteHead + 'Ranged[1].B := 5; end.', Outp, Rc));
  AssertFalse('a store by the qualified name is refused',
    CompileAndRunInScratch(WriteHead + 'RecArrU.Ranged[1].B := 5; end.',
      Outp, Rc));
  { the qualified name reached an alias symbol that was not a constant }
  AssertFalse('a var argument by the qualified name is refused',
    CompileAndRunInScratch(WriteHead + 'Bump(RecArrU.Ranged[1].B); end.',
      Outp, Rc));
  AssertTrue('the same program with a value argument compiles: ' + Outp,
    CompileAndRunInScratch(WriteHead + 'WriteLn(RecArrU.Ranged[1].B); end.',
      Outp, Rc));
  AssertEquals('stdout', '2' + LineEnding, Outp);
end;

procedure TE2ERecordConstTests.TestRun_ArrayOfRecords_CopiedIntoDynArray;
const
  UnitSrc =
    '''
    unit RecArrDynU;
    interface
    type
      TR = record A: string; B: Int32; end;
      TD = array of TR;
    const
      U: array of TR = ((A: 'u0'; B: 1), (A: 'u1'; B: 2));
    implementation
    end.
    ''';
  Src =
    '''
    program P;
    uses RecArrDynU;
    const
      X: array[0..1] of TR = ((A: 'x0'; B: 1), (A: 'x1'; B: 2));

    function Show(const A: TD): string;
    var
      R: TR;
    begin
      Result := '';
      for R in A do
        Result := Result + R.A + ' ';
    end;

    function Local(): TD;
    const
      L: array[0..0] of TR = ((A: 'loc'; B: 9));
    begin
      Result := L;
    end;

    procedure Outer;
    const
      L: array[0..1] of TR = ((A: 'c0'), (A: 'c1'));
    var
      D: TD;

      procedure Inner;
      begin
        D := L;
      end;

    begin
      Inner();
      D := D + L;
      WriteLn(Show(D));
    end;

    procedure Run;
    var
      D: TD;
    begin
      D := X;
      D[0].A := D[0].A + '!';
      WriteLn(Show(D), X[0].A);
      D := RecArrDynU.U;
      WriteLn(Show(D), Show(U), Show(X), Show(Local()));
    end;

    begin
      Run();
      Outer();
    end.
    ''';
var
  Outp: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  WriteScratchUnit(UnitSrc);
  { --debug: the leak tracker reports on stdout or fails the run }
  AssertTrue('compiles and runs: ' + Outp,
    CompileAndRunInScratchDebug(Src, Outp, Rc));
  AssertEquals('exit code', 0, Rc);
  AssertEquals('stdout', 'x0! x1 x0' + LineEnding +
    'u0 u1 u0 u1 x0 x1 loc ' + LineEnding + 'c0 c1 c0 c1 ' + LineEnding, Outp);
end;

procedure TE2ERecordConstTests.TestRun_ArrayOfRecords_VarInit;
const
  UnitSrc =
    '''
    unit RecArrVarU;
    interface
    type
      TR = record A: string; B: Int32; end;
    var
      Table: array[1..2] of TR = ((A: 'x'; B: 2), (A: 'y'; B: 3));
    implementation
    end.
    ''';
  Src =
    '''
    program P;
    uses RecArrVarU;
    type
      TA = array[Boolean] of TR;
    var
      V: TA = ((A: 'no'), (A: 'yes'; B: 1));
      M: array[0..1, 0..1] of TR = (((B: 1), (B: 2)), ((B: 3), (B: 4)));
    begin
      Table[2].A := Table[2].A + Table[1].A;
      Table[1] := V[True];
      Inc(M[1, 0].B, 10);
      V[False].A := V[False].A + 'pe';
      WriteLn(Table[1].A, ' ', Table[2].A, Table[2].B, ' ', V[False].A, ' ',
        M[0, 1].B, ' ', M[1, 0].B);
    end.
    ''';
var
  Outp: string;
  Rc: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertTrue('compiles and runs',
    CompileAndRunWithUnit('RecArrVarU', UnitSrc, Src, Outp, Rc));
  AssertEquals('exit code', 0, Rc);
  AssertEquals('stdout', 'yes yx3 nope 2 13' + LineEnding, Outp);
end;

procedure TE2ERecordConstTests.TestRun_ArrayOfRecords_LargeTable;
const
  Count = 500;
var
  Rows: string;
  I: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  Rows := '';
  for I := 0 to Count - 1 do
  begin
    if I > 0 then
      Rows := Rows + ',' + LineEnding;
    Rows := Rows + Format('(Name: ''row %d''; Note: ''note''; Id: %d)', [I, I * 3]);
  end;
  AssertRunsOnAll(
    'program P; type TR = record Name, Note: string; Id: Int32; end; ' +
    LineEnding + 'const T: array[0..' + IntToStr(Count - 1) + '] of TR = (' +
    Rows + '); var I, Sum: Int32; begin Sum := 0; ' +
    'for I := 0 to High(T) do Sum := Sum + T[I].Id; ' +
    'WriteLn(T[0].Name, '' '', T[499].Name, '' '', T[250].Note, '' '', Sum); end.',
    'row 0 row 499 note 374250' + LineEnding, 0);
end;

procedure TE2ERecordConstTests.TestRun_MoveFromConstants;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll('''
    program P;
    type
      TR = record A, B: Int32; end;
    const
      K: array[0..1] of Int32 = (7, 8);
      R: TR = (A: 1; B: 2);
      Q: array[0..1] of TR = ((A: 3; B: 4), (A: 5; B: 6));
    var
      V: array[0..1] of Int32;
    procedure Local;
    const
      L: array[0..1] of Int32 = (9, 10);
      M: TR = (A: 11; B: 12);
    begin
      Move(L, V, 8);
      Write(V[0], ' ', V[1], ' ');
      Move(M.B, V, 4);
      Write(V[0], ' ')
    end;
    begin
      Move(K, V, 8);
      Write(V[0], ' ', V[1], ' ');
      Move(K[1], V, 4);
      Write(V[0], ' ');
      Move(R, V, 8);
      Write(V[0], ' ', V[1], ' ');
      Move(Q[1], V, 8);
      Write(V[0], ' ', V[1], ' ');
      Move(Q[0].B, V[1], 4);
      Write(V[1], ' ');
      Local();
      WriteLn(K[0], ' ', R.A)
    end.
    ''', '7 8 8 1 2 5 6 4 9 10 12 7 1' + LineEnding, 0);
end;

procedure TE2ERecordConstTests.TestRun_AddressOfArrayConstants;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll('''
    program P;
    type
      TA = array[0..1] of Int32;
      PA = ^TA;
      TC = class
        const L: array[1..2] of Int32 = (21, 22);
        const M: array[0..1, 0..1] of Int32 = ((1, 2), (3, 4));
        procedure Show;
      end;
    const
      G: TA = (5, 6);
    var
      V: TA;
    procedure Put(P: Pointer);
    begin
      Write(PA(P)^[0], ' ')
    end;
    procedure TC.Show;
    begin
      Put(@L);
      Put(@M[1]);
      Move(L[2], V, 4);
      Put(@V)
    end;
    procedure Local;
    const
      K: TA = (9, 10);
      procedure Inner;
      begin
        Put(@K)
      end;
    begin
      Put(@K);
      Put(@K[1]);
      Inner()
    end;
    begin
      Put(@G);
      Local();
      Put(@TC.L);
      Put(@TC.L[2]);
      Put(@TC.M[1]);
      Put(@TC.M[1][1]);
      Move(TC.M[1], V, 8);
      Put(@V[1]);
      TC.Create().Show();
      WriteLn()
    end.
    ''', '5 9 10 9 21 22 3 4 4 21 3 22 ' + LineEnding, 0);
end;

initialization
  RegisterTest(TE2ERecordConstTests);

end.
