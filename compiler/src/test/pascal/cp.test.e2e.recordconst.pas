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
  classes, blaise.testing, cp.test.e2e.base;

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
        I32: -2147483648; U32: 0; I64: -9223372036854775807 - 1; U64: 0;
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

initialization
  RegisterTest(TE2ERecordConstTests);

end.
