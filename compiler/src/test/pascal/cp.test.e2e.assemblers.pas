{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.assemblers;

{ The external assembler with the internal linker, on a program that raises:
  its unwind blocks are full of differences between labels, which an external
  assembler may leave to the linker (BUG-20261224-macho-subtractor). }

interface

uses
  classes, sysutils, contnrs, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EAssemblersTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_ExternalAssembler_InternalLinker;
    { the debug records: packed, with pointers that are not aligned, and a
      comment on most lines }
    procedure TestRun_DebugOpdf_EachAssemblerAndLinker;
    { a thread variable of another object, which ld checks is one }
    procedure TestRun_ThreadVarOfAUnit_EachAssemblerAndLinker;
  end;

implementation

const
  { TBox<string> is instantiated by the unit and by the program: a weak
    routine that two objects define, with managed locals to release while an
    exception passes }
  UnitSrc = '''
    unit AsmBox;
    interface
    type
      TBox<T> = class
        Kept: T;
        function Put(const A: T; AFail: Boolean): T;
        destructor Destroy; override;
      end;
    var
      Freed: Int;
    function UnitBox(AFail: Boolean): string;
    implementation
    uses SysUtils;
    destructor TBox<T>.Destroy;
    begin
      Inc(Freed);
      inherited Destroy();
    end;
    function TBox<T>.Put(const A: T; AFail: Boolean): T;
    var
      Other: TBox<T>;
    begin
      Other := TBox<T>.Create();
      Other.Kept := A;
      if AFail then
        raise Exception.Create('put');
      Kept := Other.Kept;
      Result := Kept;
    end;
    function UnitBox(AFail: Boolean): string;
    var
      B: TBox<string>;
    begin
      B := TBox<string>.Create();
      Result := B.Put('unit' + IntToStr(Freed), AFail);
    end;
    end.
    ''';

  ProgSrc = '''
    program p;
    uses SysUtils, AsmBox;
    function ProgBox(AFail: Boolean): string;
    var
      B: TBox<string>;
    begin
      B := TBox<string>.Create();
      Result := B.Put('prog' + IntToStr(Freed), AFail);
    end;
    var
      I: Int;
    begin
      WriteLn(UnitBox(False), ' ', ProgBox(False), ' ', Freed);
      for I := 1 to 3 do
        try
          if I = 2 then
            WriteLn(UnitBox(True))
          else
            WriteLn(ProgBox(True));
        except
          on E: Exception do
            WriteLn(E.Message, ' ', Freed);
        end;
    end.
    ''';

procedure TE2EAssemblersTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test_e2e_assemblers');
end;

procedure TE2EAssemblersTests.TestRun_ExternalAssembler_InternalLinker;
var
  Output: string;
  Code: Int;
begin
  if not E2ERunsOnHost() or not ToolchainAvailable() then
  begin
    Ignore('<no assembler for the target>');
    Exit;
  end;
  WriteScratchUnit(UnitSrc);
  SetLength(FCompilerArgs, 4);
  FCompilerArgs[0] := '--assembler';
  FCompilerArgs[1] := 'external';
  FCompilerArgs[2] := '--linker';
  FCompilerArgs[3] := 'internal';
  CompileAndRunInScratch(ProgSrc, Output, Code);
  FCompilerArgs := nil;
  AssertEquals('output', '''
    unit0 prog2 4
    put 6
    put 8
    put 10
    ''', Output);
  AssertEquals('exit code', 0, Code);
end;

procedure TE2EAssemblersTests.TestRun_DebugOpdf_EachAssemblerAndLinker;
const
  Ids: array[0..1] of string = ('internal', 'external');
var
  Output, What: string;
  Code, A, L: Int;
begin
  if not E2ERunsOnHost() or not ToolchainAvailable() then
  begin
    Ignore('<no assembler for the target>');
    Exit;
  end;
  WriteScratchUnit(UnitSrc);
  for A := 0 to 1 do
    for L := 0 to 1 do
    begin
      What := Ids[A] + ' assembler, ' + Ids[L] + ' linker: ';
      SetLength(FCompilerArgs, 5);
      FCompilerArgs[0] := '--assembler';
      FCompilerArgs[1] := Ids[A];
      FCompilerArgs[2] := '--linker';
      FCompilerArgs[3] := Ids[L];
      FCompilerArgs[4] := '--debug-opdf';
      CompileAndRunInScratch('''
        program p;
        uses AsmBox;
        const
          Text = 'a "quoted" # and \ text';
        begin
          WriteLn(UnitBox(False), ' ', Text);
        end.
        ''', Output, Code);
      FCompilerArgs := nil;
      AssertEquals(What + 'output', '''
        unit0 a "quoted" # and \ text
        ''', Output);
      AssertEquals(What + 'exit code', 0, Code);
    end;
end;

procedure TE2EAssemblersTests.TestRun_ThreadVarOfAUnit_EachAssemblerAndLinker;
const
  Ids: array[0..1] of string = ('internal', 'external');
var
  Output, What: string;
  Code, A, L: Int;
begin
  if not E2ERunsOnHost() or not ToolchainAvailable() then
  begin
    Ignore('<no assembler for the target>');
    Exit;
  end;
  WriteScratchUnit('''
    unit ut;
    interface
    threadvar TV: Int;
    procedure Bump();
    implementation
    procedure Bump(); begin TV := TV + 1; end;
    end.
    ''');
  for A := 0 to 1 do
    for L := 0 to 1 do
    begin
      What := Ids[A] + ' assembler, ' + Ids[L] + ' linker: ';
      SetLength(FCompilerArgs, 4);
      FCompilerArgs[0] := '--assembler';
      FCompilerArgs[1] := Ids[A];
      FCompilerArgs[2] := '--linker';
      FCompilerArgs[3] := Ids[L];
      CompileAndRunInScratch('''
        program p;
        uses ut;
        begin TV := 5; Bump(); WriteLn(TV); end.
        ''', Output, Code);
      FCompilerArgs := nil;
      AssertEquals(What + 'output', '''
        6
        ''', Output);
      AssertEquals(What + 'exit code', 0, Code);
    end;
end;

initialization
  RegisterTest(TE2EAssemblersTests);

end.
