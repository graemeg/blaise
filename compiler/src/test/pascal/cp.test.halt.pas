{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Codegen tests for program teardown and Halt (ADR-0054;
  BUG-20261214-halt-skips-finalization): main emits its teardown as a
  routine of its own, registers it with the runtime once every unit is
  initialised, and runs it through the runtime at its end; Halt goes
  through the runtime, which runs the teardown before it exits.  The
  behaviour itself is checked end to end by TE2ELeakCheckTests'
  TestDebug_Halt_* tests. }

unit cp.test.halt;

interface

uses
  blaise.testing, cp.test.harness;

type
  THaltTests = class(TTestCase)
  published
    { main registers the teardown routine and runs it through the
      runtime, both ISAs }
    procedure TestCodegen_Main_RegistersAndRunsTeardown;
    { the teardown routine holds the reverse-order release sequence that
      used to sit at the end of main }
    procedure TestCodegen_TeardownRoutine_ReleasesInReverseOrder;
    { Halt calls _HaltProgram, never exit directly, both ISAs }
    procedure TestCodegen_Halt_GoesThroughRuntime;
  end;

implementation

const
  SrcPlain = '''
    program P;
    var
      S: string;
    begin
      S := 'a' + 'b';
      WriteLn(S);
    end.
    ''';
  SrcHalt = '''
    program P;
    begin
      Halt(3);
    end.
    ''';

procedure THaltTests.TestCodegen_Main_RegistersAndRunsTeardown;
begin
  AssertEquals('registers the teardown', '',
    AsmMissing(SrcPlain,
      #9'leaq blaise_program_teardown(%rip), %rdi'#10#9'callq _SetProgramTeardown',
      #9'adrp x0, _blaise_program_teardown@PAGE'));
  AssertEquals('hands the address to the runtime (arm64)', '',
    AsmMissing(SrcPlain, #9'callq _SetProgramTeardown', #9'bl __SetProgramTeardown'));
  AssertEquals('main ends through the runtime', '',
    AsmMissing(SrcPlain, #9'callq _RunProgramTeardown', #9'bl __RunProgramTeardown'));
end;

procedure THaltTests.TestCodegen_TeardownRoutine_ReleasesInReverseOrder;
var
  X, A: string;
begin
  AssertEquals('the routine exists', '',
    AsmMissing(SrcPlain, 'blaise_program_teardown:', '_blaise_program_teardown:'));
  X := GenAsm(SrcPlain, TargetX86_64);
  X := Copy(X, Pos('blaise_program_teardown:', X), Length(X));
  AssertTrue('x86-64: threadvars, then the string global, then static slots',
    (Pos('_ThreadVarsRelease', X) >= 0) and
    (Pos('_StringRelease', X) > Pos('_ThreadVarsRelease', X)) and
    (Pos('_StaticSlotsRelease', X) > Pos('_StringRelease', X)));
  A := GenAsm(SrcPlain, TargetArm64);
  A := Copy(A, Pos('_blaise_program_teardown:', A), Length(A));
  AssertTrue('arm64: threadvars, then the string global, then static slots',
    (Pos('_ThreadVarsRelease', A) >= 0) and
    (Pos('_StringRelease', A) > Pos('_ThreadVarsRelease', A)) and
    (Pos('_StaticSlotsRelease', A) > Pos('_StringRelease', A)));
end;

procedure THaltTests.TestCodegen_Halt_GoesThroughRuntime;
begin
  AssertEquals('Halt calls _HaltProgram', '',
    AsmMissing(SrcHalt, #9'callq _HaltProgram', #9'bl __HaltProgram'));
  AssertTrue('x86-64 never calls exit directly',
    Pos(#9'callq exit', GenAsm(SrcHalt, TargetX86_64)) < 0);
  AssertTrue('arm64 never calls exit directly',
    Pos(#9'bl _exit', GenAsm(SrcHalt, TargetArm64)) < 0);
end;

initialization
  RegisterTest(THaltTests);

end.
