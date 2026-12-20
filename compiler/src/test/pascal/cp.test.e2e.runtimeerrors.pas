{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.runtimeerrors;

{ Fatal runtime errors (docs/language-rationale.adoc, "Fatal runtime
  errors").  Every fatal error that has no exception object to raise goes
  through the RTL's _RuntimeError, which writes
  'Runtime error N: <text>' to standard error and exits with N, FPC's
  runtime-error number.  The single routine is also the debugger's hook: pdr
  breaks on it as it breaks on _Raise.  These tests pin the text and the
  exit code of each path; the harness captures stderr with stdout. }

interface

uses
  SysUtils, blaise.testing, cp.test.e2e.base;

type
  TE2ERuntimeErrorTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { an exception no handler catches: 217, the class name }
    procedure TestRun_UnhandledException_ExitCode217;
    { the same with SysUtils linked: the Exception's message follows }
    procedure TestRun_UnhandledException_SysUtils_PrintsMessage;
    { a failed `as` without SysUtils: 219 }
    procedure TestRun_InvalidCast_NoSysUtils_ExitCode219;
    { div by zero without SysUtils: 200, not a signal }
    procedure TestRun_DivByZero_NoSysUtils_ExitCode200;
    { mod by zero without SysUtils: 200 as well }
    procedure TestRun_ModByZero_NoSysUtils_ExitCode200;
    { an abstract method called: 211 }
    procedure TestRun_AbstractMethod_ExitCode211;
    { a destructor that stores Self in a global: the reference outlives the
      instance and would dangle once the block is freed, so the release that
      destroyed it stops the program instead: 204 }
    procedure TestRun_ReferenceOutlivesDestructor_Global_ExitCode204;
    { the same through a closure that captures Self and is kept for later,
      the shape of a worker thread queueing work while its owner joins it }
    procedure TestRun_ReferenceOutlivesDestructor_Closure_ExitCode204;
    { ... and so does releasing it during its destructor through a
      reference that never owned it: the count falls below where it was
      parked (BUG-20261217-arc-store-releases-before-store) }
    procedure TestRun_ReleasedByNonOwnerDuringDestructor_ExitCode204;
    { under --debug the leak tracker knows the class, and the error names it }
    procedure TestRun_ReferenceOutlivesDestructor_Debug_NamesTheClass;
    { the control: a reference taken and dropped again during destruction,
      through a global and through a closure, balances and is no error }
    procedure TestRun_ReferenceBalancedInDestructor_NoError;
    { a destructor that clears the global being released ('if G = Self then
      G := nil') is no error: the assignment stored nil before it released
      the instance, so the destructor finds the global nil and releases
      nothing a second time (BUG-20261217-arc-store-releases-before-store) }
    procedure TestRun_DestructorClearsTheReleasedVariable_NoError;
  end;

implementation

const
  LE = #10;

procedure TE2ERuntimeErrorTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-runtimeerrors');
end;

procedure TE2ERuntimeErrorTests.TestRun_UnhandledException_ExitCode217;
const
  Src = '''
    program Unhandled;
    type
      EBoom = class(TObject)
      end;
    begin
      WriteLn('before');
      raise EBoom.Create();
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'before' + LE + 'Runtime error 217: unhandled exception EBoom' + LE, 217);
end;

procedure TE2ERuntimeErrorTests.TestRun_UnhandledException_SysUtils_PrintsMessage;
const
  Src = '''
    program UnhandledMsg;
    uses
      SysUtils;
    begin
      WriteLn('before');
      raise EConvertError.Create('bad number');
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRTLRunsOnAll(Src,
    'before' + LE +
    'Runtime error 217: unhandled exception EConvertError: bad number' + LE,
    217);
end;

procedure TE2ERuntimeErrorTests.TestRun_InvalidCast_NoSysUtils_ExitCode219;
const
  Src = '''
    program BadCast;
    type
      TA = class(TObject)
      end;
      TB = class(TObject)
      end;
    var
      O: TObject;
    begin
      O := TA.Create();
      WriteLn('before');
      WriteLn((O as TB) <> nil);
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'before' + LE + 'Runtime error 219: invalid typecast' + LE, 219);
end;

procedure TE2ERuntimeErrorTests.TestRun_DivByZero_NoSysUtils_ExitCode200;
const
  Src = '''
    program DivZero;
    var
      A, B: Int;
    begin
      A := 7;
      B := 0;
      WriteLn('before');
      WriteLn(A div B);
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'before' + LE + 'Runtime error 200: division by zero' + LE, 200);
end;

procedure TE2ERuntimeErrorTests.TestRun_ModByZero_NoSysUtils_ExitCode200;
const
  Src = '''
    program ModZero;
    var
      A: Int64;
      B: Byte;
    begin
      A := High(Int64);
      B := 0;
      WriteLn('before');
      WriteLn(A mod B);
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'before' + LE + 'Runtime error 200: division by zero' + LE, 200);
end;

procedure TE2ERuntimeErrorTests.TestRun_AbstractMethod_ExitCode211;
const
  Src = '''
    program AbstractCall;
    type
      TA = class(TObject)
        procedure Hi; virtual; abstract;
      end;
      TAClass = class of TA;
    var
      C: TAClass;
      A: TA;
    begin
      C := TA;
      A := C.Create();
      WriteLn('before');
      A.Hi();
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'before' + LE + 'Runtime error 211: abstract method called' + LE, 211);
end;

procedure TE2ERuntimeErrorTests.TestRun_ReferenceOutlivesDestructor_Global_ExitCode204;
const
  Src = '''
    program EscapeGlobal;
    type
      TJob = class(TObject)
        Name: string;
        destructor Destroy; override;
      end;
    var
      Keep: TJob;
      J: TJob;
    destructor TJob.Destroy;
    begin
      WriteLn('destroying ', Name);
      Keep := Self;
      inherited Destroy();
    end;
    begin
      J := TJob.Create();
      J.Name := 'job';
      J := nil;
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'destroying job' + LE +
    'Runtime error 204: a reference to an instance outlived its destructor' +
    LE, 204);
end;

procedure TE2ERuntimeErrorTests.TestRun_ReferenceOutlivesDestructor_Closure_ExitCode204;
const
  Src = '''
    program EscapeClosure;
    type
      TProc = reference to procedure;
      TJob = class(TObject)
        Name: string;
        destructor Destroy; override;
      end;
    var
      Later: TProc;
      J: TJob;
    destructor TJob.Destroy;
    begin
      WriteLn('destroying ', Name);
      Later := procedure begin WriteLn(Self.Name) end;
      inherited Destroy();
    end;
    begin
      J := TJob.Create();
      J.Name := 'job';
      J := nil;
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'destroying job' + LE +
    'Runtime error 204: a reference to an instance outlived its destructor' +
    LE, 204);
end;

procedure TE2ERuntimeErrorTests.TestRun_ReferenceOutlivesDestructor_Debug_NamesTheClass;
const
  Src = '''
    program EscapeDebug;
    type
      TJob = class(TObject)
        destructor Destroy; override;
      end;
    var
      Keep: TJob;
      J: TJob;
    destructor TJob.Destroy;
    begin
      Keep := Self;
      inherited Destroy();
    end;
    begin
      J := TJob.Create();
      J := nil;
      WriteLn('not reached')
    end.
    ''';
var
  Output: string;
  Code: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compiles', CompileAndRunInScratchDebug(Src, Output, Code));
  AssertEquals('exit code', 204, Code);
  AssertTrue('names the class: ' + Output, Pos(
    'Runtime error 204: a reference to TJob outlived its destructor' + LE,
    Output) >= 0);
  AssertTrue('stops at the release: ' + Output,
    Pos('not reached', Output) < 0);
end;

procedure TE2ERuntimeErrorTests.TestRun_ReferenceBalancedInDestructor_NoError;
const
  Src = '''
    program Balanced;
    type
      TProc = reference to procedure;
      TJob = class(TObject)
        Name: string;
        destructor Destroy; override;
      end;
    var
      Keep: TJob;
      Later: TProc;
      J: TJob;
    destructor TJob.Destroy;
    begin
      Keep := Self;
      Keep := nil;
      Later := procedure begin WriteLn('closure sees ', Self.Name) end;
      Later();
      Later := nil;
      WriteLn('destroyed ', Name);
      inherited Destroy();
    end;
    begin
      J := TJob.Create();
      J.Name := 'job';
      J := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'closure sees job' + LE + 'destroyed job' + LE + 'end' + LE, 0);
end;

procedure TE2ERuntimeErrorTests.TestRun_ReleasedByNonOwnerDuringDestructor_ExitCode204;
const
  Src = '''
    program NonOwnerRelease;
    type
      TJob = class(TObject)
        destructor Destroy; override;
      end;
      PJob = ^TJob;
    var
      J: TJob;
      Raw: Pointer;
    destructor TJob.Destroy;
    var
      PJ: PJob;
    begin
      WriteLn('destroying');
      { Raw holds the instance without a reference: storing nil through a
        typed pointer releases one it never took }
      PJ := PJob(@Raw);
      PJ^ := nil;
      inherited Destroy();
    end;
    begin
      J := TJob.Create();
      Raw := Pointer(J);
      J := nil;
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'destroying' + LE +
    'Runtime error 204: an instance was released during its destructor ' +
    'by a reference that did not own it' + LE, 204);
end;

procedure TE2ERuntimeErrorTests.TestRun_DestructorClearsTheReleasedVariable_NoError;
const
  Src = '''
    program ClearsSingleton;
    type
      TJob = class(TObject)
        destructor Destroy; override;
      end;
    var
      Instance: TJob;
    destructor TJob.Destroy;
    begin
      if Instance = Self then
        Instance := nil;
      WriteLn('destroyed');
      inherited Destroy();
    end;
    begin
      Instance := TJob.Create();
      Instance := nil;
      WriteLn('end')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src, 'destroyed' + LE + 'end' + LE, 0);
end;

initialization
  RegisterTest(TE2ERuntimeErrorTests);

end.
