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

initialization
  RegisterTest(TE2ERuntimeErrorTests);

end.
