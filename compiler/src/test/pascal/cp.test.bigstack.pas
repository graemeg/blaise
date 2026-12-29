{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.bigstack;

interface

type
  TStackProc = reference to procedure;

{ Runs AProc on a thread with the stack the compiler itself runs on
  (CompilerStackSize), and raises here what it raised there: source nested
  as deeply as the parser allows overflows the 8 MiB of a main thread. }
procedure RunOnBigStack(const AProc: TStackProc);

implementation

uses
  SysUtils, Classes;

type
  TBigStackThread = class(TThread)
    Proc: TStackProc;
    Error: string;
  protected
    procedure Execute; override;
  end;

procedure TBigStackThread.Execute;
begin
  try
    Self.Proc();
  except
    on E: Exception do
      Self.Error := E.ClassName + ': ' + E.Message;
  end;
end;

procedure RunOnBigStack(const AProc: TStackProc);
var
  Worker: TBigStackThread;
begin
  Worker := TBigStackThread.Create(True);
  Worker.Proc := AProc;
  Worker.StackSize := 256 * 1024 * 1024;
  Worker.Start();
  Worker.WaitFor();
  if Worker.Error <> '' then
    raise Exception.Create(Worker.Error);
end;

end.
