{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.strbounds;

{ String indices are bounds-checked at run time, in every build (ADR-0145),
  as array indices are (ADR-0134, ADR-0144).  S[I] is checked against
  0..Length(S) - 1: an index outside it raises ERangeError when SysUtils is
  linked, and is a fatal runtime error with exit code 201 when it is not.
  A PChar is a pointer and stays unchecked.  These tests pin that the check
  fires on every access path and every index kind, that in-range accesses at
  both ends still work, and that nothing leaks when it fires. }

interface

uses
  SysUtils, blaise.testing, cp.test.e2e.base;

type
  TE2EStrBoundsTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { read and write of a global, a local, a var parameter, a value
      parameter, a record field, a class field (and through Self), a string
      element of an array, a captured string, a call result, a literal and
      a typed constant; Inc and the address of a byte; an
      empty string -- each caught as ERangeError }
    procedure TestRun_StringEveryAccessPath_RaisesERangeError;
    { 0 and Length - 1 pass, Length and -1 fail, for every integer kind of
      index; a PChar is not checked }
    procedure TestRun_StringIndexKinds_Boundaries;
    { a string returned by a call and indexed out of range is released }
    procedure TestDebug_StringCallResult_NoLeak;
    { without SysUtils: the diagnostic and exit code 201 after the last
      good access }
    procedure TestRun_StringNoSysUtils_ExitCode201;
  end;

implementation

const
  LE = #10;

procedure TE2EStrBoundsTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-strbounds');
end;

procedure TE2EStrBoundsTests.TestRun_StringEveryAccessPath_RaisesERangeError;
const
  Src = '''
    program StrBoundsCatch;
    uses SysUtils;
    type
      TProc = reference to procedure;
      TRec = record
        S: string;
      end;
      TBox = class
        FName: string;
        procedure Probe(I: Int);
      end;
    const
      Greeting: string = 'hello';
    var
      G, E: string;
      R: TRec;
      SA: array[0..1] of string;
      DA: array of string;
      Box: TBox;
      I, X: Int;
      B: Byte;
      P: ^Byte;

    procedure Probe(const L: string; AP: TProc);
    begin
      try
        AP();
        WriteLn('miss ', L)
      except
        on E: ERangeError do WriteLn(L)
      end
    end;

    function Make(): string;
    begin
      Result := IntToStr(123)
    end;

    procedure TBox.Probe(I: Int);
    begin
      try
        FName[I] := 65;
        WriteLn('miss self-write')
      except
        on E: ERangeError do WriteLn('self-write')
      end;
      try
        X := FName[I];
        WriteLn('miss self-read')
      except
        on E: ERangeError do WriteLn('self-read')
      end
    end;

    procedure Local(I: Int);
    var
      L: string;
    begin
      L := 'ab';
      try
        L[I] := 65;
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

    procedure ByVar(var S: string; I: Int);
    begin
      try
        S[I] := 65;
        WriteLn('miss var-param-write')
      except
        on E: ERangeError do WriteLn('var-param-write')
      end;
      try
        X := S[I];
        WriteLn('miss var-param-read')
      except
        on E: ERangeError do WriteLn('var-param-read')
      end
    end;

    procedure ByValue(const S: string; I: Int);
    begin
      try
        X := S[I];
        WriteLn('miss value-param-read')
      except
        on E: ERangeError do WriteLn('value-param-read')
      end
    end;

    procedure Captured(I: Int);
    var
      L: string;
      procedure Inner();
      begin
        try
          L[I] := 65;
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
        L[I - 1] := 90;
        WriteLn('cap-ok ', L)
      end;
    begin
      L := 'ab';
      Inner()
    end;

    begin
      G := 'abc';
      I := 3;
      Probe('global-read', procedure begin X := G[I] end);
      Probe('global-write', procedure begin G[I] := 65 end);
      I := -1;
      Probe('global-neg', procedure begin X := G[I] end);
      I := 0;
      Probe('empty-read', procedure begin X := E[I] end);
      Probe('empty-write', procedure begin E[I] := 65 end);
      R.S := 'ab';
      I := 2;
      Probe('rec-write', procedure begin R.S[I] := 65 end);
      Probe('rec-read', procedure begin X := R.S[I] end);
      SA[1] := 'ab';
      Probe('elem-write', procedure begin SA[1][I] := 65 end);
      Probe('elem-read', procedure begin X := SA[1][I] end);
      SetLength(DA, 1);
      DA[0] := 'ab';
      Probe('dyn-elem-write', procedure begin DA[0][I] := 65 end);
      Probe('dyn-elem-read', procedure begin X := DA[0][I] end);
      I := 3;
      Probe('call-result', procedure begin X := Make()[I] end);
      I := 5;
      Probe('typed-const', procedure begin X := Greeting[I] end);
      I := 3;
      Probe('inc', procedure begin Inc(G[I]) end);
      Probe('address', procedure begin P := @G[I] end);
      Box := TBox.Create();
      Box.FName := 'ab';
      Box.Probe(2);
      Probe('obj-field', procedure begin Box.FName[I] := 65 end);
      Local(2);
      ByVar(G, 3);
      ByValue(G, 3);
      Captured(2);
      I := 2;
      G[I] := 90;
      I := 0;
      G[I] := 89;
      WriteLn('ok ', G, ' ', Make()[2] - 48, ' ', Greeting[4])
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'global-read' + LE + 'global-write' + LE + 'global-neg' + LE +
    'empty-read' + LE + 'empty-write' + LE +
    'rec-write' + LE + 'rec-read' + LE +
    'elem-write' + LE + 'elem-read' + LE +
    'dyn-elem-write' + LE + 'dyn-elem-read' + LE +
    'call-result' + LE + 'typed-const' + LE +
    'inc' + LE + 'address' + LE +
    'self-write' + LE + 'self-read' + LE + 'obj-field' + LE +
    'local-write' + LE + 'local-read' + LE +
    'var-param-write' + LE + 'var-param-read' + LE + 'value-param-read' + LE +
    'cap-write' + LE + 'cap-read' + LE + 'cap-ok aZ' + LE +
    'ok YbZ 3 111' + LE, 0);
end;

procedure TE2EStrBoundsTests.TestRun_StringIndexKinds_Boundaries;
const
  Src = '''
    program StrBoundsKinds;
    uses SysUtils;
    type
      TProc = reference to procedure;
    var
      S: string;
      I8: Int8;
      U64: UInt64;
      I64: Int64;
      U16: UInt16;
      X: Int;
      P: PChar;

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
      S := 'abcd';
      I8 := 3;
      S[I8] := 68;
      I8 := 0;
      S[I8] := 65;
      I8 := -1;
      Probe('int8-neg', procedure begin S[I8] := 1 end);
      I8 := 4;
      Probe('int8-high', procedure begin X := S[I8] end);
      U64 := High(UInt64);
      Probe('uint64', procedure begin X := S[U64] end);
      I64 := $100000001;
      Probe('int64-trunc', procedure begin X := S[I64] end);
      U16 := 4;
      Probe('uint16', procedure begin X := S[U16] end);
      P := PChar(S);
      I64 := 4;
      X := P[I64];
      WriteLn('pchar ', X);
      WriteLn('ok ', S)
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    'int8-neg' + LE + 'int8-high' + LE + 'uint64' + LE + 'int64-trunc' + LE +
    'uint16' + LE + 'pchar 0' + LE + 'ok AbcD' + LE, 0);
end;

procedure TE2EStrBoundsTests.TestDebug_StringCallResult_NoLeak;
begin
  AssertLeakFreeOnAll('''
    program StrCallNoLeak;
    uses SysUtils;
    type
      TProc = reference to procedure;
      TRec = record S: string; end;
    var
      I, X, Caught: Int;
    function Make(): string; begin Result := IntToStr(123) + 'x' end;
    function MakeRec(): TRec; begin Result.S := IntToStr(45) + 'y' end;
    procedure Probe(AP: TProc);
    begin
      try AP() except on E: ERangeError do Caught := Caught + 1 end
    end;
    begin
      I := 9;
      Probe(procedure begin X := Make()[I] end);
      Probe(procedure begin X := MakeRec().S[I] end);
      Probe(procedure begin X := Ord(Make()[I]) + Ord(Make()[0]) end);
      WriteLn('caught ', Caught)
    end.
    ''', 'caught 3');
end;

procedure TE2EStrBoundsTests.TestRun_StringNoSysUtils_ExitCode201;
const
  Src = '''
    program StrBoundsNoSysUtils;
    var
      S: string;
      I: Int;
    begin
      S := 'ab';
      I := 1;
      WriteLn(S[I]);
      I := 2;
      WriteLn(S[I]);
      WriteLn('not reached')
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertRunsOnAll(Src,
    '98' + LE + 'Runtime error 201: range check error' + LE, 201);
end;

initialization
  RegisterTest(TE2EStrBoundsTests);

end.
