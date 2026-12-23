{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.nestedshadow;

{ A nested routine named like a built-in routine runs when called
  (BUG-20261113-nested-builtin-routine-shadow-ignored): before the fix the
  built-in ran instead, with no diagnostic.  cp.test.nestedshadow pins the
  call symbol on both ISAs. }

interface

uses
  SysUtils, Classes, blaise.testing, cp.test.e2e.base;

type
  TE2ENestedShadowTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_NestedRoutinesNamedLikeBuiltins_Run;
    { WriteLn(B:6) lowers to calls of the built-ins Copy and Ord; a nested
      Copy or Ord in the same routine must not capture them }
    procedure TestRun_FormattedBoolean_IgnoresNestedCopyAndOrd;
    { ADR-0147: a program-level routine named like a built-in routine is
      the one called; System.Name still names the built-in }
    procedure TestRun_ProgramRoutinesNamedLikeBuiltins_Run;
    { the calls the compiler generates (New, Dispose, WriteLn(X:W),
      CreateFmt, an open-array index check) still reach the built-ins }
    procedure TestRun_GeneratedCalls_IgnoreProgramRoutines;
    { a nested routine hides a method, its parameters the same or not, a
      static or inherited one, and a procedural field of the class; Self.Name
      still names the member (BUG-20261223-method-hides-nested-routine) }
    procedure TestRun_NestedRoutinesNamedLikeMembers_Run;
  end;

implementation

procedure TE2ENestedShadowTests.SetUp;
begin
  inherited SetUp();
  Self.SetUpScratch('compiler/target/test-e2e-nestedshadow');
end;

procedure TE2ENestedShadowTests.TestRun_NestedRoutinesNamedLikeBuiltins_Run;
const
  Src =
    'program p;'#10 +
    'procedure Outer;'#10 +
    '  function Length(const S: string): Int32;'#10 +
    '  begin'#10 +
    '    Result := 99;'#10 +
    '  end;'#10 +
    '  function Copy(const S: string; A, B: Int32): string;'#10 +
    '  begin'#10 +
    '    Result := ''mycopy'';'#10 +
    '  end;'#10 +
    '  function Sqrt(X: Float64): Float64;'#10 +
    '  begin'#10 +
    '    Result := 42.0;'#10 +
    '  end;'#10 +
    '  function Abs(X: Int32): Int32;'#10 +
    '  begin'#10 +
    '    Result := 1000;'#10 +
    '  end;'#10 +
    '  procedure SetLength(var S: string; N: Int32);'#10 +
    '  begin'#10 +
    '    S := ''mysetlen'';'#10 +
    '  end;'#10 +
    'var'#10 +
    '  S: string;'#10 +
    '  D: Float64;'#10 +
    'begin'#10 +
    '  WriteLn(Length(''abc''));'#10 +
    '  WriteLn(Copy(''abcdef'', 1, 2));'#10 +
    '  D := Sqrt(4.0);'#10 +
    '  WriteLn(Trunc(D));'#10 +
    '  WriteLn(Abs(-3));'#10 +
    '  S := ''x'';'#10 +
    '  SetLength(S, 3);'#10 +
    '  WriteLn(S);'#10 +
    '  Copy(''discarded'', 0, 1);'#10 +
    'end;'#10 +
    'begin'#10 +
    '  Outer();'#10 +
    '  WriteLn(Length(''abc''), '' '', Copy(''abcdef'', 1, 2));'#10 +
    'end.'#10;
var
  Output: string;
  RCode: Int;
  OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  OK := CompileAndRun(Src, Output, RCode);
  AssertTrue('compile+run: ' + Output, OK);
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('nested routines run; outside Outer the built-ins do',
    '99' + LineEnding + 'mycopy' + LineEnding + '42' + LineEnding +
    '1000' + LineEnding + 'mysetlen' + LineEnding + '3 bc' + LineEnding,
    Output);
end;

procedure TE2ENestedShadowTests.TestRun_FormattedBoolean_IgnoresNestedCopyAndOrd;
const
  Src =
    'program p;'#10 +
    'procedure Outer;'#10 +
    '  function Copy(const S: string; A, B: Int32): string;'#10 +
    '  begin'#10 +
    '    Result := ''mycopy'';'#10 +
    '  end;'#10 +
    '  function Ord(B: Boolean): Int32;'#10 +
    '  begin'#10 +
    '    Result := 0;'#10 +
    '  end;'#10 +
    '  function IntToStr(N: Int32): string;'#10 +
    '  begin'#10 +
    '    Result := ''myint'';'#10 +
    '  end;'#10 +
    'var'#10 +
    '  B: Boolean;'#10 +
    '  N: Int32;'#10 +
    'begin'#10 +
    '  B := True;'#10 +
    '  N := 7;'#10 +
    '  WriteLn(''['', B:6, ''|'', N:3, '']'');'#10 +
    'end;'#10 +
    'begin'#10 +
    '  Outer();'#10 +
    'end.'#10;
var
  Output: string;
  RCode: Int;
  OK: Boolean;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  OK := CompileAndRun(Src, Output, RCode);
  AssertTrue('compile+run: ' + Output, OK);
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('the formatting built-ins are System''s',
    '[  True|  7]' + LineEnding, Output);
end;

procedure TE2ENestedShadowTests.TestRun_ProgramRoutinesNamedLikeBuiltins_Run;
const
  Src = '''
    program p;
    uses SysUtils;
    function FileExists(const AName: string): Boolean;
    begin
      Result := True;
    end;
    function Length(const S: string): Int32;
    begin
      Result := 99;
    end;
    function Succ(X: Int32): Int32;
    begin
      Result := X + 10;
    end;
    procedure SetLength(var S: string; N: Int32);
    begin
      S := 'mysetlen';
    end;
    var
      S: string;
    begin
      WriteLn(FileExists('/blaise-none-xyz'));
      WriteLn(System.FileExists('/blaise-none-xyz'));
      WriteLn(Length('abc'), ' ', System.Length('abc'));
      WriteLn(Succ(1));
      SetLength(S, 3);
      WriteLn(S);
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('the program''s routines; System.Name the built-ins',
    'True' + LineEnding + 'False' + LineEnding + '99 3' + LineEnding +
    '11' + LineEnding + 'mysetlen' + LineEnding, Output);
end;

procedure TE2ENestedShadowTests.TestRun_GeneratedCalls_IgnoreProgramRoutines;
const
  Src = '''
    program gencalls;
    uses SysUtils;
    type
      TRec = record
        A: Int32;
      end;
      PRec = ^TRec;
    function GetMem(N: Int): Pointer;
    begin
      Result := nil;
    end;
    procedure FreeMem(P: Pointer);
    begin
      WriteLn('my FreeMem');
    end;
    procedure ZeroMem(P: Pointer; N: Int);
    begin
      WriteLn('my ZeroMem');
    end;
    function Format(const F: string; const Args: array of const): string;
    begin
      Result := 'my Format';
    end;
    function Copy(const S: string; I, N: Int): string;
    begin
      Result := 'my Copy';
    end;
    function High(const A: array of Int32): Int;
    begin
      Result := 100;
    end;
    function Fourth(const A: array of Int32): Int32;
    begin
      Result := A[3];
    end;
    var
      P: PRec;
      E: Exception;
    begin
      New(P);
      P^.A := 7;
      WriteLn(P^.A);
      Dispose(P);
      WriteLn(True:6, '|', 42:4, '|');
      E := Exception.CreateFmt('%d items', [3]);
      WriteLn(E.Message);
      try
        WriteLn(Fourth([1, 2, 3]));
      except
        on ERangeError do
          WriteLn('range error');
      end;
    end.
    ''';
var
  Output: string;
  RCode: Int;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit; end;
  AssertTrue('compile+run: ' + Output, CompileAndRun(Src, Output, RCode));
  AssertEquals('exit 0', 0, RCode);
  AssertEquals('every generated call reaches the built-in',
    '7' + LineEnding + '  True|  42|' + LineEnding + '3 items' + LineEnding +
    'range error' + LineEnding, Output);
end;

procedure TE2ENestedShadowTests.TestRun_NestedRoutinesNamedLikeMembers_Run;
const
  Src =
    '''
    program P;
    type
      TProc = procedure(const S: string);
      TBase = class
        procedure Inherited1(X: Int);
      end;
      TA = class(TBase)
        N: Int;
        Handler: TProc;
        procedure Check(const S: string);
        procedure Other();
        function Get(X: Int): Int;
        static procedure Stat();
        procedure Free1();
        procedure Run();
      end;

    procedure TBase.Inherited1(X: Int);
    begin
      WriteLn('method Inherited1')
    end;

    procedure TA.Check(const S: string);
    begin
      WriteLn('method Check ', S)
    end;

    procedure TA.Other();
    begin
      WriteLn('method Other')
    end;

    function TA.Get(X: Int): Int;
    begin
      Result := -X
    end;

    static procedure TA.Stat();
    begin
      WriteLn('method Stat')
    end;

    procedure TA.Free1();
    begin
      WriteLn('method Free1')
    end;

    procedure TA.Run();
    var
      Count: Int;
      Q: reference to procedure();

      procedure Check(const S: string);
      begin
        WriteLn('nested Check ', S)
      end;

      procedure Other(X: Int);
      begin
        WriteLn('nested Other ', X)
      end;

      function Get(X: Int): Int;
      begin
        Count := Count + 1;
        if X = 0 then
          Result := 100
        else
          Result := Get(X - 1) + 1
      end;

      procedure Stat();
      begin
        Check('from Stat')
      end;

      procedure Handler(const S: string);
      begin
        WriteLn('nested Handler ', S)
      end;

      procedure Inherited1(X: Int);
      begin
        WriteLn('nested Inherited1 ', X)
      end;

    begin
      Count := 0;
      Check('a');
      Other(1);
      WriteLn(Get(3), ' ', Count);
      Stat();
      Handler('h');
      Inherited1(2);
      Q := procedure()
        begin
          Check('q');
          WriteLn(Get(1))
        end;
      Q();
      Self.Check('b');
      Self.Other();
      WriteLn(Self.Get(3));
      Free1()
    end;

    var
      A: TA;
    begin
      A := TA.Create();
      A.Run()
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRunsOnAll(Src,
    'nested Check a' + LineEnding +
    'nested Other 1' + LineEnding +
    '103 4' + LineEnding +
    'nested Check from Stat' + LineEnding +
    'nested Handler h' + LineEnding +
    'nested Inherited1 2' + LineEnding +
    'nested Check q' + LineEnding +
    '101' + LineEnding +
    'method Check b' + LineEnding +
    'method Other' + LineEnding +
    '-3' + LineEnding +
    'method Free1' + LineEnding, 0);
end;

initialization
  RegisterTest(TE2ENestedShadowTests);

end.
