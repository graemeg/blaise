{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.newdispose;

{ E2E tests for New(P) and Dispose(P): New hands back zeroed storage, and
  Dispose releases the record's managed fields before freeing it. }

interface

uses
  classes, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2ENewDisposeTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    { a record with a string, a dynamic array, an object and a nested
      record: zero after New, its object destroyed by Dispose, and a field
      and a var parameter as the pointer }
    procedure TestRun_ManagedRecord_ZeroedAndReleased;
    { pointers to a string, an Int64 and an object }
    procedure TestRun_PointerToStringScalarAndObject;
    { the --debug tracker finds nothing live at exit }
    procedure TestRun_Dispose_LeakFree;
    { Dispose of a call result and of a typecast list element evaluates
      the argument once }
    procedure TestRun_DisposeOfExpression_EvaluatedOnce;
  end;

implementation

const
  SrcManaged =
    '''
    program ND;
    type
      TTracer = class
        Name: string;
        destructor Destroy(); override;
      end;
      TPt = record X, Y: Int32; Tag: string; end;
      TRec = record
        S: string;
        N: Int64;
        L: array of Int32;
        Obj: TTracer;
        Pt: TPt;
      end;
      PRec = ^TRec;
      THolder = class
        Item: PRec;
      end;
    destructor TTracer.Destroy();
    begin
      WriteLn('destroy ', Name);
      inherited Destroy();
    end;
    procedure Fill(var Q: PRec; const AName: string);
    begin
      New(Q);
      Q^.S := 'rec-' + AName;
      Q^.N := 42;
      SetLength(Q^.L, 3);
      Q^.L[2] := 7;
      Q^.Obj := TTracer.Create();
      Q^.Obj.Name := AName;
      Q^.Pt.Tag := 'tag-' + AName;
    end;
    var
      P: PRec;
      H: THolder;
    begin
      New(P);
      WriteLn('[', P^.S, '] ', P^.N, ' ', Length(P^.L), ' ', P^.Obj = nil, ' ',
        P^.Pt.X, ' [', P^.Pt.Tag, ']');
      Dispose(P);
      Fill(P, 'a');
      WriteLn(P^.S, ' ', P^.N, ' ', P^.L[2], ' ', P^.Pt.Tag);
      Dispose(P);
      WriteLn('after a');
      H := THolder.Create();
      Fill(H.Item, 'b');
      WriteLn(H.Item^.Obj.Name);
      Dispose(H.Item);
      WriteLn('done');
    end.
    ''';

procedure TE2ENewDisposeTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-newdispose')
end;

procedure TE2ENewDisposeTests.TestRun_ManagedRecord_ZeroedAndReleased;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(SrcManaged,
    '[] 0 0 True 0 []' + LineEnding +
    'rec-a 42 7 tag-a' + LineEnding +
    'destroy a' + LineEnding +
    'after a' + LineEnding +
    'b' + LineEnding +
    'destroy b' + LineEnding +
    'done' + LineEnding, 0);
end;

procedure TE2ENewDisposeTests.TestRun_PointerToStringScalarAndObject;
const
  Src =
    '''
    program NP;
    type
      TTracer = class
        destructor Destroy(); override;
      end;
      PStr = ^string;
      PI64 = ^Int64;
      PObj = ^TTracer;
    destructor TTracer.Destroy();
    begin
      WriteLn('destroy');
      inherited Destroy();
    end;
    var
      S: PStr;
      I: PI64;
      O: PObj;
    begin
      New(S);
      New(I);
      New(O);
      WriteLn('[', S^, '] ', I^, ' ', O^ = nil);
      S^ := 'x' + IntToStr(1);
      I^ := -5;
      O^ := TTracer.Create();
      WriteLn(S^, ' ', I^);
      Dispose(S);
      Dispose(I);
      Dispose(O);
      WriteLn('end');
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, '[] 0 True' + LineEnding + 'x1 -5' + LineEnding +
    'destroy' + LineEnding + 'end' + LineEnding, 0);
end;

procedure TE2ENewDisposeTests.TestRun_Dispose_LeakFree;
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertLeakFreeOnAll(SrcManaged, 'done');
end;

procedure TE2ENewDisposeTests.TestRun_DisposeOfExpression_EvaluatedOnce;
const
  Src =
    '''
    program NE;
    uses Generics.Collections;
    type
      TTracer = class
        Name: string;
        destructor Destroy(); override;
      end;
      TRec = record Obj: TTracer; S: string; end;
      PRec = ^TRec;
    destructor TTracer.Destroy();
    begin
      WriteLn('destroy ', Name);
      inherited Destroy();
    end;
    var
      Calls: Int32;
      Held: PRec;
    function Make(const AName: string): PRec;
    begin
      New(Result);
      Result^.Obj := TTracer.Create();
      Result^.Obj.Name := AName;
      Result^.S := 's' + AName;
    end;
    function Take(): PRec;
    begin
      Inc(Calls);
      Result := Held;
    end;
    procedure Run();
    var
      L: TList<Pointer>;
      I: Int32;
    begin
      Held := Make('held');
      Dispose(Take());
      WriteLn('calls ', Calls);
      L := TList<Pointer>.Create();
      L.Add(Make('a'));
      L.Add(Make('b'));
      for I := 0 to L.Count - 1 do
        Dispose(PRec(L[I]));
      WriteLn('end');
    end;
    begin
      Run();
    end.
    ''';
begin
  if not ToolchainAvailable() then begin Ignore('toolchain unavailable'); Exit end;
  AssertRTLRunsOnAll(Src, 'destroy held' + LineEnding + 'calls 1' +
    LineEnding + 'destroy a' + LineEnding + 'destroy b' + LineEnding +
    'end' + LineEnding, 0);
end;

initialization
  RegisterTest(TE2ENewDisposeTests);

end.
