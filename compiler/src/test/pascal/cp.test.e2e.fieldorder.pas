{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.fieldorder;

{ The order of a write to a field: 'Recv.F := V' and 'P()^ := V' evaluate a
  receiver that contains a call first, then the value, and form the address of
  the field last (ADR-0153).  Two of the programs are generated: every type a
  field can have, through every kind of receiver, because each code generator
  has a separate store for most types. }

interface

uses
  SysUtils, StrUtils, Generics.Collections, blaise.testing, cp.test.e2e.base;

type
  TE2EFieldOrderTests = class(TE2ETestCase)
  private
    { ATemplate once for each type: $N is a short name, $T the type, $V an
      expression that makes a value, $X the text of that value, and
      $C[place] the text of what the place holds }
    function EachType(const ATemplate: string): string;
  protected
    procedure SetUp; override;
  published
    { the receiver's call runs before the value's, for every type }
    procedure TestRun_ReceiverBeforeValue_EveryType;
    { a value that resizes or drops the array the field lies in, replaces the
      object it lies in, or raises: the write lands in what the value left, or
      raises, and nothing leaks }
    procedure TestDebug_ValueMovesTheTarget_EveryType;
    { the trace of the same hazards, with the destructors they run }
    procedure TestDebug_ValueMovesTheTarget_Trace;
    { @Obj().F and P := @O.F of a method-pointer field: the address of the
      field, which x86-64 took for the forming of a method pointer }
    procedure TestRun_AddressOfMethodPointerField;
    { a statement whose designator goes on past an element of a field of a
      call's result: Get().Arr[I].F := V, Get().Arr[I].M() }
    procedure TestDebug_ChainPastElementOfCallResult;
    { a getter on the way to the place -- of a property, an indexed or a
      default one, one that returns an array, one of an interface -- runs
      once, in its turn }
    procedure TestDebug_GetterInReceiver_RunsOnce;
    { other values on the way: a [Weak] reference whose object the value
      drops, a getter or a function that returns a record, a static array
      of records }
    procedure TestDebug_ValuesOnThePath_ReadOnce;
    { P[J]^ := V where locating the pointer raises, before the value or
      because of it: the value is released }
    procedure TestDebug_PointerInArray_RaisesNoLeak;
    { a receiver or a pointer without a call is read after the value, which
      may make or replace what it names; a cast is not a call, an 'as' is
      evaluated in its turn }
    procedure TestDebug_ReceiverWithoutCall_ReadAfterValue;
    { an element of an array inside an array that the value resizes or drops }
    procedure TestDebug_NestedElement_FollowsTheValue;
    { an interface, or a record a call returns, stored in a static array of
      static arrays: x86-64 wrote it elsewhere }
    procedure TestDebug_NestedStaticArray_InterfaceAndRecordCall;
    { and past a dereference: Get().P^.F := V, GetArr()^[I] := V, and an
      element of a grid, D[I].M[J, K] := V }
    procedure TestDebug_ChainPastDereference;
    { a statement chain past a dereference, whatever it starts with: A.B.P^,
      A[I].P^, P^^, P^.Fn(X)^, O.GetFn()(X)^ }
    procedure TestDebug_ChainPastDereference_EveryRoot;
    { an index that moves the arrays on the way, with a value that runs
      nothing; and each level of a write is checked as it is reached }
    procedure TestDebug_IndexMovesTheArrays;
    { an element reached through a pointer or a cast that calls nothing: both
      are read after the value.  An inner dynamic array is the one the
      statement found (ADR-0134) }
    procedure TestDebug_ElementThroughPointer_ReadAfterValue;
    { a read whose index moves the array its receiver lies in }
    procedure TestDebug_ReadPastMovingIndex;
  end;

implementation

const
  LE = #10;
  { name | type | value | check | text of the value; '~' is the place }
  FieldTypes: array[0..21] of string = (
    'I|Int|41 + One()|IntToStr(~)|42',
    'I32|Int32|Int32(41 + One())|IntToStr(~)|42',
    'B|Byte|Byte(41 + One())|IntToStr(~)|42',
    'Bo|Boolean|One() = 1|BoolS(~)|T',
    'D|Float64|1.5 + One()|FloatToStr(~)|2.5',
    'Sg|Float32|2.5 + One()|FloatToStr(~)|3.5',
    'S|string|''s'' + IntToStr(One())|~|s1',
    'O|TOb|MkO(41 + One())|ObjS(~)|42',
    'If|II|MkO(41 + One())|IntfS(~)|42',
    'R|TR|MkR(One())|IntToStr(~.X + ~.Y)|92',
    'Rs|TRs|MkRs(One())|~.S + IntToStr(~.N)|r17',
    'E|TE|TE(One())|IntToStr(Ord(~))|1',
    'St|TSt|MkSt()|BoolS(e2 in ~)|T',
    'Sj|TSj|MkSj(One())|BoolS(41 in ~)|T',
    'A|TA|MkA(One())|IntToStr(~[0] + ~[1])|10',
    'As|TAs|MkAs(One())|~[0] + ~[1]|a1b1',
    'Dy|TDy|MkDy(One())|DyS(~)|d1x',
    'P|PInt|PInt(@GI)|BoolS(~ = PInt(@GI))|T',
    'Pr|TPr|MkPr()|BoolS(Assigned(~))|T',
    'Mp|TMp|MkMp()|BoolS(Assigned(~))|T',
    'Rf|TRf|MkRf(One())|RfS(~)|3',
    'Mc|TMc|MkMc()|BoolS(~ <> nil)|T');

  TypeDecls = '''
    uses SysUtils;
    type
      TE = (e0, e1, e2);
      TSt = set of TE;
      TSj = set of Byte;
      PInt = ^Int;
      TR = record X, Y: Int; end;
      TRs = record S: string; N: Int; end;
      TA = array[0..1] of Int;
      TAs = array[0..1] of string;
      TDy = array of string;
      II = interface function Id(): Int; end;
      TOb = class(TObject, II)
        N: Int;
        function Id(): Int;
        procedure M();
        destructor Destroy; override;
      end;
      TMc = class of TOb;
      TPr = procedure;
      TMp = procedure of object;
      TRf = reference to function(): Int;

    ''';

  Helpers = '''
    var
      T: string;
      Mode, Alive, Checked: Int;
      GI: Int;
      Kept: TOb;
    function TOb.Id(): Int; begin Result := N; end;
    procedure TOb.M(); begin end;
    destructor TOb.Destroy; begin Dec(Alive); inherited Destroy(); end;
    function MkO(A: Int): TOb;
    begin Result := TOb.Create(); Result.N := A; Inc(Alive); end;
    function KeepO(N: Int): TOb;
    begin Kept := MkO(N); Result := Kept; end;
    function One(): Int; begin Result := 1; end;
    function BoolS(B: Boolean): string;
    begin if B then Result := 'T' else Result := 'F'; end;
    function ObjS(O: TOb): string;
    begin if O = nil then Result := 'nil' else Result := IntToStr(O.N); end;
    function IntfS(O: II): string;
    begin if O = nil then Result := 'nil' else Result := IntToStr(O.Id()); end;
    function MkR(N: Int): TR;
    begin Result.X := 40 + N; Result.Y := 50 + N; end;
    function MkRs(N: Int): TRs;
    begin Result.S := 'r' + IntToStr(N); Result.N := 7; end;
    function MkSt(): TSt; begin Result := [e2]; end;
    function MkSj(N: Int): TSj; begin Result := [40 + N, 200]; end;
    function MkA(N: Int): TA; begin Result[0] := N; Result[1] := 9; end;
    function MkAs(N: Int): TAs;
    begin Result[0] := 'a' + IntToStr(N); Result[1] := 'b' + IntToStr(N); end;
    function MkDy(N: Int): TDy;
    begin SetLength(Result, 2); Result[0] := 'd' + IntToStr(N); Result[1] := 'x'; end;
    function DyS(const V: TDy): string;
    begin if Length(V) = 0 then Result := 'empty' else Result := V[0] + V[1]; end;
    procedure Plain; begin end;
    function MkPr(): TPr; begin Result := @Plain; end;
    function MkMp(): TMp; begin KeepO(3); Result := @Kept.M; end;
    function MkRf(N: Int): TRf;
    var S: string;
    begin
      S := 'c' + IntToStr(N);
      Result := function(): Int begin Result := Length(S) + N; end;
    end;
    function RfS(R: TRf): string;
    begin if Assigned(R) then Result := IntToStr(R()) else Result := 'nil'; end;
    function MkMc(): TMc; begin Result := TOb; end;

    ''';

procedure TE2EFieldOrderTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-fieldorder');
end;

function TE2EFieldOrderTests.EachType(const ATemplate: string): string;
var
  Parts: TList<string>;
  SB: TStringBuilder;
  S, Place: string;
  K, At, Stop: Int;
begin
  SB := TStringBuilder.Create();
  for K := 0 to High(FieldTypes) do
  begin
    Parts := SplitChar(FieldTypes[K], Ord('|'));
    S := ATemplate;
    At := Pos('$C[', S);
    while At >= 0 do
    begin
      Stop := Pos(']$', S);
      Place := Copy(S, At + 3, Stop - At - 3);
      S := Copy(S, 0, At) + ReplaceAll(Parts[3], '~', Place) +
        Copy(S, Stop + 2, Length(S));
      At := Pos('$C[', S);
    end;
    S := ReplaceAll(S, '$N', Parts[0]);
    S := ReplaceAll(S, '$T', Parts[1]);
    S := ReplaceAll(S, '$V', Parts[2]);
    S := ReplaceAll(S, '$X', Parts[4]);
    SB.Append(S);
  end;
  Result := SB.ToString();
end;

procedure TE2EFieldOrderTests.TestRun_ReceiverBeforeValue_EveryType;
begin
  AssertRunsOnAll('program FieldOrder;' + LE + TypeDecls +
    EachType('  P$N = ^$T;' + LE) +
    '  TRec = record' + LE + EachType('    F$N: $T;' + LE) + '  end;' + LE +
    '  PRec = ^TRec;' + LE +
    '  TC = class' + LE + EachType('    F$N: $T;' + LE) +
    '    Rec: TRec; Inner: TC;' + LE +
    EachType('    procedure Set$N(AV: $T);' + LE +
      '    property G$N: $T read F$N write F$N;' + LE +
      '    property H$N: $T read F$N write Set$N;' + LE) +
    '  end;' + LE + 'var G: TC; D: array of TRec; O: array of TC;' + LE +
    Helpers + '''
    function GetG(): TC; begin T := T + 'r'; Result := G; end;
    function I(N: Int): Int; begin T := T + 'r'; Result := N; end;
    function RecPtr(): PRec; begin T := T + 'r'; Result := @D[1]; end;
    procedure Check(const AWhat: string);
    begin
      Inc(Checked);
      if T <> 'rv' then WriteLn(AWhat, ': ', T);
      T := '';
    end;

    ''' + EachType('''
    procedure TC.Set$N(AV: $T); begin F$N := AV; end;
    function V$N(): $T; begin T := T + 'v'; Result := $V; end;
    function Q$N(): P$N; begin T := T + 'r'; Result := @G.F$N; end;
    procedure Do$N();
    begin
      GetG().F$N := V$N(); Check('object $N');
      GetG().Inner.F$N := V$N(); Check('chain $N');
      GetG().Rec.F$N := V$N(); Check('record $N');
      GetG().G$N := V$N(); Check('field property $N');
      GetG().H$N := V$N(); Check('setter property $N');
      D[I(1)].F$N := V$N(); Check('array of records $N');
      O[I(1)].F$N := V$N(); Check('array of objects $N');
      RecPtr()^.F$N := V$N(); Check('pointer to record $N');
      Q$N()^ := V$N(); Check('pointer $N');
    end;

    ''') + '''
    begin
      G := TC.Create(); G.Inner := TC.Create();
      SetLength(D, 2); SetLength(O, 2); O[1] := TC.Create();

    ''' + EachType('  Do$N();' + LE) +
    '  WriteLn(''checked '', Checked);' + LE + 'end.' + LE,
    'checked ' + IntToStr(9 * Length(FieldTypes)) + LE, 0);
end;

procedure TE2EFieldOrderTests.TestDebug_ValueMovesTheTarget_EveryType;
begin
  AssertLeakFreeOnAll('program FieldMoves;' + LE + TypeDecls +
    EachType('  P$N = ^$T; TW$N = array of $T;' + LE) +
    '  TRec = record' + LE + EachType('    F$N: $T;' + LE) + '  end;' + LE +
    '  TC = class' + LE + EachType('    F$N: $T;' + LE) +
    '    [Weak] FWo: TOb;' + LE + '    [Weak] FWi: II;' + LE +
    '    [Unretained] FUo: TOb;' + LE +
    '    Rec: TRec; Inner: TC;' + LE + '  end;' + LE +
    'var G, N: TC; D: array of TRec; M: array of array of TRec;' + LE +
    EachType('  Z$N: array of $T;' + LE + '  W$N: array of TW$N; H$N: TW$N;' + LE) +
    Helpers + '''
    procedure Reset();
    begin
      G := TC.Create(); G.Inner := TC.Create(); N := nil; Kept := nil;
      D := nil; SetLength(D, 2);
      M := nil; SetLength(M, 2); SetLength(M[1], 2);
    end;
    { runs inside the evaluation of each value }
    procedure Shake();
    begin
      case Mode of
        1: begin SetLength(D, 3000); SetLength(M, 3000); SetLength(M[1], 3000); end;
        2: begin D := nil; M := nil; end;
        3: begin N := TC.Create(); N.Inner := TC.Create(); G := N; end;
        4: raise Exception.Create('boom');
      end;
    end;
    function GetG(): TC; begin Result := G; end;
    function I(N: Int): Int; begin Result := N; end;
    procedure Check(const AWhat, AGot, AWant: string);
    begin
      Inc(Checked);
      if AGot <> AWant then
      begin
        WriteLn(Mode, ' ', AWhat, ': ', AGot, ', not ', AWant);
        Dec(Checked);
      end;
    end;
    function Want(const AText: string; AInArray: Boolean): string;
    begin
      Result := AText;
      if Mode = 4 then Result := 'boom'
      else if AInArray and (Mode = 2) then Result := 'Range check error';
    end;

    function VWo(): TOb; begin Result := KeepO(42); Shake(); end;
    function VWi(): II; begin Result := KeepO(42); Shake(); end;
    procedure DoNonOwning();
    var R: string; K: TC;
    begin
      Reset(); K := G;
      try G.FWo := VWo(); R := ObjS(G.FWo) except on E: Exception do R := E.Message end;
      Check('G.F weak', R, Want('42', False));
      Reset(); K := G;
      try GetG().FWo := VWo(); R := ObjS(K.FWo) except on E: Exception do R := E.Message end;
      Check('GetG().F weak', R, Want('42', False));
      Reset(); K := G;
      try G.FWi := VWi(); R := IntfS(G.FWi) except on E: Exception do R := E.Message end;
      Check('G.F weak interface', R, Want('42', False));
      Reset(); K := G;
      try GetG().FWi := VWi(); R := IntfS(K.FWi) except on E: Exception do R := E.Message end;
      Check('GetG().F weak interface', R, Want('42', False));
      Reset(); K := G;
      try G.FUo := VWo(); R := ObjS(G.FUo) except on E: Exception do R := E.Message end;
      Check('G.F unretained', R, Want('42', False));
      Reset(); K := G;
      try GetG().FUo := VWo(); R := ObjS(K.FUo) except on E: Exception do R := E.Message end;
      Check('GetG().F unretained', R, Want('42', False));
    end;

    ''' + EachType('''
    function V$N(): $T;
    begin
      Result := $V;
      Shake();
      case Mode of
        1: begin SetLength(Z$N, 3000); SetLength(W$N, 3000); SetLength(W$N[1], 3000); end;
        2: begin Z$N := nil; W$N := nil; end;
      end;
    end;
    function Q$N(): P$N; begin Result := @GetG().F$N; end;
    procedure Reset$N();
    begin
      Reset();
      Z$N := nil; SetLength(Z$N, 2);
      W$N := nil; SetLength(W$N, 2); SetLength(W$N[1], 2);
    end;
    procedure Do$N();
    var R: string; K: TC;
    begin
      Reset$N();
      try D[I(1)].F$N := V$N(); R := $C[D[1].F$N]$ except on E: Exception do R := E.Message end;
      Check('D[I(1)].F $N', R, Want('$X', True));
      Reset$N();
      try D[1].F$N := V$N(); R := $C[D[1].F$N]$ except on E: Exception do R := E.Message end;
      Check('D[1].F $N', R, Want('$X', True));
      Reset$N();
      try M[I(1)][I(1)].F$N := V$N(); R := $C[M[1][1].F$N]$ except on E: Exception do R := E.Message end;
      Check('M[I(1)][I(1)].F $N', R, Want('$X', True));
      Reset$N();
      try Z$N[I(1)] := V$N(); R := $C[Z$N[1]]$ except on E: Exception do R := E.Message end;
      Check('Z[I(1)] $N', R, Want('$X', True));
      { an inner dynamic array is the one the statement found (ADR-0134) }
      Reset$N(); H$N := W$N[1];
      try W$N[I(1)][I(1)] := V$N(); R := $C[H$N[1]]$ except on E: Exception do R := E.Message end;
      Check('W[I(1)][I(1)] $N', R, Want('$X', False));
      H$N := nil;
      Reset$N();
      try W$N[I(1)][I(1)] := V$N(); except on E: Exception do R := E.Message end;
      Reset$N();
      try G.F$N := V$N(); R := $C[G.F$N]$ except on E: Exception do R := E.Message end;
      Check('G.F $N', R, Want('$X', False));
      Reset$N();
      try G.Inner.F$N := V$N(); R := $C[G.Inner.F$N]$ except on E: Exception do R := E.Message end;
      Check('G.Inner.F $N', R, Want('$X', False));
      Reset$N();
      try G.Rec.F$N := V$N(); R := $C[G.Rec.F$N]$ except on E: Exception do R := E.Message end;
      Check('G.Rec.F $N', R, Want('$X', False));
      Reset$N(); K := G;
      try GetG().F$N := V$N(); R := $C[K.F$N]$ except on E: Exception do R := E.Message end;
      Check('GetG().F $N', R, Want('$X', False));
      Reset$N(); K := G;
      try GetG().Rec.F$N := V$N(); R := $C[K.Rec.F$N]$ except on E: Exception do R := E.Message end;
      Check('GetG().Rec.F $N', R, Want('$X', False));
      Reset$N(); K := G;
      try GetG().Inner.F$N := V$N(); R := $C[K.Inner.F$N]$ except on E: Exception do R := E.Message end;
      Check('GetG().Inner.F $N', R, Want('$X', False));
      Reset$N(); K := G;
      try Q$N()^ := V$N(); R := $C[K.F$N]$ except on E: Exception do R := E.Message end;
      Check('Q()^ $N', R, Want('$X', False));
      { nothing but the statement holds the object the value replaces }
      Reset$N(); K := nil;
      try GetG().F$N := V$N(); except on E: Exception do R := E.Message end;
      Z$N := nil; W$N := nil;
    end;

    ''') + '''
    begin
      for Mode := 0 to 4 do
      begin
        DoNonOwning();

    ''' + EachType('    Do$N();' + LE) + '''
      end;
      G := nil; N := nil; D := nil; M := nil; Kept := nil;
      WriteLn('alive ', Alive, ' checked ', Checked, ' end');
    end.
    ''',
    'alive 0 checked ' + IntToStr(5 * (12 * Length(FieldTypes) + 6)) + ' end');
end;

procedure TE2EFieldOrderTests.TestDebug_ValueMovesTheTarget_Trace;
begin
  AssertLeakFreeOnAll('''
    program haz;
    uses SysUtils;
    type
      TR = record X: Int; S: string; end;
      T = class
        F: Int;
        S: string;
        C: T;
        A: array[0..1] of TR;
        D: array of TR;
        destructor Destroy; override;
      end;
      PR = ^TR;
    var
      D: array of TR;
      DO_: array of T;
      G, H: T;
      R: TR;
      M: array of array of TR;
    destructor T.Destroy;
    begin
      Write('~', F, ' ');
    end;
    function I(N: Int): Int;
    begin
      Write('i', N, ' ');
      Result := N;
    end;
    function Grow(): Int;
    var K: Int;
    begin
      Write('grow ');
      SetLength(D, 5000);
      for K := 0 to 4999 do D[K].X := 7;
      Result := 42;
    end;
    function GrowS(): string;
    begin
      Grow();
      Result := 'str' + IntToStr(9);
    end;
    function Repl(): Int;
    begin
      Write('repl ');
      DO_[0] := T.Create();
      DO_[0].F := 100;
      Result := 5;
    end;
    function Shrink(): Int;
    begin
      Write('shrink ');
      SetLength(D, 0);
      Result := 1;
    end;
    function DropG(): Int;
    begin
      Write('drop ');
      G := T.Create();
      G.F := 200;
      Result := 6;
    end;
    function DropS(): string;
    begin
      DropG();
      Result := 'q' + IntToStr(6);
    end;
    function GetG(): T;
    begin
      Write('g ');
      Result := G;
    end;
    function GetO(): T;
    begin
      Write('o ');
      Result := T.Create();
      Result.F := 300;
    end;
    function P(): PR;
    begin
      Write('p ');
      Result := @R;
    end;
    function GrowG(): Int;
    begin
      Write('growg ');
      SetLength(G.D, 5000);
      Result := 43;
    end;
    function Boom(): Int;
    begin
      Write('boom ');
      raise Exception.Create('x');
    end;
    begin
      SetLength(D, 2);
      D[I(1)].X := Grow();
      WriteLn('1: ', D[1].X, ' ', Length(D));
      SetLength(D, 2);
      D[I(1)].S := GrowS();
      WriteLn('2: ', D[1].S);
      SetLength(DO_, 1);
      DO_[0] := T.Create();
      DO_[I(0)].F := Repl();
      WriteLn('3: ', DO_[0].F);
      G := T.Create();
      G.F := 1;
      GetG().F := DropG();
      WriteLn('4: ', G.F);
      GetG().S := DropS();
      WriteLn('5: ', G.F, G.S);
      SetLength(G.D, 2);
      G.D[I(1)].X := GrowG();
      WriteLn('6: ', G.D[1].X);
      G.A[I(1)].X := DropG();
      WriteLn('7: ', G.A[1].X);
      GetO().S := 'z' + IntToStr(I(3));
      WriteLn('8');
      P()^.S := 'w' + IntToStr(I(4));
      WriteLn('9: ', R.S);
      SetLength(M, 1);
      SetLength(M[0], 1);
      M[I(0)][I(0)].X := I(8);
      WriteLn('10: ', M[0][0].X);
      try
        SetLength(D, 2);
        D[I(5)].X := I(9);
      except
        on E: Exception do WriteLn('11: ', E.Message);
      end;
      try
        SetLength(D, 2);
        D[I(1)].X := Shrink();
        WriteLn('12: none');
      except
        on E: Exception do WriteLn('12: ', E.Message);
      end;
      H := nil;
      try
        G.C := nil;
        GetO().F := Boom();
      except
        on E: Exception do WriteLn('13: ', E.Message);
      end;
      D := nil; DO_ := nil; M := nil; G := nil; H := nil;
      WriteLn('end');
    end.
    ''',
    'i1 grow 1: 42 5000' + LE +
    'i1 grow 2: str9' + LE +
    'i0 repl ~5 3: 100' + LE +
    'g drop ~6 4: 200' + LE +
    'g drop ~200 5: 200' + LE +
    'i1 growg 6: 43' + LE +
    'i1 drop ~200 7: 6' + LE +
    'o i3 ~300 8' + LE +
    'p i4 9: w4' + LE +
    'i0 i0 i8 10: 8' + LE +
    'i5 11: Range check error' + LE +
    'i1 shrink 12: Range check error' + LE +
    'o boom ~300 13: x' + LE);
end;

procedure TE2EFieldOrderTests.TestRun_AddressOfMethodPointerField;
begin
  AssertRunsOnAll('''
    program MethodPtrAddr;
    type
      TMp = procedure of object;
      PMp = ^TMp;
      T = class
        F: TMp;
        N: Int;
        procedure M();
      end;
    var O: T; P: PMp;
    procedure T.M(); begin WriteLn('m', N); end;
    function G(): T; begin Result := O; end;
    function Q(): PMp; begin Result := @G().F; end;
    begin
      O := T.Create(); O.N := 4; O.F := @O.M;
      P := @O.F; P^();
      P := @G().F; P^();
      P := Q(); P^();
      O := nil;
    end.
    ''', 'm4' + LE + 'm4' + LE + 'm4' + LE, 0);
end;

procedure TE2EFieldOrderTests.TestDebug_ChainPastElementOfCallResult;
begin
  AssertLeakFreeOnAll('''
    program CallChains;
    type
      TSub = record X: Int; A: array[0..1] of string; end;
      TR = record X: Int; S: string; Sub: TSub; end;
      PR = ^TR;
      TPr = procedure(A: Int);
      TC = class
        D: array of TR;
        M: array of array of TR;
        O: array of TC;
        P: array of PR;
        H: array of TPr;
        N: Int;
        function GetIt(I: Int): TC;
        function Me(): TC;
        procedure Go();
        property It[I: Int]: TC read GetIt;
      end;
    var
      G: TC;
      R: TR;
    function TC.GetIt(I: Int): TC; begin Result := O[I]; end;
    function TC.Me(): TC; begin Result := Self; end;
    procedure TC.Go(); begin WriteLn('go ', N); end;
    procedure Show(A: Int); begin WriteLn('show ', A); end;
    function GetG(): TC; begin Write('g '); Result := G; end;
    function I(N: Int): Int; begin Write('i '); Result := N; end;
    function Grow(N: Int): Int;
    begin Write('v '); SetLength(G.D, 3000); Result := N; end;
    begin
      G := TC.Create();
      SetLength(G.D, 2); SetLength(G.M, 2); SetLength(G.M[1], 2);
      SetLength(G.O, 2); G.O[1] := TC.Create(); SetLength(G.O[1].D, 2);
      SetLength(G.P, 2); G.P[1] := @R;
      SetLength(G.H, 2); G.H[1] := @Show;
      GetG().D[I(1)].X := Grow(1); WriteLn(G.D[1].X);
      GetG().D[1].S := 'a' + 'b'; WriteLn(G.D[1].S);
      GetG().D[1].Sub.X := 2; WriteLn(G.D[1].Sub.X);
      GetG().D[1].Sub.A[I(1)] := 'c'; WriteLn(G.D[1].Sub.A[1]);
      GetG().M[1][1].X := 3; WriteLn(G.M[1][1].X);
      GetG().O[1].N := 4; WriteLn(G.O[1].N);
      GetG().O[1].Go();
      GetG().O[1].D[1].X := 5; WriteLn(G.O[1].D[1].X);
      GetG().O[1].Me().N := 6; WriteLn(G.O[1].N);
      GetG().It[1].N := 7; WriteLn(G.O[1].N);
      GetG().P[1]^.X := 8; WriteLn(R.X);
      GetG().P[1]^ := G.D[1]; WriteLn(R.S);
      GetG().H[1](9);
      TC(G).D[1].X := 10; WriteLn(G.D[1].X);
      G := nil;
    end.
    ''',
    'g i v 1' + LE + 'g ab' + LE + 'g 2' + LE + 'g i c' + LE + 'g 3' + LE +
    'g 4' + LE + 'g go 4' + LE + 'g 5' + LE + 'g 6' + LE + 'g 7' + LE +
    'g 8' + LE + 'g ab' + LE + 'g show 9' + LE + '10' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_GetterInReceiver_RunsOnce;
begin
  AssertLeakFreeOnAll('''
    program b5;
    type
      TR = record F: Int; S: string; A: array[2..3] of Int; D: array of Int; DS: array of string; end;
      TDR = array of TR;
      TB = class N: Int; Rec: TR; end;
      II = interface function GetB(): TB; function GetIx(I: Int): TB; property B: TB read GetB; property Ix[I: Int]: TB read GetIx; default; end;
      TC = class(TObject, II)
        Inner: TB; Ds: TDR; O: array of TB;
        function GetB(): TB;
        function GetDs(): TDR;
        function GetIx(I: Int): TB;
        property B: TB read GetB;
        property PDs: TDR read GetDs;
        property Idx[I: Int]: TB read GetIx; default;
      end;
    var G: TC; J: II;
    function TC.GetB(): TB; begin Write('get '); Result := Inner; end;
    function TC.GetIx(I: Int): TB; begin Write('idx '); Result := Inner; end;
    function TC.GetDs(): TDR; begin Write('ds '); Result := Ds; end;
    function V(): Int; begin Write('v '); Result := 5; end;
    function I(N: Int): Int; begin Write('i '); Result := N; end;
    function GetJ(): II; begin Write('j '); Result := G; end;
    begin
      G := TC.Create(); G.Inner := TB.Create(); SetLength(G.Ds, 2); J := G;
      SetLength(G.Inner.Rec.D, 2); SetLength(G.Inner.Rec.DS, 2); SetLength(G.Ds[1].D, 2);
      G.B.Rec.A[I(2)] := V(); WriteLn('A static');
      G.B.Rec.D[I(1)] := V(); WriteLn('B dyn');
      G.B.Rec.DS[I(1)] := 's' + IntToStr(V()); WriteLn('C dyn str');
      G.PDs[I(1)].F := V(); WriteLn('D arrprop ', G.Ds[1].F);
      G.PDs[1].S := 's' + IntToStr(V()); WriteLn('E arrprop str ', G.Ds[1].S);
      G[I(1)].Rec.F := V(); WriteLn('F default');
      G[I(1)].N := V(); WriteLn('G default class');
      J.B.Rec.F := V(); WriteLn('H intf prop');
      J.B.N := V(); WriteLn('I intf prop class');
      GetJ().B.Rec.F := V(); WriteLn('J intf call');
      J[I(1)].Rec.F := V(); WriteLn('K intf default');
      GetJ().GetB().Rec.F := V(); WriteLn('L');
      G.PDs[I(1)].D[I(0)] := V(); WriteLn('M');
      G.Inner.Rec.S := 'abc';
      G.B.Rec.S[I(1)] := Byte(60 + V()); WriteLn('N ', G.Inner.Rec.S);
      G := nil; J := nil;
    end.
    ''',
    'get i v A static' + LE +
    'get i v B dyn' + LE +
    'get i v C dyn str' + LE +
    'ds i v D arrprop 5' + LE +
    'ds v E arrprop str s5' + LE +
    'i idx v F default' + LE +
    'i idx v G default class' + LE +
    'get v H intf prop' + LE +
    'get v I intf prop class' + LE +
    'j get v J intf call' + LE +
    'i idx v K intf default' + LE +
    'j get v L' + LE +
    'ds i i v M' + LE +
    'get i v N aAc' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_ValuesOnThePath_ReadOnce;
begin
  AssertLeakFreeOnAll('''
    program wk;
    uses SysUtils;
    type
      TR = record S: string; N: Int; D: array of Int; end;
      TB = class R: TR; N: Int; destructor Destroy; override; end;
      TC = class
        [Weak] W: TB;
        B: TB;
        function GetR(): TR;
        property PR: TR read GetR;
        static var SA: array[0..1] of TR;
      end;
    var G: TC; Own: TB; Cnt: Int;
    destructor TB.Destroy; begin Write('~b '); inherited Destroy(); end;
    function TC.GetR(): TR; begin Write('getr '); Result := B.R; end;
    function GetG(): TC; begin Write('g '); Result := G; end;
    function I(N: Int): Int; begin Write('i '); Result := N; end;
    function V(): Int; begin Write('v '); Own := nil; Result := 5; end;
    function MkR(): TR; begin Write('mkr '); Result := G.B.R; end;
    function P(): Int; begin Write('v '); Result := 6; end;
    procedure Fresh(); begin Own := TB.Create(); G.W := Own; SetLength(Own.R.D, 2); end;
    begin
      G := TC.Create(); G.B := TB.Create(); SetLength(G.B.R.D, 3);
      Fresh(); GetG().W.R.S := 's' + IntToStr(V()); WriteLn('1');
      Fresh(); G.W.R.S := 's' + IntToStr(V()); WriteLn('2');
      Fresh(); GetG().W.R.D[I(1)] := V(); WriteLn('3');
      Fresh(); G.W.N := V(); WriteLn('4');
      G.PR.D[I(1)] := P(); WriteLn('5 ', G.B.R.D[1]);
      MkR().D[I(2)] := P(); WriteLn('6 ', G.B.R.D[2]);
      TC.SA[I(1)].N := P(); WriteLn('7 ', TC.SA[1].N);
      G := nil; Own := nil;
    end.
    ''',
    'g v ~b 1' + LE +
    'v ~b 2' + LE +
    'g i v ~b 3' + LE +
    'v ~b 4' + LE +
    'getr i v 5 6' + LE +
    'mkr i v 6 6' + LE +
    'i v 7 6' + LE +
    '~b ');
end;

procedure TE2EFieldOrderTests.TestDebug_PointerInArray_RaisesNoLeak;
begin
  AssertLeakFreeOnAll('''
    program b3;
    uses SysUtils;
    type
      II = interface function Id(): Int; end;
      TOb = class(TObject, II) N: Int; function Id(): Int; destructor Destroy; override; end;
      TRs = record S: string; N: Int; end;
      TAs = array[0..1] of string;
      TDy = array of string;
      TRf = reference to function(): Int;
      PS = ^string; PO = ^TOb; PI = ^II; PR = ^TRs; PA = ^TAs; PD = ^TDy; PF = ^TRf;
    var
      Alive: Int; Mode: Int;
      AS_: array of PS; AO: array of PO; AI: array of PI; AR: array of PR; AA: array of PA; AD: array of PD; AF: array of PF;
      S: string; O: TOb; I: II; R: TRs; A: TAs; D: TDy; F: TRf;
    function TOb.Id(): Int; begin Result := N; end;
    destructor TOb.Destroy; begin Dec(Alive); inherited Destroy(); end;
    procedure Sh(); begin if Mode = 1 then begin AS_ := nil; AO := nil; AI := nil; AR := nil; AA := nil; AD := nil; AF := nil; end; end;
    function VS(): string; begin Result := 's' + IntToStr(Mode); Sh(); end;
    function VO(): TOb; begin Result := TOb.Create(); Inc(Alive); Sh(); end;
    function VI(): II; begin Result := TOb.Create(); Inc(Alive); Sh(); end;
    function VR(): TRs; begin Result.S := 'r' + IntToStr(Mode); Sh(); end;
    function VA(): TAs; begin Result[0] := 'a' + IntToStr(Mode); Result[1] := 'b' + IntToStr(Mode); Sh(); end;
    function VD(): TDy; begin SetLength(Result, 1); Result[0] := 'd' + IntToStr(Mode); Sh(); end;
    function VF(): TRf; var X: string; begin X := 'c' + IntToStr(Mode); Sh(); Result := function(): Int begin Result := Length(X); end; end;
    procedure Setup();
    begin
      SetLength(AS_, 2); SetLength(AO, 2); SetLength(AI, 2); SetLength(AR, 2); SetLength(AA, 2); SetLength(AD, 2); SetLength(AF, 2);
      AS_[1] := @S; AO[1] := @O; AI[1] := @I; AR[1] := @R; AA[1] := @A; AD[1] := @D; AF[1] := @F;
    end;
    procedure T(J: Int);
    begin
      Setup();
      try AS_[J]^ := VS(); WriteLn('S ok') except on E: Exception do WriteLn('S ', E.Message) end; Setup();
      try AO[J]^ := VO(); WriteLn('O ok') except on E: Exception do WriteLn('O ', E.Message) end; Setup();
      try AI[J]^ := VI(); WriteLn('I ok') except on E: Exception do WriteLn('I ', E.Message) end; Setup();
      try AR[J]^ := VR(); WriteLn('R ok') except on E: Exception do WriteLn('R ', E.Message) end; Setup();
      try AA[J]^ := VA(); WriteLn('A ok') except on E: Exception do WriteLn('A ', E.Message) end; Setup();
      try AD[J]^ := VD(); WriteLn('D ok') except on E: Exception do WriteLn('D ', E.Message) end; Setup();
      try AF[J]^ := VF(); WriteLn('F ok') except on E: Exception do WriteLn('F ', E.Message) end;
    end;
    begin
      Mode := 0; T(1);
      WriteLn('out of range before'); T(5);
      WriteLn('shrunk by value'); Mode := 1; T(1);
      AS_ := nil; AO := nil; AI := nil; AR := nil; AA := nil; AD := nil; AF := nil;
      O := nil; I := nil;
      WriteLn('alive ', Alive);
    end.
    ''',
    'S ok' + LE +
    'O ok' + LE +
    'I ok' + LE +
    'R ok' + LE +
    'A ok' + LE +
    'D ok' + LE +
    'F ok' + LE +
    'out of range before' + LE +
    'S Range check error' + LE +
    'O Range check error' + LE +
    'I Range check error' + LE +
    'R Range check error' + LE +
    'A Range check error' + LE +
    'D Range check error' + LE +
    'F Range check error' + LE +
    'shrunk by value' + LE +
    'S Range check error' + LE +
    'O Range check error' + LE +
    'I Range check error' + LE +
    'R Range check error' + LE +
    'A Range check error' + LE +
    'D Range check error' + LE +
    'F Range check error' + LE +
    'alive 0' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_ReceiverWithoutCall_ReadAfterValue;
begin
  AssertLeakFreeOnAll('''
    program nc;
    uses SysUtils;
    type
      PInt = ^Int;
      TB = class N: Int; S: string; Inner: TB; end;
      TQ = record F: Int; end; PQ = ^TQ;
      TR = record Q: PQ; end;
      TD = class D: array of TR; end;
      TC = class(TB) M: Int; end;
    var H: TD; G: TB; P: PInt; A, B: Int; K: TB; Q: Pointer;
    function Swap(): Int; begin P := @B; Q := @B; Result := 7; end;
    function Repl(): Int; begin G := TC.Create(); Result := 9; end;
    function Init(): Int;
    begin Write('init '); G := TB.Create(); G.Inner := TB.Create(); Result := 9; end;
    begin
      P := @A; P^ := Swap(); WriteLn('P^          ', A, ' ', B);
      A := 0; B := 0; P := @A; PInt(P)^ := Swap(); WriteLn('PInt(P)^    ', A, ' ', B);
      A := 0; B := 0; Q := @A; PInt(Q)^ := Swap(); WriteLn('PInt(Q)^    ', A, ' ', B);
      G := TC.Create(); K := G; G.N := Repl(); WriteLn('G.N         ', K.N, ' ', G.N);
      G := TC.Create(); K := G; TB(G).N := Repl(); WriteLn('TB(G).N     ', K.N, ' ', G.N);
      G := TC.Create(); K := G; TC(G).M := Repl(); WriteLn('TC(G).M     ', TC(K).M, ' ', TC(G).M);
      G := TC.Create(); K := G; (G as TC).M := Repl(); WriteLn('(G as TC).M ', TC(K).M, ' ', TC(G).M);
      G := nil; G.Inner.N := Init(); WriteLn(G.Inner.N);
      G := nil; G.Inner.S := 'a' + IntToStr(Init()); WriteLn(G.Inner.S);
      H := TD.Create();
      try H.D[7].Q^.F := Init(); except on E: Exception do WriteLn(E.Message) end;
      G := nil; K := nil; H := nil;
    end.
    ''',
    'P^          0 7' + LE +
    'PInt(P)^    0 7' + LE +
    'PInt(Q)^    0 7' + LE +
    'G.N         0 9' + LE +
    'TB(G).N     0 9' + LE +
    'TC(G).M     0 9' + LE +
    '(G as TC).M 9 0' + LE +
    'init 9' + LE +
    'init a9' + LE +
    'Range check error' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_NestedElement_FollowsTheValue;
begin
  AssertLeakFreeOnAll('''
    program b6;
    uses SysUtils;
    type
      TR = record X: Int; M: array[-1..0, 2..3] of Int; MS: array[0..1, 0..1] of string; end;
      TC = class Ds: array of TR; end;
    var G: TC; D: array of TR; Mode: Int;
    function V(): Int;
    begin
      if Mode = 0 then begin SetLength(D, 5000); SetLength(G.Ds, 5000); end
      else begin D := nil; G.Ds := nil; end;
      Result := 5;
    end;
    function GetG(): TC; begin Result := G; end;
    function I(N: Int): Int; begin Result := N; end;
    procedure Rs(); begin D := nil; SetLength(D, 2); G := TC.Create(); SetLength(G.Ds, 2); end;
    begin
      Rs(); D[1].M[-1][I(3)] := V(); WriteLn('1 ', D[1].M[-1][3]);
      Rs(); D[1].M[-1][3] := V(); WriteLn('2 ', D[1].M[-1][3]);
      Rs(); D[I(1)].M[-1][3] := V(); WriteLn('3 ', D[1].M[-1][3]);
      Rs(); G.Ds[1].M[-1][3] := V(); WriteLn('4 ', G.Ds[1].M[-1][3]);
      Rs(); GetG().Ds[1].M[-1][3] := V(); WriteLn('5 ', G.Ds[1].M[-1][3]);
      Rs(); D[1].MS[1][1] := 's' + IntToStr(V()); WriteLn('6 ', D[1].MS[1][1]);
      Rs(); GetG().Ds[1].MS[1][1] := 's' + IntToStr(V()); WriteLn('7 ', G.Ds[1].MS[1][1]);
      Mode := 1;
      Rs(); try D[1].M[-1][3] := V(); WriteLn('8 no error') except on E: Exception do WriteLn('8 ', E.Message) end;
      Rs(); try GetG().Ds[1].MS[1][1] := 's' + IntToStr(V()); WriteLn('9 no error') except on E: Exception do WriteLn('9 ', E.Message) end;
      G := nil;
    end.
    ''',
    '1 5' + LE +
    '2 5' + LE +
    '3 5' + LE +
    '4 5' + LE +
    '5 5' + LE +
    '6 s5' + LE +
    '7 s5' + LE +
    '8 Range check error' + LE +
    '9 Range check error' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_NestedStaticArray_InterfaceAndRecordCall;
begin
  AssertLeakFreeOnAll('''
    program md;
    type II = interface function Id(): Int; end;
      T = class(TObject, II) N: Int; function Id(): Int; end;
      TRs = record S: string; N: Int; end;
    var A: array[0..1] of array[0..1] of II; B: array[0..1, 0..1] of TRs; D: array of array[2..3] of II; E: array of array[2..3] of TRs;
    function T.Id(): Int; begin Result := N; end;
    function Mk(N: Int): II; var O: T; begin O := T.Create(); O.N := N; Result := O; end;
    function R(N: Int): TRs; begin Result.S := 's' + 'x'; Result.N := N; end;
    var K: II;
    begin
      SetLength(D, 2); SetLength(E, 2);
      A[1][1] := Mk(5); K := Mk(6); A[1][0] := K; A[0][1] := K;
      WriteLn(A[1][1].Id(), A[1][0].Id(), A[0][0] = nil);
      B[1][1] := R(7); B[1, 0] := R(8);
      WriteLn(B[1][1].S, B[1][1].N, B[1][0].N, B[0][0].N);
      D[1][3] := Mk(9); E[1][3] := R(10);
      WriteLn(D[1][3].Id(), E[1][3].S, E[1][3].N);
    end.
    ''',
    '56True' + LE +
    'sx780' + LE +
    '9sx10' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_ChainPastDereference;
begin
  AssertLeakFreeOnAll('''
    program pc;
    type
      TR = record F, N: Int; end;
      PR = ^TR; PPR = ^PR;
      TA = array[0..2] of Int;
      PA = ^TA;
      TG = record M: array[-1..0, 2..3] of Int; end;
      TFn = function(I: Int): PR;
      TC = class
        P: PR; A: PA; Inner: TC; Q: array of PPR; N: Int;
        function GetP(): PR;
        property PP: PR read GetP;
        procedure Go();
      end;
    var G: TC; R, R2: TR; A: TA; D: array of TG; PRv: PR;
    function TC.GetP(): PR; begin Write('getp '); Result := P; end;
    procedure TC.Go(); begin Write('go '); end;
    function GetG(): TC; begin Write('g '); Result := G; end;
    function GA(): PA; begin Write('ga '); Result := @A; end;
    function GP(): PPR; begin Write('gp '); Result := @PRv; end;
    function Pick(I: Int): PR; begin Write('pick', I, ' '); Result := @R; end;
    function Fn(): TFn; begin Result := @Pick; end;
    function I(N: Int): Int; begin Write('i '); Result := N; end;
    function V(N: Int): Int; begin Write('v '); Result := N; end;
    begin
      G := TC.Create(); G.Inner := G; G.P := @R; G.A := @A; PRv := @R; SetLength(D, 2); SetLength(G.Q, 2); G.Q[1] := @PRv;
      GetG().P^.F := V(1); WriteLn(R.F);
      R2.F := 2; GetG().P^ := R2; WriteLn(R.F);
      GetG().Inner.P^.F := V(3); WriteLn(R.F);
      TC(G).P^.F := V(4); WriteLn(R.F);
      GetG().PP^.F := V(5); WriteLn(R.F);
      GA()^[I(1)] := V(6); WriteLn(A[1]);
      GetG().A^[I(2)] := V(7); WriteLn(A[2]);
      GP()^^.F := V(8); WriteLn(R.F);
      D[I(1)].M[I(-1), I(3)] := V(9); WriteLn(D[1].M[-1, 3]);
      GetG().Q[1]^^.F := V(10); WriteLn(R.F);
      Fn()(1)^.F := V(11); WriteLn(R.F);
      G.Inner := nil;
    end.
    ''',
    'g v 1' + LE +
    'g 2' + LE +
    'g v 3' + LE +
    'v 4' + LE +
    'g getp v 5' + LE +
    'ga i v 6' + LE +
    'g i v 7' + LE +
    'gp v 8' + LE +
    'i i i v 9' + LE +
    'g v 10' + LE +
    'pick1 v 11' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_ChainPastDereference_EveryRoot;
begin
  AssertLeakFreeOnAll('''
    program pc3;
    type
      TR = record F: Int; end; PR = ^TR; PPR = ^PR; TA = array[0..2] of Int; PA = ^TA;
      TPr = procedure(I: Int); PPc = ^TPr;
      TFn = function(I: Int): PR;
      TC = class P: PR; PP: PPR; A: PA; Nx: TC; Arr: array of TC; C: PPc; function Fn(I: Int): PR; function GetFn(): TFn; end;
      PC = ^TC;
    var O: TC; Os: array of TC; R, R2: TR; P: PR; PP: PPR; A: TA; PO: PC; Pv: TPr;
    function Pick(I: Int): PR; begin Result := @R; end;
    function TC.Fn(I: Int): PR; begin Result := P; end;
    function TC.GetFn(): TFn; begin Result := @Pick; end;
    procedure Say(I: Int); begin Write('say', I, ' '); end;
    begin
      O := TC.Create(); O.Nx := O; P := @R; PP := @P; O.P := P; O.PP := PP; O.A := @A; Pv := @Say; O.C := @Pv; PO := @O;
      SetLength(Os, 2); Os[1] := O; SetLength(O.Arr, 1); O.Arr[0] := O;
      O.Nx.P^.F := 1; Write(R.F, ' ');
      R2.F := 2; O.Nx.P^ := R2; Write(R.F, ' ');
      O.Nx.A^[1] := 3; Write(A[1], ' ');
      O.Nx.PP^^.F := 4; Write(R.F, ' ');
      O.Arr[0].A^[1] := 5; Write(A[1], ' ');
      Os[1].P^.F := 6; Write(R.F, ' ');
      Os[1].Nx.A^[1] := 7; Write(A[1], ' ');
      Os[1].Arr[0].P^.F := 8; Write(R.F, ' ');
      PP^^.F := 9; Write(R.F, ' ');
      R2.F := 10; PP^^ := R2; Write(R.F, ' ');
      O.PP^^.F := 11; Write(R.F, ' ');
      PO^.Fn(1)^.F := 12; Write(R.F, ' ');
      O.GetFn()(1)^.F := 13; WriteLn(R.F);
      O.Nx.C^(1); Os[1].C^(2); WriteLn();
      O.Nx := nil; O.Arr := nil;
    end.
    ''',
    '1 2 3 4 5 6 7 8 9 10 11 12 13' + LE +
    'say1 say2 ' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_IndexMovesTheArrays;
begin
  AssertLeakFreeOnAll('''
    program iw;
    uses SysUtils;
    type
      TI = array[-1..1] of Int; TS = array[0..1] of string; TD = array of Int;
      TR = record G: array[2..3] of TI; A: TI; E: TD; end;
      TC = class D: array of TI; A: TI; end;
    var Os: array of TC; D: array of TI; Q: array of TR; O: TC; DS: array of TS; DD: array of TD; Y: Int; L: string;
    procedure Fill();
    begin
      D := nil; SetLength(D, 2); Q := nil; SetLength(Q, 2); DS := nil; SetLength(DS, 2);
      DD := nil; SetLength(DD, 2); SetLength(DD[1], 2); O := TC.Create(); SetLength(O.D, 2);
      SetLength(Os, 2); Os[1] := O;
    end;
    { moves every array }
    function I(A: Int): Int;
    begin
      SetLength(D, 5000); SetLength(Q, 5000); SetLength(DS, 5000); SetLength(DD, 5000);
      SetLength(DD[1], 5000); SetLength(O.D, 5000); Result := A;
    end;
    function K(A: Int): Int; begin L := L + 'k' + IntToStr(A) + ' '; Result := A; end;
    function V(): Int; begin L := L + 'v '; Result := 7; end;
    { replaces the object it is stored in }
    function New(A: Int): Int;
    begin
      Os[1] := TC.Create(); Result := A;
    end;
    procedure Late(N: Int);
    begin
      L := ''; Fill();
      try
        case N of
          0: D[K(7)][K(1)] := V();
          1: D[K(1)][K(7)] := V();
          2: DD[K(7)][K(1)] := V();
          3: Q[K(7)].G[K(2)][K(1)] := V();
          4: Q[K(7)].A[K(1)] := V();
          5: Q[7].A[1] := V();
          6: Q[7].G[2][1] := V();
          7: Q[K(7)].E[K(1)] := V();
          8: Q[7].E[1] := V();
          9: O.D[K(7)][1] := V();
          10: Os[7].A[1] := V();
          11: Os[1].A[1] := New(1);
        end;
      except
        on E: Exception do L := L + E.Message;
      end;
      if N = 11 then L := IntToStr(Os[1].A[1]);
      WriteLn(N, ' ', L);
    end;
    var N: Int;
    begin
      Fill(); D[K(1)][I(1)] := 5; Write(D[1][1], ' ');
      Fill(); D[1][I(1)] := 5; Write(D[1][1], ' ');
      Fill(); D[I(1)][I(1)] := Y + 5; Write(D[1][1], ' ');
      Fill(); O.D[K(1)][I(1)] := 5; Write(O.D[1][1], ' ');
      Fill(); DS[K(1)][I(1)] := 'abc'; Write(DS[1][1], ' ');
      Fill(); DS[1][I(1)] := 'def'; Write(DS[1][1], ' ');
      Fill(); DD[1][I(1)] := 5; Write(DD[1][1], ' ');
      Fill(); Q[K(1)].G[K(3)][I(1)] := 5; Write(Q[1].G[3][1], ' ');
      Fill(); Q[1].G[3][I(1)] := 5; Write(Q[1].G[3][1], ' ');
      Fill(); Q[K(1)].G[I(3)][1] := 5; WriteLn(Q[1].G[3][1]);
      for N := 0 to 11 do Late(N);
      O := nil;
    end.
    ''',
    '5 5 5 5 abc def 5 5 5 5' + LE +
    '0 k7 Range check error' + LE +
    '1 k1 k7 Range check error' + LE +
    '2 k7 Range check error' + LE +
    '3 k7 Range check error' + LE +
    '4 k7 Range check error' + LE +
    '5 Range check error' + LE +
    '6 Range check error' + LE +
    '7 k7 Range check error' + LE +
    '8 Range check error' + LE +
    '9 k7 Range check error' + LE +
    '10 Range check error' + LE +
    '11 1' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_ElementThroughPointer_ReadAfterValue;
begin
  AssertLeakFreeOnAll('''
    program a1;
    uses SysUtils;
    type
      TA = array[2..4] of Int; PA = ^TA;
      TDD = array of array of Int; PDD = ^TDD;
      TG = array[0..1] of TA; PG = ^TG;
      TR = record A: TA; G: TG; N: Int; D: TDD; end; PR = ^TR;
      TC = class A: TA; G: TG; D: TDD; R: TR; P: PR; N: Int; Next: TC;
        procedure Go(); function Mv(): Int; end;
    var P: PA; X, Y: TA; PP: PG; GX, GY: TG; O, K: TC; Q: PR; RX, RY: TR; DP: PDD; D1, D2: TDD; H: TObject;
    function Sw(): Int; begin P := @Y; PP := @GY; Q := @RY; DP := @D2; O := TC.Create(); SetLength(O.D, 2); SetLength(O.D[1], 2); H := O; Result := 7; end;
    procedure Rs(); begin P := @X; PP := @GX; Q := @RX; DP := @D1; O := TC.Create(); K := O; H := O; SetLength(O.D, 2); SetLength(O.D[1], 2);
     SetLength(D1,2); SetLength(D1[1],2); SetLength(D2,2); SetLength(D2[1],2); D1[1][1]:=0; D2[1][1]:=0;
     X[3] := 0; Y[3] := 0; GX[1][3] := 0; GY[1][3] := 0; RX.A[3] := 0; RY.A[3] := 0; RX.G[1][3] := 0; RY.G[1][3] := 0; RX.N := 0; RY.N := 0; end;
    procedure TC.Go(); begin G[1][3] := Mv(); WriteLn('self G ', G[1][3]); D[1][1] := Mv(); WriteLn('self D ', D[1][1]); Self.G[1][3] := Mv(); end;
    function TC.Mv(): Int; begin SetLength(D, 9); SetLength(D[1], 9); Result := 4; end;
    begin
      Rs(); P^[3] := Sw(); WriteLn('P^[3]        ', X[3], ' ', Y[3]);
      Rs(); PP^[1][3] := Sw(); WriteLn('PP^[1][3]    ', GX[1][3], ' ', GY[1][3]);
      Rs(); Q^.N := Sw(); WriteLn('Q^.N         ', RX.N, ' ', RY.N);
      Rs(); Q^.A[3] := Sw(); WriteLn('Q^.A[3]      ', RX.A[3], ' ', RY.A[3]);
      Rs(); Q^.G[1][3] := Sw(); WriteLn('Q^.G[1][3]   ', RX.G[1][3], ' ', RY.G[1][3]);
      Rs(); O.G[1][3] := Sw(); WriteLn('O.G[1][3]    ', K.G[1][3], ' ', O.G[1][3]);
      Rs(); O.A[3] := Sw(); WriteLn('O.A[3]       ', K.A[3], ' ', O.A[3]);
      Rs(); O.D[1][1] := Sw(); WriteLn('O.D[1][1]    ', K.D[1][1], ' ', O.D[1][1]);
      Rs(); TC(O).N := Sw(); WriteLn('TC(O).N      ', K.N, ' ', O.N);
      Rs(); TC(H).N := Sw(); WriteLn('TC(H).N      ', K.N, ' ', O.N);
      Rs(); TC(H).A[3] := Sw(); WriteLn('TC(H).A[3]   ', K.A[3], ' ', O.A[3]);
      Rs(); TC(H).G[1][3] := Sw(); WriteLn('TC(H).G[1][3] ', K.G[1][3], ' ', O.G[1][3]);
      Rs(); TC(H).D[1][1] := Sw(); WriteLn('TC(H).D[1][1] ', K.D[1][1], ' ', O.D[1][1]);
      Rs(); TC(H).R.N := Sw(); WriteLn('TC(H).R.N    ', K.R.N, ' ', O.R.N);
      Rs(); TC(H).R.A[3] := Sw(); WriteLn('TC(H).R.A[3] ', K.R.A[3], ' ', O.R.A[3]);
      Rs(); PA(P)^[3] := Sw(); WriteLn('PA(P)^[3]    ', X[3], ' ', Y[3]);
      Rs(); PR(Q)^.G[1][3] := Sw(); WriteLn('PR(Q)^.G[1][3] ', RX.G[1][3], ' ', RY.G[1][3]);
      Rs(); O.Go();
      O := nil; K := nil; H := nil;
    end.
    ''',
    'P^[3]        0 7' + LE +
    'PP^[1][3]    0 7' + LE +
    'Q^.N         0 7' + LE +
    'Q^.A[3]      0 7' + LE +
    'Q^.G[1][3]   0 7' + LE +
    'O.G[1][3]    0 7' + LE +
    'O.A[3]       0 7' + LE +
    'O.D[1][1]    7 0' + LE +
    'TC(O).N      0 7' + LE +
    'TC(H).N      0 7' + LE +
    'TC(H).A[3]   0 7' + LE +
    'TC(H).G[1][3] 0 7' + LE +
    'TC(H).D[1][1] 7 0' + LE +
    'TC(H).R.N    0 7' + LE +
    'TC(H).R.A[3] 0 7' + LE +
    'PA(P)^[3]    0 7' + LE +
    'PR(Q)^.G[1][3] 0 7' + LE +
    'self G 4' + LE +
    'self D 0' + LE);
end;

procedure TE2EFieldOrderTests.TestDebug_ReadPastMovingIndex;
begin
  AssertLeakFreeOnAll('''
    program rd;
    type PInt = ^Int; TR = record A: array[0..1] of Int; S: array[0..1] of string; P: array[0..1] of PInt; D: array of Int; F: Int; T: string; G: array[0..1] of array[0..1] of Int; end;
      TC = class A: array[0..1] of Int; T: string; end;
    var Q: array of TR; X: Int; O: TC;
    function K(A: Int): Int; begin Result := A; end;
    procedure Fill(); begin SetLength(Q, 2); Q[1].A[1] := 11; Q[1].S[1] := 's' + IntToStr(12); Q[1].P[1] := @X; SetLength(Q[1].D, 2); Q[1].D[1] := 14; Q[1].G[1][1] := 15; X := 13; Q[1].T := 'ab' + IntToStr(1); end;
    { moves Q, leaving other values in the block it had }
    function I(A: Int): Int;
    var B, C: array of TR; N: Int;
    begin
      SetLength(B, Length(Q));
      for N := 0 to High(Q) do B[N] := Q[N];
      for N := 0 to High(Q) do begin Q[N].A[1] := 99; Q[N].S[1] := 'old'; Q[N].P[1] := nil; Q[N].D := nil; Q[N].T := 'zz'; Q[N].G[1][1] := 98; end;
      Q := nil; SetLength(C, 2); Q := B; Result := A;
    end;
    function GetO(): TC; begin Result := O; end;
    function MkO(): TC; begin Write('m '); Result := TC.Create(); Result.T := 'xy' + IntToStr(1); Result.A[1] := 8; end;
    function W(A: Int): Int; begin Write('w '); Result := A; end;
    function OI(A: Int): Int; begin O := TC.Create(); O.A[1] := 5; Result := A; end;
    begin
      Fill(); WriteLn('A const base ', Q[1].A[I(1)]);
      Fill(); WriteLn('A call base  ', Q[K(1)].A[I(1)]);
      Fill(); WriteLn('S const base ', Q[1].S[I(1)]);
      Fill(); WriteLn('S call base  ', Q[K(1)].S[I(1)]);
      Fill(); WriteLn('P const base ', Q[1].P[I(1)]^);
      Fill(); WriteLn('P call base  ', Q[K(1)].P[I(1)]^);
      Fill(); WriteLn('D const base ', Q[1].D[I(1)]);
      Fill(); WriteLn('D call base  ', Q[K(1)].D[I(1)]);
      Fill(); WriteLn('G const base ', Q[1].G[I(1)][1], ' ', Q[1].G[1][I(1)]);
      Fill(); WriteLn('G call base  ', Q[K(1)].G[I(1)][1], ' ', Q[K(1)].G[1][I(1)], ' ', Q[1].G[K(1)][I(1)]);
      Fill(); Q[K(1)].P[I(1)]^ := 5; WriteLn('write ', X);
      O := TC.Create(); O.A[1] := 4; WriteLn('object ', GetO().A[OI(1)]);
      Fill(); WriteLn('T const base ', Q[1].T[I(1)]);
      Fill(); WriteLn('T call base  ', Q[K(1)].T[I(1)]);
      WriteLn('owned ', MkO().T[W(1)], ' ', MkO().A[W(1)], ' ', MkO().T[0]);
      Fill(); WriteLn('nested ', Q[K(1)].G[I(1)][W(1)], ' ', Q[W(1)].G[W(1)][I(1)]);
      O := nil;
    end.
    ''',
    'A const base 11' + LE +
    'A call base  11' + LE +
    'S const base s12' + LE +
    'S call base  s12' + LE +
    'P const base 13' + LE +
    'P call base  13' + LE +
    'D const base 14' + LE +
    'D call base  14' + LE +
    'G const base 15 15' + LE +
    'G call base  15 15 15' + LE +
    'write 5' + LE +
    'object 4' + LE +
    'T const base 98' + LE +
    'T call base  98' + LE +
    'owned m w 121 m w 8 m 120' + LE +
    'nested w 15 w w 15' + LE);
end;

initialization
  RegisterTest(TE2EFieldOrderTests);

end.
