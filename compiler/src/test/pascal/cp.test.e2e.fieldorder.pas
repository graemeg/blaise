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
    { a statement chain past a dereference, whatever it starts with: A.B.P^,
      A[I].P^, P^^, P^.Fn(X)^, O.GetFn()(X)^ }
    procedure TestDebug_ChainPastDereference_EveryRoot;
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
    EachType('  P$N = ^$T;' + LE) +
    '  TRec = record' + LE + EachType('    F$N: $T;' + LE) + '  end;' + LE +
    '  TC = class' + LE + EachType('    F$N: $T;' + LE) +
    '    [Weak] FWo: TOb;' + LE + '    [Weak] FWi: II;' + LE +
    '    [Unretained] FUo: TOb;' + LE +
    '    Rec: TRec; Inner: TC;' + LE + '  end;' + LE +
    'var G, N: TC; D: array of TRec; M: array of array of TRec;' + LE +
    EachType('  Z$N: array of $T;' + LE + '  W$N: array of array of $T;' + LE) +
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
    'alive 0 checked ' + IntToStr(5 * (11 * Length(FieldTypes) + 6)) + ' end');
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

initialization
  RegisterTest(TE2EFieldOrderTests);

end.
