{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.hiddennames;

{ The names of a unit that only a used unit uses (BUG-20261005-unit-symbol-leak,
  ADR-0122): a program or unit may declare each of them, and may not use one it
  does not declare.  Each check is made cold, when every unit is compiled from
  source, and warm, when they are loaded from their objects: the hidden unit's
  names are in the compiler's tables only in the first case. }

interface

uses
  classes, sysutils, strutils, contnrs, blaise.testing, cp.test.e2e.base;

type
  [Threaded]
  TE2EHiddenNamesTests = class(TE2ETestCase)
  private
    procedure Clean;
    procedure WriteUnits;
    { ASrc prints AExpected, cold and warm. }
    procedure AssertPrints(const AWhat, ASrc, AExpected: string);
    { The compiler refuses ASrc, cold and warm, naming AMessage. }
    procedure AssertRefused(const AWhat, ASrc, AMessage: string);
    procedure CheckDeclared(AShift: Int);
  protected
    procedure SetUp; override;
  published
    { a name of every kind declared again as one of every kind }
    procedure TestRun_EveryKindDeclaredAgain;
    procedure TestRun_EveryKindDeclaredAgainInAUnit;
    { no hidden name can be used, in a statement or in a declaration }
    procedure TestCompile_HiddenNamesAreRefused;
    { the refusal names the unit to add }
    procedure TestCompile_RefusalNamesTheUnit;
    { a unit's reference to another's variable survives a later unit or
      program that takes the name }
    procedure TestRun_VariableTakenByALaterUnit;
    procedure TestRun_VariablesOfEveryShape;
    { a cast to an instance of a generic class, in a generic's own unit and
      in its user, beside a generic routine of the same shape }
    procedure TestRun_CastToAGenericInstance;
    { two generics of one name (ADR-0126) are refused also where the unit of
      one of them is only linked, and where it is private to its unit }
    procedure TestCompile_GenericOfALinkedUnit;
  end;

implementation

type
  TKind = (kVar, kThreadVar, kProc, kFunc, kOverload, kConst, kArray, kTyped,
    kClass, kRecord, kEnum, kIntf, kGeneric, kGenFunc);

const
  { the hidden unit: a name H<kind> of every kind, which `ua` uses }
  HiddenSrc = '''
    unit ub;
    interface
    type
      H8 = class
        F: Int64;
        procedure M;
      end;
      H9 = record
        F: Int64;
      end;
      H10 = (H10a, H10b);
      H11 = interface
        procedure M;
      end;
      H12<T> = class
        F: T;
      end;
      TOther = (HMember, HOther);
    const
      H5 = 55;
      H6: array[0..1] of Int64 = (5, 66);
      H7: Int64 = 77;
    var
      H0: Int64;
    threadvar
      H1: Int64;
    procedure H2;
    function H3: Int64;
    procedure H4(A: Int64); overload;
    procedure H4(const A: string); overload;
    function H13<T>(A: T): T;
    function Total: Int64;
    implementation
    procedure H8.M;
    begin
      F := F + 1;
    end;
    procedure H2;
    begin
      H0 := H0 + 1;
    end;
    function H3: Int64;
    begin
      Result := 33;
    end;
    procedure H4(A: Int64);
    begin
      H0 := H0 + A;
    end;
    procedure H4(const A: string);
    begin
      H0 := H0 + Length(A);
    end;
    function H13<T>(A: T): T;
    begin
      Result := A;
    end;
    function Total: Int64;
    begin
      Result := H0 * 1000 + H1;
    end;
    end.
    ''';

  UserSrc = '''
    unit ua;
    interface
    function A: Int64;
    implementation
    uses ub;
    function A: Int64;
    var
      C: H8;
      R: H9;
      E: H10;
      I: H11;
      G: H12<Int64>;
    begin
      H0 := 7;
      H1 := 8;
      H2();
      H4(1);
      H4('ab');
      C := H8.Create();
      C.F := H3();
      C.M();
      R.F := H5 + H6[1] + H7;
      E := H10.H10b;
      I := nil;
      G := H12<Int64>.Create();
      G.F := H13<Int64>(3);
      if (I <> nil) or (Ord(E) <> 1) or (Ord(HOther) <> 1) then
        Exit(-1);
      Result := Total() * 100000 + C.F * 1000 + R.F + G.F;
    end;
    end.
    ''';

  { what A returns }
  UserTotal = '1100834201';

  SeedSrc = '''
    program seed;
    uses ua;
    begin
      WriteLn(A());
    end.
    ''';

procedure TE2EHiddenNamesTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test_e2e_hiddennames');
end;

{ Deletes the objects of the test's units, so the next build is a cold one. }
procedure TE2EHiddenNamesTests.Clean;
const
  Units: array[0..9] of string = ('ub', 'ua', 'uc', 'uprivate', 'v1', 'va',
    'v2', 'w1', 'wa', 'w2');
var
  I: Int;
begin
  for I := 0 to High(Units) do
    DeleteScratchFile(Units[I] + '.o');
end;

procedure TE2EHiddenNamesTests.WriteUnits;
begin
  WriteScratchUnit(HiddenSrc);
  WriteScratchUnit(UserSrc);
end;

procedure TE2EHiddenNamesTests.AssertPrints(const AWhat, ASrc,
  AExpected: string);
var
  Output: string;
  Code: Int;
begin
  Clean();
  CompileAndRunInScratch(ASrc, Output, Code);
  AssertEquals(AWhat + ', cold', AExpected, Output);
  Clean();
  CompileAndRunInScratch(SeedSrc, Output, Code);
  AssertEquals(AWhat + ', seed', UserTotal + #10, Output);
  CompileAndRunInScratch(ASrc, Output, Code);
  AssertEquals(AWhat + ', warm', AExpected, Output);
end;

procedure TE2EHiddenNamesTests.AssertRefused(const AWhat, ASrc,
  AMessage: string);
var
  Output: string;
  Code: Int;
begin
  CompileAndRunInScratch(ASrc, Output, Code);
  if (Pos('compile failed', Output) < 0) or (Pos(AMessage, Output) < 0) then
    Fail(AWhat + ': expected a refusal with ''' + AMessage + ''', got: ' +
      Output);
end;

{ The declaration of AName as kind AKind: ADecl in a program or an interface,
  AImpl the bodies, AUse a statement that prints 1 when AName is that
  declaration. }
procedure Declare(AKind: TKind; const AName: string; ASections: TStringList;
  out AImpl, AUse: string);
begin
  AImpl := '';
  case AKind of
    kVar, kThreadVar:
      begin
        if AKind = kVar then
          ASections.Add('var ' + AName + ': Int64;')
        else
          ASections.Add('threadvar ' + AName + ': Int64;');
        AUse := AName + ' := ' + AName + ' + 1; WriteLn(' + AName + ');';
      end;
    kProc:
      begin
        ASections.Add('procedure ' + AName + ';');
        AImpl := 'procedure ' + AName + '; begin WriteLn(1); end;';
        AUse := AName + '();';
      end;
    kFunc:
      begin
        ASections.Add('function ' + AName + ': Int64;');
        AImpl := 'function ' + AName + ': Int64; begin Result := 1; end;';
        AUse := 'WriteLn(' + AName + '());';
      end;
    kOverload:
      begin
        ASections.Add('procedure ' + AName + '(V: Int64); overload;');
        ASections.Add('procedure ' + AName + '(V: Boolean); overload;');
        AImpl := 'procedure ' + AName +
          '(V: Int64); overload; begin WriteLn(V); end;' + #10 +
          'procedure ' + AName + '(V: Boolean); overload; begin end;';
        AUse := AName + '(1); ' + AName + '(True);';
      end;
    kConst:
      begin
        ASections.Add('const ' + AName + ' = 1;');
        AUse := 'WriteLn(' + AName + ');';
      end;
    kArray:
      begin
        ASections.Add('const ' + AName + ': array[0..1] of Int64 = (0, 1);');
        AUse := 'WriteLn(' + AName + '[1]);';
      end;
    kTyped:
      begin
        ASections.Add('const ' + AName + ': Int64 = 1;');
        AUse := 'WriteLn(' + AName + ');';
      end;
    kClass:
      begin
        ASections.Add('type ' + AName + ' = class G: string; procedure M; end;');
        AImpl := 'procedure ' + AName + '.M; begin WriteLn(1, G); end;';
        AUse := AName + '.Create().M();';
      end;
    kRecord:
      begin
        ASections.Add('type ' + AName + ' = record P, G: Int64; end;');
        ASections.Add('var V' + AName + ': ' + AName + ';');
        AUse := 'V' + AName + '.G := 1; WriteLn(V' + AName + '.G);';
      end;
    kEnum:
      begin
        ASections.Add('type ' + AName + ' = (' + AName + 'x, ' + AName + 'y);');
        AUse := 'WriteLn(Ord(' + AName + '.' + AName + 'y));';
      end;
    kIntf:
      begin
        ASections.Add('type ' + AName + ' = interface function M: Int64; end;');
        ASections.Add('type C' + AName + ' = class(TObject, ' + AName +
          ') function M: Int64; end;');
        ASections.Add('var V' + AName + ': ' + AName + ';');
        AImpl := 'function C' + AName + '.M: Int64; begin Result := 1; end;';
        AUse := 'V' + AName + ' := C' + AName + '.Create(); WriteLn(V' +
          AName + '.M());';
      end;
    kGeneric:
      begin
        ASections.Add('type ' + AName + '<T> = class P, G: T; end;');
        ASections.Add('var V' + AName + ': ' + AName + '<Int64>;');
        AUse := 'V' + AName + ' := ' + AName + '<Int64>.Create(); V' + AName +
          '.G := 1; WriteLn(V' + AName + '.G);';
      end;
    kGenFunc:
      begin
        ASections.Add('function ' + AName + '<T>(V: T): T;');
        AImpl := 'function ' + AName + '<T>(V: T): T; begin Result := V; end;';
        AUse := 'WriteLn(' + AName + '<Int64>(1));';
      end;
  end;
end;

{ Every hidden name H<i> declared as kind i + AShift, by a unit's interface
  when AInUnit, else by the program. }
procedure Redeclare(AShift: Int; AInUnit: Boolean; out AUnit, AProg,
  AExpected: string);
var
  Decls: TStringList;
  Impls, Uses_: TStringBuilder;
  Impl, Use, D: string;
  I, N, K: Int;
begin
  Decls := TStringList.Create();
  Impls := TStringBuilder.Create();
  Uses_ := TStringBuilder.Create();
  AExpected := UserTotal + #10;
  N := Ord(High(TKind)) + 1;
  for I := 0 to N - 1 do
  begin
    K := (I + AShift) mod N;
    { two generics of one name are refused (TestCompile_GenericOfALinkedUnit) }
    if (K = I) and (TKind(K) in [kGeneric, kGenFunc]) then
      Continue;
    Declare(TKind(K), 'H' + IntToStr(I), Decls, Impl, Use);
    Impls.Append(Impl + #10);
    Uses_.Append('  ' + Use + #10);
    AExpected := AExpected + '1' + #10;
  end;
  Decls.Add('const HMember = 1;');
  Uses_.Append('  WriteLn(HMember);' + #10);
  AExpected := AExpected + '1' + #10;
  AUnit := '';
  AProg := '';
  for D in Decls do
    { a program gives the routine itself, in place of its heading }
    if AInUnit or not (StartsStr('procedure', D) or StartsStr('function', D)) then
      AProg := AProg + D + #10;
  if AInUnit then
  begin
    AUnit := 'unit uc;' + #10 + 'interface' + #10 + 'uses ua;' + #10 + AProg +
      'procedure Go;' + #10 + 'implementation' + #10 + Impls.ToString() +
      'procedure Go;' + #10 + 'begin' + #10 + '  WriteLn(A());' + #10 +
      Uses_.ToString() + 'end;' + #10 + 'end.' + #10;
    AProg := 'program p;' + #10 + 'uses uc;' + #10 + 'begin Go(); end.' + #10;
  end
  else
    AProg := 'program p;' + #10 + 'uses ua;' + #10 + AProg +
      Impls.ToString() + 'begin' + #10 + '  WriteLn(A());' + #10 +
      Uses_.ToString() + 'end.' + #10;
end;

procedure TE2EHiddenNamesTests.CheckDeclared(AShift: Int);
var
  U, P, Expected: string;
begin
  Redeclare(AShift, False, U, P, Expected);
  AssertPrints('shift ' + IntToStr(AShift), P, Expected);
end;

procedure TE2EHiddenNamesTests.TestRun_EveryKindDeclaredAgain;
var
  I: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  WriteUnits();
  for I := 0 to Ord(High(TKind)) do
    CheckDeclared(I);
end;

procedure TE2EHiddenNamesTests.TestRun_EveryKindDeclaredAgainInAUnit;
var
  I: Int;
  U, P, Expected: string;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  WriteUnits();
  for I := 0 to Ord(High(TKind)) do
  begin
    Redeclare(I, True, U, P, Expected);
    WriteScratchUnit(U);
    AssertPrints('unit, shift ' + IntToStr(I), P, Expected);
  end;
end;

procedure TE2EHiddenNamesTests.TestCompile_HiddenNamesAreRefused;
const
  Statements: array[0..24] of string = (
    'H0 := 1;', 'WriteLn(H0);', 'Inc(H0);', 'WriteLn(ub.H0);', 'H1 := 1;',
    'H2();', 'ub.H2();', 'WriteLn(H3());', 'H4(1);', 'H4(''a'');',
    'WriteLn(H5);', 'WriteLn(ub.H5);', 'WriteLn(H6[0]);', 'WriteLn(H7);',
    'H8.Create();', 'WriteLn(SizeOf(H9));', 'WriteLn(Ord(H10.H10b));',
    'WriteLn(Ord(H10b));', 'WriteLn(Ord(HMember));', 'H12<Int64>.Create();',
    'ub.H12<Int64>.Create();', 'WriteLn(H13<Int64>(1));', 'WriteLn(H13(1));',
    'WriteLn(H12<Int64>(TObject(nil)) = nil);',
    'WriteLn(H12<string>(TObject(nil)) = nil);');
  Declarations: array[0..23] of string = (
    'var V: H8;', 'var V: ub.H8;', 'var V: array of H9;', 'type T = H10;',
    'type T = set of H10;', 'var V: array[H10] of Int64;', 'const C = H5;',
    'const C = HMember;', 'var V: Int64 = H5;', 'type T = class(H8) end;',
    'type T = class of H8;', 'procedure P(A: H9); begin end;', 'var V: H11;',
    'var V: H12<Int64>;', 'type T = class(H12<Int64>) end;',
    'type T = ^H9;', 'type T<X: H8> = class F: X; end;',
    'type T<X> = record F: H9; end;', 'type T<X> = class(H8) F: X; end;',
    'type T<X> = interface procedure M(A: H9); end;',
    'type T = interface procedure M(A: Int64 = H5); end;',
    'procedure P(A: Int64 = H5); begin end;',
    'function Q<T>(A: T): H12<T>; begin end;',
    'function Q<T: H8>(A: T): T; begin end;');
var
  Warm, I: Int;
  Output, What: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  WriteUnits();
  for Warm := 0 to 1 do
  begin
    What := 'cold: ';
    if Warm = 1 then
    begin
      What := 'warm: ';
      CompileAndRunInScratch(SeedSrc, Output, Code);
      AssertEquals('seed', UserTotal + #10, Output);
    end;
    for I := 0 to High(Statements) do
    begin
      if Warm = 0 then
        Clean();
      AssertRefused(What + Statements[I], 'program p;' + #10 + 'uses ua;' +
        #10 + 'begin' + #10 + '  ' + Statements[I] + #10 + 'end.' + #10,
        'Semantic error');
    end;
    for I := 0 to High(Declarations) do
    begin
      if Warm = 0 then
        Clean();
      AssertRefused(What + Declarations[I], 'program p;' + #10 + 'uses ua;' +
        #10 + Declarations[I] + #10 + 'begin' + #10 + 'end.' + #10,
        'Semantic error');
    end;
  end;
end;

procedure TE2EHiddenNamesTests.TestCompile_RefusalNamesTheUnit;
const
  Forms: array[0..5] of string = (
    'begin WriteLn(H5);', 'begin WriteLn(ub.H5);', 'begin WriteLn(ub.H0);',
    'begin WriteLn(Ord(HMember));', 'const C = HMember; begin',
    'type T = ^H9; begin');
var
  I: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  WriteUnits();
  for I := 0 to High(Forms) do
  begin
    Clean();
    AssertRefused(Forms[I], 'program p; uses ua; ' + Forms[I] + ' end.',
      'unit ''ub''');
  end;
end;

procedure TE2EHiddenNamesTests.TestRun_VariableTakenByALaterUnit;
var
  Output: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  Clean();
  WriteScratchUnit('''
    unit v1;
    interface
    var X: Int64;
    threadvar T: Int64;
    procedure Show;
    implementation
    procedure Show;
    begin
      WriteLn(X, ' ', T);
    end;
    end.
    ''');
  WriteScratchUnit('''
    unit va;
    interface
    procedure A;
    implementation
    uses v1;
    procedure A;
    begin
      X := 7;
      T := 8;
      Show();
    end;
    end.
    ''');
  WriteScratchUnit('''
    unit v2;
    interface
    var X: Int64;
    threadvar T: Int64;
    implementation
    end.
    ''');
  CompileAndRunInScratch('''
    program p;
    uses va, v2;
    begin
      A();
      WriteLn(X, ' ', T);
    end.
    ''', Output, Code);
  AssertEquals('output', '7 8' + #10 + '0 0' + #10, Output);
  AssertEquals('exit code', 0, Code);
end;

procedure TE2EHiddenNamesTests.TestRun_VariablesOfEveryShape;
const
  Line = '12 ns11 5r 10 2d 3 3 13 12 True True 1.5 7ts' + #10;
var
  Output: string;
  Code, I: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  WriteScratchUnit('''
    unit w1;
    interface
    type
      TR = record
        A: Int64;
        S: string;
      end;
      IG = interface
        function V: Int64;
      end;
      TG = class(TObject, IG)
        N: Int64;
        function V: Int64;
      end;
      TF = reference to function(A: Int64): Int64;
    var
      X: Int64;
      S: string;
      R: TR;
      Arr: array[0..3] of Int64;
      Dyn: array of string;
      G: IG;
      O: TG;
      Fn: TF;
      P: ^Int64;
      [Weak] W: TG;
      St: set of 0..7;
      D: Float64;
    threadvar
      T: Int64;
      TS: string;
    procedure Show;
    implementation
    function TG.V: Int64;
    begin
      Result := N;
    end;
    procedure Show;
    begin
      WriteLn(X, ' ', S, ' ', R.A, R.S, ' ', Arr[2], ' ', Length(Dyn), Dyn[1],
        ' ', G.V(), ' ', O.N, ' ', Fn(1), ' ', P^, ' ', W = O, ' ', 3 in St,
        ' ', D, ' ', T, TS);
    end;
    end.
    ''');
  WriteScratchUnit('''
    unit wa;
    interface
    type
      TB<Q> = class
        function Add(K: Q): Int64;
      end;
    function Bump: Int64; inline;
    procedure A;
    implementation
    uses SysUtils, w1;
    procedure ByRef(var V: Int64);
    begin
      V := V + 1;
    end;
    function Bump: Int64;
    begin
      Inc(X);
      Result := X;
    end;
    function TB<Q>.Add(K: Q): Int64;
    begin
      X := X + 5;
      T := T + 1;
      Result := X;
    end;
    procedure A;
    var
      I: Int;
      procedure Nested;
      begin
        X := X + 1;
        S := 'n';
      end;
    begin
      X := 7;
      ByRef(X);
      Inc(X, 2);
      Nested();
      S := S + 's' + IntToStr(X);
      R.A := 4;
      R.S := 'r';
      Inc(R.A);
      Arr[2] := 9;
      Inc(Arr[2]);
      SetLength(Dyn, 2);
      Dyn[1] := 'd';
      O := TG.Create();
      O.N := 3;
      G := O;
      W := O;
      Fn := function(Z: Int64): Int64 begin Result := Z + X; end;
      P := @X;
      P^ := P^ + 1;
      St := [3];
      Include(St, 4);
      Exclude(St, 4);
      D := 1.5;
      T := 6;
      Inc(T);
      TS := 'ts';
      for I := 0 to 1 do
        Arr[I] := Arr[I] + I;
      Show();
    end;
    end.
    ''');
  WriteScratchUnit('''
    unit w2;
    interface
    var
      X, S, R, Arr, Dyn, G, O, Fn, P, W, St, D, T, TS: Int64;
    implementation
    end.
    ''');
  { the second time from the objects }
  for I := 0 to 1 do
  begin
    if I = 0 then
      Clean();
    CompileAndRunInScratch('''
      program p;
      uses wa, w2;
      var
        B: TB<Int64>;
      begin
        A();
        WriteLn(Bump());
        B := TB<Int64>.Create();
        WriteLn(B.Add(1));
        WriteLn(X, S, R, T);
        A();
      end.
      ''', Output, Code);
    AssertEquals('unit', Line + '13' + #10 + '18' + #10 + '0000' + #10 + Line,
      Output);
    CompileAndRunInScratch('''
      program p;
      uses wa;
      var
        X, S, T: string;
        O: Int64;
      const
        Arr = 'c';
        D = 3;
      procedure R;
      begin
        WriteLn('R');
      end;
      begin
        A();
        WriteLn(Bump());
        WriteLn(X, S, T, O, Arr, D);
        R();
      end.
      ''', Output, Code);
    AssertEquals('program', Line + '13' + #10 + '0c3' + #10 + 'R' + #10,
      Output);
  end;
end;

procedure TE2EHiddenNamesTests.TestRun_CastToAGenericInstance;
var
  Output: string;
  Code: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  WriteScratchUnit('''
    unit gcast;
    interface
    type
      TPub<T> = class
        F: T;
      end;
      TQueue<T> = class
        Item: TObject;
        procedure Put(A: T);
        function Take: T;
      end;
    function Same<T>(A: T): T;
    implementation
    type
      TWaiter<T> = class
        V: T;
      end;
    procedure TQueue<T>.Put(A: T);
    var
      W: TWaiter<T>;
    begin
      W := TWaiter<T>.Create();
      W.V := A;
      Item := W;
    end;
    function TQueue<T>.Take: T;
    begin
      Result := TWaiter<T>(Item).V;
    end;
    function Same<T>(A: T): T;
    begin
      Result := A;
    end;
    end.
    ''');
  CompileAndRunInScratch('''
    program p;
    uses gcast;
    var
      Q: TQueue<Int64>;
      B: TPub<Int64>;
      O: TObject;
    begin
      Q := TQueue<Int64>.Create();
      Q.Put(4);
      WriteLn(Q.Take());
      B := TPub<Int64>.Create();
      B.F := 5;
      O := B;
      WriteLn(TPub<Int64>(O).F);
      WriteLn(Same<Int64>(6));
    end.
    ''', Output, Code);
  AssertEquals('output', '4' + #10 + '5' + #10 + '6' + #10, Output);
end;

procedure TE2EHiddenNamesTests.TestCompile_GenericOfALinkedUnit;
const
  Sources: array[0..3] of string = (
    'type H12<T> = class G: T; end; var V: H12<Int64>; begin A(); end.',
    'function H13<T>(A: T): T; begin Result := A; end; begin A(); end.',
    'type TPriv<T> = class G: T; end; var V: TPriv<Int64>; begin B(); end.',
    'function Priv<T>(A: T): T; begin Result := A; end; begin B(); end.');
var
  Output: string;
  Code, I, Warm: Int;
begin
  if not ToolchainAvailable() then
  begin
    Ignore('<toolchain not available>');
    Exit;
  end;
  WriteUnits();
  WriteScratchUnit('''
    unit uprivate;
    interface
    function B: Int64;
    implementation
    type
      TPriv<T> = class
        P, F: T;
      end;
    function Priv<T>(A: T): T;
    begin
      Result := A;
    end;
    function B: Int64;
    var
      V: TPriv<Int64>;
    begin
      V := TPriv<Int64>.Create();
      V.F := Priv<Int64>(4);
      Result := V.F;
    end;
    end.
    ''');
  for Warm := 0 to 1 do
  begin
    if Warm = 1 then
    begin
      CompileAndRunInScratch('program s;' + #10 + 'uses ua, uprivate;' + #10 +
        'begin WriteLn(A(), '' '', B()); end.' + #10, Output, Code);
      AssertEquals('seed', UserTotal + ' 4' + #10, Output);
    end;
    for I := 0 to High(Sources) do
    begin
      if Warm = 0 then
        Clean();
      AssertRefused(IntToStr(Warm) + ', source ' + IntToStr(I), 'program p;' +
        #10 + 'uses ua, uprivate;' + #10 + Sources[I] + #10,
        'is declared in both');
    end;
  end;
end;

initialization
  RegisterTest(TE2EHiddenNamesTests);

end.
