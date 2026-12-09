{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit cp.test.e2e.enumnames;

{ E2E tests for enumeration names (ADR-0143): the generated name and
  lookup routines run, on every enumeration shape, across units, and in a
  routine's local type. }

interface

uses
  blaise.testing, classes, cp.test.e2e.base, SysUtils;

type
  [Threaded]
  TE2EEnumNamesTests = class(TE2ETestCase)
  protected
    procedure SetUp; override;
  published
    procedure TestRun_NameOf_PlainEnum;
    procedure TestRun_NameOf_ExplicitOrdinals;
    procedure TestRun_NameOf_DisplayNames;
    procedure TestRun_TryFromName_RoundTrip;
    procedure TestRun_FromName_RaisesEConvertError;
    procedure TestRun_NameOf_EnumFromAUnit;
    procedure TestRun_NameOf_LocalEnum;
    procedure TestRun_NameOf_QuotesAndUtf8;
  end;

implementation

procedure TE2EEnumNamesTests.SetUp;
begin
  inherited SetUp();
  SetUpScratch('compiler/target/test-e2e-enumnames');
end;

procedure TE2EEnumNamesTests.TestRun_NameOf_PlainEnum;
const
  Src =
    '''
        program P;
        type
          TDir = (dNorth, dEast, dSouth, dWest);
        var
          D: TDir;
        begin
          for D := Low(TDir) to High(TDir) do
            WriteLn(TDir.NameOf(D));
          WriteLn(TDir.NameOf(Succ(dNorth)) + '!')
        end.
        ''';
begin
  AssertRunsOnAll(Src,
    'dNorth' + LineEnding + 'dEast' + LineEnding + 'dSouth' + LineEnding +
    'dWest' + LineEnding + 'dEast!' + LineEnding, 0);
end;

procedure TE2EEnumNamesTests.TestRun_NameOf_ExplicitOrdinals;
const
  { gaps and a negative ordinal; a value with no member has no name }
  Src =
    '''
        program P;
        type
          TLevel = (lLow = -5, lMid = 10, lHigh, lTop = 1000);
        begin
          WriteLn(TLevel.NameOf(lLow), ' ', TLevel.NameOf(lMid), ' ',
            TLevel.NameOf(lHigh), ' ', TLevel.NameOf(lTop));
          WriteLn('[', TLevel.NameOf(TLevel(12)), ']')
        end.
        ''';
begin
  AssertRunsOnAll(Src, 'lLow lMid lHigh lTop' + LineEnding + '[]' + LineEnding, 0);
end;

procedure TE2EEnumNamesTests.TestRun_NameOf_DisplayNames;
const
  Src =
    '''
        program P;
        type
          TStatus = enum
            sOk = ('OK'),
            sNotFound = ('Not Found'),
            sTeapot;
          end;
        var
          S: TStatus;
        begin
          for S := Low(TStatus) to High(TStatus) do
            WriteLn(Ord(S), ' ', TStatus.NameOf(S));
          S := sTeapot;
          case S of
            sTeapot: WriteLn('case works')
          end
        end.
        ''';
begin
  AssertRunsOnAll(Src,
    '0 OK' + LineEnding + '1 Not Found' + LineEnding + '2 sTeapot' +
    LineEnding + 'case works' + LineEnding, 0);
end;

procedure TE2EEnumNamesTests.TestRun_TryFromName_RoundTrip;
const
  { ASCII letters match whatever their case; a miss leaves Low(TEnum) }
  Src =
    '''
        program P;
        type
          TStatus = enum
            sOk = ('OK'),
            sNotFound = ('Not Found')
          end;
          TLevel = (lMid = 10, lHigh);
        var
          S: TStatus;
          L: TLevel;
        begin
          WriteLn(TStatus.TryFromName('not found', S), ' ', Ord(S));
          WriteLn(TStatus.TryFromName('sNotFound', S), ' ', Ord(S));
          WriteLn(TLevel.TryFromName('LHIGH', L), ' ', Ord(L));
          L := lHigh;
          WriteLn(TLevel.TryFromName('nothing', L), ' ', Ord(L))
        end.
        ''';
begin
  AssertRunsOnAll(Src,
    'True 1' + LineEnding + 'False 0' + LineEnding + 'True 11' + LineEnding +
    'False 10' + LineEnding, 0);
end;

procedure TE2EEnumNamesTests.TestRun_FromName_RaisesEConvertError;
const
  Src =
    '''
        program P;
        uses SysUtils;
        type
          TDir = (dNorth, dEast);
        var
          D: TDir;
        begin
          D := TDir.FromName('DEAST');
          WriteLn(Ord(D));
          try
            D := TDir.FromName('Up');
          except
            on E: EConvertError do
              WriteLn(E.Message)
          end
        end.
        ''';
begin
  AssertRunsOnAll(Src,
    '1' + LineEnding + '"Up" is not a valid TDir name' + LineEnding, 0);
end;

procedure TE2EEnumNamesTests.TestRun_NameOf_EnumFromAUnit;
const
  UnitSrc =
    '''
        unit EnumNamesU;
        interface
        type
          TSuit = enum
            sClubs = ('Clubs'),
            sHearts = ('Hearts')
          end;
          TRank = (rAce = 1, rKing = 13);
        function Describe(S: TSuit): string;
        implementation
        function Describe(S: TSuit): string;
        begin
          Result := 'suit ' + TSuit.NameOf(S);
        end;
        end.
        ''';
  Src =
    '''
        program P;
        uses EnumNamesU;
        var
          S: TSuit;
        begin
          WriteLn(Describe(sHearts));
          WriteLn(TSuit.NameOf(sClubs), ' ', TRank.NameOf(rKing));
          WriteLn(TSuit.TryFromName('hearts', S), ' ', Ord(S))
        end.
        ''';
var
  Outp: string;
  Rc: Int;
begin
  AssertTrue('compiles and runs',
    CompileAndRunWithUnit('EnumNamesU', UnitSrc, Src, Outp, Rc));
  AssertEquals('exit code', 0, Rc);
  AssertEquals('output',
    'suit Hearts' + LineEnding + 'Clubs rKing' + LineEnding + 'True 1' +
    LineEnding, Outp);
end;

procedure TE2EEnumNamesTests.TestRun_NameOf_LocalEnum;
const
  { two routines declare a local type of the same name }
  Src =
    '''
        program P;

        procedure A();
        type
          TMode = (mRead, mWrite);
        begin
          WriteLn(TMode.NameOf(mWrite));
        end;

        procedure B();
        type
          TMode = enum mFast = ('fast'), mSlow = ('slow') end;
        begin
          WriteLn(TMode.NameOf(mSlow));
        end;

        begin
          A();
          B()
        end.
        ''';
begin
  AssertRunsOnAll(Src, 'mWrite' + LineEnding + 'slow' + LineEnding, 0);
end;

procedure TE2EEnumNamesTests.TestRun_NameOf_QuotesAndUtf8;
const
  Src =
    '''
        program P;
        type
          TPlace = enum
            pCafe = ('Café'),
            pPub = ('Bob''s Pub')
          end;
        var
          Place: TPlace;
        begin
          WriteLn(TPlace.NameOf(pCafe), '|', TPlace.NameOf(pPub));
          WriteLn(TPlace.TryFromName('BOB''S PUB', Place), ' ', Ord(Place))
        end.
        ''';
begin
  AssertRunsOnAll(Src, 'Café|Bob''s Pub' + LineEnding + 'True 1' + LineEnding, 0);
end;

initialization
  RegisterTest(TE2EEnumNamesTests);

end.
