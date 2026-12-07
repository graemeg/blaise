{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

unit blaise.codegen.native.arm64.promo;

{ Register promotion of scalar locals for the arm64 backend
  (docs/arm64-register-promotion-design.adoc).

  TArm64PromoTracker observes one routine's emission: every frame-slot load
  and store of a name (weighted by the loop depth it happens at), every
  request for a slot's address (which rules the name out), and every
  exception frame (which rules the routine out).  ChoosePromotions then
  picks the heaviest eligible names for the pool registers.

  The routine is then emitted again with the chosen names in registers
  (Assign / RegOf); a path that still needs a promoted name's slot calls
  Fail, and the routine is emitted a third time, unpromoted.
  GArm64PromoTrace (set by tests) and BLAISE_PROMO_LOG=1 (stderr) receive
  one line per routine, and one more when a promoted emission fails. }

interface

uses
  SysUtils, Classes, Generics.Collections;

const
  { The callee-saved registers no other arm64 code generation uses:
    x24-x28. }
  PROMO_POOL_SIZE = 5;
  { The loop depth beyond which a use weighs no more. }
  PROMO_MAX_DEPTH = 5;
  { The least weight worth a pool register: the register's save and restore
    cost two memory accesses, so a name must save more than two. }
  PROMO_MIN_WEIGHT = 3;

type
  TArm64PromoTracker = class
  private
    FWeight: TDictionary<string, Int>;
    FSpoiled: TStringList;
    FHasTry: Boolean;
    FRegs: TDictionary<string, string>;
    FRegNames: TStringList;
    FFailure: string;
    FHidden: TStringList;
  public
    { The number of loops (for, for-in, while, repeat) enclosing the code
      being emitted. }
    LoopDepth: Int;
    { The routine is being emitted again after its names were chosen: no
      new choice is made. }
    SecondPass: Boolean;
    { The prologue's zero-initialisation is being emitted: its stores are
      frame setup, not uses, and add no weight. }
    Muted: Boolean;
    constructor Create();
    destructor Destroy(); override;
    { A load or store of AName's frame slot at the current loop depth. }
    procedure NoteSlotUse(const AName: string);
    { AName's slot address was asked for: it must stay in its slot. }
    procedure Spoil(const AName: string);
    { The routine sets up an exception frame (setjmp). }
    procedure NoteTry();
    function Weight(const AName: string): Int;
    function IsSpoiled(const AName: string): Boolean;
    { Promoted emission: AName lives in register AReg. }
    procedure Assign(const AName, AReg: string);
    { The register promoted AName lives in, or ''. }
    function RegOf(const AName: string): string;
    { The promoted names, in pool register order. }
    function PromotedNames(): TStringList;
    { The promoted emission cannot stand (AReason says why): the routine is
      emitted again unpromoted.  The first reason is kept. }
    procedure Fail(const AReason: string);
    function Failed(): Boolean;
    { A hidden slot the backend made (a counted loop's bound) that is a
      candidate after the declared names, in the order noted. }
    procedure NoteHidden(const AName: string);
    function Hidden(): TStringList;
    property HasTry: Boolean read FHasTry;
    property Failure: string read FFailure;
  end;

{ The pool register for slot AIndex (0-based): x24, x25, x26, x27. }
function PromoPoolReg(AIndex: Int): string;

{ Picks up to PROMO_POOL_SIZE names from ACandidates (eligible by type and
  kind, in declaration order) for ATracker's routine: not spoiled, weighing
  at least PROMO_MIN_WEIGHT, heaviest first, declaration order breaking
  ties. }
function ChoosePromotions(ATracker: TArm64PromoTracker;
  ACandidates: TStringList): TStringList;

var
  { When non-nil, each promotion decision is added as one line:
    '<routine>: <name>=<reg> ...' or '<routine>: none (<reason>)'. }
  GArm64PromoTrace: TStringList;

implementation

constructor TArm64PromoTracker.Create();
begin
  inherited Create();
  FWeight := TDictionary<string, Int>.Create();
  FSpoiled := TStringList.Create();
  FSpoiled.CaseSensitive := True;
  FRegs := TDictionary<string, string>.Create();
  FRegNames := TStringList.Create();
  FRegNames.CaseSensitive := True;
  FHidden := TStringList.Create();
  FHidden.CaseSensitive := True;
end;

destructor TArm64PromoTracker.Destroy();
begin
  FWeight.Free();
  FSpoiled.Free();
  FRegs.Free();
  FRegNames.Free();
  FHidden.Free();
  inherited Destroy();
end;

procedure TArm64PromoTracker.NoteSlotUse(const AName: string);
var
  W, D, I: Int;
begin
  if Muted then Exit;
  D := LoopDepth;
  if D > PROMO_MAX_DEPTH then
    D := PROMO_MAX_DEPTH;
  W := 1;
  for I := 1 to D do
    W := W * 8;
  if FWeight.ContainsKey(AName) then
    FWeight[AName] := FWeight[AName] + W
  else
    FWeight.Add(AName, W);
end;

procedure TArm64PromoTracker.Spoil(const AName: string);
begin
  if FSpoiled.IndexOf(AName) < 0 then
    FSpoiled.Add(AName);
end;

procedure TArm64PromoTracker.NoteTry();
begin
  FHasTry := True;
end;

function TArm64PromoTracker.Weight(const AName: string): Int;
begin
  if not FWeight.TryGetValue(AName, Result) then
    Result := 0;
end;

function TArm64PromoTracker.IsSpoiled(const AName: string): Boolean;
begin
  Result := FSpoiled.IndexOf(AName) >= 0;
end;

procedure TArm64PromoTracker.Assign(const AName, AReg: string);
begin
  FRegs.Add(AName, AReg);
  FRegNames.Add(AName);
end;

function TArm64PromoTracker.RegOf(const AName: string): string;
begin
  if not FRegs.TryGetValue(AName, Result) then
    Result := '';
end;

function TArm64PromoTracker.PromotedNames(): TStringList;
begin
  Result := FRegNames;
end;

procedure TArm64PromoTracker.Fail(const AReason: string);
begin
  if FFailure = '' then
    FFailure := AReason;
end;

function TArm64PromoTracker.Failed(): Boolean;
begin
  Result := FFailure <> '';
end;

procedure TArm64PromoTracker.NoteHidden(const AName: string);
begin
  if FHidden.IndexOf(AName) < 0 then
    FHidden.Add(AName);
end;

function TArm64PromoTracker.Hidden(): TStringList;
begin
  Result := FHidden;
end;

function PromoPoolReg(AIndex: Int): string;
begin
  Result := 'x' + IntToStr(24 + AIndex);
end;

function ChoosePromotions(ATracker: TArm64PromoTracker;
  ACandidates: TStringList): TStringList;
var
  Names: TStringList;
  Weights: TList<Int>;
  I, Best, BestIdx: Int;
begin
  Result := TStringList.Create();
  Result.CaseSensitive := True;
  Names := TStringList.Create();
  Weights := TList<Int>.Create();
  try
    for I := 0 to ACandidates.Count - 1 do
      if not ATracker.IsSpoiled(ACandidates.Strings[I]) and
         (ATracker.Weight(ACandidates.Strings[I]) >= PROMO_MIN_WEIGHT) then
      begin
        Names.Add(ACandidates.Strings[I]);
        Weights.Add(ATracker.Weight(ACandidates.Strings[I]));
      end;
    while Result.Count < PROMO_POOL_SIZE do
    begin
      Best := 0;
      BestIdx := -1;
      for I := 0 to Names.Count - 1 do
        if Weights.Get(I) > Best then
        begin
          Best := Weights.Get(I);
          BestIdx := I;
        end;
      if BestIdx < 0 then
        Break;
      Result.Add(Names.Strings[BestIdx]);
      Weights.SetItem(BestIdx, 0);
    end;
  finally
    Weights.Free();
    Names.Free();
  end;
end;

end.
