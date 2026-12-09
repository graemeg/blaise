program StaticArrays;

const
  Size = 3;

type
  TTriple = array[0..Size - 1] of Int;
  TSuit = (Clubs, Diamonds, Hearts, Spades);

var
  Scores: array[1..5] of Int;
  Copied, Original: TTriple;
  Dealt: array[TSuit] of Int;
  Answer: array[Boolean] of string = ('no', 'yes');
  I: Int;

// tag::param[]
procedure Clear(T: TTriple);
begin
  T[0] := 0;  // changes this routine's copy only
end;
// end::param[]

begin
  // tag::body[]
  for I := Low(Scores) to High(Scores) do
    Scores[I] := I * 10;
  WriteLn(Length(Scores), ' scores, from ', Scores[1], ' to ', Scores[5]);

  Original[0] := 1;
  Copied := Original;
  Copied[0] := 2;
  Clear(Original);
  WriteLn(Original[0], ' ', Copied[0]);

  Dealt[Hearts] := 13;
  WriteLn(Dealt[Hearts], ' ', Dealt[Spades], ' ', Answer[Dealt[Spades] = 0]);
  WriteLn(SizeOf(Scores), ' bytes');
  // end::body[]
end.
