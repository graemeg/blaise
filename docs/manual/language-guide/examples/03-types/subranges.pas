program Subranges;

// tag::body[]
type
  TDigit = 0..9;
  TPercent = 0..100;
  TSuit = (Clubs, Diamonds, Hearts, Spades);
  TRed = Diamonds..Hearts;

var
  D: TDigit;
  R: TRed;
begin
  D := 7;
  R := Hearts;
  WriteLn(D, ' ', SizeOf(TDigit), ' ', SizeOf(TPercent));
  WriteLn(Ord(R), ' ', Ord(Low(TRed)), ' ', Ord(High(TRed)));
end.
// end::body[]
