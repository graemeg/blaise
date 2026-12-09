program Sets;

type
  TDay = (Mon, Tue, Wed, Thu, Fri, Sat, Sun);
  TDays = set of TDay;

var
  Weekend: TDays;
  Vowels: set of Byte;
begin
  // tag::sets[]
  Weekend := [Sat, Sun];
  WriteLn(Sun in Weekend);
  Vowels := [Ord('a'), Ord('e'), Ord('i'), Ord('o'), Ord('u')];
  WriteLn(Ord('e') in Vowels);
  // end::sets[]
end.
