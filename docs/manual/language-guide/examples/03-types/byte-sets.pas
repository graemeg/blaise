program ByteSets;

// tag::body[]
var
  Vowels: set of Byte;
  C: Byte;
  Text: string;
  Count: Int;
begin
  Vowels := [Ord('a'), Ord('e'), Ord('i'), Ord('o'), Ord('u')];
  Text := 'programming in blaise';
  Count := 0;
  for C in Text do
    if C in Vowels then
      Count := Count + 1;
  WriteLn(Count, ' vowels');
end.
// end::body[]
