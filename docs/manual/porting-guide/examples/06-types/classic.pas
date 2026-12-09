program Classic;

// tag::classic[]
uses
  ClassicPascalTypes;           // Integer, Cardinal, Word, Double, ...

var
  I: Integer;                   // the same type as Int32
  D: Double;                    // the same type as Float64
  N: Int32;
begin
  I := 40;
  N := I + 2;                   // no conversion between the two spellings
  D := N / 4;
  WriteLn(N, ' ', D:0:2);
end.
// end::classic[]
