program Counter;

var
  I: Int;
  B: Byte;
begin
  // tag::body[]
  for I := 1 to 3 do
    ;
  WriteLn(I);                 // a completed loop leaves End + 1
  for I := 5 to 1 do
    WriteLn('never');
  WriteLn(I);                 // an empty range leaves Start
  for B := 250 to 255 do      // ends at 255, rather than wrapping round
    ;
  WriteLn(B);                 // End + 1, wrapped to a Byte
  // end::body[]
end.
