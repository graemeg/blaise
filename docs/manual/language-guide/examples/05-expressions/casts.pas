program Casts;

var
  D: Float64;
  I: Int;
  B: Byte;
begin
  // tag::body[]
  I := 300;
  B := Byte(I);              // an integer cast keeps the low bits: 44
  WriteLn(B);
  D := I;                    // an integer widens to a float implicitly
  WriteLn(D / 7:0:3);
  I := Round(D / 7);         // a float becomes an integer only by Round or Trunc
  WriteLn(I, ' ', Trunc(D / 7));
  WriteLn(Ord(True), ' ', Boolean(1));
  // end::body[]
end.
