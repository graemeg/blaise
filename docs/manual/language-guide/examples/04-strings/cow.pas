program CopyOnWrite;

var
  A, B: string;
begin
  // tag::body[]
  A := 'cat';
  B := A;             // B shares A's text
  B[0] := Ord('b');   // B gets its own copy before the change
  WriteLn(A, ' ', B);
  // end::body[]
end.
