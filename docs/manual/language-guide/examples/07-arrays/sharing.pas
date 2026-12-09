program Sharing;

var
  A, B, C: array of Int;

begin
  // tag::body[]
  A := [1, 2, 3];
  B := A;           // B and A share one array
  B[0] := 10;
  WriteLn(A[0], ' ', A = B);

  C := Copy(A);     // C has its own copy
  C[0] := 20;
  WriteLn(A[0], ' ', A = C);

  SetLength(B, 4);  // resizing gives B its own array
  B[1] := 30;
  WriteLn(A[1], ' ', Length(A), ' ', Length(B));
  // end::body[]
end.
