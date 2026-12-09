program Width;

var
  A, B: Byte;
  N: Int32;
  Big: Int;
begin
  // tag::body[]
  A := 255;
  B := 1;
  WriteLn(A + B);                 // promoted: 256, not 0
  N := High(Int32);
  WriteLn(N + 1);                 // promoted to Int64: 2147483648
  N := N + 1;                     // stored back into an Int32: wraps
  WriteLn(N);
  Big := High(Int);
  WriteLn(Big + 1);               // 64-bit arithmetic wraps
  // end::body[]
end.
