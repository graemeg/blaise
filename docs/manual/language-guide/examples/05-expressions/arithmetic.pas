program Arithmetic;

begin
  // tag::body[]
  WriteLn(7 + 3 * 2, ' ', (7 + 3) * 2);     // * binds tighter than +
  WriteLn(7 / 2);                           // real division: always a float
  WriteLn(7 div 2, ' ', -7 div 2);          // integer division truncates towards zero
  WriteLn(7 mod 3, ' ', -7 mod 3);          // the remainder takes the dividend's sign
  WriteLn(7.5 mod 2.0);                     // mod works on floats too
  WriteLn(-(3 - 5), ' ', Abs(-4));
  // end::body[]
end.
