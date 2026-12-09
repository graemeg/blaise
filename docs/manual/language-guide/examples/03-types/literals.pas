program Literals;

begin
  // tag::body[]
  WriteLn(1_000_000);     // underscores group digits
  WriteLn($FF);           // hexadecimal
  WriteLn(%1010_0101);    // binary
  WriteLn(&17);           // octal
  WriteLn(2.5e3);         // a float, with an exponent
  WriteLn(1.0 / 3.0);     // Float64: 15 significant digits
  // end::body[]
end.
