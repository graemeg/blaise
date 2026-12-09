program Compare;

var
  X: Int;
begin
  // tag::body[]
  X := 5;
  WriteLn((X > 0) and (X < 10));      // comparisons need parentheses beside and/or
  WriteLn(X in [1..9], ' ', X <> 5);
  WriteLn(1 = 1.0, ' ', 0.1 + 0.2 = 0.3);
  // end::body[]
end.
