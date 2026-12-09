program Constants;

// tag::body[]
const
  MaxUsers = 100;                    // an untyped constant: its type is inferred
  Greeting = 'Hello';
  Limit = MaxUsers * 2 + 1;          // a constant expression
  Mask = (1 shl 4) or 3;
  Tau = 2 * 3.14159265358979;        // a float constant expression
  Rate: Float64 = 0.25;              // a typed constant
  Primes: array[0..4] of Int = (2, 3, 5, 7, 11);

begin
  WriteLn(Greeting, ' ', Limit, ' ', Mask);
  WriteLn(Tau:0:4, ' ', Rate:0:2, ' ', Primes[3]);
end.
// end::body[]
