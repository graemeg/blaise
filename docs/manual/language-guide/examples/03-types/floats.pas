program Floats;

uses
  Math;

var
  D: Float64;
  S: Float32;
  I: Int;
begin
  // tag::body[]
  D := 1.0 / 3.0;
  S := 1.0 / 3.0;
  WriteLn(D);              // 15 significant digits
  WriteLn(S);              // 7 significant digits
  I := 7;
  D := I;                  // an integer widens to a float
  WriteLn(D / 2);          // '/' always gives a float
  WriteLn(I div 2, ' ', I mod 2);
  WriteLn(Round(2.5), ' ', Round(3.5), ' ', Trunc(-2.7));
  WriteLn(Floor(-2.5), ' ', Ceil(-2.5), ' ', Frac(-2.75));
  // end::body[]
end.
