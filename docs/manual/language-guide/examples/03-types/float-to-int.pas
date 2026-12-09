// doc-example: rejected "use Trunc or Round to convert a float to an integer"
program FloatToInt;

var
  D: Float64;
  I: Int32;
begin
  D := 2.5;
  I := Int32(D);
end.
