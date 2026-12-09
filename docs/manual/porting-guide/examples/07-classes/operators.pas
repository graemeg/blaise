program Operators;

type
  // tag::operator[]
  TVec = record
    X, Y: Float64;
    class operator Add(const A, B: TVec): TVec;
  end;
  // end::operator[]

class operator TVec.Add(const A, B: TVec): TVec;
begin
  Result.X := A.X + B.X;
  Result.Y := A.Y + B.Y;
end;

var
  A, B, C: TVec;
begin
  A.X := 1; A.Y := 2;
  B.X := 3; B.Y := 4;
  C := A + B;
  WriteLn(C.X:0:1, ' ', C.Y:0:1);
end.
