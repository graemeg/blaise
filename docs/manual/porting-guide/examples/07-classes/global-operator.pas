// doc-example: rejected "A global operator is not supported in Blaise"
program GlobalOperator;

type
  TVec = record
    X, Y: Float64;
  end;

operator + (const A, B: TVec): TVec;
begin
  Result.X := A.X + B.X;
  Result.Y := A.Y + B.Y;
end;

begin
end.
