// doc-example: rejected "'with' is not supported in Blaise: name the record or object in each access"
program WithStatement;

type
  TPoint = record
    X, Y: Int;
  end;

var
  P: TPoint;
begin
  with P do
    X := 1;
end.
