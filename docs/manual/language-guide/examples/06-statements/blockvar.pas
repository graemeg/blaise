program BlockVar;

// tag::body[]
procedure Totals(const AValues: array of Int);
var
  I: Int;
begin
  for I := 0 to High(AValues) do
  begin
    var Doubled: Int := AValues[I] * 2;      // visible to the end of this block
    Write(Doubled, ' ');
  end;
  WriteLn();
end;
// end::body[]

begin
  Totals([1, 2, 3]);
end.
