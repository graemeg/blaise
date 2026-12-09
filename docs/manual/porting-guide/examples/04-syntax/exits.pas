program Exits;

// tag::nogoto[]
function FindFirstNegative(const Values: array of Int): Int;
var
  I: Int;
begin
  for I := 0 to High(Values) do
    if Values[I] < 0 then
      Exit(I);                  // where FPC code might goto a label
  Result := -1;
end;
// end::nogoto[]

begin
  WriteLn(FindFirstNegative([3, 1, -4, 1]));
  WriteLn(FindFirstNegative([2, 7]));
end.
