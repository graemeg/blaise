program Exits;

// tag::body[]
function IndexOf(const AItems: array of string; const AWanted: string): Int;
var
  I: Int;
begin
  for I := 0 to High(AItems) do
    if AItems[I] = AWanted then
      Exit(I);                  // set Result and return
  Result := -1;
end;

procedure Report(N: Int);
begin
  if N < 0 then
    Exit;                       // return from a procedure
  WriteLn('found at ', N);
end;
// end::body[]

begin
  Report(IndexOf(['red', 'green', 'blue'], 'green'));
  Report(IndexOf(['red', 'green', 'blue'], 'pink'));
end.
