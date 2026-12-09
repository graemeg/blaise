program OpenArrays;

type
  TInts = array of Int;

var
  Fixed: array[1..3] of Int;
  Grown: array of Int;

// tag::routines[]
function Sum(const Values: array of Int): Int;
var
  X: Int;
begin
  Result := 0;
  for X in Values do
    Result := Result + X;
end;

procedure Number(var Values: array of Int);
var
  I: Int;
begin
  for I := 0 to High(Values) do
    Values[I] := I + 1;
end;
// end::routines[]

// tag::resize[]
procedure Append(var Values: TInts; V: Int);
begin
  SetLength(Values, Length(Values) + 1);
  Values[High(Values)] := V;
end;
// end::resize[]

begin
  // tag::body[]
  Number(Fixed);
  SetLength(Grown, 5);
  Number(Grown);
  WriteLn(Sum(Fixed), ' ', Sum(Grown), ' ', Sum([100, 200]), ' ', Sum([]));
  Append(Grown, 10);
  WriteLn(Length(Grown), ' ', Sum(Grown));
  // end::body[]
end.
