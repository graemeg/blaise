program ZeroInit;

type
  TTotals = record
    Count: Int;
    Sum: Float64;
    Name: string;
  end;

// tag::zero[]
// No "Result := 0", "Count := 0" or "FillChar(T, ...)" is needed:
// each starts at zero.
function CountEven(const A: array of Int): Int;
var
  I: Int;
begin
  for I := Low(A) to High(A) do
    if A[I] mod 2 = 0 then
      Result := Result + 1;
end;

procedure Show();
var
  Count: Int;
  Ready: Boolean;
  Name: string;
  T: TTotals;
  Obj: TObject;
begin
  WriteLn(Count, ' ', Ready, ' [', Name, '] ', T.Count, ' ', T.Sum:0:1,
    ' [', T.Name, '] ', Obj = nil);
end;
// end::zero[]

begin
  Show();
  WriteLn(CountEven([1, 2, 3, 4]));
end.
