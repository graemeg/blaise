program Enumerator;

// tag::body[]
type
  // Counts from 1 to a limit; a record, so the loop allocates nothing.
  TCountEnumerator = record
    FCurrent, FLimit: Int;
    function MoveNext(): Boolean;
    property Current: Int read FCurrent;
  end;

  TCountTo = record
    Limit: Int;
    function GetEnumerator(): TCountEnumerator;
  end;

function TCountEnumerator.MoveNext(): Boolean;
begin
  FCurrent := FCurrent + 1;
  Result := FCurrent <= FLimit;
end;

function TCountTo.GetEnumerator(): TCountEnumerator;
begin
  Result.FCurrent := 0;
  Result.FLimit := Limit;
end;

function CountTo(N: Int): TCountTo;
begin
  Result.Limit := N;
end;

var
  I: Int;
begin
  for I in CountTo(4) do
    Write(I, ' ');
  WriteLn();
end.
// end::body[]
