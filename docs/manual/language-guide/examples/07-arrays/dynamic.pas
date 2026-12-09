program DynamicArrays;

var
  Fib: array of Int;
  Names: array of string;
  I: Int;

// tag::squares[]
function Squares(N: Int): array of Int;
var
  K: Int;
begin
  SetLength(Result, N);
  for K := 0 to N - 1 do
    Result[K] := K * K;
end;
// end::squares[]

procedure Show(const Title: string; const V: array of Int);
var
  X: Int;
begin
  Write(Title, ':');
  for X in V do
    Write(' ', X);
  WriteLn();
end;

begin
  // tag::body[]
  WriteLn(Length(Fib), ' ', High(Fib), ' ', Fib = nil);
  SetLength(Fib, 8);
  Fib[0] := 0;
  Fib[1] := 1;
  for I := 2 to High(Fib) do
    Fib[I] := Fib[I - 1] + Fib[I - 2];
  Show('fib', Fib);

  Names := ['Ann', 'Bob'];
  Names := Names + ['Cy'];
  Insert('Al', Names, 0);
  Delete(Names, 2, 1);
  WriteLn(Length(Names), ' names, last ', Names[High(Names)]);

  Show('squares', Squares(5));
  Show('middle', Copy(Squares(5), 1, 3));
  // end::body[]
end.
