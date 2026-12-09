program ZeroInit;

type
  TPoint = record
    X, Y: Int;
  end;

// tag::body[]
var
  Counter: Int = 10;                        // a global with an initial value
  Names: array[0..1] of string = ('Ann', 'Bob');

procedure Show();
var
  N: Int;
  S: string;
  B: Boolean;
  P: TPoint;
  O: TObject;
begin
  // Every variable starts at its zero value.
  WriteLn(N, ' [', S, '] ', B, ' ', P.X, ',', P.Y, ' ', O = nil);
end;

begin
  Show();
  WriteLn(Counter, ' ', Names[1]);
end.
// end::body[]
