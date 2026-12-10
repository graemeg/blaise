program Lambdas;

type
  TIntFunc = reference to function(N: Int): Int;

function Apply(F: TIntFunc; N: Int): Int;
begin
  Result := F(N);
end;

var
  Offset: Int;
  AddOffset: TIntFunc;
begin
  // An anonymous method
  WriteLn(Apply(function(N: Int): Int
    begin
      Result := N * N;
    end, 7));

  // and the same function as a -> lambda
  WriteLn(Apply(N -> N * N, 7));

  // An anonymous method that captures Offset
  Offset := 10;
  AddOffset := function(N: Int): Int
    begin
      Result := N + Offset;
    end;
  WriteLn(Apply(AddOffset, 1));

  // and the same function as a -> lambda, which captures it too
  WriteLn(Apply(N -> N + Offset, 1));
end.
