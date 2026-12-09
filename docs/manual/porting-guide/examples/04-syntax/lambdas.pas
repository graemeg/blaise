program Lambdas;

uses
  SysUtils;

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
  // tag::lambdas[]
  Offset := 10;
  AddOffset := function(N: Int): Int
    begin
      Result := N + Offset;     // Offset is captured
    end;
  WriteLn(Apply(AddOffset, 1));
  WriteLn(Apply(N -> N * N, 7)); // the same, written as a -> lambda
  // end::lambdas[]
end.
