program FromConstant;

const
  Names: array of string = ('Ann', 'Bob');

var
  Fixed: array[0..1] of string;
  List: array of string;

begin
  // tag::body[]
  Fixed := Names;     // Names is an array[0..1] of string
  List := Names;      // a new array, holding a copy
  List[0] := 'Cas';
  WriteLn(Fixed[0], ' ', List[0], ' ', Names[0]);
  // end::body[]
end.
