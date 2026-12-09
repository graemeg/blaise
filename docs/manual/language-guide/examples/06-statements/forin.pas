program ForIn;

uses
  Generics.Collections;

type
  TColour = (Red, Green, Blue);
  TColours = set of TColour;

var
  Primes: array of Int;
  P: Int;
  Names: TList<string>;
  Name: string;
  C: TColour;
  Wanted: TColours;
  Count: Int;
begin
  // tag::body[]
  Primes := [2, 3, 5, 7];
  for P in Primes do
    Write(P, ' ');
  WriteLn();
  Names := TList<>.Create();
  Names.Add('Ann');
  Names.Add('Bob');
  for Name in Names do
    Write(Name, ' ');
  WriteLn();
  Count := 0;
  Wanted := [Red, Blue];
  for C in Wanted do
    Count := Count + 1;
  WriteLn(Count, ' colours');
  // end::body[]
end.
