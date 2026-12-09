program Inference;

uses
  Generics.Collections;

// tag::body[]
function Larger<T>(A, B: T): T;
begin
  if A > B then
    Result := A
  else
    Result := B;
end;

var
  Names: TList<string>;
  Ages: TDictionary<string, Int>;
begin
  // The type arguments written out, as in Delphi ...
  Names := TList<string>.Create();
  // ... or left for the compiler to take from the variable's type.
  Ages := TDictionary<>.Create();
  Names.Add('Ada');
  Ages['Ada'] := 36;
  // A generic routine's type argument comes from its arguments.
  WriteLn(Larger<Int>(3, 7));
  WriteLn(Larger(3, 7));
  WriteLn(Names[0], ' ', Ages['Ada']);
end.
// end::body[]
