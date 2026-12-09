// doc-example: rejected "'specialize' is not needed in Blaise"
program Specialize;

uses
  Generics.Collections;

type
  TIntList = specialize TList<Int>;
begin
end.
