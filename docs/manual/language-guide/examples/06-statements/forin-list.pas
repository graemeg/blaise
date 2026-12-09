// doc-example: rejected "for-in over a bracketed list is not supported at present"
program ForInList;

type
  TColour = (Red, Green, Blue);

var
  C: TColour;
begin
  for C in [Red, Blue] do
    WriteLn(Ord(C));
end.
