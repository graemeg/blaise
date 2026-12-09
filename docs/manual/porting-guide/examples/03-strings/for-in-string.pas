// doc-example: rejected "loop variable 'Letter' must be Byte or Int32"
program ForInString;

var
  S, Letter: string;
begin
  S := 'abc';
  for Letter in S do
    WriteLn(Letter);
end.
