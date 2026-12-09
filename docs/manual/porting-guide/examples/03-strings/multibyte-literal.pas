// doc-example: rejected "is 2 bytes and cannot coerce to Byte"
program MultibyteLiteral;

var
  S: string;
begin
  S := 'été';
  if S[0] = 'é' then
    WriteLn('starts with é');
end.
