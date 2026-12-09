// doc-example: rejected "Bare reference to 'Answer' requires () for a call"
program BareCall;

function Answer(): Int;
begin
  Result := 42;
end;

begin
  WriteLn(Answer);
end.
