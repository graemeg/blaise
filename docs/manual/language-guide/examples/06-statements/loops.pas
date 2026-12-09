program Loops;

var
  I, N: Int;
begin
  // tag::counted[]
  for I := 1 to 5 do
    Write(I, ' ');
  WriteLn();
  for I := 5 downto 1 do
    Write(I, ' ');
  WriteLn();
  // end::counted[]
  // tag::while[]
  N := 27;
  I := 0;
  while N <> 1 do
  begin
    if N mod 2 = 0 then
      N := N div 2
    else
      N := 3 * N + 1;
    I := I + 1;
  end;
  WriteLn('27 reaches 1 in ', I, ' steps');
  // end::while[]
  // tag::repeat[]
  N := 1;
  repeat
    N := N * 2;
  until N > 100;
  WriteLn(N);
  // end::repeat[]
  // tag::break[]
  for I := 1 to 10 do
  begin
    if I mod 2 = 0 then
      Continue;
    if I > 7 then
      Break;
    Write(I, ' ');
  end;
  WriteLn('(stopped at ', I, ')');
  // end::break[]
end.
