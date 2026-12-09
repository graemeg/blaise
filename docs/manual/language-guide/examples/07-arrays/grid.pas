program Grid;

var
  Board: array[0..2, 0..2] of string;
  Rows: array of array of Int;
  R, Col: Int;

begin
  // tag::static[]
  for R := 0 to 2 do
    for Col := 0 to 2 do
      Board[R, Col] := '.';
  Board[1, 1] := 'X';
  Board[0][2] := 'O';     // the same as Board[0, 2]
  for R := 0 to 2 do
  begin
    for Col := 0 to 2 do
      Write(Board[R, Col]);
    WriteLn();
  end;
  // end::static[]

  // tag::dynamic[]
  SetLength(Rows, 4);
  for R := 0 to High(Rows) do
  begin
    SetLength(Rows[R], R + 1);
    Rows[R][0] := 1;
    Rows[R][R] := 1;
    for Col := 1 to R - 1 do
      Rows[R][Col] := Rows[R - 1][Col - 1] + Rows[R - 1][Col];
  end;
  for R := 0 to High(Rows) do
  begin
    for Col := 0 to High(Rows[R]) do
    begin
      if Col > 0 then
        Write(' ');
      Write(Rows[R, Col]);
    end;
    WriteLn();
  end;
  // end::dynamic[]
end.
