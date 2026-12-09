// doc-example: rejected "out of bounds"
program ConstIndex;

var
  Slots: array[0..4] of Int;
begin
  Slots[5] := 1;
end.
