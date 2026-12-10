program RangeCheck;

uses
  SysUtils;

var
  Items: array of Int;
  Slots: array[1..3] of Int;
  I: Int;

begin
  // tag::body[]
  Items := [1, 2, 3];
  I := 3;
  try
    Items[I] := 4;
  except
    on E: ERangeError do
      WriteLn('Items[', I, ']: ', E.Message);
  end;
  I := 0;
  try
    Slots[I] := 4;
  except
    on E: ERangeError do
      WriteLn('Slots[', I, ']: ', E.Message);
  end;
  // end::body[]
end.
