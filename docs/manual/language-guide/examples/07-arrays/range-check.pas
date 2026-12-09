program RangeCheck;

uses
  SysUtils;

var
  Items: array of Int;
  I: Int;

begin
  // tag::body[]
  Items := [1, 2, 3];
  I := 3;
  try
    Items[I] := 4;
  except
    on E: ERangeError do
      WriteLn('index ', I, ': ', E.Message);
  end;
  // end::body[]
end.
