program IndexCheck;

uses
  SysUtils;

{$R-}

var
  Buffer: array[0..3] of Byte;
  I: Int;

begin
  // tag::body[]
  I := 4;
  try
    Buffer[I] := 1;
  except
    on E: ERangeError do
      WriteLn('Buffer[', I, ']: ', E.Message);
  end;
  // end::body[]
end.
