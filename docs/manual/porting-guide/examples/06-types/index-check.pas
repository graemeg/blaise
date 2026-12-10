program IndexCheck;

uses
  SysUtils;

{$R-}

var
  Buffer: array[0..3] of Byte;
  Name: string;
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
  Name := 'Ada';
  I := Length(Name);
  try
    WriteLn(Name[I]);
  except
    on E: ERangeError do
      WriteLn('Name[', I, ']: ', E.Message);
  end;
  // end::body[]
end.
