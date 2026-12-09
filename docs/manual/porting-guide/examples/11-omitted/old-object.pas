// doc-example: rejected "Old-style 'object' types are not supported in Blaise: use a record with methods"
program OldObject;

type
  TPoint = object
    X, Y: Int;
    procedure Move(DX, DY: Int);
  end;

procedure TPoint.Move(DX, DY: Int);
begin
  X := X + DX;
  Y := Y + DY;
end;

begin
end.
