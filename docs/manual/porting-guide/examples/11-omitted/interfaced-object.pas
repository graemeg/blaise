// doc-example: rejected "every Blaise class is reference-counted"
program InterfacedObject;

type
  IGreeter = interface
    procedure Greet();
  end;

  TGreeter = class(TInterfacedObject, IGreeter)
    procedure Greet();
  end;

procedure TGreeter.Greet();
begin
end;

begin
end.
