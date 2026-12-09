// doc-example: rejected "An interface GUID is not supported in Blaise: an interface is identified by its type"
program InterfaceGuid;

type
  IGreeter = interface
    ['{6C0A8F0E-1B2C-4D3E-8F90-A1B2C3D4E5F6}']
    function Greeting(): string;
  end;

begin
end.
