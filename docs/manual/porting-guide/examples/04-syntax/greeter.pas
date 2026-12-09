unit Greeter;

interface

function Greeting(): string;

implementation

var
  Name: string;

function Greeting(): string;
begin
  Result := 'Hello, ' + Name;
end;

// tag::init[]
initialization
  Name := 'Blaise';
// end::init[]
end.
