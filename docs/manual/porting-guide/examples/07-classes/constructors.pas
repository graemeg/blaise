program Constructors;

type
  // tag::declared[]
  TConnection = class
  private
    FHost: string;
  public
    constructor Open(const AHost: string);      // any name: it is declared constructor
    static function Localhost(): TConnection;    // a plain static function
    procedure AfterConstruction(); override;
  end;
  // end::declared[]

constructor TConnection.Open(const AHost: string);
begin
  inherited Create();
  FHost := AHost;
  WriteLn('constructor: ', FHost);
end;

static function TConnection.Localhost(): TConnection;
begin
  Result := TConnection.Open('127.0.0.1');
end;

procedure TConnection.AfterConstruction();
begin
  inherited AfterConstruction();
  WriteLn('every constructor has run: ', FHost);
end;

var
  C: TConnection;
begin
  C := TConnection.Open('example.org');
  C := TConnection.Localhost();
end.
