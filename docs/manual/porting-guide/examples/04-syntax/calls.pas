program Calls;

uses
  SysUtils;

type
  TCounter = class
  private
    FCount: Int;
  public
    procedure Bump();
    function Count(): Int;
  end;

procedure TCounter.Bump();
begin
  FCount := FCount + 1;
end;

function TCounter.Count(): Int;
begin
  Result := FCount;
end;

function Answer(): Int;
begin
  Result := 42;
end;

var
  C: TCounter;
begin
  // tag::parens[]
  C := TCounter.Create();       // Create() as well
  C.Bump();                     // a statement call keeps its ()
  WriteLn(C.Count(), ' ', Answer());
  // end::parens[]
end.
