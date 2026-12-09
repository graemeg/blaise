unit Shapes;

interface

type
  TCircle = record
    Radius: Float64;
    function Area(): Float64;
  end;

function Circle(ARadius: Float64): TCircle;

var
  CirclesMade: Int;

implementation

uses
  Math;

// Visible only inside this unit: not part of its interface.
function Square(X: Float64): Float64;
begin
  Result := X * X;
end;

function TCircle.Area(): Float64;
begin
  Result := Pi * Square(Radius);
end;

function Circle(ARadius: Float64): TCircle;
begin
  Result.Radius := ARadius;
  CirclesMade := CirclesMade + 1;
end;

initialization
  WriteLn('Shapes: initialization');

finalization
  WriteLn('Shapes: finalization, ', CirclesMade, ' circles made');

end.
