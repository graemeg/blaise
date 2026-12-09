unit Geometry;

interface

uses
  BaseTypes;

function Origin(): TPoint;

implementation

function Origin(): TPoint;
begin
  Result.X := 0;
  Result.Y := 0;
end;

end.
