program UsesValue;

uses
  Geometry;

begin
  // The type of Origin() is not named, so BaseTypes need not be used.
  WriteLn(Origin().X, ',', Origin().Y);
end.
