// doc-example: rejected "'TPoint' is declared in unit 'BaseTypes', which is not in the uses clause"
program UsesVisibility;

uses
  Geometry;

var
  P: TPoint;
begin
  P := Origin();
end.
