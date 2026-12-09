// doc-example: rejected "Cannot instantiate abstract class 'TShape'"
program AbstractMethod;

type
  TShape = class
    function Area(): Float64; virtual; abstract;
  end;

var
  S: TShape;
begin
  S := TShape.Create();
end.
