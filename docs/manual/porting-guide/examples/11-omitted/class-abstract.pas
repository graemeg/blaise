// doc-example: rejected "'class abstract' is not supported in Blaise: Delphi and FPC do not enforce it"
program ClassAbstract;

type
  TShape = class abstract
    function Area(): Float64; virtual; abstract;
  end;

begin
end.
