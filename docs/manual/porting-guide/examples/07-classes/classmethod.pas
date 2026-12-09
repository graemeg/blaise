// doc-example: rejected "'class function' is not supported in Blaise"
program ClassMethod;

type
  TIdGenerator = class
  public
    class function NextId(): Int;
  end;

class function TIdGenerator.NextId(): Int;
begin
  Result := 1;
end;

begin
end.
