program Statics;

type
  // tag::static[]
  TIdGenerator = class
  private static var
    FNext: Int;
  public
    static function NextId(): Int;
  end;
  // end::static[]

static function TIdGenerator.NextId(): Int;
begin
  FNext := FNext + 1;
  Result := FNext;
end;

begin
  WriteLn(TIdGenerator.NextId());
  WriteLn(TIdGenerator.NextId());
end.
