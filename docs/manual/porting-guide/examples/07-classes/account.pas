unit Account;

interface

type
  TAccount = class
  private
    FBalance: Int;
  public
    function Balance(): Int;
  end;

implementation

function TAccount.Balance(): Int;
begin
  Result := FBalance;
end;

end.
