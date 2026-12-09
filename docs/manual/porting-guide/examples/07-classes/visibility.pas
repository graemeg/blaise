// doc-example: rejected "'FBalance' is not accessible from here"
program Visibility;

uses
  Account;

var
  A: TAccount;
begin
  A := TAccount.Create();
  A.FBalance := 100;
end.
