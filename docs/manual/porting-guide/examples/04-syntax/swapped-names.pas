// doc-example: rejected "parameter 1 is declared as 'AFrom', implemented as 'ATo'"
program SwappedNames;

type
  TLog = class
  public
    procedure Move(AFrom, ATo: Int);
  end;

procedure TLog.Move(ATo, AFrom: Int);
begin
  WriteLn(AFrom, ' ', ATo);
end;

var
  Log: TLog;
begin
  Log := TLog.Create();
  Log.Move(1, 2);
end.
