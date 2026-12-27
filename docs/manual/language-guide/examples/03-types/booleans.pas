program Booleans;

// tag::body[]
var
  Ready, Done: Boolean;
begin
  Ready := True;
  WriteLn(Ready, ' ', not Ready);
  WriteLn(Ready and Done, ' ', Ready or Done, ' ', Ready xor Done);
  WriteLn(Ord(True), ' ', Ord(False));
  WriteLn(Low(Boolean), ' ', High(Boolean));
end.
// end::body[]
