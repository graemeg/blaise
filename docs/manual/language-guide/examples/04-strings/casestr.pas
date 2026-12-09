program CaseString;

// tag::body[]
function Describe(const ACommand: string): string;
begin
  case ACommand of
    'start', 'run': Result := 'starting';
    'stop':         Result := 'stopping';
  else
    Result := 'unknown command ''' + ACommand + '''';
  end;
end;
// end::body[]

begin
  WriteLn(Describe('run'));
  WriteLn(Describe('stop'));
  WriteLn(Describe('jump'));
end.
