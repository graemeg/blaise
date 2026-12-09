program CaseStr;

procedure Handle(const Command: string);
begin
  // tag::casestr[]
  case Command of
    'open':  WriteLn('opening');
    'close': WriteLn('closing');
  else
    WriteLn('unknown command: ', Command);
  end;
  // end::casestr[]
end;

begin
  Handle('open');
  Handle('save');
end.
