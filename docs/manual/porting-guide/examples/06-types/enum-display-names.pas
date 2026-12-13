program EnumDisplayNames;

type
  TStatus = enum
    sOk = ('OK'),
    sNotFound = ('Not Found'),
    sTeapot
  end;

var
  S: TStatus;
begin
  // tag::names[]
  WriteLn(TStatus.NameOf(sNotFound));
  WriteLn(TStatus.NameOf(sOk));
  WriteLn(TStatus.NameOf(sTeapot));
  if TStatus.TryFromName('not found', S) then
    WriteLn(Ord(S));
  // end::names[]
end.
