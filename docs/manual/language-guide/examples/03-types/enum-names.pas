program EnumNames;

uses
  SysUtils;

// tag::decl[]
type
  TStatus = enum
    sOk = ('OK'),
    sNotFound = ('Not Found'),
    sTeapot
  end;
// end::decl[]

var
  S: TStatus;
begin
  // tag::body[]
  for S := Low(TStatus) to High(TStatus) do
    WriteLn(Ord(S), ': ', TStatus.NameOf(S));

  if TStatus.TryFromName('not found', S) then
    WriteLn('found ', TStatus.NameOf(S));
  if not TStatus.TryFromName('Gone', S) then
    WriteLn('no member is called Gone');

  S := TStatus.FromName('sTeapot');
  try
    S := TStatus.FromName('Gone');
  except
    on E: EConvertError do
      WriteLn(E.Message);
  end;
  // end::body[]
end.
