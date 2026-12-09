program Booleans;

uses
  SysUtils;

begin
  // tag::booleans[]
  WriteLn(1 < 2);                      // True, as Delphi prints it
  WriteLn(Format('%d items, %s', [3, 'done']));
  // end::booleans[]
end.
