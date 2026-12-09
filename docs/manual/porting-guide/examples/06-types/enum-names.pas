program EnumNames;

uses
  SysUtils;

type
  TColour = (clRed, clGreen, clBlue);

var
  C: TColour;
begin
  // tag::names[]
  // FPC:    GetEnumName(TypeInfo(TColour), Ord(clGreen))
  // Delphi: TRttiEnumerationType.GetName<TColour>(clGreen)
  WriteLn(TColour.NameOf(clGreen));
  // GetEnumValue(TypeInfo(TColour), 'clblue')
  C := TColour.FromName('clblue');
  WriteLn(Ord(C));
  if not TColour.TryFromName('purple', C) then
    WriteLn('no such colour');
  // end::names[]
end.
