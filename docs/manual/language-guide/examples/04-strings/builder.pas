program Builder;

uses
  SysUtils, StrUtils;

var
  SB: TStringBuilder;
  I: Int;
begin
  // tag::body[]
  SB := TStringBuilder.Create();
  for I := 1 to 5 do
  begin
    if I > 1 then
      SB.Append(', ');
    SB.Append(IntToStr(I * I));
  end;
  WriteLn(SB.ToString());
  WriteLn(JoinStr(' | ', ['a', 'b', 'c']), ' ', ReplaceAll('a-b-c', '-', '+'));
  // end::body[]
end.
