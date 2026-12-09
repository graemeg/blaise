program Conversions;

uses
  SysUtils;

var
  N: Int32;
begin
  // tag::body[]
  WriteLn(IntToStr(42) + '!', ' ', IntToHex(255, 4));
  WriteLn(StrToInt('-17') + 1, ' ', StrToInt('$1F'));
  WriteLn(StrToIntDef('12x', -1));
  if not TryStrToInt(' 5', N) then
    WriteLn('" 5" is not a number: whitespace is not skipped');
  WriteLn(Format('%s has %d items costing %.2f', ['cart', 3, 9.5]));
  // end::body[]
end.
