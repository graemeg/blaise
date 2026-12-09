program StrToIntExample;

uses
  SysUtils;

begin
  // tag::strtoint[]
  WriteLn(StrToInt('42'));
  WriteLn(StrToInt(Trim(' 42 ')));     // trim padded input first
  try
    WriteLn(StrToInt(' 42'));          // a space makes the string invalid
  except
    on E: EConvertError do
      WriteLn('EConvertError');
  end;
  // end::strtoint[]
end.
