program DivByZero;

uses
  SysUtils, Math;

function Ratio(A, B: Int): Int;
begin
  Result := A div B;
end;

begin
  // tag::body[]
  try
    WriteLn(Ratio(10, 0));
  except
    on E: EDivByZero do
      WriteLn('caught: ', E.Message);
  end;
  WriteLn(IsInfinite(1.0 / 0.0));   // float division by zero gives an infinity
  // end::body[]
end.
