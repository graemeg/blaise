// doc-example: rejected "Constant 12 is out of range for 'TDigit' (valid range is 0..9)"
program SubrangeConstant;

type
  TDigit = 0..9;

var
  D: TDigit;
begin
  D := 12;
end.
