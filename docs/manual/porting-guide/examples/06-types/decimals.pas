program Decimals;

uses
  Numerics.Decimal, Numerics.Money;

var
  Price: TMoney;
  Total: TMoney;
  F: Float64;
begin
  // tag::float[]
  F := 0.1 + 0.2;
  WriteLn(F = 0.3);             // False: binary floating point
  // end::float[]

  // tag::decimal[]
  WriteLn(DecFromStr('0.1') + DecFromStr('0.2') = DecFromStr('0.3'));  // True
  // end::decimal[]

  // tag::money[]
  Price := MoneyFromStr('19.99', 'EUR');
  Total := Price * 3;           // exact, and rounded to the currency's cents
  WriteLn(Total.ToString());
  // end::money[]
end.
