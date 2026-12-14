program Qualified;

uses
  StrUtils;

// tag::body[]
// The program's own PadRight, which hides the one in StrUtils.
function PadRight(const S: string; AWidth: Int): string;
begin
  Result := S;
  while Length(Result) < AWidth do
    Result := Result + '.';
end;

begin
  WriteLn('[', PadRight('ab', 5), ']');            // the nearest: this program's
  WriteLn('[', StrUtils.PadRight('ab', 5), ']');   // StrUtils' own
  WriteLn('[', Qualified.PadRight('ab', 5), ']');  // this program's, by name
end.
// end::body[]
