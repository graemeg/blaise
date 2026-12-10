program StringMaps;

uses
  SysUtils, StrUtils, Generics.Collections;

// tag::stringmaps[]
var
  Parts: TList<string>;
  Settings: TDictionary<string, string>;
  Part, Line: string;
  Eq: Int;
begin
  // L.Delimiter := ','; L.DelimitedText := 'red,green,blue'
  Parts := SplitChar('red,green,blue', Ord(','));
  for Part in Parts do
    WriteLn(Part);
  WriteLn(JoinList(Parts, ' | '));

  // L.Values['port'], from lines of the form name=value
  Settings := TDictionary<string, string>.Create();
  for Line in SplitLines('host=example.org' + LineEnding + 'port=8080') do
  begin
    Eq := Pos('=', Line);
    if Eq >= 0 then
      Settings[Copy(Line, 0, Eq)] := Copy(Line, Eq + 1, Length(Line) - Eq - 1);
  end;
  WriteLn(Settings['port']);
  WriteLn(Settings.ContainsKey('user'));   // L.IndexOfName('user') >= 0
end.
// end::stringmaps[]
