program Utf8;

uses
  StrUtils;

// tag::body[]
var
  S: string;
  B: Byte;
  CP: Int32;
begin
  S := 'café €';
  WriteLn(Length(S), ' bytes, ', CodePointLength(S), ' code points');
  for B in S do                       // a Byte loop variable: every byte
    Write(B, ' ');
  WriteLn();
  for CP in S do                      // an Int32 loop variable: every code point
    Write(CP, ' ');
  WriteLn();
  WriteLn(CodePointToString(233), CodePointToString($20AC));
end.
// end::body[]
