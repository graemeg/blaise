program Indexing;

uses
  SysUtils;

var
  S: string;
  B: Byte;
  CP: Int32;
  I: Int;
begin
  // tag::subscript[]
  S := 'Blaise';
  WriteLn(S[0]);                  // the first byte: 66, the code of 'B'
  WriteLn(Low(S), ' ', High(S));  // 0 and Length(S) - 1
  WriteLn(Pos('ai', S));          // positions count from 0
  WriteLn(Pos('xyz', S));         // -1: not found
  WriteLn(Copy(S, 0, 3));         // Copy counts from 0 too
  // end::subscript[]

  // tag::compare[]
  if S[0] = 'B' then              // a one-byte literal compares as its code
    WriteLn('starts with B');
  // end::compare[]

  // tag::iterate[]
  S := 'café';
  WriteLn(Length(S));             // 5: Length counts bytes, and é is two
  for B in S do                   // a Byte loop variable: one byte at a time
    Write(B, ' ');
  WriteLn();
  for CP in S do                  // an Int32 loop variable: one code point
    Write(CP, ' ');
  WriteLn();
  // end::iterate[]

  // tag::literals[]
  S := #72#105'!' + #$20AC;       // #N is a code point, stored as UTF-8
  WriteLn(S, ' ', Length(S));     // Hi!€ 6
  // end::literals[]

  // tag::loop[]
  S := 'abc';
  for I := Low(S) to High(S) do
    Write(S[I], ' ');
  WriteLn();
  // end::loop[]
end.
