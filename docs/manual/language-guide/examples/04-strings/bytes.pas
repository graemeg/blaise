program Bytes;

var
  S: string;
  I: Int;
begin
  // tag::subscript[]
  S := 'Blaise';
  WriteLn(S[0], ' ', Low(S), ' ', High(S));
  if S[0] = Ord('B') then
    WriteLn('starts with B');
  if S[1] = 'l' then                  // a one-byte literal compares as its byte
    WriteLn('then l');
  case S[2] of                        // and is a case label
    'a', 'e', 'i', 'o', 'u': WriteLn('vowel');
  else
    WriteLn('consonant');
  end;
  if S[3] in ['a'..'z'] then          // and a set element
    WriteLn('lower case');
  // end::subscript[]
  // tag::loop[]
  for I := Low(S) to High(S) do
    Write(S[I] - 32 * Ord((S[I] >= Ord('a')) and (S[I] <= Ord('z'))), ' ');
  WriteLn();
  // end::loop[]
end.
