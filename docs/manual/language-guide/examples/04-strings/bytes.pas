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
  // end::subscript[]
  // tag::loop[]
  for I := Low(S) to High(S) do
    Write(S[I] - 32 * Ord((S[I] >= Ord('a')) and (S[I] <= Ord('z'))), ' ');
  WriteLn();
  // end::loop[]
end.
