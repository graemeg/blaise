program StringBasics;

uses
  SysUtils;

var
  S, T: string;
begin
  // tag::body[]
  S := 'Hello';
  T := S + ', world';                 // concatenation
  WriteLn(T, ' (', Length(T), ' bytes)');
  WriteLn(Copy(T, 7, 5));             // 5 bytes from index 7
  WriteLn(Pos('world', T), ' ', Pos('moon', T));
  Delete(T, 5, 7);                    // remove ', world'
  T := Copy(T, 0, 5) + ' there' + Copy(T, 5, Length(T));
  WriteLn(T);
  WriteLn(UpperCase(T), ' ', LowerCase(T));
  WriteLn('[', Trim('  padded  '), ']');
  WriteLn('apple' < 'banana', ' ', 'Zebra' < 'apple', ' ', SameText('ABC', 'abc'));
  // end::body[]
end.
