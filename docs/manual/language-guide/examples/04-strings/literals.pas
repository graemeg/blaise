program StringLiterals;

// tag::body[]
var
  S: string;
begin
  S := 'It''s here';                  // a quote is doubled
  WriteLn(S);
  S := 'Tab' + #9 + 'separated';      // #N: the code point N, as UTF-8
  WriteLn(S);
  S := #72#105'!' + #$20AC;           // adjacent literals join
  WriteLn(S, ' ', Length(S));
end.
// end::body[]
