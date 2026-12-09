program Conditional;

begin
  // tag::ifdef[]
  {$IFDEF BLAISE}
  WriteLn('compiled by Blaise');
  {$ELSE}
  WriteLn('compiled by another compiler');
  {$ENDIF}
  // end::ifdef[]
end.
