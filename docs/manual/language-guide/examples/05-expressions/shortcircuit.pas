program ShortCircuit;

function Check(const AName: string; AValue: Boolean): Boolean;
begin
  WriteLn('  checked ', AName);
  Result := AValue;
end;

// tag::body[]
begin
  WriteLn('and:');
  if Check('A', False) and Check('B', True) then
    WriteLn('  both');
  WriteLn('or:');
  if Check('A', True) or Check('B', True) then
    WriteLn('  either');
end.
// end::body[]
