program IfCase;

// tag::if[]
function Sign(X: Int): string;
begin
  if X > 0 then
    Result := 'positive'
  else if X < 0 then
    Result := 'negative'
  else
    Result := 'zero';
end;
// end::if[]

// tag::case[]
function Grade(AScore: Int): string;
begin
  case AScore of
    90..100: Result := 'A';
    75..89:  Result := 'B';
    50..74:  Result := 'C';
    0, 1:    Result := 'nearly nothing';
  else
    Result := 'below C';
  end;
end;
// end::case[]

begin
  WriteLn(Sign(5), ' ', Sign(-2), ' ', Sign(0));
  WriteLn(Grade(95), ' ', Grade(80), ' ', Grade(60), ' ', Grade(1), ' ', Grade(30));
end.
