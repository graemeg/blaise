program Enums;

// tag::decl[]
type
  TSuit = (Clubs, Diamonds, Hearts, Spades);
  THttpStatus = (hsOk = 200, hsNotFound = 404, hsServerError = 500);
// end::decl[]

// tag::names[]
const
  SuitNames: array[TSuit] of string = ('clubs', 'diamonds', 'hearts', 'spades');
// end::names[]

var
  S: TSuit;
begin
  // tag::body[]
  S := Hearts;
  WriteLn(SuitNames[S], ' ', Ord(S));
  WriteLn(SuitNames[Succ(S)], ' ', SuitNames[Pred(S)]);
  WriteLn(Ord(Low(TSuit)), ' .. ', Ord(High(TSuit)));
  for S := Low(TSuit) to High(TSuit) do
    Write(SuitNames[S], ' ');
  WriteLn();
  WriteLn(Ord(hsNotFound), ' ', Ord(High(THttpStatus)));
  WriteLn(SuitNames[TSuit(3)]);
  // end::body[]
end.
