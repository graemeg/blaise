program Enums;

// tag::decl[]
type
  TSuit = (Clubs, Diamonds, Hearts, Spades);
  THttpStatus = (hsOk = 200, hsNotFound = 404, hsServerError = 500);
// end::decl[]

// tag::colours[]
const
  SuitColours: array[TSuit] of string = ('black', 'red', 'red', 'black');
// end::colours[]

var
  S: TSuit;
begin
  // tag::body[]
  S := Hearts;
  WriteLn(TSuit.NameOf(S), ' ', Ord(S), ' ', SuitColours[S]);
  WriteLn(TSuit.NameOf(Succ(S)), ' ', TSuit.NameOf(Pred(S)));
  WriteLn(Ord(Low(TSuit)), ' .. ', Ord(High(TSuit)));
  for S := Low(TSuit) to High(TSuit) do
    Write(SuitColours[S], ' ');
  WriteLn();
  WriteLn(Ord(hsNotFound), ' ', Ord(High(THttpStatus)));
  WriteLn(TSuit.NameOf(TSuit(3)));
  // end::body[]
end.
