program FirstLook;

uses
  SysUtils, StrUtils, Generics.Collections;

// tag::body[]
// Count the words of a sentence, in the order they first appear.
function WordCounts(const AText: string): TOrderedDictionary<string, Int>;
var
  W: string;
  N: Int;
begin
  Result := TOrderedDictionary<>.Create();
  for W in SplitChar(LowerCase(AText), Ord(' ')) do
  begin
    N := 0;
    Result.TryGetValue(W, N);
    Result[W] := N + 1;
  end;
end;

var
  Counts: TOrderedDictionary<string, Int>;
  I: Int;
begin
  Counts := WordCounts('The cat saw the dog and the dog saw the cat');
  for I := 0 to Counts.Count - 1 do
    WriteLn(Counts.Keys[I], ': ', Counts.Values[I]);
end.
// end::body[]
