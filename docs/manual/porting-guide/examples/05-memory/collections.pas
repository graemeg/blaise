program Collections;

uses
  Generics.Collections;

type
  TItem = class
  public
    Name: string;
    destructor Destroy(); override;
  end;

destructor TItem.Destroy();
begin
  WriteLn('destroy ', Name);
  inherited Destroy();
end;

// tag::list[]
procedure Fill(List: TList<TItem>);
var
  Item: TItem;
begin
  Item := TItem.Create();
  Item.Name := 'first';
  List.Add(Item);               // the list holds a reference
end;                            // so Item outlives this routine
// end::list[]

var
  List: TList<TItem>;
begin
  List := TList<TItem>.Create();
  Fill(List);
  WriteLn(List[0].Name);
  List.Clear();                 // releases the item: destroyed here
  WriteLn('cleared');
end.
