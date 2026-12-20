program Outlive;

type
  TNode = class
  public
    destructor Destroy(); override;
  end;

var
  Keep: TNode;
  N: TNode;

// tag::body[]
destructor TNode.Destroy();
begin
  Keep := Self;                 // a reference that outlives the destruction
  inherited Destroy();
end;
// end::body[]

begin
  N := TNode.Create();
  WriteLn('before');
  N := nil;
  WriteLn('not reached');
end.
