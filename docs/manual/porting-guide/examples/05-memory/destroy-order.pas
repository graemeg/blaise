program DestroyOrder;

// tag::body[]
type
  TNode = class
  public
    destructor Destroy(); override;
  end;

var
  Current: TNode;

destructor TNode.Destroy();
begin
  WriteLn('destroying, Current is nil: ', Current = nil);
  inherited Destroy();
end;
// end::body[]

begin
  // tag::use[]
  Current := TNode.Create();
  Current := nil;
  // end::use[]
end.
