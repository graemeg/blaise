program Weak;

type
  TChild = class;

  // tag::cycle[]
  TParent = class
  public
    Child: TChild;              // strong: the parent owns the child
    destructor Destroy(); override;
  end;

  TChild = class
  public
    [Weak] Parent: TParent;     // weak: does not keep the parent alive
    destructor Destroy(); override;
  end;
  // end::cycle[]

destructor TParent.Destroy();
begin
  WriteLn('parent destroyed');
  inherited Destroy();
end;

destructor TChild.Destroy();
begin
  WriteLn('child destroyed');
  inherited Destroy();
end;

var
  P: TParent;
  C: TChild;
begin
  P := TParent.Create();
  P.Child := TChild.Create();
  P.Child.Parent := P;
  C := P.Child;
  // tag::release[]
  P := nil;                     // the parent goes; the weak slot is cleared
  WriteLn(C.Parent = nil);
  // end::release[]
end.
