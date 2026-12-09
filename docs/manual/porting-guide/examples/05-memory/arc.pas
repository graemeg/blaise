program Arc;

type
  TResource = class
  private
    FName: string;
  public
    constructor Create(const AName: string);
    destructor Destroy(); override;
  end;

constructor TResource.Create(const AName: string);
begin
  inherited Create();
  FName := AName;
  WriteLn('open ', FName);
end;

destructor TResource.Destroy();
begin
  WriteLn('close ', FName);
  inherited Destroy();
end;

// tag::scope[]
procedure UseResource();
var
  R: TResource;
begin
  R := TResource.Create('log');
  WriteLn('using ', R.FName);
end;                            // the last reference goes: R is destroyed
// end::scope[]

var
  A, B: TResource;
begin
  UseResource();

  // tag::shared[]
  A := TResource.Create('shared');
  B := A;                       // two references to one object
  A := nil;                     // still referenced by B: not destroyed
  WriteLn('A cleared');
  B := nil;                     // the last reference: destroyed here
  WriteLn('B cleared');
  // end::shared[]

  // tag::free[]
  A := TResource.Create('early');
  A.Free();                     // releases now, and sets A to nil
  WriteLn(A = nil);
  // end::free[]
end.
