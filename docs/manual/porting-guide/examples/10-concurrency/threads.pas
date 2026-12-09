program Threads;

uses
  SysUtils, Classes;

type
  // tag::thread[]
  TSummer = class(TThread)
  private
    FLimit: Int;
  public
    Total: Int;
    constructor Create(ALimit: Int);
  protected
    procedure Execute(); override;
  end;

constructor TSummer.Create(ALimit: Int);
begin
  inherited Create(False);      // starts once every constructor has run
  FLimit := ALimit;
end;

procedure TSummer.Execute();
var
  I: Int;
begin
  for I := 1 to FLimit do
    Total := Total + I;
end;
  // end::thread[]

var
  S: TSummer;
begin
  S := TSummer.Create(100);
  S.WaitFor();
  WriteLn(S.Total);
end.
