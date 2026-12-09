// doc-example: rejected "'TList<>' takes its type arguments from the variable or Result it is assigned to"
program DiamondArgument;

uses
  Generics.Collections;

procedure Show(Names: TList<string>);
begin
  WriteLn(Names.Count);
end;

begin
  Show(TList<>.Create());
end.
