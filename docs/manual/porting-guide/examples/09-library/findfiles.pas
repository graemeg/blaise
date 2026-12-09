program FindFilesExample;

uses
  SysUtils, Generics.Collections, IO.Files;

// tag::findfiles[]
procedure ListSources(const Root: string);
var
  Found: TList<string>;
  Path: string;
begin
  Found := FindFiles(Root, '*.pas');   // every match under Root, at once
  for Path in Found do
    WriteLn(Path);
end;
// end::findfiles[]

begin
  ListSources(GetCurrentDir());
end.
