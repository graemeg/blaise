// doc-example: rejected "A unit body cannot use a bare 'begin' block; use an 'initialization' section instead"
unit Unit_Begin;

interface

var
  Ready: Boolean;

implementation

begin
  Ready := True;
end.
