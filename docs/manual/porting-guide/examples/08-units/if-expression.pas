// doc-example: rejected "'{$IF}' is not supported in Blaise"
program IfExpression;

begin
  {$IF FPC_FULLVERSION >= 30200}
  WriteLn('new FPC');
  {$ENDIF}
end.
