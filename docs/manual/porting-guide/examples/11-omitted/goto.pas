// doc-example: rejected "'label' declarations are not supported in Blaise, because there is no goto"
program GotoLabel;

label
  Done;
begin
  goto Done;
Done:
end.
