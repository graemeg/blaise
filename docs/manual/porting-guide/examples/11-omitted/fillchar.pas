// doc-example: rejected "'FillChar' is not available in Blaise"
program FillCharCall;

var
  Buffer: array[0..15] of Byte;
begin
  FillChar(Buffer, SizeOf(Buffer), 0);
end.
