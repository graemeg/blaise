// doc-example: rejected "'cdecl' is the only calling-convention directive"
program StdCall;

function MessageBeep(UType: UInt32): Int32; stdcall; external 'user32';

begin
end.
