program Conditional;

// tag::body[]
{$DEFINE VERBOSE}

begin
{$IFDEF BLAISE}
  WriteLn('Compiled by Blaise');
{$ENDIF}
{$IFDEF VERBOSE}
  WriteLn('Verbose output is on');
{$ELSE}
  WriteLn('Verbose output is off');
{$ENDIF}
{$IFNDEF DEBUG}
  WriteLn('Not a debug build');
{$ENDIF}
end.
// end::body[]
