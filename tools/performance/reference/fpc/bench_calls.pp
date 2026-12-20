{
  Reference point for bench_calls.pas, built with Free Pascal: 50 million
  calls of two tiny leaf functions, the shape inlining targets.  Blaise's Int
  is 64-bit, so every integer here is an Int64.  No routine is marked
  inline: whether the compiler inlines on its own is part of what is
  measured.  Output: 99950000000.

    fpc -O2 tools/performance/reference/fpc/bench_calls.pp
}
program BenchCalls;

{$mode objfpc}

function Clamp(V, Lo, Hi: Int64): Int64;
begin
  if V < Lo then Exit(Lo);
  if V > Hi then Exit(Hi);
  Result := V;
end;

function Mix(A, B: Int64): Int64;
begin
  Result := Clamp(A + B, 0, 4000) + Clamp(A - B, -50, 50);
end;

function Run(N: Int64): Int64;
var
  I: Int64;
begin
  Result := 0;
  for I := 0 to N - 1 do
    Result := Result + Mix(I mod 2000, (N - I) mod 2000);
end;

begin
  WriteLn(Run(50000000));
end.
