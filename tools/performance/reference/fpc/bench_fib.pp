{
  Reference point for bench_fib.pas, built with Free Pascal: naive recursive
  Fib(34), twenty times.  Blaise's Int is 64-bit, so every integer here is
  an Int64.  Output: 114057740.

    fpc -O2 tools/performance/reference/fpc/bench_fib.pp
}
program BenchFib;

{$mode objfpc}

function Fib(N: Int64): Int64;
begin
  if N < 2 then
    Result := N
  else
    Result := Fib(N - 1) + Fib(N - 2);
end;

var
  i: Int64;
  sum: Int64;
begin
  sum := 0;
  for i := 1 to 20 do
    sum := sum + Fib(34);
  WriteLn(sum);
end.
