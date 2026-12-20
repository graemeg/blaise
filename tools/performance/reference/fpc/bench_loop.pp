{
  Reference point for bench_loop.pas, built with Free Pascal: a tight integer
  loop of 50 million iterations with two modulo operations by constants.
  Blaise's Int is 64-bit, so every integer here is an Int64.
  Output: 349999994.

    fpc -O2 tools/performance/reference/fpc/bench_loop.pp
}
program BenchLoop;

{$mode objfpc}

var
  i, j: Int64;
  acc: Int64;
begin
  acc := 0;
  for i := 1 to 50000000 do
  begin
    j := i mod 7;
    acc := acc + j * 3 - (i mod 5);
  end;
  WriteLn(acc);
end.
