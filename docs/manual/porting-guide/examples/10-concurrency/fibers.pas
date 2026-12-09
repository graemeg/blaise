program Fibers;

uses
  SysUtils, async.fibers, async.sync;

// tag::fibers[]
var
  Numbers: TChannel<Int>;
begin
  Numbers := TChannel<Int>.Create(4);
  SpawnFiber(procedure
    var
      I: Int;
    begin
      for I := 1 to 3 do
        Numbers.Send(I * I);    // waits, without blocking a thread, when full
      Numbers.Close();
    end);
  SpawnFiber(procedure
    var
      N: Int;
    begin
      while Numbers.Recv(N) do  // False once the channel is closed and empty
        WriteLn('received ', N);
    end);
  RunScheduler();               // runs the fibers until all have finished
end.
// end::fibers[]
