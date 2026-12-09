program Integers;

var
  Count: Int;
  Small: Int32;
  B: Byte;
begin
  // tag::names[]
  Count := High(Int);           // Int is pointer-sized: 64 bits
  Small := High(Int32);         // a fixed width says so in its name
  WriteLn(Count);
  WriteLn(Small);
  // end::names[]

  // tag::promotion[]
  WriteLn(Small + 1);           // evaluated in Int64: 2147483648
  B := 255;
  WriteLn(B + 1);               // 256, not 0
  // end::promotion[]

  // tag::division[]
  WriteLn(7 / 2:0:1);           // / always divides as real numbers: 3.5
  WriteLn(7 div 2);             // div divides integers: 3
  // end::division[]
end.
