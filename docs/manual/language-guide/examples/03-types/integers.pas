program Integers;

begin
  // tag::ranges[]
  WriteLn('Int8:   ', Low(Int8), ' .. ', High(Int8));
  WriteLn('Byte:   ', Low(Byte), ' .. ', High(Byte));
  WriteLn('Int32:  ', Low(Int32), ' .. ', High(Int32));
  WriteLn('UInt32: ', Low(UInt32), ' .. ', High(UInt32));
  WriteLn('Int:    ', Low(Int), ' .. ', High(Int));
  WriteLn('UInt64: ', Low(UInt64), ' .. ', High(UInt64));
  // end::ranges[]
end.
