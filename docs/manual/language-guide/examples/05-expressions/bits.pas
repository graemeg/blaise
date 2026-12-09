program Bits;

uses
  SysUtils;

var
  B: Byte;
  I: Int32;
begin
  // tag::body[]
  WriteLn($F0 and $3C, ' ', $F0 or $0F, ' ', $F0 xor $FF);
  WriteLn(1 shl 10, ' ', 1024 shr 3);
  I := -16;
  WriteLn(I sar 2, ' ', I shr 28);       // sar keeps the sign; shr shifts in zeros
  B := 200;
  WriteLn(not B);                        // not on an integer flips every bit: Byte 55
  WriteLn(IntToHex(B shl 8, 4));         // a Byte is widened to 32 bits before it is shifted
  // end::body[]
end.
