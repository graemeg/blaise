program UseShapes;

uses
  Shapes;

var
  C: TCircle;
begin
  WriteLn('Program: start');
  C := Circle(2.0);
  WriteLn('Area: ', C.Area():0:2);
  WriteLn('Program: end');
end.
