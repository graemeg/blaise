program Sets;

// tag::decl[]
type
  TDay = (Mon, Tue, Wed, Thu, Fri, Sat, Sun);
  TDays = set of TDay;
// end::decl[]

const
  DayNames: array[TDay] of string = ('Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat', 'Sun');

procedure Show(const AName: string; const ADays: TDays);
var
  D: TDay;
begin
  Write(AName, ':');
  for D in ADays do
    Write(' ', DayNames[D]);
  WriteLn();
end;

var
  Weekend, Working, Meetings: TDays;
begin
  // tag::body[]
  Weekend := [Sat, Sun];
  Working := [Mon..Fri];
  Meetings := [Tue, Thu];
  Show('working', Working);
  Show('free weekdays', Working - Meetings);
  Show('all', Working + Weekend);
  Show('both', Working * Meetings);
  Include(Meetings, Sat);
  Show('meetings', Meetings);
  WriteLn(Sat in Weekend, ' ', Meetings <= Working);
  // end::body[]
end.
