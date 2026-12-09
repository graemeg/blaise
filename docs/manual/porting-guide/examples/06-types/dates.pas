program Dates;

uses
  DateUtils;

var
  Due: TDate;
  Meeting: TDateTime;
  Slot: TDuration;
begin
  // tag::dates[]
  Due := MakeDate(2026, 12, 31);
  WriteLn(Due.ToString());                      // 2026-12-31
  WriteLn(DateAddDays(Due, 1).ToString());      // 2027-01-01
  Meeting := MakeDateTime(Due, MakeTime(14, 30, 0));
  WriteLn(Meeting.ToString());                  // 2026-12-31T14:30:00
  Slot := MakeDurationSeconds(5400);
  WriteLn(Slot.ToString());                     // PT1H30M
  // end::dates[]
end.
