program Kinds;

uses
  SysUtils;

// tag::kinds[]
type
  TShapeKind = (skCircle, skRectangle);

  // One kind of shape or the other: a kind field, and a field for each
  // kind, where Delphi would write a variant part (case Kind of ...)
  TShape = record
    Kind: TShapeKind;
    Radius: Float64;            // skCircle
    Width, Height: Float64;     // skRectangle
  end;

function Area(const S: TShape): Float64;
begin
  case S.Kind of
    skCircle:    Result := 3.14159 * S.Radius * S.Radius;
    skRectangle: Result := S.Width * S.Height;
  end;
end;
// end::kinds[]

var
  C, R: TShape;
begin
  C.Kind := skCircle;
  C.Radius := 1.0;
  R.Kind := skRectangle;
  R.Width := 2.0;
  R.Height := 3.0;
  WriteLn(Format('%.2f %.2f', [Area(C), Area(R)]));
end.
