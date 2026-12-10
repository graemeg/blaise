// doc-example: rejected "A variant part ('case' in a record) is not supported in Blaise"
program VariantPart;

type
  TShapeKind = (skCircle, skRectangle);
  TShape = record
    case Kind: TShapeKind of
      skCircle:    (Radius: Float64);
      skRectangle: (Width, Height: Float64);
  end;

begin
end.
