// doc-example: rejected "'generic' is not needed in Blaise"
program GenericKeyword;

type
  generic TBox<T> = class
    Value: T;
  end;
begin
end.
