program TextBlock;

// tag::textblock[]
const
  Greeting = '''
    Dear reader,
      it's a text block: no doubled quotes,
      and the indentation is kept relative to the closing quotes.
    ''';
// end::textblock[]

begin
  Write(Greeting);
end.
