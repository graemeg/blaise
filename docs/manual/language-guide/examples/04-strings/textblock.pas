program TextBlock;

// tag::body[]
const
  Usage = '''
    Usage: greet [options] NAME

      -l, --loud    shout the greeting
      -h, --help    show this help
    ''';

begin
  Write(Usage);
end.
// end::body[]
