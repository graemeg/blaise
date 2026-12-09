program Embed;

// tag::embed[]
const
  Banner: string = {$EMBEDSTR 'banner.txt'};   // relative to this source file
// end::embed[]

begin
  Write(Banner);
end.
