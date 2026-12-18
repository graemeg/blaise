#!/bin/sh
#
# Blaise — An Object Pascal Compiler
# Copyright (c) 2026 Graeme Geldenhuys
# SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
# Licensed under the Apache License v2.0 with Runtime Library Exception.
# See LICENSE file in the project root for full license terms.
#
# Tests for the pasbuild-docs and pasbuild-docs-check plugins
# (docs/documentation-plan.adoc).  Each test builds a small project with a
# book under docs/manual/, runs a plugin on it as PasBuild would, and checks
# the exit code and output.
#
# Usage:
#   plugins/tests/test-pasbuild-docs.sh
#   BLAISE=/path/to/blaise plugins/tests/test-pasbuild-docs.sh

set -u

HERE=$(cd "$(dirname "$0")" && pwd)
PLUGINS=$(cd "$HERE/.." && pwd)
REPO=$(cd "$PLUGINS/.." && pwd)
DOCS="$PLUGINS/pasbuild-docs"
CHECK="$PLUGINS/pasbuild-docs-check"
export BLAISE="${BLAISE:-$REPO/compiler/target/blaise}"

WORK=$(mktemp -d "${TMPDIR:-/tmp}/pasbuild-docs-test.XXXXXX")
trap 'rm -rf "$WORK"' EXIT

PASS=0
FAIL=0

pass() { PASS=$((PASS + 1)); echo "  ok    $1"; }
fail() { FAIL=$((FAIL + 1)); echo "  FAIL  $1"; [ -n "${2:-}" ] && echo "$2" | sed 's/^/        /'; }

# A project at $WORK/<name> with one book, "demo", holding the files given
# as name=content pairs under the book's examples/.
make_project() {
  P="$WORK/$1"
  mkdir -p "$P/docs/manual/demo/examples"
  cat > "$P/project.xml" <<EOF
<?xml version="1.0" encoding="UTF-8"?>
<project>
  <name>demoproj</name>
  <version>1.2.3</version>
</project>
EOF
  cat > "$P/docs/manual/demo/book.adoc" <<'EOF'
= The Demo Book
:doctype: book

== Hello

[source,blaise]
----
include::examples/hello.pas[tag=body]
----

[source,blaise]
----
procedure Greet();
const
  Text = '''
    It's a text block.
    ''';
begin
  WriteLn(Text);
end;
----
EOF
  echo "$P"
}

# Run a plugin on a project as PasBuild does: the project directory as the
# first argument and in PASBUILD_PROJECT_DIR, from that directory.
run_plugin() {
  (cd "$2" && PASBUILD_PROJECT_DIR="$2" PASBUILD_PROJECT_FILE=project.xml \
    PASBUILD_VERBOSE=0 "$1" "$2") > "$WORK/out.txt" 2>&1
  RC=$?
  OUT=$(cat "$WORK/out.txt")
  return $RC
}

hello_example() {
  cat > "$1/docs/manual/demo/examples/hello.pas" <<'EOF'
program Hello;
begin
  // tag::body[]
  WriteLn('Hello, Blaise');
  // end::body[]
end.
EOF
  echo 'Hello, Blaise' > "$1/docs/manual/demo/examples/hello.out"
}

echo "pasbuild-docs-check"

# -- both plugins declare that they run standalone
for PL in "$DOCS" "$CHECK"; do
  if [ "$("$PL" --pasbuild-phase)" = "none" ]; then
    pass "$(basename "$PL") declares phase none"
  else
    fail "$(basename "$PL") declares phase none"
  fi
done

# -- a program whose output matches its .out passes
P=$(make_project good)
hello_example "$P"
if run_plugin "$CHECK" "$P"; then pass "matching output passes"; else fail "matching output passes" "$OUT"; fi

# -- a program whose output differs fails, and names the example
P=$(make_project wrongout)
hello_example "$P"
echo 'Goodbye' > "$P/docs/manual/demo/examples/hello.out"
if run_plugin "$CHECK" "$P"; then
  fail "differing output fails" "$OUT"
else
  case "$OUT" in
    *hello.pas*) pass "differing output fails" ;;
    *) fail "differing output names the example" "$OUT" ;;
  esac
fi

# -- a program without .out is compiled only
P=$(make_project compileonly)
hello_example "$P"
rm "$P/docs/manual/demo/examples/hello.out"
if run_plugin "$CHECK" "$P"; then pass "no .out: compiled only"; else fail "no .out: compiled only" "$OUT"; fi

# -- an example that does not compile fails
P=$(make_project broken)
hello_example "$P"
printf 'program Broken;\nbegin\n  Undeclared();\nend.\n' > "$P/docs/manual/demo/examples/broken.pas"
if run_plugin "$CHECK" "$P"; then
  fail "a compile error fails" "$OUT"
else
  case "$OUT" in
    *broken.pas*) pass "a compile error fails" ;;
    *) fail "a compile error names the example" "$OUT" ;;
  esac
fi

# -- a rejected example that is rejected with the message passes
P=$(make_project rejected)
hello_example "$P"
printf '// doc-example: rejected "Unknown type '"'"'Char'"'"'"\nprogram NoChar;\nvar C: Char;\nbegin\nend.\n' \
  > "$P/docs/manual/demo/examples/nochar.pas"
if run_plugin "$CHECK" "$P"; then pass "rejected with the message passes"; else fail "rejected with the message passes" "$OUT"; fi

# -- a rejected example rejected with another message fails
P=$(make_project rejectedother)
hello_example "$P"
printf '// doc-example: rejected "something else entirely"\nprogram NoChar;\nvar C: Char;\nbegin\nend.\n' \
  > "$P/docs/manual/demo/examples/nochar.pas"
if run_plugin "$CHECK" "$P"; then fail "rejected with another message fails" "$OUT"; else pass "rejected with another message fails"; fi

# -- a rejected example that compiles fails
P=$(make_project rejectedcompiles)
hello_example "$P"
printf '// doc-example: rejected "anything"\nprogram Fine;\nbegin\nend.\n' \
  > "$P/docs/manual/demo/examples/fine.pas"
if run_plugin "$CHECK" "$P"; then fail "a rejected example that compiles fails" "$OUT"; else pass "a rejected example that compiles fails"; fi

# A chapter including the rejected example nochar.pas, in a block whose
# attribute line is $2.
rejected_chapter() {
  printf '// doc-example: rejected "Unknown type '"'"'Char'"'"'"\nprogram NoChar;\nvar C: Char;\nbegin\nend.\n' \
    > "$1/docs/manual/demo/examples/nochar.pas"
  printf '\n== Rejected\n\n%s\n----\ninclude::examples/nochar.pas[lines=2..-1]\n----\n' "$2" \
    >> "$1/docs/manual/demo/book.adoc"
}

# -- a rejected example shown with role=rejected passes
P=$(make_project rejectedmarked)
hello_example "$P"
rejected_chapter "$P" '[source,blaise,indent=0,role=rejected]'
if run_plugin "$CHECK" "$P"; then pass "a rejected example marked rejected passes"; else fail "a rejected example marked rejected passes" "$OUT"; fi

# -- a rejected example shown without role=rejected fails, and names it
P=$(make_project rejectedunmarked)
hello_example "$P"
rejected_chapter "$P" '[source,blaise,indent=0]'
if run_plugin "$CHECK" "$P"; then
  fail "a rejected example not marked rejected fails" "$OUT"
else
  case "$OUT" in
    *nochar.pas*role=rejected*) pass "a rejected example not marked rejected fails" ;;
    *) fail "a rejected example not marked rejected names it" "$OUT" ;;
  esac
fi

# -- an example that compiles, shown with role=rejected, fails
P=$(make_project wronglymarked)
hello_example "$P"
printf '\n== Fine\n\n[source,blaise,role=rejected]\n----\ninclude::examples/hello.pas[tag=body]\n----\n' \
  >> "$P/docs/manual/demo/book.adoc"
if run_plugin "$CHECK" "$P"; then fail "a compiling example marked rejected fails" "$OUT"; else pass "a compiling example marked rejected fails"; fi

# -- examples in subdirectories are found
P=$(make_project nested)
hello_example "$P"
mkdir -p "$P/docs/manual/demo/examples/ch02"
printf 'program Two;\nbegin\n  WriteLn(1 + 1);\nend.\n' > "$P/docs/manual/demo/examples/ch02/two.pas"
echo 3 > "$P/docs/manual/demo/examples/ch02/two.out"
if run_plugin "$CHECK" "$P"; then fail "examples in subdirectories are checked" "$OUT"; else pass "examples in subdirectories are checked"; fi

# -- a book that does not build fails the check (a missing include)
P=$(make_project badinclude)
hello_example "$P"
printf '\ninclude::examples/missing.pas[]\n' >> "$P/docs/manual/demo/book.adoc"
if run_plugin "$CHECK" "$P"; then
  fail "a missing include fails" "$OUT"
else
  case "$OUT" in
    *missing.pas*) pass "a missing include fails" ;;
    *) fail "a missing include names the file" "$OUT" ;;
  esac
fi

# -- a cross-reference to an id that does not exist fails
P=$(make_project badxref)
hello_example "$P"
printf '\nSee <<no-such-section>>.\n' >> "$P/docs/manual/demo/book.adoc"
if run_plugin "$CHECK" "$P"; then
  fail "a broken cross-reference fails" "$OUT"
else
  case "$OUT" in
    *no-such-section*) pass "a broken cross-reference fails" ;;
    *) fail "a broken cross-reference names the id" "$OUT" ;;
  esac
fi

# -- a reference to an attribute that does not exist fails (a mistyped book link)
P=$(make_project badattr)
hello_example "$P"
printf '\nSee link:{book-nosuch}[the other book].\n' >> "$P/docs/manual/demo/book.adoc"
if run_plugin "$CHECK" "$P"; then fail "a missing attribute fails" "$OUT"; else pass "a missing attribute fails"; fi

# -- a link to another book of the project resolves
P=$(make_project booklink)
hello_example "$P"
mkdir -p "$P/docs/manual/other"
printf '= Other\n\nRead link:{book-demo}[the demo book].\n' > "$P/docs/manual/other/book.adoc"
if run_plugin "$CHECK" "$P"; then pass "a link to another book passes"; else fail "a link to another book passes" "$OUT"; fi

# -- no docs/manual: nothing to check, not an error
P="$WORK/nomanual"
mkdir -p "$P"
printf '<project><name>x</name><version>1</version></project>\n' > "$P/project.xml"
if run_plugin "$CHECK" "$P"; then pass "no docs/manual is not an error"; else fail "no docs/manual is not an error" "$OUT"; fi

echo "pasbuild-docs"

P=$(make_project build)
hello_example "$P"
rejected_chapter "$P" '[source,blaise,indent=0,role=rejected]'
mkdir -p "$P/docs/manual/other"
printf '= Other\n\nRead link:{book-demo}[the demo book].\n' > "$P/docs/manual/other/book.adoc"
if run_plugin "$DOCS" "$P"; then
  H="$P/target/docs/html/demo.html"
  if [ -f "$H" ]; then pass "builds html/<book>.html"; else fail "builds html/<book>.html" "$OUT"; fi
  if [ -f "$P/target/docs/demoproj-1.2.3-demo.pdf" ]; then pass "builds the PDF"; else fail "builds the PDF" "$OUT"; fi
  if grep -q "1.2.3" "$H"; then pass "the version is the book's revnumber"; else fail "the version is the book's revnumber"; fi
  # Highlighted with the Blaise lexer: keywords, strings, a text block.
  if grep -q '<span class="k">procedure</span>' "$H" && grep -q "<span class=\"s1\">'Hello, Blaise'</span>" "$H" \
      && grep -q '<span class="sh">' "$H"; then
    pass "Blaise code is highlighted"
  else
    fail "Blaise code is highlighted" "$(grep -A3 'highlight' "$H" | head -8)"
  fi
  if grep -q 'listingblock rejected' "$H" && grep -q 'Rejected by Blaise' "$H" \
      && grep -q '\.listingblock\.rejected' "$H"; then
    pass "a rejected example is captioned and styled in HTML"
  else
    fail "a rejected example is captioned and styled in HTML" "$(grep -B2 -A6 'rejected' "$H" | head -20)"
  fi
  if grep -q '<span class="n">WriteLn</span>' "$H" && ! grep -q 'tag::body' "$H" && ! grep -q 'program Hello' "$H"; then
    pass "the tagged region is included"
  else
    fail "the tagged region is included"
  fi
  O="$P/target/docs/html/other.html"
  if grep -q 'href="demo.html"' "$O"; then pass "a book link in HTML goes to the book's page"; else fail "a book link in HTML goes to the book's page" "$(grep -o 'href="[^"]*"' "$O" | head)"; fi
  if command -v asciidoctor-epub3 > /dev/null 2>&1 || [ -n "${ASCIIDOCTOR_EPUB3:-}" ]; then
    if [ -f "$P/target/docs/demoproj-1.2.3-demo.epub" ]; then pass "builds the EPUB"; else fail "builds the EPUB" "$OUT"; fi
  fi
else
  fail "pasbuild-docs builds the book" "$OUT"
fi

echo "decision records"

# -- docs/adr/book.adoc is the book "rationale", and its ADRs link inside it
P="$WORK/adrs"
mkdir -p "$P/docs/adr" "$P/docs/manual/guide"
printf '<project><name>demoproj</name><version>1.2.3</version></project>\n' > "$P/project.xml"
printf '= Guide\n\nWhy: link:{book-rationale}[the rationale].\n' > "$P/docs/manual/guide/book.adoc"
printf '[#adr-0001]\n= ADR-0001: One\n\n== Decision\n\nSee xref:0002-two.adoc#adr-0002[ADR-0002: Two].\n' > "$P/docs/adr/0001-one.adoc"
printf '[#adr-0002]\n= ADR-0002: Two\n\n== Decision\n\nText.\n' > "$P/docs/adr/0002-two.adoc"
printf '= Rationale\n:doctype: book\n\n== Area\n\ninclude::0001-one.adoc[leveloffset=+2]\n\ninclude::0002-two.adoc[leveloffset=+2]\n' > "$P/docs/adr/book.adoc"
if run_plugin "$DOCS" "$P"; then
  R="$P/target/docs/html/rationale.html"
  if [ -f "$R" ] && [ -f "$P/target/docs/demoproj-1.2.3-rationale.pdf" ]; then pass "docs/adr/book.adoc builds as the book rationale"; else fail "docs/adr/book.adoc builds as the book rationale" "$OUT"; fi
  if grep -q 'href="#adr-0002"' "$R"; then pass "a link between ADRs stays inside the book"; else fail "a link between ADRs stays inside the book" "$(grep -o 'href="[^"]*adr[^"]*"' "$R")"; fi
  if grep -q 'href="rationale.html"' "$P/target/docs/html/guide.html"; then pass "a book links to the rationale"; else fail "a book links to the rationale"; fi
else
  fail "docs/adr/book.adoc builds" "$OUT"
fi
if run_plugin "$CHECK" "$P"; then pass "docs-check checks the rationale"; else fail "docs-check checks the rationale" "$OUT"; fi

echo "Blaise Rouge lexer"

# -- every keyword of the compiler's lexer is a keyword to the Rouge lexer
LEXER="$PLUGINS/pasbuild-docs.d/rouge/blaise.rb"
ULEXER="$REPO/compiler/src/main/pascal/uLexer.pas"
if [ -f "$ULEXER" ]; then
  MISSING=""
  for K in $(sed -n '/function TLexer.MapKeyword/,/^end;/p' "$ULEXER" \
      | grep -o "AUpper = '[A-Z]*'" | sed "s/AUpper = '\([A-Z]*\)'/\1/" | tr 'A-Z' 'a-z'); do
    grep -qw "$K" "$LEXER" || MISSING="$MISSING $K"
  done
  if [ -z "$MISSING" ]; then pass "the lexer knows every compiler keyword"; else fail "the lexer knows every compiler keyword" "missing:$MISSING"; fi
fi

echo
echo "$PASS passed, $FAIL failed"
[ "$FAIL" -eq 0 ]
