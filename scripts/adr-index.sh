#!/bin/sh
#
# Blaise — An Object Pascal Compiler
# Copyright (c) 2026 Graeme Geldenhuys
# SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
# Licensed under the Apache License v2.0 with Runtime Library Exception.
# See LICENSE file in the project root for full license terms.
#
# adr-index.sh — Regenerate the index of the decision records.
#
# Reads each docs/adr/NNNN-<slug>.adoc (its title line, :status: and
# :area:) and rewrites the generated region of
#
#   docs/adr/README.adoc   the index: number, title, area, status
#   docs/adr/book.adoc     the published book: one chapter per area, each
#                          including its ADRs in number order
#
# Everything outside the region (between the "// BEGIN GENERATED" and
# "// END GENERATED" lines) is left as written.  Run it after adding an ADR
# or changing one's title, status or area.
#
# Usage:
#   scripts/adr-index.sh           rewrite both files
#   scripts/adr-index.sh --check   exit 1 if either is out of date

set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
ADR="$ROOT/docs/adr"

# The order of the book's chapters.  An ADR's :area: must be one of these.
AREAS='Project
Toolchain
Units and programs
Names and scope
Strings
Numbers
Types
Constants and variables
Arrays
Records
Routines
Classes
Interfaces
Generics
Closures
Memory
Expressions and statements
Exceptions and runtime errors
Concurrency
Interoperability
Standard library
Omitted constructs'

TMP=$(mktemp -d "${TMPDIR:-/tmp}/adr-index.XXXXXX")
trap 'rm -rf "$TMP"' EXIT

# One line per ADR: number<TAB>file<TAB>title<TAB>area<TAB>status
for F in "$ADR"/[0-9][0-9][0-9][0-9]-*.adoc; do
  awk -v file="$(basename "$F")" '
    /^= ADR-[0-9]+: / && !title {
      num = substr($2, 5, 4)
      title = $0
      sub(/^= ADR-[0-9]+: /, "", title)
    }
    /^:area: /   && !area   { area = substr($0, 8) }
    /^:status: / && !status { status = substr($0, 10) }
    END {
      if (!title || !area || !status) {
        printf "adr-index: %s needs a title line, :area: and :status:\n", file > "/dev/stderr"
        exit 1
      }
      printf "%s\t%s\t%s\t%s\t%s\n", num, file, title, area, status
    }' "$F"
done > "$TMP/adrs"

# Every area is a known one.
cut -f4 "$TMP/adrs" | sort -u | while IFS= read -r A; do
  if ! printf '%s\n' "$AREAS" | grep -qxF "$A"; then
    echo "adr-index: unknown area \"$A\" (add it to AREAS in $0)" >&2
    exit 1
  fi
done

# The index table.
{
  echo '[cols="1,6,2,1",options="header"]'
  echo '|==='
  echo '| ADR | Title | Area | Status'
  echo
  while IFS="$(printf '\t')" read -r NUM FILE TITLE AREA STATUS; do
    TITLE=$(printf '%s' "$TITLE" | sed 's/|/\\|/g')
    echo "| xref:$FILE[ADR-$NUM] | $TITLE | $AREA | $STATUS"
  done < "$TMP/adrs"
  echo '|==='
} > "$TMP/index"

# The book's chapters.
{
  printf '%s\n' "$AREAS" | while IFS= read -r A; do
    if ! cut -f4 "$TMP/adrs" | grep -qxF "$A"; then
      continue
    fi
    echo "== $A"
    echo
    while IFS="$(printf '\t')" read -r NUM FILE TITLE AREA STATUS; do
      if [ "$AREA" = "$A" ]; then
        echo "include::$FILE[leveloffset=+2]"
        echo
      fi
    done < "$TMP/adrs"
  done
} > "$TMP/book"

# Replace the generated region of $1 with the contents of $2, into $3.
splice() {
  awk -v gen="$2" '
    /^\/\/ BEGIN GENERATED/ { print; while ((getline line < gen) > 0) print line; skip = 1; next }
    /^\/\/ END GENERATED/   { skip = 0 }
    !skip { print }' "$1" > "$3"
  if ! grep -q '^// BEGIN GENERATED' "$1" || ! grep -q '^// END GENERATED' "$1"; then
    echo "adr-index: $1 has no // BEGIN GENERATED ... // END GENERATED region" >&2
    exit 1
  fi
}

splice "$ADR/README.adoc" "$TMP/index" "$TMP/README.adoc"
splice "$ADR/book.adoc" "$TMP/book" "$TMP/book.adoc"

if [ "${1:-}" = "--check" ]; then
  STALE=0
  for N in README.adoc book.adoc; do
    if ! cmp -s "$ADR/$N" "$TMP/$N"; then
      echo "adr-index: docs/adr/$N is out of date: run scripts/adr-index.sh" >&2
      STALE=1
    fi
  done
  exit "$STALE"
fi

cp "$TMP/README.adoc" "$ADR/README.adoc"
cp "$TMP/book.adoc" "$ADR/book.adoc"
echo "adr-index: $(wc -l < "$TMP/adrs" | tr -d ' ') decision records indexed"
