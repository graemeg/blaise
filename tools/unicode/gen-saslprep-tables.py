#!/usr/bin/env python3
#
# Blaise - An Object Pascal Compiler
# Copyright (c) 2026 Graeme Geldenhuys and contributors
# SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
# Licensed under the Apache License v2.0 with Runtime Library Exception.
# See LICENSE file in the project root for full license terms.
#
# Generates the tables behind Security.SaslPrep (SASLprep, RFC 4013, a
# profile of stringprep, RFC 3454) and the test vectors that check them.
#
# Data source: the Unicode Character Database version 3.2.0, which stringprep
# mandates (RFC 3454 section 1.2), as CPython ships it for exactly this purpose
# in unicodedata.ucd_3_2_0; and the RFC 3454 appendix tables as CPython's
# stringprep module provides them (that module is generated from the RFC text
# by CPython's Tools/unicode/mkstringprep.py).  Any Python 3 has both, so the
# output is reproducible without downloading anything.
#
# Usage, from the repository root:
#   python3 tools/unicode/gen-saslprep-tables.py
# writes
#   stdlib/src/main/pascal/security.saslprep.tables.pas
#   stdlib/src/test/pascal/saslprep.vectors.pas
# Both outputs are committed; rerun this only to change their format.

import os
import random
import stringprep
import sys
import unicodedata

UCD = unicodedata.ucd_3_2_0
assert UCD.unidata_version == '3.2.0'

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
TABLES = os.path.join(ROOT, 'stdlib', 'src', 'main', 'pascal',
                      'security.saslprep.tables.pas')
VECTORS = os.path.join(ROOT, 'stdlib', 'src', 'test', 'pascal',
                       'saslprep.vectors.pas')

HANGUL_FIRST = 0xAC00
HANGUL_LAST = 0xD7A3

HEADER = '''{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}
'''


def all_code_points():
    for c in range(0x110000):
        if 0xD800 <= c <= 0xDFFF:
            continue
        yield c


def ranges_of(pred):
    """Sorted, merged [lo, hi] ranges of the scalar values satisfying pred."""
    result = []
    start = None
    prev = None
    for c in all_code_points():
        if pred(chr(c)):
            if start is not None and c == prev + 1:
                prev = c
                continue
            if start is not None:
                result.append((start, prev))
            start = c
            prev = c
    if start is not None:
        result.append((start, prev))
    return result


def prohibited(ch):
    """SASLprep's prohibited output (RFC 4013 section 2.3)."""
    return (stringprep.in_table_c12(ch) or stringprep.in_table_c21(ch) or
            stringprep.in_table_c22(ch) or stringprep.in_table_c3(ch) or
            stringprep.in_table_c4(ch) or stringprep.in_table_c5(ch) or
            stringprep.in_table_c6(ch) or stringprep.in_table_c7(ch) or
            stringprep.in_table_c8(ch) or stringprep.in_table_c9(ch))


def pascal_array(name, typ, values, comment, per_line=10):
    out = ['  { %s }' % comment if len(comment) < 72 else '  { %s }' % comment]
    out.append('  %s: array[0..%d] of %s = (' % (name, len(values) - 1, typ))
    for i in range(0, len(values), per_line):
        chunk = ', '.join('$%X' % v for v in values[i:i + per_line])
        out.append('    ' + chunk + (',' if i + per_line < len(values) else ''))
    out.append('  );')
    return '\n'.join(out)


def flat(ranges):
    vals = []
    for lo, hi in ranges:
        vals.extend((lo, hi))
    return vals


def build_tables():
    sections = []
    counts = {}

    def add_ranges(name, pred, what):
        r = ranges_of(pred)
        counts[name] = len(r)
        sections.append(pascal_array(
            name, 'UInt32', flat(r),
            '%s: %d ranges, each a pair lo, hi' % (what, len(r))))

    add_ranges('MappedToNothing', stringprep.in_table_b1,
               'RFC 3454 B.1, commonly mapped to nothing')
    add_ranges('NonAsciiSpace', stringprep.in_table_c12,
               'RFC 3454 C.1.2, non-ASCII space characters')
    add_ranges('ProhibitedOutput', prohibited,
               'RFC 4013 2.3: RFC 3454 C.1.2, C.2.1, C.2.2, C.3 to C.9')
    add_ranges('Unassigned', stringprep.in_table_a1,
               'RFC 3454 A.1, unassigned in Unicode 3.2')
    add_ranges('RandALCat', stringprep.in_table_d1,
               'RFC 3454 D.1, characters with bidi R or AL')
    add_ranges('LCat', stringprep.in_table_d2,
               'RFC 3454 D.2, characters with bidi L')

    # Canonical combining classes, cp shl 8 or ccc.
    ccc = [(c << 8) | UCD.combining(chr(c)) for c in all_code_points()
           if UCD.combining(chr(c))]
    counts['CombiningClass'] = len(ccc)
    sections.append(pascal_array(
        'CombiningClass', 'UInt32', ccc,
        'Canonical combining class, non-zero only: cp shl 8 or class'))

    # Full compatibility decompositions (NFKD of the single character),
    # Hangul syllables excluded: they decompose algorithmically.
    keys = []
    data = []
    for c in all_code_points():
        if HANGUL_FIRST <= c <= HANGUL_LAST:
            continue
        k = UCD.normalize('NFKD', chr(c))
        if k == chr(c):
            continue
        assert len(k) < 32 and len(data) < (1 << 19)
        keys.append((c << 24) | (len(data) << 5) | len(k))
        data.extend(ord(x) for x in k)
    counts['Decomposition'] = len(keys)
    counts['DecompositionData'] = len(data)
    sections.append(pascal_array(
        'Decomposition', 'Int64', keys,
        'Full NFKD of a code point: cp shl 24 or offset shl 5 or length',
        per_line=7))
    sections.append(pascal_array(
        'DecompositionData', 'UInt32', data,
        'The code points Decomposition entries point into'))

    # Primary composites: a canonical decomposition of exactly two code
    # points that NFC recomposes (so neither excluded nor a non-starter
    # decomposition).  Key = first shl 21 or second.
    pairs = []
    for c in all_code_points():
        if HANGUL_FIRST <= c <= HANGUL_LAST:
            continue
        dec = UCD.decomposition(chr(c))
        if not dec or dec.startswith('<'):
            continue
        parts = [int(x, 16) for x in dec.split()]
        if len(parts) != 2:
            continue
        if UCD.normalize('NFC', chr(c)) != chr(c):
            continue
        pairs.append(((parts[0] << 21) | parts[1], c))
    pairs.sort()
    counts['Composition'] = len(pairs)
    sections.append(pascal_array(
        'CompositionPair', 'Int64', [p for p, _ in pairs],
        'Primary composite pairs, sorted: first shl 21 or second',
        per_line=7))
    sections.append(pascal_array(
        'CompositionResult', 'UInt32', [c for _, c in pairs],
        'The composite of the CompositionPair at the same index'))

    summary = ', '.join('%s %d' % kv for kv in sorted(counts.items()))
    with open(TABLES, 'w', newline='\n') as f:
        f.write(HEADER)
        f.write('''
{ GENERATED by tools/unicode/gen-saslprep-tables.py: do not edit.

  The tables behind Security.SaslPrep, from the Unicode Character Database
  3.2.0 (the version RFC 3454 mandates) and the RFC 3454 appendix tables.
  Every table is sorted by code point and searched by bisection.
  Entries: %s. }

unit Security.SaslPrep.Tables;

interface

const
%s

implementation

end.
''' % (summary, '\n\n'.join(sections)))
    return counts


# ---------------------------------------------------------------------------
# Reference SASLprep, for the test vectors

def map_chars(s):
    """RFC 4013 section 2.1.  U+200B is in both C.1.2 and B.1; like
    PostgreSQL, the space mapping wins."""
    out = []
    for ch in s:
        if stringprep.in_table_c12(ch):
            out.append(' ')
        elif not stringprep.in_table_b1(ch):
            out.append(ch)
    return ''.join(out)


def passes_checks(s):
    for ch in s:
        if prohibited(ch) or stringprep.in_table_a1(ch):
            return False
    r = [stringprep.in_table_d1(ch) for ch in s]
    l = [stringprep.in_table_d2(ch) for ch in s]
    if any(r):
        if any(l):
            return False
        if not (r[0] and r[-1]):
            return False
    return True


def saslprep_rfc(s):
    """RFC 4013, stored strings: map, NFKC, then check the output."""
    out = UCD.normalize('NFKC', map_chars(s))
    return out if passes_checks(out) else None


# Unicode Corrigendum #4 (Unicode 4.0) changed the decomposition of five CJK
# compatibility ideographs; PostgreSQL normalises with current Unicode data.
CORRIGENDUM4 = {0x2F868: 0x36FC, 0x2F874: 0x5F53, 0x2F91F: 0x243AB,
                0x2F95F: 0x7AEE, 0x2F9BF: 0x45D7}


def saslprep_pg(s):
    """PostgreSQL's pg_saslprep (src/common/saslprep.c): map, fail when
    nothing is left, check the MAPPED string (not the normalised one), then
    NFKC with current Unicode data."""
    m = map_chars(s)
    if m == '':
        return None
    if not passes_checks(m):
        return None
    m = ''.join(chr(CORRIGENDUM4.get(ord(ch), ord(ch))) for ch in m)
    return UCD.normalize('NFKC', m)


def hexcps(s):
    return ' '.join('%X' % ord(ch) for ch in s)


def build_vectors():
    rnd = random.Random(3454)
    assigned = [c for c in all_code_points()
                if UCD.category(chr(c)) != 'Cn']
    decomposable = [c for c in assigned
                    if UCD.normalize('NFKD', chr(c)) != chr(c)]
    marks = [c for c in assigned if UCD.combining(chr(c))]
    jamo = list(range(0x1100, 0x1113)) + list(range(0x1161, 0x1176)) + \
        list(range(0x11A8, 0x11C3))
    pools = [decomposable, marks, jamo,
             list(range(0x20, 0x7F)), list(range(0xC0, 0x250)),
             list(range(0x590, 0x700)), list(range(0xFB1D, 0xFDFF)),
             [0xAD, 0x200B, 0xA0, 0x3000, 0x2028, 0xE000, 0x340, 0x341,
              0x221E, 0xFFFD, 0x2168, 0xAA, 0x627, 0x31, 0xAC00, 0xD7A3,
              0x2F868, 0x2F874, 0x2F91F, 0x2F95F, 0x2F9BF]]
    cases = []
    seen = set()
    # SASLprep's own edge cases, each alone
    for c in pools[-1]:
        cases.append(chr(c))
    # 1000 code points that decompose, alone
    for c in rnd.sample(decomposable, 1000):
        cases.append(chr(c))
    # random short sequences mixing the pools
    while len(cases) < 3000:
        n = rnd.randint(1, 6)
        s = ''.join(chr(rnd.choice(rnd.choice(pools))) for _ in range(n))
        if s not in seen:
            seen.add(s)
            cases.append(s)
    # the code points where PostgreSQL and RFC 4013 disagree, alone
    for c in all_code_points():
        ch = chr(c)
        r = saslprep_rfc(ch)
        p = saslprep_pg(ch)
        if r != p and not (r == '' and p is None) and ch not in cases:
            cases.append(ch)

    lines = []
    for s in cases:
        r = saslprep_rfc(s)
        p = saslprep_pg(s)
        # CPython's ucd_3_2_0.normalize orders characters unassigned in 3.2
        # by their CURRENT combining class, where Unicode 3.2 gives them
        # class 0; no NFKC is claimed for such input ('*').
        if any(UCD.category(ch) == 'Cn' for ch in s):
            nfkc = '*'
        else:
            nfkc = hexcps(UCD.normalize('NFKC', s))
        lines.append('%s>%s>%s>%s' % (
            hexcps(s), nfkc,
            '!' if r is None else hexcps(r),
            '!' if p is None else hexcps(p)))

    def text_block(lines):
        return "\'\'\'\n" + '\n'.join(lines) + "\n\'\'\'"

    with open(VECTORS, 'w', newline='\n') as f:
        f.write(HEADER)
        f.write('''
{ GENERATED by tools/unicode/gen-saslprep-tables.py: do not edit.

  Test vectors for Security.SaslPrep, computed by Python's own Unicode 3.2.0
  database (unicodedata.ucd_3_2_0) and RFC 3454 tables (module stringprep),
  independently of the Blaise tables.  One case per line, code points in
  hex separated by spaces, fields separated by '>':

    input > NFKC(input) > SASLprep(input) > PostgreSQL pg_saslprep(input)

  where '!' means the string is rejected, '*' that no NFKC is given (the
  input holds a code point unassigned in Unicode 3.2, which CPython orders
  by its current combining class), and an empty field is the empty
  string.  The cases: the characters SASLprep maps or prohibits, 1000
  random code points that decompose, random sequences of decomposable
  characters, combining marks, Hangul jamo, ASCII, Latin, Hebrew, Arabic
  and those characters, and every code point where pg_saslprep and
  RFC 4013 disagree. }

unit SaslPrep.Vectors;

interface

const
  Vectors = %s;

implementation

end.
''' % text_block(lines))
    return len(lines)


def main():
    counts = build_tables()
    nv = build_vectors()
    sys.stdout.write('tables: %s\nvectors: %d\n' % (counts, nv))


if __name__ == '__main__':
    main()
