#!/usr/bin/env bash
# Regenerates the LZ4 test vectors in this directory from the reference
# implementation (the lz4 command-line tool, and liblz4 through Python's
# ctypes), so that Compression.Lz4 is checked against data it did not
# produce.
#
# The vectors are committed; rerun this only to add or change one, then
# update lz4.tests.pas, which embeds them with {$EMBEDSTR}.
#
# Usage: ./make-lz4-vectors.sh [path of the liblz4 shared library]
set -euo pipefail
cd "$(dirname "$0")"
LIB=${1:-/opt/homebrew/lib/liblz4.dylib}

python3 -I - "$LIB" <<'PY'
import ctypes, hashlib, random, sys

lib = ctypes.CDLL(sys.argv[1])

def block(data):
    cap = lib.LZ4_compressBound(len(data))
    out = ctypes.create_string_buffer(cap)
    n = lib.LZ4_compress_default(data, out, len(data), cap)
    assert n > 0
    return out.raw[:n]

lorem = open("lorem.txt", "rb").read()
open("lorem.lz4-block", "wb").write(block(lorem))

# 20,000 bytes of words, ten times over: with 64 KiB blocks that depend on
# each other, matches reach back into the block before.
rnd = random.Random(1951)
words = [b"alpha", b"bravo", b"charlie", b"delta", b"echo", b"foxtrot",
         b"golf", b"hotel", b"india", b"juliet", b"kilo", b"lima", b"mike"]
part = b" ".join(rnd.choice(words) + str(rnd.randrange(1000)).encode()
                 for _ in range(3000))[:20000]
data = part * 10
open("lz4-words.raw", "wb").write(data)
print("words: %d bytes, sha256 %s" % (len(data), hashlib.sha256(data).hexdigest()))
PY

# The tool's default frame; linked 64 KiB blocks with every checksum and the
# content size; independent 64 KiB blocks and no content checksum.
lz4 -q -f lorem.txt lorem.lz4
lz4 -q -f -9 -B4 -BD -BX --content-size lz4-words.raw words-linked.lz4
lz4 -q -f -9 -B4 -BI --no-frame-crc lz4-words.raw words-independent.lz4
rm -f lz4-words.raw
