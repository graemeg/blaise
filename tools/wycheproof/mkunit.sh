#!/bin/bash
# mkunit.sh <unit-name> <out-file> <description> <PREFIX file.json>...
#
# Writes a Pascal unit of Project Wycheproof signature-verification vectors
# for the stdlib tests, fetching each testvectors_v1 JSON file with `gh api`
# and converting it with wyche2pas.py.  Run from the repository root; the
# committed units were made with (descriptions abridged; keep the unit
# header's wording when regenerating):
#
#   tools/wycheproof/mkunit.sh Wycheproof.Rsa stdlib/src/test/pascal/wycheproof.rsa.pas '...' \
#     RSA_PKCS1_SHA256 rsa_signature_2048_sha256_test.json \
#     RSA_PSS_SHA256 rsa_pss_2048_sha256_mgf1_32_test.json
#   tools/wycheproof/mkunit.sh Wycheproof.Ed25519 stdlib/src/test/pascal/wycheproof.ed25519.pas '...' \
#     ED25519 ed25519_test.json
#   tools/wycheproof/mkunit.sh Wycheproof.Ecdsa stdlib/src/test/pascal/wycheproof.ecdsa.pas '...' \
#     ECDSA_P256_SHA256 ecdsa_secp256r1_sha256_test.json \
#     ECDSA_P256_SHA256_P1363 ecdsa_secp256r1_sha256_p1363_test.json \
#     ECDSA_P384_SHA512 ecdsa_secp384r1_sha512_test.json
#   tools/wycheproof/mkunit.sh Wycheproof.Sha384 stdlib/src/test/pascal/wycheproof.sha384.pas '...' \
#     RSA_PKCS1_SHA384 rsa_signature_2048_sha384_test.json \
#     RSA_PSS_SHA384 rsa_pss_2048_sha384_mgf1_48_test.json \
#     ECDSA_P384_SHA384 ecdsa_secp384r1_sha384_test.json
UNIT=$1; OUT=$2; DESC=$3; shift 3
{
cat <<HDR
{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ $DESC

  Generated from Project Wycheproof (https://github.com/C2SP/wycheproof,
  directory testvectors_v1, Apache License 2.0); every test of each file
  named below is here, keyed by its tcId.

  NAME_KEYS holds one public key per test group, hex: an RSA key as
  modulus:exponent, an EC key as its SEC1 uncompressed point, an Ed25519 key
  as its 32 bytes.  NAME_CASES holds 'group:tcId:result:msg:sig', the result
  being v (valid), i (invalid) or a (acceptable: either outcome is allowed),
  msg and sig hex. }

unit $UNIT;

interface

const
HDR
while [ $# -gt 0 ]; do
  gh api -H "Accept: application/vnd.github.raw" repos/C2SP/wycheproof/contents/testvectors_v1/$2 | python3 -I "$(dirname "$0")/wyche2pas.py" $1 $2
  echo
  shift 2
done
cat <<FTR
implementation

end.
FTR
} > "$OUT"
