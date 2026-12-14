#!/usr/bin/env bash
# Regenerates the private-key test fixtures in this directory with the
# openssl command-line tool (OpenSSL 3), so Security.PrivateKey and the
# signing code are checked against keys they did not produce.
#
# The files are committed; rerun this only to add or change one, then update
# the tests that embed them with {$EMBEDSTR} (privatekey.tests.pas and the
# signing tests) and the expected values those tests pin, which come from
# 'openssl pkey -text -noout -in <file>'.  Every key is fresh on each run.
#
# These keys are TEST KEYS ONLY: they are public in the repository.
#
#   rsa-pkcs8.pem / .der    RSA 2048, PKCS#8 'PRIVATE KEY' (OpenSSL 3 default)
#   rsa-pkcs1.pem           the same key, PKCS#1 'RSA PRIVATE KEY'
#   rsa-pkcs1-encrypted.pem the same key, legacy PEM encryption (Proc-Type)
#   rsa-multiprime.pem      RSA 2048 with three primes, PKCS#1
#   rsa-pss-pkcs8.pem       an id-RSASSA-PSS key (refused)
#   p256-pkcs8.pem          P-256, PKCS#8
#   p256-sec1.pem           another P-256 key, SEC1 'EC PRIVATE KEY' after
#                           an 'EC PARAMETERS' block (openssl ecparam -genkey)
#   p256-encrypted.pem      p256-pkcs8's key, PKCS#8 'ENCRYPTED PRIVATE KEY'
#   p384-pkcs8.pem          P-384, PKCS#8
#   p521-pkcs8.pem          P-521, PKCS#8 (refused: unsupported curve)
#   ed25519-pkcs8.pem       Ed25519, PKCS#8 (RFC 8410)
#   *-cert.pem              self-signed CN=localhost certificates for the
#                           rsa, p256, p384 and ed25519 keys
set -euo pipefail
cd "$(dirname "$0")"

OSSL="${OPENSSL:-}"
if [ -z "$OSSL" ]; then
  for c in /opt/homebrew/opt/openssl@3/bin/openssl /usr/local/opt/openssl@3/bin/openssl openssl; do
    if "$c" version 2>/dev/null | grep -Eq '^OpenSSL [3-9]\.'; then OSSL="$c"; break; fi
  done
fi
[ -n "$OSSL" ] || { echo "make-fixtures.sh: needs OpenSSL 3 (set OPENSSL=)" >&2; exit 1; }

"$OSSL" genpkey -algorithm RSA -pkeyopt rsa_keygen_bits:2048 -out rsa-pkcs8.pem
"$OSSL" pkey -in rsa-pkcs8.pem -outform DER -out rsa-pkcs8.der
"$OSSL" pkey -in rsa-pkcs8.pem -traditional -out rsa-pkcs1.pem
"$OSSL" pkey -in rsa-pkcs8.pem -traditional -aes256 -passout pass:secret -out rsa-pkcs1-encrypted.pem
"$OSSL" genpkey -algorithm RSA -pkeyopt rsa_keygen_bits:2048 -pkeyopt rsa_keygen_primes:3 |
  "$OSSL" pkey -traditional -out rsa-multiprime.pem
"$OSSL" genpkey -algorithm RSA-PSS -pkeyopt rsa_keygen_bits:2048 -out rsa-pss-pkcs8.pem
"$OSSL" genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out p256-pkcs8.pem
"$OSSL" ecparam -name prime256v1 -genkey -out p256-sec1.pem
"$OSSL" pkey -in p256-pkcs8.pem -aes256 -passout pass:secret -out p256-encrypted.pem
"$OSSL" genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-384 -out p384-pkcs8.pem
"$OSSL" genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-521 -out p521-pkcs8.pem
"$OSSL" genpkey -algorithm ED25519 -out ed25519-pkcs8.pem

for k in rsa p256 p384 ed25519; do
  "$OSSL" req -x509 -new -key "$k-pkcs8.pem" -subj "/CN=localhost" \
    -addext "subjectAltName=DNS:localhost,IP:127.0.0.1" -days 36500 -set_serial 1 \
    -out "$k-cert.pem"
done
