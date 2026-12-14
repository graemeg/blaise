#!/usr/bin/env bash
# Regenerates the X.509 test certificates in this directory with the openssl
# command-line tool (OpenSSL 3.4 or newer, for -not_before/-not_after), so
# Security.Asn1, Security.X509 and the path validator are checked against
# certificates they did not produce.
#
# The certificates are committed; rerun this only to add or change one, then
# update the tests (x509.tests.pas, x509.path.tests.pas) that embed them with
# {$EMBEDSTR}.  Every key is fresh on each run, so every file changes.
#
# Validity: unless a certificate says otherwise it is valid from
# 2025-01-01T00:00:00Z to 2045-01-01T00:00:00Z.  The tests pin their clock to
# 2027-01-01T00:00:00Z (Unix 1798761600), so they never depend on the date.
#
# Names: the hierarchy is CN=Blaise Test ... throughout; leaves carry
# DNS:www.example.com, DNS:example.com, IP:127.0.0.1 and IP:::1 unless noted.
set -euo pipefail
cd "$(dirname "$0")"

OSSL="${OPENSSL:-}"
if [ -z "$OSSL" ]; then
  for c in /opt/homebrew/bin/openssl /usr/local/opt/openssl@3/bin/openssl openssl; do
    if "$c" version 2>/dev/null | grep -Eq '^OpenSSL (3\.([4-9]|[1-9][0-9])|[4-9]\.)'; then OSSL="$c"; break; fi
  done
fi
[ -n "$OSSL" ] || { echo "make-fixtures.sh: needs OpenSSL 3.4+ (set OPENSSL=)" >&2; exit 1; }

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

NB=20250101000000Z
NA=20450101000000Z

cat > "$WORK/ext.cnf" <<'EOF'
[root]
basicConstraints = critical, CA:TRUE
keyUsage = critical, keyCertSign, cRLSign
subjectKeyIdentifier = hash

[int]
basicConstraints = critical, CA:TRUE
keyUsage = critical, keyCertSign, cRLSign, digitalSignature
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid:always

[int_pathlen0]
basicConstraints = critical, CA:TRUE, pathlen:0
keyUsage = critical, keyCertSign, cRLSign
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid:always

[int_notca]
basicConstraints = critical, CA:FALSE
keyUsage = critical, keyCertSign, digitalSignature
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid:always

[int_nokeycertsign]
basicConstraints = critical, CA:TRUE
keyUsage = critical, digitalSignature, cRLSign
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid:always

[int_clientauth]
basicConstraints = critical, CA:TRUE
keyUsage = critical, keyCertSign, cRLSign
extendedKeyUsage = clientAuth
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid:always

[int_nc]
basicConstraints = critical, CA:TRUE
keyUsage = critical, keyCertSign, cRLSign
nameConstraints = critical, permitted;DNS:example.com, permitted;IP:127.0.0.0/255.0.0.0, excluded;DNS:bad.example.com
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid:always

[int_unknowncrit]
basicConstraints = critical, CA:TRUE
keyUsage = critical, keyCertSign, cRLSign
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid:always
1.3.6.1.4.1.55555.1 = critical, DER:0500

[leaf]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:www.example.com, DNS:example.com, IP:127.0.0.1, IP:::1
subjectKeyIdentifier = hash
authorityKeyIdentifier = keyid:always

[leaf_wildcard]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:*.wild.example.com
authorityKeyIdentifier = keyid:always

[leaf_clientauth]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = clientAuth
subjectAltName = DNS:www.example.com
authorityKeyIdentifier = keyid:always

[leaf_noeku]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
subjectAltName = DNS:www.example.com
authorityKeyIdentifier = keyid:always

[leaf_keyencipherment]
basicConstraints = critical, CA:FALSE
keyUsage = critical, keyEncipherment
extendedKeyUsage = serverAuth
subjectAltName = DNS:www.example.com
authorityKeyIdentifier = keyid:always

[leaf_unknowncrit]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:www.example.com
authorityKeyIdentifier = keyid:always
1.3.6.1.4.1.55555.2 = critical, DER:0500

[leaf_unknownnoncrit]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:www.example.com
authorityKeyIdentifier = keyid:always
1.3.6.1.4.1.55555.3 = DER:0500

[leaf_nosan]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
authorityKeyIdentifier = keyid:always

[leaf_nc_ok]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:www.example.com, IP:127.0.0.1
authorityKeyIdentifier = keyid:always

[leaf_nc_outside]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:www.example.com, DNS:www.example.net
authorityKeyIdentifier = keyid:always

[leaf_nc_excluded]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:www.bad.example.com
authorityKeyIdentifier = keyid:always

[leaf_nc_ip_outside]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:www.example.com, IP:10.0.0.1
authorityKeyIdentifier = keyid:always

[selfsigned]
basicConstraints = critical, CA:FALSE
keyUsage = critical, digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:www.example.com
EOF

key_rsa() { "$OSSL" genpkey -algorithm RSA -pkeyopt rsa_keygen_bits:2048 -out "$WORK/$1.key" 2>/dev/null; }
key_ec()  { "$OSSL" genpkey -algorithm EC -pkeyopt ec_paramgen_curve:"$2" -out "$WORK/$1.key"; }
key_ed()  { "$OSSL" genpkey -algorithm ED25519 -out "$WORK/$1.key"; }

# root NAME KEY SUBJECT DIGEST-OPTS...
root() {
  local name="$1" key="$2" subj="$3"; shift 3
  "$OSSL" req -new -x509 -key "$WORK/$key.key" -subj "$subj" -set_serial 1 \
    -not_before "$NB" -not_after "$NA" -config /dev/null \
    -extensions root -extfile "$WORK/ext.cnf" "$@" -out "$name.pem" 2>/dev/null \
  || "$OSSL" req -new -x509 -key "$WORK/$key.key" -subj "$subj" -set_serial 1 \
    -not_before "$NB" -not_after "$NA" \
    -addext "basicConstraints=critical,CA:TRUE" \
    -addext "keyUsage=critical,keyCertSign,cRLSign" \
    -addext "subjectKeyIdentifier=hash" "$@" -out "$name.pem"
}

# issue NAME KEY SUBJECT ISSUER SECTION SERIAL [NOTBEFORE NOTAFTER] -- DIGEST-OPTS...
issue() {
  local name="$1" key="$2" subj="$3" issuer="$4" section="$5" serial="$6"
  local nb="$NB" na="$NA"
  shift 6
  if [ "${1:-}" != "--" ] && [ $# -ge 2 ]; then nb="$1"; na="$2"; shift 2; fi
  [ "${1:-}" = "--" ] && shift
  "$OSSL" req -new -key "$WORK/$key.key" -subj "$subj" -out "$WORK/$name.csr"
  "$OSSL" x509 -req -in "$WORK/$name.csr" -CA "$issuer.pem" -CAkey "$WORK/$issuer.key" \
    -set_serial "$serial" -not_before "$nb" -not_after "$na" \
    -extfile "$WORK/ext.cnf" -extensions "$section" "$@" -out "$name.pem" 2>/dev/null
}

# Issuer keys live under the certificate's name.
share_key() { cp "$WORK/$1.key" "$WORK/$2.key"; }

# --- RSA hierarchy -------------------------------------------------------
key_rsa root-rsa
root root-rsa root-rsa "/C=ZA/O=Blaise Test/CN=Blaise Test Root RSA" -sha256
key_rsa int-rsa
issue int-rsa int-rsa "/C=ZA/O=Blaise Test/CN=Blaise Test Intermediate RSA" root-rsa int 4096 -- -sha256
key_rsa leaf-rsa
issue leaf-rsa leaf-rsa "/CN=www.example.com" int-rsa leaf 8193 -- -sha256
issue leaf-rsa-sha384 leaf-rsa "/CN=www.example.com" int-rsa leaf 8194 -- -sha384
issue leaf-rsa-sha512 leaf-rsa "/CN=www.example.com" int-rsa leaf 8195 -- -sha512
issue leaf-rsa-pss leaf-rsa "/CN=www.example.com" int-rsa leaf 8196 -- -sha256 \
  -sigopt rsa_padding_mode:pss -sigopt rsa_pss_saltlen:32
issue leaf-rsa-pss384 leaf-rsa "/CN=www.example.com" int-rsa leaf 8197 -- -sha384 \
  -sigopt rsa_padding_mode:pss -sigopt rsa_pss_saltlen:48
issue leaf-rsa-sha1 leaf-rsa "/CN=www.example.com" int-rsa leaf 8198 -- -sha1
issue leaf-wildcard leaf-rsa "/CN=*.wild.example.com" int-rsa leaf_wildcard 8199 -- -sha256
issue leaf-clientauth leaf-rsa "/CN=www.example.com" int-rsa leaf_clientauth 8200 -- -sha256
issue leaf-noeku leaf-rsa "/CN=www.example.com" int-rsa leaf_noeku 8201 -- -sha256
issue leaf-keyencipherment leaf-rsa "/CN=www.example.com" int-rsa leaf_keyencipherment 8202 -- -sha256
issue leaf-unknowncrit leaf-rsa "/CN=www.example.com" int-rsa leaf_unknowncrit 8203 -- -sha256
issue leaf-unknownnoncrit leaf-rsa "/CN=www.example.com" int-rsa leaf_unknownnoncrit 8204 -- -sha256
issue leaf-nosan leaf-rsa "/CN=www.example.com" int-rsa leaf_nosan 8205 -- -sha256
issue leaf-future leaf-rsa "/CN=www.example.com" int-rsa leaf 8206 20300101000000Z 20400101000000Z -- -sha256
issue leaf-expired leaf-rsa "/CN=www.example.com" int-rsa leaf 8207 20250101000000Z 20260101000000Z -- -sha256
# GeneralizedTime from 2050 on (RFC 5280 4.1.2.5)
issue leaf-gentime leaf-rsa "/CN=www.example.com" int-rsa leaf 8208 20250101000000Z 20550101000000Z -- -sha256

# An intermediate that expired on 2026-06-01, and a valid leaf under it.
share_key int-rsa int-rsa-expired
issue int-rsa-expired int-rsa "/C=ZA/O=Blaise Test/CN=Blaise Test Intermediate RSA Expired" root-rsa int 4097 20250101000000Z 20260601000000Z -- -sha256
issue leaf-under-expired leaf-rsa "/CN=www.example.com" int-rsa-expired leaf 8300 -- -sha256

# basicConstraints CA:FALSE intermediate
key_rsa int-notca
issue int-notca int-notca "/O=Blaise Test/CN=Blaise Test Not A CA" root-rsa int_notca 4098 -- -sha256
issue leaf-under-notca leaf-rsa "/CN=www.example.com" int-notca leaf 8301 -- -sha256

# pathLen 0: a leaf directly below is fine, one more CA below is not
key_rsa int-pathlen0
issue int-pathlen0 int-pathlen0 "/O=Blaise Test/CN=Blaise Test PathLen 0" root-rsa int_pathlen0 4099 -- -sha256
issue leaf-under-pathlen0 leaf-rsa "/CN=www.example.com" int-pathlen0 leaf 8302 -- -sha256
key_rsa int-below-pathlen0
issue int-below-pathlen0 int-below-pathlen0 "/O=Blaise Test/CN=Blaise Test Below PathLen 0" int-pathlen0 int 4100 -- -sha256
issue leaf-pathlen-violation leaf-rsa "/CN=www.example.com" int-below-pathlen0 leaf 8303 -- -sha256

# keyUsage without keyCertSign; EKU clientAuth only; unknown critical
key_rsa int-nokeycertsign
issue int-nokeycertsign int-nokeycertsign "/O=Blaise Test/CN=Blaise Test No keyCertSign" root-rsa int_nokeycertsign 4101 -- -sha256
issue leaf-under-nokeycertsign leaf-rsa "/CN=www.example.com" int-nokeycertsign leaf 8304 -- -sha256
key_rsa int-clientauth
issue int-clientauth int-clientauth "/O=Blaise Test/CN=Blaise Test ClientAuth CA" root-rsa int_clientauth 4102 -- -sha256
issue leaf-under-clientauth leaf-rsa "/CN=www.example.com" int-clientauth leaf 8305 -- -sha256
key_rsa int-unknowncrit
issue int-unknowncrit int-unknowncrit "/O=Blaise Test/CN=Blaise Test Unknown Critical" root-rsa int_unknowncrit 4103 -- -sha256
issue leaf-under-unknowncrit leaf-rsa "/CN=www.example.com" int-unknowncrit leaf 8306 -- -sha256

# nameConstraints: permitted example.com and 127/8, excluded bad.example.com
key_rsa int-nc
issue int-nc int-nc "/O=Blaise Test/CN=Blaise Test Name Constrained" root-rsa int_nc 4104 -- -sha256
issue leaf-nc-ok leaf-rsa "/CN=www.example.com" int-nc leaf_nc_ok 8307 -- -sha256
issue leaf-nc-outside leaf-rsa "/CN=www.example.com" int-nc leaf_nc_outside 8308 -- -sha256
issue leaf-nc-excluded leaf-rsa "/CN=www.bad.example.com" int-nc leaf_nc_excluded 8309 -- -sha256
issue leaf-nc-ip-outside leaf-rsa "/CN=www.example.com" int-nc leaf_nc_ip_outside 8310 -- -sha256

# A second root that cross-signs int-rsa: same subject and key, other issuer
key_rsa root2-rsa
root root2-rsa root2-rsa "/C=ZA/O=Blaise Test/CN=Blaise Test Root RSA 2" -sha256
share_key int-rsa int-rsa-cross
issue int-rsa-cross int-rsa "/C=ZA/O=Blaise Test/CN=Blaise Test Intermediate RSA" root2-rsa int 4105 -- -sha256

# An impostor: int-rsa's name, signed by root 1, but another key
key_rsa int-rsa-impostor
issue int-rsa-impostor int-rsa-impostor "/C=ZA/O=Blaise Test/CN=Blaise Test Intermediate RSA" root-rsa int 4106 -- -sha256

# A self-signed end-entity certificate, in no store
key_rsa selfsigned
"$OSSL" req -new -x509 -key "$WORK/selfsigned.key" -subj "/CN=www.example.com" -set_serial 77 \
  -not_before "$NB" -not_after "$NA" -addext "basicConstraints=critical,CA:FALSE" \
  -addext "keyUsage=critical,digitalSignature" -addext "extendedKeyUsage=serverAuth" \
  -addext "subjectAltName=DNS:www.example.com" -sha256 -out selfsigned.pem

# --- ECDSA hierarchy: P-384 root, P-256 intermediate and leaf -------------
key_ec root-p384 P-384
root root-p384 root-p384 "/C=ZA/O=Blaise Test/CN=Blaise Test Root P-384" -sha384
key_ec int-p256 P-256
issue int-p256 int-p256 "/C=ZA/O=Blaise Test/CN=Blaise Test Intermediate P-256" root-p384 int 4200 -- -sha384
key_ec leaf-p256 P-256
issue leaf-p256 leaf-p256 "/CN=www.example.com" int-p256 leaf 8400 -- -sha256
key_ec leaf-p384 P-384
issue leaf-p384 leaf-p384 "/CN=www.example.com" int-p256 leaf 8401 -- -sha384

# --- Ed25519 --------------------------------------------------------------
key_ed root-ed25519
root root-ed25519 root-ed25519 "/C=ZA/O=Blaise Test/CN=Blaise Test Root Ed25519"
key_ed leaf-ed25519
issue leaf-ed25519 leaf-ed25519 "/CN=www.example.com" root-ed25519 leaf 8500 --

# The DER form of one certificate, for the DER loader
"$OSSL" x509 -in leaf-rsa.pem -outform DER -out leaf-rsa.der

# Strip the human-readable text some openssl versions prepend.
for f in *.pem; do
  "$OSSL" x509 -in "$f" -out "$WORK/clean.pem"
  mv "$WORK/clean.pem" "$f"
done
echo "make-fixtures.sh: $(ls *.pem | wc -l | tr -d ' ') certificates written"
