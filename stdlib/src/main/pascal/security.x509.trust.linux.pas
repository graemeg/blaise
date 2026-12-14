{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X509.Trust.Linux - the system trust anchors of a Linux
  distribution: the first CA bundle file found, or else the certificates
  in the OpenSSL-style certificate directories.  SSL_CERT_FILE and
  SSL_CERT_DIR override the locations, as they do for OpenSSL.  Plain file
  reading: it works the same in a freestanding program. }

unit Security.X509.Trust.Linux;

interface

uses
  Security.X509.Trust;

const
  LINUX_CERT_FILES: array[0..5] of string = (
    '/etc/ssl/certs/ca-certificates.crt',                  { Debian, Ubuntu, Gentoo, Arch }
    '/etc/pki/tls/certs/ca-bundle.crt',                    { Fedora, RHEL 6 }
    '/etc/ssl/ca-bundle.pem',                              { openSUSE }
    '/etc/pki/tls/cacert.pem',                             { OpenELEC }
    '/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem',   { CentOS, RHEL 7 }
    '/etc/ssl/cert.pem');                                  { Alpine }
  LINUX_CERT_DIRS: array[0..1] of string = (
    '/etc/ssl/certs',                                      { SLES, Debian }
    '/etc/pki/tls/certs');                                 { Fedora, RHEL }

{ Raises ETrustStoreError when no certificate is found. }
function LoadLinuxTrustStore: TTrustStore;

implementation

function LoadLinuxTrustStore: TTrustStore;
begin
  Result := LoadTrustStoreFromPaths(LINUX_CERT_FILES, LINUX_CERT_DIRS, True);
end;

end.
