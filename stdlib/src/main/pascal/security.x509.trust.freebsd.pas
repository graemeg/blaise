{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X509.Trust.FreeBSD - the system trust anchors of FreeBSD: the
  ca_root_nss bundle, or the base system's /etc/ssl/cert.pem (FreeBSD 12
  on), or else the certificate directories.  SSL_CERT_FILE and SSL_CERT_DIR
  override the locations. }

unit Security.X509.Trust.FreeBSD;

interface

uses
  Security.X509.Trust;

const
  FREEBSD_CERT_FILES: array[0..2] of string = (
    '/usr/local/share/certs/ca-root-nss.crt',
    '/etc/ssl/cert.pem',
    '/usr/local/etc/ssl/cert.pem');
  FREEBSD_CERT_DIRS: array[0..1] of string = (
    '/etc/ssl/certs',
    '/usr/local/share/certs');

{ Raises ETrustStoreError when no certificate is found. }
function LoadFreeBSDTrustStore: TTrustStore;

implementation

function LoadFreeBSDTrustStore: TTrustStore;
begin
  Result := LoadTrustStoreFromPaths(FREEBSD_CERT_FILES, FREEBSD_CERT_DIRS, True);
end;

end.
