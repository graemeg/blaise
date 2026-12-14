{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X509.Trust.MacOS - the system trust anchors of macOS, from
  /etc/ssl/cert.pem: the bundle of the system roots that macOS ships for
  its LibreSSL.  It holds the roots of the system keychain as shipped; it
  does not reflect a root an administrator or user has added to, or
  distrusted in, a keychain.  Reading the keychains through
  Security.framework (SecTrustCopyAnchorCertificates, or handing the whole
  evaluation to SecTrustEvaluateWithError) is the follow-up.
  SSL_CERT_FILE and SSL_CERT_DIR override the location. }

unit Security.X509.Trust.MacOS;

interface

uses
  Security.X509.Trust;

const
  MACOS_CERT_FILES: array[0..0] of string = ('/etc/ssl/cert.pem');
  MACOS_CERT_DIRS: array[0..0] of string = ('/etc/ssl/certs');

{ Raises ETrustStoreError when no certificate is found. }
function LoadMacOSTrustStore: TTrustStore;

implementation

function LoadMacOSTrustStore: TTrustStore;
begin
  Result := LoadTrustStoreFromPaths(MACOS_CERT_FILES, MACOS_CERT_DIRS, True);
end;

end.
