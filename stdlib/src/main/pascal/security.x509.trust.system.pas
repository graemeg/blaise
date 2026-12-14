{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X509.Trust.System - the build target's system trust anchors:

    Store := LoadSystemTrustStore();

  Linux: Security.X509.Trust.Linux; FreeBSD: .FreeBSD; macOS: .MacOS;
  Windows: .Windows (the ROOT system store).  Raises ETrustStoreError when
  the system has no CA certificates where they are looked for; a program
  can then fall back to a TPemBundleTrustStore of its own. }

unit Security.X509.Trust.System;

interface

uses
  Security.X509.Trust;

function LoadSystemTrustStore: TTrustStore;

implementation

uses
{$IFDEF WINDOWS}
  Security.X509.Trust.Windows;
{$ELSE}
{$IFDEF DARWIN}
  Security.X509.Trust.MacOS;
{$ELSE}
{$IFDEF FREEBSD}
  Security.X509.Trust.FreeBSD;
{$ELSE}
  Security.X509.Trust.Linux;
{$ENDIF}
{$ENDIF}
{$ENDIF}

function LoadSystemTrustStore: TTrustStore;
begin
{$IFDEF WINDOWS}
  Result := LoadWindowsTrustStore('ROOT');
{$ELSE}
{$IFDEF DARWIN}
  Result := LoadMacOSTrustStore();
{$ELSE}
{$IFDEF FREEBSD}
  Result := LoadFreeBSDTrustStore();
{$ELSE}
  Result := LoadLinuxTrustStore();
{$ENDIF}
{$ENDIF}
{$ENDIF}
end;

end.
