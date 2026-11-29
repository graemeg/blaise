{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Net.Tls.Provider loads OpenSSL when the first TLS context is made, not
  when the program starts (the compiler's CLI tests check the image has no
  libssl or libcrypto dependency). }

unit TlsProvider.Tests;

interface

uses
  SysUtils, blaise.testing, Net.Tls.Provider;

type
  TTlsProviderTests = class(TTestCase)
  published
    procedure TestMissingLibraries_ReportedNotRaised;
    procedure TestMissingLibraries_SayHowToInstall;
    procedure TestMissingLibraries_LeaveLoadedOpenSSLInPlace;
    procedure TestUnpairedNames_Refused;
    procedure TestHostOpenSSL_Loads;
    procedure TestInstallProvider_ThenClientContext;
  end;

implementation

const
  NoSsl = 'libblaise-no-such-ssl.so.9';
  NoCrypto = 'libblaise-no-such-crypto.so.9';

procedure TTlsProviderTests.TestMissingLibraries_ReportedNotRaised;
var
  Reason: string;
begin
  AssertFalse('nothing to load', TryLoadOpenSSLFrom([NoSsl], [NoCrypto], Reason));
  AssertTrue('says what it was loading: ' + Reason, Pos('OpenSSL 3', Reason) >= 0);
  AssertTrue('names the library tried: ' + Reason, Pos(NoCrypto, Reason) >= 0);
end;

procedure TTlsProviderTests.TestMissingLibraries_SayHowToInstall;
var
  Reason: string;
begin
  AssertTrue('a hint for this platform', Length(OpenSSLInstallHint) > 0);
  TryLoadOpenSSLFrom([NoSsl], [NoCrypto], Reason);
  AssertTrue('ends with the install hint: ' + Reason,
    Pos(OpenSSLInstallHint, Reason) >= 0);
end;

procedure TTlsProviderTests.TestMissingLibraries_LeaveLoadedOpenSSLInPlace;
var
  Reason: string;
begin
  if not TryLoadOpenSSL(Reason) then
  begin
    Ignore('no OpenSSL 3 on this machine: ' + Reason);
    Exit;
  end;
  TryLoadOpenSSLFrom([NoSsl], [NoCrypto], Reason);
  AssertTrue('still loaded', OpenSSLLoaded());
end;

procedure TTlsProviderTests.TestUnpairedNames_Refused;
var
  Reason: string;
begin
  AssertFalse(TryLoadOpenSSLFrom([NoSsl, NoSsl], [NoCrypto], Reason));
  AssertTrue(Reason, Pos('pairs', Reason) >= 0);
end;

procedure TTlsProviderTests.TestHostOpenSSL_Loads;
var
  Reason: string;
begin
  if not TryLoadOpenSSL(Reason) then
  begin
    Ignore('no OpenSSL 3 on this machine: ' + Reason);
    Exit;
  end;
  AssertTrue(OpenSSLLoaded());
  AssertEquals('no reason on success', '', Reason);
end;

procedure TTlsProviderTests.TestInstallProvider_ThenClientContext;
var
  Reason: string;
  Ctx: TTlsContext;
begin
  InstallOpenSSLProvider();
  AssertTrue('installed', GTlsProvider <> nil);
  if not TryLoadOpenSSL(Reason) then
  begin
    Ignore('no OpenSSL 3 on this machine: ' + Reason);
    Exit;
  end;
  Ctx := GTlsProvider.CreateClientContext(True);
  AssertTrue('a verifying client context', Ctx <> nil);
  Ctx.Free();
end;

initialization
  RegisterTest(TTlsProviderTests);

end.
