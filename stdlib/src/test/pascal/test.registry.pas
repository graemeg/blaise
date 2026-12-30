{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Central registry of stdlib test units.

  Each test unit self-registers its TTestCase class in its own initialization
  section.  This unit simply pulls them all in via the uses clause, so the test
  runner program only needs to depend on this one unit.

  To add a new test suite: write a 'Foo.Tests' unit with an
  'initialization RegisterTest(TFooTests)' section, then add it to the uses
  clause below. }

unit Test.Registry;

interface

uses
  Testing.Tests,
  Json.Tests,
  Toml.Tests,
  Functional.Tests,
  ListOps.Tests,
  Collections.Tests,
  Xml.Tests,
  Classes.Tests,
  Contnrs.Tests,
  Base64.Tests,
  Utf16.Tests,
  PlatformInfo.Tests,
  Crypto.Tests,
  Kdf.Tests,
  SaslPrep.Tests,
  Scram.Tests,
  Scram.Postgres.Tests,
  Asn1.Tests,
  X509.Tests,
  X509.Path.Tests,
  X509.Trust.Tests,
  Crypto.OpenSSL.Tests,
  SecureRandom.Tests,
  Sync.Atomics.Tests,
  Compression.Tests,
  Gzip.Tests,
  Lz4.Tests,
  Zip.Tests,
  Sockets.Tests,
  Thread.Tests,
  WebSockets.Tests,
  HttpServer.Tests,
  NetTcp.Tests,
  HttpFiber.Tests,
  Uuid.Tests,
  StrUtils.Tests,
  Scheduler.Tests,
  Reactor.Tests,
  FiberHost.Tests,
  AsyncIo.Tests,
  Deque.Tests,
  SchedulerMc.Tests,
  AsyncSync.Tests,
  TaskGroup.Tests,
  AsyncStress.Tests,
  Pool.Tests,
  Uri.Tests,
  TlsProvider.Tests,
  HttpClient.Tests,
  TcpDial.Tests,
  WebSocketServer.Tests,
  WebSocketClient.Tests,
  Smtp.Tests,
  Pop3.Tests,
  Imap.Tests,
  Ftp.Tests,
  Nntp.Tests,
  Regex.Tests,
  IOFiles.Tests,
  IOChannels.Tests,
  FileSystem.Tests,
  IOProcess.Tests,
  IOWatch.Tests,
  ClassicPascalTypes.Tests,
  SysUtils.Tests,
  Math.Tests,
  Numerics.FloatText.Tests,
  Aes.Tests,
  Xts.Tests,
  Gcm.Tests,
  BigInt.Tests,
  Rsa.Tests,
  Ed25519.Tests,
  Ecdsa.Tests,
  Tls13.KeySchedule.Tests,
  Tls13.Record.Tests,
  Tls13.Client.Tests,
  Tls13.Client.Interop.Tests,
  NetTls.Blaise.Tests,
  ChaCha.Tests,
  X25519.Tests,
  PrivateKey.Tests,
  Tls13.Server.Tests,
  Tls13.Server.Interop.Tests;

implementation

end.
