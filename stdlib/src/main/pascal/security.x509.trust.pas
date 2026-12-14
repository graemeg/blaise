{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X509.Trust - trust anchors: the root certificates a chain must
  end at.  TTrustStore is the port the validator (Security.X509.Verify)
  asks for anchors; it holds certificates in memory, indexed by subject,
  and loads them from PEM text, DER, files and directories:

    Store := TPemBundleTrustStore.Create(ReadFile('my-roots.pem'));
    Store := LoadSystemTrustStore();      // Security.X509.Trust.System

  The per-OS loaders (Security.X509.Trust.Linux, .FreeBSD, .MacOS and
  .Windows) fill a TTrustStore from where each system keeps its roots;
  Security.X509.Trust.System picks the one for the build target.

  A certificate is an anchor as it is: its own signature is never checked,
  and the same certificate added twice is kept once.  System bundles can
  hold a certificate this parser refuses (an obsolete encoding); the
  loaders skip such a certificate, count it in SkippedCount and go on,
  where AddPem on its own (ASkipInvalid False) raises. }

unit Security.X509.Trust;

interface

uses
  SysUtils, Generics.Collections, Security.X509;

type
  ETrustStoreError = class(Exception);

  TTrustStore = class
  private
    FAnchors: TList<TCertificate>;
    FBySubject: TDictionary<string, TList<TCertificate>>;
    FSeen: TDictionary<string, Boolean>;
    FSkipped: Int;
  public
    { Where the certificates came from, for diagnostics. }
    Source: string;
    constructor Create;
    { Adds ACert as an anchor; False if the same certificate is already in. }
    function Add(ACert: TCertificate): Boolean; virtual;
    function AddDer(const ADer: string): Boolean;
    { Adds every certificate in APem; returns how many were new.  With
      ASkipInvalid a certificate that does not parse is counted in
      SkippedCount instead of raising EX509Error. }
    function AddPem(const APem: string; ASkipInvalid: Boolean = False): Int;
    { A PEM bundle or a single DER certificate. }
    function AddFile(const APath: string; ASkipInvalid: Boolean = False): Int;
    { Every regular file (or link to one) in APath holding certificates:
      the OpenSSL hashed-directory layout and plain *.pem/*.crt files.
      Files that hold no certificate are ignored. }
    function AddDirectory(const APath: string; ASkipInvalid: Boolean = True): Int;

    function Count: Int;
    function Anchors: TList<TCertificate>;
    { The anchors whose subject is ACert's issuer, byte for byte.  A new
      list; empty when there are none. }
    function FindIssuers(ACert: TCertificate): TList<TCertificate>; virtual;
    { True when this exact certificate is an anchor. }
    function Contains(ACert: TCertificate): Boolean; virtual;
    property SkippedCount: Int read FSkipped;
  end;

  { A store loaded from PEM text, e.g. a bundled Mozilla CA list: the one
    store that works everywhere, including a freestanding program. }
  TPemBundleTrustStore = class(TTrustStore)
  public
    constructor Create(const APemText: string);
    constructor CreateFromFile(const APath: string);
  end;

implementation

uses
  IO.Files;

function JoinDir(const ADir, AName: string): string;
begin
  if (Length(ADir) > 0) and ((ADir[Length(ADir) - 1] = '/') or (ADir[Length(ADir) - 1] = '\')) then
    Result := ADir + AName
  else
    Result := ADir + '/' + AName;
end;

constructor TTrustStore.Create;
begin
  FAnchors := TList<TCertificate>.Create();
  FBySubject := TDictionary<string, TList<TCertificate>>.Create();
  FSeen := TDictionary<string, Boolean>.Create();
  FSkipped := 0;
  Source := '';
end;

function TTrustStore.Add(ACert: TCertificate): Boolean;
var
  L: TList<TCertificate>;
begin
  if FSeen.ContainsKey(ACert.RawDer) then
    Exit(False);
  FSeen.Add(ACert.RawDer, True);
  FAnchors.Add(ACert);
  if not FBySubject.TryGetValue(ACert.Subject.Der, L) then
  begin
    L := TList<TCertificate>.Create();
    FBySubject.Add(ACert.Subject.Der, L);
  end;
  L.Add(ACert);
  Result := True;
end;

function TTrustStore.AddDer(const ADer: string): Boolean;
begin
  Result := Self.Add(ParseCertificate(ADer));
end;

function TTrustStore.AddPem(const APem: string; ASkipInvalid: Boolean): Int;
var
  Blocks: TList<string>;
  I: Int;
  C: TCertificate;
begin
  Result := 0;
  Blocks := PemCertificateBlocks(APem);
  for I := 0 to Blocks.Count - 1 do
  begin
    C := nil;
    try
      C := ParseCertificate(Blocks[I]);
    except
      on E: EX509Error do
      begin
        if not ASkipInvalid then
          raise EX509Error.Create(E.Message);
        FSkipped := FSkipped + 1;
      end;
    end;
    if (C <> nil) and Self.Add(C) then
      Result := Result + 1;
  end;
end;

function TTrustStore.AddFile(const APath: string; ASkipInvalid: Boolean): Int;
var
  Data: string;
begin
  if not FileExists(APath) then
    raise ETrustStoreError.Create('trust store: no file ' + APath);
  Data := ReadFile(APath);
  if (Length(Data) > 0) and (Byte(Data[0]) = $30) then
  begin
    Result := 0;
    try
      if Self.AddDer(Data) then
        Result := 1;
    except
      on E: EX509Error do
      begin
        if not ASkipInvalid then
          raise EX509Error.Create(E.Message);
        FSkipped := FSkipped + 1;
      end;
    end;
  end
  else
    Result := Self.AddPem(Data, ASkipInvalid);
end;

function TTrustStore.AddDirectory(const APath: string; ASkipInvalid: Boolean): Int;
var
  Entries: TList<TDirEntry>;
  I: Int;
  Full: string;
begin
  Result := 0;
  if not DirectoryExists(APath) then
    raise ETrustStoreError.Create('trust store: no directory ' + APath);
  Entries := ListDirectory(APath);
  for I := 0 to Entries.Count - 1 do
  begin
    Full := JoinDir(APath, Entries[I].Name);
    if GetFileKind(Full, True) <> fkFile then
      Continue;
    try
      Result := Result + Self.AddFile(Full, ASkipInvalid);
    except
      on E: EX509Error do
      begin
        if not ASkipInvalid then
          raise EX509Error.Create(E.Message);
        FSkipped := FSkipped + 1;
      end;
      on E: EInOutError do
        FSkipped := FSkipped + 1;
    end;
  end;
end;

function TTrustStore.Count: Int;
begin
  Result := FAnchors.Count;
end;

function TTrustStore.Anchors: TList<TCertificate>;
begin
  Result := FAnchors;
end;

function TTrustStore.FindIssuers(ACert: TCertificate): TList<TCertificate>;
var
  L: TList<TCertificate>;
  I: Int;
begin
  Result := TList<TCertificate>.Create();
  if FBySubject.TryGetValue(ACert.Issuer.Der, L) then
    for I := 0 to L.Count - 1 do
      Result.Add(L[I]);
end;

function TTrustStore.Contains(ACert: TCertificate): Boolean;
begin
  Result := FSeen.ContainsKey(ACert.RawDer);
end;

constructor TPemBundleTrustStore.Create(const APemText: string);
begin
  inherited Create();
  Self.AddPem(APemText, False);
  Source := 'PEM bundle';
end;

constructor TPemBundleTrustStore.CreateFromFile(const APath: string);
begin
  inherited Create();
  Self.AddFile(APath, False);
  Source := APath;
end;

end.
