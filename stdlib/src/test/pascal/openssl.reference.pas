{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ OpenSSL.Reference - libcrypto's HMAC, PBKDF2 and HKDF, for the tests to
  check the pure-Blaise Security.Crypto and Security.Kdf against on random
  inputs.  Test code only: no stdlib unit may depend on OpenSSL.

  libcrypto is opened at run time (dlopen; LoadLibraryA on Windows) from the
  places Net.Tls.Provider looks, so a host without OpenSSL 3 still builds
  and runs the tests, which then skip: check OpenSSLAvailable first.

  Digest names are OpenSSL's: 'SHA1', 'SHA256', 'SHA512'. }

unit OpenSSL.Reference;

interface

{ True once libcrypto is open and every routine below is bound; tries once. }
function OpenSSLAvailable: Boolean;

{ HMAC(EVP_get_digestbyname(ADigest), AKey, AData), raw bytes. }
function OsslHmac(const ADigest, AKey, AData: string): string;

{ PKCS5_PBKDF2_HMAC: AKeyLength bytes. }
function OsslPbkdf2(const ADigest, APassword, ASalt: string;
  AIterations, AKeyLength: Int): string;

{ The HKDF EVP_KDF in extract-and-expand mode: ALength bytes.  An empty
  ASalt is not passed, so OpenSSL uses HashLen zeros. }
function OsslHkdf(const ADigest, ASalt, AIkm, AInfo: string; ALength: Int): string;

implementation

uses
  SysUtils;

{$IFDEF WINDOWS}
function c_LoadLibraryA(AName: PChar): Pointer;
  external 'kernel32' name 'LoadLibraryA';
function c_GetProcAddress(AModule: Pointer; AName: PChar): Pointer;
  external 'kernel32' name 'GetProcAddress';
{$ELSE}
function c_dlopen(APath: PChar; AMode: Int32): Pointer;
  external 'dl' name 'dlopen';
function c_dlsym(AHandle: Pointer; AName: PChar): Pointer;
  external 'dl' name 'dlsym';
{$ENDIF}

const
  RTLD_NOW = 2;
{$IFDEF WINDOWS}
  CryptoNames: array[0..0] of string = ('libcrypto-3-x64.dll');
{$ELSE}
{$IFDEF DARWIN}
  CryptoNames: array[0..6] of string = (
    '/opt/homebrew/opt/openssl@3/lib/libcrypto.3.dylib',
    '/usr/local/opt/openssl@3/lib/libcrypto.3.dylib',
    '/opt/local/lib/libcrypto.3.dylib',
    '/opt/homebrew/lib/libcrypto.3.dylib',
    '/usr/local/lib/libcrypto.3.dylib',
    '/opt/homebrew/opt/openssl@4/lib/libcrypto.4.dylib',
    '/usr/local/opt/openssl@4/lib/libcrypto.4.dylib');
{$ELSE}
{$IFDEF FREEBSD}
  CryptoNames: array[0..2] of string = ('libcrypto.so.30', '/usr/local/lib/libcrypto.so.3', 'libcrypto.so');
{$ELSE}
  CryptoNames: array[0..1] of string = ('libcrypto.so.3', 'libcrypto.so');
{$ENDIF}
{$ENDIF}
{$ENDIF}

  OSSL_PARAM_UTF8_STRING = 4;
  OSSL_PARAM_OCTET_STRING = 5;

type
  { C int results are bound as Int64 and narrowed by the caller: a call
    through a procedural variable does not widen a narrow result on arm64
    (see Net.Tls.Provider). }
  TFnGetDigest = function(AName: PChar): Pointer; cdecl;
  TFnHmac = function(AMd: Pointer; AKey: Pointer; AKeyLen: Int32;
    AData: Pointer; ADataLen: UInt64; AOut: Pointer; AOutLen: Pointer): Pointer; cdecl;
  TFnPbkdf2 = function(APass: Pointer; APassLen: Int32; ASalt: Pointer;
    ASaltLen: Int32; AIter: Int32; AMd: Pointer; AKeyLen: Int32;
    AOut: Pointer): Int64; cdecl;
  TFnKdfFetch = function(ALibCtx: Pointer; AName: PChar; AProps: PChar): Pointer; cdecl;
  TFnKdfCtxNew = function(AKdf: Pointer): Pointer; cdecl;
  TFnKdfDerive = function(ACtx: Pointer; AOut: Pointer; AOutLen: UInt64;
    AParams: Pointer): Int64; cdecl;
  TProcPtr = procedure(APtr: Pointer); cdecl;

  { struct ossl_param_st }
  TOsslParam = record
    Key: PChar;
    DataType: UInt32;
    Data: Pointer;
    DataSize: UInt64;
    ReturnSize: UInt64;
  end;

var
  GTried, GLoaded: Boolean;
  c_EVP_get_digestbyname: TFnGetDigest;
  c_HMAC: TFnHmac;
  r_PKCS5_PBKDF2_HMAC: TFnPbkdf2;
  c_EVP_KDF_fetch: TFnKdfFetch;
  c_EVP_KDF_CTX_new: TFnKdfCtxNew;
  r_EVP_KDF_derive: TFnKdfDerive;
  c_EVP_KDF_CTX_free: TProcPtr;
  c_EVP_KDF_free: TProcPtr;

function OpenLibrary(const AName: string): Pointer;
begin
  {$IFDEF WINDOWS}
  Result := c_LoadLibraryA(PChar(AName));
  {$ELSE}
  Result := c_dlopen(PChar(AName), RTLD_NOW);
  {$ENDIF}
end;

function LibrarySymbol(AHandle: Pointer; const AName: string): Pointer;
begin
  {$IFDEF WINDOWS}
  Result := c_GetProcAddress(AHandle, PChar(AName));
  {$ELSE}
  Result := c_dlsym(AHandle, PChar(AName));
  {$ENDIF}
end;

function OpenSSLAvailable: Boolean;
var
  H: Pointer;
  P: array[0..7] of Pointer;
  I, K: Int;
const
  Names: array[0..7] of string = ('EVP_get_digestbyname', 'HMAC',
    'PKCS5_PBKDF2_HMAC', 'EVP_KDF_fetch', 'EVP_KDF_CTX_new',
    'EVP_KDF_derive', 'EVP_KDF_CTX_free', 'EVP_KDF_free');
begin
  if not GTried then
  begin
    GTried := True;
    for I := 0 to High(CryptoNames) do
    begin
      H := OpenLibrary(CryptoNames[I]);
      if H = nil then
        Continue;
      K := 0;
      while (K <= High(Names)) do
      begin
        P[K] := LibrarySymbol(H, Names[K]);
        if P[K] = nil then
          Break;
        K := K + 1;
      end;
      if K <= High(Names) then
        Continue;
      c_EVP_get_digestbyname := TFnGetDigest(P[0]);
      c_HMAC := TFnHmac(P[1]);
      r_PKCS5_PBKDF2_HMAC := TFnPbkdf2(P[2]);
      c_EVP_KDF_fetch := TFnKdfFetch(P[3]);
      c_EVP_KDF_CTX_new := TFnKdfCtxNew(P[4]);
      r_EVP_KDF_derive := TFnKdfDerive(P[5]);
      c_EVP_KDF_CTX_free := TProcPtr(P[6]);
      c_EVP_KDF_free := TProcPtr(P[7]);
      GLoaded := True;
      Break;
    end;
  end;
  Result := GLoaded;
end;

var
  { a non-nil address for an empty input: OpenSSL may reject a nil
    pointer even with a zero length }
  GEmpty: array[0..0] of Byte;

function DataPtr(const S: string): Pointer;
begin
  if Length(S) = 0 then
    Result := @GEmpty[0]
  else
    Result := Pointer(S);
end;

function Digest(const AName: string): Pointer;
begin
  Result := c_EVP_get_digestbyname(PChar(AName));
  if Result = nil then
    raise Exception.Create('OpenSSL has no digest ' + AName);
end;

function OsslHmac(const ADigest, AKey, AData: string): string;
var
  Buf: array[0..63] of Byte;
  OutLen: UInt32;
  I: Int;
begin
  OutLen := 0;
  if c_HMAC(Digest(ADigest), DataPtr(AKey), Int32(Length(AKey)),
     DataPtr(AData), UInt64(Length(AData)), @Buf[0], @OutLen) = nil then
    raise Exception.Create('OpenSSL HMAC failed');
  SetLength(Result, OutLen);
  for I := 0 to Int(OutLen) - 1 do
    Result[I] := Buf[I];
end;

function OsslPbkdf2(const ADigest, APassword, ASalt: string;
  AIterations, AKeyLength: Int): string;
begin
  SetLength(Result, AKeyLength);
  if (r_PKCS5_PBKDF2_HMAC(DataPtr(APassword), Int32(Length(APassword)),
     DataPtr(ASalt), Int32(Length(ASalt)), Int32(AIterations),
     Digest(ADigest), Int32(AKeyLength), Pointer(Result)) and $FFFFFFFF) <> 1 then
    raise Exception.Create('OpenSSL PKCS5_PBKDF2_HMAC failed');
end;

procedure SetParam(var AParam: TOsslParam; AKey: PChar; AType: UInt32;
  AData: Pointer; ASize: Int);
begin
  AParam.Key := AKey;
  AParam.DataType := AType;
  AParam.Data := AData;
  AParam.DataSize := UInt64(ASize);
  { OSSL_PARAM_UNMODIFIED }
  AParam.ReturnSize := $FFFFFFFFFFFFFFFF;
end;

function OsslHkdf(const ADigest, ASalt, AIkm, AInfo: string; ALength: Int): string;
var
  Params: array[0..4] of TOsslParam;
  N: Int;
  Kdf, Ctx: Pointer;
  Md: string;
begin
  Md := ADigest;
  N := 0;
  SetParam(Params[N], PChar('digest'), OSSL_PARAM_UTF8_STRING, PChar(Md), Length(Md));
  N := N + 1;
  SetParam(Params[N], PChar('key'), OSSL_PARAM_OCTET_STRING, DataPtr(AIkm), Length(AIkm));
  N := N + 1;
  if Length(ASalt) > 0 then
  begin
    SetParam(Params[N], PChar('salt'), OSSL_PARAM_OCTET_STRING, Pointer(ASalt), Length(ASalt));
    N := N + 1;
  end;
  SetParam(Params[N], PChar('info'), OSSL_PARAM_OCTET_STRING, DataPtr(AInfo), Length(AInfo));
  N := N + 1;
  SetParam(Params[N], nil, 0, nil, 0);
  Params[N].ReturnSize := 0;
  Kdf := c_EVP_KDF_fetch(nil, PChar('HKDF'), nil);
  if Kdf = nil then
    raise Exception.Create('OpenSSL has no HKDF');
  Ctx := c_EVP_KDF_CTX_new(Kdf);
  try
    SetLength(Result, ALength);
    if (r_EVP_KDF_derive(Ctx, Pointer(Result), UInt64(ALength), @Params[0])
       and $FFFFFFFF) <> 1 then
      raise Exception.Create('OpenSSL EVP_KDF_derive (HKDF) failed');
  finally
    c_EVP_KDF_CTX_free(Ctx);
    c_EVP_KDF_free(Kdf);
  end;
end;

end.
