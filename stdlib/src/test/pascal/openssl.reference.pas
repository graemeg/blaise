{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ OpenSSL.Reference - libcrypto's HMAC, PBKDF2, HKDF and EVP ciphers, for
  the tests to check the pure-Blaise Security.Crypto, Security.Kdf,
  Security.Aes, Security.Xts and Security.Gcm against on random inputs.  Test code only: no stdlib unit may depend on OpenSSL.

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

{ True once OpenSSLAvailable is and the EVP cipher routines are bound too. }
function OsslCiphersAvailable: Boolean;

{ The encryption (ADecrypt False) or decryption of AData with the EVP
  cipher named ACipher ('aes-128-ecb', 'aes-256-xts', ...), key AKey and IV
  AIV ('' for none), padding off. }
function OsslCipher(const ACipher, AKey, AIV, AData: string;
  ADecrypt: Boolean): string;

{ AES-GCM encryption (the cipher picked by the key length): the
  ciphertext, with the ATagLen-byte tag in ATag. }
function OsslGcmEncrypt(const AKey, AIV, AAad, APlain: string;
  ATagLen: Int; out ATag: string): string;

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
  TFnNew = function(): Pointer; cdecl;
  TFnCipherInit = function(ACtx, ACipher, AEngine, AKey, AIV: Pointer): Int64; cdecl;
  TFnCipherUpdate = function(ACtx, AOut, AOutLen, AIn: Pointer; AInLen: Int32): Int64; cdecl;
  TFnCipherFinal = function(ACtx, AOut, AOutLen: Pointer): Int64; cdecl;
  TFnCipherCtrl = function(ACtx: Pointer; AType, AArg: Int32; APtr: Pointer): Int64; cdecl;
  TFnCipherPadding = function(ACtx: Pointer; APad: Int32): Int64; cdecl;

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
  { the library OpenSSLAvailable opened, for the cipher routines }
  GHandle: Pointer;
  GCiphersTried, GCiphersLoaded: Boolean;
  c_EVP_CIPHER_CTX_new: TFnNew;
  c_EVP_CIPHER_CTX_free: TProcPtr;
  c_EVP_get_cipherbyname: TFnGetDigest;
  r_EVP_EncryptInit_ex: TFnCipherInit;
  r_EVP_DecryptInit_ex: TFnCipherInit;
  r_EVP_EncryptUpdate: TFnCipherUpdate;
  r_EVP_DecryptUpdate: TFnCipherUpdate;
  r_EVP_EncryptFinal_ex: TFnCipherFinal;
  r_EVP_CIPHER_CTX_ctrl: TFnCipherCtrl;
  r_EVP_CIPHER_CTX_set_padding: TFnCipherPadding;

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
      GHandle := H;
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

function OsslCiphersAvailable: Boolean;
var
  P: array[0..9] of Pointer;
  K: Int;
const
  Names: array[0..9] of string = ('EVP_CIPHER_CTX_new', 'EVP_CIPHER_CTX_free',
    'EVP_get_cipherbyname', 'EVP_EncryptInit_ex', 'EVP_DecryptInit_ex',
    'EVP_EncryptUpdate', 'EVP_DecryptUpdate', 'EVP_EncryptFinal_ex',
    'EVP_CIPHER_CTX_ctrl', 'EVP_CIPHER_CTX_set_padding');
begin
  if not GCiphersTried then
  begin
    GCiphersTried := True;
    if not OpenSSLAvailable() then
      Exit(False);
    for K := 0 to High(Names) do
    begin
      P[K] := LibrarySymbol(GHandle, Names[K]);
      if P[K] = nil then
        Exit(False);
    end;
    c_EVP_CIPHER_CTX_new := TFnNew(P[0]);
    c_EVP_CIPHER_CTX_free := TProcPtr(P[1]);
    c_EVP_get_cipherbyname := TFnGetDigest(P[2]);
    r_EVP_EncryptInit_ex := TFnCipherInit(P[3]);
    r_EVP_DecryptInit_ex := TFnCipherInit(P[4]);
    r_EVP_EncryptUpdate := TFnCipherUpdate(P[5]);
    r_EVP_DecryptUpdate := TFnCipherUpdate(P[6]);
    r_EVP_EncryptFinal_ex := TFnCipherFinal(P[7]);
    r_EVP_CIPHER_CTX_ctrl := TFnCipherCtrl(P[8]);
    r_EVP_CIPHER_CTX_set_padding := TFnCipherPadding(P[9]);
    GCiphersLoaded := True;
  end;
  Result := GCiphersLoaded;
end;

{ A C int result of 1, the EVP success value. }
function EvpOk(R: Int64): Boolean;
begin
  Result := (R and $FFFFFFFF) = 1;
end;

function Cipher(const AName: string): Pointer;
begin
  if not OsslCiphersAvailable() then
    raise Exception.Create('OpenSSL ciphers are not loaded');
  Result := c_EVP_get_cipherbyname(PChar(AName));
  if Result = nil then
    raise Exception.Create('OpenSSL has no cipher ' + AName);
end;

function OsslCipher(const ACipher, AKey, AIV, AData: string;
  ADecrypt: Boolean): string;
var
  Ctx, Cip, IV: Pointer;
  OutLen: Int32;
begin
  Cip := Cipher(ACipher);
  Ctx := c_EVP_CIPHER_CTX_new();
  IV := nil;
  if Length(AIV) > 0 then
    IV := Pointer(AIV);
  SetLength(Result, Length(AData) + 32);
  OutLen := 0;
  try
    if ADecrypt then
    begin
      if not EvpOk(r_EVP_DecryptInit_ex(Ctx, Cip, nil, Pointer(AKey), IV)) then
        raise Exception.Create('EVP_DecryptInit_ex failed');
      r_EVP_CIPHER_CTX_set_padding(Ctx, 0);
      if not EvpOk(r_EVP_DecryptUpdate(Ctx, Pointer(Result), @OutLen,
         DataPtr(AData), Int32(Length(AData)))) then
        raise Exception.Create('EVP_DecryptUpdate failed');
    end
    else
    begin
      if not EvpOk(r_EVP_EncryptInit_ex(Ctx, Cip, nil, Pointer(AKey), IV)) then
        raise Exception.Create('EVP_EncryptInit_ex failed');
      r_EVP_CIPHER_CTX_set_padding(Ctx, 0);
      if not EvpOk(r_EVP_EncryptUpdate(Ctx, Pointer(Result), @OutLen,
         DataPtr(AData), Int32(Length(AData)))) then
        raise Exception.Create('EVP_EncryptUpdate failed');
    end;
  finally
    c_EVP_CIPHER_CTX_free(Ctx);
  end;
  Result := Copy(Result, 0, OutLen);
end;

function OsslGcmEncrypt(const AKey, AIV, AAad, APlain: string;
  ATagLen: Int; out ATag: string): string;
const
  EVP_CTRL_GCM_SET_IVLEN = $9;
  EVP_CTRL_GCM_GET_TAG = $10;
var
  Ctx, Cip: Pointer;
  OutLen, Fin: Int32;
  P: ^Byte;
begin
  Cip := Cipher('aes-' + IntToStr(Length(AKey) * 8) + '-gcm');
  Ctx := c_EVP_CIPHER_CTX_new();
  SetLength(Result, Length(APlain) + 16);
  SetLength(ATag, ATagLen);
  OutLen := 0;
  Fin := 0;
  try
    if not EvpOk(r_EVP_EncryptInit_ex(Ctx, Cip, nil, nil, nil)) then
      raise Exception.Create('EVP_EncryptInit_ex failed');
    if not EvpOk(r_EVP_CIPHER_CTX_ctrl(Ctx, EVP_CTRL_GCM_SET_IVLEN,
       Int32(Length(AIV)), nil)) then
      raise Exception.Create('EVP_CTRL_GCM_SET_IVLEN failed');
    if not EvpOk(r_EVP_EncryptInit_ex(Ctx, nil, nil, Pointer(AKey), Pointer(AIV))) then
      raise Exception.Create('EVP_EncryptInit_ex (key) failed');
    if Length(AAad) > 0 then
      if not EvpOk(r_EVP_EncryptUpdate(Ctx, nil, @OutLen, Pointer(AAad),
         Int32(Length(AAad)))) then
        raise Exception.Create('EVP_EncryptUpdate (AAD) failed');
    OutLen := 0;
    if Length(APlain) > 0 then
      if not EvpOk(r_EVP_EncryptUpdate(Ctx, Pointer(Result), @OutLen,
         Pointer(APlain), Int32(Length(APlain)))) then
        raise Exception.Create('EVP_EncryptUpdate failed');
    P := Pointer(Result);
    if not EvpOk(r_EVP_EncryptFinal_ex(Ctx, P + OutLen, @Fin)) then
      raise Exception.Create('EVP_EncryptFinal_ex failed');
    if not EvpOk(r_EVP_CIPHER_CTX_ctrl(Ctx, EVP_CTRL_GCM_GET_TAG,
       Int32(ATagLen), Pointer(ATag))) then
      raise Exception.Create('EVP_CTRL_GCM_GET_TAG failed');
  finally
    c_EVP_CIPHER_CTX_free(Ctx);
  end;
  Result := Copy(Result, 0, OutLen + Fin);
end;

end.
