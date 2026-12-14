{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ OpenSSL.Reference - libcrypto's digests, HMAC, PBKDF2, HKDF, TLS 1.3 KDF,
  EVP ciphers and MACs, X25519, BN arithmetic and EVP_PKEY signing, for the
  tests to check the pure-Blaise Security.Crypto, Security.Kdf, Security.Aes,
  Security.Xts, Security.Gcm, Security.ChaCha, Security.Tls13.KeySchedule,
  Security.X25519, Security.BigInt, Security.Rsa, Security.Ed25519 and
  Security.Ecdsa against on random inputs.
  Test code only: no stdlib unit may depend on OpenSSL.

  libcrypto is opened at run time (dlopen; LoadLibraryA on Windows) from the
  places Net.Tls.Provider looks, so a host without OpenSSL 3 still builds
  and runs the tests, which then skip: check OpenSSLAvailable first.

  Digest names are OpenSSL's: 'SHA1', 'SHA256', 'SHA384', 'SHA512'. }

unit OpenSSL.Reference;

interface

{ True once libcrypto is open and every routine below is bound; tries once. }
function OpenSSLAvailable: Boolean;

{ HMAC(EVP_get_digestbyname(ADigest), AKey, AData), raw bytes. }
function OsslHmac(const ADigest, AKey, AData: string): string;

{ EVP_Digest with EVP_get_digestbyname(ADigest): the raw digest of AData. }
function OsslDigest(const ADigest, AData: string): string;

{ PKCS5_PBKDF2_HMAC: AKeyLength bytes. }
function OsslPbkdf2(const ADigest, APassword, ASalt: string;
  AIterations, AKeyLength: Int): string;

{ The HKDF EVP_KDF in extract-and-expand mode: ALength bytes.  An empty
  ASalt is not passed, so OpenSSL uses HashLen zeros. }
function OsslHkdf(const ADigest, ASalt, AIkm, AInfo: string; ALength: Int): string;

{ The TLS13-KDF EVP_KDF in EXPAND_ONLY mode: HKDF-Expand-Label (RFC 8446
  section 7.1) of ASecret with the label 'tls13 ' + ALabel and the context
  AContext, ALength bytes. }
function OsslTls13ExpandLabel(const ADigest, ASecret, ALabel, AContext: string;
  ALength: Int): string;

{ The address of libcrypto's AName once OpenSSLAvailable is True; nil when
  it does not export it.  For test units that bind further routines. }
function OsslSymbol(const AName: string): Pointer;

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

{ True once OpenSSLAvailable is and the BN and EVP_PKEY routines below are
  bound too. }
function OsslPkeyAvailable: Boolean;

{ Big-endian unsigned arithmetic through BN: ABase^AExp mod AMod, A * B mod
  AMod, A^-1 mod AMod and A mod AMod, each as Length(AMod) bytes. }
function OsslModExp(const ABase, AExp, AMod: string): string;
function OsslModMul(const A, B, AMod: string): string;
function OsslModInverse(const A, AMod: string): string;
function OsslMod(const A, AMod: string): string;

{ A fresh key pair (an EVP_PKEY): AType 'RSA' with AParam the modulus bits
  ('2048'), 'EC' with AParam the group ('P-256', 'P-384'), or 'ED25519'
  with AParam ''.  Free it with OsslFreeKey. }
function OsslGenerateKey(const AType, AParam: string): Pointer;
procedure OsslFreeKey(AKey: Pointer);

{ The public half of a key: an RSA modulus and exponent (big-endian), an EC
  point as SEC1 uncompressed bytes, or the raw 32-byte Ed25519 key. }
procedure OsslRsaPublicKey(AKey: Pointer; out AModulus, AExponent: string);
function OsslEcPublicKey(AKey: Pointer): string;
function OsslRawPublicKey(AKey: Pointer): string;
{ The raw private key of an Ed25519 key (its 32-byte seed). }
function OsslRawPrivateKey(AKey: Pointer): string;
{ A big-number parameter of a key, big-endian without leading zeros:
  'd', 'rsa-factor1', 'rsa-exponent1', 'rsa-coefficient1', 'priv' ... }
function OsslBnParam(AKey: Pointer; const AName: string): string;

{ EVP_DigestVerify of ASignature over AMessage with AKey, as OsslSign
  signs. }
function OsslVerify(AKey: Pointer; const ADigest, AMessage, ASignature: string;
  APss: Boolean; ASaltLen: Int): Boolean;

{ EVP_DigestSign of AMessage with AKey and the digest ADigest ('' for
  Ed25519).  APss selects RSA-PSS with ASaltLen bytes of salt (OpenSSL's -1
  is the digest length); ECDSA signatures come back DER-encoded. }
function OsslSign(AKey: Pointer; const ADigest, AMessage: string;
  APss: Boolean; ASaltLen: Int): string;

{ AEAD encryption with the EVP cipher named ACipher ('aes-128-gcm',
  'chacha20-poly1305', ...): the ciphertext, with the ATagLen-byte tag in
  ATag. }
function OsslAeadEncrypt(const ACipher, AKey, AIV, AAad, APlain: string;
  ATagLen: Int; out ATag: string): string;

{ True once OpenSSLAvailable is and the EVP_PKEY routines for X25519 are
  bound too. }
function OsslX25519Available: Boolean;

{ The X25519 public key of the 32-byte private key APrivate
  (EVP_PKEY_new_raw_private_key, EVP_PKEY_get_raw_public_key). }
function OsslX25519PublicKey(const APrivate: string): string;

{ The X25519 shared secret of APrivate and the peer's APeerPublic
  (EVP_PKEY_derive); OpenSSL refuses an all-zero result. }
function OsslX25519Derive(const APrivate, APeerPublic: string): string;

{ True once OpenSSLAvailable is and the EVP_MAC routines are bound too. }
function OsslMacAvailable: Boolean;

{ The EVP_MAC named AMac ('POLY1305', ...) of AData under AKey. }
function OsslMac(const AMac, AKey, AData: string): string;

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

type
  TFnDigest = function(AData: Pointer; ACount: UInt64; AMd: Pointer;
    ASize: Pointer; AType: Pointer; AImpl: Pointer): Int64; cdecl;

var
  r_EVP_Digest: TFnDigest;

function OsslDigest(const ADigest, AData: string): string;
var
  Buf: array[0..63] of Byte;
  OutLen: UInt32;
  P: Pointer;
  I: Int;
begin
  if r_EVP_Digest = nil then
  begin
    P := LibrarySymbol(GHandle, 'EVP_Digest');
    if P = nil then
      raise Exception.Create('OpenSSL has no EVP_Digest');
    r_EVP_Digest := TFnDigest(P);
  end;
  OutLen := 0;
  if (r_EVP_Digest(DataPtr(AData), UInt64(Length(AData)), @Buf[0], @OutLen,
     Digest(ADigest), nil) and $FFFFFFFF) <> 1 then
    raise Exception.Create('OpenSSL EVP_Digest failed');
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

function OsslTls13ExpandLabel(const ADigest, ASecret, ALabel, AContext: string;
  ALength: Int): string;
var
  Params: array[0..6] of TOsslParam;
  Kdf, Ctx: Pointer;
  Md, Mode, Prefix: string;
begin
  Md := ADigest;
  Mode := 'EXPAND_ONLY';
  Prefix := 'tls13 ';
  SetParam(Params[0], PChar('mode'), OSSL_PARAM_UTF8_STRING, PChar(Mode), Length(Mode));
  SetParam(Params[1], PChar('digest'), OSSL_PARAM_UTF8_STRING, PChar(Md), Length(Md));
  SetParam(Params[2], PChar('key'), OSSL_PARAM_OCTET_STRING, DataPtr(ASecret), Length(ASecret));
  SetParam(Params[3], PChar('prefix'), OSSL_PARAM_OCTET_STRING, Pointer(Prefix), Length(Prefix));
  SetParam(Params[4], PChar('label'), OSSL_PARAM_OCTET_STRING, DataPtr(ALabel), Length(ALabel));
  SetParam(Params[5], PChar('data'), OSSL_PARAM_OCTET_STRING, DataPtr(AContext), Length(AContext));
  SetParam(Params[6], nil, 0, nil, 0);
  Params[6].ReturnSize := 0;
  Kdf := c_EVP_KDF_fetch(nil, PChar('TLS13-KDF'), nil);
  if Kdf = nil then
    raise Exception.Create('OpenSSL has no TLS13-KDF');
  Ctx := c_EVP_KDF_CTX_new(Kdf);
  try
    SetLength(Result, ALength);
    if (r_EVP_KDF_derive(Ctx, Pointer(Result), UInt64(ALength), @Params[0])
       and $FFFFFFFF) <> 1 then
      raise Exception.Create('OpenSSL EVP_KDF_derive (TLS13-KDF) failed');
  finally
    c_EVP_KDF_CTX_free(Ctx);
    c_EVP_KDF_free(Kdf);
  end;
end;

function OsslSymbol(const AName: string): Pointer;
begin
  Result := nil;
  if OpenSSLAvailable() then
    Result := LibrarySymbol(GHandle, AName);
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
begin
  Result := OsslAeadEncrypt('aes-' + IntToStr(Length(AKey) * 8) + '-gcm', AKey,
    AIV, AAad, APlain, ATagLen, ATag);
end;

function OsslAeadEncrypt(const ACipher, AKey, AIV, AAad, APlain: string;
  ATagLen: Int; out ATag: string): string;
const
  EVP_CTRL_GCM_SET_IVLEN = $9;
  EVP_CTRL_GCM_GET_TAG = $10;
var
  Ctx, Cip: Pointer;
  OutLen, Fin: Int32;
  P: ^Byte;
begin
  Cip := Cipher(ACipher);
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
      raise Exception.Create('EVP_CTRL_AEAD_SET_IVLEN failed');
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
      raise Exception.Create('EVP_CTRL_AEAD_GET_TAG failed');
  finally
    c_EVP_CIPHER_CTX_free(Ctx);
  end;
  Result := Copy(Result, 0, OutLen + Fin);
end;


type
  TFnMacFetch = function(ALibCtx: Pointer; AName: PChar; AProps: PChar): Pointer; cdecl;
  TFnMacInit = function(ACtx, AKey: Pointer; AKeyLen: UInt64; AParams: Pointer): Int64; cdecl;
  TFnMacUpdate = function(ACtx, AData: Pointer; ALen: UInt64): Int64; cdecl;
  TFnMacFinal = function(ACtx, AOut, AOutLen: Pointer; AOutSize: UInt64): Int64; cdecl;

var
  GMacTried, GMacLoaded: Boolean;
  c_EVP_MAC_fetch: TFnMacFetch;
  c_EVP_MAC_CTX_new: TFnKdfCtxNew;
  r_EVP_MAC_init: TFnMacInit;
  r_EVP_MAC_update: TFnMacUpdate;
  r_EVP_MAC_final: TFnMacFinal;
  c_EVP_MAC_CTX_free: TProcPtr;
  c_EVP_MAC_free: TProcPtr;

function OsslMacAvailable: Boolean;
var
  P: array[0..6] of Pointer;
  K: Int;
const
  Names: array[0..6] of string = ('EVP_MAC_fetch', 'EVP_MAC_CTX_new',
    'EVP_MAC_init', 'EVP_MAC_update', 'EVP_MAC_final', 'EVP_MAC_CTX_free',
    'EVP_MAC_free');
begin
  if not GMacTried then
  begin
    GMacTried := True;
    if not OpenSSLAvailable() then
      Exit(False);
    for K := 0 to High(Names) do
    begin
      P[K] := LibrarySymbol(GHandle, Names[K]);
      if P[K] = nil then
        Exit(False);
    end;
    c_EVP_MAC_fetch := TFnMacFetch(P[0]);
    c_EVP_MAC_CTX_new := TFnKdfCtxNew(P[1]);
    r_EVP_MAC_init := TFnMacInit(P[2]);
    r_EVP_MAC_update := TFnMacUpdate(P[3]);
    r_EVP_MAC_final := TFnMacFinal(P[4]);
    c_EVP_MAC_CTX_free := TProcPtr(P[5]);
    c_EVP_MAC_free := TProcPtr(P[6]);
    GMacLoaded := True;
  end;
  Result := GMacLoaded;
end;

function OsslMac(const AMac, AKey, AData: string): string;
var
  Mac, Ctx: Pointer;
  Buf: array[0..63] of Byte;
  OutLen: UInt64;
  I: Int;
begin
  if not OsslMacAvailable() then
    raise Exception.Create('OpenSSL EVP_MAC is not loaded');
  Mac := c_EVP_MAC_fetch(nil, PChar(AMac), nil);
  if Mac = nil then
    raise Exception.Create('OpenSSL has no MAC ' + AMac);
  Ctx := c_EVP_MAC_CTX_new(Mac);
  OutLen := 0;
  try
    if not EvpOk(r_EVP_MAC_init(Ctx, DataPtr(AKey), UInt64(Length(AKey)), nil)) then
      raise Exception.Create('EVP_MAC_init failed');
    if not EvpOk(r_EVP_MAC_update(Ctx, DataPtr(AData), UInt64(Length(AData)))) then
      raise Exception.Create('EVP_MAC_update failed');
    if not EvpOk(r_EVP_MAC_final(Ctx, @Buf[0], @OutLen, 64)) then
      raise Exception.Create('EVP_MAC_final failed');
  finally
    c_EVP_MAC_CTX_free(Ctx);
    c_EVP_MAC_free(Mac);
  end;
  SetLength(Result, OutLen);
  for I := 0 to Int(OutLen) - 1 do
    Result[I] := Buf[I];
end;

const
  NID_X25519 = 1034;

type
  TFnNewRawKey = function(AType: Int32; AEngine, AKey: Pointer; ALen: UInt64): Pointer; cdecl;
  TFnGetRawKey = function(APkey, AOut, ALen: Pointer): Int64; cdecl;
  TFnPkeyCtxNew = function(APkey, AEngine: Pointer): Pointer; cdecl;
  TFnPkeyCtx = function(ACtx: Pointer): Int64; cdecl;
  TFnPkeySetPeer = function(ACtx, APeer: Pointer): Int64; cdecl;
  TFnPkeyDerive = function(ACtx, AOut, ALen: Pointer): Int64; cdecl;

var
  GX25519Tried, GX25519Loaded: Boolean;
  c_x_EVP_PKEY_new_raw_private_key: TFnNewRawKey;
  c_x_EVP_PKEY_new_raw_public_key: TFnNewRawKey;
  r_x_EVP_PKEY_get_raw_public_key: TFnGetRawKey;
  c_x_EVP_PKEY_CTX_new: TFnPkeyCtxNew;
  r_x_EVP_PKEY_derive_init: TFnPkeyCtx;
  r_x_EVP_PKEY_derive_set_peer: TFnPkeySetPeer;
  r_x_EVP_PKEY_derive: TFnPkeyDerive;
  c_x_EVP_PKEY_CTX_free: TProcPtr;
  c_x_EVP_PKEY_free: TProcPtr;

function OsslX25519Available: Boolean;
var
  P: array[0..8] of Pointer;
  K: Int;
const
  Names: array[0..8] of string = ('EVP_PKEY_new_raw_private_key',
    'EVP_PKEY_new_raw_public_key', 'EVP_PKEY_get_raw_public_key',
    'EVP_PKEY_CTX_new', 'EVP_PKEY_derive_init', 'EVP_PKEY_derive_set_peer',
    'EVP_PKEY_derive', 'EVP_PKEY_CTX_free', 'EVP_PKEY_free');
begin
  if not GX25519Tried then
  begin
    GX25519Tried := True;
    if not OpenSSLAvailable() then
      Exit(False);
    for K := 0 to High(Names) do
    begin
      P[K] := LibrarySymbol(GHandle, Names[K]);
      if P[K] = nil then
        Exit(False);
    end;
    c_x_EVP_PKEY_new_raw_private_key := TFnNewRawKey(P[0]);
    c_x_EVP_PKEY_new_raw_public_key := TFnNewRawKey(P[1]);
    r_x_EVP_PKEY_get_raw_public_key := TFnGetRawKey(P[2]);
    c_x_EVP_PKEY_CTX_new := TFnPkeyCtxNew(P[3]);
    r_x_EVP_PKEY_derive_init := TFnPkeyCtx(P[4]);
    r_x_EVP_PKEY_derive_set_peer := TFnPkeySetPeer(P[5]);
    r_x_EVP_PKEY_derive := TFnPkeyDerive(P[6]);
    c_x_EVP_PKEY_CTX_free := TProcPtr(P[7]);
    c_x_EVP_PKEY_free := TProcPtr(P[8]);
    GX25519Loaded := True;
  end;
  Result := GX25519Loaded;
end;

function OsslX25519PublicKey(const APrivate: string): string;
var
  Key: Pointer;
  Len: UInt64;
begin
  if not OsslX25519Available() then
    raise Exception.Create('OpenSSL EVP_PKEY is not loaded');
  Key := c_x_EVP_PKEY_new_raw_private_key(NID_X25519, nil, Pointer(APrivate), 32);
  if Key = nil then
    raise Exception.Create('EVP_PKEY_new_raw_private_key failed');
  try
    SetLength(Result, 32);
    Len := 32;
    if not EvpOk(r_x_EVP_PKEY_get_raw_public_key(Key, Pointer(Result), @Len)) then
      raise Exception.Create('EVP_PKEY_get_raw_public_key failed');
  finally
    c_x_EVP_PKEY_free(Key);
  end;
end;

function OsslX25519Derive(const APrivate, APeerPublic: string): string;
var
  Key, Peer, Ctx: Pointer;
  Len: UInt64;
begin
  if not OsslX25519Available() then
    raise Exception.Create('OpenSSL EVP_PKEY is not loaded');
  Key := c_x_EVP_PKEY_new_raw_private_key(NID_X25519, nil, Pointer(APrivate), 32);
  Peer := c_x_EVP_PKEY_new_raw_public_key(NID_X25519, nil, Pointer(APeerPublic), 32);
  if (Key = nil) or (Peer = nil) then
    raise Exception.Create('EVP_PKEY_new_raw_*_key failed');
  Ctx := c_x_EVP_PKEY_CTX_new(Key, nil);
  try
    if not EvpOk(r_x_EVP_PKEY_derive_init(Ctx)) then
      raise Exception.Create('EVP_PKEY_derive_init failed');
    if not EvpOk(r_x_EVP_PKEY_derive_set_peer(Ctx, Peer)) then
      raise Exception.Create('EVP_PKEY_derive_set_peer failed');
    SetLength(Result, 32);
    Len := 32;
    if not EvpOk(r_x_EVP_PKEY_derive(Ctx, Pointer(Result), @Len)) then
      raise Exception.Create('EVP_PKEY_derive failed');
  finally
    c_x_EVP_PKEY_CTX_free(Ctx);
    c_x_EVP_PKEY_free(Peer);
    c_x_EVP_PKEY_free(Key);
  end;
end;

{ ---- BN and EVP_PKEY ---------------------------------------------------- }

type
  TFnBinToBn = function(AData: Pointer; ALen: Int32; ARet: Pointer): Pointer; cdecl;
  TFnBnToBinPad = function(ABn, AOut: Pointer; ALen: Int32): Int64; cdecl;
  TFnBnModExp = function(R, A, P, M, ACtx: Pointer): Int64; cdecl;
  TFnBnModInv = function(R, A, M, ACtx: Pointer): Pointer; cdecl;
  TFnBnNnMod = function(R, A, M, ACtx: Pointer): Int64; cdecl;
  TFnBnNumBits = function(ABn: Pointer): Int64; cdecl;
  TFnPkeyCtxFromName = function(ALibCtx: Pointer; AName, AProps: PChar): Pointer; cdecl;
  TFnPtrInt = function(APtr: Pointer): Int64; cdecl;
  TFnCtxSetInt = function(ACtx: Pointer; AValue: Int32): Int64; cdecl;
  TFnCtxSetStr = function(ACtx: Pointer; AValue: PChar): Int64; cdecl;
  TFnPkeyGenerate = function(ACtx: Pointer; AOut: Pointer): Int64; cdecl;
  TFnGetBnParam = function(AKey: Pointer; AName: PChar; AOut: Pointer): Int64; cdecl;
  TFnGetOctetParam = function(AKey: Pointer; AName: PChar; ABuf: Pointer;
    ALen: UInt64; AOutLen: Pointer): Int64; cdecl;
  TFnRawPub = function(AKey, ABuf, ALen: Pointer): Int64; cdecl;
  TFnDigestSignInit = function(AMdCtx, APctx, AMd, AEngine, AKey: Pointer): Int64; cdecl;
  TFnDigestSign = function(AMdCtx, ASig, ASigLen, ATbs: Pointer; ATbsLen: UInt64): Int64; cdecl;
  TFnDigestVerify = function(AMdCtx, ASig: Pointer; ASigLen: UInt64; ATbs: Pointer;
    ATbsLen: UInt64): Int64; cdecl;

var
  GPkeyTried, GPkeyLoaded: Boolean;
  c_BN_new: TFnNew;
  c_BN_free: TProcPtr;
  c_BN_bin2bn: TFnBinToBn;
  r_BN_bn2binpad: TFnBnToBinPad;
  c_BN_CTX_new: TFnNew;
  c_BN_CTX_free: TProcPtr;
  r_BN_mod_exp: TFnBnModExp;
  r_BN_mod_mul: TFnBnModExp;
  c_BN_mod_inverse: TFnBnModInv;
  r_BN_nnmod: TFnBnNnMod;
  r_BN_num_bits: TFnBnNumBits;
  c_EVP_PKEY_CTX_new_from_name: TFnPkeyCtxFromName;
  c_EVP_PKEY_CTX_free: TProcPtr;
  r_EVP_PKEY_keygen_init: TFnPtrInt;
  r_EVP_PKEY_CTX_set_rsa_keygen_bits: TFnCtxSetInt;
  r_EVP_PKEY_CTX_set_group_name: TFnCtxSetStr;
  r_EVP_PKEY_generate: TFnPkeyGenerate;
  c_EVP_PKEY_free: TProcPtr;
  r_EVP_PKEY_get_bn_param: TFnGetBnParam;
  r_EVP_PKEY_get_octet_string_param: TFnGetOctetParam;
  r_EVP_PKEY_get_raw_public_key: TFnRawPub;
  c_EVP_MD_CTX_new: TFnNew;
  c_EVP_MD_CTX_free: TProcPtr;
  r_EVP_DigestSignInit: TFnDigestSignInit;
  r_EVP_DigestSign: TFnDigestSign;
  r_EVP_PKEY_CTX_set_rsa_padding: TFnCtxSetInt;
  r_EVP_PKEY_CTX_set_rsa_pss_saltlen: TFnCtxSetInt;
  r_EVP_PKEY_get_raw_private_key: TFnRawPub;
  r_EVP_DigestVerifyInit: TFnDigestSignInit;
  r_EVP_DigestVerify: TFnDigestVerify;

function OsslPkeyAvailable: Boolean;
var
  P: array[0..30] of Pointer;
  K: Int;
const
  Names: array[0..30] of string = ('BN_new', 'BN_free', 'BN_bin2bn',
    'BN_bn2binpad', 'BN_CTX_new', 'BN_CTX_free', 'BN_mod_exp', 'BN_mod_mul',
    'BN_mod_inverse', 'BN_nnmod', 'BN_num_bits', 'EVP_PKEY_CTX_new_from_name',
    'EVP_PKEY_CTX_free', 'EVP_PKEY_keygen_init',
    'EVP_PKEY_CTX_set_rsa_keygen_bits', 'EVP_PKEY_CTX_set_group_name',
    'EVP_PKEY_generate', 'EVP_PKEY_free', 'EVP_PKEY_get_bn_param',
    'EVP_PKEY_get_octet_string_param', 'EVP_PKEY_get_raw_public_key',
    'EVP_MD_CTX_new', 'EVP_MD_CTX_free', 'EVP_DigestSignInit',
    'EVP_DigestSign', 'EVP_PKEY_CTX_set_rsa_padding',
    'EVP_PKEY_CTX_set_rsa_pss_saltlen', 'EVP_get_digestbyname',
    'EVP_PKEY_get_raw_private_key', 'EVP_DigestVerifyInit', 'EVP_DigestVerify');
begin
  if not GPkeyTried then
  begin
    GPkeyTried := True;
    if not OpenSSLAvailable() then
      Exit(False);
    for K := 0 to High(Names) do
    begin
      P[K] := LibrarySymbol(GHandle, Names[K]);
      if P[K] = nil then
        Exit(False);
    end;
    c_BN_new := TFnNew(P[0]);
    c_BN_free := TProcPtr(P[1]);
    c_BN_bin2bn := TFnBinToBn(P[2]);
    r_BN_bn2binpad := TFnBnToBinPad(P[3]);
    c_BN_CTX_new := TFnNew(P[4]);
    c_BN_CTX_free := TProcPtr(P[5]);
    r_BN_mod_exp := TFnBnModExp(P[6]);
    r_BN_mod_mul := TFnBnModExp(P[7]);
    c_BN_mod_inverse := TFnBnModInv(P[8]);
    r_BN_nnmod := TFnBnNnMod(P[9]);
    r_BN_num_bits := TFnBnNumBits(P[10]);
    c_EVP_PKEY_CTX_new_from_name := TFnPkeyCtxFromName(P[11]);
    c_EVP_PKEY_CTX_free := TProcPtr(P[12]);
    r_EVP_PKEY_keygen_init := TFnPtrInt(P[13]);
    r_EVP_PKEY_CTX_set_rsa_keygen_bits := TFnCtxSetInt(P[14]);
    r_EVP_PKEY_CTX_set_group_name := TFnCtxSetStr(P[15]);
    r_EVP_PKEY_generate := TFnPkeyGenerate(P[16]);
    c_EVP_PKEY_free := TProcPtr(P[17]);
    r_EVP_PKEY_get_bn_param := TFnGetBnParam(P[18]);
    r_EVP_PKEY_get_octet_string_param := TFnGetOctetParam(P[19]);
    r_EVP_PKEY_get_raw_public_key := TFnRawPub(P[20]);
    c_EVP_MD_CTX_new := TFnNew(P[21]);
    c_EVP_MD_CTX_free := TProcPtr(P[22]);
    r_EVP_DigestSignInit := TFnDigestSignInit(P[23]);
    r_EVP_DigestSign := TFnDigestSign(P[24]);
    r_EVP_PKEY_CTX_set_rsa_padding := TFnCtxSetInt(P[25]);
    r_EVP_PKEY_CTX_set_rsa_pss_saltlen := TFnCtxSetInt(P[26]);
    r_EVP_PKEY_get_raw_private_key := TFnRawPub(P[28]);
    r_EVP_DigestVerifyInit := TFnDigestSignInit(P[29]);
    r_EVP_DigestVerify := TFnDigestVerify(P[30]);
    GPkeyLoaded := True;
  end;
  Result := GPkeyLoaded;
end;

function NeedPkey: Boolean;
begin
  if not OsslPkeyAvailable() then
    raise Exception.Create('OpenSSL BN and EVP_PKEY routines are not loaded');
  Result := True;
end;

function Bn(const ABytes: string): Pointer;
begin
  Result := c_BN_bin2bn(DataPtr(ABytes), Int32(Length(ABytes)), nil);
  if Result = nil then
    raise Exception.Create('BN_bin2bn failed');
end;

function BnBytes(ABn: Pointer; ALen: Int): string;
begin
  SetLength(Result, ALen);
  if (r_BN_bn2binpad(ABn, Pointer(Result), Int32(ALen)) and $FFFFFFFF) <> Int64(ALen) then
    raise Exception.Create('BN_bn2binpad failed');
end;

{ AOp 0 = mod_exp, 1 = mod_mul, 2 = nnmod }
function BnOp(AOp: Int; const A, B, AMod: string): string;
var
  X, Y, M, R, Ctx: Pointer;
  Rc: Int64;
begin
  NeedPkey();
  X := Bn(A);
  Y := Bn(B);
  M := Bn(AMod);
  R := c_BN_new();
  Ctx := c_BN_CTX_new();
  try
    if AOp = 0 then
      Rc := r_BN_mod_exp(R, X, Y, M, Ctx)
    else if AOp = 1 then
      Rc := r_BN_mod_mul(R, X, Y, M, Ctx)
    else
      Rc := r_BN_nnmod(R, X, M, Ctx);
    if not EvpOk(Rc) then
      raise Exception.Create('BN operation failed');
    Result := BnBytes(R, Length(AMod));
  finally
    c_BN_free(X);
    c_BN_free(Y);
    c_BN_free(M);
    c_BN_free(R);
    c_BN_CTX_free(Ctx);
  end;
end;

function OsslModExp(const ABase, AExp, AMod: string): string;
begin
  Result := BnOp(0, ABase, AExp, AMod);
end;

function OsslModMul(const A, B, AMod: string): string;
begin
  Result := BnOp(1, A, B, AMod);
end;

function OsslMod(const A, AMod: string): string;
begin
  Result := BnOp(2, A, '', AMod);
end;

function OsslModInverse(const A, AMod: string): string;
var
  X, M, R, Ctx: Pointer;
begin
  NeedPkey();
  X := Bn(A);
  M := Bn(AMod);
  Ctx := c_BN_CTX_new();
  R := c_BN_mod_inverse(nil, X, M, Ctx);
  try
    if R = nil then
      raise Exception.Create('BN_mod_inverse failed');
    Result := BnBytes(R, Length(AMod));
  finally
    c_BN_free(X);
    c_BN_free(M);
    if R <> nil then
      c_BN_free(R);
    c_BN_CTX_free(Ctx);
  end;
end;

function OsslGenerateKey(const AType, AParam: string): Pointer;
var
  Ctx, Key: Pointer;
begin
  NeedPkey();
  Key := nil;
  Ctx := c_EVP_PKEY_CTX_new_from_name(nil, PChar(AType), nil);
  if Ctx = nil then
    raise Exception.Create('EVP_PKEY_CTX_new_from_name ' + AType + ' failed');
  try
    if not EvpOk(r_EVP_PKEY_keygen_init(Ctx)) then
      raise Exception.Create('EVP_PKEY_keygen_init failed');
    if AType = 'RSA' then
    begin
      if not EvpOk(r_EVP_PKEY_CTX_set_rsa_keygen_bits(Ctx, Int32(StrToInt(AParam)))) then
        raise Exception.Create('EVP_PKEY_CTX_set_rsa_keygen_bits failed');
    end
    else if AType = 'EC' then
    begin
      if not EvpOk(r_EVP_PKEY_CTX_set_group_name(Ctx, PChar(AParam))) then
        raise Exception.Create('EVP_PKEY_CTX_set_group_name failed');
    end;
    if not EvpOk(r_EVP_PKEY_generate(Ctx, @Key)) then
      raise Exception.Create('EVP_PKEY_generate failed');
  finally
    c_EVP_PKEY_CTX_free(Ctx);
  end;
  Result := Key;
end;

procedure OsslFreeKey(AKey: Pointer);
begin
  if AKey <> nil then
    c_EVP_PKEY_free(AKey);
end;

function BnParam(AKey: Pointer; const AName: string): string;
var
  B: Pointer;
begin
  B := nil;
  if not EvpOk(r_EVP_PKEY_get_bn_param(AKey, PChar(AName), @B)) then
    raise Exception.Create('EVP_PKEY_get_bn_param ' + AName + ' failed');
  try
    Result := BnBytes(B, Int((r_BN_num_bits(B) and $FFFFFFFF) + 7) div 8);
  finally
    c_BN_free(B);
  end;
end;

procedure OsslRsaPublicKey(AKey: Pointer; out AModulus, AExponent: string);
begin
  AModulus := BnParam(AKey, 'n');
  AExponent := BnParam(AKey, 'e');
end;

function OsslEcPublicKey(AKey: Pointer): string;
var
  Len: UInt64;
begin
  Len := 0;
  SetLength(Result, 200);
  if not EvpOk(r_EVP_PKEY_get_octet_string_param(AKey, PChar('encoded-pub-key'),
     Pointer(Result), 200, @Len)) then
    raise Exception.Create('EVP_PKEY_get_octet_string_param failed');
  Result := Copy(Result, 0, Int(Len));
end;

function OsslRawPublicKey(AKey: Pointer): string;
var
  Len: UInt64;
begin
  Len := 64;
  SetLength(Result, 64);
  if not EvpOk(r_EVP_PKEY_get_raw_public_key(AKey, Pointer(Result), @Len)) then
    raise Exception.Create('EVP_PKEY_get_raw_public_key failed');
  Result := Copy(Result, 0, Int(Len));
end;

function OsslRawPrivateKey(AKey: Pointer): string;
var
  Len: UInt64;
begin
  NeedPkey();
  Len := 64;
  SetLength(Result, 64);
  if not EvpOk(r_EVP_PKEY_get_raw_private_key(AKey, Pointer(Result), @Len)) then
    raise Exception.Create('EVP_PKEY_get_raw_private_key failed');
  Result := Copy(Result, 0, Int(Len));
end;

function OsslBnParam(AKey: Pointer; const AName: string): string;
begin
  NeedPkey();
  Result := BnParam(AKey, AName);
end;

function OsslVerify(AKey: Pointer; const ADigest, AMessage, ASignature: string;
  APss: Boolean; ASaltLen: Int): Boolean;
const
  RSA_PKCS1_PSS_PADDING = 6;
var
  MdCtx, PCtx, Md: Pointer;
begin
  NeedPkey();
  Md := nil;
  if Length(ADigest) > 0 then
    Md := Digest(ADigest);
  MdCtx := c_EVP_MD_CTX_new();
  PCtx := nil;
  try
    if not EvpOk(r_EVP_DigestVerifyInit(MdCtx, @PCtx, Md, nil, AKey)) then
      raise Exception.Create('EVP_DigestVerifyInit failed');
    if APss then
    begin
      if not EvpOk(r_EVP_PKEY_CTX_set_rsa_padding(PCtx, RSA_PKCS1_PSS_PADDING)) then
        raise Exception.Create('EVP_PKEY_CTX_set_rsa_padding failed');
      if not EvpOk(r_EVP_PKEY_CTX_set_rsa_pss_saltlen(PCtx, Int32(ASaltLen))) then
        raise Exception.Create('EVP_PKEY_CTX_set_rsa_pss_saltlen failed');
    end;
    Result := (r_EVP_DigestVerify(MdCtx, DataPtr(ASignature), UInt64(Length(ASignature)),
      DataPtr(AMessage), UInt64(Length(AMessage))) and $FFFFFFFF) = 1;
  finally
    c_EVP_MD_CTX_free(MdCtx);
  end;
end;

function OsslSign(AKey: Pointer; const ADigest, AMessage: string;
  APss: Boolean; ASaltLen: Int): string;
const
  RSA_PKCS1_PSS_PADDING = 6;
var
  MdCtx, PCtx, Md: Pointer;
  Len: UInt64;
begin
  NeedPkey();
  Md := nil;
  if Length(ADigest) > 0 then
    Md := Digest(ADigest);
  MdCtx := c_EVP_MD_CTX_new();
  PCtx := nil;
  try
    if not EvpOk(r_EVP_DigestSignInit(MdCtx, @PCtx, Md, nil, AKey)) then
      raise Exception.Create('EVP_DigestSignInit failed');
    if APss then
    begin
      if not EvpOk(r_EVP_PKEY_CTX_set_rsa_padding(PCtx, RSA_PKCS1_PSS_PADDING)) then
        raise Exception.Create('EVP_PKEY_CTX_set_rsa_padding failed');
      if not EvpOk(r_EVP_PKEY_CTX_set_rsa_pss_saltlen(PCtx, Int32(ASaltLen))) then
        raise Exception.Create('EVP_PKEY_CTX_set_rsa_pss_saltlen failed');
    end;
    Len := 0;
    if not EvpOk(r_EVP_DigestSign(MdCtx, nil, @Len, DataPtr(AMessage),
       UInt64(Length(AMessage)))) then
      raise Exception.Create('EVP_DigestSign (length) failed');
    SetLength(Result, Int(Len));
    if not EvpOk(r_EVP_DigestSign(MdCtx, Pointer(Result), @Len, DataPtr(AMessage),
       UInt64(Length(AMessage)))) then
      raise Exception.Create('EVP_DigestSign failed');
    Result := Copy(Result, 0, Int(Len));
  finally
    c_EVP_MD_CTX_free(MdCtx);
  end;
end;

end.
