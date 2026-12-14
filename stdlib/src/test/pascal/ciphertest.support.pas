{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Helpers shared by the block-cipher tests (Aes.Tests, Xts.Tests,
  Gcm.Tests): hex conversion, a deterministic byte generator for random
  inputs, and an optional binding of OpenSSL's libcrypto EVP interface,
  loaded with dlopen, to compare against.  Only tests use OpenSSL; the
  ciphers themselves never do.  Where libcrypto cannot be loaded (Windows,
  or no OpenSSL 3 installed) OpenSslAvailable is False and the comparison
  tests are ignored. }

unit CipherTest.Support;

interface

uses
  SysUtils;

{ The bytes of the hex string AHex ('' for ''). }
function UnHex(const AHex: string): string;

{ Lower-case hex of the bytes of S. }
function ToHex(const S: string): string;

type
  { A small deterministic generator (xorshift64*) for test inputs: not for
    keys in real use. }
  TTestBytes = class
  private
    FState: UInt64;
  public
    constructor Create(ASeed: UInt64);
    function Next: UInt64;
    { ACount pseudo-random bytes. }
    function Bytes(ACount: Int): string;
    { A pseudo-random integer in 0..AMax - 1. }
    function Below(AMax: Int): Int;
  end;

{ True when libcrypto (OpenSSL 3) was loaded and its EVP cipher routines
  bound. }
function OpenSslAvailable: Boolean;

{ OpenSSL's encryption (ADecrypt False) or decryption of AData with the
  EVP cipher named ACipher ('aes-128-ecb', 'aes-256-xts', ...), key AKey
  and IV AIV, padding off.  Raises when OpenSSL refuses. }
function OpenSslCipher(const ACipher, AKey, AIV, AData: string;
  ADecrypt: Boolean): string;

{ OpenSSL's AES-GCM encryption: the ciphertext, with the ATagLen-byte tag
  in ATag. }
function OpenSslGcmEncrypt(const AKey, AIV, AAad, APlain: string;
  ATagLen: Int; out ATag: string): string;

implementation

type
  PByte = ^Byte;
  TFnNew = function(): Pointer; cdecl;
  TProcFree = procedure(ACtx: Pointer); cdecl;
  TFnByName = function(AName: PChar): Pointer; cdecl;
  TFnInit = function(ACtx, ACipher, AEngine, AKey, AIV: Pointer): Int64; cdecl;
  TFnUpdate = function(ACtx, AOut, AOutLen, AIn: Pointer; AInLen: Int32): Int64; cdecl;
  TFnFinal = function(ACtx, AOut, AOutLen: Pointer): Int64; cdecl;
  TFnCtrl = function(ACtx: Pointer; AType, AArg: Int32; APtr: Pointer): Int64; cdecl;
  TFnPadding = function(ACtx: Pointer; APad: Int32): Int64; cdecl;

const
  EVP_CTRL_GCM_SET_IVLEN = $9;
  EVP_CTRL_GCM_GET_TAG = $10;
  RTLD_NOW = 2;
{$IFDEF DARWIN}
  CryptoNames: array[0..3] of string = (
    '/opt/homebrew/opt/openssl@3/lib/libcrypto.3.dylib',
    '/usr/local/opt/openssl@3/lib/libcrypto.3.dylib',
    '/opt/local/lib/libcrypto.3.dylib',
    '/opt/homebrew/lib/libcrypto.3.dylib');
{$ELSE}
  CryptoNames: array[0..1] of string = ('libcrypto.so.3', 'libcrypto.so.30');
{$ENDIF}

var
  GTried: Boolean;
  GLoaded: Boolean;
  c_CtxNew: TFnNew;
  c_CtxFree: TProcFree;
  c_ByName: TFnByName;
  r_EncInit: TFnInit;
  r_DecInit: TFnInit;
  r_EncUpdate: TFnUpdate;
  r_DecUpdate: TFnUpdate;
  r_EncFinal: TFnFinal;
  r_DecFinal: TFnFinal;
  r_Ctrl: TFnCtrl;
  r_Padding: TFnPadding;

{$IFNDEF WINDOWS}
function c_dlopen(APath: PChar; AMode: Int32): Pointer;
  external 'dl' name 'dlopen';
function c_dlsym(AHandle: Pointer; AName: PChar): Pointer;
  external 'dl' name 'dlsym';
{$ENDIF}

function HexVal(C: Int): Int;
begin
  if (C >= Ord('0')) and (C <= Ord('9')) then
    Result := C - Ord('0')
  else if (C >= Ord('a')) and (C <= Ord('f')) then
    Result := C - Ord('a') + 10
  else if (C >= Ord('A')) and (C <= Ord('F')) then
    Result := C - Ord('A') + 10
  else
    raise Exception.Create('bad hex digit');
end;

function UnHex(const AHex: string): string;
var
  I: Int;
  P: PByte;
begin
  Result := '';
  if Length(AHex) = 0 then
    Exit;
  SetLength(Result, Length(AHex) div 2);
  P := Pointer(Result);
  for I := 0 to Length(AHex) div 2 - 1 do
    (P + I)^ := Byte(HexVal(Byte(AHex[2 * I])) * 16 + HexVal(Byte(AHex[2 * I + 1])));
end;

function ToHex(const S: string): string;
const
  Digits = '0123456789abcdef';
var
  I: Int;
begin
  Result := '';
  for I := 0 to Length(S) - 1 do
    Result := Result + Copy(Digits, Byte(S[I]) shr 4, 1) + Copy(Digits, Byte(S[I]) and 15, 1);
end;

constructor TTestBytes.Create(ASeed: UInt64);
begin
  inherited Create();
  FState := ASeed or 1;
end;

function TTestBytes.Next: UInt64;
begin
  FState := FState xor (FState shr 12);
  FState := FState xor (FState shl 25);
  FState := FState xor (FState shr 27);
  Result := FState * $2545F4914F6CDD1D;
end;

function TTestBytes.Bytes(ACount: Int): string;
var
  I: Int;
  P: PByte;
begin
  Result := '';
  if ACount <= 0 then
    Exit;
  SetLength(Result, ACount);
  P := Pointer(Result);
  for I := 0 to ACount - 1 do
    (P + I)^ := Byte((Next() shr 32) and $FF);
end;

function TTestBytes.Below(AMax: Int): Int;
begin
  Result := Int((Next() shr 33) mod UInt64(AMax));
end;

procedure TryLoad;
{$IFNDEF WINDOWS}
var
  H: Pointer;
  I: Int;
{$ENDIF}
begin
  if GTried then
    Exit;
  GTried := True;
  {$IFNDEF WINDOWS}
  H := nil;
  for I := 0 to High(CryptoNames) do
  begin
    H := c_dlopen(PChar(CryptoNames[I]), RTLD_NOW);
    if H <> nil then
      Break;
  end;
  if H = nil then
    Exit;
  c_CtxNew := TFnNew(c_dlsym(H, PChar('EVP_CIPHER_CTX_new')));
  c_CtxFree := TProcFree(c_dlsym(H, PChar('EVP_CIPHER_CTX_free')));
  c_ByName := TFnByName(c_dlsym(H, PChar('EVP_get_cipherbyname')));
  r_EncInit := TFnInit(c_dlsym(H, PChar('EVP_EncryptInit_ex')));
  r_DecInit := TFnInit(c_dlsym(H, PChar('EVP_DecryptInit_ex')));
  r_EncUpdate := TFnUpdate(c_dlsym(H, PChar('EVP_EncryptUpdate')));
  r_DecUpdate := TFnUpdate(c_dlsym(H, PChar('EVP_DecryptUpdate')));
  r_EncFinal := TFnFinal(c_dlsym(H, PChar('EVP_EncryptFinal_ex')));
  r_DecFinal := TFnFinal(c_dlsym(H, PChar('EVP_DecryptFinal_ex')));
  r_Ctrl := TFnCtrl(c_dlsym(H, PChar('EVP_CIPHER_CTX_ctrl')));
  r_Padding := TFnPadding(c_dlsym(H, PChar('EVP_CIPHER_CTX_set_padding')));
  GLoaded := (Pointer(c_CtxNew) <> nil) and (Pointer(c_CtxFree) <> nil)
    and (Pointer(c_ByName) <> nil) and (Pointer(r_EncInit) <> nil)
    and (Pointer(r_DecInit) <> nil) and (Pointer(r_EncUpdate) <> nil)
    and (Pointer(r_DecUpdate) <> nil) and (Pointer(r_EncFinal) <> nil)
    and (Pointer(r_DecFinal) <> nil) and (Pointer(r_Ctrl) <> nil)
    and (Pointer(r_Padding) <> nil);
  {$ENDIF}
end;

function OpenSslAvailable: Boolean;
begin
  TryLoad();
  Result := GLoaded;
end;

{ The low 32 bits of a C int result, as a success flag (1). }
function Ok(R: Int64): Boolean;
begin
  Result := (R and $FFFFFFFF) = 1;
end;

function OpenSslCipher(const ACipher, AKey, AIV, AData: string;
  ADecrypt: Boolean): string;
var
  Ctx, Cip, IV: Pointer;
  OutLen: Int32;
begin
  if not OpenSslAvailable() then
    raise Exception.Create('OpenSSL is not loaded');
  Cip := c_ByName(PChar(ACipher));
  if Cip = nil then
    raise Exception.Create('OpenSSL has no cipher ' + ACipher);
  Ctx := c_CtxNew();
  IV := nil;
  if Length(AIV) > 0 then
    IV := Pointer(AIV);
  Result := '';
  SetLength(Result, Length(AData) + 32);
  OutLen := 0;
  if ADecrypt then
  begin
    if not Ok(r_DecInit(Ctx, Cip, nil, Pointer(AKey), IV)) then
      raise Exception.Create('EVP_DecryptInit_ex failed');
    r_Padding(Ctx, 0);
    if not Ok(r_DecUpdate(Ctx, Pointer(Result), @OutLen, Pointer(AData),
      Int32(Length(AData)))) then
      raise Exception.Create('EVP_DecryptUpdate failed');
  end
  else
  begin
    if not Ok(r_EncInit(Ctx, Cip, nil, Pointer(AKey), IV)) then
      raise Exception.Create('EVP_EncryptInit_ex failed');
    r_Padding(Ctx, 0);
    if not Ok(r_EncUpdate(Ctx, Pointer(Result), @OutLen, Pointer(AData),
      Int32(Length(AData)))) then
      raise Exception.Create('EVP_EncryptUpdate failed');
  end;
  c_CtxFree(Ctx);
  Result := Copy(Result, 0, OutLen);
end;

function OpenSslGcmEncrypt(const AKey, AIV, AAad, APlain: string;
  ATagLen: Int; out ATag: string): string;
var
  Ctx, Cip: Pointer;
  OutLen, Fin: Int32;
  Name: string;
begin
  if not OpenSslAvailable() then
    raise Exception.Create('OpenSSL is not loaded');
  Name := 'aes-' + IntToStr(Length(AKey) * 8) + '-gcm';
  Cip := c_ByName(PChar(Name));
  if Cip = nil then
    raise Exception.Create('OpenSSL has no cipher ' + Name);
  Ctx := c_CtxNew();
  if not Ok(r_EncInit(Ctx, Cip, nil, nil, nil)) then
    raise Exception.Create('EVP_EncryptInit_ex failed');
  if not Ok(r_Ctrl(Ctx, EVP_CTRL_GCM_SET_IVLEN, Int32(Length(AIV)), nil)) then
    raise Exception.Create('EVP_CTRL_GCM_SET_IVLEN failed');
  if not Ok(r_EncInit(Ctx, nil, nil, Pointer(AKey), Pointer(AIV))) then
    raise Exception.Create('EVP_EncryptInit_ex (key) failed');
  OutLen := 0;
  if Length(AAad) > 0 then
    if not Ok(r_EncUpdate(Ctx, nil, @OutLen, Pointer(AAad), Int32(Length(AAad)))) then
      raise Exception.Create('EVP_EncryptUpdate (AAD) failed');
  Result := '';
  SetLength(Result, Length(APlain) + 16);
  OutLen := 0;
  if Length(APlain) > 0 then
    if not Ok(r_EncUpdate(Ctx, Pointer(Result), @OutLen, Pointer(APlain),
      Int32(Length(APlain)))) then
      raise Exception.Create('EVP_EncryptUpdate failed');
  Fin := 0;
  if not Ok(r_EncFinal(Ctx, PByte(Pointer(Result)) + OutLen, @Fin)) then
    raise Exception.Create('EVP_EncryptFinal_ex failed');
  Result := Copy(Result, 0, OutLen + Fin);
  ATag := '';
  SetLength(ATag, ATagLen);
  if not Ok(r_Ctrl(Ctx, EVP_CTRL_GCM_GET_TAG, Int32(ATagLen), Pointer(ATag))) then
    raise Exception.Create('EVP_CTRL_GCM_GET_TAG failed');
  c_CtxFree(Ctx);
end;

end.
