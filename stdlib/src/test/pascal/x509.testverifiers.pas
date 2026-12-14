{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ X509.TestVerifiers - signature verifiers for the path validation tests,
  plugged into the Security.X509.Verify port.  Test code only.

    * TOpenSSLSignatureVerifier checks real signatures with libcrypto
      (d2i_PUBKEY and EVP_DigestVerify, with the RSASSA-PSS padding, salt
      and MGF1 digest set from the algorithm's parameters), so the chains
      openssl generated are validated end to end before the pure-Blaise
      RSA, ECDSA and Ed25519 primitives exist.  Check OpenSSLVerifierAvailable first.
    * TFakeSignatureVerifier answers valid for everything except the
      signatures and algorithms a test marks, and counts its calls: for the
      validator's logic, with no cryptography involved. }

unit X509.TestVerifiers;

interface

uses
  SysUtils, Generics.Collections, Security.X509, Security.X509.Verify;

type
  TOpenSSLSignatureVerifier = class(TSignatureVerifier)
  public
    function Verify(const AAlgorithm: TSignatureAlgorithmId; AKey: TPublicKeyInfo;
      const ASignedData, ASignature: string): TSignatureCheck; override;
  end;

  TFakeSignatureVerifier = class(TSignatureVerifier)
  public
    Calls: Int;
    { signatures (TCertificate.SignatureValue) to answer scInvalid for }
    BadSignatures: TList<string>;
    { algorithms to answer scUnsupported for }
    Unsupported: TList<TSignatureAlgorithm>;
    constructor Create;
    function Verify(const AAlgorithm: TSignatureAlgorithmId; AKey: TPublicKeyInfo;
      const ASignedData, ASignature: string): TSignatureCheck; override;
  end;

{ True once libcrypto and every routine TOpenSSLSignatureVerifier uses is
  bound. }
function OpenSSLVerifierAvailable: Boolean;

implementation

uses
  OpenSSL.Reference;

type
  TFnD2iPubkey = function(AOut: Pointer; AIn: Pointer; ALen: Int64): Pointer; cdecl;
  TFnNew = function(): Pointer; cdecl;
  TProcFree = procedure(APtr: Pointer); cdecl;
  TFnGetDigest = function(AName: PChar): Pointer; cdecl;
  TFnVerifyInit = function(ACtx: Pointer; APCtx: Pointer; AMd: Pointer;
    AEngine: Pointer; AKey: Pointer): Int64; cdecl;
  TFnVerify = function(ACtx: Pointer; ASig: Pointer; ASigLen: UInt64;
    ATbs: Pointer; ATbsLen: UInt64): Int64; cdecl;
  TFnSetInt = function(APCtx: Pointer; AValue: Int32): Int64; cdecl;
  TFnSetMd = function(APCtx: Pointer; AMd: Pointer): Int64; cdecl;

var
  GTried, GBound: Boolean;
  c_d2i_PUBKEY: TFnD2iPubkey;
  c_EVP_PKEY_free: TProcFree;
  c_EVP_MD_CTX_new: TFnNew;
  c_EVP_MD_CTX_free: TProcFree;
  c_EVP_get_digestbyname: TFnGetDigest;
  r_EVP_DigestVerifyInit: TFnVerifyInit;
  r_EVP_DigestVerify: TFnVerify;
  r_set_rsa_padding: TFnSetInt;
  r_set_rsa_pss_saltlen: TFnSetInt;
  r_set_rsa_mgf1_md: TFnSetMd;

function OpenSSLVerifierAvailable: Boolean;
const
  Names: array[0..9] of string = ('d2i_PUBKEY', 'EVP_PKEY_free',
    'EVP_MD_CTX_new', 'EVP_MD_CTX_free', 'EVP_get_digestbyname',
    'EVP_DigestVerifyInit', 'EVP_DigestVerify', 'EVP_PKEY_CTX_set_rsa_padding',
    'EVP_PKEY_CTX_set_rsa_pss_saltlen', 'EVP_PKEY_CTX_set_rsa_mgf1_md');
var
  P: array[0..9] of Pointer;
  I: Int;
begin
  if not GTried then
  begin
    GTried := True;
    if not OpenSSLAvailable() then
      Exit(False);
    for I := 0 to High(Names) do
    begin
      P[I] := OsslSymbol(Names[I]);
      if P[I] = nil then
        Exit(False);
    end;
    c_d2i_PUBKEY := TFnD2iPubkey(P[0]);
    c_EVP_PKEY_free := TProcFree(P[1]);
    c_EVP_MD_CTX_new := TFnNew(P[2]);
    c_EVP_MD_CTX_free := TProcFree(P[3]);
    c_EVP_get_digestbyname := TFnGetDigest(P[4]);
    r_EVP_DigestVerifyInit := TFnVerifyInit(P[5]);
    r_EVP_DigestVerify := TFnVerify(P[6]);
    r_set_rsa_padding := TFnSetInt(P[7]);
    r_set_rsa_pss_saltlen := TFnSetInt(P[8]);
    r_set_rsa_mgf1_md := TFnSetMd(P[9]);
    GBound := True;
  end;
  Result := GBound;
end;

function DigestName(AHash: THashAlgorithm): string;
begin
  case AHash of
    haSha1: Result := 'SHA1';
    haSha256: Result := 'SHA256';
    haSha384: Result := 'SHA384';
    haSha512: Result := 'SHA512';
  else
    Result := '';
  end;
end;

function Ok(R: Int64): Boolean;
begin
  Result := (R and $FFFFFFFF) = 1;
end;

function TOpenSSLSignatureVerifier.Verify(const AAlgorithm: TSignatureAlgorithmId;
  AKey: TPublicKeyInfo; const ASignedData, ASignature: string): TSignatureCheck;
const
  RSA_PKCS1_PSS_PADDING = 6;
var
  KeyPtr, Pkey, Ctx, PCtx, Md: Pointer;
  Name: string;
begin
  if not OpenSSLVerifierAvailable() then
    Exit(scUnsupported);
  if AAlgorithm.Kind = saUnknown then
    Exit(scUnsupported);
  { the key must fit the algorithm }
  case AAlgorithm.Kind of
    saRsaPkcs1Sha1, saRsaPkcs1Sha256, saRsaPkcs1Sha384, saRsaPkcs1Sha512:
      if AKey.Algorithm <> pkRsa then
        Exit(scInvalid);
    saRsaPss:
      if (AKey.Algorithm <> pkRsa) and (AKey.Algorithm <> pkRsaPss) then
        Exit(scInvalid);
    saEcdsaSha256, saEcdsaSha384, saEcdsaSha512:
      if AKey.Algorithm <> pkEc then
        Exit(scInvalid);
    saEd25519:
      if AKey.Algorithm <> pkEd25519 then
        Exit(scInvalid);
  end;
  if (Length(ASignature) = 0) or (Length(ASignedData) = 0) then
    Exit(scInvalid);
  KeyPtr := Pointer(AKey.Der);
  Pkey := c_d2i_PUBKEY(nil, @KeyPtr, Int64(Length(AKey.Der)));
  if Pkey = nil then
    Exit(scUnsupported);
  Ctx := c_EVP_MD_CTX_new();
  try
    Md := nil;
    if AAlgorithm.Kind <> saEd25519 then
    begin
      Name := DigestName(AAlgorithm.Hash);
      Md := c_EVP_get_digestbyname(PChar(Name));
      if Md = nil then
        Exit(scUnsupported);
    end;
    PCtx := nil;
    if not Ok(r_EVP_DigestVerifyInit(Ctx, @PCtx, Md, nil, Pkey)) then
      Exit(scInvalid);
    if AAlgorithm.Kind = saRsaPss then
    begin
      Name := DigestName(AAlgorithm.PssMgfHash);
      if not Ok(r_set_rsa_padding(PCtx, RSA_PKCS1_PSS_PADDING)) or
         not Ok(r_set_rsa_pss_saltlen(PCtx, Int32(AAlgorithm.PssSaltLength))) or
         not Ok(r_set_rsa_mgf1_md(PCtx, c_EVP_get_digestbyname(PChar(Name)))) then
        Exit(scUnsupported);
    end;
    if Ok(r_EVP_DigestVerify(Ctx, Pointer(ASignature), UInt64(Length(ASignature)),
       Pointer(ASignedData), UInt64(Length(ASignedData)))) then
      Result := scValid
    else
      Result := scInvalid;
  finally
    c_EVP_MD_CTX_free(Ctx);
    c_EVP_PKEY_free(Pkey);
  end;
end;

constructor TFakeSignatureVerifier.Create;
begin
  BadSignatures := TList<string>.Create();
  Unsupported := TList<TSignatureAlgorithm>.Create();
  Calls := 0;
end;

function TFakeSignatureVerifier.Verify(const AAlgorithm: TSignatureAlgorithmId;
  AKey: TPublicKeyInfo; const ASignedData, ASignature: string): TSignatureCheck;
var
  I: Int;
begin
  Calls := Calls + 1;
  for I := 0 to Unsupported.Count - 1 do
    if Unsupported[I] = AAlgorithm.Kind then
      Exit(scUnsupported);
  for I := 0 to BadSignatures.Count - 1 do
    if BadSignatures[I] = ASignature then
      Exit(scInvalid);
  Result := scValid;
end;

end.
