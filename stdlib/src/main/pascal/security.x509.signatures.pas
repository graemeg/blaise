{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X509.Signatures - the production signature verifier for
  Security.X509.Verify: TCryptoSignatureVerifier plugs the pure-Blaise
  primitives into the TSignatureVerifier port.

    V := TChainVerifier.Create(LoadSystemTrustStore(), TCryptoSignatureVerifier.Create());

  Algorithms, by the issuer key they need:

    * RSA PKCS #1 v1.5 with SHA-256, SHA-384 and SHA-512 (Security.Rsa
      VerifyPkcs1), an rsaEncryption key;
    * RSASSA-PSS (Security.Rsa VerifyPss) with the parameters the
      algorithm identifier carries: the digest (SHA-256, SHA-384 or
      SHA-512), the MGF1 digest, which must be the same one, and the salt
      length; an rsaEncryption key, or an id-RSASSA-PSS key, whose own
      parameters, when present, restrict the signature to their digests
      and to a salt at least as long (RFC 4055 3.3);
    * ECDSA with SHA-256, SHA-384 and SHA-512 (Security.Ecdsa), a P-256
      or P-384 key;
    * Ed25519 (Security.Ed25519).

  Anything else, SHA-1 included, is scUnsupported, as is an RSA modulus
  below MinRsaBits (2048 by default, as TChainVerifier.MinRsaBits) or an
  EC key on another curve.  A key of the wrong type for the algorithm, an
  EC point not on its curve and a signature that does not verify are
  scInvalid.

  VerifySignature is the same check as a plain function, for a protocol
  (TLS CertificateVerify) that names its own algorithm and key. }

unit Security.X509.Signatures;

interface

uses
  SysUtils, Security.Crypto, Security.X509, Security.X509.Verify;

type
  TCryptoSignatureVerifier = class(TSignatureVerifier)
  public
    { Smallest RSA modulus accepted, in bits; RSA_MIN_MODULUS_BITS (2048)
      unless set. }
    MinRsaBits: Int;
    constructor Create;
    function Verify(const AAlgorithm: TSignatureAlgorithmId; AKey: TPublicKeyInfo;
      const ASignedData, ASignature: string): TSignatureCheck; override;
  end;

{ Whether ASignature is AKey's signature over ASignedData under AAlgorithm,
  as TCryptoSignatureVerifier.Verify with an RSA minimum of AMinRsaBits. }
function VerifySignature(const AAlgorithm: TSignatureAlgorithmId; AKey: TPublicKeyInfo;
  const ASignedData, ASignature: string; AMinRsaBits: Int): TSignatureCheck;

{ The digest class of AHash: TSha256Digest, TSha384Digest or TSha512Digest;
  nil for SHA-1 and haNone, which nothing here verifies with. }
function HashDigestClassOf(AHash: THashAlgorithm): THashDigestClass;

implementation

uses
  Security.Asn1, Security.Rsa, Security.Ecdsa, Security.Ed25519;

function HashDigestClassOf(AHash: THashAlgorithm): THashDigestClass;
begin
  case AHash of
    haSha256: Result := TSha256Digest;
    haSha384: Result := TSha384Digest;
    haSha512: Result := TSha512Digest;
  else
    Result := nil;
  end;
end;

{ The RSASSA-PSS parameters an id-RSASSA-PSS key restricts its signatures
  to, read from its AlgorithmIdentifier as a signature algorithm's are.
  False when the key carries none (no restriction). }
function KeyPssParams(AKey: TPublicKeyInfo; out AParams: TSignatureAlgorithmId): Boolean;
var
  R, S: TAsn1Reader;
begin
  Result := False;
  if AKey.ParametersDer = '' then
    Exit;
  R := TAsn1Reader.Create(AKey.Der);
  S := R.ReadSequence();
  AParams := ReadSignatureAlgorithm(S);
  Result := True;
end;

function VerifyRsa(const AAlgorithm: TSignatureAlgorithmId; AKey: TPublicKeyInfo;
  const ASignedData, ASignature: string; AMinRsaBits: Int): TSignatureCheck;
var
  Hash: THashDigestClass;
  Key: TRsaPublicKey;
  KeyParams: TSignatureAlgorithmId;
  Ok: Boolean;
begin
  Hash := HashDigestClassOf(AAlgorithm.Hash);
  if Hash = nil then
    Exit(scUnsupported);
  if AAlgorithm.Kind = saRsaPss then
  begin
    if (AKey.Algorithm <> pkRsa) and (AKey.Algorithm <> pkRsaPss) then
      Exit(scInvalid);
    { Security.Rsa uses the message digest for MGF1, as TLS 1.3 and every
      certificate in practice do }
    if AAlgorithm.PssMgfHash <> AAlgorithm.Hash then
      Exit(scUnsupported);
    if AAlgorithm.PssSaltLength < 0 then
      Exit(scInvalid);
    if AKey.Algorithm = pkRsaPss then
    begin
      try
        if KeyPssParams(AKey, KeyParams) then
          if (KeyParams.Hash <> AAlgorithm.Hash) or
             (KeyParams.PssMgfHash <> AAlgorithm.PssMgfHash) or
             (AAlgorithm.PssSaltLength < KeyParams.PssSaltLength) then
            Exit(scInvalid);
      except
        on E: Exception do
          Exit(scInvalid);
      end;
    end;
  end
  else if AKey.Algorithm <> pkRsa then
    Exit(scInvalid);
  if AKey.KeySizeBits() < AMinRsaBits then
    Exit(scUnsupported);
  try
    Key := TRsaPublicKey.Create(AKey.RsaModulus, AKey.RsaExponent, AMinRsaBits);
  except
    on E: ECryptoError do
      Exit(scInvalid);
  end;
  try
    if AAlgorithm.Kind = saRsaPss then
      Ok := Key.VerifyPss(ASignedData, ASignature, Hash, AAlgorithm.PssSaltLength)
    else
      Ok := Key.VerifyPkcs1(ASignedData, ASignature, Hash);
  finally
    Key.Free();
  end;
  if Ok then
    Result := scValid
  else
    Result := scInvalid;
end;

function VerifyEcdsa(const AAlgorithm: TSignatureAlgorithmId; AKey: TPublicKeyInfo;
  const ASignedData, ASignature: string): TSignatureCheck;
var
  Curve: TEcCurve;
  Key: TEcdsaPublicKey;
  Hash: THashDigestClass;
begin
  if AKey.Algorithm <> pkEc then
    Exit(scInvalid);
  case AKey.Curve of
    ecP256: Curve := EcCurveP256();
    ecP384: Curve := EcCurveP384();
  else
    Exit(scUnsupported);
  end;
  Hash := HashDigestClassOf(AAlgorithm.Hash);
  if Hash = nil then
    Exit(scUnsupported);
  try
    Key := TEcdsaPublicKey.Create(Curve, AKey.EcPoint);
  except
    on E: ECryptoError do
      Exit(scInvalid);
  end;
  try
    if Key.Verify(ASignedData, ASignature, Hash) then
      Result := scValid
    else
      Result := scInvalid;
  finally
    Key.Free();
  end;
end;

function VerifySignature(const AAlgorithm: TSignatureAlgorithmId; AKey: TPublicKeyInfo;
  const ASignedData, ASignature: string; AMinRsaBits: Int): TSignatureCheck;
begin
  if AKey = nil then
    Exit(scInvalid);
  case AAlgorithm.Kind of
    saRsaPkcs1Sha256, saRsaPkcs1Sha384, saRsaPkcs1Sha512, saRsaPss:
      Result := VerifyRsa(AAlgorithm, AKey, ASignedData, ASignature, AMinRsaBits);
    saEcdsaSha256, saEcdsaSha384, saEcdsaSha512:
      Result := VerifyEcdsa(AAlgorithm, AKey, ASignedData, ASignature);
    saEd25519:
      begin
        if AKey.Algorithm <> pkEd25519 then
          Exit(scInvalid);
        if Ed25519Verify(AKey.Ed25519Key, ASignedData, ASignature) then
          Result := scValid
        else
          Result := scInvalid;
      end;
  else
    { saUnknown and SHA-1 }
    Result := scUnsupported;
  end;
end;

constructor TCryptoSignatureVerifier.Create;
begin
  MinRsaBits := RSA_MIN_MODULUS_BITS;
end;

function TCryptoSignatureVerifier.Verify(const AAlgorithm: TSignatureAlgorithmId;
  AKey: TPublicKeyInfo; const ASignedData, ASignature: string): TSignatureCheck;
begin
  Result := VerifySignature(AAlgorithm, AKey, ASignedData, ASignature, MinRsaBits);
end;

end.
