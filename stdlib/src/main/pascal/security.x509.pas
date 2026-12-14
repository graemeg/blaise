{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.X509 - X.509 v3 certificates (RFC 5280): parsing from DER and
  PEM into a TCertificate, with the fields a TLS client needs to build and
  validate a chain (Security.X509.Verify does that).

    Certs := ParsePemCertificates(ReadFile('chain.pem'));
    Leaf := Certs[0];
    WriteLn(Leaf.Subject.ToString());        // CN=www.example.com
    for Name in Leaf.DnsNames do WriteLn(Name);

  The parser is strict DER (Security.Asn1) and fails closed: anything
  malformed raises EX509Error (or EAsn1Error from the decoder, which the
  parse functions convert).  It keeps:

    * the raw certificate and the signed tbsCertificate bytes, and the
      signature algorithm and value, for signature verification;
    * issuer and subject names as their DER bytes (compared byte for byte
      when chains are built) and a printable form;
    * validity as Unix seconds (UTC);
    * the SubjectPublicKeyInfo as its DER bytes plus the parsed key: RSA
      modulus and exponent, EC curve and point, or the Ed25519 key;
    * the extensions, each with its critical flag, and parsed forms of
      basicConstraints, keyUsage, extKeyUsage, subjectAltName,
      nameConstraints, authorityKeyIdentifier and subjectKeyIdentifier.
      A critical extension this unit does not process is listed in
      UnhandledCriticalExtensions; the validator rejects such a
      certificate (RFC 5280 4.2), but parsing it (for a trust store) is
      fine.

  Signature algorithms recognised: RSA PKCS #1 v1.5 with SHA-1, SHA-256,
  SHA-384 and SHA-512 (RFC 4055), RSASSA-PSS with its parameters (RFC
  4055 3.1), ECDSA with SHA-256, SHA-384 and SHA-512 (RFC 5758) and Ed25519
  (RFC 8410).  An unknown algorithm parses as saUnknown and cannot verify. }

unit Security.X509;

interface

uses
  SysUtils, Generics.Collections, Security.Asn1;

type
  EX509Error = class(Exception);

  THashAlgorithm = (haNone, haSha1, haSha256, haSha384, haSha512);

  TSignatureAlgorithm = (saUnknown, saRsaPkcs1Sha1, saRsaPkcs1Sha256,
    saRsaPkcs1Sha384, saRsaPkcs1Sha512, saRsaPss, saEcdsaSha256,
    saEcdsaSha384, saEcdsaSha512, saEd25519);

  { An AlgorithmIdentifier naming a signature algorithm, parsed. }
  TSignatureAlgorithmId = record
    Kind: TSignatureAlgorithm;
    Oid: string;
    { the whole AlgorithmIdentifier TLV, parameters included }
    Der: string;
    { the message digest; haNone for Ed25519 and saUnknown }
    Hash: THashAlgorithm;
    { RSASSA-PSS only: the MGF1 digest and the salt length in bytes }
    PssMgfHash: THashAlgorithm;
    PssSaltLength: Int;
  end;

  TPublicKeyAlgorithm = (pkUnknown, pkRsa, pkRsaPss, pkEc, pkEd25519);
  TEllipticCurve = (ecNone, ecUnknown, ecP256, ecP384, ecP521);

  { A SubjectPublicKeyInfo: its DER bytes and the parsed key. }
  TPublicKeyInfo = class
  public
    { the whole SubjectPublicKeyInfo TLV }
    Der: string;
    AlgorithmOid: string;
    Algorithm: TPublicKeyAlgorithm;
    { the algorithm's parameters TLV, '' when absent }
    ParametersDer: string;
    { the subjectPublicKey BIT STRING's octets }
    KeyBits: string;
    { RSA: unsigned big-endian, without leading zero octets }
    RsaModulus: string;
    RsaExponent: string;
    { EC: the named curve and the encoded point (SEC 1 2.3.3) }
    CurveOid: string;
    Curve: TEllipticCurve;
    EcPoint: string;
    { Ed25519: the 32-byte public key }
    Ed25519Key: string;
    { The key size in bits: the modulus for RSA, the curve's for EC, 256
      for Ed25519, 0 when unknown. }
    function KeySizeBits: Int;
  end;

  TNameAttribute = record
    Oid: string;
    { the value as UTF-8 for the string types, '#' and hex otherwise }
    Value: string;
    { the RDN this attribute belongs to, from 0 }
    RdnIndex: Int;
  end;

  { A Name (RFC 5280 4.1.2.4). }
  TDistinguishedName = class
  public
    { the whole Name TLV, compared byte for byte }
    Der: string;
    Attributes: TList<TNameAttribute>;
    constructor Create;
    { 'C=ZA, O=Blaise Test, CN=Example': in encoded order, multi-valued
      RDNs joined with '+'. }
    function ToString: string; override;
    { The last commonName attribute's value, '' when there is none. }
    function CommonName: string;
    function IsEmpty: Boolean;
    function SameAs(AOther: TDistinguishedName): Boolean;
  end;

  TGeneralNameKind = (gnOtherName, gnRfc822Name, gnDnsName, gnX400Address,
    gnDirectoryName, gnEdiPartyName, gnUri, gnIpAddress, gnRegisteredId);

  { A GeneralName (RFC 5280 4.2.1.6). }
  TGeneralName = record
    Kind: TGeneralNameKind;
    { dNSName, rfc822Name, URI: the IA5 text; iPAddress: the address
      octets (4 or 16; 8 or 32 with a mask in name constraints);
      directoryName: the Name TLV; registeredID: the dotted OID; others:
      the raw content }
    Value: string;
  end;

  TExtension = record
    Oid: string;
    Critical: Boolean;
    { the extnValue OCTET STRING's content }
    Value: string;
  end;

const
  { keyUsage bits (RFC 5280 4.2.1.3), as TCertificate.KeyUsage masks }
  KU_DIGITAL_SIGNATURE = $001;
  KU_NON_REPUDIATION = $002;
  KU_KEY_ENCIPHERMENT = $004;
  KU_DATA_ENCIPHERMENT = $008;
  KU_KEY_AGREEMENT = $010;
  KU_KEY_CERT_SIGN = $020;
  KU_CRL_SIGN = $040;
  KU_ENCIPHER_ONLY = $080;
  KU_DECIPHER_ONLY = $100;

  OID_KP_SERVER_AUTH = '1.3.6.1.5.5.7.3.1';
  OID_KP_CLIENT_AUTH = '1.3.6.1.5.5.7.3.2';
  OID_ANY_EXTENDED_KEY_USAGE = '2.5.29.37.0';

  OID_CE_SUBJECT_KEY_ID = '2.5.29.14';
  OID_CE_KEY_USAGE = '2.5.29.15';
  OID_CE_SUBJECT_ALT_NAME = '2.5.29.17';
  OID_CE_ISSUER_ALT_NAME = '2.5.29.18';
  OID_CE_BASIC_CONSTRAINTS = '2.5.29.19';
  OID_CE_NAME_CONSTRAINTS = '2.5.29.30';
  OID_CE_CRL_DISTRIBUTION_POINTS = '2.5.29.31';
  OID_CE_CERTIFICATE_POLICIES = '2.5.29.32';
  OID_CE_AUTHORITY_KEY_ID = '2.5.29.35';
  OID_CE_EXT_KEY_USAGE = '2.5.29.37';
  OID_PE_AUTHORITY_INFO_ACCESS = '1.3.6.1.5.5.7.1.1';
  OID_CT_SCT_LIST = '1.3.6.1.4.1.11129.2.4.2';

  OID_AT_COMMON_NAME = '2.5.4.3';

type
  TCertificate = class
  public
    RawDer: string;
    { the tbsCertificate TLV: the bytes the signature covers }
    TbsDer: string;
    { 1, 2 or 3 }
    Version: Int;
    { the INTEGER's content octets }
    SerialNumber: string;
    SignatureAlgorithm: TSignatureAlgorithmId;
    SignatureValue: string;
    Issuer: TDistinguishedName;
    Subject: TDistinguishedName;
    { Unix seconds, UTC }
    NotBefore: Int64;
    NotAfter: Int64;
    PublicKey: TPublicKeyInfo;
    Extensions: TList<TExtension>;

    HasBasicConstraints: Boolean;
    IsCA: Boolean;
    { -1 when absent }
    PathLenConstraint: Int;
    HasKeyUsage: Boolean;
    KeyUsage: Int;
    HasExtKeyUsage: Boolean;
    ExtKeyUsage: TList<string>;
    HasSubjectAltName: Boolean;
    SubjectAltNames: TList<TGeneralName>;
    { the dNSName entries, and the iPAddress entries' octets }
    DnsNames: TList<string>;
    IpAddresses: TList<string>;
    HasNameConstraints: Boolean;
    PermittedSubtrees: TList<TGeneralName>;
    ExcludedSubtrees: TList<TGeneralName>;
    AuthorityKeyId: string;
    SubjectKeyId: string;
    { OIDs of critical extensions this unit does not process }
    UnhandledCriticalExtensions: TList<string>;

    constructor Create;
    { Issuer and subject are the same name (RFC 5280 6.1). }
    function IsSelfIssued: Boolean;
    function HasKeyUsageBit(AMask: Int): Boolean;
    function HasExtKeyUsageOid(const AOid: string): Boolean;
    { The extension with AOid, if present. }
    function FindExtension(const AOid: string; out AExt: TExtension): Boolean;
    { Lower-case hex of the SHA-256 of the DER bytes. }
    function FingerprintSha256: string;
  end;

{ The certificate ADer encodes; raises EX509Error if it is malformed. }
function ParseCertificate(const ADer: string): TCertificate;

{ The DER bytes of every 'CERTIFICATE' block in APem, in order; other
  block types are skipped.  Raises EX509Error for a malformed block. }
function PemCertificateBlocks(const APem: string): TList<string>;

{ Every certificate in APem, in order. }
function ParsePemCertificates(const APem: string): TList<TCertificate>;

{ The certificates in a file: PEM (any number) or a single DER one. }
function LoadCertificatesFromFile(const APath: string): TList<TCertificate>;

{ The DER bytes as a PEM 'CERTIFICATE' block. }
function CertificateToPem(const ADer: string): string;

function SignatureAlgorithmName(AKind: TSignatureAlgorithm): string;
function HashAlgorithmName(AHash: THashAlgorithm): string;

{ The AlgorithmIdentifier at R's position, as a signature algorithm. }
function ReadSignatureAlgorithm(R: TAsn1Reader): TSignatureAlgorithmId;

{ A SubjectPublicKeyInfo TLV, parsed. }
function ParsePublicKeyInfo(const ADer: string): TPublicKeyInfo;

{ A Name TLV, parsed. }
function ParseName(const ADer: string): TDistinguishedName;

implementation

uses
  Encoding.Base64, Security.Crypto;

const
  OID_RSA_ENCRYPTION = '1.2.840.113549.1.1.1';
  OID_MGF1 = '1.2.840.113549.1.1.8';
  OID_RSASSA_PSS = '1.2.840.113549.1.1.10';
  OID_SHA1_WITH_RSA = '1.2.840.113549.1.1.5';
  OID_SHA256_WITH_RSA = '1.2.840.113549.1.1.11';
  OID_SHA384_WITH_RSA = '1.2.840.113549.1.1.12';
  OID_SHA512_WITH_RSA = '1.2.840.113549.1.1.13';
  OID_EC_PUBLIC_KEY = '1.2.840.10045.2.1';
  OID_ECDSA_SHA256 = '1.2.840.10045.4.3.2';
  OID_ECDSA_SHA384 = '1.2.840.10045.4.3.3';
  OID_ECDSA_SHA512 = '1.2.840.10045.4.3.4';
  OID_ED25519 = '1.3.101.112';
  OID_SHA1 = '1.3.14.3.2.26';
  OID_SHA256 = '2.16.840.1.101.3.4.2.1';
  OID_SHA384 = '2.16.840.1.101.3.4.2.2';
  OID_SHA512 = '2.16.840.1.101.3.4.2.3';
  OID_CURVE_P256 = '1.2.840.10045.3.1.7';
  OID_CURVE_P384 = '1.3.132.0.34';
  OID_CURVE_P521 = '1.3.132.0.35';

procedure Fail(const AMsg: string);
begin
  raise EX509Error.Create('X.509: ' + AMsg);
end;

function HexOf(const ARaw: string): string;
const
  Digits = '0123456789abcdef';
var
  I: Int;
begin
  Result := '';
  for I := 0 to Length(ARaw) - 1 do
    Result := Result + Copy(Digits, Byte(ARaw[I]) shr 4, 1) +
      Copy(Digits, Byte(ARaw[I]) and 15, 1);
end;

function SignatureAlgorithmName(AKind: TSignatureAlgorithm): string;
begin
  case AKind of
    saRsaPkcs1Sha1: Result := 'sha1WithRSAEncryption';
    saRsaPkcs1Sha256: Result := 'sha256WithRSAEncryption';
    saRsaPkcs1Sha384: Result := 'sha384WithRSAEncryption';
    saRsaPkcs1Sha512: Result := 'sha512WithRSAEncryption';
    saRsaPss: Result := 'RSASSA-PSS';
    saEcdsaSha256: Result := 'ecdsa-with-SHA256';
    saEcdsaSha384: Result := 'ecdsa-with-SHA384';
    saEcdsaSha512: Result := 'ecdsa-with-SHA512';
    saEd25519: Result := 'Ed25519';
  else
    Result := 'unknown';
  end;
end;

function HashAlgorithmName(AHash: THashAlgorithm): string;
begin
  case AHash of
    haSha1: Result := 'SHA-1';
    haSha256: Result := 'SHA-256';
    haSha384: Result := 'SHA-384';
    haSha512: Result := 'SHA-512';
  else
    Result := 'none';
  end;
end;

{ --- AlgorithmIdentifier ---------------------------------------------- }

(* AlgorithmIdentifier ::= SEQUENCE { algorithm OID, parameters ANY OPTIONAL }:
  the OID, and the parameters TLV ('' when absent). *)
procedure ReadAlgorithmIdentifier(R: TAsn1Reader; out AOid, AParams, ADer: string);
var
  N, P: TAsn1Node;
  S: TAsn1Reader;
begin
  N := R.ReadTagged(ASN1_SEQUENCE);
  ADer := R.NodeBytes(N);
  S := R.Enter(N);
  AOid := S.ReadOid();
  AParams := '';
  if not S.AtEnd() then
  begin
    P := S.ReadNode();
    AParams := S.NodeBytes(P);
  end;
  S.ExpectEnd();
end;

{ The DER encoding of NULL. }
function DerNull: string;
begin
  Result := Chr(5) + Chr(0);
end;

{ A hash AlgorithmIdentifier's digest; parameters NULL or absent. }
function HashFromAlgorithmIdentifier(R: TAsn1Reader): THashAlgorithm;
var
  Oid, Params, Der: string;
begin
  ReadAlgorithmIdentifier(R, Oid, Params, Der);
  if (Params <> '') and (Params <> DerNull()) then
    Fail('a hash algorithm has parameters');
  if Oid = OID_SHA1 then
    Result := haSha1
  else if Oid = OID_SHA256 then
    Result := haSha256
  else if Oid = OID_SHA384 then
    Result := haSha384
  else if Oid = OID_SHA512 then
    Result := haSha512
  else
  begin
    Fail('unsupported hash algorithm ' + Oid);
    Result := haNone;
  end;
end;

{ RSASSA-PSS-params (RFC 4055 3.1), into AId. }
procedure ParsePssParams(const AParams: string; var AId: TSignatureAlgorithmId);
var
  R, S, E, M: TAsn1Reader;
  MgfOid: string;
begin
  AId.Hash := haSha1;
  AId.PssMgfHash := haSha1;
  AId.PssSaltLength := 20;
  if AParams = '' then
    Fail('RSASSA-PSS parameters are missing');
  R := TAsn1Reader.Create(AParams);
  S := R.ReadSequence();
  R.ExpectEnd();
  if S.TryReadExplicit(0, E) then
  begin
    AId.Hash := HashFromAlgorithmIdentifier(E);
    E.ExpectEnd();
  end;
  if S.TryReadExplicit(1, E) then
  begin
    M := E.ReadSequence();
    E.ExpectEnd();
    MgfOid := M.ReadOid();
    if MgfOid <> OID_MGF1 then
      Fail('unsupported RSASSA-PSS mask generation function ' + MgfOid);
    AId.PssMgfHash := HashFromAlgorithmIdentifier(M);
    M.ExpectEnd();
  end;
  if S.TryReadExplicit(2, E) then
  begin
    AId.PssSaltLength := Int(E.ReadSmallInt());
    E.ExpectEnd();
    if (AId.PssSaltLength < 0) or (AId.PssSaltLength > 1024) then
      Fail('RSASSA-PSS salt length out of range');
  end;
  if S.TryReadExplicit(3, E) then
  begin
    if E.ReadSmallInt() <> 1 then
      Fail('RSASSA-PSS trailer field must be 1');
    E.ExpectEnd();
  end;
  S.ExpectEnd();
end;

function ReadSignatureAlgorithm(R: TAsn1Reader): TSignatureAlgorithmId;
var
  Params: string;
  NullOrAbsent, Absent: Boolean;
begin
  Result.Kind := saUnknown;
  Result.Hash := haNone;
  Result.PssMgfHash := haNone;
  Result.PssSaltLength := 0;
  ReadAlgorithmIdentifier(R, Result.Oid, Params, Result.Der);
  Absent := Params = '';
  NullOrAbsent := Absent or (Params = DerNull());
  if Result.Oid = OID_SHA256_WITH_RSA then
  begin
    Result.Kind := saRsaPkcs1Sha256;
    Result.Hash := haSha256;
  end
  else if Result.Oid = OID_SHA384_WITH_RSA then
  begin
    Result.Kind := saRsaPkcs1Sha384;
    Result.Hash := haSha384;
  end
  else if Result.Oid = OID_SHA512_WITH_RSA then
  begin
    Result.Kind := saRsaPkcs1Sha512;
    Result.Hash := haSha512;
  end
  else if Result.Oid = OID_SHA1_WITH_RSA then
  begin
    Result.Kind := saRsaPkcs1Sha1;
    Result.Hash := haSha1;
  end
  else if Result.Oid = OID_ECDSA_SHA256 then
  begin
    Result.Kind := saEcdsaSha256;
    Result.Hash := haSha256;
  end
  else if Result.Oid = OID_ECDSA_SHA384 then
  begin
    Result.Kind := saEcdsaSha384;
    Result.Hash := haSha384;
  end
  else if Result.Oid = OID_ECDSA_SHA512 then
  begin
    Result.Kind := saEcdsaSha512;
    Result.Hash := haSha512;
  end
  else if Result.Oid = OID_ED25519 then
    Result.Kind := saEd25519
  else if Result.Oid = OID_RSASSA_PSS then
  begin
    Result.Kind := saRsaPss;
    ParsePssParams(Params, Result);
  end;
  case Result.Kind of
    saRsaPkcs1Sha1, saRsaPkcs1Sha256, saRsaPkcs1Sha384, saRsaPkcs1Sha512:
      if not NullOrAbsent then
        Fail('RSA PKCS #1 signature parameters must be NULL (RFC 4055 5)');
    saEcdsaSha256, saEcdsaSha384, saEcdsaSha512, saEd25519:
      if not Absent then
        Fail('ECDSA and Ed25519 signature parameters must be absent (RFC 5758, RFC 8410)');
  end;
end;

{ --- SubjectPublicKeyInfo --------------------------------------------- }

function StripLeadingZeros(const S: string): string;
var
  I: Int;
begin
  I := 0;
  while (I < Length(S) - 1) and (Byte(S[I]) = 0) do
    I := I + 1;
  Result := Copy(S, I, Length(S) - I);
end;

function TPublicKeyInfo.KeySizeBits: Int;
var
  B, I: Int;
begin
  Result := 0;
  case Algorithm of
    pkRsa, pkRsaPss:
      if Length(RsaModulus) > 0 then
      begin
        B := Byte(RsaModulus[0]);
        I := 0;
        while B > 0 do
        begin
          I := I + 1;
          B := B shr 1;
        end;
        Result := (Length(RsaModulus) - 1) * 8 + I;
      end;
    pkEc:
      case Curve of
        ecP256: Result := 256;
        ecP384: Result := 384;
        ecP521: Result := 521;
      end;
    pkEd25519: Result := 256;
  end;
end;

procedure ParseRsaKey(AKey: TPublicKeyInfo);
var
  R, S: TAsn1Reader;
  N, E: string;
begin
  R := TAsn1Reader.Create(AKey.KeyBits);
  S := R.ReadSequence();
  R.ExpectEnd();
  N := S.ReadIntegerBytes();
  E := S.ReadIntegerBytes();
  S.ExpectEnd();
  if (Byte(N[0]) >= $80) or (Byte(E[0]) >= $80) then
    Fail('an RSA modulus or exponent is negative');
  AKey.RsaModulus := StripLeadingZeros(N);
  AKey.RsaExponent := StripLeadingZeros(E);
  if (AKey.RsaModulus = Chr(0)) or (AKey.RsaExponent = Chr(0)) then
    Fail('an RSA modulus or exponent is zero');
end;

procedure ParseEcKey(AKey: TPublicKeyInfo);
var
  R: TAsn1Reader;
  CoordLen, First: Int;
begin
  if AKey.ParametersDer = '' then
    Fail('an EC public key has no curve');
  R := TAsn1Reader.Create(AKey.ParametersDer);
  if R.PeekTag() <> ASN1_OID then
  begin
    { implicitCurve or specifiedCurve: RFC 5480 2.1.1 forbids both }
    AKey.Curve := ecUnknown;
    AKey.EcPoint := AKey.KeyBits;
    Exit;
  end;
  AKey.CurveOid := R.ReadOid();
  R.ExpectEnd();
  CoordLen := 0;
  if AKey.CurveOid = OID_CURVE_P256 then
  begin
    AKey.Curve := ecP256;
    CoordLen := 32;
  end
  else if AKey.CurveOid = OID_CURVE_P384 then
  begin
    AKey.Curve := ecP384;
    CoordLen := 48;
  end
  else if AKey.CurveOid = OID_CURVE_P521 then
  begin
    AKey.Curve := ecP521;
    CoordLen := 66;
  end
  else
    AKey.Curve := ecUnknown;
  AKey.EcPoint := AKey.KeyBits;
  if CoordLen > 0 then
  begin
    if Length(AKey.EcPoint) = 0 then
      Fail('an EC public key is empty');
    First := Byte(AKey.EcPoint[0]);
    if not (((First = 4) and (Length(AKey.EcPoint) = 1 + 2 * CoordLen)) or
       (((First = 2) or (First = 3)) and (Length(AKey.EcPoint) = 1 + CoordLen))) then
      Fail('an EC public key point has the wrong form or length');
  end;
end;

function ParsePublicKeyInfo(const ADer: string): TPublicKeyInfo;
var
  R, S: TAsn1Reader;
  Dummy: string;
begin
  Result := TPublicKeyInfo.Create();
  Result.Der := ADer;
  R := TAsn1Reader.Create(ADer);
  S := R.ReadSequence();
  R.ExpectEnd();
  ReadAlgorithmIdentifier(S, Result.AlgorithmOid, Result.ParametersDer, Dummy);
  Result.KeyBits := S.ReadBitStringBytes();
  S.ExpectEnd();
  if Result.AlgorithmOid = OID_RSA_ENCRYPTION then
  begin
    Result.Algorithm := pkRsa;
    if (Result.ParametersDer <> DerNull()) and (Result.ParametersDer <> '') then
      Fail('rsaEncryption parameters must be NULL (RFC 3279 2.3.1)');
    ParseRsaKey(Result);
  end
  else if Result.AlgorithmOid = OID_RSASSA_PSS then
  begin
    Result.Algorithm := pkRsaPss;
    ParseRsaKey(Result);
  end
  else if Result.AlgorithmOid = OID_EC_PUBLIC_KEY then
  begin
    Result.Algorithm := pkEc;
    ParseEcKey(Result);
  end
  else if Result.AlgorithmOid = OID_ED25519 then
  begin
    Result.Algorithm := pkEd25519;
    if Result.ParametersDer <> '' then
      Fail('Ed25519 key parameters must be absent (RFC 8410 3)');
    if Length(Result.KeyBits) <> 32 then
      Fail('an Ed25519 public key must be 32 bytes');
    Result.Ed25519Key := Result.KeyBits;
  end
  else
    Result.Algorithm := pkUnknown;
end;

{ --- Names ----------------------------------------------------------- }

constructor TDistinguishedName.Create;
begin
  Attributes := TList<TNameAttribute>.Create();
end;

function ShortAttributeName(const AOid: string): string;
begin
  if AOid = '2.5.4.3' then Result := 'CN'
  else if AOid = '2.5.4.6' then Result := 'C'
  else if AOid = '2.5.4.7' then Result := 'L'
  else if AOid = '2.5.4.8' then Result := 'ST'
  else if AOid = '2.5.4.9' then Result := 'STREET'
  else if AOid = '2.5.4.10' then Result := 'O'
  else if AOid = '2.5.4.11' then Result := 'OU'
  else if AOid = '2.5.4.5' then Result := 'serialNumber'
  else if AOid = '0.9.2342.19200300.100.1.25' then Result := 'DC'
  else if AOid = '0.9.2342.19200300.100.1.1' then Result := 'UID'
  else if AOid = '1.2.840.113549.1.9.1' then Result := 'emailAddress'
  else Result := AOid;
end;

function TDistinguishedName.ToString: string;
var
  I: Int;
  A: TNameAttribute;
begin
  Result := '';
  for I := 0 to Attributes.Count - 1 do
  begin
    A := Attributes[I];
    if I > 0 then
    begin
      if A.RdnIndex = Attributes[I - 1].RdnIndex then
        Result := Result + '+'
      else
        Result := Result + ', ';
    end;
    Result := Result + ShortAttributeName(A.Oid) + '=' + A.Value;
  end;
end;

function TDistinguishedName.CommonName: string;
var
  I: Int;
begin
  Result := '';
  for I := 0 to Attributes.Count - 1 do
    if Attributes[I].Oid = OID_AT_COMMON_NAME then
      Result := Attributes[I].Value;
end;

function TDistinguishedName.IsEmpty: Boolean;
begin
  Result := Attributes.Count = 0;
end;

function TDistinguishedName.SameAs(AOther: TDistinguishedName): Boolean;
begin
  Result := (AOther <> nil) and (Der = AOther.Der);
end;

function IsStringTag(ATag: Int): Boolean;
begin
  case ATag of
    ASN1_UTF8_STRING, ASN1_NUMERIC_STRING, ASN1_PRINTABLE_STRING,
    ASN1_TELETEX_STRING, ASN1_IA5_STRING, ASN1_VISIBLE_STRING,
    ASN1_UNIVERSAL_STRING, ASN1_BMP_STRING:
      Result := True;
  else
    Result := False;
  end;
end;

function ParseName(const ADer: string): TDistinguishedName;
var
  R, Seq, RdnSet, Atv: TAsn1Reader;
  Attr: TNameAttribute;
  Rdn: Int;
  N: TAsn1Node;
begin
  Result := TDistinguishedName.Create();
  Result.Der := ADer;
  R := TAsn1Reader.Create(ADer);
  Seq := R.ReadSequence();
  R.ExpectEnd();
  Rdn := 0;
  while not Seq.AtEnd() do
  begin
    RdnSet := Seq.ReadSet();
    if RdnSet.AtEnd() then
      Fail('a RelativeDistinguishedName is empty');
    while not RdnSet.AtEnd() do
    begin
      Atv := RdnSet.ReadSequence();
      Attr.Oid := Atv.ReadOid();
      Attr.RdnIndex := Rdn;
      if IsStringTag(Atv.PeekTag()) then
        Attr.Value := Atv.ReadString()
      else
      begin
        N := Atv.ReadNode();
        Attr.Value := '#' + HexOf(Atv.NodeBytes(N));
      end;
      Atv.ExpectEnd();
      Result.Attributes.Add(Attr);
    end;
    Rdn := Rdn + 1;
  end;
end;

{ Reads a Name at R's position. }
function ReadName(R: TAsn1Reader): TDistinguishedName;
var
  N: TAsn1Node;
begin
  N := R.ReadTagged(ASN1_SEQUENCE);
  Result := ParseName(R.NodeBytes(N));
end;

{ --- GeneralName ---------------------------------------------------- }

procedure CheckIa5(const S: string);
var
  I: Int;
begin
  for I := 0 to Length(S) - 1 do
    if Byte(S[I]) > 127 then
      Fail('an IA5String name has a byte over 127');
end;

function ReadGeneralName(R: TAsn1Reader): TGeneralName;
var
  N: TAsn1Node;
  E: TAsn1Reader;
  Inner: TAsn1Node;
begin
  N := R.ReadNode();
  case N.Tag of
    $A0: Result.Kind := gnOtherName;
    $81: Result.Kind := gnRfc822Name;
    $82: Result.Kind := gnDnsName;
    $A3: Result.Kind := gnX400Address;
    $A4: Result.Kind := gnDirectoryName;
    $A5: Result.Kind := gnEdiPartyName;
    $86: Result.Kind := gnUri;
    $87: Result.Kind := gnIpAddress;
    $88: Result.Kind := gnRegisteredId;
  else
    Fail('a GeneralName has tag $' + IntToHex(N.Tag, 2));
  end;
  Result.Value := R.Content(N);
  case Result.Kind of
    gnRfc822Name, gnDnsName, gnUri:
      CheckIa5(Result.Value);
    gnDirectoryName:
      begin
        { [4] EXPLICIT Name }
        E := R.Enter(N);
        Inner := E.ReadTagged(ASN1_SEQUENCE);
        E.ExpectEnd();
        Result.Value := E.NodeBytes(Inner);
        ParseName(Result.Value);
      end;
    gnRegisteredId:
      Result.Value := DecodeOidContent(Result.Value);
  end;
end;

{ --- TCertificate --------------------------------------------------- }

constructor TCertificate.Create;
begin
  Extensions := TList<TExtension>.Create();
  ExtKeyUsage := TList<string>.Create();
  SubjectAltNames := TList<TGeneralName>.Create();
  DnsNames := TList<string>.Create();
  IpAddresses := TList<string>.Create();
  PermittedSubtrees := TList<TGeneralName>.Create();
  ExcludedSubtrees := TList<TGeneralName>.Create();
  UnhandledCriticalExtensions := TList<string>.Create();
  PathLenConstraint := -1;
end;

function TCertificate.IsSelfIssued: Boolean;
begin
  Result := Issuer.SameAs(Subject);
end;

function TCertificate.HasKeyUsageBit(AMask: Int): Boolean;
begin
  Result := (KeyUsage and AMask) <> 0;
end;

function TCertificate.HasExtKeyUsageOid(const AOid: string): Boolean;
var
  I: Int;
begin
  Result := False;
  for I := 0 to ExtKeyUsage.Count - 1 do
    if ExtKeyUsage[I] = AOid then
      Exit(True);
end;

function TCertificate.FindExtension(const AOid: string; out AExt: TExtension): Boolean;
var
  I: Int;
begin
  Result := False;
  for I := 0 to Extensions.Count - 1 do
    if Extensions[I].Oid = AOid then
    begin
      AExt := Extensions[I];
      Exit(True);
    end;
end;

function TCertificate.FingerprintSha256: string;
begin
  Result := Sha256Hex(RawDer);
end;

procedure ParseBasicConstraints(C: TCertificate; const AValue: string);
var
  R, S: TAsn1Reader;
  PathLen: Int64;
begin
  R := TAsn1Reader.Create(AValue);
  S := R.ReadSequence();
  R.ExpectEnd();
  C.HasBasicConstraints := True;
  C.IsCA := False;
  if S.PeekTag() = ASN1_BOOLEAN then
  begin
    C.IsCA := S.ReadBoolean();
    if not C.IsCA then
      Fail('basicConstraints encodes the DEFAULT cA FALSE (X.690 11.5)');
  end;
  if S.PeekTag() = ASN1_INTEGER then
  begin
    PathLen := S.ReadSmallInt();
    if (PathLen < 0) or (PathLen > 255) then
      Fail('basicConstraints pathLenConstraint out of range');
    C.PathLenConstraint := Int(PathLen);
  end;
  S.ExpectEnd();
end;

procedure ParseKeyUsage(C: TCertificate; const AValue: string);
var
  R: TAsn1Reader;
  Bits: string;
  Unused, I, NBits: Int;
begin
  R := TAsn1Reader.Create(AValue);
  Bits := R.ReadBitString(Unused);
  R.ExpectEnd();
  C.HasKeyUsage := True;
  C.KeyUsage := 0;
  NBits := Length(Bits) * 8 - Unused;
  if NBits > 9 then
    NBits := 9;
  for I := 0 to NBits - 1 do
    if (Byte(Bits[I div 8]) and ($80 shr (I mod 8))) <> 0 then
      C.KeyUsage := C.KeyUsage or (1 shl I);
end;

procedure ParseExtKeyUsage(C: TCertificate; const AValue: string);
var
  R, S: TAsn1Reader;
begin
  R := TAsn1Reader.Create(AValue);
  S := R.ReadSequence();
  R.ExpectEnd();
  if S.AtEnd() then
    Fail('extKeyUsage is empty');
  C.HasExtKeyUsage := True;
  while not S.AtEnd() do
    C.ExtKeyUsage.Add(S.ReadOid());
end;

procedure ParseSubjectAltName(C: TCertificate; const AValue: string);
var
  R, S: TAsn1Reader;
  G: TGeneralName;
begin
  R := TAsn1Reader.Create(AValue);
  S := R.ReadSequence();
  R.ExpectEnd();
  if S.AtEnd() then
    Fail('subjectAltName is empty (RFC 5280 4.2.1.6)');
  C.HasSubjectAltName := True;
  while not S.AtEnd() do
  begin
    G := ReadGeneralName(S);
    C.SubjectAltNames.Add(G);
    if G.Kind = gnDnsName then
      C.DnsNames.Add(G.Value)
    else if G.Kind = gnIpAddress then
    begin
      if (Length(G.Value) <> 4) and (Length(G.Value) <> 16) then
        Fail('a subjectAltName iPAddress must be 4 or 16 octets');
      C.IpAddresses.Add(G.Value);
    end;
  end;
end;

{ GeneralSubtrees ::= SEQUENCE OF GeneralSubtree, with the [n] implicit
  SEQUENCE tag already entered as R. }
procedure ReadSubtrees(R: TAsn1Reader; AList: TList<TGeneralName>);
var
  S: TAsn1Reader;
  G: TGeneralName;
begin
  if R.AtEnd() then
    Fail('nameConstraints has an empty subtree list');
  while not R.AtEnd() do
  begin
    S := R.ReadSequence();
    G := ReadGeneralName(S);
    { minimum MUST be zero and maximum absent (RFC 5280 4.2.1.10): as DER
      omits the default, neither may be present }
    if not S.AtEnd() then
      Fail('nameConstraints minimum or maximum is not supported');
    if (G.Kind = gnIpAddress) and (Length(G.Value) <> 8) and (Length(G.Value) <> 32) then
      Fail('a nameConstraints iPAddress must be 8 or 32 octets');
    AList.Add(G);
  end;
end;

procedure ParseNameConstraints(C: TCertificate; const AValue: string);
var
  R, S: TAsn1Reader;
begin
  R := TAsn1Reader.Create(AValue);
  S := R.ReadSequence();
  R.ExpectEnd();
  C.HasNameConstraints := True;
  if S.PeekTag() = $A0 then
    ReadSubtrees(S.Enter(S.ReadNode()), C.PermittedSubtrees);
  if S.PeekTag() = $A1 then
    ReadSubtrees(S.Enter(S.ReadNode()), C.ExcludedSubtrees);
  S.ExpectEnd();
  if (C.PermittedSubtrees.Count = 0) and (C.ExcludedSubtrees.Count = 0) then
    Fail('nameConstraints is empty (RFC 5280 4.2.1.10)');
end;

procedure ParseAuthorityKeyId(C: TCertificate; const AValue: string);
var
  R, S: TAsn1Reader;
begin
  R := TAsn1Reader.Create(AValue);
  S := R.ReadSequence();
  R.ExpectEnd();
  if S.PeekTag() = $80 then
    C.AuthorityKeyId := S.Content(S.ReadNode());
  if S.PeekTag() = $A1 then
    S.ReadNode();
  if S.PeekTag() = $82 then
    CheckIntegerContent(S.Content(S.ReadNode()));
  S.ExpectEnd();
end;

procedure ParseSubjectKeyId(C: TCertificate; const AValue: string);
var
  R: TAsn1Reader;
begin
  R := TAsn1Reader.Create(AValue);
  C.SubjectKeyId := R.ReadOctetString();
  R.ExpectEnd();
end;

{ The extensions this unit understands well enough that a critical one is
  not a reason to reject the certificate. }
function IsHandledExtension(const AOid: string): Boolean;
begin
  Result := (AOid = OID_CE_BASIC_CONSTRAINTS) or (AOid = OID_CE_KEY_USAGE) or
    (AOid = OID_CE_EXT_KEY_USAGE) or (AOid = OID_CE_SUBJECT_ALT_NAME) or
    (AOid = OID_CE_NAME_CONSTRAINTS) or (AOid = OID_CE_AUTHORITY_KEY_ID) or
    (AOid = OID_CE_SUBJECT_KEY_ID) or (AOid = OID_CE_CERTIFICATE_POLICIES);
end;

procedure ParseExtensions(C: TCertificate; R: TAsn1Reader);
var
  S, E: TAsn1Reader;
  Ext: TExtension;
  I: Int;
begin
  S := R.ReadSequence();
  R.ExpectEnd();
  if S.AtEnd() then
    Fail('extensions is empty (RFC 5280 4.1)');
  while not S.AtEnd() do
  begin
    E := S.ReadSequence();
    Ext.Oid := E.ReadOid();
    Ext.Critical := False;
    if E.PeekTag() = ASN1_BOOLEAN then
    begin
      Ext.Critical := E.ReadBoolean();
      if not Ext.Critical then
        Fail('an extension encodes the DEFAULT critical FALSE (X.690 11.5)');
    end;
    Ext.Value := E.ReadOctetString();
    E.ExpectEnd();
    for I := 0 to C.Extensions.Count - 1 do
      if C.Extensions[I].Oid = Ext.Oid then
        Fail('extension ' + Ext.Oid + ' appears twice (RFC 5280 4.2)');
    C.Extensions.Add(Ext);
    if Ext.Oid = OID_CE_BASIC_CONSTRAINTS then
      ParseBasicConstraints(C, Ext.Value)
    else if Ext.Oid = OID_CE_KEY_USAGE then
      ParseKeyUsage(C, Ext.Value)
    else if Ext.Oid = OID_CE_EXT_KEY_USAGE then
      ParseExtKeyUsage(C, Ext.Value)
    else if Ext.Oid = OID_CE_SUBJECT_ALT_NAME then
      ParseSubjectAltName(C, Ext.Value)
    else if Ext.Oid = OID_CE_NAME_CONSTRAINTS then
      ParseNameConstraints(C, Ext.Value)
    else if Ext.Oid = OID_CE_AUTHORITY_KEY_ID then
      ParseAuthorityKeyId(C, Ext.Value)
    else if Ext.Oid = OID_CE_SUBJECT_KEY_ID then
      ParseSubjectKeyId(C, Ext.Value);
    if Ext.Critical and not IsHandledExtension(Ext.Oid) then
      C.UnhandledCriticalExtensions.Add(Ext.Oid);
  end;
end;

procedure ParseInto(C: TCertificate; const ADer: string);
var
  R, Cert, Tbs, V, Validity, Ext: TAsn1Reader;
  TbsNode, SpkiNode: TAsn1Node;
  TbsAlg: TSignatureAlgorithmId;
  Ver: Int64;
begin
  C.RawDer := ADer;
  R := TAsn1Reader.Create(ADer);
  Cert := R.ReadSequence();
  R.ExpectEnd();
  TbsNode := Cert.ReadTagged(ASN1_SEQUENCE);
  C.TbsDer := Cert.NodeBytes(TbsNode);
  C.SignatureAlgorithm := ReadSignatureAlgorithm(Cert);
  C.SignatureValue := Cert.ReadBitStringBytes();
  Cert.ExpectEnd();

  Tbs := Cert.Enter(TbsNode);
  C.Version := 1;
  if Tbs.TryReadExplicit(0, V) then
  begin
    Ver := V.ReadSmallInt();
    V.ExpectEnd();
    if (Ver < 0) or (Ver > 2) then
      Fail('unknown certificate version ' + IntToStr(Ver + 1));
    C.Version := Int(Ver) + 1;
  end;
  C.SerialNumber := Tbs.ReadIntegerBytes();
  TbsAlg := ReadSignatureAlgorithm(Tbs);
  if TbsAlg.Der <> C.SignatureAlgorithm.Der then
    Fail('the signature algorithm differs inside and outside tbsCertificate (RFC 5280 4.1.1.2)');
  C.Issuer := ReadName(Tbs);
  Validity := Tbs.ReadSequence();
  C.NotBefore := Validity.ReadTime();
  C.NotAfter := Validity.ReadTime();
  Validity.ExpectEnd();
  C.Subject := ReadName(Tbs);
  SpkiNode := Tbs.ReadTagged(ASN1_SEQUENCE);
  C.PublicKey := ParsePublicKeyInfo(Tbs.NodeBytes(SpkiNode));
  if Tbs.PeekTag() = $81 then
  begin
    if C.Version < 2 then
      Fail('issuerUniqueID in a version 1 certificate');
    Tbs.ReadNode();
  end;
  if Tbs.PeekTag() = $82 then
  begin
    if C.Version < 2 then
      Fail('subjectUniqueID in a version 1 certificate');
    Tbs.ReadNode();
  end;
  if Tbs.TryReadExplicit(3, Ext) then
  begin
    if C.Version <> 3 then
      Fail('extensions in a certificate before version 3');
    ParseExtensions(C, Ext);
  end;
  Tbs.ExpectEnd();
end;

function ParseCertificate(const ADer: string): TCertificate;
begin
  Result := TCertificate.Create();
  try
    ParseInto(Result, ADer);
  except
    on E: EAsn1Error do
      raise EX509Error.Create('X.509: malformed certificate: ' + E.Message);
  end;
end;

{ --- PEM ------------------------------------------------------------ }

const
  PEM_BEGIN = '-----BEGIN ';
  PEM_DASHES = '-----';
  PEM_CERT_LABEL = 'CERTIFICATE';

function FindFrom(const ANeedle, AHay: string; AFrom: Int): Int;
var
  I, J, N, M: Int;
  Ok: Boolean;
begin
  N := Length(AHay);
  M := Length(ANeedle);
  for I := AFrom to N - M do
  begin
    Ok := True;
    for J := 0 to M - 1 do
      if AHay[I + J] <> ANeedle[J] then
      begin
        Ok := False;
        Break;
      end;
    if Ok then
      Exit(I);
  end;
  Result := -1;
end;

{ Strict base64 body: alphabet and whitespace, '=' only as padding. }
function DecodePemBody(const ABody: string): string;
var
  I, C, Count, Pad: Int;
begin
  Count := 0;
  Pad := 0;
  for I := 0 to Length(ABody) - 1 do
  begin
    C := Byte(ABody[I]);
    if (C = 32) or (C = 9) or (C = 10) or (C = 13) then
      Continue;
    if C = Ord('=') then
    begin
      Pad := Pad + 1;
      Count := Count + 1;
      Continue;
    end;
    if Pad > 0 then
      Fail('PEM base64 has data after padding');
    if not (((C >= Ord('A')) and (C <= Ord('Z'))) or ((C >= Ord('a')) and (C <= Ord('z'))) or
       ((C >= Ord('0')) and (C <= Ord('9'))) or (C = Ord('+')) or (C = Ord('/'))) then
      Fail('PEM base64 has an invalid character');
    Count := Count + 1;
  end;
  if (Count mod 4 <> 0) or (Pad > 2) or (Count = 0) then
    Fail('PEM base64 has a bad length or padding');
  Result := Base64Decode(ABody);
end;

function PemCertificateBlocks(const APem: string): TList<string>;
var
  P, LabelEnd, BodyStart, EndPos: Int;
  LabelText, EndMarker: string;
begin
  Result := TList<string>.Create();
  P := 0;
  while True do
  begin
    P := FindFrom(PEM_BEGIN, APem, P);
    if P < 0 then
      Break;
    LabelEnd := FindFrom(PEM_DASHES, APem, P + Length(PEM_BEGIN));
    if LabelEnd < 0 then
      Fail('a PEM BEGIN line is not terminated');
    LabelText := Copy(APem, P + Length(PEM_BEGIN), LabelEnd - P - Length(PEM_BEGIN));
    BodyStart := LabelEnd + Length(PEM_DASHES);
    EndMarker := '-----END ' + LabelText + PEM_DASHES;
    EndPos := FindFrom(EndMarker, APem, BodyStart);
    if EndPos < 0 then
      Fail('a PEM ' + LabelText + ' block has no END line');
    if LabelText = PEM_CERT_LABEL then
      Result.Add(DecodePemBody(Copy(APem, BodyStart, EndPos - BodyStart)));
    P := EndPos + Length(EndMarker);
  end;
end;

function ParsePemCertificates(const APem: string): TList<TCertificate>;
var
  Blocks: TList<string>;
  I: Int;
begin
  Result := TList<TCertificate>.Create();
  Blocks := PemCertificateBlocks(APem);
  for I := 0 to Blocks.Count - 1 do
    Result.Add(ParseCertificate(Blocks[I]));
end;

function LoadCertificatesFromFile(const APath: string): TList<TCertificate>;
var
  Data: string;
begin
  if not FileExists(APath) then
    Fail('no certificate file ' + APath);
  Data := ReadFile(APath);
  if (Length(Data) > 0) and (Byte(Data[0]) = ASN1_SEQUENCE) then
  begin
    Result := TList<TCertificate>.Create();
    Result.Add(ParseCertificate(Data));
  end
  else
    Result := ParsePemCertificates(Data);
end;

function CertificateToPem(const ADer: string): string;
var
  B64: string;
  I: Int;
begin
  B64 := Base64Encode(ADer);
  Result := '-----BEGIN CERTIFICATE-----' + #10;
  I := 0;
  while I < Length(B64) do
  begin
    Result := Result + Copy(B64, I, 64) + #10;
    I := I + 64;
  end;
  Result := Result + '-----END CERTIFICATE-----' + #10;
end;

end.
