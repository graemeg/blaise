{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.PrivateKey - private keys read from PEM or DER, for the
  signing code (a TLS server's certificate key).

    Key := LoadPrivateKeyFromFile('server.key');
    try
      ... TRsaPrivateKey.Create(Key) / Ed25519 / ECDSA signers ...
    finally
      Key.Free();     // wipes the secrets
    end;

  Formats, by PEM label (RFC 7468):

    * 'PRIVATE KEY': PKCS#8 OneAsymmetricKey (RFC 5208, RFC 5958), the
      OpenSSL 3 default, holding an rsaEncryption RSAPrivateKey, an
      id-ecPublicKey ECPrivateKey (RFC 5915) on a named curve, or an
      id-Ed25519 CurvePrivateKey (RFC 8410);
    * 'RSA PRIVATE KEY': PKCS#1 RSAPrivateKey (RFC 8017 A.1.2), two primes
      only;
    * 'EC PRIVATE KEY': SEC1 ECPrivateKey (RFC 5915) with its namedCurve;
      an 'EC PARAMETERS' block before it, as openssl ecparam -genkey writes,
      is skipped like any other non-key block.

  A DER file is read as PKCS#8.  Refused, with EPrivateKeyError: encrypted
  keys ('ENCRYPTED PRIVATE KEY' and legacy Proc-Type: 4,ENCRYPTED PEM),
  multi-prime RSA, id-RSASSA-PSS keys, curves other than P-256 and P-384,
  PEM with no key or more than one.

  Checks here are structural (strict DER, versions, lengths, curves).  The
  numeric checks that need modular arithmetic (n = p q, 0 < d < n, the key
  matching its certificate) belong to the signers, which run them when a
  key is turned into one.

  Secrets.  The base64 of a key is decoded without a branch or table
  index on the data, and every intermediate copy this unit makes (the
  file, the decoded DER, the integers' raw octets) is wiped once parsed.
  TPrivateKeyInfo wipes its secret fields in Wipe and on destruction.  A
  caller that passes PEM text to ParsePrivateKeyPem owns that copy and
  must wipe it; LoadPrivateKeyFromFile owns, and wipes, its own. }

unit Security.PrivateKey;

interface

uses
  SysUtils, Generics.Collections, Security.X509;

type
  EPrivateKeyError = class(Exception);

  { One PEM block: its label, decoded body and whether it carried RFC 1421
    headers (Proc-Type and friends) before the base64. }
  TPemBlock = record
    BlockLabel: string;
    Der: string;
    HasHeaders: Boolean;
    Headers: string;
  end;

  { The fields of a private key.  Integers are big-endian unsigned
    without leading zero octets, except EcPrivateKey, which is the full
    width of the curve's order (RFC 5915).  Only the fields of Algorithm
    are set. }
  TPrivateKeyInfo = class
  public
    { pkRsa, pkEc or pkEd25519 }
    Algorithm: TPublicKeyAlgorithm;
    { RSA (RFC 8017 3.2, second representation) }
    RsaModulus: string;
    RsaPublicExponent: string;
    RsaPrivateExponent: string;
    RsaPrime1: string;
    RsaPrime2: string;
    RsaExponent1: string;
    RsaExponent2: string;
    RsaCoefficient: string;
    { EC: the curve, the scalar d and the public point (SEC 1 encoding,
      '' when the key did not carry it) }
    Curve: TEllipticCurve;
    EcPrivateKey: string;
    EcPublicPoint: string;
    { Ed25519: the 32-byte seed and, from a version 2 PKCS#8 key, the
      public key ('' when absent) }
    Ed25519Seed: string;
    Ed25519PublicKey: string;
    { Wipes the secrets. }
    destructor Destroy; override;
    { Zeroes and empties every secret field. }
    procedure Wipe;
    { The modulus bits for RSA, the curve's for EC, 256 for Ed25519. }
    function KeySizeBits: Int;
  end;

{ Every PEM block of APem, in order.  Raises EPrivateKeyError for a block
  with no END line or a body that is not strict base64. }
function PemBlocks(const APem: string): TList<TPemBlock>;

{ The one private key in APem; other blocks are ignored. }
function ParsePrivateKeyPem(const APem: string): TPrivateKeyInfo;

{ A DER PKCS#8 private key. }
function ParsePrivateKeyDer(const ADer: string): TPrivateKeyInfo;

{ The private key in the PEM or DER file APath; errors name the file. }
function LoadPrivateKeyFromFile(const APath: string): TPrivateKeyInfo;

{ Zeroes the bytes of S and empties it.  S must be the only reference to
  its buffer (a fresh Copy, a decoded or read string): an assignment
  shares a string's bytes, so wiping one copy wipes every other. }
procedure WipeSecretString(var S: string);

implementation

uses
  Security.Asn1;

type
  PByte = ^Byte;

const
  OID_RSA_ENCRYPTION = '1.2.840.113549.1.1.1';
  OID_RSASSA_PSS = '1.2.840.113549.1.1.10';
  OID_EC_PUBLIC_KEY = '1.2.840.10045.2.1';
  OID_ED25519 = '1.3.101.112';
  OID_CURVE_P256 = '1.2.840.10045.3.1.7';
  OID_CURVE_P384 = '1.3.132.0.34';

  PEM_BEGIN = '-----BEGIN ';
  PEM_END = '-----END ';
  PEM_DASHES = '-----';

  DECRYPT_HINT = 'encrypted private keys are not supported; decrypt the key first, ' +
    'for example with: openssl pkey -in key.pem -out plain.pem';

procedure Fail(const AMsg: string);
begin
  raise EPrivateKeyError.Create('private key: ' + AMsg);
end;

procedure WipeSecretString(var S: string);
var
  P: PByte;
  I: Int;
begin
  if Length(S) > 0 then
  begin
    P := PByte(Pointer(S));
    for I := 0 to Length(S) - 1 do
    begin
      P^ := 0;
      P := P + 1;
    end;
  end;
  S := '';
end;

{ ---- constant-time base64 ---------------------------------------------- }

{ 1 when A < B, else 0, for 0 <= A, B < 2^62; no branch. }
function CtLess(A, B: Int64): Int64;
begin
  Result := Int64(UInt64(A - B) shr 63);
end;

{ 1 when ALo <= C <= AHi, else 0; no branch. }
function CtInRange(C, ALo, AHi: Int64): Int64;
begin
  Result := (1 - CtLess(C, ALo)) and (1 - CtLess(AHi, C));
end;

{ The base64 digit C, 0..63, and AValid 1 when C is one; no branch or
  table index depends on C. }
function CtB64Value(C: Int64; out AValid: Int64): Int64;
var
  U, L, D, Plus, Slash: Int64;
begin
  U := CtInRange(C, 65, 90);
  L := CtInRange(C, 97, 122);
  D := CtInRange(C, 48, 57);
  Plus := CtInRange(C, 43, 43);
  Slash := CtInRange(C, 47, 47);
  AValid := U or L or D or Plus or Slash;
  Result := (U * (C - 65)) + (L * (C - 71)) + (D * (C + 4)) + (Plus * 62) + (Slash * 63);
end;

{ Strict base64 (whitespace allowed between digits, '=' only as final
  padding).  Which bytes are whitespace or padding steers the loop: that
  is the layout of the text, not the key. }
function DecodeBase64Body(const ABody: string): string;
var
  I, N, Pad, Digits: Int;
  C, V, Valid, AllValid, Acc: Int64;
  Quad: array[0..3] of Int64;
  Q, OutPos: Int;
begin
  Digits := 0;
  Pad := 0;
  for I := 0 to Length(ABody) - 1 do
  begin
    C := Byte(ABody[I]);
    if (C = 32) or (C = 9) or (C = 10) or (C = 13) then
      Continue;
    if C = 61 then
      Pad := Pad + 1
    else
    begin
      if Pad > 0 then
        Fail('PEM base64 has data after its padding');
      Digits := Digits + 1;
    end;
  end;
  N := Digits + Pad;
  if (N = 0) or (N mod 4 <> 0) or (Pad > 2) then
    Fail('PEM base64 has a bad length or padding');
  SetLength(Result, (N div 4) * 3 - Pad);
  AllValid := 1;
  Q := 0;
  OutPos := 0;
  for I := 0 to Length(ABody) - 1 do
  begin
    C := Byte(ABody[I]);
    if (C = 32) or (C = 9) or (C = 10) or (C = 13) or (C = 61) then
      Continue;
    V := CtB64Value(C, Valid);
    AllValid := AllValid and Valid;
    Quad[Q] := V;
    Q := Q + 1;
    if Q = 4 then
    begin
      Acc := (Quad[0] shl 18) or (Quad[1] shl 12) or (Quad[2] shl 6) or Quad[3];
      Result[OutPos] := Chr((Acc shr 16) and $FF);
      Result[OutPos + 1] := Chr((Acc shr 8) and $FF);
      Result[OutPos + 2] := Chr(Acc and $FF);
      OutPos := OutPos + 3;
      Q := 0;
    end;
  end;
  { the final, padded quantum }
  if Q = 3 then
  begin
    Acc := (Quad[0] shl 18) or (Quad[1] shl 12) or (Quad[2] shl 6);
    Result[OutPos] := Chr((Acc shr 16) and $FF);
    Result[OutPos + 1] := Chr((Acc shr 8) and $FF);
  end
  else if Q = 2 then
  begin
    Acc := (Quad[0] shl 18) or (Quad[1] shl 12);
    Result[OutPos] := Chr((Acc shr 16) and $FF);
  end;
  Quad[0] := 0;
  Quad[1] := 0;
  Quad[2] := 0;
  Quad[3] := 0;
  Acc := 0;
  if AllValid <> 1 then
  begin
    WipeSecretString(Result);
    Fail('PEM base64 has an invalid character');
  end;
end;

{ ---- PEM ----------------------------------------------------------------- }

function FindFrom(const ANeedle, AHay: string; AFrom: Int): Int;
var
  I, J: Int;
  Ok: Boolean;
begin
  for I := AFrom to Length(AHay) - Length(ANeedle) do
  begin
    Ok := True;
    for J := 0 to Length(ANeedle) - 1 do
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

function PemBlocks(const APem: string): TList<TPemBlock>;
var
  P, LabelEnd, BodyStart, EndPos, Colon, LineEnd, BlankLine: Int;
  LabelText, EndMarker, Body: string;
  Block: TPemBlock;
begin
  Result := TList<TPemBlock>.Create();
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
    EndMarker := PEM_END + LabelText + PEM_DASHES;
    EndPos := FindFrom(EndMarker, APem, BodyStart);
    if EndPos < 0 then
      Fail('a PEM ' + LabelText + ' block has no END line');
    Body := Copy(APem, BodyStart, EndPos - BodyStart);
    Block.BlockLabel := LabelText;
    Block.HasHeaders := False;
    Block.Headers := '';
    Block.Der := '';
    { RFC 1421 headers: 'Name: value' lines, then a blank line }
    Colon := FindFrom(':', Body, 0);
    if Colon >= 0 then
    begin
      Block.HasHeaders := True;
      BlankLine := FindFrom(#10 + #10, Body, 0);
      if BlankLine < 0 then
      begin
        BlankLine := FindFrom(#13 + #10 + #13 + #10, Body, 0);
        if BlankLine >= 0 then
          LineEnd := BlankLine + 4
        else
          LineEnd := Length(Body);
      end
      else
        LineEnd := BlankLine + 2;
      if BlankLine < 0 then
        BlankLine := Length(Body);
      Block.Headers := Copy(Body, 0, BlankLine);
      Body := Copy(Body, LineEnd, Length(Body) - LineEnd);
    end;
    if (not Block.HasHeaders) or (Body <> '') then
      Block.Der := DecodeBase64Body(Body);
    WipeSecretString(Body);
    Result.Add(Block);
    P := EndPos + Length(EndMarker);
  end;
end;

{ ---- DER ----------------------------------------------------------------- }

{ The next INTEGER as an unsigned magnitude without leading zeros; a
  negative or empty one fails.  The raw octets are wiped. }
function ReadUnsigned(R: TAsn1Reader; const AWhat: string): string;
var
  Raw: string;
  I: Int;
begin
  Raw := R.ReadIntegerBytes();
  if (Raw = '') or (Byte(Raw[0]) >= $80) then
  begin
    WipeSecretString(Raw);
    Fail(AWhat + ' is not a positive INTEGER');
  end;
  I := 0;
  while (I < Length(Raw) - 1) and (Byte(Raw[I]) = 0) do
    I := I + 1;
  Result := Copy(Raw, I, Length(Raw) - I);
  WipeSecretString(Raw);
  if (Length(Result) = 1) and (Byte(Result[0]) = 0) then
    Fail(AWhat + ' is zero');
end;

procedure ReadAlgorithm(R: TAsn1Reader; out AOid, AParams: string);
var
  S: TAsn1Reader;
  Node: TAsn1Node;
begin
  S := R.ReadSequence();
  AOid := S.ReadOid();
  AParams := '';
  if not S.AtEnd() then
  begin
    Node := S.ReadNode();
    AParams := S.NodeBytes(Node);
  end;
  S.ExpectEnd();
end;

function CurveOfOid(const AOid: string): TEllipticCurve;
begin
  if AOid = OID_CURVE_P256 then
    Result := ecP256
  else if AOid = OID_CURVE_P384 then
    Result := ecP384
  else
    Fail('the curve ' + AOid + ' is not supported (P-256 and P-384 are)');
end;

function CurveBytes(ACurve: TEllipticCurve): Int;
begin
  if ACurve = ecP384 then
    Result := 48
  else
    Result := 32;
end;

{ RSAPrivateKey (RFC 8017 A.1.2) into AKey. }
procedure ParseRsaPrivateKey(const ADer: string; AKey: TPrivateKeyInfo);
var
  R, S: TAsn1Reader;
  Version: Int64;
  NLen: Int;
begin
  R := TAsn1Reader.Create(ADer);
  S := R.ReadSequence();
  R.ExpectEnd();
  Version := S.ReadSmallInt();
  if Version = 1 then
    Fail('multi-prime RSA keys are not supported');
  if Version <> 0 then
    Fail('RSAPrivateKey version ' + IntToStr(Version) + ' is not 0');
  AKey.Algorithm := pkRsa;
  AKey.RsaModulus := ReadUnsigned(S, 'the RSA modulus');
  AKey.RsaPublicExponent := ReadUnsigned(S, 'the RSA public exponent');
  AKey.RsaPrivateExponent := ReadUnsigned(S, 'the RSA private exponent');
  AKey.RsaPrime1 := ReadUnsigned(S, 'the RSA prime p');
  AKey.RsaPrime2 := ReadUnsigned(S, 'the RSA prime q');
  AKey.RsaExponent1 := ReadUnsigned(S, 'the RSA exponent dP');
  AKey.RsaExponent2 := ReadUnsigned(S, 'the RSA exponent dQ');
  AKey.RsaCoefficient := ReadUnsigned(S, 'the RSA coefficient qInv');
  if not S.AtEnd() then
    Fail('multi-prime RSA keys are not supported');
  S.ExpectEnd();
  NLen := Length(AKey.RsaModulus);
  if (Byte(AKey.RsaModulus[NLen - 1]) and 1) = 0 then
    Fail('the RSA modulus is even');
  if (Byte(AKey.RsaPublicExponent[Length(AKey.RsaPublicExponent) - 1]) and 1) = 0 then
    Fail('the RSA public exponent is even');
  if (Length(AKey.RsaPrivateExponent) > NLen) or (Length(AKey.RsaPrime1) > NLen) or
     (Length(AKey.RsaPrime2) > NLen) or (Length(AKey.RsaExponent1) > Length(AKey.RsaPrime1)) or
     (Length(AKey.RsaExponent2) > Length(AKey.RsaPrime2)) or
     (Length(AKey.RsaCoefficient) > Length(AKey.RsaPrime1)) or
     (Length(AKey.RsaPrime1) + Length(AKey.RsaPrime2) < NLen) or
     (Length(AKey.RsaPrime1) + Length(AKey.RsaPrime2) > NLen + 1) then
    Fail('the RSA key components have inconsistent sizes');
end;

{ ECPrivateKey (RFC 5915) into AKey.  ACurve is the curve the PKCS#8
  algorithm names (ecNone in SEC1, where the key's own parameters must). }
procedure ParseEcPrivateKey(const ADer: string; ACurve: TEllipticCurve; AKey: TPrivateKeyInfo);
var
  R, S, T: TAsn1Reader;
  Curve: TEllipticCurve;
  Oid: string;
begin
  R := TAsn1Reader.Create(ADer);
  S := R.ReadSequence();
  R.ExpectEnd();
  if S.ReadSmallInt() <> 1 then
    Fail('ECPrivateKey version is not 1');
  AKey.Algorithm := pkEc;
  AKey.EcPrivateKey := S.ReadOctetString();
  Curve := ACurve;
  if S.TryReadExplicit(0, T) then
  begin
    Oid := T.ReadOid();
    T.ExpectEnd();
    if (ACurve <> ecNone) and (CurveOfOid(Oid) <> ACurve) then
      Fail('the ECPrivateKey curve differs from the PKCS#8 algorithm''s');
    Curve := CurveOfOid(Oid);
  end;
  if Curve = ecNone then
    Fail('the EC private key names no curve');
  AKey.Curve := Curve;
  if S.TryReadExplicit(1, T) then
  begin
    AKey.EcPublicPoint := T.ReadBitStringBytes();
    T.ExpectEnd();
    if Length(AKey.EcPublicPoint) <> 1 + 2 * CurveBytes(Curve) then
      Fail('the EC public key is not an uncompressed point');
  end;
  S.ExpectEnd();
  if Length(AKey.EcPrivateKey) <> CurveBytes(Curve) then
    Fail('the EC private key is not ' + IntToStr(CurveBytes(Curve)) + ' bytes');
end;

function ParsePrivateKeyDer(const ADer: string): TPrivateKeyInfo;
var
  R, S, Inner: TAsn1Reader;
  Version: Int64;
  Oid, Params, PrivOctets, Seed: string;
  Node: TAsn1Node;
  ParamReader: TAsn1Reader;
begin
  Result := TPrivateKeyInfo.Create();
  PrivOctets := '';
  try
    try
      R := TAsn1Reader.Create(ADer);
      S := R.ReadSequence();
      R.ExpectEnd();
      Version := S.ReadSmallInt();
      if (Version <> 0) and (Version <> 1) then
        Fail('PKCS#8 version ' + IntToStr(Version) + ' is not 0 or 1');
      ReadAlgorithm(S, Oid, Params);
      PrivOctets := S.ReadOctetString();
      { attributes [0] IMPLICIT, ignored }
      if S.PeekTag() = $A0 then
        S.ReadNode();
      { publicKey [1] IMPLICIT BIT STRING (version 2 only) }
      if S.PeekTag() = $81 then
      begin
        if Version <> 1 then
          Fail('a version 1 PKCS#8 key carries a public key');
        Node := S.ReadNode();
        Result.Ed25519PublicKey := S.Content(Node);
        if (Result.Ed25519PublicKey = '') or (Byte(Result.Ed25519PublicKey[0]) <> 0) then
          Fail('the PKCS#8 public key BIT STRING is not whole octets');
        Result.Ed25519PublicKey := Copy(Result.Ed25519PublicKey, 1, Length(Result.Ed25519PublicKey) - 1);
      end;
      S.ExpectEnd();
      if Oid = OID_RSA_ENCRYPTION then
      begin
        if (Params <> '') and (Params <> Chr(ASN1_NULL) + Chr(0)) then
          Fail('rsaEncryption parameters must be NULL');
        ParseRsaPrivateKey(PrivOctets, Result);
        Result.Ed25519PublicKey := '';
      end
      else if Oid = OID_RSASSA_PSS then
        Fail('RSASSA-PSS-only (id-RSASSA-PSS) keys are not supported; use an rsaEncryption key')
      else if Oid = OID_EC_PUBLIC_KEY then
      begin
        if Params = '' then
          Fail('the EC key algorithm names no curve');
        ParamReader := TAsn1Reader.Create(Params);
        if ParamReader.PeekTag() <> ASN1_OID then
          Fail('EC keys with explicit curve parameters are not supported');
        ParseEcPrivateKey(PrivOctets, CurveOfOid(ParamReader.ReadOid()), Result);
        Result.Ed25519PublicKey := '';
      end
      else if Oid = OID_ED25519 then
      begin
        if Params <> '' then
          Fail('Ed25519 key parameters must be absent (RFC 8410 3)');
        Inner := TAsn1Reader.Create(PrivOctets);
        Seed := Inner.ReadOctetString();
        Inner.ExpectEnd();
        if Length(Seed) <> 32 then
        begin
          WipeSecretString(Seed);
          Fail('an Ed25519 private key is 32 bytes');
        end;
        Result.Algorithm := pkEd25519;
        { the field takes over the buffer: no copy is left to wipe }
        Result.Ed25519Seed := Seed;
        Seed := '';
        if (Result.Ed25519PublicKey <> '') and (Length(Result.Ed25519PublicKey) <> 32) then
          Fail('an Ed25519 public key is 32 bytes');
      end
      else
        Fail('the key algorithm ' + Oid + ' is not supported');
    except
      on E: EAsn1Error do
      begin
        Result.Free();
        Fail('malformed DER: ' + E.Message);
      end;
      on E: EPrivateKeyError do
      begin
        Result.Free();
        raise;
      end;
    end;
  finally
    WipeSecretString(PrivOctets);
  end;
end;

function ParsePkcs1Der(const ADer: string): TPrivateKeyInfo;
begin
  Result := TPrivateKeyInfo.Create();
  try
    ParseRsaPrivateKey(ADer, Result);
  except
    on E: EAsn1Error do
    begin
      Result.Free();
      Fail('malformed DER: ' + E.Message);
    end;
    on E: EPrivateKeyError do
    begin
      Result.Free();
      raise;
    end;
  end;
end;

function ParseSec1Der(const ADer: string): TPrivateKeyInfo;
begin
  Result := TPrivateKeyInfo.Create();
  try
    ParseEcPrivateKey(ADer, ecNone, Result);
  except
    on E: EAsn1Error do
    begin
      Result.Free();
      Fail('malformed DER: ' + E.Message);
    end;
    on E: EPrivateKeyError do
    begin
      Result.Free();
      raise;
    end;
  end;
end;

function IsKeyLabel(const ALabel: string): Boolean;
begin
  Result := (ALabel = 'PRIVATE KEY') or (ALabel = 'RSA PRIVATE KEY') or
    (ALabel = 'EC PRIVATE KEY') or (ALabel = 'ENCRYPTED PRIVATE KEY');
end;

function ParsePrivateKeyPem(const APem: string): TPrivateKeyInfo;
var
  Blocks: TList<TPemBlock>;
  I, Found: Int;
  B: TPemBlock;
begin
  Result := nil;
  Blocks := PemBlocks(APem);
  try
    Found := -1;
    for I := 0 to Blocks.Count - 1 do
      if IsKeyLabel(Blocks[I].BlockLabel) then
      begin
        if Found >= 0 then
          Fail('the PEM holds more than one private key');
        Found := I;
      end;
    if Found < 0 then
      Fail('the PEM holds no private key');
    B := Blocks[Found];
    if (B.BlockLabel = 'ENCRYPTED PRIVATE KEY') or
       (B.HasHeaders and (FindFrom('ENCRYPTED', B.Headers, 0) >= 0)) then
      Fail(DECRYPT_HINT);
    if B.HasHeaders then
      Fail('PEM headers are not supported in a private key block');
    if B.BlockLabel = 'PRIVATE KEY' then
      Result := ParsePrivateKeyDer(B.Der)
    else if B.BlockLabel = 'RSA PRIVATE KEY' then
      Result := ParsePkcs1Der(B.Der)
    else
      Result := ParseSec1Der(B.Der);
  finally
    for I := 0 to Blocks.Count - 1 do
    begin
      B := Blocks[I];
      WipeSecretString(B.Der);
    end;
    WipeSecretString(B.Der);
    Blocks.Free();
  end;
end;

function LoadPrivateKeyFromFile(const APath: string): TPrivateKeyInfo;
var
  Data: string;
begin
  if not FileExists(APath) then
    Fail('no key file ' + APath);
  Data := ReadFile(APath);
  try
    try
      if (Length(Data) > 0) and (Byte(Data[0]) = ASN1_SEQUENCE) then
        Result := ParsePrivateKeyDer(Data)
      else
        Result := ParsePrivateKeyPem(Data);
    except
      on E: EPrivateKeyError do
        raise EPrivateKeyError.Create(E.Message + ' (in ' + APath + ')');
    end;
  finally
    WipeSecretString(Data);
  end;
end;

{ TPrivateKeyInfo }

destructor TPrivateKeyInfo.Destroy;
begin
  Self.Wipe();
  inherited Destroy();
end;

procedure TPrivateKeyInfo.Wipe;
begin
  WipeSecretString(RsaPrivateExponent);
  WipeSecretString(RsaPrime1);
  WipeSecretString(RsaPrime2);
  WipeSecretString(RsaExponent1);
  WipeSecretString(RsaExponent2);
  WipeSecretString(RsaCoefficient);
  WipeSecretString(EcPrivateKey);
  WipeSecretString(Ed25519Seed);
end;

function TPrivateKeyInfo.KeySizeBits: Int;
var
  B: Int;
begin
  case Algorithm of
    pkRsa:
      begin
        Result := 0;
        if RsaModulus = '' then
          Exit;
        B := Byte(RsaModulus[0]);
        Result := (Length(RsaModulus) - 1) * 8;
        while B > 0 do
        begin
          Result := Result + 1;
          B := B shr 1;
        end;
      end;
    pkEc:
      Result := CurveBytes(Curve) * 8;
    pkEd25519:
      Result := 256;
  else
    Result := 0;
  end;
end;

end.
