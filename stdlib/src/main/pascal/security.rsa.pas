{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Blaise stdlib - RSA signature verification (RFC 8017).

  RSASSA-PSS (section 8.1.2, EMSA-PSS-VERIFY 9.1.2, MGF1 B.2.1), which TLS
  1.3 requires for CertificateVerify, and RSASSA-PKCS1-v1_5 (section 8.2.2,
  EMSA-PKCS1-v1_5 9.2), which certificate chains still carry, each with any
  of the digests SHA-256, SHA-384 and SHA-512 given as a THashDigestClass
  (TSha256Digest ...); PSS uses the same digest for MGF1, as TLS 1.3 and
  X.509 RSASSA-PSS parameters in practice do.

  PKCS#1 v1.5 is checked by building the expected encoding
  00 01 FF..FF 00 || DigestInfo || H and comparing it whole, never by parsing
  the recovered block, which is how Bleichenbacher-style forgeries against
  lenient parsers work.  The DigestInfo is the DER one with the NULL
  parameter (RFC 8017 9.2 note 1); the form without NULL is rejected.

  Keys.  A modulus below RSA_MIN_MODULUS_BITS (2048) is refused: 1024-bit RSA
  is within reach of a well-funded attacker, and the CA/Browser Forum has
  required 2048 bits since 2014.  Pass a smaller AMinBits only to check old
  signatures knowingly.  The exponent must be odd, at least 3 and below the
  modulus.  Moduli up to 8192 bits are supported.

  Verification works on public values only; it uses the variable-time
  modular exponentiation of Security.BigInt. }

unit Security.Rsa;

interface

uses
  SysUtils, Security.Crypto, Security.BigInt;

const
  { The smallest modulus TRsaPublicKey accepts by default, in bits. }
  RSA_MIN_MODULUS_BITS = 2048;
  { PSS salt length: the digest length, as TLS 1.3 (RFC 8446 4.2.3) and
    RFC 4055 require. }
  RSA_PSS_SALT_DIGEST_LENGTH = -1;
  { PSS salt length: whatever the signature carries (RFC 8017 9.1.2 with
    the salt length recovered from the encoding). }
  RSA_PSS_SALT_ANY = -2;

type
  { An RSA public key: modulus n and public exponent e. }
  TRsaPublicKey = class
  private
    FMod: TMontgomeryModulus;
    FModulus: string;
    FExponent: string;
    function Recover(const ASignature: string; AEmLen: Int; out AEm: string): Boolean;
  public
    { The key with modulus AModulus and exponent AExponent, both big-endian
      unsigned (leading zero bytes allowed, as in a DER INTEGER).  Raises
      ECryptoError for a modulus below AMinBits bits, above 8192 bits or
      even, or an exponent that is even, below 3 or not below the modulus. }
    constructor Create(const AModulus, AExponent: string;
      AMinBits: Int = RSA_MIN_MODULUS_BITS);
    destructor Destroy; override;
    { The key in a DER RSAPublicKey (RFC 8017 A.1.1), the content of the
      BIT STRING of an rsaEncryption SubjectPublicKeyInfo.  Raises
      ECryptoError when ADer is not one, or as Create does. }
    static function FromDer(const ADer: string;
      AMinBits: Int = RSA_MIN_MODULUS_BITS): TRsaPublicKey;
    { True when ASignature is a valid RSASSA-PSS signature of AMessage
      with the digest AHash, MGF1 over AHash and a salt of ASaltLength
      bytes (or RSA_PSS_SALT_DIGEST_LENGTH, RSA_PSS_SALT_ANY). }
    function VerifyPss(const AMessage, ASignature: string; AHash: THashDigestClass;
      ASaltLength: Int = RSA_PSS_SALT_DIGEST_LENGTH): Boolean;
    { VerifyPss for a message already hashed with AHash: ADigest. }
    function VerifyPssDigest(const ADigest, ASignature: string; AHash: THashDigestClass;
      ASaltLength: Int = RSA_PSS_SALT_DIGEST_LENGTH): Boolean;
    { True when ASignature is a valid RSASSA-PKCS1-v1_5 signature of
      AMessage with the digest AHash.  Raises ECryptoError for a digest
      other than SHA-256, SHA-384 and SHA-512. }
    function VerifyPkcs1(const AMessage, ASignature: string; AHash: THashDigestClass): Boolean;
    { VerifyPkcs1 for a message already hashed with AHash: ADigest. }
    function VerifyPkcs1Digest(const ADigest, ASignature: string; AHash: THashDigestClass): Boolean;
    { Bits in the modulus. }
    function ModulusBits: Int;
    { Bytes in the modulus: the length of every signature. }
    function ByteLength: Int;
    { The modulus and exponent, big-endian without leading zeros. }
    property Modulus: string read FModulus;
    property Exponent: string read FExponent;
  end;

{ RSASSA-PSS verification with a one-off key: AModulus and AExponent
  big-endian, the salt the digest's length.  Raises ECryptoError as
  TRsaPublicKey.Create does. }
function RsaPssVerify(const AModulus, AExponent, AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;

{ RSASSA-PKCS1-v1_5 verification with a one-off key. }
function RsaPkcs1Verify(const AModulus, AExponent, AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;

implementation

uses
  StrUtils;

function HashOf(AHash: THashDigestClass; const AData: string): string;
var
  D: THashDigest;
begin
  D := AHash.Create();
  try
    D.Update(AData);
    Result := D.Finish();
  finally
    D.Free();
  end;
end;

function DigestLength(AHash: THashDigestClass): Int;
var
  D: THashDigest;
begin
  D := AHash.Create();
  Result := D.DigestSize();
  D.Free();
end;

{ The DER DigestInfo prefix (RFC 8017 9.2 note 1) for AHash, hex. }
function DigestInfoPrefix(AHash: THashDigestClass): string;
var
  D: THashDigest;
  Name: string;
begin
  { SHA-384 is matched by name so that this unit does not need the class
    before Security.Crypto provides it }
  D := AHash.Create();
  Name := D.ClassName;
  D.Free();
  if AHash = TSha256Digest then
    Result := '3031300d060960864801650304020105000420'
  else if Name = 'TSha384Digest' then
    Result := '3041300d060960864801650304020205000430'
  else if AHash = TSha512Digest then
    Result := '3051300d060960864801650304020305000440'
  else
    raise ECryptoError.Create('RSA PKCS#1 v1.5: unsupported digest ' + Name);
end;

function HexToBytes(const AHex: string): string;
var
  I, Hi, Lo: Int;

  function Nibble(C: Int): Int;
  begin
    if C <= Ord('9') then
      Result := C - Ord('0')
    else
      Result := C - Ord('a') + 10;
  end;

begin
  SetLength(Result, Length(AHex) div 2);
  for I := 0 to Length(AHex) div 2 - 1 do
  begin
    Hi := Nibble(Byte(AHex[2 * I]));
    Lo := Nibble(Byte(AHex[2 * I + 1]));
    Result[I] := Byte(Hi * 16 + Lo);
  end;
end;

{ MGF1 (RFC 8017 B.2.1): ALen bytes from ASeed. }
function Mgf1(AHash: THashDigestClass; const ASeed: string; ALen: Int): string;
var
  SB: TStringBuilder;
  Counter: UInt32;
  C: string;
begin
  SB := TStringBuilder.Create();
  Counter := 0;
  SetLength(C, 4);
  while SB.Length < ALen do
  begin
    C[0] := Byte((Counter shr 24) and $FF);
    C[1] := Byte((Counter shr 16) and $FF);
    C[2] := Byte((Counter shr 8) and $FF);
    C[3] := Byte(Counter and $FF);
    SB.Append(HashOf(AHash, ASeed + C));
    Counter := Counter + 1;
  end;
  Result := Copy(SB.ToString(), 0, ALen);
  SB.Free();
end;

{ ---- TRsaPublicKey ------------------------------------------------------ }

constructor TRsaPublicKey.Create(const AModulus, AExponent: string; AMinBits: Int);
begin
  inherited Create();
  FModulus := StripLeadingZeros(AModulus);
  FExponent := StripLeadingZeros(AExponent);
  if Length(FModulus) = 0 then
    raise ECryptoError.Create('RSA modulus is zero');
  FMod := TMontgomeryModulus.Create(FModulus);
  if FMod.BitLength < AMinBits then
    raise ECryptoError.Create(Format('RSA modulus of %d bits is below the minimum of %d',
      [FMod.BitLength, AMinBits]));
  if (Length(FExponent) = 0) or ((Byte(FExponent[Length(FExponent) - 1]) and 1) = 0) then
    raise ECryptoError.Create('RSA public exponent must be odd');
  if (Length(FExponent) = 1) and (Byte(FExponent[0]) < 3) then
    raise ECryptoError.Create('RSA public exponent must be at least 3');
  if CompareBytesVartime(FExponent, FModulus) >= 0 then
    raise ECryptoError.Create('RSA public exponent must be below the modulus');
end;

destructor TRsaPublicKey.Destroy;
begin
  FMod.Free();
  inherited Destroy();
end;

static function TRsaPublicKey.FromDer(const ADer: string; AMinBits: Int): TRsaPublicKey;
var
  N, E: string;
begin
  if not DerDecodeIntegerPair(ADer, N, E) then
    raise ECryptoError.Create('not a DER RSAPublicKey');
  Result := TRsaPublicKey.Create(N, E, AMinBits);
end;

function TRsaPublicKey.ModulusBits: Int;
begin
  Result := FMod.BitLength;
end;

function TRsaPublicKey.ByteLength: Int;
begin
  Result := FMod.ByteLength;
end;

{ RSAVP1 (RFC 8017 5.2.2) and I2OSP: the representative of ASignature as
  AEmLen bytes.  False when the signature is not ByteLength bytes, not
  below the modulus, or the representative does not fit in AEmLen bytes. }
function TRsaPublicKey.Recover(const ASignature: string; AEmLen: Int; out AEm: string): Boolean;
var
  M: string;
  I: Int;
begin
  Result := False;
  AEm := '';
  if Length(ASignature) <> FMod.ByteLength then
    Exit;
  if CompareBytesVartime(ASignature, FModulus) >= 0 then
    Exit;
  M := FMod.ModPowVartimeBE(ASignature, FExponent);
  { M is ByteLength bytes; drop the leading bytes beyond AEmLen, which must
    be zero }
  for I := 0 to Length(M) - AEmLen - 1 do
    if Byte(M[I]) <> 0 then
      Exit;
  AEm := Copy(M, Length(M) - AEmLen, AEmLen);
  Result := True;
end;

function TRsaPublicKey.VerifyPss(const AMessage, ASignature: string; AHash: THashDigestClass;
  ASaltLength: Int): Boolean;
begin
  Result := Self.VerifyPssDigest(HashOf(AHash, AMessage), ASignature, AHash, ASaltLength);
end;

function TRsaPublicKey.VerifyPssDigest(const ADigest, ASignature: string; AHash: THashDigestClass;
  ASaltLength: Int): Boolean;
var
  HLen, EmBits, EmLen, SLen, DbLen, I, PadLen, TopMask: Int;
  Em, MaskedDb, H, Db, Salt, MPrime: string;
begin
  Result := False;
  HLen := DigestLength(AHash);
  if Length(ADigest) <> HLen then
    Exit;
  SLen := ASaltLength;
  if SLen = RSA_PSS_SALT_DIGEST_LENGTH then
    SLen := HLen
  else if (SLen < 0) and (SLen <> RSA_PSS_SALT_ANY) then
    raise ECryptoError.Create('RSA-PSS: bad salt length');
  { 9.1.2: emBits = modBits - 1 }
  EmBits := FMod.BitLength - 1;
  EmLen := (EmBits + 7) div 8;
  if not Self.Recover(ASignature, EmLen, Em) then
    Exit;
  { step 3 }
  if (SLen >= 0) and (EmLen < HLen + SLen + 2) then
    Exit;
  if EmLen < HLen + 2 then
    Exit;
  { step 4 }
  if Byte(Em[EmLen - 1]) <> $BC then
    Exit;
  { step 5 }
  DbLen := EmLen - HLen - 1;
  MaskedDb := Copy(Em, 0, DbLen);
  H := Copy(Em, DbLen, HLen);
  { step 6: the leftmost 8 * emLen - emBits bits must be zero }
  TopMask := $FF shr (8 * EmLen - EmBits);
  if (Byte(MaskedDb[0]) and (not TopMask) and $FF) <> 0 then
    Exit;
  { steps 7-9 }
  Db := Mgf1(AHash, H, DbLen);
  for I := 0 to DbLen - 1 do
    Db[I] := Byte(Byte(Db[I]) xor Byte(MaskedDb[I]));
  Db[0] := Byte(Byte(Db[0]) and TopMask);
  { step 10: zeros, then 01, then the salt }
  if SLen = RSA_PSS_SALT_ANY then
  begin
    PadLen := 0;
    while (PadLen < DbLen) and (Byte(Db[PadLen]) = 0) do
      PadLen := PadLen + 1;
    SLen := DbLen - PadLen - 1;
    if SLen < 0 then
      Exit;
  end
  else
    PadLen := DbLen - SLen - 1;
  for I := 0 to PadLen - 1 do
    if Byte(Db[I]) <> 0 then
      Exit;
  if Byte(Db[PadLen]) <> $01 then
    Exit;
  { steps 11-14 }
  Salt := Copy(Db, DbLen - SLen, SLen);
  MPrime := #0#0#0#0#0#0#0#0 + ADigest + Salt;
  Result := ConstantTimeEqual(HashOf(AHash, MPrime), H);
end;

function TRsaPublicKey.VerifyPkcs1(const AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;
begin
  Result := Self.VerifyPkcs1Digest(HashOf(AHash, AMessage), ASignature, AHash);
end;

function TRsaPublicKey.VerifyPkcs1Digest(const ADigest, ASignature: string;
  AHash: THashDigestClass): Boolean;
var
  T, Expected, Em: string;
  K, I: Int;
begin
  Result := False;
  T := HexToBytes(DigestInfoPrefix(AHash));
  if Length(ADigest) <> DigestLength(AHash) then
    Exit;
  T := T + ADigest;
  K := FMod.ByteLength;
  { 9.2 step 3: at least 8 bytes of FF }
  if K < Length(T) + 11 then
    Exit;
  if not Self.Recover(ASignature, K, Em) then
    Exit;
  SetLength(Expected, K);
  Expected[0] := 0;
  Expected[1] := 1;
  for I := 2 to K - Length(T) - 2 do
    Expected[I] := $FF;
  Expected[K - Length(T) - 1] := 0;
  for I := 0 to Length(T) - 1 do
    Expected[K - Length(T) + I] := Byte(T[I]);
  Result := ConstantTimeEqual(Em, Expected);
end;

function RsaPssVerify(const AModulus, AExponent, AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;
var
  Key: TRsaPublicKey;
begin
  Key := TRsaPublicKey.Create(AModulus, AExponent);
  try
    Result := Key.VerifyPss(AMessage, ASignature, AHash);
  finally
    Key.Free();
  end;
end;

function RsaPkcs1Verify(const AModulus, AExponent, AMessage, ASignature: string;
  AHash: THashDigestClass): Boolean;
var
  Key: TRsaPublicKey;
begin
  Key := TRsaPublicKey.Create(AModulus, AExponent);
  try
    Result := Key.VerifyPkcs1(AMessage, ASignature, AHash);
  finally
    Key.Free();
  end;
end;

end.
