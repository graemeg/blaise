{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Blaise stdlib - RSA signatures (RFC 8017): verification, and RSASSA-PSS
  signing.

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
  modular exponentiation of Security.BigInt.

  Signing.  TRsaPrivateKey signs with RSASSA-PSS (section 8.1.1,
  EMSA-PSS-ENCODE 9.1.1, MGF1 over the same digest, a random salt of the
  digest's length) using RSASP1 with the CRT (5.1.2 second form: p, q, dP,
  dQ, qInv; d is not needed and not kept).  Every private operation:

  . blinds the representative: c' = c * r^e mod n for a fresh random r;
  . computes m1 = c'^dP mod p and m2 = c'^dQ mod q with the constant-time
    ModPowSecretBE of Security.BigInt (exponents padded to the prime's
    length), and recombines by Garner, h = qInv (m1 - m2) mod p and
    s' = m2 + q h;
  . unblinds with r^-1 mod n built from r^(p-2) mod p and r^(q-2) mod q
    (Fermat) recombined the same way, so no extended Euclid runs on a
    secret-related value;
  . checks s^e mod n = c before releasing s, so a fault in the CRT halves
    (Boneh-DeMillo-Lipton, Lenstra) raises ECryptoError instead of leaking
    a factor of n.

  No branch or memory index depends on a secret; the secret intermediates
  and, on Wipe or Free, the key's own components are zeroed.  Blinding and
  the check are always on.  The key is checked when created: n mod p and
  n mod q must be zero, and a pairwise private operation must pass the
  check (which catches a wrong dP, dQ or qInv). }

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

  { An RSA private key in its CRT form (RFC 8017 3.2, second
    representation, two primes), signing with RSASSA-PSS. }
  TRsaPrivateKey = class
  private
    FPublic: TRsaPublicKey;
    FModN: TMontgomeryModulus;
    FModP: TMontgomeryModulus;
    FModQ: TMontgomeryModulus;
    { q padded to n's length; dP, qInv and p - 2 padded to p's length; dQ
      and q - 2 to q's.  Each is a private copy, wiped by Wipe. }
    FQ: string;
    FDP: string;
    FDQ: string;
    FQInv: string;
    FPMinus2: string;
    FQMinus2: string;
    FWiped: Boolean;
    function Garner(const AModP, AModQ: string): string;
    function PrivateOp(const AC: string): string;
  public
    { The key with modulus AModulus, public exponent AExponent, primes
      APrime1 (p) and APrime2 (q), CRT exponents AExponent1 (dP) and
      AExponent2 (dQ) and coefficient ACoefficient (qInv = q^-1 mod p), all
      big-endian unsigned.  Raises ECryptoError as TRsaPublicKey.Create
      does, or when the components are not one consistent key. }
    constructor Create(const AModulus, AExponent, APrime1, APrime2, AExponent1,
      AExponent2, ACoefficient: string; AMinBits: Int = RSA_MIN_MODULUS_BITS);
    { Wipes the key. }
    destructor Destroy; override;
    { Zeroes the private components; signing afterwards raises. }
    procedure Wipe;
    { The RSASSA-PSS signature of AMessage with the digest AHash, MGF1 over
      AHash and a random salt of the digest's length (RFC 8446 4.2.3). }
    function SignPss(const AMessage: string; AHash: THashDigestClass): string;
    { SignPss with the caller's salt ASalt: for known-answer tests. }
    function SignPssWithSalt(const AMessage, ASalt: string; AHash: THashDigestClass): string;
    function ModulusBits: Int;
    function ByteLength: Int;
    { The public half; owned by the private key. }
    property PublicKey: TRsaPublicKey read FPublic;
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
  StrUtils, Security.Random;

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

{ ---- TRsaPrivateKey ----------------------------------------------------- }

{ Zeroes a string this unit allocated and holds the only reference to. }
procedure WipeOwned(var S: string);
var
  P: PByte;
  I: Int;
begin
  if Length(S) > 0 then
  begin
    P := Pointer(S);
    for I := 0 to Length(S) - 1 do
    begin
      P^ := 0;
      P := P + 1;
    end;
  end;
  S := '';
end;

{ A fresh copy of the big-endian AValue as exactly ALen bytes: leading
  zero bytes added, or dropped (raising ECryptoError when a dropped byte
  is not zero, for a value too wide).  The copy is made byte by byte so
  that it shares no buffer with AValue and can be wiped. }
function PadSecret(const AValue: string; ALen: Int; const AWhat: string): string;
var
  I, Src, Excess: Int;
begin
  Excess := 0;
  for I := 0 to Length(AValue) - ALen - 1 do
    Excess := Excess or Byte(AValue[I]);
  if Excess <> 0 then
    raise ECryptoError.Create('RSA ' + AWhat + ' is too wide');
  SetLength(Result, ALen);
  for I := 0 to ALen - 1 do
  begin
    Src := I - (ALen - Length(AValue));
    if Src >= 0 then
      Result[I] := AValue[Src]
    else
      Result[I] := #0;
  end;
end;

{ AValue - 2, big-endian, for an odd AValue >= 3: a borrow chain over every
  byte. }
function MinusTwo(const AValue: string): string;
var
  I, D, Borrow: Int;
begin
  SetLength(Result, Length(AValue));
  Borrow := 2;
  for I := Length(AValue) - 1 downto 0 do
  begin
    D := Byte(AValue[I]) - Borrow;
    Borrow := (D shr 8) and 1;
    Result[I] := Byte(D and $FF);
  end;
end;

{ True when every byte of S is zero, reading every byte. }
function AllZero(const S: string): Boolean;
var
  I, Acc: Int;
begin
  Acc := 0;
  for I := 0 to Length(S) - 1 do
    Acc := Acc or Byte(S[I]);
  Result := Acc = 0;
end;

constructor TRsaPrivateKey.Create(const AModulus, AExponent, APrime1, APrime2, AExponent1,
  AExponent2, ACoefficient: string; AMinBits: Int);
var
  P, Q, Rem, Probe, S: string;
  NLen, PLen, QLen: Int;
begin
  inherited Create();
  FPublic := TRsaPublicKey.Create(AModulus, AExponent, AMinBits);
  NLen := FPublic.ByteLength();
  FModN := TMontgomeryModulus.Create(FPublic.Modulus);
  FModP := TMontgomeryModulus.Create(APrime1);
  FModQ := TMontgomeryModulus.Create(APrime2);
  PLen := FModP.ByteLength;
  QLen := FModQ.ByteLength;
  if (8 * FModP.LimbCount < NLen) or (8 * FModQ.LimbCount < NLen) or (PLen + QLen > NLen + 1)
  then
  begin
    Self.Wipe();
    raise ECryptoError.Create('RSA primes do not match the modulus');
  end;
  P := PadSecret(APrime1, PLen, 'prime');
  Q := PadSecret(APrime2, QLen, 'prime');
  FQ := PadSecret(Q, NLen, 'prime');
  FDP := PadSecret(AExponent1, PLen, 'CRT exponent');
  FDQ := PadSecret(AExponent2, QLen, 'CRT exponent');
  FQInv := PadSecret(ACoefficient, PLen, 'CRT coefficient');
  FPMinus2 := MinusTwo(P);
  FQMinus2 := MinusTwo(Q);
  WipeOwned(P);
  WipeOwned(Q);
  { n mod p = 0 and n mod q = 0 }
  Rem := FModP.ReduceSecretBE(FPublic.Modulus);
  if not AllZero(Rem) then
  begin
    Self.Wipe();
    raise ECryptoError.Create('RSA prime p does not divide the modulus');
  end;
  Rem := FModQ.ReduceSecretBE(FPublic.Modulus);
  if not AllZero(Rem) then
  begin
    Self.Wipe();
    raise ECryptoError.Create('RSA prime q does not divide the modulus');
  end;
  { pairwise test: a private operation on a fixed value must pass the
    fault check, which a wrong dP, dQ or qInv fails }
  Probe := DupeString(#0, NLen - 1) + #2;
  try
    S := Self.PrivateOp(Probe);
  except
    on E: ECryptoError do
    begin
      Self.Wipe();
      raise ECryptoError.Create('RSA private key components are inconsistent');
    end;
  end;
end;

destructor TRsaPrivateKey.Destroy;
begin
  Self.Wipe();
  FModN.Free();
  FModP.Free();
  FModQ.Free();
  FPublic.Free();
  inherited Destroy();
end;

procedure TRsaPrivateKey.Wipe;
begin
  if FModP <> nil then
    FModP.Wipe();
  if FModQ <> nil then
    FModQ.Wipe();
  WipeOwned(FQ);
  WipeOwned(FDP);
  WipeOwned(FDQ);
  WipeOwned(FQInv);
  WipeOwned(FPMinus2);
  WipeOwned(FQMinus2);
  FWiped := True;
end;

function TRsaPrivateKey.ModulusBits: Int;
begin
  Result := FPublic.ModulusBits();
end;

function TRsaPrivateKey.ByteLength: Int;
begin
  Result := FPublic.ByteLength();
end;

{ The x mod n with x = AModP mod p and x = AModQ mod q (Garner):
  h = qInv (xp - xq) mod p, x = xq + q h, which is below n. }
function TRsaPrivateKey.Garner(const AModP, AModQ: string): string;
var
  XqModP, Diff, H, HWide, QH, XqWide: string;
begin
  XqModP := FModP.ReduceSecretBE(AModQ);
  Diff := FModP.ModSubSecretBE(AModP, XqModP);
  H := FModP.ModMulSecretBE(FQInv, Diff);
  HWide := PadSecret(H, FModN.ByteLength, 'h');
  QH := FModN.ModMulSecretBE(FQ, HWide);
  XqWide := PadSecret(AModQ, FModN.ByteLength, 'm2');
  Result := FModN.ModAddSecretBE(QH, XqWide);
  WipeOwned(XqModP);
  WipeOwned(Diff);
  WipeOwned(H);
  WipeOwned(HWide);
  WipeOwned(QH);
  WipeOwned(XqWide);
end;

{ RSASP1 (RFC 8017 5.2.1) on the ByteLength-byte representative AC < n,
  with blinding and the fault check described in the unit header. }
function TRsaPrivateKey.PrivateOp(const AC: string): string;
var
  Raw, R, RE, CB, CP, CQ, M1, M2, SB, RP, RQ, IP, IQ, RInv, Check: string;
begin
  if FWiped then
    raise ECryptoError.Create('RSA private key has been wiped');
  { r from 64 more random bits than n has, reduced: bias below 2^-64 }
  Raw := RandomBytes(FModN.ByteLength + 8);
  R := FModN.ReduceSecretBE(Raw);
  WipeOwned(Raw);
  RE := FModN.ModPowVartimeBE(R, FPublic.Exponent);
  CB := FModN.ModMulSecretBE(AC, RE);
  CP := FModP.ReduceSecretBE(CB);
  CQ := FModQ.ReduceSecretBE(CB);
  M1 := FModP.ModPowSecretBE(CP, FDP);
  M2 := FModQ.ModPowSecretBE(CQ, FDQ);
  SB := Self.Garner(M1, M2);
  { r^-1 mod n from r^(p-2) mod p and r^(q-2) mod q }
  RP := FModP.ReduceSecretBE(R);
  RQ := FModQ.ReduceSecretBE(R);
  IP := FModP.ModPowSecretBE(RP, FPMinus2);
  IQ := FModQ.ModPowSecretBE(RQ, FQMinus2);
  RInv := Self.Garner(IP, IQ);
  Result := FModN.ModMulSecretBE(SB, RInv);
  WipeOwned(R);
  WipeOwned(RE);
  WipeOwned(CB);
  WipeOwned(CP);
  WipeOwned(CQ);
  WipeOwned(M1);
  WipeOwned(M2);
  WipeOwned(SB);
  WipeOwned(RP);
  WipeOwned(RQ);
  WipeOwned(IP);
  WipeOwned(IQ);
  WipeOwned(RInv);
  { the fault check: s^e = c }
  Check := FModN.ModPowVartimeBE(Result, FPublic.Exponent);
  if not ConstantTimeEqual(Check, AC) then
  begin
    WipeOwned(Result);
    raise ECryptoError.Create('RSA signature failed its verification (fault check)');
  end;
end;

function TRsaPrivateKey.SignPss(const AMessage: string; AHash: THashDigestClass): string;
begin
  Result := Self.SignPssWithSalt(AMessage, RandomBytes(DigestLength(AHash)), AHash);
end;

{ RSASSA-PSS-SIGN (8.1.1) with EMSA-PSS-ENCODE (9.1.1). }
function TRsaPrivateKey.SignPssWithSalt(const AMessage, ASalt: string;
  AHash: THashDigestClass): string;
var
  HLen, SLen, EmBits, EmLen, DbLen, I, TopMask: Int;
  MHash, H, Db, Mask, Em: string;
begin
  if FWiped then
    raise ECryptoError.Create('RSA private key has been wiped');
  HLen := DigestLength(AHash);
  SLen := Length(ASalt);
  MHash := HashOf(AHash, AMessage);
  EmBits := FPublic.ModulusBits() - 1;
  EmLen := (EmBits + 7) div 8;
  { step 3 }
  if EmLen < HLen + SLen + 2 then
    raise ECryptoError.Create('RSA-PSS: the modulus is too short for this digest and salt');
  { steps 5-6: H = Hash(00 x 8 || mHash || salt) }
  H := HashOf(AHash, #0#0#0#0#0#0#0#0 + MHash + ASalt);
  { steps 7-10: DB = PS || 01 || salt, masked with MGF1(H) }
  DbLen := EmLen - HLen - 1;
  Db := DupeString(#0, DbLen - SLen - 1) + #1 + ASalt;
  Mask := Mgf1(AHash, H, DbLen);
  for I := 0 to DbLen - 1 do
    Db[I] := Byte(Byte(Db[I]) xor Byte(Mask[I]));
  { step 11: clear the leftmost 8 emLen - emBits bits }
  TopMask := $FF shr (8 * EmLen - EmBits);
  Db[0] := Byte(Byte(Db[0]) and TopMask);
  { step 12: EM = maskedDB || H || BC (Chr, as #$BC is a code point) }
  Em := Db + H + Chr($BC);
  { 8.1.1 step 2: RSASP1 on OS2IP(EM), then I2OSP to k bytes }
  Result := Self.PrivateOp(DupeString(#0, FModN.ByteLength - EmLen) + Em);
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
