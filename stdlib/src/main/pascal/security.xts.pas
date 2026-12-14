{
  Blaise - An Object Pascal Compiler
  Copyright (c) 2026 Graeme Geldenhuys and contributors
  SPDX-License-Identifier: Apache-2.0 WITH Swift-exception
  Licensed under the Apache License v2.0 with Runtime Library Exception.
  See LICENSE file in the project root for full license terms.
}

{ Security.Xts - XTS-AES (IEEE Std 1619-2007, NIST SP 800-38E), the
  tweakable block cipher mode for storage: a disk sector or database page
  is encrypted in place, to the same length, keyed by its position.

  The key is two AES keys of the same size, Key1 || Key2: 32 bytes for
  XTS-AES-128, 64 bytes for XTS-AES-256.  Key1 encrypts the data, Key2 the
  tweak.  The two halves must differ: SP 800-38E's key check (FIPS 140-3
  IG C.I) requires it, and an XTS key whose halves are equal is rejected
  with EAesError by Create.

  Each data unit (a sector, a page) is encrypted with its data unit
  sequence number as the tweak: the number as a 128-bit little-endian
  value, as IEEE 1619 5.1 defines it.  The Tweak forms take the 16 tweak
  bytes directly instead.  A data unit is at least 16 bytes and at most
  2^20 blocks (16 MiB); a length that is not a multiple of 16 is handled
  with ciphertext stealing (IEEE 1619 5.3.2), so the output is always the
  input's length.

  XTS gives confidentiality only.  It does not detect tampering: an
  attacker who can change the stored bytes changes the decrypted page
  (into noise, a 16-byte block at a time).  Pair it with a MAC or a
  checksum where that matters.

    X := TAesXts.Create(Key);                  // 32 or 64 bytes
    X.EncryptBuf(Page, Page, PageSize, PageNo); // in place
    X.DecryptBuf(Page, Page, PageSize, PageNo);

  The AES keys are wiped when the object is freed. }

unit Security.Xts;

interface

uses
  SysUtils, Security.Aes;

type
  { XTS-AES-128 or XTS-AES-256 with one key. }
  TAesXts = class
  private
    FData: TAes;
    FTweak: TAes;
    procedure Crypt(ASrc, ADst: Pointer; ALen: Int; ATweak: Pointer;
      ADecrypt: Boolean);
  public
    { AKey is Key1 || Key2, 32 or 64 bytes; raises EAesError for another
      length or when the two halves are equal. }
    constructor Create(const AKey: string; AImpl: TAesImplementation = aiAuto);
    { Encrypts ALen bytes (16 <= ALen <= 2^24) of data unit ADataUnit from
      ASrc to ADst.  ASrc and ADst may be the same buffer; otherwise they
      must not overlap. }
    procedure EncryptBuf(ASrc, ADst: Pointer; ALen: Int; ADataUnit: UInt64);
    { Decrypts ALen bytes of data unit ADataUnit, as EncryptBuf. }
    procedure DecryptBuf(ASrc, ADst: Pointer; ALen: Int; ADataUnit: UInt64);
    { EncryptBuf with the 16 tweak bytes at ATweak instead of a data unit
      number. }
    procedure EncryptBufTweak(ASrc, ADst: Pointer; ALen: Int; ATweak: Pointer);
    { DecryptBuf with the 16 tweak bytes at ATweak. }
    procedure DecryptBufTweak(ASrc, ADst: Pointer; ALen: Int; ATweak: Pointer);
    { The encryption of data unit ADataUnit, AData (at least 16 bytes). }
    function Encrypt(const AData: string; ADataUnit: UInt64): string;
    { The decryption of data unit ADataUnit. }
    function Decrypt(const AData: string; ADataUnit: UInt64): string;
    { Encrypt with the 16-byte tweak ATweak. }
    function EncryptWithTweak(const AData, ATweak: string): string;
    { Decrypt with the 16-byte tweak ATweak. }
    function DecryptWithTweak(const AData, ATweak: string): string;
    { True when the AES rounds run on the CPU's AES instructions. }
    function UsesHardware: Boolean;
  end;

implementation

type
  PByte = ^Byte;

const
  { the blocks put through the cipher in one call }
  CHUNK = 32;
  { IEEE 1619 5.1: a data unit is at most 2^20 blocks }
  MAX_UNIT_BYTES = 16 * 1048576;

{ T := T * alpha in GF(2^128) with the polynomial x^128 + x^7 + x^2 + x + 1,
  T as a little-endian 128-bit value in ALo (bytes 0..7) and AHi (bytes
  8..15): a left shift by one bit, the carry folded back as $87 under a
  mask, never a branch. }
procedure MulAlpha(var ALo, AHi: UInt64);
var
  C: UInt64;
begin
  C := AHi shr 63;
  AHi := (AHi shl 1) or (ALo shr 63);
  ALo := (ALo shl 1) xor ($87 and (0 - C));
end;

procedure StoreLE(P: PByte; ALo, AHi: UInt64);
var
  I: Int;
begin
  for I := 0 to 7 do
  begin
    (P + I)^ := Byte((ALo shr (8 * I)) and $FF);
    (P + 8 + I)^ := Byte((AHi shr (8 * I)) and $FF);
  end;
end;

procedure LoadLE(P: PByte; out ALo, AHi: UInt64);
var
  I: Int;
begin
  ALo := 0;
  AHi := 0;
  for I := 7 downto 0 do
  begin
    ALo := (ALo shl 8) or (P + I)^;
    AHi := (AHi shl 8) or (P + 8 + I)^;
  end;
end;

procedure XorBytes(ADst, AA, AB: PByte; ACount: Int);
var
  I: Int;
begin
  for I := 0 to ACount - 1 do
    (ADst + I)^ := (AA + I)^ xor (AB + I)^;
end;

constructor TAesXts.Create(const AKey: string; AImpl: TAesImplementation = aiAuto);
var
  Half, I: Int;
  Diff: Int;
begin
  inherited Create();
  if (Length(AKey) <> 32) and (Length(AKey) <> 64) then
    raise EAesError.Create('an XTS-AES key is 32 or 64 bytes, not '
      + IntToStr(Length(AKey)));
  Half := Length(AKey) div 2;
  { the halves are compared without an early exit, so the time taken says
    nothing about where they differ }
  Diff := 0;
  for I := 0 to Half - 1 do
    Diff := Diff or (Byte(AKey[I]) xor Byte(AKey[Half + I]));
  if Diff = 0 then
    raise EAesError.Create('the two halves of an XTS-AES key must differ '
      + '(SP 800-38E key check)');
  FData := TAes.Create(Copy(AKey, 0, Half), AImpl);
  FTweak := TAes.Create(Copy(AKey, Half, Half), AImpl);
end;

function TAesXts.UsesHardware: Boolean;
begin
  Result := FData.UsesHardware;
end;

{ IEEE 1619 5.3 and 5.4: T0 = E_Key2(tweak); block j is
  E_Key1(P xor Tj) xor Tj with Tj = T0 * alpha^j; for a short last block,
  ciphertext stealing (5.3.2 encrypt, 5.4.2 decrypt). }
procedure TAesXts.Crypt(ASrc, ADst: Pointer; ALen: Int; ATweak: Pointer;
  ADecrypt: Boolean);
var
  TLo, THi, T2Lo, T2Hi: UInt64;
  TBuf: array[0..CHUNK * 16 - 1] of Byte;
  Buf: array[0..CHUNK * 16 - 1] of Byte;
  Blk, T1, T2: array[0..15] of Byte;
  PS, PD: PByte;
  Full, Rem, Normal, N, I: Int;
begin
  if ALen < 16 then
    raise EAesError.Create('an XTS data unit is at least 16 bytes');
  if ALen > MAX_UNIT_BYTES then
    raise EAesError.Create('an XTS data unit is at most 2^20 blocks');
  FTweak.EncryptBlocks(ATweak, @Blk[0], 1);
  LoadLE(@Blk[0], TLo, THi);
  Full := ALen div 16;
  Rem := ALen mod 16;
  Normal := Full;
  if Rem <> 0 then
    Normal := Full - 1;
  PS := ASrc;
  PD := ADst;
  while Normal > 0 do
  begin
    N := Normal;
    if N > CHUNK then
      N := CHUNK;
    for I := 0 to N - 1 do
    begin
      StoreLE(@TBuf[16 * I], TLo, THi);
      MulAlpha(TLo, THi);
    end;
    XorBytes(@Buf[0], PS, @TBuf[0], 16 * N);
    if ADecrypt then
      FData.DecryptBlocks(@Buf[0], @Buf[0], N)
    else
      FData.EncryptBlocks(@Buf[0], @Buf[0], N);
    XorBytes(PD, @Buf[0], @TBuf[0], 16 * N);
    PS := PS + 16 * N;
    PD := PD + 16 * N;
    Normal := Normal - N;
  end;
  if Rem <> 0 then
  begin
    { the last full block uses T(m-1) on encryption and T(m) on
      decryption; the stolen block the other }
    T2Lo := TLo;
    T2Hi := THi;
    MulAlpha(T2Lo, T2Hi);
    if ADecrypt then
    begin
      StoreLE(@T1[0], T2Lo, T2Hi);
      StoreLE(@T2[0], TLo, THi);
    end
    else
    begin
      StoreLE(@T1[0], TLo, THi);
      StoreLE(@T2[0], T2Lo, T2Hi);
    end;
    { CC = cipher(P(m-1) xor T1) xor T1 }
    XorBytes(@Blk[0], PS, @T1[0], 16);
    if ADecrypt then
      FData.DecryptBlocks(@Blk[0], @Blk[0], 1)
    else
      FData.EncryptBlocks(@Blk[0], @Blk[0], 1);
    XorBytes(@Blk[0], @Blk[0], @T1[0], 16);
    { PP = the Rem tail bytes, then CC's last 16 - Rem; the tail of the
      output is CC's first Rem bytes.  Copy the tail in before writing it,
      as ASrc and ADst may be one buffer. }
    for I := 0 to Rem - 1 do
    begin
      Buf[I] := (PS + 16 + I)^;
      Buf[16 + I] := Blk[I];
    end;
    for I := Rem to 15 do
      Buf[I] := Blk[I];
    XorBytes(@Blk[0], @Buf[0], @T2[0], 16);
    if ADecrypt then
      FData.DecryptBlocks(@Blk[0], @Blk[0], 1)
    else
      FData.EncryptBlocks(@Blk[0], @Blk[0], 1);
    XorBytes(PD, @Blk[0], @T2[0], 16);
    for I := 0 to Rem - 1 do
      (PD + 16 + I)^ := Buf[16 + I];
  end;
  TLo := 0;
  THi := 0;
  T2Lo := 0;
  T2Hi := 0;
  WipeBytes(@TBuf, SizeOf(TBuf));
  WipeBytes(@Buf, SizeOf(Buf));
  WipeBytes(@Blk, SizeOf(Blk));
  WipeBytes(@T1, SizeOf(T1));
  WipeBytes(@T2, SizeOf(T2));
end;

procedure TAesXts.EncryptBufTweak(ASrc, ADst: Pointer; ALen: Int; ATweak: Pointer);
begin
  Crypt(ASrc, ADst, ALen, ATweak, False);
end;

procedure TAesXts.DecryptBufTweak(ASrc, ADst: Pointer; ALen: Int; ATweak: Pointer);
begin
  Crypt(ASrc, ADst, ALen, ATweak, True);
end;

procedure TAesXts.EncryptBuf(ASrc, ADst: Pointer; ALen: Int; ADataUnit: UInt64);
var
  T: array[0..15] of Byte;
begin
  StoreLE(@T[0], ADataUnit, 0);
  Crypt(ASrc, ADst, ALen, @T[0], False);
end;

procedure TAesXts.DecryptBuf(ASrc, ADst: Pointer; ALen: Int; ADataUnit: UInt64);
var
  T: array[0..15] of Byte;
begin
  StoreLE(@T[0], ADataUnit, 0);
  Crypt(ASrc, ADst, ALen, @T[0], True);
end;

function TAesXts.Encrypt(const AData: string; ADataUnit: UInt64): string;
begin
  if Length(AData) < 16 then
    raise EAesError.Create('an XTS data unit is at least 16 bytes');
  SetLength(Result, Length(AData));
  EncryptBuf(Pointer(AData), Pointer(Result), Length(AData), ADataUnit);
end;

function TAesXts.Decrypt(const AData: string; ADataUnit: UInt64): string;
begin
  if Length(AData) < 16 then
    raise EAesError.Create('an XTS data unit is at least 16 bytes');
  SetLength(Result, Length(AData));
  DecryptBuf(Pointer(AData), Pointer(Result), Length(AData), ADataUnit);
end;

function TAesXts.EncryptWithTweak(const AData, ATweak: string): string;
begin
  if Length(ATweak) <> 16 then
    raise EAesError.Create('an XTS tweak is 16 bytes');
  if Length(AData) < 16 then
    raise EAesError.Create('an XTS data unit is at least 16 bytes');
  SetLength(Result, Length(AData));
  Crypt(Pointer(AData), Pointer(Result), Length(AData), Pointer(ATweak), False);
end;

function TAesXts.DecryptWithTweak(const AData, ATweak: string): string;
begin
  if Length(ATweak) <> 16 then
    raise EAesError.Create('an XTS tweak is 16 bytes');
  if Length(AData) < 16 then
    raise EAesError.Create('an XTS data unit is at least 16 bytes');
  SetLength(Result, Length(AData));
  Crypt(Pointer(AData), Pointer(Result), Length(AData), Pointer(ATweak), True);
end;

end.
